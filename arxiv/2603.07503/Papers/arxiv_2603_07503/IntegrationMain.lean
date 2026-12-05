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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2603_07503.RecurrencePrimitives

/-!
# Integration of Stepanov Remotely Almost Periodic Functions with Minimal $\omega$-Limit Sets

This module formalizes Section 3.3 of David Cheban's paper
*The Integration of Stepanov Remotely Almost Periodic Functions* (`arXiv:2603.07503`), resolving
the conjecture posed in `[Che_2024.2]`:

1. **Minimal $\omega$-limit sets and cocycle sections**:
   - Every point $\psi$ of a compact minimal set $\Omega$ of a continuous flow over `TimeAxis T` is
     recurrent (`Flow.IsRecurrentPt`) with $\overline{\mathcal{O}(\psi)} = \Omega$
     (`isRecurrentPt_of_mem_isMinimalSet`).
   - Under Theorem `thIC2`, every $(\Phi, \psi) \in \omega^+((F, \varphi))$ satisfies
     $\Phi(t) = \Phi(0) + \int_0^t \psi(s)\,ds$ (`isPrimitive_of_mem_omegaLimit_prodFlow`), and
     there exists a continuous cocycle section $\nu \colon \omega^+(\varphi) \to E$ with
     $\Phi(t) = \nu(\psi^t) + \Phi(0) - \nu(\psi)$ (`exists_cocycleSection_omegaLimit_prodFlow`).
2. **Main integration theorem (`thIC2`)**:
   - `isContinuousRemotelyAlmostPeriodic_primitive_of_isMinimalSet_omegaLimit`,
     `isContinuousRemotelyPeriodic_primitive_of_isMinimalSet_omegaLimit`,
     `isContinuousRemotelyStationary_primitive_of_isMinimalSet_omegaLimit`.
3. **Continuous specialization (`corIC1`) and Conjecture of `[Che_2024.2]`**:
   - Continuous-to-$L^1_{\mathrm{loc}}$ bridge (`isPosLagrangeStable_toLocLp`,
     `isMinimalSet_omegaLimit_toLocLp`, `intervalIntegral_toLocLp_of_le`,
     `intervalIntegral_toLocLp_real`), Corollary `corIC1`, and confirmation on $\mathbb{R}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal omegaLimit Topology

namespace Papers.arxiv_2603_07503

/-- Metrizable metric structure on `C(T, E)` induced by the compact-open uniformity when
`[TimeAxis T]` and `[NormedAddCommGroup E]`. -/
@[instance_reducible]
noncomputable def continuousMapMetricSpace
    (T E : Type*) [TimeAxis T] [NormedAddCommGroup E] : MetricSpace C(T, E) :=
  have _ : LocallyCompactSpace T := TimeAxis.isClosedEmbedding_toReal.locallyCompactSpace
  have _ : SecondCountableTopology T := TimeAxis.isClosedEmbedding_toReal.secondCountableTopology
  let m0 : PseudoMetricSpace C(T, E) := UniformSpace.pseudoMetricSpace C(T, E)
  @MetricSpace.ofT0PseudoMetricSpace C(T, E)
    (m0.replaceTopology (rfl : ContinuousMap.compactOpen = m0.toUniformSpace.toTopologicalSpace)) _

private lemma continuousMapShiftFlow_apply_eq
    {T X : Type*} [TimeAxis T] [TopologicalSpace X] (h : T) (φ : C(T, X)) :
    continuousMapShiftFlow h φ = continuousMapTranslate h φ :=
  rfl

/-! ### Minimal $\omega$-Limit Sets and Product-Flow Cocycle Sections -/

section MinimalOmegaLimitHelpers

variable {T : Type*} [TimeAxis T]

/-- Sequential convergence along $h_n \to +\infty$ places the limit in $\omega^+(x)$. -/
lemma mem_omegaLimit_of_tendsto_seq {X : Type*} [TopologicalSpace X]
    (ϕ : Flow T X) {x y : X} {h : ℕ → T} (hh_top : Tendsto h atTop atTop)
    (hh_lim : Tendsto (fun n : ℕ ↦ ϕ (h n) x) atTop (𝓝 y)) :
    y ∈ ω⁺ ϕ {x} := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently]
  intro U hU
  rw [Filter.frequently_atTop]
  intro L
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hh_lim hU)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (tendsto_atTop.mp hh_top L)
  exact ⟨h (max N₁ N₂), hN₂ _ (le_max_right N₁ N₂), hN₁ _ (le_max_left N₁ N₂)⟩

/-- Sequential extraction for elements of $\omega^+(x)$ in a metric space over `TimeAxis T`. -/
lemma exists_seq_tendsto_of_mem_omegaLimit {X : Type*} [MetricSpace X]
    (ϕ : Flow T X) {x y : X} (hy : y ∈ ω⁺ ϕ {x}) :
    ∃ h : ℕ → T, Tendsto h atTop atTop ∧
      Tendsto (fun n : ℕ ↦ ϕ (h n) x) atTop (𝓝 y) := by
  rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hy
  let b : ℕ → T := fun n ↦
    Classical.choose (TimeAxis.surj_nonneg (T := T) (n : ℝ) (Nat.cast_nonneg n))
  have hb : ∀ n : ℕ, TimeAxis.toReal (b n) = (n : ℝ) := fun n ↦
    Classical.choose_spec (TimeAxis.surj_nonneg (T := T) (n : ℝ) (Nat.cast_nonneg n))
  have hex : ∀ n : ℕ, ∃ t : T, b n ≤ t ∧ ϕ t x ∈ Metric.ball y (1 / ((n : ℝ) + 1)) := fun n ↦
    ((hy (Metric.ball y (1 / ((n : ℝ) + 1)))
      (Metric.ball_mem_nhds y (by positivity))).and_eventually
      (eventually_ge_atTop (b n))).exists.imp fun t ⟨ht_ball, ht_ge⟩ ↦ ⟨ht_ge, ht_ball⟩
  choose h hh_ge hh_ball using hex
  refine ⟨h, tendsto_atTop.mpr fun L ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := exists_nat_ge (TimeAxis.toReal L)
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    exact (TimeAxis.toReal_le_toReal.mp (by
      rw [hb n]; exact hN.trans (Nat.cast_le.mpr hn))).trans (hh_ge n)
  · obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ (hh_ball n).trans ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn_pos]
    have h1 : 1 / ε < (n : ℝ) + 1 := hN.trans (by exact_mod_cast Nat.lt_succ_of_le hn)
    have h2 := (div_lt_iff₀ hε).mp h1
    linarith

/-- Every open neighborhood of $\omega^+(x)$ is eventually entered by $\varphi(t, x)$ as
$t \to +\infty$ when $\overline{\mathcal{O}^+(x)}$ is compact. -/
lemma eventually_mem_of_isCompact_closure_omegaLimit_subset {X : Type*} [MetricSpace X]
    {ϕ : Flow T X} {x : X} (hlag : IsCompact (closure (ϕ.forwardOrbit x)))
    {W : Set X} (hWopen : IsOpen W) (hWsub : ω⁺ ϕ {x} ⊆ W) :
    ∀ᶠ t : T in atTop, ϕ t x ∈ W := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  obtain ⟨u₀, hu₀⟩ := exists_seq_tendsto_atTop_timeAxis (T := T)
  have hex : ∀ n : ℕ, ∃ t : T, max 0 (u₀ n) ≤ t ∧ ϕ t x ∉ W := fun n ↦ by
    obtain ⟨t, ht_notW, ht_ge⟩ :=
      (hnot.and_eventually (eventually_ge_atTop (max 0 (u₀ n)))).exists
    exact ⟨t, ht_ge, ht_notW⟩
  choose t ht_ge ht_notW using hex
  have ht_nonneg : ∀ n : ℕ, 0 ≤ t n := fun n ↦ (le_max_left _ _).trans (ht_ge n)
  have ht_top : Tendsto t atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (le_max_right _ _).trans (ht_ge n)) hu₀
  obtain ⟨y, _, θ, hθ_mono, hy_lim⟩ :=
    hlag.tendsto_subseq (fun n ↦ subset_closure ⟨⟨t n, ht_nonneg n⟩, rfl⟩)
  have hy_mem : y ∈ ω⁺ ϕ {x} :=
    mem_omegaLimit_of_tendsto_seq ϕ (ht_top.comp hθ_mono.tendsto_atTop) hy_lim
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hy_lim.eventually (hWopen.mem_nhds (hWsub hy_mem)))
  exact ht_notW (θ K) (hK K le_rfl)

/-- Forward $\omega$-limit sets of continuous flows over `TimeAxis T` are flow-invariant. -/
lemma isInvariant_omegaLimit_timeAxis {X : Type*} [TopologicalSpace X]
    (ϕ : Flow T X) (s : Set X) :
    IsInvariant ϕ (ω⁺ ϕ s) := by
  refine Flow.isInvariant_omegaLimit atTop ϕ s fun t ↦ tendsto_atTop.mpr fun b ↦ ?_
  obtain ⟨c, hc⟩ := timeAxis_shift_reaches t b
  refine eventually_atTop.mpr ⟨c, fun s' hs' ↦ ?_⟩
  rw [add_comm t s']
  exact hc.trans (add_le_add_left hs' t)

/-- For any element $\psi$ of a compact minimal set $\Omega$ of a continuous flow over `TimeAxis T`,
$\omega^+(\psi) = \Omega$. -/
theorem omegaLimit_eq_of_mem_isMinimalSet {X : Type*} [MetricSpace X]
    {ϕ : Flow T X} {Ω : Set X} (hΩ_min : ϕ.IsMinimalSet Ω) (hΩ_cpt : IsCompact Ω)
    {ψ : X} (hψ : ψ ∈ Ω) :
    ω⁺ ϕ {ψ} = Ω := by
  have hforb_sub : closure (ϕ.forwardOrbit ψ) ⊆ Ω :=
    closure_minimal (by rintro _ ⟨⟨t, _⟩, rfl⟩; exact hΩ_min.isInvariant t hψ) hΩ_min.isClosed
  have hlag : IsCompact (closure (ϕ.forwardOrbit ψ)) :=
    hΩ_cpt.of_isClosed_subset isClosed_closure hforb_sub
  have hω_sub : ω⁺ ϕ {ψ} ⊆ Ω :=
    (omegaLimit_subset_closure_image2 atTop ϕ {ψ} (Ici_mem_atTop 0)).trans
      ((closure_mono (by rintro _ ⟨t, ht, y, rfl, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩)).trans hforb_sub)
  exact hΩ_min.eq_of_subset hω_sub (isClosed_omegaLimit atTop ϕ {ψ})
    (Flow.nonempty_omegaLimit_atTop_of_isCompact_closure hlag)
    (isInvariant_omegaLimit_timeAxis ϕ {ψ})

/-- Every element $\psi$ of a compact minimal set $\Omega$ of a continuous flow over `TimeAxis T`
is recurrent (`Flow.IsRecurrentPt`) with $\overline{\mathcal{O}(\psi)} = \Omega$. -/
theorem isRecurrentPt_of_mem_isMinimalSet {X : Type*} [MetricSpace X]
    {ϕ : Flow T X} {Ω : Set X} (hΩ_min : ϕ.IsMinimalSet Ω) (hΩ_cpt : IsCompact Ω)
    {ψ : X} (hψ : ψ ∈ Ω) :
    ϕ.IsRecurrentPt ψ ∧ closure (ϕ.orbit ψ) = Ω := by
  classical
  have horb_eq : closure (ϕ.orbit ψ) = Ω := hΩ_min.closure_orbit_eq hψ
  refine ⟨⟨fun ε hε ↦ ?_, horb_eq ▸ hΩ_cpt⟩, horb_eq⟩
  have hret_ex : ∀ y ∈ Ω, ∃ t : T, 0 ≤ t ∧ dist (ϕ t y) ψ < ε / 2 := fun y hy ↦ by
    have hψ_ω : ψ ∈ ω⁺ ϕ {y} := (omegaLimit_eq_of_mem_isMinimalSet hΩ_min hΩ_cpt hy).symm ▸ hψ
    rw [mem_omegaLimit_singleton_iff_mapClusterPt, mapClusterPt_iff_frequently] at hψ_ω
    obtain ⟨t, ht_ball, ht0⟩ :=
      ((hψ_ω (Metric.ball ψ (ε / 2))
        (Metric.ball_mem_nhds ψ (half_pos hε))).and_eventually (eventually_ge_atTop (0 : T))).exists
    exact ⟨t, ht0, ht_ball⟩
  let t_of : X → T := fun y ↦ if hy : y ∈ Ω then Classical.choose (hret_ex y hy) else 0
  have ht_spec : ∀ y (hy : y ∈ Ω), 0 ≤ t_of y ∧ dist (ϕ (t_of y) y) ψ < ε / 2 := fun y hy ↦ by
    have heq : t_of y = Classical.choose (hret_ex y hy) := by dsimp [t_of]; rw [dite_eq_left hy]
    rw [heq]; exact Classical.choose_spec (hret_ex y hy)
  obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ := hΩ_cpt.elim_finite_subcover_image
    (fun y _ ↦ Metric.isOpen_ball.preimage (ϕ.continuous_toFun (t_of y)))
    (fun y hy ↦ mem_iUnion₂.mpr ⟨y, hy, (ht_spec y hy).2⟩)
  let Fs : Finset X := hF_fin.toFinset
  have hFs_ne : Fs.Nonempty := by
    obtain ⟨y, hyF, _⟩ := mem_iUnion₂.mp (hF_cov hψ)
    exact ⟨y, hF_fin.mem_toFinset.mpr hyF⟩
  let M : ℝ := Fs.sup' hFs_ne (fun y ↦ TimeAxis.toReal (t_of y)) + 1
  have hM_pos : 0 < M := by
    obtain ⟨y₀, hy₀Fs⟩ := hFs_ne
    have h0 : 0 ≤ TimeAxis.toReal (t_of y₀) := by
      rw [← TimeAxis.toReal_zero (T := T)]
      exact TimeAxis.toReal_le_toReal.mpr (ht_spec y₀ (hF_sub (hF_fin.mem_toFinset.mp hy₀Fs))).1
    have hle := Finset.le_sup' (fun y ↦ TimeAxis.toReal (t_of y)) hy₀Fs
    dsimp [M]; linarith
  obtain ⟨l, hl_eq⟩ := TimeAxis.surj_nonneg (T := T) M hM_pos.le
  refine ⟨l, TimeAxis.toReal_lt_toReal.mp (by rw [TimeAxis.toReal_zero, hl_eq]; exact hM_pos),
    fun a ↦ ?_⟩
  obtain ⟨y, hyF, ha_mem⟩ := mem_iUnion₂.mp (hF_cov (hΩ_min.isInvariant a hψ))
  have ht_le : t_of y ≤ l := TimeAxis.toReal_le_toReal.mp (by
    have hle := Finset.le_sup' (fun z ↦ TimeAxis.toReal (t_of z)) (hF_fin.mem_toFinset.mpr hyF)
    rw [hl_eq]; dsimp [M]; linarith)
  refine ⟨a + t_of y, ⟨le_add_of_nonneg_right (ht_spec y (hF_sub hyF)).1,
    add_le_add_right ht_le a⟩, ?_⟩
  change dist (ϕ (a + t_of y) ψ) ψ < ε
  rw [add_comm a (t_of y), ϕ.map_add]
  exact (ha_mem : dist (ϕ (t_of y) (ϕ a ψ)) ψ < ε / 2).trans (half_lt_self hε)

/-- Product of two motions with compact forward-orbit closures has compact forward-orbit
closure. -/
lemma isCompact_closure_forwardOrbit_prodFlow
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    {ϕ₁ : Flow T X} {ϕ₂ : Flow T Y} {x₁ : X} {x₂ : Y}
    (h₁ : IsCompact (closure (ϕ₁.forwardOrbit x₁)))
    (h₂ : IsCompact (closure (ϕ₂.forwardOrbit x₂))) :
    IsCompact (closure ((prodFlow ϕ₁ ϕ₂).forwardOrbit (x₁, x₂))) := by
  refine (h₁.prod h₂).of_isClosed_subset isClosed_closure (closure_minimal ?_ (h₁.prod h₂).isClosed)
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  exact ⟨subset_closure ⟨⟨t, ht⟩, rfl⟩, subset_closure ⟨⟨t, ht⟩, rfl⟩⟩

private lemma exists_seq_tendsto_of_mem_omegaLimit_continuousMap
    {E : Type*} [NormedAddCommGroup E] {F Φ : C(T, E)}
    (hΦ : Φ ∈ ω⁺ continuousMapShiftFlow {F}) :
    ∃ h : ℕ → T, Tendsto h atTop atTop ∧
      Tendsto (fun n : ℕ ↦ continuousMapShiftFlow (h n) F) atTop (𝓝 Φ) :=
  @exists_seq_tendsto_of_mem_omegaLimit T _ C(T, E) (continuousMapMetricSpace T E)
    continuousMapShiftFlow F Φ hΦ

private lemma mem_omegaLimit_prodFlow_continuousMap
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ} [Fact (1 ≤ p)]
    {F : C(T, E)} {φ : LocLp E p T} (hlag : LocLp.shiftFlow.IsPosLagrangeStable φ)
    {Φ : C(T, E)} (hΦ : Φ ∈ ω⁺ continuousMapShiftFlow {F}) :
    ∃ ψ : LocLp E p T, (Φ, ψ) ∈ ω⁺ (prodFlow continuousMapShiftFlow
      (LocLp.shiftFlow (E := E) (p := p) (T := T))) {(F, φ)} := by
  obtain ⟨h, hh_top, hh_lim⟩ := exists_seq_tendsto_of_mem_omegaLimit_continuousMap hΦ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hh_top (0 : T))
  let h' : ℕ → T := fun k ↦ h (k + N)
  have hh'_top : Tendsto h' atTop atTop := hh_top.comp (tendsto_add_atTop_nat N)
  have hh'_lim : Tendsto (fun k ↦ continuousMapShiftFlow (h' k) F) atTop (𝓝 Φ) :=
    hh_lim.comp (tendsto_add_atTop_nat N)
  obtain ⟨ψ, _, θ, hθ_mono, hψ_lim⟩ :=
    hlag.tendsto_subseq (fun k ↦ subset_closure ⟨⟨h' k, hN (k + N) (Nat.le_add_left N k)⟩, rfl⟩)
  refine ⟨ψ, mem_omegaLimit_of_tendsto_seq (prodFlow continuousMapShiftFlow LocLp.shiftFlow)
    (hh'_top.comp hθ_mono.tendsto_atTop) ?_⟩
  exact (hh'_lim.comp hθ_mono.tendsto_atTop).prodMk_nhds hψ_lim

section CocycleSection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p : ℝ} [Fact (1 ≤ p)]

/-- Under the hypotheses of Theorem `thIC2`, every element $(\Phi, \psi)$ of the forward
$\omega$-limit set of $(F, \varphi)$ in `prodFlow continuousMapShiftFlow LocLp.shiftFlow`
satisfies $\Phi(t) = \Phi(0) + \int_0^t \psi(s)\,ds$, has precompact range, and satisfies
$\psi \in \omega^+(\varphi)$. -/
theorem isPrimitive_of_mem_omegaLimit_prodFlow
    {φ : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral φ 0 t)
    (hFcpt : IsCompact (closure (range F)))
    {Φ : C(T, E)} {ψ : LocLp E p T}
    (hmem : (Φ, ψ) ∈ ω⁺ (prodFlow continuousMapShiftFlow
      (LocLp.shiftFlow (E := E) (p := p) (T := T))) {(F, φ)}) :
    (∀ t : T, Φ t = Φ 0 + LocLp.intervalIntegral ψ 0 t) ∧
      IsCompact (closure (range Φ)) ∧
      ψ ∈ ω⁺ LocLp.shiftFlow {φ} := by
  let π : Flow T (C(T, E) × LocLp E p T) :=
    prodFlow continuousMapShiftFlow (LocLp.shiftFlow (E := E) (p := p) (T := T))
  obtain ⟨h, hh_top, hh_lim⟩ := @exists_seq_tendsto_of_mem_omegaLimit T _ (C(T, E) × LocLp E p T)
    (@Prod.metricSpaceMax _ _ (continuousMapMetricSpace T E) _) π (F, φ) (Φ, ψ) hmem
  have hΦ_lim : Tendsto (fun n : ℕ ↦ continuousMapTranslate (h n) F) atTop (𝓝 Φ) :=
    continuous_fst.continuousAt.tendsto.comp hh_lim
  have hψ_lim : Tendsto (fun n : ℕ ↦ LocLp.translate (h n) φ) atTop (𝓝 ψ) :=
    continuous_snd.continuousAt.tendsto.comp hh_lim
  have hu : IsMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id E) φ F :=
    (isMildSolution_id_iff_primitive φ F).mpr hprim
  have hΦ_sol : IsMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id E) ψ Φ :=
    mildSolution_limit_isMildSolution (TauCeti.Semigroups.StronglyContinuousSemigroup.id E)
      hψ_lim (fun n ↦ hu.translate (h n)) tendsto_id hΦ_lim
  have hΦ_cpt : IsCompact (closure (range Φ)) := by
    refine hFcpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hFcpt.isClosed)
    rintro _ ⟨t, rfl⟩
    have hev : Tendsto (fun n : ℕ ↦ F (t + h n)) atTop (𝓝 (Φ t)) :=
      (continuous_eval_const t).continuousAt.tendsto.comp hΦ_lim
    exact isClosed_closure.mem_of_tendsto hev
      (Eventually.of_forall fun n ↦ subset_closure ⟨t + h n, rfl⟩)
  exact ⟨(isMildSolution_id_iff_primitive ψ Φ).mp hΦ_sol, hΦ_cpt,
    mem_omegaLimit_of_tendsto_seq LocLp.shiftFlow hh_top hψ_lim⟩

/-- Existence of a continuous cocycle section $\nu \colon \omega^+(\varphi) \to E$ representing
every element $(\Phi, \psi) \in \omega^+((F, \varphi))$ via
$\Phi(t) = \nu(\psi^t) + \Phi(0) - \nu(\psi)$ (proof of Theorem `thIC2`, equation `(eqMRAP6)`). -/
theorem exists_cocycleSection_omegaLimit_prodFlow
    {φ : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral φ 0 t)
    (hlag : LocLp.shiftFlow.IsPosLagrangeStable φ)
    (hΩ_min : LocLp.shiftFlow.IsMinimalSet (ω⁺ LocLp.shiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F))) :
    ∃ ν : ω⁺ (LocLp.shiftFlow (E := E) (p := p) (T := T)) {φ} → E,
      Continuous ν ∧
      ∀ (Φ : C(T, E)) (ψ : ω⁺ (LocLp.shiftFlow (E := E) (p := p) (T := T)) {φ}),
        (Φ, ψ.1) ∈ ω⁺ (prodFlow continuousMapShiftFlow
          (LocLp.shiftFlow (E := E) (p := p) (T := T))) {(F, φ)} →
        ∀ t : T,
          Φ t = ν ⟨LocLp.translate t ψ.1,
            isInvariant_omegaLimit_timeAxis LocLp.shiftFlow {φ} t ψ.2⟩ + Φ 0 - ν ψ := by
  obtain ⟨⟨Φ₀, ψ₀⟩, h₀_mem⟩ := Flow.nonempty_omegaLimit_atTop_of_isCompact_closure
    (isCompact_closure_forwardOrbit_prodFlow
      (isPosLagrangeStable_primitive hprim hlag hFcpt) hlag)
  obtain ⟨hΦ₀_prim, hΦ₀_cpt, hψ₀_ω⟩ :=
    isPrimitive_of_mem_omegaLimit_prodFlow hprim hFcpt h₀_mem
  obtain ⟨hψ₀_rec, hψ₀_orb⟩ := isRecurrentPt_of_mem_isMinimalSet hΩ_min
    (Flow.isCompact_omegaLimit_atTop_of_isCompact_closure hlag) hψ₀_ω
  obtain ⟨ν₀, hν₀_cont, _, hν₀_cocycle⟩ :=
    exists_continuous_cocycleSection_of_isRecurrentPt hΦ₀_prim hΦ₀_cpt hψ₀_rec
  let emb : ω⁺ (LocLp.shiftFlow (E := E) (p := p) (T := T)) {φ} →
      closure (LocLp.shiftFlow.orbit ψ₀) := fun ψ ↦ ⟨ψ.1, hψ₀_orb.symm ▸ ψ.2⟩
  refine ⟨fun ψ ↦ ν₀ (emb ψ), hν₀_cont.comp (continuous_subtype_val.subtype_mk _),
    fun Φ ψ hmem t ↦ ?_⟩
  obtain ⟨hΦ_prim, _, _⟩ := isPrimitive_of_mem_omegaLimit_prodFlow hprim hFcpt hmem
  rw [hΦ_prim t, eq_sub_of_add_eq' (hν₀_cocycle t (emb ψ))]; abel

end CocycleSection

end MinimalOmegaLimitHelpers

/-! ### Main Integration Theorem (`thIC2`) -/

section StepanovRemoteAlmostPeriodicIntegration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {p : ℝ} [Fact (1 ≤ p)] {T : Type*} [TimeAxis T]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private lemma exists_norm_sub_lt_of_uniform_ptwise (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ Φ₁ Φ₂ : C(T, E),
      (∀ s : T, ‖Φ₁ s - Φ₂ s‖ < δ) → @dist _ (continuousMapMetricSpace T E).toDist Φ₁ Φ₂ < ε := by
  let mC : MetricSpace C(T, E) := continuousMapMetricSpace T E
  obtain ⟨K, V, _, hV_unif, hsub⟩ :=
    (ContinuousMap.mem_compactConvergence_entourage_iff
      {fg : C(T, E) × C(T, E) | @dist _ mC.toDist fg.1 fg.2 < ε}).mp
      (@Metric.dist_mem_uniformity _ mC.toPseudoMetricSpace ε hε)
  obtain ⟨δ, hδpos, hδV⟩ := Metric.mem_uniformity_dist.mp hV_unif
  refine ⟨δ, hδpos, fun Φ₁ Φ₂ hpt ↦ hsub (a := (Φ₁, Φ₂)) fun x _ ↦ hδV ?_⟩
  rw [dist_eq_norm]; exact hpt x

/-- Under the hypotheses of Theorem `thIC2` with $S^p$ remotely almost periodic $\varphi$, the
forward $\omega$-limit set $\omega^+(F)$ is equi-almost periodic in `continuousMapShiftFlow` and
uniformly Bohr almost periodic in the supremum norm on $T$. -/
private theorem isEquiAlmostPeriodic_omegaLimit_primitive
    {φ : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral φ 0 t)
    (hlag : LocLp.shiftFlow.IsPosLagrangeStable φ)
    (hΩ_min : LocLp.shiftFlow.IsMinimalSet (ω⁺ LocLp.shiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F)))
    (hrap : IsSpRemotelyAlmostPeriodic φ) :
    (∀ ε : ℝ, 0 < ε →
      {τ : T | ∀ (t : T) (Φ : C(T, E)),
        Φ ∈ ω⁺ continuousMapShiftFlow {F} → ‖Φ (t + τ) - Φ t‖ < ε}.IsRelativelyDense) ∧
    @Flow.IsEquiAlmostPeriodic T C(T, E) _ (continuousMapMetricSpace T E) _ _
      continuousMapShiftFlow (ω⁺ continuousMapShiftFlow {F}) := by
  classical
  obtain ⟨ν, hν_cont, hν_rep⟩ :=
    exists_cocycleSection_omegaLimit_prodFlow hprim hlag hΩ_min hFcpt
  let f : LocLp E p T → E := fun ψ ↦ if h : ψ ∈ ω⁺ LocLp.shiftFlow {φ} then ν ⟨ψ, h⟩ else 0
  have hf_eq : ∀ (ψ : LocLp E p T) (h : ψ ∈ ω⁺ LocLp.shiftFlow {φ}), f ψ = ν ⟨ψ, h⟩ :=
    fun _ h ↦ by dsimp [f]; rw [dite_eq_left h]
  have hf_cont : ContinuousOn f (ω⁺ LocLp.shiftFlow {φ}) :=
    continuousOn_iff_continuous_domRestrict.mpr (by
      convert hν_cont using 1; ext ⟨ψ, hψ⟩; exact hf_eq ψ hψ)
  have hf_uc : UniformContinuousOn f (ω⁺ LocLp.shiftFlow {φ}) :=
    (Flow.isCompact_omegaLimit_atTop_of_isCompact_closure hlag).uniformContinuousOn_of_continuous
      hf_cont
  have hΩ_equi : LocLp.shiftFlow.IsEquiAlmostPeriodic (ω⁺ LocLp.shiftFlow {φ}) :=
    (isSpRemotelyAlmostPeriodic_iff_isEquiAlmostPeriodic_omegaLimit hlag).mp hrap
  have hptwise : ∀ ε : ℝ, 0 < ε →
      {τ : T | ∀ (t : T) (Φ : C(T, E)),
        Φ ∈ ω⁺ continuousMapShiftFlow {F} → ‖Φ (t + τ) - Φ t‖ < ε}.IsRelativelyDense := by
    intro ε hε
    obtain ⟨δ, hδpos, hδunif⟩ := Metric.uniformContinuousOn_iff.mp hf_uc ε hε
    refine (hΩ_equi δ hδpos).mono fun τ hτ t Φ hΦ ↦ ?_
    obtain ⟨ψ, hmem⟩ := mem_omegaLimit_prodFlow_continuousMap hlag hΦ
    obtain ⟨_, _, hψ_ω⟩ := isPrimitive_of_mem_omegaLimit_prodFlow hprim hFcpt hmem
    have hψ_t := isInvariant_omegaLimit_timeAxis LocLp.shiftFlow {φ} t hψ_ω
    have hψ_tτ := isInvariant_omegaLimit_timeAxis LocLp.shiftFlow {φ} (t + τ) hψ_ω
    have hdiff : Φ (t + τ) - Φ t = f (LocLp.translate (t + τ) ψ) - f (LocLp.translate t ψ) := by
      rw [hf_eq (LocLp.translate (t + τ) ψ) hψ_tτ, hf_eq (LocLp.translate t ψ) hψ_t,
        hν_rep Φ ⟨ψ, hψ_ω⟩ hmem (t + τ), hν_rep Φ ⟨ψ, hψ_ω⟩ hmem t]; abel
    have hτ' : dist (LocLp.translate (t + τ) ψ) (LocLp.translate t ψ) < δ := by
      have h0 := hτ t ψ hψ_ω; rw [LocLp.shiftFlow_apply, LocLp.shiftFlow_apply] at h0; exact h0
    rw [hdiff, ← dist_eq_norm]
    exact hδunif (LocLp.translate (t + τ) ψ) hψ_tτ (LocLp.translate t ψ) hψ_t hτ'
  refine ⟨hptwise, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδpos, hδdist⟩ := exists_norm_sub_lt_of_uniform_ptwise (T := T) (E := E) ε hε
  refine (hptwise δ hδpos).mono fun τ hτ t Φ hΦ ↦ hδdist _ _ fun s ↦ ?_
  rw [continuousMapShiftFlow_apply_eq, continuousMapShiftFlow_apply_eq,
    continuousMapTranslate_apply, continuousMapTranslate_apply, ← add_assoc]
  exact hτ (s + t) Φ hΦ

/-- **Theorem `thIC2` (remotely almost periodic case)**: if $\varphi \in L^p_{\mathrm{loc}}(T, E)$
is positively Lagrange stable and $S^p$ remotely almost periodic with minimal forward
$\omega$-limit set $\omega^+(\varphi)$, and $F \in C(T, E)$ is a precompact primitive of
$\varphi$, then $F$ is Bohr remotely almost periodic. -/
theorem isContinuousRemotelyAlmostPeriodic_primitive_of_isMinimalSet_omegaLimit
    {φ : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral φ 0 t)
    (hlag : LocLp.shiftFlow.IsPosLagrangeStable φ)
    (hΩ_min : LocLp.shiftFlow.IsMinimalSet (ω⁺ LocLp.shiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F)))
    (hrap : IsSpRemotelyAlmostPeriodic φ) :
    IsContinuousRemotelyAlmostPeriodic F ∧
      @Flow.IsRemotelyAlmostPeriodicPt T C(T, E) _ (continuousMapMetricSpace T E) _ _
        continuousMapShiftFlow F := by
  have hFlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit F)) :=
    isPosLagrangeStable_primitive hprim hlag hFcpt
  obtain ⟨hptwise, hequi⟩ :=
    isEquiAlmostPeriodic_omegaLimit_primitive hprim hlag hΩ_min hFcpt hrap
  refine ⟨fun ε hε ↦ ?_,
    (@Flow.isRemotelyAlmostPeriodicPt_iff_isEquiAlmostPeriodic_omegaLimit
      T C(T, E) _ (continuousMapMetricSpace T E) _ _ _ continuousMapShiftFlow F
      hFlag timeAxis_shift_reaches).mpr hequi⟩
  refine (hptwise (ε / 2) (half_pos hε)).mono fun τ hτ ↦ ?_
  let W : Set C(T, E) := {Φ : C(T, E) | ‖Φ τ - Φ 0‖ < ε}
  have hWopen : IsOpen W := isOpen_lt
    (((continuous_eval_const τ).sub (continuous_eval_const (0 : T))).norm) continuous_const
  have hWsub : ω⁺ continuousMapShiftFlow {F} ⊆ W := fun Φ hΦ ↦ by
    have h0 := hτ 0 Φ hΦ; rw [zero_add] at h0; exact h0.trans (half_lt_self hε)
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (@eventually_mem_of_isCompact_closure_omegaLimit_subset T _ C(T, E)
      (continuousMapMetricSpace T E) continuousMapShiftFlow F hFlag W hWopen hWsub)
  refine ⟨L, fun t ht ↦ ?_⟩
  have hm : continuousMapShiftFlow t F ∈ W := hL t ht
  rw [continuousMapShiftFlow_apply_eq] at hm
  change ‖F (τ + t) - F (0 + t)‖ < ε at hm
  rw [zero_add, add_comm τ t] at hm; exact hm

/-- **Theorem `thIC2` (remotely $\tau$-periodic case)**: if $\varphi \in L^p_{\mathrm{loc}}(T, E)$
is positively Lagrange stable and $S^p$ remotely $\tau$-periodic with minimal forward
$\omega$-limit set $\omega^+(\varphi)$, and $F \in C(T, E)$ is a precompact primitive of
$\varphi$, then $F$ is remotely $\tau$-periodic. -/
theorem isContinuousRemotelyPeriodic_primitive_of_isMinimalSet_omegaLimit
    {φ : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral φ 0 t)
    (hlag : LocLp.shiftFlow.IsPosLagrangeStable φ)
    (hΩ_min : LocLp.shiftFlow.IsMinimalSet (ω⁺ LocLp.shiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F)))
    {τ : T} (hper : IsSpRemotelyPeriodic τ φ) :
    IsContinuousRemotelyPeriodic τ F ∧
      @Flow.IsRemotelyPeriodicPt T C(T, E) _ (continuousMapMetricSpace T E) _ _
        continuousMapShiftFlow τ F := by
  have hFlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit F)) :=
    isPosLagrangeStable_primitive hprim hlag hFcpt
  obtain ⟨ν, _, hν_rep⟩ := exists_cocycleSection_omegaLimit_prodFlow hprim hlag hΩ_min hFcpt
  have hω_per : ∀ ψ ∈ ω⁺ LocLp.shiftFlow {φ}, LocLp.translate τ ψ = ψ :=
    (LocLp.shiftFlow.isRemotelyPeriodicPt_iff_forall_mem_omegaLimit hlag hper.1).mp
      ((isSpRemotelyPeriodic_iff_flow φ).mp hper)
  have hω_F_per : ∀ Φ ∈ ω⁺ continuousMapShiftFlow {F}, continuousMapShiftFlow τ Φ = Φ := by
    intro Φ hΦ
    obtain ⟨ψ, hmem⟩ := mem_omegaLimit_prodFlow_continuousMap hlag hΦ
    obtain ⟨_, _, hψ_ω⟩ := isPrimitive_of_mem_omegaLimit_prodFlow hprim hFcpt hmem
    rw [continuousMapShiftFlow_apply_eq]; ext s
    have h1 := hν_rep Φ ⟨ψ, hψ_ω⟩ hmem (s + τ)
    have h2 := hν_rep Φ ⟨ψ, hψ_ω⟩ hmem s
    have hsh : LocLp.translate (s + τ) ψ = LocLp.translate s ψ := by
      rw [LocLp.translate_add, hω_per ψ hψ_ω]
    have hsub_eq :
        (⟨LocLp.translate (s + τ) ψ,
          isInvariant_omegaLimit_timeAxis LocLp.shiftFlow {φ} (s + τ) hψ_ω⟩ :
            ω⁺ (LocLp.shiftFlow (E := E) (p := p) (T := T)) {φ}) =
        ⟨LocLp.translate s ψ,
          isInvariant_omegaLimit_timeAxis LocLp.shiftFlow {φ} s hψ_ω⟩ :=
      Subtype.ext hsh
    rw [continuousMapTranslate_apply, h1, h2, hsub_eq]
  refine ⟨⟨hper.1, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩,
    (@Flow.isRemotelyPeriodicPt_iff_forall_mem_omegaLimit
      T C(T, E) _ (continuousMapMetricSpace T E) _ _ _ continuousMapShiftFlow F
      hFlag τ hper.1).mpr hω_F_per⟩
  let W : Set C(T, E) := {Φ : C(T, E) | ‖Φ τ - Φ 0‖ < ε}
  have hWopen : IsOpen W := isOpen_lt
    (((continuous_eval_const τ).sub (continuous_eval_const (0 : T))).norm) continuous_const
  have hWsub : ω⁺ continuousMapShiftFlow {F} ⊆ W := fun Φ hΦ ↦ by
    have h0 := congrArg (fun g : C(T, E) ↦ g 0) (hω_F_per Φ hΦ)
    rw [continuousMapShiftFlow_apply_eq] at h0
    have hfix : Φ τ = Φ 0 := by simpa [continuousMapTranslate_apply] using h0
    simp [W, hfix, hε]
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    (@eventually_mem_of_isCompact_closure_omegaLimit_subset T _ C(T, E)
      (continuousMapMetricSpace T E) continuousMapShiftFlow F hFlag W hWopen hWsub)
  refine ⟨L, fun t ht ↦ ?_⟩
  have hm : continuousMapShiftFlow t F ∈ W := hL t ht
  rw [continuousMapShiftFlow_apply_eq] at hm
  change ‖F (τ + t) - F (0 + t)‖ < ε at hm
  rw [zero_add, add_comm τ t] at hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]; exact hm

/-- **Theorem `thIC2` (remotely stationary case)**: if $\varphi \in L^p_{\mathrm{loc}}(T, E)$
is positively Lagrange stable and $S^p$ remotely stationary with minimal forward
$\omega$-limit set $\omega^+(\varphi)$, and $F \in C(T, E)$ is a precompact primitive of
$\varphi$, then $F$ is remotely stationary. -/
theorem isContinuousRemotelyStationary_primitive_of_isMinimalSet_omegaLimit
    {φ : LocLp E p T} {F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + LocLp.intervalIntegral φ 0 t)
    (hlag : LocLp.shiftFlow.IsPosLagrangeStable φ)
    (hΩ_min : LocLp.shiftFlow.IsMinimalSet (ω⁺ LocLp.shiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F))) (hst : IsSpRemotelyStationary φ) :
    IsContinuousRemotelyStationary F ∧
      @Flow.IsRemotelyStationaryPt T C(T, E) _ (continuousMapMetricSpace T E) _ _
        continuousMapShiftFlow F :=
  ⟨fun τ hτ ↦ (isContinuousRemotelyPeriodic_primitive_of_isMinimalSet_omegaLimit
      hprim hlag hΩ_min hFcpt (hst τ hτ)).1,
    fun τ hτ ↦ (isContinuousRemotelyPeriodic_primitive_of_isMinimalSet_omegaLimit
      hprim hlag hΩ_min hFcpt (hst τ hτ)).2⟩

end StepanovRemoteAlmostPeriodicIntegration

/-! ### Continuous-to-$L^1_{\mathrm{loc}}$ Bridge and Corollary `corIC1` -/

section ContinuousRemoteAlmostPeriodicIntegration

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {T : Type*} [TimeAxis T]

local instance instFactOneLeOneIntegration : Fact (1 ≤ (1 : ℝ)) := ⟨le_rfl⟩

omit [CompleteSpace E] in
/-- Shift-equivariance of `ContinuousMap.toLocLp p` between `continuousMapShiftFlow` and
`LocLp.shiftFlow`. -/
lemma shiftFlow_toLocLp (p : ℝ) [Fact (1 ≤ p)] (h : T) (φ : C(T, E)) :
    LocLp.shiftFlow h (ContinuousMap.toLocLp p φ) =
      ContinuousMap.toLocLp p (continuousMapShiftFlow h φ) :=
  ContinuousMap.translate_toLocLp p h φ

omit [CompleteSpace E] in
/-- Positive Lagrange stability is preserved by `ContinuousMap.toLocLp p`. -/
theorem isPosLagrangeStable_toLocLp (p : ℝ) [Fact (1 ≤ p)] {φ : C(T, E)}
    (hlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit φ))) :
    LocLp.shiftFlow.IsPosLagrangeStable (ContinuousMap.toLocLp p φ) := by
  have himg_cpt : IsCompact
      (ContinuousMap.toLocLp p '' closure (continuousMapShiftFlow.forwardOrbit φ)) :=
    hlag.image (ContinuousMap.continuous_toLocLp p)
  refine himg_cpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ himg_cpt.isClosed)
  rintro _ ⟨⟨t, ht⟩, rfl⟩
  exact ⟨continuousMapShiftFlow t φ, subset_closure ⟨⟨t, ht⟩, rfl⟩,
    (shiftFlow_toLocLp p t φ).symm⟩

omit [CompleteSpace E] in
/-- Exact image formula for $\omega^+$ under `ContinuousMap.toLocLp p` for positively Lagrange
stable continuous functions. -/
theorem omegaLimit_toLocLp_eq (p : ℝ) [Fact (1 ≤ p)] {φ : C(T, E)}
    (hlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit φ))) :
    ω⁺ LocLp.shiftFlow {ContinuousMap.toLocLp p φ} =
      ContinuousMap.toLocLp p '' ω⁺ continuousMapShiftFlow {φ} := by
  have _ : LocallyCompactSpace T := TimeAxis.isClosedEmbedding_toReal.locallyCompactSpace
  have _ : SecondCountableTopology T := TimeAxis.isClosedEmbedding_toReal.secondCountableTopology
  have _ : FirstCountableTopology C(T, E) := UniformSpace.firstCountableTopology C(T, E)
  ext g; simp only [mem_image]
  refine ⟨fun hg ↦ ?_, ?_⟩
  · obtain ⟨h, hh_top, hh_lim⟩ := exists_seq_tendsto_of_mem_omegaLimit LocLp.shiftFlow hg
    obtain ⟨N, hN⟩ := eventually_atTop.mp (tendsto_atTop.mp hh_top (0 : T))
    let h' : ℕ → T := fun k ↦ h (k + N)
    have hh'_top : Tendsto h' atTop atTop := hh_top.comp (tendsto_add_atTop_nat N)
    have hh'_lim : Tendsto (fun k ↦ LocLp.shiftFlow (h' k) (ContinuousMap.toLocLp p φ))
        atTop (𝓝 g) := hh_lim.comp (tendsto_add_atTop_nat N)
    obtain ⟨ψ, _, θ, hθ_mono, hψ_lim⟩ :=
      hlag.tendsto_subseq (fun k ↦ subset_closure ⟨⟨h' k, hN (k + N) (Nat.le_add_left N k)⟩, rfl⟩)
    have hψ_lim' : Tendsto (fun k ↦ continuousMapShiftFlow (h' (θ k)) φ) atTop (𝓝 ψ) := hψ_lim
    have hg_lim : Tendsto (fun k ↦ LocLp.shiftFlow (h' (θ k)) (ContinuousMap.toLocLp p φ))
        atTop (𝓝 (ContinuousMap.toLocLp p ψ)) := by
      simpa only [Function.comp_def, shiftFlow_toLocLp] using
        ((ContinuousMap.continuous_toLocLp p).tendsto ψ).comp hψ_lim'
    exact ⟨ψ, mem_omegaLimit_of_tendsto_seq continuousMapShiftFlow
      (hh'_top.comp hθ_mono.tendsto_atTop) hψ_lim',
      tendsto_nhds_unique hg_lim (hh'_lim.comp hθ_mono.tendsto_atTop)⟩
  · rintro ⟨ψ, hψ, rfl⟩
    obtain ⟨h, hh_top, hh_lim⟩ := exists_seq_tendsto_of_mem_omegaLimit_continuousMap hψ
    refine mem_omegaLimit_of_tendsto_seq LocLp.shiftFlow hh_top ?_
    simpa only [Function.comp_def, shiftFlow_toLocLp] using
      ((ContinuousMap.continuous_toLocLp p).tendsto ψ).comp hh_lim

omit [CompleteSpace E] in
/-- Minimality of $\omega^+$ is preserved by `ContinuousMap.toLocLp p` for positively Lagrange
stable continuous functions. -/
theorem isMinimalSet_omegaLimit_toLocLp (p : ℝ) [Fact (1 ≤ p)] {φ : C(T, E)}
    (hlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit φ)))
    (hω_min : continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {φ})) :
    LocLp.shiftFlow.IsMinimalSet (ω⁺ LocLp.shiftFlow {ContinuousMap.toLocLp p φ}) := by
  refine ⟨isClosed_omegaLimit atTop LocLp.shiftFlow {ContinuousMap.toLocLp p φ}, ?_,
    isInvariant_omegaLimit_timeAxis LocLp.shiftFlow {ContinuousMap.toLocLp p φ},
    fun N hNsub hNcl hNne hNinv ↦ ?_⟩
  · rw [omegaLimit_toLocLp_eq p hlag]; exact hω_min.nonempty.image (ContinuousMap.toLocLp p)
  · let M : Set C(T, E) := (ContinuousMap.toLocLp p) ⁻¹' N ∩ ω⁺ continuousMapShiftFlow {φ}
    have hM_cl : IsClosed M :=
      (hNcl.preimage (ContinuousMap.continuous_toLocLp p)).inter hω_min.isClosed
    have hM_ne : M.Nonempty := by
      obtain ⟨g, hgN⟩ := hNne
      rw [omegaLimit_toLocLp_eq p hlag] at hNsub
      obtain ⟨ψ, hψ_ω, rfl⟩ := hNsub hgN
      exact ⟨ψ, hgN, hψ_ω⟩
    have hM_inv : IsInvariant continuousMapShiftFlow M := fun t ψ ⟨hψN, hψ_ω⟩ ↦ by
      refine ⟨?_, hω_min.isInvariant t hψ_ω⟩
      change ContinuousMap.toLocLp p (continuousMapShiftFlow t ψ) ∈ N
      rw [← shiftFlow_toLocLp p t ψ]; exact hNinv t hψN
    have hMeq : M = ω⁺ continuousMapShiftFlow {φ} :=
      hω_min.eq_of_subset inter_subset_right hM_cl hM_ne hM_inv
    refine Subset.antisymm hNsub ?_
    rw [omegaLimit_toLocLp_eq p hlag, ← hMeq]
    rintro _ ⟨ψ, ⟨hψN, _⟩, rfl⟩; exact hψN

omit [CompleteSpace E] in
/-- Equality of `LocLp.intervalIntegral (ContinuousMap.toLocLp p φ) 0 t` with the Bochner
integral $\int_{[0, t]} \varphi(s)\,ds$ for $0 \le t$. -/
lemma intervalIntegral_toLocLp_of_le (p : ℝ) [Fact (1 ≤ p)] (φ : C(T, E)) {t : T} (ht : 0 ≤ t) :
    LocLp.intervalIntegral (ContinuousMap.toLocLp p φ) 0 t =
      ∫ s in Icc (0 : T) t, φ s ∂(TimeAxis.measure T) := by
  rw [LocLp.intervalIntegral_of_le (ContinuousMap.toLocLp p φ) ht]
  exact integral_congr_ae (ae_restrict_of_ae (ContinuousMap.coeFn_toLocLp p φ))

omit [CompleteSpace E] in
/-- Equality of `LocLp.intervalIntegral (ContinuousMap.toLocLp p φ) 0 t` with
$-\int_{[t, 0]} \varphi(s)\,ds$ for $t \le 0$. -/
lemma intervalIntegral_toLocLp_of_le_zero (p : ℝ) [Fact (1 ≤ p)] (φ : C(T, E))
    {t : T} (ht : t ≤ 0) :
    LocLp.intervalIntegral (ContinuousMap.toLocLp p φ) 0 t =
      -∫ s in Icc t (0 : T), φ s ∂(TimeAxis.measure T) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [LocLp.intervalIntegral_self, Icc_self, Measure.restrict_singleton,
      TimeAxis.measure_singleton, zero_smul, integral_zero_measure, neg_zero]
  · rw [LocLp.intervalIntegral_of_lt (ContinuousMap.toLocLp p φ) hlt]
    congr 1; exact integral_congr_ae (ae_restrict_of_ae (ContinuousMap.coeFn_toLocLp p φ))

omit [CompleteSpace E] in
/-- Equivalence between continuous oriented Bochner primitives and `LocLp.intervalIntegral`
primitives along `ContinuousMap.toLocLp p`. -/
lemma primitive_continuous_iff_toLocLp (p : ℝ) [Fact (1 ≤ p)] (φ F : C(T, E)) :
    (∀ t : T, F t = F 0 + if 0 ≤ t then ∫ s in Icc (0 : T) t, φ s ∂(TimeAxis.measure T)
      else -∫ s in Icc t (0 : T), φ s ∂(TimeAxis.measure T)) ↔
    (∀ t : T, F t = F 0 + LocLp.intervalIntegral (ContinuousMap.toLocLp p φ) 0 t) := by
  constructor <;> intro h t <;> rw [h t] <;> split_ifs with ht
  · rw [intervalIntegral_toLocLp_of_le p φ ht]
  · rw [intervalIntegral_toLocLp_of_le_zero p φ (le_of_not_ge ht)]
  · rw [intervalIntegral_toLocLp_of_le p φ ht]
  · rw [intervalIntegral_toLocLp_of_le_zero p φ (le_of_not_ge ht)]

omit [CompleteSpace E] in
/-- On $T = \mathbb{R}$, `LocLp.intervalIntegral (ContinuousMap.toLocLp p φ) 0 t` coincides with
the standard Mathlib interval integral $\int_0^t \varphi(s)\,ds$ for all $t \in \mathbb{R}$. -/
lemma intervalIntegral_toLocLp_real (p : ℝ) [Fact (1 ≤ p)] (φ : C(ℝ, E)) (t : ℝ) :
    LocLp.intervalIntegral (ContinuousMap.toLocLp p φ) 0 t = ∫ s in (0 : ℝ)..t, φ s := by
  have hmeas : TimeAxis.measure ℝ = volume := Measure.comap_id volume
  rcases le_total (0 : ℝ) t with ht | ht
  · rw [intervalIntegral_toLocLp_of_le p φ ht, hmeas,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, intervalIntegral.integral_of_le ht]
  · rw [intervalIntegral_toLocLp_of_le_zero p φ ht, hmeas,
      ← Measure.restrict_congr_set Ioc_ae_eq_Icc, intervalIntegral.integral_of_ge ht]

/-- **Corollary `corIC1` (remotely almost periodic case on general `TimeAxis T`)**. -/
theorem isContinuousRemotelyAlmostPeriodic_primitive_of_continuous {φ F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + if 0 ≤ t then ∫ s in Icc (0 : T) t, φ s ∂(TimeAxis.measure T)
      else -∫ s in Icc t (0 : T), φ s ∂(TimeAxis.measure T))
    (hlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit φ)))
    (hω_min : continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F))) (hrap : IsContinuousRemotelyAlmostPeriodic φ) :
    IsContinuousRemotelyAlmostPeriodic F ∧
      @Flow.IsRemotelyAlmostPeriodicPt T C(T, E) _ (continuousMapMetricSpace T E) _ _
        continuousMapShiftFlow F :=
  isContinuousRemotelyAlmostPeriodic_primitive_of_isMinimalSet_omegaLimit
    ((primitive_continuous_iff_toLocLp (1 : ℝ) φ F).mp hprim)
    (isPosLagrangeStable_toLocLp (1 : ℝ) hlag)
    (isMinimalSet_omegaLimit_toLocLp (1 : ℝ) hlag hω_min) hFcpt
    (ContinuousMap.isSpRemotelyAlmostPeriodic_toLocLp hrap)

/-- **Corollary `corIC1` (remotely $\tau$-periodic case on general `TimeAxis T`)**. -/
theorem isContinuousRemotelyPeriodic_primitive_of_continuous {φ F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + if 0 ≤ t then ∫ s in Icc (0 : T) t, φ s ∂(TimeAxis.measure T)
      else -∫ s in Icc t (0 : T), φ s ∂(TimeAxis.measure T))
    (hlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit φ)))
    (hω_min : continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F))) {τ : T} (hper : IsContinuousRemotelyPeriodic τ φ) :
    IsContinuousRemotelyPeriodic τ F ∧
      @Flow.IsRemotelyPeriodicPt T C(T, E) _ (continuousMapMetricSpace T E) _ _
        continuousMapShiftFlow τ F :=
  isContinuousRemotelyPeriodic_primitive_of_isMinimalSet_omegaLimit
    ((primitive_continuous_iff_toLocLp (1 : ℝ) φ F).mp hprim)
    (isPosLagrangeStable_toLocLp (1 : ℝ) hlag)
    (isMinimalSet_omegaLimit_toLocLp (1 : ℝ) hlag hω_min) hFcpt
    (ContinuousMap.isSpRemotelyPeriodic_toLocLp hper)

/-- **Corollary `corIC1` (remotely stationary case on general `TimeAxis T`)**. -/
theorem isContinuousRemotelyStationary_primitive_of_continuous {φ F : C(T, E)}
    (hprim : ∀ t : T, F t = F 0 + if 0 ≤ t then ∫ s in Icc (0 : T) t, φ s ∂(TimeAxis.measure T)
      else -∫ s in Icc t (0 : T), φ s ∂(TimeAxis.measure T))
    (hlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit φ)))
    (hω_min : continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F))) (hst : IsContinuousRemotelyStationary φ) :
    IsContinuousRemotelyStationary F ∧
      @Flow.IsRemotelyStationaryPt T C(T, E) _ (continuousMapMetricSpace T E) _ _
        continuousMapShiftFlow F :=
  isContinuousRemotelyStationary_primitive_of_isMinimalSet_omegaLimit
    ((primitive_continuous_iff_toLocLp (1 : ℝ) φ F).mp hprim)
    (isPosLagrangeStable_toLocLp (1 : ℝ) hlag)
    (isMinimalSet_omegaLimit_toLocLp (1 : ℝ) hlag hω_min) hFcpt
    (ContinuousMap.isSpRemotelyStationary_toLocLp hst)

/-- **Confirmation of the Conjecture of `[Che_2024.2]` (remotely almost periodic case on
$\mathbb{R}$)**. -/
theorem chebanConjecture_remotelyAlmostPeriodic_real {φ F : C(ℝ, E)}
    (hprim : ∀ t : ℝ, F t = F 0 + ∫ s in (0 : ℝ)..t, φ s)
    (hlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit φ)))
    (hω_min : continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F))) (hrap : IsContinuousRemotelyAlmostPeriodic φ) :
    IsContinuousRemotelyAlmostPeriodic F ∧
      @Flow.IsRemotelyAlmostPeriodicPt ℝ C(ℝ, E) _ (continuousMapMetricSpace ℝ E) _ _
        continuousMapShiftFlow F :=
  isContinuousRemotelyAlmostPeriodic_primitive_of_isMinimalSet_omegaLimit
    (fun t ↦ (hprim t).trans (congrArg (F 0 + ·) (intervalIntegral_toLocLp_real (1 : ℝ) φ t).symm))
    (isPosLagrangeStable_toLocLp (1 : ℝ) hlag) (isMinimalSet_omegaLimit_toLocLp (1 : ℝ) hlag hω_min)
    hFcpt (ContinuousMap.isSpRemotelyAlmostPeriodic_toLocLp hrap)

/-- **Confirmation of the Conjecture of `[Che_2024.2]` ($\tau$-periodic case on $\mathbb{R}$)**. -/
theorem chebanConjecture_remotelyPeriodic_real {φ F : C(ℝ, E)}
    (hprim : ∀ t : ℝ, F t = F 0 + ∫ s in (0 : ℝ)..t, φ s)
    (hlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit φ)))
    (hω_min : continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F))) {τ : ℝ} (hper : IsContinuousRemotelyPeriodic τ φ) :
    IsContinuousRemotelyPeriodic τ F ∧
      @Flow.IsRemotelyPeriodicPt ℝ C(ℝ, E) _ (continuousMapMetricSpace ℝ E) _ _
        continuousMapShiftFlow τ F :=
  isContinuousRemotelyPeriodic_primitive_of_isMinimalSet_omegaLimit
    (fun t ↦ (hprim t).trans (congrArg (F 0 + ·) (intervalIntegral_toLocLp_real (1 : ℝ) φ t).symm))
    (isPosLagrangeStable_toLocLp (1 : ℝ) hlag) (isMinimalSet_omegaLimit_toLocLp (1 : ℝ) hlag hω_min)
    hFcpt (ContinuousMap.isSpRemotelyPeriodic_toLocLp hper)

/-- **Confirmation of the Conjecture of `[Che_2024.2]` (stationary case on $\mathbb{R}$)**. -/
theorem chebanConjecture_remotelyStationary_real {φ F : C(ℝ, E)}
    (hprim : ∀ t : ℝ, F t = F 0 + ∫ s in (0 : ℝ)..t, φ s)
    (hlag : IsCompact (closure (continuousMapShiftFlow.forwardOrbit φ)))
    (hω_min : continuousMapShiftFlow.IsMinimalSet (ω⁺ continuousMapShiftFlow {φ}))
    (hFcpt : IsCompact (closure (range F))) (hst : IsContinuousRemotelyStationary φ) :
    IsContinuousRemotelyStationary F ∧
      @Flow.IsRemotelyStationaryPt ℝ C(ℝ, E) _ (continuousMapMetricSpace ℝ E) _ _
        continuousMapShiftFlow F :=
  isContinuousRemotelyStationary_primitive_of_isMinimalSet_omegaLimit
    (fun t ↦ (hprim t).trans (congrArg (F 0 + ·) (intervalIntegral_toLocLp_real (1 : ℝ) φ t).symm))
    (isPosLagrangeStable_toLocLp (1 : ℝ) hlag) (isMinimalSet_omegaLimit_toLocLp (1 : ℝ) hlag hω_min)
    hFcpt (ContinuousMap.isSpRemotelyStationary_toLocLp hst)

end ContinuousRemoteAlmostPeriodicIntegration

end Papers.arxiv_2603_07503
