module

public import Papers.arxiv_2605_09916.LipschitzTransform
public import Papers.arxiv_2605_09916.MetricCoveringDimension

/-!
# Discrete Model for Observable Wasserstein Distances

For a pseudometric or metric space $X$, this module develops the discrete approximation and
finite-grid identifiability theory for observable Wasserstein distances on a finite grid
$A \subseteq X$:

- finite $\delta$-covers (`IsDeltaCover`, `exists_finset_isDeltaCover`) and Borel measurable
  grid-projection maps (`exists_measurable_proj_of_isDeltaCover`);
- discrete approximation of laws in $W_p(X)$ by finitely supported empirical laws carried by a
  finite $\delta$-cover (`exists_support_subset_dist_lt`);
- subset-supremum observable Wasserstein distances (`subsetObservableWassersteinEDist`,
  `subsetObservableWassersteinDist`) and grid observable Wasserstein distances $d_{p,n}^A$
  (`gridObservableWassersteinEDist`, `gridObservableWassersteinDist`), including symmetry,
  triangle inequality, monotonicity, and domination by $w_p$;
- finite-grid identifiability from $T_{\mu, A}^0$ and $T_{\mu, A}^n$ for measures supported in a
  finite set $A$ (`eq_of_gridNDistanceTransform_zero_eq_of_support_subset`,
  `eq_of_gridNDistanceTransform_eq_of_support_subset`) and the induced metric property of
  $d_{p,n}^A$ on laws supported in $A$
  (`gridObservableWassersteinDist_eq_zero_iff_of_support_subset`);
- discrete grid approximation bounds for general observable families, grid observables $d_{p,n}^A$,
  finite-anchor observables $\theta_{p,n}$, union observables $\theta_{p,\infty}$, and full
  observables $\theta_p$ (`exists_support_subset_subsetObservableWassersteinDist_approx`,
  `exists_support_subset_gridObservableWassersteinDist_approx`,
  `exists_support_subset_restrictedObservableWassersteinDist_approx`,
  `exists_support_subset_observableSubspaceTop_wassersteinDist_approx`,
  `exists_support_subset_observableWassersteinDist_approx`).

## Main declarations

- `IsDeltaCover`, `isDeltaCover_def`, `isDeltaCover_iff`, `exists_finset_isDeltaCover`:
  $\delta$-covers of a pseudometric space and finite $\delta$-covers on compact spaces.
- `exists_measurable_proj_of_isDeltaCover`: Borel measurable projection onto a finite
  $\delta$-cover moving every point by strictly less than $\delta$.
- `exists_support_subset_dist_lt`: approximation of $\mu \in W_p(X)$ within $w_p$-distance
  $<\delta$ by a finitely supported empirical measure supported in a finite $\delta$-cover $A$.
- `subsetObservableWassersteinEDist`, `subsetObservableWassersteinDist`,
  `gridObservableWassersteinEDist`, `gridObservableWassersteinDist`:
  extended and real-valued observable Wasserstein pseudometrics over arbitrary subsets
  $S \subseteq \Lambda(X)$ and grid-anchored subspaces $\Lambda_n(X, A)$.
- `eq_of_gridNDistanceTransform_zero_eq_of_support_subset`,
  `eq_of_gridNDistanceTransform_eq_of_support_subset`,
  `gridObservableWassersteinDist_eq_zero_iff_of_support_subset`:
  identifiability of probability measures supported in a finite set $A$ from $T_{\mu, A}^0$,
  $T_{\mu, A}^n$, and $d_{p,n}^A$.
- `exists_support_subset_subsetObservableWassersteinDist_approx`,
  `exists_support_subset_gridObservableWassersteinDist_approx`,
  `exists_support_subset_restrictedObservableWassersteinDist_approx`,
  `exists_support_subset_observableSubspaceTop_wassersteinDist_approx`,
  `exists_support_subset_observableWassersteinDist_approx`:
  simultaneous discrete approximation of pairs $(\mu, \nu)$ on a finite $\delta$-cover $A$.

## Source correspondence

- `\label{L:empiric}` (`arXiv:2605.09916`, Section 5): `IsDeltaCover`,
  `exists_finset_isDeltaCover`, `exists_measurable_proj_of_isDeltaCover`.
- `\label{P:discrete}` (`arXiv:2605.09916`, Section 5): `exists_support_subset_dist_lt`.
- `\label{C:approx}` and Remark (`arXiv:2605.09916`, Section 5):
  `exists_support_subset_restrictedObservableWassersteinDist_approx`,
  `exists_support_subset_observableSubspaceTop_wassersteinDist_approx`,
  `exists_support_subset_observableWassersteinDist_approx`.
- `\label{P:ainjective}` (`arXiv:2605.09916`, Section 5):
  `eq_of_gridNDistanceTransform_zero_eq_of_support_subset`,
  `eq_of_gridNDistanceTransform_eq_of_support_subset`.
- `\label{def:distance_transform_metric}` and Proposition (`arXiv:2605.09916`, Section 5):
  `subsetObservableWassersteinEDist`, `subsetObservableWassersteinDist`,
  `gridObservableWassersteinEDist`, `gridObservableWassersteinDist`,
  `gridObservableWassersteinDist_eq_zero_iff_of_support_subset`,
  `exists_support_subset_subsetObservableWassersteinDist_approx`,
  `exists_support_subset_gridObservableWassersteinDist_approx`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09916

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Finite $\delta$-covers and measurable grid projection -/

section DeltaCover

variable {X : Type*} [PseudoMetricSpace X]

/-- A subset $A \subseteq X$ is a **$\delta$-cover** of a pseudometric space $X$ if the open balls
$B(a, \delta)$ centered at points $a \in A$ cover $X$. -/
def IsDeltaCover (A : Set X) (δ : ℝ) : Prop :=
  (⋃ a ∈ A, Metric.ball a δ) = univ

/-- Definitional formula for `IsDeltaCover`. -/
theorem isDeltaCover_def (A : Set X) (δ : ℝ) :
    IsDeltaCover A δ = ((⋃ a ∈ A, Metric.ball a δ) = univ) := rfl

/-- Pointwise distance characterization of a $\delta$-cover: every $x \in X$ lies within strict
distance $\delta$ of some $a \in A$. -/
@[simp, grind =]
theorem isDeltaCover_iff {A : Set X} {δ : ℝ} :
    IsDeltaCover A δ ↔ ∀ x : X, ∃ a ∈ A, dist x a < δ := by
  simp [IsDeltaCover, eq_univ_iff_forall, Metric.mem_ball]

/-- Monotonicity of `IsDeltaCover` under enlarging the covering set. -/
theorem IsDeltaCover.mono {A B : Set X} (hAB : A ⊆ B) {δ : ℝ} (hA : IsDeltaCover A δ) :
    IsDeltaCover B δ :=
  isDeltaCover_iff.mpr fun x ↦
    let ⟨a, ha, hdist⟩ := isDeltaCover_iff.mp hA x
    ⟨a, hAB ha, hdist⟩

/-- Every compact pseudometric space admits a finite $\delta$-cover for every $\delta > 0$. -/
theorem exists_finset_isDeltaCover [CompactSpace X] {δ : ℝ} (hδ : 0 < δ) :
    ∃ A : Finset X, IsDeltaCover (A : Set X) δ := by
  obtain ⟨A, hA⟩ := isCompact_univ.elim_finite_subcover
    (fun x : X ↦ Metric.ball x δ) (fun _ ↦ Metric.isOpen_ball)
    fun x _ ↦ mem_iUnion.mpr ⟨x, Metric.mem_ball_self hδ⟩
  refine ⟨A, isDeltaCover_iff.mpr fun x ↦ ?_⟩
  simpa [Metric.mem_ball] using hA (mem_univ x)

/-- **Measurable grid projection**: given a finite $\delta$-cover $A \subseteq X$, there exists a
Borel measurable map $\mathrm{proj} \colon X \to X$ satisfying $\mathrm{proj}(x) \in A$ and
$d(x, \mathrm{proj}(x)) < \delta$ for all $x \in X$. -/
theorem exists_measurable_proj_of_isDeltaCover [MeasurableSpace X] [OpensMeasurableSpace X]
    {A : Set X} (hA : A.Finite) {δ : ℝ} (hcov : IsDeltaCover A δ) :
    ∃ proj : X → X, Measurable proj ∧ ∀ x : X, proj x ∈ A ∧ dist x (proj x) < δ := by
  classical
  let F : Finset X := hA.toFinset
  let e : Fin F.card ≃ F := F.equivFin.symm
  have hex : ∀ x : X, ∃ k : ℕ, ∃ hk : k < F.card, x ∈ Metric.ball (e ⟨k, hk⟩).1 δ := fun x ↦ by
    obtain ⟨a, ha, hdist⟩ := isDeltaCover_iff.mp hcov x
    let i : Fin F.card := e.symm ⟨a, hA.mem_toFinset.mpr ha⟩
    refine ⟨i.1, i.2, ?_⟩
    simpa [i, Metric.mem_ball] using hdist
  let idx : X → ℕ := fun x ↦ Nat.find (hex x)
  have hidx_lt : ∀ x : X, idx x < F.card := fun x ↦ (Nat.find_spec (hex x)).1
  let proj : X → X := fun x ↦ (e ⟨idx x, hidx_lt x⟩).1
  have hcell_meas : ∀ (m : ℕ) (hm : m < F.card), MeasurableSet {x : X | idx x = m} := by
    intro m hm
    have heq : {x : X | idx x = m} =
        Metric.ball (e ⟨m, hm⟩).1 δ \ ⋃ (j : ℕ) (hj : j < m),
          Metric.ball (e ⟨j, hj.trans hm⟩).1 δ := by
      ext x
      simp only [mem_ofPred_eq, Set.mem_sdiff, idx, Nat.find_eq_iff]
      refine ⟨fun ⟨⟨_, hx⟩, hmin⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hnot⟩ ↦ ⟨⟨hm, hx⟩, fun j hj hxj ↦ ?_⟩⟩
      · rw [mem_iUnion]
        rintro ⟨j, hj⟩
        rw [mem_iUnion] at hj
        obtain ⟨hj_lt, hxj⟩ := hj
        exact hmin j hj_lt ⟨hj_lt.trans hm, hxj⟩
      · obtain ⟨_, hxj'⟩ := hxj
        rw [mem_iUnion] at hnot
        exact hnot ⟨j, mem_iUnion.mpr ⟨hj, hxj'⟩⟩
    rw [heq]
    exact Metric.isOpen_ball.measurableSet.diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
  refine ⟨proj, fun s _ ↦ ?_, fun x ↦ ?_⟩
  · have hpre : proj ⁻¹' s =
        ⋃ (i : Fin F.card) (_ : (e i).1 ∈ s), {x : X | idx x = i.1} := by
      ext x
      simp only [mem_preimage, proj, mem_iUnion, mem_ofPred_eq, exists_prop]
      refine ⟨fun hx ↦ ⟨⟨idx x, hidx_lt x⟩, hx, rfl⟩, fun ⟨i, his, hidx⟩ ↦ ?_⟩
      have hi_eq : (⟨idx x, hidx_lt x⟩ : Fin F.card) = i := Fin.ext hidx
      rwa [hi_eq]
    rw [hpre]
    exact MeasurableSet.iUnion fun i ↦
      MeasurableSet.iUnion fun _ ↦ hcell_meas i.1 i.2
  · refine ⟨hA.mem_toFinset.mp (e ⟨idx x, hidx_lt x⟩).2, ?_⟩
    have hspec : x ∈ Metric.ball (e ⟨idx x, hidx_lt x⟩).1 δ := (Nat.find_spec (hex x)).2
    simpa [proj, Metric.mem_ball] using hspec

end DeltaCover

/-! ### Discrete approximation in $W_p(X)$ -/

section DiscreteApproximation

private lemma mem_empiricalMeasures_of_ae_mem_finset {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ν : ProbabilityMeasure X) (F : Finset X)
    (hF : ∀ᵐ y ∂(ν : Measure X), y ∈ F) : ν ∈ empiricalMeasures X := by
  classical
  let m : Measure X := (ν : Measure X)
  let S : Finset X := F.filter (fun a ↦ m {a} ≠ 0)
  have hS_sum : ∑ a ∈ S, m {a} = 1 := by
    have hF_eq : (F : Set X) = ⋃ a ∈ F, ({a} : Set X) := by ext y; simp
    have hF_meas : m (F : Set X) = ∑ a ∈ F, m {a} := by
      rw [hF_eq]
      exact measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
        fun _ _ ↦ measurableSet_singleton _
    have hF_sum : ∑ a ∈ F, m {a} = 1 := by
      have hcomp : m (F : Set X)ᶜ = 0 := mem_ae_iff.mp hF
      have huniv : m (F : Set X) + m (F : Set X)ᶜ = m univ :=
        measure_add_measure_compl F.measurableSet
      rw [hcomp, add_zero, measure_univ, hF_meas] at huniv
      exact huniv
    rw [← hF_sum]
    exact Finset.sum_filter_of_ne fun _ _ h ↦ h
  have hS_ne : S.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hS_sum
    exact zero_ne_one hS_sum
  let n : ℕ := S.card - 1
  have hn_card : n + 1 = S.card := Nat.sub_add_cancel (Finset.card_pos.mpr hS_ne)
  let e : Fin (n + 1) ≃ S := (finCongr hn_card).trans S.equivFin.symm
  let x : Fin (n + 1) → X := fun i ↦ (e i).1
  let w : Fin (n + 1) → ℝ := fun i ↦ (m {x i}).toReal
  have hw_ne_zero : ∀ i, m {x i} ≠ 0 := fun i ↦ (Finset.mem_filter.mp (e i).2).2
  have hw_pos : ∀ i, 0 < w i := fun i ↦
    ENNReal.toReal_pos (hw_ne_zero i) (measure_ne_top m _)
  have hofReal_w : ∀ i, ENNReal.ofReal (w i) = m {x i} := fun i ↦
    ENNReal.ofReal_toReal (measure_ne_top m _)
  have hw_sum : ∑ i, w i = 1 := by
    have hsum_eq : ∑ i, m {x i} = ∑ a ∈ S, m {a} := by
      rw [← Finset.sum_coe_sort S]
      exact Equiv.sum_comp e (fun a : S ↦ m {a.1})
    have hof : ENNReal.ofReal (∑ i, w i) = ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ (hw_pos i).le]
      simp_rw [hofReal_w]
      rw [hsum_eq, hS_sum, ENNReal.ofReal_one]
    exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i _ ↦ (hw_pos i).le)
      zero_le_one).mp hof
  refine ⟨n, x, w, hw_pos, hw_sum, Measure.ext fun s _ ↦ ?_⟩
  have hcomp : m (F : Set X)ᶜ = 0 := mem_ae_iff.mp hF
  have hs_split : m s = m (s ∩ F) := by
    have hadd := measure_inter_add_sdiff s F.measurableSet (μ := m)
    have hdiff : m (s \ F) = 0 :=
      le_antisymm ((measure_mono fun _ (h : _ ∈ s \ (F : Set X)) ↦ h.2).trans_eq hcomp) bot_le
    rw [hdiff, add_zero] at hadd
    exact hadd.symm
  have hsF_eq : s ∩ (F : Set X) = ⋃ a ∈ F.filter (· ∈ s), ({a} : Set X) := by
    ext y
    simp [and_comm]
  rw [hs_split, hsF_eq, measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
    fun _ _ ↦ measurableSet_singleton _]
  have hF_filter : ∑ a ∈ F.filter (· ∈ s), m {a} = ∑ a ∈ S.filter (· ∈ s), m {a} := by
    have hfilter_eq : S.filter (· ∈ s) = (F.filter (· ∈ s)).filter (fun a ↦ m {a} ≠ 0) := by
      ext a
      simp only [S, Finset.mem_filter]
      tauto
    rw [hfilter_eq]
    exact (Finset.sum_filter_of_ne fun _ _ h ↦ h).symm
  rw [hF_filter, FunLike.coe_sum, Finset.sum_apply]
  simp_rw [hofReal_w, _root_.smul_apply, smul_eq_mul]
  have hdirac_sum : ∑ i, m {x i} * Measure.dirac (x i) s =
      ∑ a ∈ S, m {a} * Measure.dirac a s := by
    rw [← Finset.sum_coe_sort S]
    exact Equiv.sum_comp e (fun a : S ↦ m {a.1} * Measure.dirac a.1 s)
  rw [hdirac_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases has : a ∈ s <;> simp [has]

/-- **Discrete approximation in $W_p(X)$**: for $1 \le p < \infty$, a finite $\delta$-cover
$A \subseteq X$ ($\delta > 0$), and $\mu \in W_p(X)$, pushing $\mu$ forward along a measurable grid
projection yields an empirical measure $\hat{\mu} \in W_p(X)$ supported in $A$ with
$w_p(\mu, \hat{\mu}) < \delta$. -/
theorem exists_support_subset_dist_lt {X : Type*} [PseudoMetricSpace X] [T1Space X]
    [MeasurableSpace X] [StandardBorelSpace X] [BorelSpace X] [SecondCountableTopology X]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {A : Set X} (hA : A.Finite)
    {δ : ℝ} (hδ : 0 < δ) (hcov : IsDeltaCover A δ) (μ : TauCeti.WassersteinSpace p X) :
    ∃ μ_hat : TauCeti.WassersteinSpace p X,
      ((μ_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      (μ_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      dist μ μ_hat < δ := by
  have hp : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨proj, hproj_meas, hproj⟩ := exists_measurable_proj_of_isDeltaCover hA hcov
  let m : Measure X := ((μ : ProbabilityMeasure X) : Measure X)
  let F : Finset X := hA.toFinset
  have hae_F : ∀ᵐ y ∂(m.map proj), y ∈ F :=
    (ae_map_iff hproj_meas.aemeasurable F.measurableSet).mpr
      (.of_forall fun x ↦ hA.mem_toFinset.mpr (hproj x).1)
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure m
  have hmom : TauCeti.HasFiniteMoment p (m.map proj) :=
    TauCeti.hasFiniteMoment_of_ae_mem_finset x₀ hae_F
  let μ_hat_prob : ProbabilityMeasure X := (μ : ProbabilityMeasure X).map proj
  have hμ_hat_meas : (μ_hat_prob : Measure X) = m.map proj :=
    ProbabilityMeasure.toMeasure_map (μ : ProbabilityMeasure X)
  let μ_hat : TauCeti.WassersteinSpace p X :=
    TauCeti.WassersteinSpace.mk μ_hat_prob (by rwa [hμ_hat_meas])
  have hcoe_hat : (μ_hat : ProbabilityMeasure X) = μ_hat_prob :=
    TauCeti.WassersteinSpace.coe_mk _ _
  have hsupp : ((μ_hat : ProbabilityMeasure X) : Measure X).support ⊆ A := by
    rw [hcoe_hat, hμ_hat_meas]
    refine Measure.support_subset_of_isClosed hA.isClosed ?_
    exact hae_F.mono fun y hy ↦ hA.mem_toFinset.mp hy
  have hemp : (μ_hat : ProbabilityMeasure X) ∈ empiricalMeasures X := by
    rw [hcoe_hat]
    exact mem_empiricalMeasures_of_ae_mem_finset μ_hat_prob F (by rwa [hμ_hat_meas])
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hed_le : edist μ μ_hat ≤ eLpNorm (fun x ↦ edist x (proj x)) p m := by
    rw [TauCeti.WassersteinSpace.edist_def, hcoe_hat, hμ_hat_meas]
    exact TauCeti.wassersteinEDist_map_le measurable_edist hproj_meas.aemeasurable p
  have hdist_meas : Measurable (fun x : X ↦ dist x (proj x)) :=
    measurable_dist.comp (measurable_id.prodMk hproj_meas)
  have hmem_dist : MemLp (fun x ↦ dist x (proj x)) p m :=
    MemLp.of_bound hdist_meas.aestronglyMeasurable δ (.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
      exact (hproj x).2.le)
  have heLp_eq : eLpNorm (fun x ↦ edist x (proj x)) p m =
      ENNReal.ofReal ((∫ x, dist x (proj x) ^ p.toReal ∂m) ^ (1 / p.toReal)) := by
    have hcongr : eLpNorm (fun x ↦ edist x (proj x)) p m =
        eLpNorm (fun x ↦ dist x (proj x)) p m :=
      eLpNorm_congr_eNorm_ae
        (measurable_edist.comp (measurable_id.prodMk hproj_meas)).aestronglyMeasurable
        hdist_meas.aestronglyMeasurable
        (.of_forall fun x ↦ by simp [edist_dist, Real.eNorm_eq_ofReal dist_nonneg])
    rw [hcongr, hmem_dist.eLpNorm_eq_integral_rpow_norm hp0 hp_top, one_div]
    simp only [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
  have hint_lt : ∫ x, dist x (proj x) ^ p.toReal ∂m < δ ^ p.toReal := by
    have hint_eq : ENNReal.ofReal (∫ x, dist x (proj x) ^ p.toReal ∂m) =
        ∫⁻ x, ENNReal.ofReal (dist x (proj x) ^ p.toReal) ∂m :=
      ofReal_integral_eq_lintegral_ofReal
        (by simpa [Real.norm_eq_abs, abs_of_nonneg dist_nonneg] using
          hmem_dist.integrable_norm_rpow hp0 hp_top)
        (.of_forall fun _ ↦ by positivity)
    have hlint_lt : ∫⁻ x, ENNReal.ofReal (dist x (proj x) ^ p.toReal) ∂m <
        ENNReal.ofReal (δ ^ p.toReal) := by
      have hae_lt : ∀ᵐ x ∂m, ENNReal.ofReal (dist x (proj x) ^ p.toReal) <
          ENNReal.ofReal (δ ^ p.toReal) :=
        .of_forall fun x ↦ (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hδ _)).mpr
          (Real.rpow_lt_rpow dist_nonneg (hproj x).2 hq)
      have hfi : ∫⁻ x, ENNReal.ofReal (dist x (proj x) ^ p.toReal) ∂m ≠ ∞ := by
        refine ne_top_of_le_ne_top (b := ENNReal.ofReal (δ ^ p.toReal)) ENNReal.ofReal_ne_top ?_
        simpa using lintegral_mono_ae (hae_lt.mono fun _ h ↦ h.le)
      refine (lintegral_strict_mono (IsProbabilityMeasure.ne_zero m)
        aemeasurable_const hfi hae_lt).trans_eq ?_
      simp
    rw [← ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos hδ _), hint_eq]
    exact hlint_lt
  have heLp_lt : eLpNorm (fun x ↦ edist x (proj x)) p m < ENNReal.ofReal δ := by
    rw [heLp_eq, ENNReal.ofReal_lt_ofReal_iff hδ]
    calc
      (∫ x, dist x (proj x) ^ p.toReal ∂m) ^ (1 / p.toReal)
        < (δ ^ p.toReal) ^ (1 / p.toReal) :=
          Real.rpow_lt_rpow (integral_nonneg fun _ ↦ by positivity) hint_lt (one_div_pos.mpr hq)
      _ = δ := by
          rw [← Real.rpow_mul hδ.le, mul_one_div_cancel hq.ne', Real.rpow_one]
  refine ⟨μ_hat, hsupp, hemp, ?_⟩
  rw [dist_edist]
  exact ENNReal.toReal_lt_of_lt_ofReal (hed_le.trans_lt heLp_lt)

end DiscreteApproximation

/-! ### Subset-supremum and grid observable Wasserstein pseudometrics -/

section SubsetObservableDistances

section Extended

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- Extended subset-supremum observable $p$-Wasserstein distance
$\sup_{f \in S} W_p(f_\sharp \mu, f_\sharp \nu)$ over a family $S \subseteq \Lambda(X)$. -/
noncomputable def subsetObservableWassersteinEDist (S : Set (MetricObservable X))
    (p : ℝ≥0∞) (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  ⨆ f : S, TauCeti.wassersteinEDist p
    (lipschitzTransform μ f.1 : Measure ℝ) (lipschitzTransform ν f.1 : Measure ℝ)

/-- Definitional formula for `subsetObservableWassersteinEDist`. -/
theorem subsetObservableWassersteinEDist_def (S : Set (MetricObservable X))
    (p : ℝ≥0∞) (μ ν : ProbabilityMeasure X) :
    subsetObservableWassersteinEDist S p μ ν =
      ⨆ f : S, TauCeti.wassersteinEDist p
        (lipschitzTransform μ f.1 : Measure ℝ) (lipschitzTransform ν f.1 : Measure ℝ) := rfl

@[simp, grind =]
theorem subsetObservableWassersteinEDist_apply (S : Set (MetricObservable X))
    (p : ℝ≥0∞) (μ ν : ProbabilityMeasure X) :
    subsetObservableWassersteinEDist S p μ ν =
      ⨆ f : S, TauCeti.wassersteinEDist p
        (lipschitzTransform μ f.1 : Measure ℝ) (lipschitzTransform ν f.1 : Measure ℝ) := rfl

/-- Extended grid observable $p$-Wasserstein distance
$\sup_{f \in \Lambda_n(X, A)} W_p(f_\sharp \mu, f_\sharp \nu)$. -/
noncomputable def gridObservableWassersteinEDist (A : Set X) (p : ℝ≥0∞) (n : ℕ)
    (μ ν : ProbabilityMeasure X) : ℝ≥0∞ :=
  subsetObservableWassersteinEDist (gridObservableSubspace A n) p μ ν

/-- Definitional formula for `gridObservableWassersteinEDist`. -/
theorem gridObservableWassersteinEDist_def (A : Set X) (p : ℝ≥0∞) (n : ℕ)
    (μ ν : ProbabilityMeasure X) :
    gridObservableWassersteinEDist A p n μ ν =
      subsetObservableWassersteinEDist (gridObservableSubspace A n) p μ ν := rfl

@[simp, grind =]
theorem gridObservableWassersteinEDist_apply (A : Set X) (p : ℝ≥0∞) (n : ℕ)
    (μ ν : ProbabilityMeasure X) :
    gridObservableWassersteinEDist A p n μ ν =
      subsetObservableWassersteinEDist (gridObservableSubspace A n) p μ ν := rfl

end Extended

section RealValued

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {p : ℝ≥0∞}

/-- Real-valued subset-supremum observable $p$-Wasserstein distance
$\sup_{f \in S} w_p(f_\sharp \mu, f_\sharp \nu)$ for $1 \le p$ and $S \subseteq \Lambda(X)$. -/
noncomputable def subsetObservableWassersteinDist (hp : 1 ≤ p) (S : Set (MetricObservable X))
    (μ ν : TauCeti.WassersteinSpace p X) : ℝ :=
  ⨆ f : S, @dist (TauCeti.WassersteinSpace p ℝ)
    (@PseudoMetricSpace.toDist _
      (@TauCeti.WassersteinSpace.instPseudoMetricSpace ℝ p _ _ _ _ _ ⟨hp⟩))
    (wassersteinLipschitzTransform μ f.1) (wassersteinLipschitzTransform ν f.1)

/-- Definitional formula for `subsetObservableWassersteinDist`. -/
theorem subsetObservableWassersteinDist_def (hp : 1 ≤ p) (S : Set (MetricObservable X))
    (μ ν : TauCeti.WassersteinSpace p X) :
    subsetObservableWassersteinDist hp S μ ν =
      ⨆ f : S, @dist (TauCeti.WassersteinSpace p ℝ)
        (@PseudoMetricSpace.toDist _
          (@TauCeti.WassersteinSpace.instPseudoMetricSpace ℝ p _ _ _ _ _ ⟨hp⟩))
        (wassersteinLipschitzTransform μ f.1) (wassersteinLipschitzTransform ν f.1) := rfl

/-- Real-valued grid observable $p$-Wasserstein distance
$d_{p,n}^A(\mu, \nu) = \sup_{f \in \Lambda_n(X, A)} w_p(f_\sharp \mu, f_\sharp \nu)$ for
$1 \le p$. -/
noncomputable def gridObservableWassersteinDist (hp : 1 ≤ p) (A : Set X) (n : ℕ)
    (μ ν : TauCeti.WassersteinSpace p X) : ℝ :=
  subsetObservableWassersteinDist hp (gridObservableSubspace A n) μ ν

/-- Definitional formula for `gridObservableWassersteinDist`. -/
theorem gridObservableWassersteinDist_def (hp : 1 ≤ p) (A : Set X) (n : ℕ)
    (μ ν : TauCeti.WassersteinSpace p X) :
    gridObservableWassersteinDist hp A n μ ν =
      subsetObservableWassersteinDist hp (gridObservableSubspace A n) μ ν := rfl

@[simp, grind =]
theorem gridObservableWassersteinDist_apply (hp : 1 ≤ p) (A : Set X) (n : ℕ)
    (μ ν : TauCeti.WassersteinSpace p X) :
    gridObservableWassersteinDist hp A n μ ν =
      subsetObservableWassersteinDist hp (gridObservableSubspace A n) μ ν := rfl

private lemma subsetObservableWassersteinDist_eq_iSup_fact [Fact (1 ≤ p)]
    (S : Set (MetricObservable X)) (μ ν : TauCeti.WassersteinSpace p X) :
    subsetObservableWassersteinDist Fact.out S μ ν =
      ⨆ f : S, dist (wassersteinLipschitzTransform μ f.1) (wassersteinLipschitzTransform ν f.1) :=
  rfl

/-- Nonnegativity of `subsetObservableWassersteinDist`. -/
theorem subsetObservableWassersteinDist_nonneg (hp : 1 ≤ p) (S : Set (MetricObservable X))
    (μ ν : TauCeti.WassersteinSpace p X) :
    0 ≤ subsetObservableWassersteinDist hp S μ ν := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [subsetObservableWassersteinDist_eq_iSup_fact]
  exact Real.iSup_nonneg fun _ ↦ dist_nonneg

/-- Vanishing of `subsetObservableWassersteinDist` on the diagonal. -/
@[simp]
theorem subsetObservableWassersteinDist_self (hp : 1 ≤ p) (S : Set (MetricObservable X))
    (μ : TauCeti.WassersteinSpace p X) :
    subsetObservableWassersteinDist hp S μ μ = 0 := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [subsetObservableWassersteinDist_eq_iSup_fact]
  simp

/-- Symmetry of `subsetObservableWassersteinDist`. -/
theorem subsetObservableWassersteinDist_comm (hp : 1 ≤ p) (S : Set (MetricObservable X))
    (μ ν : TauCeti.WassersteinSpace p X) :
    subsetObservableWassersteinDist hp S μ ν = subsetObservableWassersteinDist hp S ν μ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [subsetObservableWassersteinDist_eq_iSup_fact, subsetObservableWassersteinDist_eq_iSup_fact]
  exact iSup_congr fun f ↦ dist_comm _ _

end RealValued

section PolishBounds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [StandardBorelSpace X]
  [BorelSpace X] [SecondCountableTopology X] {p : ℝ≥0∞}

/-- Each 1D observable pushforward distance is bounded by the ambient $p$-Wasserstein distance:
$w_p(f_\sharp \mu, f_\sharp \nu) \le w_p(\mu, \nu)$. -/
theorem dist_wassersteinLipschitzTransform_le_wassersteinDist [Fact (1 ≤ p)]
    (μ ν : TauCeti.WassersteinSpace p X) (f : MetricObservable X) :
    dist (wassersteinLipschitzTransform μ f) (wassersteinLipschitzTransform ν f) ≤ dist μ ν := by
  rw [dist_edist, dist_edist]
  have hfin : edist μ ν ≠ ∞ :=
    TauCeti.WassersteinSpace.edist_def μ ν ▸
      TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist μ ν
  refine ENNReal.toReal_mono hfin ?_
  rw [TauCeti.WassersteinSpace.edist_def, TauCeti.WassersteinSpace.edist_def,
    coe_wassersteinLipschitzTransform, coe_wassersteinLipschitzTransform,
    toMeasure_lipschitzTransform, toMeasure_lipschitzTransform]
  simpa using TauCeti.wassersteinEDist_map_le_mul measurable_edist f.measurable f.lipschitz
    ((μ : ProbabilityMeasure X) : Measure X) ((ν : ProbabilityMeasure X) : Measure X)

private lemma bddAbove_range_dist_wassersteinLipschitzTransform [Fact (1 ≤ p)]
    (S : Set (MetricObservable X)) (μ ν : TauCeti.WassersteinSpace p X) :
    BddAbove (range fun f : S ↦
      dist (wassersteinLipschitzTransform μ f.1) (wassersteinLipschitzTransform ν f.1)) :=
  ⟨dist μ ν, by
    rintro _ ⟨f, rfl⟩
    exact dist_wassersteinLipschitzTransform_le_wassersteinDist μ ν f.1⟩

/-- Upper bound by the ambient $p$-Wasserstein distance:
$\sup_{f \in S} w_p(f_\sharp \mu, f_\sharp \nu) \le w_p(\mu, \nu)$. -/
theorem subsetObservableWassersteinDist_le_dist [Fact (1 ≤ p)] (S : Set (MetricObservable X))
    (μ ν : TauCeti.WassersteinSpace p X) :
    subsetObservableWassersteinDist Fact.out S μ ν ≤ dist μ ν := by
  rw [subsetObservableWassersteinDist_eq_iSup_fact]
  by_cases hS : Nonempty S
  · exact ciSup_le fun f ↦ dist_wassersteinLipschitzTransform_le_wassersteinDist μ ν f.1
  · rw [not_nonempty_iff] at hS
    simp

/-- Triangle inequality for `subsetObservableWassersteinDist`. -/
theorem subsetObservableWassersteinDist_triangle (hp : 1 ≤ p) (S : Set (MetricObservable X))
    (μ ν ρ : TauCeti.WassersteinSpace p X) :
    subsetObservableWassersteinDist hp S μ ρ ≤
      subsetObservableWassersteinDist hp S μ ν + subsetObservableWassersteinDist hp S ν ρ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [subsetObservableWassersteinDist_eq_iSup_fact, subsetObservableWassersteinDist_eq_iSup_fact,
    subsetObservableWassersteinDist_eq_iSup_fact]
  by_cases hS : Nonempty S
  · refine ciSup_le fun f ↦ (dist_triangle _ (wassersteinLipschitzTransform ν f.1) _).trans ?_
    exact add_le_add
      (le_ciSup (bddAbove_range_dist_wassersteinLipschitzTransform S μ ν) f)
      (le_ciSup (bddAbove_range_dist_wassersteinLipschitzTransform S ν ρ) f)
  · rw [not_nonempty_iff] at hS
    simp

/-- Monotonicity of `subsetObservableWassersteinDist` under enlarging the observable family
$S_1 \subseteq S_2$. -/
theorem subsetObservableWassersteinDist_mono (hp : 1 ≤ p) {S₁ S₂ : Set (MetricObservable X)}
    (hS : S₁ ⊆ S₂) (μ ν : TauCeti.WassersteinSpace p X) :
    subsetObservableWassersteinDist hp S₁ μ ν ≤ subsetObservableWassersteinDist hp S₂ μ ν := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  rw [subsetObservableWassersteinDist_eq_iSup_fact, subsetObservableWassersteinDist_eq_iSup_fact]
  by_cases hS₁ : Nonempty S₁
  · refine ciSup_le fun f ↦ ?_
    exact le_ciSup (bddAbove_range_dist_wassersteinLipschitzTransform S₂ μ ν) ⟨f.1, hS f.2⟩
  · rw [not_nonempty_iff] at hS₁
    simpa using Real.iSup_nonneg (f := fun f : S₂ ↦
      dist (wassersteinLipschitzTransform μ f.1) (wassersteinLipschitzTransform ν f.1))
      fun _ ↦ dist_nonneg

/-- Monotonicity of `gridObservableWassersteinDist` in the anchor-budget index $m \le n$. -/
theorem gridObservableWassersteinDist_mono (hp : 1 ≤ p) (A : Set X) {m n : ℕ} (hmn : m ≤ n)
    (μ ν : TauCeti.WassersteinSpace p X) :
    gridObservableWassersteinDist hp A m μ ν ≤ gridObservableWassersteinDist hp A n μ ν :=
  subsetObservableWassersteinDist_mono hp (gridObservableSubspace_mono A hmn) μ ν

/-- Hierarchy between grid observable distance $d_{p,n}^A$, finite-anchor observable distance
$\theta_{p,n}$, and ambient $p$-Wasserstein distance $w_p$:
$d_{p,n}^A(\mu, \nu) \le \theta_{p,n}(\mu, \nu) \le w_p(\mu, \nu)$. -/
theorem gridObservableWassersteinDist_le_restricted_le_dist [Fact (1 ≤ p)] (A : Set X) (n : ℕ)
    (μ ν : TauCeti.WassersteinSpace p X) :
    gridObservableWassersteinDist Fact.out A n μ ν ≤
      subsetObservableWassersteinDist Fact.out (observableSubspace n) μ ν ∧
    subsetObservableWassersteinDist Fact.out (observableSubspace n) μ ν ≤ dist μ ν :=
  ⟨subsetObservableWassersteinDist_mono Fact.out
      (gridObservableSubspace_subset_observableSubspace A n) μ ν,
    subsetObservableWassersteinDist_le_dist (observableSubspace n) μ ν⟩

end PolishBounds

end SubsetObservableDistances

/-! ### Finite-grid injectivity and metric separation on $A$-supported measures -/

section GridInjectivity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]

/-- **Finite-grid identifiability at $n = 0$**: if $A \subseteq X$ is finite and $\mu, \nu \in P(X)$
both have topological support contained in $A$, then $T_{\mu, A}^0 = T_{\nu, A}^0$ implies
$\mu = \nu$. -/
theorem eq_of_gridNDistanceTransform_zero_eq_of_support_subset {A : Set X} (hA : A.Finite)
    {μ ν : ProbabilityMeasure X}
    (hμ : (μ : Measure X).support ⊆ A) (hν : (ν : Measure X).support ⊆ A)
    (h : gridNDistanceTransform A 0 μ = gridNDistanceTransform A 0 ν) : μ = ν := by
  classical
  let F : Finset X := hA.toFinset
  have hball_eq : ∀ a ∈ A, ∀ r : ℝ,
      (μ : Measure X) (Metric.ball a r) = (ν : Measure X) (Metric.ball a r) := by
    intro a ha r
    have hfa : lipschitzTransform μ (distObservable a) = lipschitzTransform ν (distObservable a) :=
      congrFun h ⟨distObservable a, distObservable_mem_gridObservableSubspace_zero ha⟩
    rw [← toMeasure_lipschitzTransform_distObservable_Iio μ a r, hfa,
      toMeasure_lipschitzTransform_distObservable_Iio ν a r]
  have hμ_compl : (μ : Measure X) Aᶜ = 0 :=
    le_antisymm ((measure_mono (compl_subset_compl.mpr hμ)).trans_eq
      Measure.measure_compl_support) bot_le
  have hν_compl : (ν : Measure X) Aᶜ = 0 :=
    le_antisymm ((measure_mono (compl_subset_compl.mpr hν)).trans_eq
      Measure.measure_compl_support) bot_le
  have hsingleton : ∀ a ∈ A, (μ : Measure X) {a} = (ν : Measure X) {a} := by
    intro a ha
    let D : Finset ℝ := insert 1 ((F.erase a).image fun b ↦ dist a b)
    let r : ℝ := D.min' (Finset.insert_nonempty 1 _)
    have hr_pos : 0 < r := (Finset.lt_min'_iff _ _).mpr fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact zero_lt_one
      · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ht'
        exact dist_pos.mpr (Finset.ne_of_mem_erase hb).symm
    have hball_inter : Metric.ball a r ∩ A = {a} := by
      ext x
      simp only [mem_inter_iff, Metric.mem_ball, mem_singleton_iff]
      refine ⟨fun ⟨hx_lt, hxA⟩ ↦ ?_, fun hxa ↦ by subst hxa; exact ⟨by simpa using hr_pos, ha⟩⟩
      by_contra hxa
      have hmemD : dist a x ∈ D := Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨x, Finset.mem_erase.mpr ⟨hxa, hA.mem_toFinset.mpr hxA⟩, rfl⟩)
      have hr_le : r ≤ dist a x := Finset.min'_le D _ hmemD
      rw [dist_comm] at hx_lt
      linarith
    have hμ_ball : (μ : Measure X) (Metric.ball a r) = (μ : Measure X) {a} := by
      have hadd := measure_inter_add_sdiff (Metric.ball a r) hA.isClosed.measurableSet
        (μ := (μ : Measure X))
      have hdiff : (μ : Measure X) (Metric.ball a r \ A) = 0 :=
        le_antisymm
          ((measure_mono fun _ (h : _ ∈ Metric.ball a r \ A) ↦ h.2).trans_eq hμ_compl) bot_le
      rw [hball_inter, hdiff, add_zero] at hadd
      exact hadd.symm
    have hν_ball : (ν : Measure X) (Metric.ball a r) = (ν : Measure X) {a} := by
      have hadd := measure_inter_add_sdiff (Metric.ball a r) hA.isClosed.measurableSet
        (μ := (ν : Measure X))
      have hdiff : (ν : Measure X) (Metric.ball a r \ A) = 0 :=
        le_antisymm
          ((measure_mono fun _ (h : _ ∈ Metric.ball a r \ A) ↦ h.2).trans_eq hν_compl) bot_le
      rw [hball_inter, hdiff, add_zero] at hadd
      exact hadd.symm
    rw [← hμ_ball, ← hν_ball]
    exact hball_eq a ha r
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s _ ↦ ?_
  have hμs : (μ : Measure X) s = (μ : Measure X) (s ∩ A) := by
    have hadd := measure_inter_add_sdiff s hA.isClosed.measurableSet (μ := (μ : Measure X))
    have hdiff : (μ : Measure X) (s \ A) = 0 :=
      le_antisymm ((measure_mono fun _ (h : _ ∈ s \ A) ↦ h.2).trans_eq hμ_compl) bot_le
    rw [hdiff, add_zero] at hadd
    exact hadd.symm
  have hνs : (ν : Measure X) s = (ν : Measure X) (s ∩ A) := by
    have hadd := measure_inter_add_sdiff s hA.isClosed.measurableSet (μ := (ν : Measure X))
    have hdiff : (ν : Measure X) (s \ A) = 0 :=
      le_antisymm ((measure_mono fun _ (h : _ ∈ s \ A) ↦ h.2).trans_eq hν_compl) bot_le
    rw [hdiff, add_zero] at hadd
    exact hadd.symm
  have hsA_eq : s ∩ A = ⋃ a ∈ F.filter (· ∈ s), ({a} : Set X) := by
    ext x
    simp [F, hA.mem_toFinset, and_comm]
  rw [hμs, hνs, hsA_eq,
    measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
      fun _ _ ↦ measurableSet_singleton _,
    measure_biUnion_finset (fun a _ b _ hab ↦ disjoint_singleton.mpr hab)
      fun _ _ ↦ measurableSet_singleton _]
  exact Finset.sum_congr rfl fun a ha ↦
    hsingleton a (hA.mem_toFinset.mp (Finset.mem_filter.mp ha).1)

/-- Characterization of equality of $0$-distance transforms on a finite grid $A$ for measures
supported in $A$. -/
theorem gridNDistanceTransform_zero_eq_iff_of_support_subset {A : Set X} (hA : A.Finite)
    {μ ν : ProbabilityMeasure X}
    (hμ : (μ : Measure X).support ⊆ A) (hν : (ν : Measure X).support ⊆ A) :
    gridNDistanceTransform A 0 μ = gridNDistanceTransform A 0 ν ↔ μ = ν :=
  ⟨eq_of_gridNDistanceTransform_zero_eq_of_support_subset hA hμ hν, fun h ↦ h ▸ rfl⟩

/-- **Finite-grid identifiability for general $n \in \mathbb{N}$**: if $A \subseteq X$ is finite and
$\mu, \nu \in P(X)$ have topological support contained in $A$, then $T_{\mu, A}^n = T_{\nu, A}^n$
implies $\mu = \nu$. -/
theorem eq_of_gridNDistanceTransform_eq_of_support_subset {A : Set X} (hA : A.Finite) (n : ℕ)
    {μ ν : ProbabilityMeasure X}
    (hμ : (μ : Measure X).support ⊆ A) (hν : (ν : Measure X).support ⊆ A)
    (h : gridNDistanceTransform A n μ = gridNDistanceTransform A n ν) : μ = ν := by
  refine eq_of_gridNDistanceTransform_zero_eq_of_support_subset hA hμ hν (funext fun f ↦ ?_)
  exact congrFun h ⟨f.1, gridObservableSubspace_mono A (Nat.zero_le n) f.2⟩

/-- Characterization of equality of grid $n$-distance transforms on a finite grid $A$ for measures
supported in $A$. -/
theorem gridNDistanceTransform_eq_iff_of_support_subset {A : Set X} (hA : A.Finite) (n : ℕ)
    {μ ν : ProbabilityMeasure X}
    (hμ : (μ : Measure X).support ⊆ A) (hν : (ν : Measure X).support ⊆ A) :
    gridNDistanceTransform A n μ = gridNDistanceTransform A n ν ↔ μ = ν :=
  ⟨eq_of_gridNDistanceTransform_eq_of_support_subset hA n hμ hν, fun h ↦ h ▸ rfl⟩

/-- **Metric separation of $d_{p,n}^A$ on laws supported in a finite grid $A$**: for $1 \le p$
and finite $A \subseteq X$, $d_{p,n}^A(\mu, \nu) = 0 \iff \mu = \nu$ whenever
$\mathrm{supp}(\mu), \mathrm{supp}(\nu) \subseteq A$, making $d_{p,n}^A$ a metric on
$\{\mu \in W_p(X) \mid \mathrm{supp}(\mu) \subseteq A\}$. -/
theorem gridObservableWassersteinDist_eq_zero_iff_of_support_subset [StandardBorelSpace X]
    {p : ℝ≥0∞} (hp : 1 ≤ p) {A : Set X} (hA : A.Finite) (n : ℕ)
    {μ ν : TauCeti.WassersteinSpace p X}
    (hμ : ((μ : ProbabilityMeasure X) : Measure X).support ⊆ A)
    (hν : ((ν : ProbabilityMeasure X) : Measure X).support ⊆ A) :
    gridObservableWassersteinDist hp A n μ ν = 0 ↔ μ = ν := by
  refine ⟨fun hzero ↦ ?_, fun h ↦ h ▸ subsetObservableWassersteinDist_self hp _ μ⟩
  have : Fact (1 ≤ p) := ⟨hp⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  refine TauCeti.WassersteinSpace.ext
    (eq_of_gridNDistanceTransform_eq_of_support_subset hA n hμ hν (funext fun f ↦ ?_))
  have hdist_le :
      dist (wassersteinLipschitzTransform μ f.1) (wassersteinLipschitzTransform ν f.1) ≤
        gridObservableWassersteinDist Fact.out A n μ ν := by
    rw [gridObservableWassersteinDist_apply, subsetObservableWassersteinDist_eq_iSup_fact]
    exact le_ciSup (bddAbove_range_dist_wassersteinLipschitzTransform
      (gridObservableSubspace A n) μ ν) f
  have hdist_zero :
      dist (wassersteinLipschitzTransform μ f.1) (wassersteinLipschitzTransform ν f.1) = 0 :=
    le_antisymm (hdist_le.trans_eq hzero) dist_nonneg
  have hed_zero : TauCeti.wassersteinEDist p
      (lipschitzTransform (μ : ProbabilityMeasure X) f.1 : Measure ℝ)
      (lipschitzTransform (ν : ProbabilityMeasure X) f.1 : Measure ℝ) = 0 := by
    have hed : edist (wassersteinLipschitzTransform μ f.1) (wassersteinLipschitzTransform ν f.1) =
        0 := by
      rw [edist_dist, hdist_zero, ENNReal.ofReal_zero]
    simpa only [TauCeti.WassersteinSpace.edist_def, coe_wassersteinLipschitzTransform] using hed
  exact ProbabilityMeasure.toMeasure_injective
    (TauCeti.eq_of_wassersteinEDist_eq_zero hp0 _ _ hed_zero)

end GridInjectivity

/-! ### Discrete grid approximation for observable Wasserstein distances -/

section DiscreteObservableApproximation

variable {X : Type*} [PseudoMetricSpace X] [T1Space X] [MeasurableSpace X] [StandardBorelSpace X]
  [BorelSpace X] [SecondCountableTopology X] {p : ℝ≥0∞}

/-- **Simultaneous discrete grid approximation for subset-supremum observable distances**: given
$1 \le p < \infty$, any observable family $S \subseteq \Lambda(X)$, a finite $\delta$-cover
$A \subseteq X$ ($\delta > 0$), and $\mu, \nu \in W_p(X)$, there exist empirical laws
$\hat{\mu}, \hat{\nu} \in W_p(X)$ supported in $A$ within $S$-observable distance $< \delta$ of
$\mu$ and $\nu$, approximating the $S$-observable distance between $\mu$ and $\nu$ within
$2\delta$. -/
theorem exists_support_subset_subsetObservableWassersteinDist_approx
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (S : Set (MetricObservable X))
    {A : Set X} (hA : A.Finite) {δ : ℝ} (hδ : 0 < δ) (hcov : IsDeltaCover A δ)
    (μ ν : TauCeti.WassersteinSpace p X) :
    ∃ μ_hat ν_hat : TauCeti.WassersteinSpace p X,
      ((μ_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      ((ν_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      (μ_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      (ν_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      subsetObservableWassersteinDist hp S μ μ_hat < δ ∧
      subsetObservableWassersteinDist hp S ν ν_hat < δ ∧
      |subsetObservableWassersteinDist hp S μ ν -
        subsetObservableWassersteinDist hp S μ_hat ν_hat| ≤ 2 * δ := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨μ_hat, hμ_supp, hμ_emp, hμ_dist⟩ :=
    exists_support_subset_dist_lt hp_top hA hδ hcov μ
  obtain ⟨ν_hat, hν_supp, hν_emp, hν_dist⟩ :=
    exists_support_subset_dist_lt hp_top hA hδ hcov ν
  have hμ_obs : subsetObservableWassersteinDist Fact.out S μ μ_hat < δ :=
    (subsetObservableWassersteinDist_le_dist S μ μ_hat).trans_lt hμ_dist
  have hν_obs : subsetObservableWassersteinDist Fact.out S ν ν_hat < δ :=
    (subsetObservableWassersteinDist_le_dist S ν ν_hat).trans_lt hν_dist
  have hupper : subsetObservableWassersteinDist Fact.out S μ_hat ν_hat ≤
      subsetObservableWassersteinDist Fact.out S μ ν + 2 * δ := by
    have htri1 := subsetObservableWassersteinDist_triangle Fact.out S μ_hat μ ν_hat
    have htri2 := subsetObservableWassersteinDist_triangle Fact.out S μ ν ν_hat
    rw [subsetObservableWassersteinDist_comm Fact.out S μ_hat μ] at htri1
    linarith
  have hlower : subsetObservableWassersteinDist Fact.out S μ ν ≤
      subsetObservableWassersteinDist Fact.out S μ_hat ν_hat + 2 * δ := by
    have htri1 := subsetObservableWassersteinDist_triangle Fact.out S μ μ_hat ν
    have htri2 := subsetObservableWassersteinDist_triangle Fact.out S μ_hat ν_hat ν
    rw [subsetObservableWassersteinDist_comm Fact.out S ν_hat ν] at htri2
    linarith
  refine ⟨μ_hat, ν_hat, hμ_supp, hν_supp, hμ_emp, hν_emp, hμ_obs, hν_obs, abs_le.mpr ⟨?_, ?_⟩⟩ <;>
    linarith

/-- **Discrete grid approximation for $d_{p,n}^A$**: for $1 \le p < \infty$, $n \in \mathbb{N}$, a
finite $\delta$-cover $A \subseteq X$ ($\delta > 0$), and $\mu, \nu \in W_p(X)$, there exist
empirical laws $\hat{\mu}, \hat{\nu} \in W_p(X)$ supported in $A$ with
$d_{p,n}^A(\mu, \hat{\mu}) < \delta$, $d_{p,n}^A(\nu, \hat{\nu}) < \delta$, and
$|d_{p,n}^A(\mu, \nu) - d_{p,n}^A(\hat{\mu}, \hat{\nu})| \le 2\delta$. -/
theorem exists_support_subset_gridObservableWassersteinDist_approx
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (n : ℕ)
    {A : Set X} (hA : A.Finite) {δ : ℝ} (hδ : 0 < δ) (hcov : IsDeltaCover A δ)
    (μ ν : TauCeti.WassersteinSpace p X) :
    ∃ μ_hat ν_hat : TauCeti.WassersteinSpace p X,
      ((μ_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      ((ν_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      (μ_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      (ν_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      gridObservableWassersteinDist hp A n μ μ_hat < δ ∧
      gridObservableWassersteinDist hp A n ν ν_hat < δ ∧
      |gridObservableWassersteinDist hp A n μ ν -
        gridObservableWassersteinDist hp A n μ_hat ν_hat| ≤ 2 * δ :=
  exists_support_subset_subsetObservableWassersteinDist_approx hp hp_top
    (gridObservableSubspace A n) hA hδ hcov μ ν

/-- **Discrete grid approximation for $\theta_{p,n}$ ($n < \infty$)**: for $1 \le p < \infty$,
$n \in \mathbb{N}$, a finite $\delta$-cover $A \subseteq X$ ($\delta > 0$), and
$\mu, \nu \in W_p(X)$, there exist empirical laws $\hat{\mu}, \hat{\nu} \in W_p(X)$ supported in
$A$ approximating $\theta_{p,n}(\mu, \nu)$ within $2\delta$. -/
theorem exists_support_subset_restrictedObservableWassersteinDist_approx
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (n : ℕ)
    {A : Set X} (hA : A.Finite) {δ : ℝ} (hδ : 0 < δ) (hcov : IsDeltaCover A δ)
    (μ ν : TauCeti.WassersteinSpace p X) :
    ∃ μ_hat ν_hat : TauCeti.WassersteinSpace p X,
      ((μ_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      ((ν_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      (μ_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      (ν_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      subsetObservableWassersteinDist hp (observableSubspace n) μ μ_hat < δ ∧
      subsetObservableWassersteinDist hp (observableSubspace n) ν ν_hat < δ ∧
      |subsetObservableWassersteinDist hp (observableSubspace n) μ ν -
        subsetObservableWassersteinDist hp (observableSubspace n) μ_hat ν_hat| ≤ 2 * δ :=
  exists_support_subset_subsetObservableWassersteinDist_approx hp hp_top
    (observableSubspace n) hA hδ hcov μ ν

/-- **Discrete grid approximation for $\theta_{p,\infty}$**: for $1 \le p < \infty$, a finite
$\delta$-cover $A \subseteq X$ ($\delta > 0$), and $\mu, \nu \in W_p(X)$, there exist empirical
laws $\hat{\mu}, \hat{\nu} \in W_p(X)$ supported in $A$ approximating
$\theta_{p,\infty}(\mu, \nu)$ within $2\delta$. -/
theorem exists_support_subset_observableSubspaceTop_wassersteinDist_approx
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {A : Set X} (hA : A.Finite) {δ : ℝ} (hδ : 0 < δ) (hcov : IsDeltaCover A δ)
    (μ ν : TauCeti.WassersteinSpace p X) :
    ∃ μ_hat ν_hat : TauCeti.WassersteinSpace p X,
      ((μ_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      ((ν_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      (μ_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      (ν_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      subsetObservableWassersteinDist hp observableSubspaceTop μ μ_hat < δ ∧
      subsetObservableWassersteinDist hp observableSubspaceTop ν ν_hat < δ ∧
      |subsetObservableWassersteinDist hp observableSubspaceTop μ ν -
        subsetObservableWassersteinDist hp observableSubspaceTop μ_hat ν_hat| ≤ 2 * δ :=
  exists_support_subset_subsetObservableWassersteinDist_approx hp hp_top
    observableSubspaceTop hA hδ hcov μ ν

/-- **Discrete grid approximation for $\theta_p$**: for $1 \le p < \infty$, a finite
$\delta$-cover $A \subseteq X$ ($\delta > 0$), and $\mu, \nu \in W_p(X)$, there exist empirical
laws $\hat{\mu}, \hat{\nu} \in W_p(X)$ supported in $A$ approximating $\theta_p(\mu, \nu)$ within
$2\delta$. -/
theorem exists_support_subset_observableWassersteinDist_approx
    (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    {A : Set X} (hA : A.Finite) {δ : ℝ} (hδ : 0 < δ) (hcov : IsDeltaCover A δ)
    (μ ν : TauCeti.WassersteinSpace p X) :
    ∃ μ_hat ν_hat : TauCeti.WassersteinSpace p X,
      ((μ_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      ((ν_hat : ProbabilityMeasure X) : Measure X).support ⊆ A ∧
      (μ_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      (ν_hat : ProbabilityMeasure X) ∈ empiricalMeasures X ∧
      subsetObservableWassersteinDist hp univ μ μ_hat < δ ∧
      subsetObservableWassersteinDist hp univ ν ν_hat < δ ∧
      |subsetObservableWassersteinDist hp univ μ ν -
        subsetObservableWassersteinDist hp univ μ_hat ν_hat| ≤ 2 * δ :=
  exists_support_subset_subsetObservableWassersteinDist_approx hp hp_top
    univ hA hδ hcov μ ν

end DiscreteObservableApproximation

end Papers.arxiv_2605_09916
