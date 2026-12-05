module

public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_2605_09916.LipschitzTransform
public import Papers.arxiv_2605_09916.MetricCoveringDimension

/-!
# Finite Ball-Union Representations and Stratified Injectivity

For a pseudometric or Polish metric space $X$, this module establishes finite observable
representations of open-ball unions and intersections on $\Lambda_n(X)$ and $\hat{\Lambda}_n(X)$,
and proves stratified injectivity of the $n$-distance transform $T_\mu^n$ on measures whose
topological support has metric covering dimension at most $n$.

## Main declarations

- `orderedBallUnionObservable`, `orderedBallUnionObservable_preimage_Iio`,
  `toMeasure_lipschitzTransform_orderedBallUnionObservable_Iio`:
  representation of a finite union of open balls ordered by non-decreasing radii as a sublevel set
  of a single observable in $\Lambda_n(X)$.
- `measureReal_biUnion_finset_eq_sum_nonempty`, `measureReal_biInter_finset_eq_sum_nonempty`,
  `ballSubsetUnionObservable`, `ballSubsetUnionRadius`, `measureReal_iInter_ball_eq_sum`:
  direct and dual inclusion-exclusion on finite measure spaces and signed $\Lambda_n(X)$-sublevel
  expansion of finite intersections of open balls.
- `exists_sum_lipschitzTransform_eq_measureReal_iUnion_ball`:
  signed $\Lambda_n(X)$-sublevel expansion of finite open-ball unions of cover order at most $n$.
- `eq_of_nDistanceTransform_coe_eq_of_mem_supportDimSubspace`,
  `nDistanceTransform_coe_eq_iff_of_mem_supportDimSubspace`,
  `eq_of_nDistanceTransform_coe_eq_of_mem_supportDimStratum`,
  `nDistanceTransform_coe_eq_iff_of_mem_supportDimStratum`,
  `eq_of_wassersteinNDistanceTransform_coe_eq_of_mem_supportDimSubspace`:
  stratified injectivity of $T_\mu^n$ on $\Omega_n(X)$ and $P_n(X)$ for Polish $X$.
- `eq_of_nDistanceTransform_zero_eq_of_mem_empiricalMeasures`,
  `nDistanceTransform_zero_eq_iff_of_mem_empiricalMeasures`,
  `eq_of_nDistanceTransform_coe_eq_of_metricCoveringDim_le`,
  `nDistanceTransform_coe_eq_iff_of_metricCoveringDim_le`:
  injectivity of $T_\mu^0$ on empirical measures $E(X)$ and global injectivity of $T_\mu^n$ when
  $\xi_X \le n$.
- `supNDistanceTransform`, `orderedBallInterObservable`,
  `exists_sum_lipschitzTransform_supObservable_eq_measureReal_iUnion_ball`,
  `eq_of_supNDistanceTransform_coe_eq_of_mem_supportDimSubspace`,
  `supNDistanceTransform_coe_eq_iff_of_mem_supportDimSubspace`:
  dual stratified injectivity for the supremum-observable transform on $\hat{\Lambda}_n(X)$.

## Source correspondence

- `\label{L:uniball}`, `\label{E:hi}`, `\label{E:hn}` (`arXiv:2605.09916`, Section 3):
  `orderedBallUnionObservable`, `orderedBallUnionObservable_mem_observableSubspace`,
  `orderedBallUnionObservable_preimage_Iio`,
  `toMeasure_lipschitzTransform_orderedBallUnionObservable_Iio`.
- `\label{L:mint}`, `\label{E:d-incexc}` (`arXiv:2605.09916`, Section 3):
  `measureReal_biUnion_finset_eq_sum_nonempty`, `measureReal_biInter_finset_eq_sum_nonempty`,
  `ballSubsetUnionObservable`, `ballSubsetUnionRadius`, `measureReal_biInter_ball_eq_sum`,
  `measureReal_iInter_ball_eq_sum`.
- `\label{P:union}`, `\label{E:incexc}`, `\label{E:gint}` (`arXiv:2605.09916`, Section 3):
  `exists_sum_lipschitzTransform_eq_measureReal_iUnion_ball`.
- `\label{T:ninjective}`, `\label{C:oinjective}`, `\label{R:alt}` (`arXiv:2605.09916`, Section 3):
  `eq_of_nDistanceTransform_coe_eq_of_mem_supportDimSubspace`,
  `nDistanceTransform_coe_eq_iff_of_mem_supportDimSubspace`,
  `eq_of_nDistanceTransform_coe_eq_of_mem_supportDimStratum`,
  `nDistanceTransform_coe_eq_iff_of_mem_supportDimStratum`,
  `eq_of_wassersteinNDistanceTransform_coe_eq_of_mem_supportDimSubspace`,
  `eq_of_nDistanceTransform_zero_eq_of_mem_empiricalMeasures`,
  `nDistanceTransform_zero_eq_iff_of_mem_empiricalMeasures`,
  `eq_of_nDistanceTransform_coe_eq_of_metricCoveringDim_le`,
  `nDistanceTransform_coe_eq_iff_of_metricCoveringDim_le`,
  `supNDistanceTransform`, `eq_of_supNDistanceTransform_coe_eq_of_mem_supportDimSubspace`,
  `supNDistanceTransform_coe_eq_iff_of_mem_supportDimSubspace`.
-/

@[expose] public section

namespace Papers.arxiv_2605_09916

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology unitInterval

/-! ### Ordered open-ball unions and inclusion-exclusion -/

section OrderedBallUnion

variable {X : Type*} [PseudoMetricSpace X]

/-- Weighted anchor-wedge observable
$h = f_{a_0} \wedge (r_0 / r_1) f_{a_1} \wedge \cdots \wedge (r_0 / r_n) f_{a_n} \in \Lambda_n(X)$
associated with radii $0 < r_0 \le r_1 \le \cdots \le r_n$. -/
noncomputable def orderedBallUnionObservable {n : ℕ} (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr0 : 0 < r 0) (hr : Monotone r) : MetricObservable X :=
  anchorWedgeObservable (fun i ↦
    ⟨r 0 / r i, div_nonneg hr0.le (hr0.trans_le (hr (Fin.zero_le i))).le,
      div_le_one_of_le₀ (hr (Fin.zero_le i)) (hr0.trans_le (hr (Fin.zero_le i))).le⟩) a

/-- Definitional formula for `orderedBallUnionObservable`. -/
theorem orderedBallUnionObservable_def {n : ℕ} (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr0 : 0 < r 0) (hr : Monotone r) :
    orderedBallUnionObservable a r hr0 hr =
      anchorWedgeObservable (fun i ↦
        ⟨r 0 / r i, div_nonneg hr0.le (hr0.trans_le (hr (Fin.zero_le i))).le,
          div_le_one_of_le₀ (hr (Fin.zero_le i)) (hr0.trans_le (hr (Fin.zero_le i))).le⟩) a :=
  rfl

/-- Every `orderedBallUnionObservable` on $n + 1$ centers lies in $\Lambda_n(X)$. -/
theorem orderedBallUnionObservable_mem_observableSubspace {n : ℕ} (a : Fin (n + 1) → X)
    (r : Fin (n + 1) → ℝ) (hr0 : 0 < r 0) (hr : Monotone r) :
    orderedBallUnionObservable a r hr0 hr ∈ observableSubspace n :=
  anchorWedgeObservable_mem_observableSubspace _ a

/-- **Unequal-radius open-ball union recovery**: for $0 < r_0 \le \cdots \le r_n$,
$h^{-1}((-\infty, r_0)) = \bigcup_{i=0}^n B(a_i, r_i)$. -/
theorem orderedBallUnionObservable_preimage_Iio {n : ℕ} (a : Fin (n + 1) → X)
    (r : Fin (n + 1) → ℝ) (hr0 : 0 < r 0) (hr : Monotone r) :
    ((orderedBallUnionObservable a r hr0 hr : MetricObservable X) : X → ℝ) ⁻¹' Iio (r 0) =
      ⋃ i : Fin (n + 1), ball (a i) (r i) := by
  ext x
  simp only [orderedBallUnionObservable_def, mem_preimage, mem_Iio, anchorWedgeObservable_lt_iff,
    mem_iUnion, mem_ball]
  refine exists_congr fun i ↦ ?_
  have hri : 0 < r i := hr0.trans_le (hr (Fin.zero_le i))
  rw [div_mul_eq_mul_div, div_lt_iff₀ hri, mul_lt_mul_iff_right₀ hr0]

/-- Pushforward measure of $(-\infty, r_0)$ under `orderedBallUnionObservable` equals the measure
of the union $\bigcup_{i=0}^n B(a_i, r_i)$. -/
theorem toMeasure_lipschitzTransform_orderedBallUnionObservable_Iio [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) {n : ℕ} (a : Fin (n + 1) → X)
    (r : Fin (n + 1) → ℝ) (hr0 : 0 < r 0) (hr : Monotone r) :
    (lipschitzTransform μ (orderedBallUnionObservable a r hr0 hr) : Measure ℝ) (Iio (r 0)) =
      (μ : Measure X) (⋃ i : Fin (n + 1), ball (a i) (r i)) := by
  rw [toMeasure_lipschitzTransform_apply _ _ measurableSet_Iio,
    orderedBallUnionObservable_preimage_Iio]

/-- Real-valued pushforward measure identity for `orderedBallUnionObservable`. -/
theorem measureReal_lipschitzTransform_orderedBallUnionObservable_Iio [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : ProbabilityMeasure X) {n : ℕ} (a : Fin (n + 1) → X)
    (r : Fin (n + 1) → ℝ) (hr0 : 0 < r 0) (hr : Monotone r) :
    (lipschitzTransform μ (orderedBallUnionObservable a r hr0 hr) : Measure ℝ).real (Iio (r 0)) =
      (μ : Measure X).real (⋃ i : Fin (n + 1), ball (a i) (r i)) := by
  simp only [Measure.real_def, toMeasure_lipschitzTransform_orderedBallUnionObservable_Iio]

end OrderedBallUnion

section InclusionExclusion

/-- **Direct inclusion-exclusion principle** for real-valued measures of finite unions on a finite
measure space. -/
theorem measureReal_biUnion_finset_eq_sum_nonempty {X ι : Type*}
    [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] (t : Finset ι) (B : ι → Set X)
    (hB : ∀ i, MeasurableSet (B i)) :
    m.real (⋃ i ∈ t, B i) =
      ∑ s ∈ t.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (s.card - 1) * m.real (⋂ i ∈ s, B i) := by
  classical
  induction t using Finset.induction_on generalizing B with
  | empty =>
    have hemp : (∅ : Finset ι).powerset.filter Finset.Nonempty = ∅ := by ext s; simp
    rw [hemp]; simp
  | @insert a u ha ih =>
    have hunion : (⋃ i ∈ insert a u, B i) = B a ∪ ⋃ i ∈ u, B i := by simp
    have hinter : B a ∩ ⋃ i ∈ u, B i = ⋃ i ∈ u, (B a ∩ B i) := by ext x; simp
    have hsplit : m.real (B a ∪ ⋃ i ∈ u, B i) =
        m.real (B a) + m.real (⋃ i ∈ u, B i) - m.real (B a ∩ ⋃ i ∈ u, B i) := by
      have h := measureReal_union_add_inter (μ := m) (s := B a) (t := ⋃ i ∈ u, B i)
        (u.measurableSet_biUnion fun i _ ↦ hB i)
        (measure_ne_top m (B a)) (measure_ne_top m (⋃ i ∈ u, B i))
      linarith
    rw [hunion, hsplit, hinter, ih B hB, ih (fun i ↦ B a ∩ B i) (fun i ↦ (hB a).inter (hB i))]
    let F : Finset ι → ℝ := fun s ↦ (-1 : ℝ) ^ (s.card - 1) * m.real (⋂ i ∈ s, B i)
    have hpow : (insert a u).powerset.filter Finset.Nonempty =
        u.powerset.filter Finset.Nonempty ∪
          (u.powerset.image (insert a)).filter Finset.Nonempty := by
      rw [Finset.powerset_insert, Finset.filter_union]
    have hdisj : Disjoint (u.powerset.filter Finset.Nonempty)
        ((u.powerset.image (insert a)).filter Finset.Nonempty) := by
      rw [Finset.disjoint_left]
      intro s hs himg
      obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp himg).1
      exact ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 (Finset.mem_insert_self a s'))
    have himg_eq : (u.powerset.image (insert a)).filter Finset.Nonempty =
        u.powerset.image (insert a) :=
      Finset.filter_true_of_mem fun s hs ↦ by
        obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hs; exact Finset.insert_nonempty a s'
    have hins_inj : Set.InjOn (insert a) (u.powerset : Set (Finset ι)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have h1 := congrArg (fun w : Finset ι ↦ w.erase a) heq
      have ha1 : a ∉ s₁ := fun h ↦ ha (Finset.mem_powerset.mp hs₁ h)
      have ha2 : a ∉ s₂ := fun h ↦ ha (Finset.mem_powerset.mp hs₂ h)
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using h1
    rw [hpow, Finset.sum_union hdisj, himg_eq, Finset.sum_image hins_inj]
    have hsplit_u : ∑ s ∈ u.powerset, F (insert a s) =
        F {a} + ∑ s ∈ u.powerset.filter Finset.Nonempty, F (insert a s) := by
      have hpart := (Finset.sum_filter_add_sum_filter_not u.powerset Finset.Nonempty
        (fun s ↦ F (insert a s))).symm
      have hemp : u.powerset.filter (fun s ↦ ¬ s.Nonempty) = {∅} := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.not_nonempty_iff_eq_empty,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ Finset.empty_subset u, h⟩⟩
      rw [hpart, hemp, Finset.sum_singleton, add_comm]; rfl
    rw [hsplit_u]
    have hFa : F {a} = m.real (B a) := by simp [F]
    have hterm : ∑ s ∈ u.powerset.filter Finset.Nonempty, F (insert a s) =
        -(∑ s ∈ u.powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (s.card - 1) * m.real (⋂ i ∈ s, (B a ∩ B i))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsne : s.Nonempty := (Finset.mem_filter.mp hs).2
      have ha_s : a ∉ s := fun h ↦ ha (Finset.mem_powerset.mp (Finset.mem_filter.mp hs).1 h)
      have hcard : (insert a s).card - 1 = s.card := by
        rw [Finset.card_insert_of_notMem ha_s]; omega
      have hpow_neg : (-1 : ℝ) ^ s.card = -((-1 : ℝ) ^ (s.card - 1)) := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hsne).ne'
        rw [hk, pow_succ', Nat.succ_sub_one]; ring
      have hset : (⋂ i ∈ insert a s, B i) = ⋂ i ∈ s, (B a ∩ B i) := by
        ext x; simp only [mem_iInter, Finset.mem_insert, mem_inter_iff]
        exact ⟨fun h i hi ↦ ⟨h a (Or.inl rfl), h i (Or.inr hi)⟩,
          fun h i hi ↦ hi.elim (fun hia ↦ hia ▸ (h _ hsne.choose_spec).1) fun his ↦ (h i his).2⟩
      simp only [F, hcard, hpow_neg, hset]; ring
    rw [hFa, hterm]; ring

private lemma sum_neg_one_pow_card_sub_one {ι : Type*} {t : Finset ι} (ht : t.Nonempty) :
    ∑ s ∈ t.powerset.filter Finset.Nonempty, (-1 : ℝ) ^ (s.card - 1) = 1 := by
  classical
  have h := measureReal_biUnion_finset_eq_sum_nonempty (Measure.dirac ()) t
    (fun _ ↦ (univ : Set Unit)) (fun _ ↦ MeasurableSet.univ)
  have huniv : (⋃ i ∈ t, (univ : Set Unit)) = univ := by ext x; simp [ht.exists_mem]
  have hlhs : (Measure.dirac ()).real (⋃ i ∈ t, (univ : Set Unit)) = 1 := by
    rw [huniv]; simp [Measure.real_def]
  have hrhs : ∀ s ∈ t.powerset.filter Finset.Nonempty,
      (Measure.dirac ()).real (⋂ i ∈ s, (univ : Set Unit)) = 1 := by
    intro s _
    have hset : (⋂ i ∈ s, (univ : Set Unit)) = univ := by ext x; simp
    rw [hset]; simp [Measure.real_def]
  have h1 : (1 : ℝ) = ∑ s ∈ t.powerset.filter Finset.Nonempty,
      (-1 : ℝ) ^ (s.card - 1) * (Measure.dirac ()).real (⋂ i ∈ s, (univ : Set Unit)) :=
    hlhs.symm.trans h
  exact (Finset.sum_congr rfl fun s hs ↦ by rw [hrhs s hs, mul_one]).symm.trans h1.symm

/-- **Dual inclusion-exclusion principle** for real-valued measures of nonempty finite
intersections on a finite measure space. -/
theorem measureReal_biInter_finset_eq_sum_nonempty {X ι : Type*}
    [MeasurableSpace X] (m : Measure X) [IsFiniteMeasure m] {t : Finset ι} (ht : t.Nonempty)
    (B : ι → Set X) (hB : ∀ i, MeasurableSet (B i)) :
    m.real (⋂ i ∈ t, B i) =
      ∑ s ∈ t.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (s.card - 1) * m.real (⋃ i ∈ s, B i) := by
  classical
  have hdir := measureReal_biUnion_finset_eq_sum_nonempty m t (fun i ↦ (B i)ᶜ)
    (fun i ↦ (hB i).compl)
  have hunion_compl : (⋃ i ∈ t, (B i)ᶜ) = (⋂ i ∈ t, B i)ᶜ := by ext x; simp
  rw [hunion_compl, measureReal_compl (t.measurableSet_biInter fun i _ ↦ hB i)] at hdir
  have hsum_eq : ∑ s ∈ t.powerset.filter Finset.Nonempty,
      (-1 : ℝ) ^ (s.card - 1) * m.real (⋂ i ∈ s, (B i)ᶜ) =
      m.real univ - ∑ s ∈ t.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (s.card - 1) * m.real (⋃ i ∈ s, B i) := by
    have hcongr : ∑ s ∈ t.powerset.filter Finset.Nonempty,
        (-1 : ℝ) ^ (s.card - 1) * m.real (⋂ i ∈ s, (B i)ᶜ) =
        ∑ s ∈ t.powerset.filter Finset.Nonempty,
          ((-1 : ℝ) ^ (s.card - 1) * m.real univ -
            (-1 : ℝ) ^ (s.card - 1) * m.real (⋃ i ∈ s, B i)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hcompl : (⋂ i ∈ s, (B i)ᶜ) = (⋃ i ∈ s, B i)ᶜ := by ext x; simp
      rw [hcompl, measureReal_compl (s.measurableSet_biUnion fun i _ ↦ hB i)]
      ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_neg_one_pow_card_sub_one ht, one_mul]
  linarith

/-- Canonical equivalence sorting a nonempty finset $s \subseteq \mathrm{Fin}(n + 1)$ in
non-decreasing order of radii $r_i$. -/
noncomputable def sortSubsetEquiv {n : ℕ} (r : Fin (n + 1) → ℝ)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) : Fin ((s.card - 1) + 1) ≃ s :=
  let k : ℕ := s.card - 1
  have hk : k + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.mpr hs)
  let e₀ : Fin (k + 1) ≃ s := (finCongr hk).trans s.equivFin.symm
  (Tuple.sort (fun j : Fin (k + 1) ↦ r (e₀ j).1)).trans e₀

/-- Radii along `sortSubsetEquiv` are monotone non-decreasing. -/
theorem monotone_sortSubsetEquiv_radius {n : ℕ} (r : Fin (n + 1) → ℝ)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    Monotone (fun j : Fin ((s.card - 1) + 1) ↦ r (sortSubsetEquiv r s hs j).1) := by
  let k : ℕ := s.card - 1
  have hk : k + 1 = s.card := Nat.sub_add_cancel (Finset.card_pos.mpr hs)
  let e₀ : Fin (k + 1) ≃ s := (finCongr hk).trans s.equivFin.symm
  exact Tuple.monotone_sort (fun j : Fin (k + 1) ↦ r (e₀ j).1)

/-- Observable $h_s \in \Lambda_{|s| - 1}(X)$ representing the union $\bigcup_{i \in s} B(a_i, r_i)$
obtained by sorting the balls indexed by $s$ in non-decreasing order of radii. -/
noncomputable def ballSubsetUnionObservable {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ) (hr : ∀ i, 0 < r i)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) : MetricObservable X :=
  let e := sortSubsetEquiv r s hs
  orderedBallUnionObservable (fun j ↦ a (e j).1) (fun j ↦ r (e j).1) (hr (e 0).1)
    (monotone_sortSubsetEquiv_radius r s hs)

/-- Threshold radius $r_s > 0$ (minimum radius among $i \in s$) associated with
`ballSubsetUnionObservable`. -/
noncomputable def ballSubsetUnionRadius {n : ℕ} (r : Fin (n + 1) → ℝ)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) : ℝ :=
  r (sortSubsetEquiv r s hs 0).1

/-- Positivity of `ballSubsetUnionRadius`. -/
theorem ballSubsetUnionRadius_pos {n : ℕ} {r : Fin (n + 1) → ℝ} (hr : ∀ i, 0 < r i)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) : 0 < ballSubsetUnionRadius r s hs :=
  hr _

/-- Every `ballSubsetUnionObservable` belongs to $\Lambda_{|s| - 1}(X)$. -/
theorem ballSubsetUnionObservable_mem_observableSubspace {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ) (hr : ∀ i, 0 < r i)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    ballSubsetUnionObservable a r hr s hs ∈ observableSubspace (s.card - 1) := by
  rw [ballSubsetUnionObservable]
  exact orderedBallUnionObservable_mem_observableSubspace _ _ _ _

/-- Sublevel set $(-\infty, r_s)$ of `ballSubsetUnionObservable` equals
$\bigcup_{i \in s} B(a_i, r_i)$. -/
theorem ballSubsetUnionObservable_preimage_Iio {X : Type*} [PseudoMetricSpace X] {n : ℕ}
    (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ) (hr : ∀ i, 0 < r i)
    (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    ((ballSubsetUnionObservable a r hr s hs : MetricObservable X) : X → ℝ) ⁻¹'
        Iio (ballSubsetUnionRadius r s hs) =
      ⋃ i ∈ s, ball (a i) (r i) := by
  let e := sortSubsetEquiv r s hs
  rw [ballSubsetUnionObservable, ballSubsetUnionRadius, orderedBallUnionObservable_preimage_Iio]
  ext x
  simp only [mem_iUnion]
  refine ⟨fun ⟨j, hx⟩ ↦ ⟨(e j).1, (e j).2, hx⟩, fun ⟨i, his, hx⟩ ↦ ?_⟩
  exact ⟨e.symm ⟨i, his⟩, by simpa [e] using hx⟩

/-- Real-valued pushforward measure identity for `ballSubsetUnionObservable`. -/
theorem measureReal_lipschitzTransform_ballSubsetUnionObservable_Iio
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) {n : ℕ} (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr : ∀ i, 0 < r i) (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    (lipschitzTransform μ (ballSubsetUnionObservable a r hr s hs) : Measure ℝ).real
        (Iio (ballSubsetUnionRadius r s hs)) =
      (μ : Measure X).real (⋃ i ∈ s, ball (a i) (r i)) := by
  rw [Measure.real_def, Measure.real_def, toMeasure_lipschitzTransform_apply _ _ measurableSet_Iio,
    ballSubsetUnionObservable_preimage_Iio]

/-- **Dual inclusion-exclusion formula for finite intersections of open balls**: for any nonempty
subset $t \subseteq \{0, \ldots, n\}$, $\mu(\bigcap_{i \in t} B(a_i, r_i))$ is a signed sum over
nonempty $s \subseteq t$ of pushforwards by `ballSubsetUnionObservable`. -/
theorem measureReal_biInter_ball_eq_sum
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) {n : ℕ} (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr : ∀ i, 0 < r i) {t : Finset (Fin (n + 1))} (ht : t.Nonempty) :
    (μ : Measure X).real (⋂ i ∈ t, ball (a i) (r i)) =
      ∑ s ∈ (t.powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (s.1.card - 1) *
          (lipschitzTransform μ
            (ballSubsetUnionObservable a r hr s.1 (Finset.mem_filter.mp s.2).2) :
              Measure ℝ).real
            (Iio (ballSubsetUnionRadius r s.1 (Finset.mem_filter.mp s.2).2)) := by
  rw [measureReal_biInter_finset_eq_sum_nonempty (μ : Measure X) ht (fun i ↦ ball (a i) (r i))
    (fun _ ↦ isOpen_ball.measurableSet)]
  rw [← Finset.sum_attach (t.powerset.filter Finset.Nonempty)
    (fun s ↦ (-1 : ℝ) ^ (s.card - 1) * (μ : Measure X).real (⋃ i ∈ s, ball (a i) (r i)))]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [measureReal_lipschitzTransform_ballSubsetUnionObservable_Iio]

/-- **Dual inclusion-exclusion formula for full open-ball intersections**:
$\mu(\bigcap_{i=0}^n B(a_i, r_i))$ is a signed sum over nonempty subsets $s$ of
pushforwards by `ballSubsetUnionObservable`. -/
theorem measureReal_iInter_ball_eq_sum
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : ProbabilityMeasure X) {n : ℕ} (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr : ∀ i, 0 < r i) :
    (μ : Measure X).real (⋂ i : Fin (n + 1), ball (a i) (r i)) =
      ∑ s ∈ ((Finset.univ : Finset (Fin (n + 1))).powerset.filter Finset.Nonempty).attach,
        (-1 : ℝ) ^ (s.1.card - 1) *
          (lipschitzTransform μ
            (ballSubsetUnionObservable a r hr s.1 (Finset.mem_filter.mp s.2).2) :
              Measure ℝ).real
            (Iio (ballSubsetUnionRadius r s.1 (Finset.mem_filter.mp s.2).2)) := by
  have huniv : (⋂ i : Fin (n + 1), ball (a i) (r i)) =
      ⋂ i ∈ (Finset.univ : Finset (Fin (n + 1))), ball (a i) (r i) := by simp
  rw [huniv]
  exact measureReal_biInter_ball_eq_sum μ a r hr Finset.univ_nonempty

/-- **Bounded-multiplicity open-ball union formula**: if a finite family of open balls
$B(a_i, r_i)$ ($0 \le i \le N$) has intersection order at most $n$, then for every Borel
probability measure $\mu$, $\mu(\bigcup_{i=0}^N B(a_i, r_i))$ is a finite $\pm 1$-combination of
sublevel measures of observables in $\Lambda_n(X)$. -/
theorem exists_sum_lipschitzTransform_eq_measureReal_iUnion_ball
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {N n : ℕ} (a : Fin (N + 1) → X) (r : Fin (N + 1) → ℝ) (hr : ∀ i, 0 < r i)
    (hord : HasCoverOrderLE (fun i ↦ ball (a i) (r i)) n) :
    ∃ (m : ℕ) (ε : Fin m → ℝ) (φ : Fin m → MetricObservable X) (t : Fin m → ℝ),
      (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∀ j, φ j ∈ observableSubspace n) ∧
      (∀ j, 0 < t j) ∧
      ∀ μ : ProbabilityMeasure X,
        (μ : Measure X).real (⋃ i : Fin (N + 1), ball (a i) (r i)) =
          ∑ j : Fin m, ε j * (lipschitzTransform μ (φ j) : Measure ℝ).real (Iio (t j)) := by
  classical
  let outerIdx := {s : Finset (Fin (N + 1)) // s.Nonempty ∧ s.card ≤ n + 1}
  let idx := Σ s : outerIdx, {u : Finset (Fin (N + 1)) // u ∈ s.1.powerset.filter Finset.Nonempty}
  let m : ℕ := Fintype.card idx
  let e : Fin m ≃ idx := (Fintype.equivFin idx).symm
  let ε : Fin m → ℝ := fun j ↦ (-1 : ℝ) ^ ((e j).1.1.card - 1) * (-1 : ℝ) ^ ((e j).2.1.card - 1)
  let φ : Fin m → MetricObservable X := fun j ↦
    ballSubsetUnionObservable a r hr (e j).2.1 (Finset.mem_filter.mp (e j).2.2).2
  let t : Fin m → ℝ := fun j ↦
    ballSubsetUnionRadius r (e j).2.1 (Finset.mem_filter.mp (e j).2.2).2
  refine ⟨m, ε, φ, t, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ballSubsetUnionRadius_pos hr _ _, fun μ ↦ ?_⟩
  · rcases neg_one_pow_eq_or ℝ ((e j).1.1.card - 1) with h1 | h1 <;>
      rcases neg_one_pow_eq_or ℝ ((e j).2.1.card - 1) with h2 | h2 <;>
      simp [ε, h1, h2]
  · have hsub : (e j).2.1 ⊆ (e j).1.1 :=
      Finset.mem_powerset.mp (Finset.mem_filter.mp (e j).2.2).1
    have hcard : (e j).2.1.card - 1 ≤ n := by
      have := (Finset.card_le_card hsub).trans (e j).1.2.2
      omega
    exact observableSubspace_mono hcard
      (ballSubsetUnionObservable_mem_observableSubspace a r hr _ _)
  · have huniv : (⋃ i : Fin (N + 1), ball (a i) (r i)) =
        ⋃ i ∈ (Finset.univ : Finset (Fin (N + 1))), ball (a i) (r i) := by simp
    rw [huniv, measureReal_biUnion_finset_eq_sum_nonempty (μ : Measure X) Finset.univ
      (fun i ↦ ball (a i) (r i)) (fun _ ↦ isOpen_ball.measurableSet)]
    have htrunc :
        ∑ s ∈ (Finset.univ : Finset (Fin (N + 1))).powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (s.card - 1) * (μ : Measure X).real (⋂ i ∈ s, ball (a i) (r i)) =
        ∑ s ∈ (Finset.univ : Finset (Fin (N + 1))).powerset.filter
            (fun s ↦ s.Nonempty ∧ s.card ≤ n + 1),
          (-1 : ℝ) ^ (s.card - 1) * (μ : Measure X).real (⋂ i ∈ s, ball (a i) (r i)) := by
      refine (Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)).symm
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.1⟩
      · have hs_mem := Finset.mem_filter.mp hs
        have hgt : n + 1 < s.card := by
          by_contra! hle
          exact hnot (Finset.mem_filter.mpr ⟨hs_mem.1, hs_mem.2, hle⟩)
        rw [hasCoverOrderLE_iff.mp hord s hgt]
        simp
    rw [htrunc]
    have houter :
        ∑ s ∈ (Finset.univ : Finset (Fin (N + 1))).powerset.filter
            (fun s ↦ s.Nonempty ∧ s.card ≤ n + 1),
          (-1 : ℝ) ^ (s.card - 1) * (μ : Measure X).real (⋂ i ∈ s, ball (a i) (r i)) =
        ∑ s : outerIdx,
          (-1 : ℝ) ^ (s.1.card - 1) * (μ : Measure X).real (⋂ i ∈ s.1, ball (a i) (r i)) := by
      refine Finset.sum_bij (fun s hs ↦ ⟨s, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_ (fun _ _ ↦ rfl)
      intro s _
      exact ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), s.2⟩,
        Subtype.ext rfl⟩
    rw [houter]
    have hinner : ∀ s : outerIdx,
        (-1 : ℝ) ^ (s.1.card - 1) * (μ : Measure X).real (⋂ i ∈ s.1, ball (a i) (r i)) =
          ∑ u : {u : Finset (Fin (N + 1)) // u ∈ s.1.powerset.filter Finset.Nonempty},
            (-1 : ℝ) ^ (s.1.card - 1) * (-1 : ℝ) ^ (u.1.card - 1) *
              (lipschitzTransform μ
                (ballSubsetUnionObservable a r hr u.1 (Finset.mem_filter.mp u.2).2) :
                  Measure ℝ).real
                (Iio (ballSubsetUnionRadius r u.1 (Finset.mem_filter.mp u.2).2)) := by
      intro s
      rw [measureReal_biInter_ball_eq_sum μ a r hr s.2.1, Finset.mul_sum, Finset.univ_eq_attach]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [hinner]
    let f : idx → ℝ := fun x ↦
      (-1 : ℝ) ^ (x.1.1.card - 1) * (-1 : ℝ) ^ (x.2.1.card - 1) *
        (lipschitzTransform μ
          (ballSubsetUnionObservable a r hr x.2.1 (Finset.mem_filter.mp x.2.2).2) :
            Measure ℝ).real
          (Iio (ballSubsetUnionRadius r x.2.1 (Finset.mem_filter.mp x.2.2).2))
    change ∑ s : outerIdx, ∑ u, f ⟨s, u⟩ = ∑ j : Fin m, f (e j)
    rw [← Fintype.sum_sigma]
    exact (Equiv.sum_comp e f).symm

end InclusionExclusion

/-! ### Stratified injectivity on $\Omega_n(X)$ and $P_n(X)$ -/

section StratifiedInjectivity

private lemma measure_eq_of_isCompact_of_hasBallCoveringDimLE
    {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} {Λ : Set (MetricObservable X)}
    (hΛ : ∀ {N : ℕ} (a : Fin (N + 1) → X) (r : Fin (N + 1) → ℝ), (∀ i, 0 < r i) →
      HasCoverOrderLE (fun i ↦ ball (a i) (r i)) n →
      ∃ (m : ℕ) (ε : Fin m → ℝ) (φ : Fin m → MetricObservable X) (t : Fin m → ℝ),
        (∀ j, φ j ∈ Λ) ∧ ∀ η : ProbabilityMeasure X,
          (η : Measure X).real (⋃ i : Fin (N + 1), ball (a i) (r i)) =
            ∑ j : Fin m, ε j * (lipschitzTransform η (φ j) : Measure ℝ).real (Iio (t j)))
    {μ ν : ProbabilityMeasure X}
    (h : ∀ f ∈ Λ, lipschitzTransform μ f = lipschitzTransform ν f)
    {K : Set X} (hK : IsCompact K) (hdimK : HasBallCoveringDimLE X K n) :
    (μ : Measure X) K = (ν : Measure X) K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp
  · let K_seq : ℕ → Set X := fun m ↦ ⋃ x : K, ball x.1 (1 / (m + 1 : ℝ))
    have hK_sub_seq : ∀ m : ℕ, K ⊆ K_seq m := fun m y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, mem_ball_self (by positivity)⟩
    have hL_ex : ∀ m : ℕ, ∃ L : Set X, K ⊆ L ∧ L ⊆ K_seq m ∧
        (μ : Measure X) L = (ν : Measure X) L := by
      intro m
      obtain ⟨N, a, r, hr, _, href, hKL, hord⟩ :=
        hdimK.exists_fin_ball_refinement_of_isCompact hK hKne
          (fun _ ↦ isOpen_ball) (hK_sub_seq m)
      let L : Set X := ⋃ j : Fin (N + 1), ball (a j) (r j)
      refine ⟨L, hKL, fun y hy ↦ ?_, ?_⟩
      · obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
        obtain ⟨x, hsub⟩ := href j
        exact mem_iUnion.mpr ⟨x, hsub hyj⟩
      · obtain ⟨k, ε, φ, t, hφ, hrep⟩ := hΛ a r hr hord
        have hreal : (μ : Measure X).real L = (ν : Measure X).real L := by
          rw [hrep μ, hrep ν]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [h (φ j) (hφ j)]
        exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal
    choose L hKL hLK hL_eq using hL_ex
    have hiInter_eq : (⋂ m : ℕ, K_seq m) = K := by
      refine Subset.antisymm (fun y hy ↦ ?_) (subset_iInter hK_sub_seq)
      have htend : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m + 1 : ℝ)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have hinf_le : Metric.infDist y K ≤ 0 := by
        refine ge_of_tendsto' htend fun m ↦ ?_
        obtain ⟨x, hx⟩ := mem_iUnion.mp (mem_iInter.mp hy m)
        exact (Metric.infDist_le_dist_of_mem x.2).trans (mem_ball.mp hx).le
      exact (hK.isClosed.mem_iff_infDist_zero hKne).mpr
        (le_antisymm hinf_le Metric.infDist_nonneg)
    have hK_anti : Antitone K_seq := fun m₁ m₂ hm y hy ↦ by
      obtain ⟨x, hx⟩ := mem_iUnion.mp hy
      have hle : (1 : ℝ) / (m₂ + 1 : ℝ) ≤ 1 / (m₁ + 1 : ℝ) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
      exact mem_iUnion.mpr ⟨x, ball_subset_ball hle hx⟩
    have hK_meas : ∀ m : ℕ, MeasurableSet (K_seq m) := fun _ ↦
      (isOpen_iUnion fun _ ↦ isOpen_ball).measurableSet
    have hlim : ∀ η : ProbabilityMeasure X,
        Tendsto (fun m ↦ (η : Measure X) (L m)) atTop (𝓝 ((η : Measure X) K)) := by
      intro η
      have hlim_seq : Tendsto (fun m ↦ (η : Measure X) (K_seq m)) atTop
          (𝓝 ((η : Measure X) K)) := by
        rw [← hiInter_eq]
        exact tendsto_measure_iInter_atTop (fun m ↦ (hK_meas m).nullMeasurableSet) hK_anti
          ⟨0, measure_ne_top _ _⟩
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_seq
        (fun m ↦ measure_mono (hKL m)) (fun m ↦ measure_mono (hLK m))
    have hμ_lim := hlim μ
    simp_rw [hL_eq] at hμ_lim
    exact tendsto_nhds_unique hμ_lim (hlim ν)

private lemma measure_le_of_forall_mem_observableClass_eq
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} {Λ : Set (MetricObservable X)}
    (hΛ : ∀ {N : ℕ} (a : Fin (N + 1) → X) (r : Fin (N + 1) → ℝ), (∀ i, 0 < r i) →
      HasCoverOrderLE (fun i ↦ ball (a i) (r i)) n →
      ∃ (m : ℕ) (ε : Fin m → ℝ) (φ : Fin m → MetricObservable X) (t : Fin m → ℝ),
        (∀ j, φ j ∈ Λ) ∧ ∀ η : ProbabilityMeasure X,
          (η : Measure X).real (⋃ i : Fin (N + 1), ball (a i) (r i)) =
            ∑ j : Fin m, ε j * (lipschitzTransform η (φ j) : Measure ℝ).real (Iio (t j)))
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimSubspace X n)
    (h : ∀ f ∈ Λ, lipschitzTransform μ f = lipschitzTransform ν f) :
    (μ : Measure X) ≤ (ν : Measure X) := by
  refine Measure.le_iff.mpr fun A hA ↦ ?_
  have hS : (μ : Measure X) ((μ : Measure X).supportᶜ) = 0 := Measure.measure_compl_support
  let B : Set X := A ∩ (μ : Measure X).support
  have hB_meas : MeasurableSet B := hA.inter Measure.isClosed_support.measurableSet
  have hμA_eq_B : (μ : Measure X) A = (μ : Measure X) B := by
    rw [← measure_inter_add_sdiff A Measure.isClosed_support.measurableSet, sdiff_eq,
      measure_mono_null inter_subset_right hS, add_zero]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨K, hKB, hK, hKB_lt⟩ := hB_meas.exists_isCompact_lt_add
    (measure_ne_top (μ : Measure X) B) (ENNReal.coe_pos.mpr hε).ne'
  have hdimS : HasBallCoveringDimLE X ((μ : Measure X).support) n :=
    metricCoveringDimSet_le_nat_iff.mp (mem_supportDimSubspace_iff.mp hμ)
  have hdimK : HasBallCoveringDimLE X K n :=
    hasBallCoveringDimLE_of_isClosed_subset hK.isClosed (hKB.trans inter_subset_right) hdimS
  have hK_eq : (μ : Measure X) K = (ν : Measure X) K :=
    measure_eq_of_isCompact_of_hasBallCoveringDimLE hΛ h hK hdimK
  calc (μ : Measure X) A = (μ : Measure X) B := hμA_eq_B
    _ ≤ (μ : Measure X) K + (ε : ℝ≥0∞) := hKB_lt.le
    _ = (ν : Measure X) K + (ε : ℝ≥0∞) := by rw [hK_eq]
    _ ≤ (ν : Measure X) A + (ε : ℝ≥0∞) :=
        add_le_add_left (measure_mono (hKB.trans inter_subset_left)) _

private lemma eq_of_forall_mem_observableClass_eq
    {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {n : ℕ} {Λ : Set (MetricObservable X)}
    (hΛ : ∀ {N : ℕ} (a : Fin (N + 1) → X) (r : Fin (N + 1) → ℝ), (∀ i, 0 < r i) →
      HasCoverOrderLE (fun i ↦ ball (a i) (r i)) n →
      ∃ (m : ℕ) (ε : Fin m → ℝ) (φ : Fin m → MetricObservable X) (t : Fin m → ℝ),
        (∀ j, φ j ∈ Λ) ∧ ∀ η : ProbabilityMeasure X,
          (η : Measure X).real (⋃ i : Fin (N + 1), ball (a i) (r i)) =
            ∑ j : Fin m, ε j * (lipschitzTransform η (φ j) : Measure ℝ).real (Iio (t j)))
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimSubspace X n)
    (hν : ν ∈ supportDimSubspace X n)
    (h : ∀ f ∈ Λ, lipschitzTransform μ f = lipschitzTransform ν f) : μ = ν :=
  ProbabilityMeasure.toMeasure_injective <| le_antisymm
    (measure_le_of_forall_mem_observableClass_eq hΛ hμ h)
    (measure_le_of_forall_mem_observableClass_eq hΛ hν fun f hf ↦ (h f hf).symm)

section PolishStratifiedInjectivity

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Stratified injectivity on $\Omega_n(X)$**: on a Polish metric space $X$, if
$\mu, \nu \in \Omega_n(X)$ have equal $n$-distance transforms $T_\mu^n = T_\nu^n$, then
$\mu = \nu$. -/
theorem eq_of_nDistanceTransform_coe_eq_of_mem_supportDimSubspace {n : ℕ}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimSubspace X n)
    (hν : ν ∈ supportDimSubspace X n) (h : nDistanceTransform n μ = nDistanceTransform n ν) :
    μ = ν := by
  refine eq_of_forall_mem_observableClass_eq (Λ := observableSubspace n)
    (fun a r hr hord ↦ ?_) hμ hν (fun f hf ↦ congrFun h ⟨f, by simpa using hf⟩)
  obtain ⟨m, ε, φ, t, _, hφ, _, hrep⟩ :=
    exists_sum_lipschitzTransform_eq_measureReal_iUnion_ball a r hr hord
  exact ⟨m, ε, φ, t, hφ, hrep⟩

/-- Equivalence form of stratified injectivity on $\Omega_n(X)$: for $\mu, \nu \in \Omega_n(X)$,
$T_\mu^n = T_\nu^n \iff \mu = \nu$. -/
theorem nDistanceTransform_coe_eq_iff_of_mem_supportDimSubspace {n : ℕ}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimSubspace X n)
    (hν : ν ∈ supportDimSubspace X n) :
    nDistanceTransform n μ = nDistanceTransform n ν ↔ μ = ν :=
  ⟨eq_of_nDistanceTransform_coe_eq_of_mem_supportDimSubspace hμ hν, fun h ↦ h ▸ rfl⟩

/-- **Stratified injectivity on $P_n(X)$**: on a Polish metric space $X$, if
$\mu, \nu \in P_n(X)$ satisfy $T_\mu^n = T_\nu^n$, then $\mu = \nu$. -/
theorem eq_of_nDistanceTransform_coe_eq_of_mem_supportDimStratum {n : ℕ}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimStratum X n)
    (hν : ν ∈ supportDimStratum X n) (h : nDistanceTransform n μ = nDistanceTransform n ν) :
    μ = ν :=
  eq_of_nDistanceTransform_coe_eq_of_mem_supportDimSubspace
    (mem_supportDimSubspace_iff.mpr (mem_supportDimStratum_iff.mp hμ).le)
    (mem_supportDimSubspace_iff.mpr (mem_supportDimStratum_iff.mp hν).le) h

/-- Equivalence form of stratified injectivity on $P_n(X)$: for $\mu, \nu \in P_n(X)$,
$T_\mu^n = T_\nu^n \iff \mu = \nu$. -/
theorem nDistanceTransform_coe_eq_iff_of_mem_supportDimStratum {n : ℕ}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimStratum X n)
    (hν : ν ∈ supportDimStratum X n) :
    nDistanceTransform n μ = nDistanceTransform n ν ↔ μ = ν :=
  ⟨eq_of_nDistanceTransform_coe_eq_of_mem_supportDimStratum hμ hν, fun h ↦ h ▸ rfl⟩

/-- **Wasserstein stratified injectivity on $\Omega_n(X)$**: for $\mu, \nu \in W_p(X)$ whose
underlying probability measures lie in $\Omega_n(X)$, $T_\mu^n = T_\nu^n$ implies $\mu = \nu$. -/
theorem eq_of_wassersteinNDistanceTransform_coe_eq_of_mem_supportDimSubspace {p : ℝ≥0∞} {n : ℕ}
    {μ ν : TauCeti.WassersteinSpace p X}
    (hμ : (μ : ProbabilityMeasure X) ∈ supportDimSubspace X n)
    (hν : (ν : ProbabilityMeasure X) ∈ supportDimSubspace X n)
    (h : wassersteinNDistanceTransform n μ = wassersteinNDistanceTransform n ν) : μ = ν := by
  refine TauCeti.WassersteinSpace.ext <|
    eq_of_nDistanceTransform_coe_eq_of_mem_supportDimSubspace hμ hν <| funext fun f ↦ ?_
  simpa only [coe_wassersteinNDistanceTransform] using
    congrArg TauCeti.WassersteinSpace.toProbabilityMeasure (congrFun h f)

/-- **Injectivity of $T_\mu^0$ on empirical measures**: on a Polish metric space $X$, if
$\mu, \nu \in E(X)$ satisfy $T_\mu^0 = T_\nu^0$, then $\mu = \nu$. -/
theorem eq_of_nDistanceTransform_zero_eq_of_mem_empiricalMeasures
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ empiricalMeasures X)
    (hν : ν ∈ empiricalMeasures X)
    (h : nDistanceTransform (0 : ℕ) μ = nDistanceTransform (0 : ℕ) ν) : μ = ν :=
  eq_of_nDistanceTransform_coe_eq_of_mem_supportDimSubspace
    (empiricalMeasures_subset_supportDimSubspace_zero X hμ)
    (empiricalMeasures_subset_supportDimSubspace_zero X hν) h

/-- Equivalence form of injectivity of $T_\mu^0$ on empirical measures $E(X)$: for
$\mu, \nu \in E(X)$, $T_\mu^0 = T_\nu^0 \iff \mu = \nu$. -/
theorem nDistanceTransform_zero_eq_iff_of_mem_empiricalMeasures
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ empiricalMeasures X)
    (hν : ν ∈ empiricalMeasures X) :
    nDistanceTransform (0 : ℕ) μ = nDistanceTransform (0 : ℕ) ν ↔ μ = ν :=
  ⟨eq_of_nDistanceTransform_zero_eq_of_mem_empiricalMeasures hμ hν, fun h ↦ h ▸ rfl⟩

/-- **Global injectivity of $T_\mu^n$ under bounded ambient dimension**: if $X$ is Polish with
$\xi_X \le n$, then $T_\mu^n = T_\nu^n$ implies $\mu = \nu$ for all $\mu, \nu \in P(X)$. -/
theorem eq_of_nDistanceTransform_coe_eq_of_metricCoveringDim_le {n : ℕ}
    (hdim : metricCoveringDim X ≤ n) {μ ν : ProbabilityMeasure X}
    (h : nDistanceTransform n μ = nDistanceTransform n ν) : μ = ν :=
  eq_of_nDistanceTransform_coe_eq_of_mem_supportDimSubspace
    (supportDimSubspace_eq_univ_of_metricCoveringDim_le hdim ▸ mem_univ μ)
    (supportDimSubspace_eq_univ_of_metricCoveringDim_le hdim ▸ mem_univ ν) h

/-- Equivalence form of global injectivity of $T_\mu^n$ when $\xi_X \le n$. -/
theorem nDistanceTransform_coe_eq_iff_of_metricCoveringDim_le {n : ℕ}
    (hdim : metricCoveringDim X ≤ n) (μ ν : ProbabilityMeasure X) :
    nDistanceTransform n μ = nDistanceTransform n ν ↔ μ = ν :=
  ⟨eq_of_nDistanceTransform_coe_eq_of_metricCoveringDim_le hdim, fun h ↦ h ▸ rfl⟩

/-- Injectivity of `nDistanceTransform n` on $P(X)$ when $X$ is Polish with $\xi_X \le n$. -/
theorem nDistanceTransform_coe_injective_of_metricCoveringDim_le {n : ℕ}
    (hdim : metricCoveringDim X ≤ n) : Injective (nDistanceTransform (X := X) n) :=
  fun _ _ ↦ eq_of_nDistanceTransform_coe_eq_of_metricCoveringDim_le hdim

end PolishStratifiedInjectivity
end StratifiedInjectivity

/-! ### Dual supremum-observable transform $\hat{T}_\mu^n$ on $\hat{\Lambda}_n(X)$ -/

section DualSupTransform

section DualDef

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The **dual $n$-distance transform** $\hat{T}_\mu^n \colon \hat{\Lambda}_n(X) \to
P(\mathbb{R})$ ($0 \le n \le \infty$), restricting `lipschitzTransform μ` to
`supObservableSubspaceENat n`. -/
noncomputable def supNDistanceTransform (n : ℕ∞) (μ : ProbabilityMeasure X)
    (f : supObservableSubspaceENat (X := X) n) : ProbabilityMeasure ℝ :=
  lipschitzTransform μ f.1

/-- Definitional formula for `supNDistanceTransform`. -/
theorem supNDistanceTransform_def (n : ℕ∞) (μ : ProbabilityMeasure X)
    (f : supObservableSubspaceENat (X := X) n) :
    supNDistanceTransform n μ f = lipschitzTransform μ f.1 := rfl

@[simp, grind =] theorem supNDistanceTransform_apply (n : ℕ∞) (μ : ProbabilityMeasure X)
    (f : supObservableSubspaceENat (X := X) n) :
    supNDistanceTransform n μ f = lipschitzTransform μ f.1 := rfl

end DualDef

section OrderedBallInter

variable {X : Type*} [PseudoMetricSpace X]

/-- Inclusion $\hat{\Lambda}_n(X) \subseteq \hat{\Lambda}_{n+1}(X)$ obtained by repeating the
first anchor. -/
theorem supObservableSubspace_subset_succ (n : ℕ) :
    supObservableSubspace (X := X) n ⊆ supObservableSubspace (n + 1) := by
  rintro _ ⟨α, a, rfl⟩
  let α' : Fin (n + 2) → unitInterval := Fin.snoc α (α 0)
  let a' : Fin (n + 2) → X := Fin.snoc a (a 0)
  refine ⟨α', a', MetricObservable.ext fun x ↦ ?_⟩
  simp only [anchorSupObservable_apply]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro j _
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have hle := Finset.le_sup' (s := Finset.univ)
        (fun i : Fin (n + 1) ↦ (α i : ℝ) * dist x (a i)) (Finset.mem_univ (0 : Fin (n + 1)))
      simpa only [α', a', Fin.snoc_last] using hle
    · have hle := Finset.le_sup' (s := Finset.univ)
        (fun k : Fin (n + 1) ↦ (α k : ℝ) * dist x (a k)) (Finset.mem_univ (i : Fin (n + 1)))
      simpa only [α', a', Fin.snoc_castSucc] using hle
  · rw [Finset.sup'_le_iff]; intro i _
    have hle := Finset.le_sup' (s := Finset.univ)
      (fun j : Fin (n + 2) ↦ (α' j : ℝ) * dist x (a' j))
      (Finset.mem_univ (Fin.castSucc i : Fin (n + 2)))
    simpa only [α', a', Fin.snoc_castSucc] using hle

/-- Monotonicity of the dual observable hierarchy $n \mapsto \hat{\Lambda}_n(X)$. -/
theorem supObservableSubspace_mono : Monotone (supObservableSubspace (X := X)) :=
  monotone_nat_of_le_succ supObservableSubspace_subset_succ

/-- Weighted anchor-supremum observable
$g = f_{a_0} \vee (r_0 / r_1) f_{a_1} \vee \cdots \vee (r_0 / r_n) f_{a_n} \in
\hat{\Lambda}_n(X)$ associated with radii $0 < r_0 \le r_1 \le \cdots \le r_n$. -/
noncomputable def orderedBallInterObservable {n : ℕ} (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr0 : 0 < r 0) (hr : Monotone r) : MetricObservable X :=
  anchorSupObservable (fun i ↦
    ⟨r 0 / r i, div_nonneg hr0.le (hr0.trans_le (hr (Fin.zero_le i))).le,
      div_le_one_of_le₀ (hr (Fin.zero_le i)) (hr0.trans_le (hr (Fin.zero_le i))).le⟩) a

/-- Definitional formula for `orderedBallInterObservable`. -/
theorem orderedBallInterObservable_def {n : ℕ} (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr0 : 0 < r 0) (hr : Monotone r) :
    orderedBallInterObservable a r hr0 hr =
      anchorSupObservable (fun i ↦
        ⟨r 0 / r i, div_nonneg hr0.le (hr0.trans_le (hr (Fin.zero_le i))).le,
          div_le_one_of_le₀ (hr (Fin.zero_le i)) (hr0.trans_le (hr (Fin.zero_le i))).le⟩) a :=
  rfl

/-- Every `orderedBallInterObservable` on $n + 1$ centers lies in $\hat{\Lambda}_n(X)$. -/
theorem orderedBallInterObservable_mem_supObservableSubspace {n : ℕ} (a : Fin (n + 1) → X)
    (r : Fin (n + 1) → ℝ) (hr0 : 0 < r 0) (hr : Monotone r) :
    orderedBallInterObservable a r hr0 hr ∈ supObservableSubspace n :=
  anchorSupObservable_mem_supObservableSubspace _ a

/-- **Unequal-radius open-ball intersection recovery**: for $0 < r_0 \le \cdots \le r_n$,
$g^{-1}((-\infty, r_0)) = \bigcap_{i=0}^n B(a_i, r_i)$. -/
theorem orderedBallInterObservable_preimage_Iio {n : ℕ} (a : Fin (n + 1) → X)
    (r : Fin (n + 1) → ℝ) (hr0 : 0 < r 0) (hr : Monotone r) :
    ((orderedBallInterObservable a r hr0 hr : MetricObservable X) : X → ℝ) ⁻¹' Iio (r 0) =
      ⋂ i : Fin (n + 1), ball (a i) (r i) :=
  anchorSupObservable_div_preimage_Iio a r hr0 fun i ↦ hr (Fin.zero_le i)

/-- Dual observable $g_s \in \hat{\Lambda}_{|s| - 1}(X)$ representing the intersection
$\bigcap_{i \in s} B(a_i, r_i)$. -/
noncomputable def ballSubsetInterObservable {n : ℕ} (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr : ∀ i, 0 < r i) (s : Finset (Fin (n + 1))) (hs : s.Nonempty) : MetricObservable X :=
  let e := sortSubsetEquiv r s hs
  orderedBallInterObservable (fun j ↦ a (e j).1) (fun j ↦ r (e j).1) (hr (e 0).1)
    (monotone_sortSubsetEquiv_radius r s hs)

/-- Every `ballSubsetInterObservable` belongs to $\hat{\Lambda}_{|s| - 1}(X)$. -/
theorem ballSubsetInterObservable_mem_supObservableSubspace {n : ℕ} (a : Fin (n + 1) → X)
    (r : Fin (n + 1) → ℝ) (hr : ∀ i, 0 < r i) (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    ballSubsetInterObservable a r hr s hs ∈ supObservableSubspace (s.card - 1) := by
  rw [ballSubsetInterObservable]
  exact orderedBallInterObservable_mem_supObservableSubspace _ _ _ _

/-- Sublevel set $(-\infty, r_s)$ of `ballSubsetInterObservable` equals
$\bigcap_{i \in s} B(a_i, r_i)$. -/
theorem ballSubsetInterObservable_preimage_Iio {n : ℕ} (a : Fin (n + 1) → X) (r : Fin (n + 1) → ℝ)
    (hr : ∀ i, 0 < r i) (s : Finset (Fin (n + 1))) (hs : s.Nonempty) :
    ((ballSubsetInterObservable a r hr s hs : MetricObservable X) : X → ℝ) ⁻¹'
        Iio (ballSubsetUnionRadius r s hs) =
      ⋂ i ∈ s, ball (a i) (r i) := by
  let e := sortSubsetEquiv r s hs
  rw [ballSubsetInterObservable, ballSubsetUnionRadius, orderedBallInterObservable_preimage_Iio]
  ext x
  simp only [mem_iInter]
  refine ⟨fun hx i his ↦ ?_, fun hx j ↦ hx (e j).1 (e j).2⟩
  simpa [e] using hx (e.symm ⟨i, his⟩)

/-- **Dual bounded-multiplicity open-ball union formula**: if a finite family of open balls
$B(a_i, r_i)$ ($0 \le i \le N$) has intersection order at most $n$, then for every Borel
probability measure $\mu$, $\mu(\bigcup_{i=0}^N B(a_i, r_i))$ is a finite $\pm 1$-combination of
sublevel measures of dual observables in $\hat{\Lambda}_n(X)$. -/
theorem exists_sum_lipschitzTransform_supObservable_eq_measureReal_iUnion_ball
    [MeasurableSpace X] [OpensMeasurableSpace X]
    {N n : ℕ} (a : Fin (N + 1) → X) (r : Fin (N + 1) → ℝ) (hr : ∀ i, 0 < r i)
    (hord : HasCoverOrderLE (fun i ↦ ball (a i) (r i)) n) :
    ∃ (m : ℕ) (ε : Fin m → ℝ) (φ : Fin m → MetricObservable X) (t : Fin m → ℝ),
      (∀ j, ε j = 1 ∨ ε j = -1) ∧
      (∀ j, φ j ∈ supObservableSubspace n) ∧
      (∀ j, 0 < t j) ∧
      ∀ μ : ProbabilityMeasure X,
        (μ : Measure X).real (⋃ i : Fin (N + 1), ball (a i) (r i)) =
          ∑ j : Fin m, ε j * (lipschitzTransform μ (φ j) : Measure ℝ).real (Iio (t j)) := by
  classical
  let idx := {s : Finset (Fin (N + 1)) // s.Nonempty ∧ s.card ≤ n + 1}
  let m : ℕ := Fintype.card idx
  let e : Fin m ≃ idx := (Fintype.equivFin idx).symm
  let ε : Fin m → ℝ := fun j ↦ (-1 : ℝ) ^ ((e j).1.card - 1)
  let φ : Fin m → MetricObservable X := fun j ↦
    ballSubsetInterObservable a r hr (e j).1 (e j).2.1
  let t : Fin m → ℝ := fun j ↦ ballSubsetUnionRadius r (e j).1 (e j).2.1
  refine ⟨m, ε, φ, t, fun j ↦ neg_one_pow_eq_or ℝ ((e j).1.card - 1), fun j ↦ ?_,
    fun j ↦ ballSubsetUnionRadius_pos hr _ _, fun μ ↦ ?_⟩
  · have hle : (e j).1.card - 1 ≤ n := by have := (e j).2.2; omega
    exact supObservableSubspace_mono hle
      (ballSubsetInterObservable_mem_supObservableSubspace a r hr _ _)
  · have huniv : (⋃ i : Fin (N + 1), ball (a i) (r i)) =
        ⋃ i ∈ (Finset.univ : Finset (Fin (N + 1))), ball (a i) (r i) := by simp
    rw [huniv, measureReal_biUnion_finset_eq_sum_nonempty (μ : Measure X) Finset.univ
      (fun i ↦ ball (a i) (r i)) (fun _ ↦ isOpen_ball.measurableSet)]
    have htrunc :
        ∑ s ∈ (Finset.univ : Finset (Fin (N + 1))).powerset.filter Finset.Nonempty,
          (-1 : ℝ) ^ (s.card - 1) * (μ : Measure X).real (⋂ i ∈ s, ball (a i) (r i)) =
        ∑ s ∈ (Finset.univ : Finset (Fin (N + 1))).powerset.filter
            (fun s ↦ s.Nonempty ∧ s.card ≤ n + 1),
          (-1 : ℝ) ^ (s.card - 1) * (μ : Measure X).real (⋂ i ∈ s, ball (a i) (r i)) := by
      refine (Finset.sum_subset (fun s hs ↦ ?_) (fun s hs hnot ↦ ?_)).symm
      · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.1⟩
      · have hs_mem := Finset.mem_filter.mp hs
        have hgt : n + 1 < s.card := by
          by_contra! hle
          exact hnot (Finset.mem_filter.mpr ⟨hs_mem.1, hs_mem.2, hle⟩)
        rw [hasCoverOrderLE_iff.mp hord s hgt]
        simp
    rw [htrunc]
    have hsum_idx :
        ∑ s ∈ (Finset.univ : Finset (Fin (N + 1))).powerset.filter
            (fun s ↦ s.Nonempty ∧ s.card ≤ n + 1),
          (-1 : ℝ) ^ (s.card - 1) * (μ : Measure X).real (⋂ i ∈ s, ball (a i) (r i)) =
        ∑ s : idx,
          (-1 : ℝ) ^ (s.1.card - 1) *
            (lipschitzTransform μ (ballSubsetInterObservable a r hr s.1 s.2.1) :
              Measure ℝ).real (Iio (ballSubsetUnionRadius r s.1 s.2.1)) := by
      refine Finset.sum_bij (fun s hs ↦ ⟨s, (Finset.mem_filter.mp hs).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun s _ ↦ ⟨s.1, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
          s.2⟩, Subtype.ext rfl⟩)
        fun s hs ↦ ?_
      rw [Measure.real_def, Measure.real_def,
        toMeasure_lipschitzTransform_apply _ _ measurableSet_Iio,
        ballSubsetInterObservable_preimage_Iio]
    rw [hsum_idx]
    exact (Equiv.sum_comp e fun s : idx ↦
      (-1 : ℝ) ^ (s.1.card - 1) *
        (lipschitzTransform μ (ballSubsetInterObservable a r hr s.1 s.2.1) :
          Measure ℝ).real (Iio (ballSubsetUnionRadius r s.1 s.2.1))).symm

end OrderedBallInter

section PolishDualInjectivity

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]

/-- **Dual stratified injectivity on $\Omega_n(X)$**: on a Polish metric space $X$, if
$\mu, \nu \in \Omega_n(X)$ have equal dual $n$-distance transforms $\hat{T}_\mu^n = \hat{T}_\nu^n$
on $\hat{\Lambda}_n(X)$, then $\mu = \nu$. -/
theorem eq_of_supNDistanceTransform_coe_eq_of_mem_supportDimSubspace {n : ℕ}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimSubspace X n)
    (hν : ν ∈ supportDimSubspace X n) (h : supNDistanceTransform n μ = supNDistanceTransform n ν) :
    μ = ν := by
  refine eq_of_forall_mem_observableClass_eq (Λ := supObservableSubspace n)
    (fun a r hr hord ↦ ?_) hμ hν (fun f hf ↦ congrFun h ⟨f, by simpa using hf⟩)
  obtain ⟨m, ε, φ, t, _, hφ, _, hrep⟩ :=
    exists_sum_lipschitzTransform_supObservable_eq_measureReal_iUnion_ball a r hr hord
  exact ⟨m, ε, φ, t, hφ, hrep⟩

/-- Equivalence form of dual stratified injectivity on $\Omega_n(X)$: for
$\mu, \nu \in \Omega_n(X)$, $\hat{T}_\mu^n = \hat{T}_\nu^n \iff \mu = \nu$. -/
theorem supNDistanceTransform_coe_eq_iff_of_mem_supportDimSubspace {n : ℕ}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimSubspace X n)
    (hν : ν ∈ supportDimSubspace X n) :
    supNDistanceTransform n μ = supNDistanceTransform n ν ↔ μ = ν :=
  ⟨eq_of_supNDistanceTransform_coe_eq_of_mem_supportDimSubspace hμ hν, fun h ↦ h ▸ rfl⟩

/-- **Dual stratified injectivity on $P_n(X)$**: on a Polish metric space $X$, if
$\mu, \nu \in P_n(X)$ satisfy $\hat{T}_\mu^n = \hat{T}_\nu^n$, then $\mu = \nu$. -/
theorem eq_of_supNDistanceTransform_coe_eq_of_mem_supportDimStratum {n : ℕ}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimStratum X n)
    (hν : ν ∈ supportDimStratum X n) (h : supNDistanceTransform n μ = supNDistanceTransform n ν) :
    μ = ν :=
  eq_of_supNDistanceTransform_coe_eq_of_mem_supportDimSubspace
    (mem_supportDimSubspace_iff.mpr (mem_supportDimStratum_iff.mp hμ).le)
    (mem_supportDimSubspace_iff.mpr (mem_supportDimStratum_iff.mp hν).le) h

/-- Equivalence form of dual stratified injectivity on $P_n(X)$: for $\mu, \nu \in P_n(X)$,
$\hat{T}_\mu^n = \hat{T}_\nu^n \iff \mu = \nu$. -/
theorem supNDistanceTransform_coe_eq_iff_of_mem_supportDimStratum {n : ℕ}
    {μ ν : ProbabilityMeasure X} (hμ : μ ∈ supportDimStratum X n)
    (hν : ν ∈ supportDimStratum X n) :
    supNDistanceTransform n μ = supNDistanceTransform n ν ↔ μ = ν :=
  ⟨eq_of_supNDistanceTransform_coe_eq_of_mem_supportDimStratum hμ hν, fun h ↦ h ▸ rfl⟩

end PolishDualInjectivity
end DualSupTransform
end Papers.arxiv_2605_09916
