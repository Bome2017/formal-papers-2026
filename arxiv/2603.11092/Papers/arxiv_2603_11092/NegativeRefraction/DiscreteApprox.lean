module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Haokun Sui, Feida Jiang, "Far field refraction problem with loss of energy in negative
refractive index material", arXiv:2603.11092 (v1), https://arxiv.org/abs/2603.11092v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2603_11092.NegativeRefraction.SphereMeasure

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite Measurable Partitions and Discrete Weak Approximation on `UnitSphere n`

Shared Borel partition and discrete atomic weak-convergence approximation for finite measures
supported on compact subsets `Sstar ⊆ UnitSphere n`, used in Theorems 3.4 and 4.3 of Haokun Sui
and Feida Jiang (`arXiv:2603.11092v1`).

## Main declarations

* `Papers.arxiv_2603_11092.exists_finite_measurable_partition`: constructs a finite measurable
  disjoint cover `{ω i}` of a compact subset `Sstar ⊆ UnitSphere n` of diameter at most `r > 0`.
* `Papers.arxiv_2603_11092.exists_discrete_approx_seq`: constructs atomic measures
  `∑ g_k,i δ_{m_k,i}` converging weakly against all `h ∈ C(UnitSphere n, ℝ)` to a finite Borel
  measure `μ` supported on `Sstar`.
* `Papers.arxiv_2603_11092.exists_discrete_approx_measure`: positive-mass variant with
  `NeZero (l k)` when `0 < μ Sstar`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace Papers.arxiv_2603_11092

/-- Finite measurable partition of a compact subset `Sstar ⊆ UnitSphere n` into nonempty-diameter
at-most-`r` Borel pieces. -/
theorem exists_finite_measurable_partition {n : ℕ} {Sstar : Set (UnitSphere n)}
    (hSstar : IsCompact Sstar) {r : ℝ} (hr : 0 < r) :
    ∃ (k : ℕ) (ω : Fin k → Set (UnitSphere n)),
      (∀ i, MeasurableSet (ω i)) ∧ (∀ i, ω i ⊆ Sstar) ∧
      Pairwise (fun i j ↦ Disjoint (ω i) (ω j)) ∧ ⋃ i, ω i = Sstar ∧
      ∀ i, ∀ x ∈ ω i, ∀ y ∈ ω i, dist x y ≤ r := by
  classical
  obtain ⟨t, -, ht_fin, ht_cov⟩ := hSstar.elim_finite_subcover_image
    (fun (c : UnitSphere n) _ ↦ Metric.isOpen_ball (x := c) (ε := r / 2))
    (fun x hx ↦ Set.mem_biUnion hx (Metric.mem_ball_self (half_pos hr)))
  let ts : Finset (UnitSphere n) := ht_fin.toFinset
  let e : Fin ts.card ≃ ts := ts.equivFin.symm
  let B : Fin ts.card → Set (UnitSphere n) := fun i ↦ Sstar ∩ Metric.ball (e i).1 (r / 2)
  let ω : Fin ts.card → Set (UnitSphere n) := fun i ↦ B i \ ⋃ j < i, B j
  refine ⟨ts.card, ω, fun i ↦ (hSstar.isClosed.measurableSet.inter
      Metric.isOpen_ball.measurableSet).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion
      fun _ ↦ hSstar.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet),
    fun i ↦ Set.sdiff_subset.trans Set.inter_subset_left, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hxi.1⟩)
    · exact hxi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hxj.1⟩)
  · refine Set.Subset.antisymm
      (Set.iUnion_subset fun i ↦ Set.sdiff_subset.trans Set.inter_subset_left) fun x hx ↦ ?_
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (ht_cov hx)
    let Sx : Finset (Fin ts.card) := Finset.univ.filter (fun i ↦ x ∈ B i)
    have hSx_ne : Sx.Nonempty := ⟨e.symm ⟨c, ht_fin.mem_toFinset.mpr hc⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, by simpa using hxc⟩⟩
    let i₀ : Fin ts.card := Sx.min' hSx_ne
    refine Set.mem_iUnion.mpr ⟨i₀, (Finset.mem_filter.mp (Finset.min'_mem Sx hSx_ne)).2,
      fun hprev ↦ ?_⟩
    obtain ⟨j, hjlt, hjB⟩ := Set.mem_iUnion₂.mp hprev
    exact not_lt_of_ge (Finset.min'_le Sx j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjB⟩)) hjlt
  · intro i x hx y hy
    calc dist x y ≤ dist x (e i).1 + dist (e i).1 y := dist_triangle _ _ _
      _ = dist x (e i).1 + dist y (e i).1 := by rw [dist_comm (e i).1 y]
      _ ≤ r / 2 + r / 2 := add_le_add hx.1.2.le hy.1.2.le
      _ = r := add_halves r

/-- Discrete weak-convergence approximation of any finite Borel measure `μ` supported on a closed
subset `Sstar ⊆ UnitSphere n` by finite sums of weighted Dirac measures. -/
theorem exists_discrete_approx_seq {n : ℕ} {Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) {μ : Measure (UnitSphere n)} [IsFiniteMeasure μ]
    (hμ_supp : μ Sstarᶜ = 0) :
    ∃ (l : ℕ → ℕ) (m : ∀ k, Fin (l k) → UnitSphere n) (g : ∀ k, Fin (l k) → ℝ),
      (∀ k i, m k i ∈ Sstar) ∧ (∀ k, Function.Injective (m k)) ∧ (∀ k i, 0 < g k i) ∧
      (∀ k, ∑ i : Fin (l k), g k i = μ.real Sstar) ∧
      ∀ h : C(UnitSphere n, ℝ),
        Tendsto (fun k ↦ ∑ i : Fin (l k), g k i * h (m k i)) atTop (𝓝 (∫ x, h x ∂μ)) := by
  classical
  have hpart : ∀ k : ℕ, ∃ (lk : ℕ) (mk : Fin lk → UnitSphere n) (gk : Fin lk → ℝ),
      (∀ i, mk i ∈ Sstar) ∧ Function.Injective mk ∧ (∀ i, 0 < gk i) ∧
      (∑ i : Fin lk, gk i = μ.real Sstar) ∧
      ∀ h : C(UnitSphere n, ℝ), ∀ δ > 0,
        (∀ x y : UnitSphere n, dist x y ≤ 1 / ((k : ℝ) + 1) → |h x - h y| ≤ δ) →
        |(∑ i : Fin lk, gk i * h (mk i)) - ∫ x, h x ∂μ| ≤ δ * μ.real Sstar := fun k ↦ by
    obtain ⟨K, ω, hω_meas, hω_sub, hω_disj, hω_union, hω_diam⟩ :=
      exists_finite_measurable_partition hSstar.isCompact
        (div_pos zero_lt_one (by positivity : (0 : ℝ) < (k : ℝ) + 1))
    let posIdx : Finset (Fin K) := Finset.univ.filter (fun j ↦ 0 < μ (ω j))
    let e : Fin posIdx.card ≃ posIdx := posIdx.equivFin.symm
    have hne : ∀ i : Fin posIdx.card, (ω (e i).1).Nonempty := fun i ↦
      Set.nonempty_iff_ne_empty.mpr fun hemp ↦ by
        have hpos := (Finset.mem_filter.mp (e i).2).2; simp [hemp] at hpos
    let mk : Fin posIdx.card → UnitSphere n := fun i ↦ (hne i).some
    have hmk_mem : ∀ i, mk i ∈ ω (e i).1 := fun i ↦ (hne i).some_mem
    let gk : Fin posIdx.card → ℝ := fun i ↦ μ.real (ω (e i).1)
    have hsum_pos : ∑ i : Fin posIdx.card, gk i = μ.real Sstar := by
      calc ∑ i : Fin posIdx.card, gk i
          = ∑ j ∈ posIdx, μ.real (ω j) := by
              rw [← Finset.sum_coe_sort posIdx (fun j ↦ μ.real (ω j))]
              exact Fintype.sum_equiv e (fun i ↦ μ.real (ω (e i).1))
                (fun j ↦ μ.real (ω j.1)) (fun _ ↦ rfl)
        _ = ∑ j : Fin K, μ.real (ω j) := Finset.sum_subset (Finset.filter_subset _ _)
              fun j _ hj ↦ by
                simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
                  nonpos_iff_eq_zero] at hj
                simp [Measure.real, hj]
        _ = μ.real Sstar := by
              have hsum_enn : ∑ j : Fin K, μ (ω j) = μ Sstar := by
                have hunion : Sstar = ⋃ j ∈ (Finset.univ : Finset (Fin K)), ω j := by
                  rw [← hω_union]; simp
                rw [hunion, measure_biUnion_finset (fun i _ j _ hij ↦ hω_disj hij)
                  (fun j _ ↦ hω_meas j)]
              simp only [Measure.real, ← hsum_enn,
                ENNReal.toReal_sum (fun j _ ↦ measure_ne_top μ _)]
    refine ⟨posIdx.card, mk, gk, fun i ↦ hω_sub _ (hmk_mem i), fun i₁ i₂ heq ↦ by
        by_contra hne_i
        exact Set.disjoint_left.mp (hω_disj (fun h ↦ hne_i (e.injective (Subtype.ext h))))
          (hmk_mem i₁) (heq ▸ hmk_mem i₂),
      fun i ↦ ENNReal.toReal_pos ((Finset.mem_filter.mp (e i).2).2).ne' (measure_ne_top μ _),
      hsum_pos, fun h δ _ hmod ↦ ?_⟩
    have hμ_int : Integrable h μ :=
      h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace h)
    have hint_Sstar : ∫ x, h x ∂μ = ∫ x in Sstar, h x ∂μ := by
      rw [← setIntegral_univ, ← setIntegral_congr_set (s := Set.univ) (t := Sstar) (by
        rw [ae_eq_set]
        exact ⟨by simpa [Set.sdiff_eq_compl_inter] using hμ_supp, by simp⟩)]
    have hzero_rest : ∑ j ∈ posIdx, ∫ x in ω j, h x ∂μ = ∑ j : Fin K, ∫ x in ω j, h x ∂μ := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
      have hj0 : μ (ω j) = 0 := by
        simp only [posIdx, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          nonpos_iff_eq_zero] at hj
        exact hj
      rw [Measure.restrict_eq_zero.mpr hj0, integral_zero_measure]
    have hint_pos : ∫ x in Sstar, h x ∂μ = ∑ i : Fin posIdx.card, ∫ x in ω (e i).1, h x ∂μ := by
      rw [← hω_union, integral_iUnion_fintype hω_meas hω_disj (fun _ ↦ hμ_int.integrableOn),
        ← hzero_rest, ← Finset.sum_coe_sort posIdx (fun j ↦ ∫ x in ω j, h x ∂μ)]
      exact (Fintype.sum_equiv e (fun i ↦ ∫ x in ω (e i).1, h x ∂μ)
        (fun j ↦ ∫ x in ω j.1, h x ∂μ) (fun _ ↦ rfl)).symm
    have hdiff_eq : (∑ i : Fin posIdx.card, gk i * h (mk i)) - ∫ x, h x ∂μ =
        ∑ i : Fin posIdx.card, ∫ x in ω (e i).1, (h (mk i) - h x) ∂μ := by
      rw [hint_Sstar, hint_pos, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [integral_sub (integrableOn_const (measure_ne_top μ _)) hμ_int.integrableOn,
          setIntegral_const, smul_eq_mul]
    rw [hdiff_eq]
    calc |∑ i : Fin posIdx.card, ∫ x in ω (e i).1, (h (mk i) - h x) ∂μ|
        ≤ ∑ i : Fin posIdx.card, ∫ x in ω (e i).1, |h (mk i) - h x| ∂μ :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ abs_integral_le_integral_abs)
      _ ≤ ∑ i : Fin posIdx.card, ∫ _ in ω (e i).1, δ ∂μ := Finset.sum_le_sum fun i _ ↦
          integral_mono_ae (((integrableOn_const (measure_ne_top μ _)).sub hμ_int.integrableOn).abs)
            (integrableOn_const (measure_ne_top μ _)) (by
              filter_upwards [ae_restrict_mem (hω_meas (e i).1)] with x hx
              exact hmod (mk i) x (hω_diam (e i).1 (mk i) (hmk_mem i) x hx))
      _ = δ * μ.real Sstar := by
          simp_rw [setIntegral_const, smul_eq_mul]; rw [← Finset.sum_mul, hsum_pos, mul_comm]
  choose l m g hm hm_inj hg hsum happrox using hpart
  refine ⟨l, m, g, hm, hm_inj, hg, hsum, fun h ↦ Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hμ_nn : 0 ≤ μ.real Sstar := ENNReal.toReal_nonneg
  let δ : ℝ := ε / (2 * (μ.real Sstar + 1))
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨r, hr_pos, hr_mod⟩ :=
    Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous h.continuous) δ hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  refine ⟨N, fun k hk ↦ ?_⟩
  have h1k : 1 / ((k : ℝ) + 1) < r := by
    have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have h1 : 1 < r * (N : ℝ) := by have := (div_lt_iff₀ hr_pos).mp hN; linarith
    nlinarith
  have hbd_k := happrox k h δ hδ fun x y hxy ↦ (Real.dist_eq .. ▸ hr_mod (hxy.trans_lt h1k)).le
  rw [Real.dist_eq]
  have hδ_mul : δ * μ.real Sstar < ε := by
    dsimp only [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith : 0 < 2 * (μ.real Sstar + 1))]
    nlinarith
  exact hbd_k.trans_lt hδ_mul

/-- Positive-mass variant of `exists_discrete_approx_seq` yielding `NeZero (l k)` and Dirac-sum
integral convergence for every continuous `h : UnitSphere n → ℝ`. -/
theorem exists_discrete_approx_measure {n : ℕ} {Sstar : Set (UnitSphere n)}
    (hSstar : IsClosed Sstar) {μ : Measure (UnitSphere n)} [IsFiniteMeasure μ]
    (hμ_compl : μ Sstarᶜ = 0) (hμ_pos : 0 < μ Sstar) :
    ∃ (l : ℕ → ℕ) (_ : ∀ k, NeZero (l k)) (m : ∀ k, Fin (l k) → UnitSphere n)
      (g : ∀ k, Fin (l k) → ℝ),
      (∀ k i, m k i ∈ Sstar) ∧ (∀ k, Function.Injective (m k)) ∧
      (∀ k i, 0 < g k i) ∧ (∀ k, ∑ i : Fin (l k), g k i = μ.real Sstar) ∧
      ∀ h : UnitSphere n → ℝ, Continuous h →
        Tendsto (fun k ↦ ∫ x, h x ∂(∑ i : Fin (l k), ENNReal.ofReal (g k i) •
          Measure.dirac (m k i))) atTop (𝓝 (∫ x, h x ∂μ)) := by
  obtain ⟨l, m, g, hm, hm_inj, hg, hsum, hweak⟩ := exists_discrete_approx_seq hSstar hμ_compl
  have hμ_real_pos : 0 < μ.real Sstar := ENNReal.toReal_pos hμ_pos.ne' (measure_ne_top μ Sstar)
  have hl_ne : ∀ k, NeZero (l k) := fun k ↦ ⟨fun hk0 ↦ by
    have hzero : ∑ i : Fin (l k), g k i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ absurd i.isLt (by omega)
    linarith [hsum k]⟩
  refine ⟨l, hl_ne, m, g, hm, hm_inj, hg, hsum, fun h hh ↦ ?_⟩
  have heq : ∀ k,
      ∫ x, h x ∂(∑ i : Fin (l k), ENNReal.ofReal (g k i) • Measure.dirac (m k i)) =
        ∑ i : Fin (l k), g k i * h (m k i) := fun k ↦ by
    rw [integral_finsetSum_measure fun i _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hg k i).le, smul_eq_mul]
  simpa only [heq, ContinuousMap.coe_mk] using hweak ⟨h, hh⟩

end Papers.arxiv_2603_11092
