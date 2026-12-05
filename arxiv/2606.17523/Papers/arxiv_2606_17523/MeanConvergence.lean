module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryosuke Kimura, Youhei Akimoto, "Beyond
   IGO-Flow: Toward Convergence Analysis of IGO in Continuous Spaces", arXiv:2606.17523,
   https://arxiv.org/abs/2606.17523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_17523.AsymptoticExpansion
public import Papers.arxiv_2606_17523.CovarianceIncrement

/-!
# Condition-Number Frequency Assumption, Mean Convergence, and Intended-Domain Witnesses

This module formalizes the frequent condition-number boundedness assumption on the Hessian-scaled
covariance trajectory, its critical logarithmic threshold, the global convergence of the Gaussian
Information-Geometric Optimization (IGO) mean vector to the optimal solution on strongly convex
quadratic objectives below the critical learning rate, the combined parameter-convergence summary
for `(m_t, C_t)`, and concrete non-degenerate intended-domain witnesses in dimensions one and two
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_17523.condNumFreq`, `condNumFreq_def`, `condNumFreq_zero`,
  `condNumFreq_nonneg`, `condNumFreq_le_one`, `condNumFreq_eq_one_of_forall_le`,
  `condNumFreq_eq_zero_of_lt_one`: empirical frequency up to horizon `T` at which
  `condNum A (igoCov A q τ m₀ C₀ t) ≤ R`, with `[0, 1]` range bounds and boundary evaluations.
* `Papers.arxiv_2606_17523.isBoundedUnder_ge_condNumFreq`, `isCoboundedUnder_ge_condNumFreq`,
  `liminf_condNumFreq_nonneg`, `liminf_condNumFreq_le_one`, `liminf_condNumFreq_mem_Icc`,
  `tendsto_condNumFreq_one_of_eventually_le`, `liminf_condNumFreq_eq_one_of_eventually_le`:
  boundedness and coboundedness guards on `Filter.liminf (condNumFreq ...) Filter.atTop`, proving
  membership in `[0, 1]` and unit asymptotic frequency whenever `condNum A C_t ≤ R` eventually.
* `Papers.arxiv_2606_17523.condNumThreshold`, `condNumThreshold_def`, `condNumThreshold_pos`,
  `condNumThreshold_lt_one`, `condNumThreshold_mem_Ioo`: critical logarithmic frequency threshold
  `-log γ / (log ρ - log γ)` and strict interiority in `(0, 1)`.
* `Papers.arxiv_2606_17523.CondNumFreqAssumption`, `condNumFreqAssumption_def`,
  `condNumFreqAssumption_iff`, `condNumFreqAssumption_iff_one_le`,
  `condNumFreqAssumption_of_eventually_le`: frequent condition-number boundedness predicate,
  equivalence with restricting thresholds to `1 ≤ R`, and sufficiency of eventual boundedness.
* `Papers.arxiv_2606_17523.limitObjValue_eq_zero`, `tendsto_igoMean_zero`,
  `tendsto_igoMean_and_igoCov_zero`, `tendsto_igoIter_zero`: vanishing of the limiting quadratic
  objective value `V' = 0`, convergence `m_t → 0`, and joint convergence `(m_t, C_t) → (0, 0)`.
* `Papers.arxiv_2606_17523.condNumFreqAssumption_of_subsingleton`,
  `tendsto_igoIter_zero_of_subsingleton`, `exists_fin_one_nonzero_init_igo_convergence`,
  `condNumFreqAssumption_zero_smul_inv`, `tendsto_igoIter_zero_smul_inv`,
  `exists_fin_two_anisotropic_igo_convergence`: unconditional one-dimensional convergence for
  arbitrary `m₀` (including `m₀ ≠ 0`) and multi-dimensional anisotropic Hessian witnesses on
  `Fin 2` (`A = diag(1, 2)`, `Cond(A) = 2 > 1`).

## Source correspondence

* `camera_ready/convergence_m.tex`
  (`\label{asup:cond_num_lemma_assumption}`, lines 41–50): empirical condition
  number frequency `T⁻¹ ∑_{t=0}^{T-1} 1_{Cond(A C_t) ≤ R}`, critical threshold
  `-log γ / (log ρ - log γ)`, and the frequent condition-number boundedness assumption.
* `camera_ready/convergence_m.tex` (`\label{prop:m_convergence}`, lines 182–231): logarithmic
  trace growth contradiction excluding `V' > 0`
  and proving `lim_{t → ∞} m_t = 0` for `q ∈ (0, 1/2)` and `τ ∈ (0, τ_crit(q))`.
* `camera_ready/convergence_m.tex` (`\label{cor:result_summary}`,
  lines 236–244): combined summary of covariance convergence (`tendsto_igoCov_zero` for
  `q ∈ (0, 1)`, `τ ∈ (0, 1]`) and joint mean-covariance convergence `(m_t, C_t) → (0, 0)`
  (`tendsto_igoMean_and_igoCov_zero`, `tendsto_igoIter_zero`).
* `camera_ready/convergence_m.tex`
  (`\label{fig:cond_num_experiment}`, lines 63–69): Hessian-adapted covariance regime with unit
  condition number `Cond(A C_t) = 1` on anisotropic Hessians.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator
  Nat NNReal ENNReal Topology

namespace Papers.arxiv_2606_17523

/-! ### Empirical condition-number frequency and guarded lower limit -/

section CondNumFreq
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Empirical frequency over `0 ≤ t < T` at which the Hessian-scaled covariance matrix
`A * igoCov A q τ m₀ C₀ t` has spectral condition number at most `R`. -/
def condNumFreq (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ)
    (R : ℝ) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
    {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t

/-- Defining formula for `condNumFreq`. -/
theorem condNumFreq_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) (T : ℕ) :
    condNumFreq A q τ m₀ C₀ R T =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t := by rfl

/-- At horizon `T = 0`, `condNumFreq` vanishes. -/
@[simp, grind =]
theorem condNumFreq_zero (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) :
    condNumFreq A q τ m₀ C₀ R 0 = 0 := by
  simp [condNumFreq_def]

private lemma condNumInd_nonneg (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) (t : ℕ) :
    0 ≤ {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t :=
  Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t

private lemma condNumInd_le_one (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) (t : ℕ) :
    {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t ≤ 1 := by
  by_cases ht : condNum A (igoCov A q τ m₀ C₀ t) ≤ R
  · rw [Set.indicator_of_mem ht, Pi.one_apply]
  · rw [Set.indicator_of_notMem ht]; exact zero_le_one

/-- The empirical condition-number frequency `condNumFreq A q τ m₀ C₀ R T` is nonnegative for every
horizon `T : ℕ`. -/
theorem condNumFreq_nonneg (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) (T : ℕ) :
    0 ≤ condNumFreq A q τ m₀ C₀ R T := by
  rw [condNumFreq_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
    (Finset.sum_nonneg fun t _ ↦ condNumInd_nonneg A q τ m₀ C₀ R t)

/-- The empirical condition-number frequency `condNumFreq A q τ m₀ C₀ R T` is at most `1` for every
horizon `T : ℕ`. -/
theorem condNumFreq_le_one (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) (T : ℕ) :
    condNumFreq A q τ m₀ C₀ R T ≤ 1 := by
  rcases eq_or_ne T 0 with rfl | hT
  · rw [condNumFreq_zero]; exact zero_le_one
  · rw [condNumFreq_def]
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hT)
    have hsum_le : ∑ t ∈ Finset.range T,
        {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t ≤ (T : ℝ) := by
      calc ∑ t ∈ Finset.range T,
            {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t
          ≤ ∑ _ ∈ Finset.range T, (1 : ℝ) :=
            Finset.sum_le_sum fun t _ ↦ condNumInd_le_one A q τ m₀ C₀ R t
        _ = (T : ℝ) := by simp
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t
        ≤ (T : ℝ)⁻¹ * (T : ℝ) := mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hT_pos.le)
      _ = 1 := inv_mul_cancel₀ hT_pos.ne'

/-- When `condNum A (igoCov A q τ m₀ C₀ t) ≤ R` holds for all `t < T` at a positive horizon
`0 < T`, the empirical frequency `condNumFreq A q τ m₀ C₀ R T` equals `1`. -/
theorem condNumFreq_eq_one_of_forall_le (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) {T : ℕ} (hT : 0 < T)
    (h : ∀ t < T, condNum A (igoCov A q τ m₀ C₀ t) ≤ R) :
    condNumFreq A q τ m₀ C₀ R T = 1 := by
  rw [condNumFreq_def]
  have hsum : ∑ t ∈ Finset.range T,
      {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t = (T : ℝ) := by
    calc ∑ t ∈ Finset.range T,
          {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t
        = ∑ _ ∈ Finset.range T, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hcond : condNum A (igoCov A q τ m₀ C₀ t) ≤ R := h t (Finset.mem_range.mp ht)
          rw [Set.indicator_of_mem hcond, Pi.one_apply]
      _ = (T : ℝ) := by simp
  have hT_ne : (T : ℝ) ≠ 0 := (Nat.cast_pos.mpr hT).ne'
  rw [hsum, inv_mul_cancel₀ hT_ne]

/-- For threshold `R < 1` along any positive definite Gaussian IGO trajectory on a nonempty space,
`condNumFreq A q τ m₀ C₀ R T = 0` for all `T : ℕ` since `1 ≤ condNum A C_t`. -/
theorem condNumFreq_eq_zero_of_lt_one [Nonempty ι] {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioc 0 1) {R : ℝ} (hR : R < 1) (T : ℕ) :
    condNumFreq A q τ m₀ C₀ R T = 0 := by
  rw [condNumFreq_def]
  have hsum : ∑ t ∈ Finset.range T,
      {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) t = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    have h1 : 1 ≤ condNum A (igoCov A q τ m₀ C₀ t) :=
      one_le_condNum hA (posDef_igoCov hA hC₀ m₀ hq hτ t)
    have hnot : ¬ condNum A (igoCov A q τ m₀ C₀ t) ≤ R := by linarith
    exact Set.indicator_of_notMem hnot _
  rw [hsum, mul_zero]

/-- Lower-bound guard ensuring that the eventual lower-bound set defining
`Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop` is nonempty (`0` is a lower bound). -/
theorem isBoundedUnder_ge_condNumFreq (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (condNumFreq A q τ m₀ C₀ R) :=
  ⟨0, eventually_map.mpr (Eventually.of_forall (condNumFreq_nonneg A q τ m₀ C₀ R))⟩

/-- Coboundedness guard ensuring that the eventual lower-bound set defining
`Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop` is bounded above (by `1`). -/
theorem isCoboundedUnder_ge_condNumFreq (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (condNumFreq A q τ m₀ C₀ R) :=
  Filter.isCoboundedUnder_ge_of_le Filter.atTop (condNumFreq_le_one A q τ m₀ C₀ R)

/-- Nonnegativity `0 ≤ liminf_{T → ∞} condNumFreq A q τ m₀ C₀ R T`. -/
theorem liminf_condNumFreq_nonneg (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) :
    0 ≤ Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop :=
  Filter.le_liminf_of_le (isCoboundedUnder_ge_condNumFreq A q τ m₀ C₀ R)
    (Eventually.of_forall (condNumFreq_nonneg A q τ m₀ C₀ R))

/-- Upper bound `liminf_{T → ∞} condNumFreq A q τ m₀ C₀ R T ≤ 1`. -/
theorem liminf_condNumFreq_le_one (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) :
    Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop ≤ 1 :=
  Filter.liminf_le_of_frequently_le
    (Eventually.frequently (Eventually.of_forall (condNumFreq_le_one A q τ m₀ C₀ R)))
    (isBoundedUnder_ge_condNumFreq A q τ m₀ C₀ R)

/-- The asymptotic lower condition-number frequency lies in the unit interval `[0, 1]`. -/
theorem liminf_condNumFreq_mem_Icc (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) (R : ℝ) :
    Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop ∈ Set.Icc 0 1 :=
  ⟨liminf_condNumFreq_nonneg A q τ m₀ C₀ R, liminf_condNumFreq_le_one A q τ m₀ C₀ R⟩

/-- If `condNum A (igoCov A q τ m₀ C₀ t) ≤ R` holds eventually as `t → ∞`, then the empirical
frequency `condNumFreq A q τ m₀ C₀ R T` converges to `1` as `T → ∞`. -/
theorem tendsto_condNumFreq_one_of_eventually_le {A : Matrix ι ι ℝ} {q τ : ℝ}
    {m₀ : EuclideanSpace ℝ ι} {C₀ : Matrix ι ι ℝ} {R : ℝ}
    (h : ∀ᶠ t in Filter.atTop, condNum A (igoCov A q τ m₀ C₀ t) ≤ R) :
    Filter.Tendsto (condNumFreq A q τ m₀ C₀ R) Filter.atTop (nhds 1) := by
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp h
  let ind : ℕ → ℝ := {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ)
  have hlower : ∀ᶠ T : ℕ in Filter.atTop,
      1 - (t₀ : ℝ) / (T : ℝ) ≤ condNumFreq A q τ m₀ C₀ R T := by
    rw [Filter.eventually_atTop]
    refine ⟨max t₀ 1, fun T hT ↦ ?_⟩
    have ht₀_le : t₀ ≤ T := (le_max_left t₀ 1).trans hT
    have hT1 : 1 ≤ T := (le_max_right t₀ 1).trans hT
    have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hT1)
    have hsplit : T = t₀ + (T - t₀) := (Nat.add_sub_of_le ht₀_le).symm
    have hsum_ge : (T : ℝ) - (t₀ : ℝ) ≤ ∑ t ∈ Finset.range T, ind t := by
      conv_rhs => rw [hsplit, Finset.sum_range_add]
      have hpre : 0 ≤ ∑ t ∈ Finset.range t₀, ind t :=
        Finset.sum_nonneg fun t _ ↦ condNumInd_nonneg A q τ m₀ C₀ R t
      have hsuf : ∑ i ∈ Finset.range (T - t₀), ind (t₀ + i) = (T : ℝ) - (t₀ : ℝ) := by
        calc ∑ i ∈ Finset.range (T - t₀), ind (t₀ + i)
            = ∑ _ ∈ Finset.range (T - t₀), (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hmem : condNum A (igoCov A q τ m₀ C₀ (t₀ + i)) ≤ R :=
                ht₀ (t₀ + i) (Nat.le_add_right t₀ i)
              exact Set.indicator_of_mem hmem _
          _ = ((T - t₀ : ℕ) : ℝ) := by simp
          _ = (T : ℝ) - (t₀ : ℝ) := Nat.cast_sub ht₀_le
      linarith
    rw [condNumFreq_def]
    have hmul := mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.mpr hT_pos.le)
    have halg : (T : ℝ)⁻¹ * ((T : ℝ) - (t₀ : ℝ)) = 1 - (t₀ : ℝ) / (T : ℝ) := by
      field_simp [hT_pos.ne']
    exact halg ▸ hmul
  have htend_low : Filter.Tendsto (fun T : ℕ ↦ 1 - (t₀ : ℝ) / (T : ℝ)) Filter.atTop (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' htend_low tendsto_const_nhds hlower
    (Eventually.of_forall (condNumFreq_le_one A q τ m₀ C₀ R))

/-- If `condNum A (igoCov A q τ m₀ C₀ t) ≤ R` holds eventually as `t → ∞`, then
`Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop = 1`. -/
theorem liminf_condNumFreq_eq_one_of_eventually_le {A : Matrix ι ι ℝ} {q τ : ℝ}
    {m₀ : EuclideanSpace ℝ ι} {C₀ : Matrix ι ι ℝ} {R : ℝ}
    (h : ∀ᶠ t in Filter.atTop, condNum A (igoCov A q τ m₀ C₀ t) ≤ R) :
    Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop = 1 := by
  have htend := tendsto_condNumFreq_one_of_eventually_le h
  have hle : Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop ≤ 1 :=
    liminf_condNumFreq_le_one A q τ m₀ C₀ R
  refine le_antisymm hle ?_
  by_contra! hlt
  set L := Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop
  let b : ℝ := (L + 1) / 2
  have hb_lt1 : b < 1 := by dsimp [b]; linarith
  have hL_lt_b : L < b := by dsimp [b]; linarith
  have hev : ∀ᶠ T in Filter.atTop, b ≤ condNumFreq A q τ m₀ C₀ R T :=
    ((tendsto_order.mp htend).1 b hb_lt1).mono fun _ hT ↦ hT.le
  have hb_le_L : b ≤ L :=
    Filter.le_liminf_of_le (isCoboundedUnder_ge_condNumFreq A q τ m₀ C₀ R) hev
  linarith

end CondNumFreq

/-! ### Critical condition-number threshold and frequent boundedness assumption -/

section ThresholdAndAssumption
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Critical asymptotic condition-number frequency threshold
`-log γ / (log ρ - log γ)`, where `γ = gammaFactor A q τ` and
`ρ = rhoFactor q τ (Fintype.card ι) R`. -/
def condNumThreshold (A : Matrix ι ι ℝ) (q τ R : ℝ) : ℝ :=
  -Real.log (gammaFactor A q τ) /
    (Real.log (rhoFactor q τ (Fintype.card ι) R) - Real.log (gammaFactor A q τ))

/-- Defining formula for `condNumThreshold`. -/
theorem condNumThreshold_def (A : Matrix ι ι ℝ) (q τ R : ℝ) :
    condNumThreshold A q τ R =
      -Real.log (gammaFactor A q τ) /
        (Real.log (rhoFactor q τ (Fintype.card ι) R) - Real.log (gammaFactor A q τ)) := by rfl

private lemma log_gamma_and_rho_bounds [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q))
    {R : ℝ} (hR : 0 < R) :
    Real.log (gammaFactor A q τ) < 0 ∧
      0 < Real.log (rhoFactor q τ (Fintype.card ι) R) := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hτ_lt1 : τ < 1 := tau_lt_one_of_lt_tauCrit hq hτ.2
  have hγ_pos : 0 < gammaFactor A q τ := gammaFactor_pos hA hq.1.le ⟨hτ.1.le, hτ_lt1⟩
  have hγ_lt1 : gammaFactor A q τ < 1 := gammaFactor_lt_one hA hq1 ⟨hτ.1, hτ_lt1.le⟩
  have hρ_gt1 : 1 < rhoFactor q τ (Fintype.card ι) R :=
    one_lt_rhoFactor hq hτ Fintype.card_pos hR
  exact ⟨Real.log_neg hγ_pos hγ_lt1, Real.log_pos hρ_gt1⟩

/-- For positive definite `A` on a nonempty space, `q ∈ (0, 1/2)`, `τ ∈ (0, τ_crit(q))`, and
`0 < R`, the frequency threshold `condNumThreshold A q τ R` lies strictly in `(0, 1)`. -/
theorem condNumThreshold_mem_Ioo [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q))
    {R : ℝ} (hR : 0 < R) :
    condNumThreshold A q τ R ∈ Set.Ioo 0 1 := by
  obtain ⟨hlogγ, hlogρ⟩ := log_gamma_and_rho_bounds hA hq hτ hR
  rw [condNumThreshold_def]
  have hnum_pos : 0 < -Real.log (gammaFactor A q τ) := neg_pos.mpr hlogγ
  have hden_pos : 0 < Real.log (rhoFactor q τ (Fintype.card ι) R) -
      Real.log (gammaFactor A q τ) := by linarith
  exact ⟨div_pos hnum_pos hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩

/-- Strict positivity `0 < condNumThreshold A q τ R` for positive definite `A` on a nonempty space,
`q ∈ (0, 1/2)`, `τ ∈ (0, τ_crit(q))`, and `0 < R`. -/
theorem condNumThreshold_pos [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q))
    {R : ℝ} (hR : 0 < R) :
    0 < condNumThreshold A q τ R :=
  (condNumThreshold_mem_Ioo hA hq hτ hR).1

/-- Strict upper bound `condNumThreshold A q τ R < 1` for positive definite `A` on a nonempty space,
`q ∈ (0, 1/2)`, `τ ∈ (0, τ_crit(q))`, and `0 < R`. -/
theorem condNumThreshold_lt_one [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q))
    {R : ℝ} (hR : 0 < R) :
    condNumThreshold A q τ R < 1 :=
  (condNumThreshold_mem_Ioo hA hq hτ hR).2

/-- Frequent condition-number boundedness along the Gaussian IGO trajectory: there exists a finite
positive constant `R` whose asymptotic lower frequency of `condNum A (igoCov A q τ m₀ C₀ t) ≤ R`
strictly exceeds `condNumThreshold A q τ R`. -/
def CondNumFreqAssumption (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧
    condNumThreshold A q τ R < Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop

/-- Defining formula for `CondNumFreqAssumption`. -/
theorem condNumFreqAssumption_def (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι)
    (C₀ : Matrix ι ι ℝ) :
    CondNumFreqAssumption A q τ m₀ C₀ =
      (∃ R : ℝ, 0 < R ∧
        condNumThreshold A q τ R < Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop) := by
  rfl

/-- Unfolding equivalence for `CondNumFreqAssumption`. -/
@[simp, grind =]
theorem condNumFreqAssumption_iff {A : Matrix ι ι ℝ} {q τ : ℝ} {m₀ : EuclideanSpace ℝ ι}
    {C₀ : Matrix ι ι ℝ} :
    CondNumFreqAssumption A q τ m₀ C₀ ↔
      ∃ R : ℝ, 0 < R ∧
        condNumThreshold A q τ R < Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop := by
  rfl

/-- Since `1 ≤ condNum A C_t` makes `condNumFreq A q τ m₀ C₀ R = 0` whenever `R < 1` while
`0 < condNumThreshold A q τ R`, `CondNumFreqAssumption` is equivalent to quantifying over
thresholds `1 ≤ R`. -/
theorem condNumFreqAssumption_iff_one_le [Nonempty ι] {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef)
    (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) :
    CondNumFreqAssumption A q τ m₀ C₀ ↔
      ∃ R : ℝ, 1 ≤ R ∧
        condNumThreshold A q τ R < Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop := by
  constructor
  · rintro ⟨R, hR, hlim⟩
    rcases le_or_gt 1 R with hR1 | hR_lt1
    · exact ⟨R, hR1, hlim⟩
    · exfalso
      have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
      have hτ_Ioc : τ ∈ Set.Ioc 0 1 := ⟨hτ.1, (tau_lt_one_of_lt_tauCrit hq hτ.2).le⟩
      have hzero : condNumFreq A q τ m₀ C₀ R = fun _ : ℕ ↦ (0 : ℝ) :=
        funext (condNumFreq_eq_zero_of_lt_one hA hC₀ m₀ hq1 hτ_Ioc hR_lt1)
      rw [hzero, Filter.liminf_const] at hlim
      exact not_lt_of_gt (condNumThreshold_pos hA hq hτ hR) hlim
  · rintro ⟨R, hR1, hlim⟩
    exact ⟨R, zero_lt_one.trans_le hR1, hlim⟩

/-- Eventual condition-number boundedness `condNum A (igoCov A q τ m₀ C₀ t) ≤ R` (with `0 < R`)
implies `CondNumFreqAssumption A q τ m₀ C₀`, since the asymptotic frequency equals `1` whereas
`condNumThreshold A q τ R < 1`. -/
theorem condNumFreqAssumption_of_eventually_le [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {m₀ : EuclideanSpace ℝ ι} {C₀ : Matrix ι ι ℝ} {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) {R : ℝ} (hR : 0 < R)
    (h : ∀ᶠ t in Filter.atTop, condNum A (igoCov A q τ m₀ C₀ t) ≤ R) :
    CondNumFreqAssumption A q τ m₀ C₀ := by
  refine ⟨R, hR, ?_⟩
  rw [liminf_condNumFreq_eq_one_of_eventually_le h]
  exact condNumThreshold_lt_one hA hq hτ hR

end ThresholdAndAssumption

/-! ### Global convergence of the mean vector and joint convergence summary -/

section MeanConvergence

private lemma shifted_condNumInd_sum_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (q τ : ℝ) (m₀ : EuclideanSpace ℝ ι) (C₀ : Matrix ι ι ℝ) (R : ℝ)
    (t₀ : ℕ) {T : ℕ} (hT : 0 < T) :
    (T : ℝ) * condNumFreq A q τ m₀ C₀ R (t₀ + T) - (t₀ : ℝ) ≤
      ∑ i ∈ Finset.range T,
        {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ) (t₀ + i) := by
  let ind : ℕ → ℝ := {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ)
  have htT_pos : (0 : ℝ) < ((t₀ + T : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.add_pos_right t₀ hT)
  have hfreq_nonneg : 0 ≤ condNumFreq A q τ m₀ C₀ R (t₀ + T) :=
    condNumFreq_nonneg A q τ m₀ C₀ R (t₀ + T)
  have htotal : ((t₀ + T : ℕ) : ℝ) * condNumFreq A q τ m₀ C₀ R (t₀ + T) =
      ∑ t ∈ Finset.range (t₀ + T), ind t := by
    rw [condNumFreq_def, ← mul_assoc, mul_inv_cancel₀ htT_pos.ne', one_mul]
  have hT_le : (T : ℝ) * condNumFreq A q τ m₀ C₀ R (t₀ + T) ≤
      ∑ t ∈ Finset.range (t₀ + T), ind t := by
    rw [← htotal]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left T t₀)) hfreq_nonneg
  have hpre_le : ∑ t ∈ Finset.range t₀, ind t ≤ (t₀ : ℝ) := by
    calc ∑ t ∈ Finset.range t₀, ind t
        ≤ ∑ _ ∈ Finset.range t₀, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ condNumInd_le_one A q τ m₀ C₀ R t
      _ = (t₀ : ℝ) := by simp
  have hsplit : ∑ t ∈ Finset.range (t₀ + T), ind t =
      ∑ t ∈ Finset.range t₀, ind t + ∑ i ∈ Finset.range T, ind (t₀ + i) :=
    Finset.sum_range_add ind t₀ T
  linarith

/-- Under `q ∈ (0, 1/2)`, `τ ∈ (0, τ_crit(q))`, and `CondNumFreqAssumption A q τ m₀ C₀`, the
limiting expected quadratic objective value `limitObjValue A q τ m₀ C₀` vanishes. -/
theorem limitObjValue_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q))
    (hCond : CondNumFreqAssumption A q τ m₀ C₀) :
    limitObjValue A q τ m₀ C₀ = 0 := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hτ_lt1 : τ < 1 := tau_lt_one_of_lt_tauCrit hq hτ.2
  have hτ_Ioc : τ ∈ Set.Ioc 0 1 := ⟨hτ.1, hτ_lt1.le⟩
  have hV_nonneg : 0 ≤ limitObjValue A q τ m₀ C₀ :=
    limitObjValue_nonneg hA.posSemidef q τ m₀ C₀
  by_contra hV_ne
  have hV : 0 < limitObjValue A q τ m₀ C₀ := lt_of_le_of_ne hV_nonneg (Ne.symm hV_ne)
  obtain ⟨R, hR, hlim⟩ := hCond
  let r : ℕ → ℝ := fun t ↦ (A * igoCov A q τ m₀ C₀ t).trace
  have hr_pos : ∀ t : ℕ, 0 < r t := fun t ↦
    trace_mul_pos hA (posDef_igoCov hA hC₀ m₀ hq1 hτ_Ioc t)
  let ρ : ℝ := rhoFactor q τ (Fintype.card ι) R
  let γ : ℝ := gammaFactor A q τ
  have hρ_gt1 : 1 < ρ := one_lt_rhoFactor hq hτ Fintype.card_pos hR
  have hρ_pos : 0 < ρ := zero_lt_one.trans hρ_gt1
  have hγ_pos : 0 < γ := gammaFactor_pos hA hq.1.le ⟨hτ.1.le, hτ_lt1⟩
  obtain ⟨hlogγ_neg, hlogρ_pos⟩ := log_gamma_and_rho_bounds hA hq hτ hR
  let D : ℝ := Real.log ρ - Real.log γ
  have hD_pos : 0 < D := by dsimp [D, ρ, γ]; linarith
  obtain ⟨t₀, ht₀⟩ := Filter.eventually_atTop.mp
    (eventually_trace_igoCov_succ_ge_rhoFactor hA hC₀ m₀ hq hτ hV hR)
  let ind : ℕ → ℝ := {t : ℕ | condNum A (igoCov A q τ m₀ C₀ t) ≤ R}.indicator (1 : ℕ → ℝ)
  have hstep : ∀ t ≥ t₀, ind t * D + Real.log γ ≤ Real.log (r (t + 1)) - Real.log (r t) := by
    intro t ht
    by_cases hcond : condNum A (igoCov A q τ m₀ C₀ t) ≤ R
    · have hind : ind t = 1 := Set.indicator_of_mem hcond _
      have hmul : ρ * r t ≤ r (t + 1) := ht₀ t ht hcond
      have hlog := Real.log_le_log (mul_pos hρ_pos (hr_pos t)) hmul
      rw [Real.log_mul hρ_pos.ne' (hr_pos t).ne'] at hlog
      rw [hind]; dsimp [D]; linarith
    · have hind : ind t = 0 := Set.indicator_of_notMem hcond _
      have hmul : γ * r t ≤ r (t + 1) := gammaFactor_mul_trace_le_succ hA hC₀ m₀ hq1 hτ_Ioc t
      have hlog := Real.log_le_log (mul_pos hγ_pos (hr_pos t)) hmul
      rw [Real.log_mul hγ_pos.ne' (hr_pos t).ne'] at hlog
      rw [hind, zero_mul, zero_add]; linarith
  have htele : ∀ T : ℕ,
      (∑ i ∈ Finset.range T, ind (t₀ + i)) * D + (T : ℝ) * Real.log γ ≤
        Real.log (r (t₀ + T)) - Real.log (r t₀) := by
    intro T
    have hsum_le : ∑ i ∈ Finset.range T, (ind (t₀ + i) * D + Real.log γ) ≤
        ∑ i ∈ Finset.range T, (Real.log (r (t₀ + (i + 1))) - Real.log (r (t₀ + i))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Nat.add_assoc]
      exact hstep (t₀ + i) (Nat.le_add_right t₀ i)
    have hlhs : ∑ i ∈ Finset.range T, (ind (t₀ + i) * D + Real.log γ) =
        (∑ i ∈ Finset.range T, ind (t₀ + i)) * D + (T : ℝ) * Real.log γ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have hrhs : ∑ i ∈ Finset.range T, (Real.log (r (t₀ + (i + 1))) - Real.log (r (t₀ + i))) =
        Real.log (r (t₀ + T)) - Real.log (r t₀) := by
      simpa only [Nat.add_zero] using
        Finset.sum_range_sub (fun i ↦ Real.log (r (t₀ + i))) T
    linarith
  let θ : ℝ := condNumThreshold A q τ R
  let L : ℝ := Filter.liminf (condNumFreq A q τ m₀ C₀ R) Filter.atTop
  have hθ_lt_L : θ < L := hlim
  let μ : ℝ := (θ + L) / 2
  have hθ_lt_μ : θ < μ := by dsimp [μ]; linarith
  have hμ_lt_L : μ < L := by dsimp [μ]; linarith
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    (Filter.eventually_lt_of_lt_liminf hμ_lt_L (isBoundedUnder_ge_condNumFreq A q τ m₀ C₀ R))
  have htr_cont : Continuous (fun M : Matrix ι ι ℝ ↦ M.trace) := by
    unfold Matrix.trace Matrix.diag
    fun_prop
  have hr_tendsto : Filter.Tendsto r Filter.atTop (nhds 0) :=
    (htr_cont.tendsto' 0 0 (Matrix.trace_zero ι ℝ)).comp
      (tendsto_mul_igoCov_zero hA hC₀ m₀ hq1 hτ_Ioc)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hr_tendsto).2 (r t₀) (hr_pos t₀))
  let δ : ℝ := (μ - θ) * D
  have hδ_pos : 0 < δ := mul_pos (sub_pos.mpr hθ_lt_μ) hD_pos
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt ((t₀ : ℝ) * D / δ)
  let T : ℕ := max (max N₁ N₂) (max N₃ 1)
  have hT_ge_N₁ : N₁ ≤ T := (le_max_left N₁ N₂).trans (le_max_left _ _)
  have hT_ge_N₂ : N₂ ≤ T := (le_max_right N₁ N₂).trans (le_max_left _ _)
  have hT_ge_N₃ : N₃ ≤ T := (le_max_left N₃ 1).trans (le_max_right _ _)
  have hT_ge_1 : 1 ≤ T := (le_max_right N₃ 1).trans (le_max_right _ _)
  have hT_pos : 0 < T := Nat.lt_of_lt_of_le zero_lt_one hT_ge_1
  have hT_real_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT_pos
  have hfreq_gt : μ < condNumFreq A q τ m₀ C₀ R (t₀ + T) :=
    hN₁ (t₀ + T) (hT_ge_N₁.trans (Nat.le_add_left T t₀))
  have hshift := shifted_condNumInd_sum_ge A q τ m₀ C₀ R t₀ hT_pos
  have hsum_gt : (T : ℝ) * μ - (t₀ : ℝ) < ∑ i ∈ Finset.range T, ind (t₀ + i) := by
    have hmul : (T : ℝ) * μ < (T : ℝ) * condNumFreq A q τ m₀ C₀ R (t₀ + T) :=
      mul_lt_mul_of_pos_left hfreq_gt hT_real_pos
    linarith
  have hlogγ_eq : Real.log γ = -θ * D := by
    have hθ_def : θ = -Real.log γ / D := by rfl
    rw [hθ_def, neg_mul, div_mul_cancel₀ _ hD_pos.ne', neg_neg]
  have hdrift_pos : 0 < ((T : ℝ) * μ - (t₀ : ℝ)) * D + (T : ℝ) * Real.log γ := by
    have halg : ((T : ℝ) * μ - (t₀ : ℝ)) * D + (T : ℝ) * Real.log γ =
        (T : ℝ) * δ - (t₀ : ℝ) * D := by
      rw [hlogγ_eq]; dsimp [δ]; ring
    have hN₃_le_T : (N₃ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT_ge_N₃
    have hgt : (t₀ : ℝ) * D < (T : ℝ) * δ :=
      (div_lt_iff₀ hδ_pos).mp (hN₃.trans_le hN₃_le_T)
    linarith
  have hlog_diff_pos : 0 < Real.log (r (t₀ + T)) - Real.log (r t₀) := by
    have hmul : ((T : ℝ) * μ - (t₀ : ℝ)) * D <
        (∑ i ∈ Finset.range T, ind (t₀ + i)) * D :=
      mul_lt_mul_of_pos_right hsum_gt hD_pos
    linarith [htele T]
  have hr_lt : r (t₀ + T) < r t₀ := hN₂ (t₀ + T) (hT_ge_N₂.trans (Nat.le_add_left T t₀))
  have hlog_le : Real.log (r (t₀ + T)) ≤ Real.log (r t₀) :=
    Real.log_le_log (hr_pos (t₀ + T)) hr_lt.le
  linarith

/-- Global convergence of the Gaussian IGO mean vector `igoMean A q τ m₀ C₀` to `0` on a strongly
convex quadratic objective with `q ∈ (0, 1/2)`, `τ ∈ (0, τ_crit(q))`, and
`CondNumFreqAssumption A q τ m₀ C₀`. -/
theorem tendsto_igoMean_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q))
    (hCond : CondNumFreqAssumption A q τ m₀ C₀) :
    Filter.Tendsto (igoMean A q τ m₀ C₀) Filter.atTop (nhds 0) := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hτ_Ioc : τ ∈ Set.Ioc 0 1 := ⟨hτ.1, (tau_lt_one_of_lt_tauCrit hq hτ.2).le⟩
  have hquad := tendsto_quadObj_igoMean_limitObjValue hA hC₀ m₀ hq1 hτ_Ioc
  rw [limitObjValue_eq_zero hA hC₀ m₀ hq hτ hCond] at hquad
  exact tendsto_zero_of_tendsto_quadObj_zero hA hquad

/-- Combined convergence of both `igoMean A q τ m₀ C₀` and `igoCov A q τ m₀ C₀` to `0` under
`q ∈ (0, 1/2)`, `τ ∈ (0, τ_crit(q))`, and `CondNumFreqAssumption A q τ m₀ C₀`. -/
theorem tendsto_igoMean_and_igoCov_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q))
    (hCond : CondNumFreqAssumption A q τ m₀ C₀) :
    Filter.Tendsto (igoMean A q τ m₀ C₀) Filter.atTop (nhds 0) ∧
      Filter.Tendsto (igoCov A q τ m₀ C₀) Filter.atTop (nhds 0) :=
  ⟨tendsto_igoMean_zero hA hC₀ m₀ hq hτ hCond,
    tendsto_igoCov_zero hA hC₀ m₀ ⟨hq.1, by linarith [hq.2]⟩
      ⟨hτ.1, (tau_lt_one_of_lt_tauCrit hq hτ.2).le⟩⟩

/-- Joint parameter convergence `(m_t, C_t) → (0, 0)` of the Gaussian IGO trajectory `igoIter`
under `q ∈ (0, 1/2)`, `τ ∈ (0, τ_crit(q))`, and `CondNumFreqAssumption A q τ m₀ C₀`. -/
theorem tendsto_igoIter_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef) (m₀ : EuclideanSpace ℝ ι)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q))
    (hCond : CondNumFreqAssumption A q τ m₀ C₀) :
    Filter.Tendsto (igoIter A q τ m₀ C₀) Filter.atTop (nhds (0, 0)) := by
  obtain ⟨hm, hC⟩ := tendsto_igoMean_and_igoCov_zero hA hC₀ m₀ hq hτ hCond
  have hpair : (fun t ↦ (igoMean A q τ m₀ C₀ t, igoCov A q τ m₀ C₀ t)) = igoIter A q τ m₀ C₀ := by
    ext t <;> simp [igoMean_def, igoCov_def]
  exact hpair ▸ hm.prodMk_nhds hC

end MeanConvergence

/-! ### Non-degenerate intended-domain witnesses in dimensions one and two -/

section Witnesses

/-- In dimension `1` (`[Subsingleton ι] [Nonempty ι]`), `CondNumFreqAssumption A q τ m₀ C₀` holds
unconditionally for every initialization `(m₀, C₀)` with positive definite `A` and `C₀`,
`q ∈ (0, 1/2)`, and `τ ∈ (0, τ_crit(q))`. -/
theorem condNumFreqAssumption_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Subsingleton ι] [Nonempty ι] {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) :
    CondNumFreqAssumption A q τ m₀ C₀ := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hτ_Ioc : τ ∈ Set.Ioc 0 1 := ⟨hτ.1, (tau_lt_one_of_lt_tauCrit hq hτ.2).le⟩
  refine condNumFreqAssumption_of_eventually_le hA hq hτ zero_lt_one
    (Eventually.of_forall fun t ↦ ?_)
  rw [condNum_eq_one_of_subsingleton hA (posDef_igoCov hA hC₀ m₀ hq1 hτ_Ioc t)]

/-- Unconditional joint convergence `(m_t, C_t) → (0, 0)` of the one-dimensional Gaussian IGO
trajectory for arbitrary initial mean `m₀` (including `m₀ ≠ 0`), positive definite `A` and `C₀`,
`q ∈ (0, 1/2)`, and `τ ∈ (0, τ_crit(q))`. -/
theorem tendsto_igoIter_zero_of_subsingleton {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Subsingleton ι] [Nonempty ι] {A C₀ : Matrix ι ι ℝ} (hA : A.PosDef) (hC₀ : C₀.PosDef)
    (m₀ : EuclideanSpace ℝ ι) {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2))
    (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) :
    Filter.Tendsto (igoIter A q τ m₀ C₀) Filter.atTop (nhds (0, 0)) :=
  tendsto_igoIter_zero hA hC₀ m₀ hq hτ (condNumFreqAssumption_of_subsingleton hA hC₀ m₀ hq hτ)

/-- Concrete non-stationary one-dimensional witness on `Fin 1` (`m₀ ≠ 0`) jointly satisfying all
hypotheses of `tendsto_igoMean_zero` and `tendsto_igoIter_zero`. -/
theorem exists_fin_one_nonzero_init_igo_convergence :
    ∃ (A C₀ : Matrix (Fin 1) (Fin 1) ℝ) (m₀ : EuclideanSpace ℝ (Fin 1)) (q τ : ℝ),
      A.PosDef ∧ C₀.PosDef ∧ m₀ ≠ 0 ∧ q ∈ Set.Ioo 0 (1 / 2) ∧
        τ ∈ Set.Ioo 0 (tauCrit q) ∧ CondNumFreqAssumption A q τ m₀ C₀ ∧
        Filter.Tendsto (igoIter A q τ m₀ C₀) Filter.atTop (nhds (0, 0)) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
  let C₀ : Matrix (Fin 1) (Fin 1) ℝ := (3 : ℝ) • 1
  let m₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let q : ℝ := 1 / 4
  let τ : ℝ := tauCrit q / 2
  have hA : A.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hC₀ : C₀.PosDef := Matrix.PosDef.one.smul (by norm_num)
  have hm₀ : m₀ ≠ 0 := by
    intro h
    have h0 : (1 : ℝ) = 0 := by simpa [m₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    norm_num at h0
  have hq : q ∈ Set.Ioo 0 (1 / 2) := by dsimp [q]; constructor <;> norm_num
  have htc : 0 < tauCrit q := tauCrit_pos hq
  have hτ : τ ∈ Set.Ioo 0 (tauCrit q) := by dsimp [τ]; constructor <;> linarith
  exact ⟨A, C₀, m₀, q, τ, hA, hC₀, hm₀, hq, hτ,
    condNumFreqAssumption_of_subsingleton hA hC₀ m₀ hq hτ,
    tendsto_igoIter_zero_of_subsingleton hA hC₀ m₀ hq hτ⟩

/-- Along the Hessian-adapted manifold initialized at `(0, c₀ • A⁻¹)` with `0 < c₀`, positive
definite `A` on a nonempty space, `q ∈ (0, 1/2)`, and `τ ∈ (0, τ_crit(q))`,
`CondNumFreqAssumption A q τ 0 (c₀ • A⁻¹)` holds unconditionally in arbitrary dimension. -/
theorem condNumFreqAssumption_zero_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) :
    CondNumFreqAssumption A q τ 0 (c₀ • A⁻¹) := by
  have hq1 : q ∈ Set.Ioo 0 1 := ⟨hq.1, by linarith [hq.2]⟩
  have hτ_Ioc : τ ∈ Set.Ioc 0 1 := ⟨hτ.1, (tau_lt_one_of_lt_tauCrit hq hτ.2).le⟩
  refine condNumFreqAssumption_of_eventually_le hA hq hτ zero_lt_one
    (Eventually.of_forall fun t ↦ ?_)
  rw [condNum_igoCov_zero_smul_inv hA hc₀ hq1 hτ_Ioc t]

/-- Joint convergence `(m_t, C_t) → (0, 0)` along the Hessian-adapted trajectory initialized at
`(0, c₀ • A⁻¹)` in arbitrary positive dimension. -/
theorem tendsto_igoIter_zero_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {q τ : ℝ} (hq : q ∈ Set.Ioo 0 (1 / 2)) (hτ : τ ∈ Set.Ioo 0 (tauCrit q)) :
    Filter.Tendsto (igoIter A q τ 0 (c₀ • A⁻¹)) Filter.atTop (nhds (0, 0)) := by
  have h1 : (1 - CFC.sqrt A * (0 : Matrix ι ι ℝ) * CFC.sqrt A).PosDef := by
    simpa using Matrix.PosDef.one
  have hA_inv : A⁻¹.PosDef := by
    simpa using (hA.posDef_inv_sub_iff (0 : Matrix ι ι ℝ)).mpr h1
  exact tendsto_igoIter_zero hA (hA_inv.smul hc₀) 0 hq hτ
    (condNumFreqAssumption_zero_smul_inv hA hc₀ hq hτ)

private lemma condNum_diagonal_one_two :
    condNum (Matrix.diagonal (![1, 2] : Fin 2 → ℝ)) 1 = 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  have hspec : spectrum ℝ (A * 1) = ({1, 2} : Set ℝ) := by
    rw [Matrix.mul_one]
    ext r
    have hmat : algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℝ) r - A =
        Matrix.diagonal (fun i : Fin 2 ↦ r - (![1, 2] : Fin 2 → ℝ) i) := by
      ext i j
      by_cases hij : i = j <;> simp [A, Algebra.algebraMap_eq_smul_one, hij]
    rw [spectrum.mem_iff, hmat, Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal,
      Fin.prod_univ_two, isUnit_iff_ne_zero, not_not, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hmax : sSup ({1, 2} : Set ℝ) = 2 := by
    refine IsGreatest.csSup_eq ⟨by simp, ?_⟩
    rintro x (rfl | rfl) <;> norm_num
  have hmin : sInf ({1, 2} : Set ℝ) = 1 := by
    refine IsLeast.csInf_eq ⟨by simp, ?_⟩
    rintro x (rfl | rfl) <;> norm_num
  rw [condNum_def, lambdaMax_def, lambdaMin_def, hspec, hmax, hmin, div_one]

/-- Concrete multi-dimensional anisotropic Hessian witness on `Fin 2` (`A = diag(1, 2)` with
`condNum A 1 = 2 > 1`) jointly satisfying all hypotheses of `tendsto_igoIter_zero` at `(0, A⁻¹)`
and covariance convergence `tendsto_igoCov_zero` from a nonzero initial mean `m₀ ≠ 0`. -/
theorem exists_fin_two_anisotropic_igo_convergence :
    ∃ (A C₀ : Matrix (Fin 2) (Fin 2) ℝ) (m₀ : EuclideanSpace ℝ (Fin 2)),
      A.PosDef ∧
      condNum A 1 = 2 ∧
      1 < condNum A 1 ∧
      A⁻¹.PosDef ∧
      CondNumFreqAssumption A (1 / 4) (tauCrit (1 / 4) / 2) 0 A⁻¹ ∧
      Filter.Tendsto (igoIter A (1 / 4) (tauCrit (1 / 4) / 2) 0 A⁻¹)
        Filter.atTop (nhds (0, 0)) ∧
      m₀ ≠ 0 ∧
      C₀.PosDef ∧
      Filter.Tendsto (igoCov A (1 / 4) (1 / 2) m₀ C₀) Filter.atTop (nhds 0) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let C₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  let m₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -2]
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num,
    by norm_num⟩)
  have hcond : condNum A 1 = 2 := condNum_diagonal_one_two
  have h1 : (1 - CFC.sqrt A * (0 : Matrix (Fin 2) (Fin 2) ℝ) * CFC.sqrt A).PosDef := by
    simpa using Matrix.PosDef.one
  have hA_inv : A⁻¹.PosDef := by
    simpa using (hA.posDef_inv_sub_iff (0 : Matrix (Fin 2) (Fin 2) ℝ)).mpr h1
  have hq : (1 / 4 : ℝ) ∈ Set.Ioo 0 (1 / 2) := by constructor <;> norm_num
  have htc : 0 < tauCrit (1 / 4) := tauCrit_pos hq
  have hτ : tauCrit (1 / 4) / 2 ∈ Set.Ioo 0 (tauCrit (1 / 4)) := by constructor <;> linarith
  have hCondAssump : CondNumFreqAssumption A (1 / 4) (tauCrit (1 / 4) / 2) 0 A⁻¹ := by
    simpa only [one_smul] using condNumFreqAssumption_zero_smul_inv hA one_pos hq hτ
  have hIter : Filter.Tendsto (igoIter A (1 / 4) (tauCrit (1 / 4) / 2) 0 A⁻¹)
      Filter.atTop (nhds (0, 0)) :=
    tendsto_igoIter_zero hA hA_inv 0 hq hτ hCondAssump
  have hm₀ : m₀ ≠ 0 := by
    intro h
    have h0 : (1 : ℝ) = 0 := by
      simpa [m₀] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    norm_num at h0
  have hC₀ : C₀.PosDef := Matrix.posDef_diagonal_iff.mpr (Fin.forall_fin_two.mpr ⟨by norm_num,
    by norm_num⟩)
  have hCov : Filter.Tendsto (igoCov A (1 / 4) (1 / 2) m₀ C₀) Filter.atTop (nhds 0) :=
    tendsto_igoCov_zero hA hC₀ m₀ (by constructor <;> norm_num) (by constructor <;> norm_num)
  exact ⟨A, C₀, m₀, hA, hcond, by linarith, hA_inv, hCondAssump, hIter, hm₀, hC₀, hCov⟩

end Witnesses

end Papers.arxiv_2606_17523
