module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torey Hilbert, "Predictive Inference via
   Kernel Density Estimates", arXiv:2605.14008 (v1), https://arxiv.org/abs/2605.14008. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14008.RecursiveNonCompact

/-!
# Horizon-$n$ Subtree Displacement Majorant and Future $\sigma$-Field

This module develops the subtree displacement majorant $\tilde{V}_n(k)$, the future noise
$\sigma$-algebra $\mathcal{F}_{\ge n}$, and the exact expectation bound for the sample average
$W_{n,m} = \frac{1}{m} \sum_{i=1}^m \tilde{V}_n(i)$ supporting the general unbounded-kernel and
Gaussian recursive non-compactness proof in Section 2 (line 166) of T. Hilbert, *Predictive
Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`). All results are proved under
standard Lean axioms.

## Main definitions and results

- `Papers.arxiv_2605_14008.subtreeDispBound`: horizon-$n$ subtree displacement majorant
  $\tilde{V}_n(k)$ bounding $\|\tilde{X}_j - \tilde{X}_n\|$ along the descendant subtree of $n$
  (`norm_recursiveProcess_sub_le_subtreeDispBound`).
- `Papers.arxiv_2605_14008.futureSigma`: future noise $\sigma$-algebra
  $\mathcal{F}_{\ge n} = \sigma(\{(Y_k, M_k) : k \ge n\})$, independent of $\mathcal{F}_n$
  (`indep_processSigma_futureSigma`).
- `Papers.arxiv_2605_14008.subtreeDispAvg` and `Papers.arxiv_2605_14008.tailBandwidthBound`:
  the sample average $W_{n,m}$ and deterministic tail bandwidth bound $\eta_n \to 0$
  (`tendsto_tailBandwidthBound_zero`), satisfying $\mathbb{E}[W_{n,m}] \le \eta_n / n$
  (`integral_subtreeDispAvg_le`).
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2605_14008

/-! ## Section 1: Horizon-$n$ Subtree Displacement Majorant and Future $\sigma$-Field -/

section SubtreeDispBound

variable {Ω E : Type*}

/-- Horizon-$n$ subtree displacement majorant $\tilde{V}_n(k)(\omega)$: zero for
$k \le \max(n, 1)$, and at step $k = m + 1 > \max(n, 1)$ with parent
$p = \mathrm{parentIdx}(m, M_m(\omega))$, equals $\tilde{V}_n(p) + h_p \|Y_m\|$ when
$\mathrm{ancestorAt}(M, n, p, \omega) = n$ and $0$ otherwise. -/
noncomputable def subtreeDispBound [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n k : ℕ) (ω : Ω) : ℝ :=
  if hk : k ≤ max n 1 then 0
  else
    have hk1 : 1 ≤ k - 1 := by omega
    have hlt : parentIdx (k - 1) (M (k - 1) ω) < k := by
      have hp := parentIdx_le hk1 (M (k - 1) ω)
      omega
    let p := parentIdx (k - 1) (M (k - 1) ω)
    if ancestorAt M n p ω = n then
      subtreeDispBound h Y M n p ω + h p * ‖Y (k - 1) ω‖
    else 0
termination_by k

private lemma subtreeDispBound_of_le [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    subtreeDispBound h Y M n k ω = 0 := by
  have hk' : k ≤ max n 1 := hk.trans (le_max_left n 1)
  rw [subtreeDispBound, dite_eq_left_iff.mpr fun h ↦ (h hk').elim]

private lemma subtreeDispBound_succ [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) (ω : Ω) :
    subtreeDispBound h Y M n (k + 1) ω =
      if ancestorAt M n (parentIdx k (M k ω)) ω = n then
        subtreeDispBound h Y M n (parentIdx k (M k ω)) ω +
          h (parentIdx k (M k ω)) * ‖Y k ω‖
      else 0 := by
  have hnotle : ¬ (k + 1 ≤ max n 1) := by omega
  conv_lhs => rw [subtreeDispBound]
  simp only [hnotle, ↓reduceDIte, Nat.add_sub_cancel]

private lemma subtreeDispBound_eq_zero_of_ancestorAt_ne [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n k : ℕ} (hn : 1 ≤ n) (ω : Ω) (hne : ancestorAt M n k ω ≠ n) :
    subtreeDispBound h Y M n k ω = 0 := by
  by_cases hk : k ≤ n
  · exact subtreeDispBound_of_le h Y M hk ω
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hnm : n ≤ m := by omega
    rw [subtreeDispBound_succ h Y M hn hnm ω]
    have hanc : ancestorAt M n (parentIdx m (M m ω)) ω ≠ n := by
      rwa [← ancestorAt_succ_of_le M hn hnm ω]
    exact ite_eq_right_iff.mpr fun h ↦ (hanc h).elim

/-- The horizon-$n$ subtree displacement majorant $\tilde{V}_n(k)$ is nonnegative whenever
$h_r \ge 0$ for all $r \ge 1$. -/
theorem subtreeDispBound_nonneg [SeminormedAddCommGroup E]
    {h : ℕ → ℝ} (hh : ∀ k, 1 ≤ k → 0 ≤ h k)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (ω : Ω) :
    0 ≤ subtreeDispBound h Y M n k ω := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ n
    · rw [subtreeDispBound_of_le h Y M hk ω]
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hnm : n ≤ m := by omega
      have hm1 : 1 ≤ m := hn.trans hnm
      rw [subtreeDispBound_succ h Y M hn hnm ω]
      split_ifs with hanc
      · set p := parentIdx m (M m ω)
        have hp_lt : p < m + 1 := Nat.lt_succ_of_le (parentIdx_le hm1 (M m ω))
        exact add_nonneg (ih p hp_lt) (mul_nonneg (hh p (one_le_parentIdx m _)) (norm_nonneg _))
      · exact le_rfl

/-- Every vertex $j$ whose horizon-$n$ ancestor is $n$ satisfies
$\|\tilde{X}_j - \tilde{X}_n\| \le \tilde{V}_n(j)$. -/
theorem norm_recursiveProcess_sub_le_subtreeDispBound
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℕ → ℝ} (hh : ∀ k, 1 ≤ k → 0 ≤ h k)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n) {j : ℕ} (ω : Ω) (hanc : ancestorAt M n j ω = n) :
    ‖recursiveProcess h Y M j ω - recursiveProcess h Y M n ω‖ ≤
      subtreeDispBound h Y M n j ω := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hle : j ≤ n
    · rw [ancestorAt_of_le M hle ω] at hanc
      subst hanc
      rw [sub_self, norm_zero, subtreeDispBound_of_le h Y M le_rfl ω]
    · obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      have hnm : n ≤ m := by omega
      have hm1 : 1 ≤ m := hn.trans hnm
      set p := parentIdx m (M m ω)
      have hanc_p : ancestorAt M n p ω = n := by
        rwa [← ancestorAt_succ_of_le M hn hnm ω]
      have hp1 : 1 ≤ p := one_le_parentIdx m (M m ω)
      have hp_lt : p < m + 1 := Nat.lt_succ_of_le (parentIdx_le hm1 (M m ω))
      have ih_p := ih p hp_lt hanc_p
      rw [subtreeDispBound_succ h Y M hn hnm ω, ite_eq_left_iff.mpr fun h ↦ (h hanc_p).elim,
        recursiveProcess_succ h Y M hm1 ω, add_sub_right_comm]
      calc ‖recursiveProcess h Y M p ω - recursiveProcess h Y M n ω + h p • Y m ω‖
          ≤ ‖recursiveProcess h Y M p ω - recursiveProcess h Y M n ω‖ +
              ‖h p • Y m ω‖ := norm_add_le _ _
        _ = ‖recursiveProcess h Y M p ω - recursiveProcess h Y M n ω‖ +
              h p * ‖Y m ω‖ := by
            rw [norm_smul, Real.norm_of_nonneg (hh p hp1)]
        _ ≤ subtreeDispBound h Y M n p ω + h p * ‖Y m ω‖ := add_le_add ih_p le_rfl

/-- Future noise $\sigma$-algebra $\mathcal{F}_{\ge n} = \sigma(\{(Y_k, M_k) : k \ge n\})$. -/
@[implicit_reducible]
def futureSigma [MeasurableSpace E]
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) : MeasurableSpace Ω :=
  TauCeti.Probability.blockSigma (combinedNoise Y M) {p : (_ : Bool) × ℕ | n ≤ p.2}

/-- The future noise $\sigma$-algebra $\mathcal{F}_{\ge n}$ is contained in the ambient
$\sigma$-algebra. -/
theorem futureSigma_le [mΩ : MeasurableSpace Ω] [MeasurableSpace E]
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY : ∀ k, Measurable (Y k)) (hM : ∀ k, Measurable (M k)) (n : ℕ) :
    futureSigma Y M n ≤ mΩ := by
  rw [futureSigma]
  exact TauCeti.Probability.blockSigma_le _ fun p _ ↦ measurable_combinedNoise hY hM p

/-- The history $\sigma$-algebra $\mathcal{F}_n$ and the future $\sigma$-algebra
$\mathcal{F}_{\ge n}$ are independent. -/
theorem indep_processSigma_futureSigma [MeasurableSpace Ω] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P) (n : ℕ) :
    Indep (processSigma Y M n) (futureSigma Y M n) P := by
  have hdisj : Disjoint {p : (_ : Bool) × ℕ | p.2 < n} {p : (_ : Bool) × ℕ | n ≤ p.2} := by
    rw [Set.disjoint_left]
    intro p hp1 hp2
    exact not_le_of_gt (show p.2 < n from hp1) (show n ≤ p.2 from hp2)
  rw [processSigma_def, futureSigma]
  exact indep_blockSigma_combinedNoise hY_meas hM_meas hY_indep hM_indep hYM_indep hdisj

private lemma measurable_Y_blockSigma [MeasurableSpace E]
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {S : Set ((_ : Bool) × ℕ)} {k : ℕ}
    (hk : (⟨true, k⟩ : (_ : Bool) × ℕ) ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M) S] (Y k) := by
  have hmem := TauCeti.Probability.measurable_blockSigma_of_mem (Z := combinedNoise Y M) hk
  have hfun : combinedNoise Y M ⟨true, k⟩ = Y k := by
    ext ω; exact combinedNoise_true Y M k ω
  rwa [hfun] at hmem

private lemma measurable_M_blockSigma [MeasurableSpace E]
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {S : Set ((_ : Bool) × ℕ)} {k : ℕ}
    (hk : (⟨false, k⟩ : (_ : Bool) × ℕ) ∈ S) :
    Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M) S] (M k) := by
  have hup : Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M) S]
      (combinedNoise Y M ⟨false, k⟩) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Z := combinedNoise Y M) hk
  have hdown : @Measurable (noiseCoordType E false) ℕ
      (instMeasurableSpaceNoiseCoordType false) inferInstance ULift.down := fun _ _ ↦ trivial
  have hcomp := hdown.comp hup
  convert hcomp using 1
  ext ω
  change M k ω = ULift.down (combinedNoise Y M ⟨false, k⟩ ω)
  rw [combinedNoise_false]

private lemma selectorSigma_le_processSigma [MeasurableSpace E]
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (m : ℕ) :
    selectorSigma M m ≤ processSigma Y M m := by
  rw [selectorSigma_def]
  exact TauCeti.Probability.blockSigma_le_iff.mpr fun k hk ↦ measurable_M_processSigma Y M hk

private lemma measurable_ancestorAt_futureSigma [MeasurableSpace E]
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n v : ℕ) :
    Measurable[futureSigma Y M n] (ancestorAt M n v) := by
  let _ : MeasurableSpace Ω := futureSigma Y M n
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    by_cases hle : v ≤ max n 1
    · have hconst : ancestorAt M n v = fun _ ↦ v := by
        ext ω; exact ancestorAt_of_le_max M hle ω
      rw [hconst]; exact measurable_const
    · obtain ⟨k, rfl⟩ : ∃ k, v = k + 1 := ⟨v - 1, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hnk : n ≤ k := by omega
      have hMk : Measurable (M k) := measurable_M_blockSigma Y M (show n ≤ k from hnk)
      have hp_meas : Measurable (fun ω ↦ parentIdx k (M k ω)) :=
        (measurable_of_countable (parentIdx k)).comp hMk
      have hfun : ancestorAt M n (k + 1) =
          fun ω ↦ ∑ p ∈ Icc 1 k,
            if parentIdx k (M k ω) = p then ancestorAt M n p ω else 0 := by
        ext ω
        have hstep : ancestorAt M n (k + 1) ω =
            ancestorAt M n (parentIdx k (M k ω)) ω :=
          ancestorAt_succ_of_max_le M (by omega) ω
        rw [hstep, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ (h (parentIdx_mem_Icc hk1 (M k ω))).elim]
      rw [hfun]
      refine Finset.measurable_sum (Icc 1 k) fun p hp ↦ ?_
      exact Measurable.ite (hp_meas (measurableSet_singleton p))
        (ih p (Nat.lt_succ_of_le (mem_Icc.mp hp).2)) measurable_const

/-- The descendant indicator sequence starting at horizon $n$ is $\mathcal{F}_{\ge n}$-measurable.
-/
theorem measurable_descendantIndicator_futureSigma [MeasurableSpace E]
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n j : ℕ) :
    Measurable[futureSigma Y M n] (descendantIndicator M n j) := by
  let _ : MeasurableSpace Ω := futureSigma Y M n
  refine Measurable.of_eval fun t ↦ ?_
  have hfun : (fun ω ↦ descendantIndicator M n j ω t) =
      (fun a : ℕ ↦ decide (a = j)) ∘ ancestorAt M n (n + 1 + t) := by
    ext ω; exact descendantIndicator_apply M n j ω t
  rw [hfun]
  exact (measurable_of_countable (fun a : ℕ ↦ decide (a = j))).comp
    (measurable_ancestorAt_futureSigma Y M n (n + 1 + t))

private lemma measurable_subtreeDispBound_of_meas [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] {mΩ : MeasurableSpace Ω}
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) {k : ℕ}
    (hY_m : ∀ r, max n 1 ≤ r → r < k → Measurable[mΩ] (Y r))
    (hM_m : ∀ r, max n 1 ≤ r → r < k → Measurable[mΩ] (M r))
    (hanc_m : ∀ p r, p ≤ r → r < k → Measurable[mΩ] (ancestorAt M n p)) :
    Measurable[mΩ] (subtreeDispBound h Y M n k) := by
  let _ : MeasurableSpace Ω := mΩ
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ max n 1
    · have hzero : subtreeDispBound h Y M n k = 0 := by
        ext ω; conv_lhs => rw [subtreeDispBound]
        exact dite_eq_left_iff.mpr fun h ↦ (h hk).elim
      rw [hzero]; exact measurable_const
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hm1 : 1 ≤ m := by omega
      have hmax : max n 1 ≤ m := by omega
      have hp_meas : Measurable (fun ω ↦ parentIdx m (M m ω)) :=
        (measurable_of_countable (parentIdx m)).comp (hM_m m hmax (lt_add_one m))
      have hY_norm : Measurable (fun ω ↦ ‖Y m ω‖) :=
        measurable_norm.comp (hY_m m hmax (lt_add_one m))
      have hfun : subtreeDispBound h Y M n (m + 1) =
          fun ω ↦ ∑ p ∈ Icc 1 m,
            if parentIdx m (M m ω) = p then
              if ancestorAt M n p ω = n then
                subtreeDispBound h Y M n p ω + h p * ‖Y m ω‖
              else 0
            else 0 := by
        ext ω
        have hstep : subtreeDispBound h Y M n (m + 1) ω =
            if ancestorAt M n (parentIdx m (M m ω)) ω = n then
              subtreeDispBound h Y M n (parentIdx m (M m ω)) ω +
                h (parentIdx m (M m ω)) * ‖Y m ω‖
            else 0 := by
          conv_lhs => rw [subtreeDispBound]
          simp only [hk, ↓reduceDIte, Nat.add_sub_cancel]
        rw [hstep, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ (h (parentIdx_mem_Icc hm1 (M m ω))).elim]
      rw [hfun]
      refine Finset.measurable_sum (Icc 1 m) fun p hp ↦ ?_
      have hpm : p ≤ m := (mem_Icc.mp hp).2
      have hV_p := ih p (Nat.lt_succ_of_le hpm)
        (fun r hr1 hr2 ↦ hY_m r hr1 (hr2.trans_le (hpm.trans (Nat.le_succ m))))
        (fun r hr1 hr2 ↦ hM_m r hr1 (hr2.trans_le (hpm.trans (Nat.le_succ m))))
        (fun q r hqr hrp ↦ hanc_m q r hqr (hrp.trans_le (hpm.trans (Nat.le_succ m))))
      have hanc_p := hanc_m p m hpm (lt_add_one m)
      exact Measurable.ite (hp_meas (measurableSet_singleton p))
        (Measurable.ite (hanc_p (measurableSet_singleton n))
          (hV_p.add (measurable_const.mul hY_norm)) measurable_const)
        measurable_const

private lemma measurable_subtreeDispBound_futureSigma
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n k : ℕ) :
    Measurable[futureSigma Y M n] (subtreeDispBound h Y M n k) :=
  measurable_subtreeDispBound_of_meas h Y M n
    (fun r hr _ ↦ measurable_Y_blockSigma Y M (show n ≤ r from (le_max_left n 1).trans hr))
    (fun r hr _ ↦ measurable_M_blockSigma Y M (show n ≤ r from (le_max_left n 1).trans hr))
    (fun p _ _ _ ↦ measurable_ancestorAt_futureSigma Y M n p)

private lemma measurable_subtreeDispBound_processSigma
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n : ℕ) {k m : ℕ} (hkm : k ≤ m) :
    Measurable[processSigma Y M m] (subtreeDispBound h Y M n k) :=
  measurable_subtreeDispBound_of_meas h Y M n
    (fun _ _ hrk ↦ measurable_Y_processSigma Y M (hrk.trans_le hkm))
    (fun _ _ hrk ↦ measurable_M_processSigma Y M (hrk.trans_le hkm))
    (fun _ _ hpr hrk ↦
      (measurable_ancestorAt_selectorSigma M n (hpr.trans (hrk.trans_le hkm).le)).mono
        (selectorSigma_le_processSigma Y M m) le_rfl)

end SubtreeDispBound

/-! ## Section 2: Exact Expectation of $\tilde{V}_n(k)$ and the Sample Average $W_{n,m}$ -/

section SubtreeDispExpectation

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private lemma measureReal_ancestorAt_eq_of_le
    {M : ℕ → Ω → ℕ} {n p : ℕ} (hpn : p ≤ n) :
    P.real {ω : Ω | ancestorAt M n p ω = n} = if p = n then 1 else 0 := by
  have heq : {ω : Ω | ancestorAt M n p ω = n} = if p = n then Set.univ else ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, ancestorAt_of_le M hpn ω]
    split_ifs with h <;> simp [h]
  rw [heq]
  split_ifs <;> simp [probReal_univ]

private lemma measureReal_ancestorAt_eq_inv
    {M : ℕ → Ω → ℕ} (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n p : ℕ} (hn : 1 ≤ n) (hnp : n + 1 ≤ p) :
    P.real {ω : Ω | ancestorAt M n p ω = n} = (n : ℝ)⁻¹ := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    obtain ⟨m, rfl⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have hnm : n ≤ m := by omega
    have hm1 : 1 ≤ m := hn.trans hnm
    set E_q : ℕ → Set Ω := fun q ↦ {ω : Ω | ancestorAt M n q ω = n}
    set F_q : ℕ → Set Ω := fun q ↦ {ω : Ω | parentIdx m (M m ω) = q}
    have hE_sigma : ∀ q ∈ Icc 1 m, MeasurableSet[selectorSigma M m] (E_q q) := fun q hq ↦
      (measurable_ancestorAt_selectorSigma M n (mem_Icc.mp hq).2) (measurableSet_singleton n)
    have hE_meas : ∀ q ∈ Icc 1 m, MeasurableSet (E_q q) := fun q hq ↦
      selectorSigma_le hM_meas m _ (hE_sigma q hq)
    have hF_comap : ∀ q, MeasurableSet[MeasurableSpace.comap (M m) inferInstance] (F_q q) :=
      fun q ↦ ⟨parentIdx m ⁻¹' {q}, trivial, rfl⟩
    have hF_meas : ∀ q, MeasurableSet (F_q q) := fun q ↦
      (hM_meas m).comap_le _ (hF_comap q)
    have hsplit : {ω : Ω | ancestorAt M n (m + 1) ω = n} =
        ⋃ q ∈ Icc 1 m, (E_q q ∩ F_q q) := by
      ext ω
      simp only [E_q, F_q, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      rw [ancestorAt_succ_of_le M hn hnm ω]
      exact ⟨fun hanc ↦ ⟨parentIdx m (M m ω), parentIdx_mem_Icc hm1 (M m ω), hanc, rfl⟩,
        fun ⟨_, _, hanc, h⟩ ↦ h ▸ hanc⟩
    have hdisj : Set.PairwiseDisjoint (Icc 1 m : Set ℕ) (fun q ↦ E_q q ∩ F_q q) := by
      intro q₁ _ q₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨_, h1⟩ ⟨_, h2⟩
      exact hne (h1.symm.trans h2)
    rw [hsplit, measureReal_biUnion_finset hdisj fun q hq ↦ (hE_meas q hq).inter (hF_meas q)]
    have hind := indep_M_selectorSigma hM_meas hM_indep m
    have hterm : ∀ q ∈ Icc 1 m, P.real (E_q q ∩ F_q q) = P.real (E_q q) * (m : ℝ)⁻¹ := by
      intro q hq
      have hmul : P (E_q q ∩ F_q q) = P (E_q q) * P (F_q q) := by
        rw [Set.inter_comm,
          (hind.indepSet_of_measurableSet (hF_comap q) (hE_sigma q hq)).measure_inter_eq_mul,
          mul_comm]
      rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        measureReal_parentIdx_eq hq (hM_law m hm1)]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hsum_E : ∑ q ∈ Icc 1 m, P.real (E_q q) = (m : ℝ) * (n : ℝ)⁻¹ := by
      have hvals : ∀ q ∈ Icc 1 m,
          P.real (E_q q) = if q = n then (1 : ℝ) else if n + 1 ≤ q then (n : ℝ)⁻¹ else 0 := by
        intro q hq
        have hqm : q ≤ m := (mem_Icc.mp hq).2
        by_cases hqn : q ≤ n
        · rw [measureReal_ancestorAt_eq_of_le hqn]
          split_ifs with h1 h2
          · rfl
          · omega
          · rfl
        · have hnq : n + 1 ≤ q := by omega
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ (h hnq).elim]
          exact ih q (Nat.lt_succ_of_le hqm) hnq
      rw [Finset.sum_congr rfl hvals]
      have hsplit_Icc : Icc 1 m = insert n (Icc 1 (n - 1) ∪ Icc (n + 1) m) := by
        ext q; simp only [mem_Icc, mem_insert, mem_union]; omega
      have hdisj_LR : Disjoint (Icc 1 (n - 1)) (Icc (n + 1) m) := by
        rw [Finset.disjoint_left]; intro q h1 h2; simp only [mem_Icc] at h1 h2; omega
      have hn_notMem : n ∉ Icc 1 (n - 1) ∪ Icc (n + 1) m := by
        simp only [mem_union, mem_Icc]; omega
      rw [hsplit_Icc, Finset.sum_insert hn_notMem,
        ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Finset.sum_union hdisj_LR]
      have hlow : ∑ q ∈ Icc 1 (n - 1),
          (if q = n then (1 : ℝ) else if n + 1 ≤ q then (n : ℝ)⁻¹ else 0) = 0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hql : q ≤ n - 1 := (mem_Icc.mp hq).2
        rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      have hhigh : ∑ q ∈ Icc (n + 1) m,
          (if q = n then (1 : ℝ) else if n + 1 ≤ q then (n : ℝ)⁻¹ else 0) =
          ((m - n : ℕ) : ℝ) * (n : ℝ)⁻¹ := by
        have hcongr : ∀ q ∈ Icc (n + 1) m,
            (if q = n then (1 : ℝ) else if n + 1 ≤ q then (n : ℝ)⁻¹ else 0) = (n : ℝ)⁻¹ := by
          intro q hq
          have hq1 := (mem_Icc.mp hq).1
          rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ (h hq1).elim]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
        congr 1
        exact_mod_cast (by omega : m + 1 - (n + 1) = m - n)
      rw [hlow, zero_add, hhigh]
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmn_cast : (n : ℝ) + ((m - n : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast (by omega : n + (m - n) = m)
      field_simp [hn_ne]
      exact hmn_cast
    rw [hsum_E]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hm_ne]

omit [IsProbabilityMeasure P] in
private lemma integrable_subtreeDispBound
    [NormedAddCommGroup E] [MeasurableSpace E]
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hM_meas : ∀ k, Measurable (M k))
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K) {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    Integrable (subtreeDispBound h Y M n k) P := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases hk : k ≤ n
    · have hzero : subtreeDispBound h Y M n k = 0 := by
        ext ω; exact subtreeDispBound_of_le h Y M hk ω
      rw [hzero]
      exact integrable_zero _ _ _
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      have hnm : n ≤ m := by omega
      have hm1 : 1 ≤ m := hn.trans hnm
      have hfun : subtreeDispBound h Y M n (m + 1) =
          fun ω ↦ ∑ p ∈ Icc 1 m,
            {ω' : Ω | parentIdx m (M m ω') = p}.indicator
              (fun ω' ↦ {ω'' : Ω | ancestorAt M n p ω'' = n}.indicator
                (fun ω'' ↦ subtreeDispBound h Y M n p ω'' + h p * ‖Y m ω''‖) ω') ω := by
        ext ω
        rw [subtreeDispBound_succ h Y M hn hnm ω]
        have hmem := parentIdx_mem_Icc hm1 (M m ω)
        rw [Finset.sum_eq_single (parentIdx m (M m ω))]
        · simp only [Set.indicator_apply, Set.mem_ofPred_eq, ↓reduceIte]
        · intro p _ hpne
          simp only [Set.indicator_apply, Set.mem_ofPred_eq]
          exact ite_eq_right_iff.mpr fun heq ↦ (hpne heq.symm).elim
        · intro hnot; exact (hnot hmem).elim
      rw [hfun]
      refine integrable_finsetSum (Icc 1 m) fun p hp ↦ ?_
      have hpm : p ≤ m := (mem_Icc.mp hp).2
      have hF : MeasurableSet {ω' : Ω | parentIdx m (M m ω') = p} :=
        ((measurable_of_countable (parentIdx m)).comp (hM_meas m)) (measurableSet_singleton p)
      have hA : MeasurableSet {ω' : Ω | ancestorAt M n p ω' = n} :=
        ((measurable_ancestorAt_selectorSigma M n le_rfl).mono
          (selectorSigma_le hM_meas p) le_rfl) (measurableSet_singleton n)
      have hW : Integrable (fun ω' ↦ h p * ‖Y m ω'‖) P :=
        (integrable_norm_of_hasLaw (hY_law m hm1) hK_int).const_mul (h p)
      exact (((ih p (Nat.lt_succ_of_le hpm)).add hW).indicator hA).indicator hF

private lemma integral_subtreeDispBound_succ
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {K : Measure E}
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    ∫ ω, subtreeDispBound h Y M n (k + 1) ω ∂P =
      (k : ℝ)⁻¹ * ∑ p ∈ Icc 1 k, ∫ ω, subtreeDispBound h Y M n p ω ∂P +
        (k : ℝ)⁻¹ * (∫ y : E, ‖y‖ ∂K) *
          (h n + (n : ℝ)⁻¹ * ∑ p ∈ Icc (n + 1) k, h p) := by
  have hk1 : 1 ≤ k := hn.trans hnk
  set I : ℕ → Ω → ℝ := fun p ↦ {ω : Ω | parentIdx k (M k ω) = p}.indicator (fun _ ↦ (1 : ℝ))
  set J : ℕ → Ω → ℝ := fun p ↦ {ω : Ω | ancestorAt M n p ω = n}.indicator (fun _ ↦ (1 : ℝ))
  have hF_comap : ∀ p, MeasurableSet[MeasurableSpace.comap (M k) inferInstance]
      {ω : Ω | parentIdx k (M k ω) = p} := fun p ↦ ⟨parentIdx k ⁻¹' {p}, trivial, rfl⟩
  have hF_meas : ∀ p, MeasurableSet {ω : Ω | parentIdx k (M k ω) = p} := fun p ↦
    (hM_meas k).comap_le _ (hF_comap p)
  have hI_meas_Mk : ∀ p, Measurable[MeasurableSpace.comap (M k) inferInstance] (I p) := fun p ↦
    measurable_const.indicator (hF_comap p)
  have hI_meas_blk : ∀ p,
      Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M) {⟨false, k⟩}] (I p) := by
    intro p
    refine (hI_meas_Mk p).mono ?_ le_rfl
    exact (measurable_M_blockSigma Y M (Set.mem_singleton (⟨false, k⟩ : (_ : Bool) × ℕ))).comap_le
  have hfun : subtreeDispBound h Y M n (k + 1) =
      fun ω ↦ ∑ p ∈ Icc 1 k,
        (subtreeDispBound h Y M n p ω * I p ω + (h p * ‖Y k ω‖) * (I p ω * J p ω)) := by
    ext ω
    rw [subtreeDispBound_succ h Y M hn hnk ω]
    have hmem := parentIdx_mem_Icc hk1 (M k ω)
    rw [Finset.sum_eq_single (parentIdx k (M k ω))]
    · have hI1 : I (parentIdx k (M k ω)) ω = 1 := Set.indicator_of_mem rfl _
      rw [hI1, mul_one, one_mul]
      by_cases hanc : ancestorAt M n (parentIdx k (M k ω)) ω = n
      · have hJ1 : J (parentIdx k (M k ω)) ω = 1 := Set.indicator_of_mem hanc _
        rw [ite_eq_left_iff.mpr fun h ↦ (h hanc).elim, hJ1, mul_one]
      · have hJ0 : J (parentIdx k (M k ω)) ω = 0 := Set.indicator_of_notMem hanc _
        rw [ite_eq_right_iff.mpr fun h ↦ (hanc h).elim, hJ0, mul_zero, add_zero,
          subtreeDispBound_eq_zero_of_ancestorAt_ne h Y M hn ω hanc]
    · intro p _ hpne
      have hI0 : I p ω = 0 :=
        Set.indicator_of_notMem (fun (heq : parentIdx k (M k ω) = p) ↦ hpne heq.symm) _
      simp [hI0]
    · intro hnot; exact (hnot hmem).elim
  have hint1 : ∀ p ∈ Icc 1 k, Integrable (fun ω ↦ subtreeDispBound h Y M n p ω * I p ω) P := by
    intro p _
    have heq : (fun ω ↦ subtreeDispBound h Y M n p ω * I p ω) =
        {ω : Ω | parentIdx k (M k ω) = p}.indicator (subtreeDispBound h Y M n p) := by
      ext ω; by_cases hω : parentIdx k (M k ω) = p <;> simp [I, hω]
    rw [heq]
    exact (integrable_subtreeDispBound h hM_meas hY_law hK_int hn p).indicator (hF_meas p)
  have hint2 : ∀ p ∈ Icc 1 k, Integrable (fun ω ↦ (h p * ‖Y k ω‖) * (I p ω * J p ω)) P := by
    intro p _
    have hA_meas : MeasurableSet {ω : Ω | ancestorAt M n p ω = n} :=
      ((measurable_ancestorAt_selectorSigma M n le_rfl).mono
        (selectorSigma_le hM_meas p) le_rfl) (measurableSet_singleton n)
    have heq : (fun ω ↦ (h p * ‖Y k ω‖) * (I p ω * J p ω)) =
        ({ω : Ω | parentIdx k (M k ω) = p} ∩ {ω : Ω | ancestorAt M n p ω = n}).indicator
          (fun ω ↦ h p * ‖Y k ω‖) := by
      ext ω
      by_cases h1 : parentIdx k (M k ω) = p <;>
        by_cases h2 : ancestorAt M n p ω = n <;> simp [I, J, h1, h2]
    rw [heq]
    exact ((integrable_norm_of_hasLaw (hY_law k hk1) hK_int).const_mul (h p)).indicator
      ((hF_meas p).inter hA_meas)
  have hsum_int : ∀ p ∈ Icc 1 k,
      Integrable (fun ω ↦ subtreeDispBound h Y M n p ω * I p ω +
        (h p * ‖Y k ω‖) * (I p ω * J p ω)) P := fun p hp ↦ (hint1 p hp).add (hint2 p hp)
  rw [hfun, integral_finsetSum (Icc 1 k) hsum_int]
  have hterm : ∀ p ∈ Icc 1 k,
      ∫ ω, (subtreeDispBound h Y M n p ω * I p ω +
          (h p * ‖Y k ω‖) * (I p ω * J p ω)) ∂P =
        (k : ℝ)⁻¹ * ∫ ω, subtreeDispBound h Y M n p ω ∂P +
          (k : ℝ)⁻¹ * (∫ y : E, ‖y‖ ∂K) * (h p * P.real {ω : Ω | ancestorAt M n p ω = n}) := by
    intro p hp
    have hpk : p ≤ k := (mem_Icc.mp hp).2
    rw [integral_add (hint1 p hp) (hint2 p hp)]
    have hV_proc : Measurable[processSigma Y M k] (subtreeDispBound h Y M n p) :=
      measurable_subtreeDispBound_processSigma h Y M n hpk
    have hind_Mk_proc : IndepFun (subtreeDispBound h Y M n p) (I p) P := by
      have hind := indep_M_processSigma hY_meas hM_meas hY_indep hM_indep hYM_indep k
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hind.symm hV_proc.comap_le (hI_meas_Mk p).comap_le
    have h_e1 : ∫ ω, subtreeDispBound h Y M n p ω * I p ω ∂P =
        (k : ℝ)⁻¹ * ∫ ω, subtreeDispBound h Y M n p ω ∂P := by
      rw [hind_Mk_proc.integral_fun_mul_eq_mul_integral
        (hV_proc.mono (processSigma_le hY_meas hM_meas k) le_rfl).aestronglyMeasurable
        ((hI_meas_Mk p).mono (hM_meas k).comap_le le_rfl).aestronglyMeasurable,
        integral_indicator_parentIdx_eq (hM_meas k) hp (hM_law k hk1), mul_comm]
    have hJ_proc : Measurable[processSigma Y M k] (J p) := by
      have hA_sel : MeasurableSet[selectorSigma M k] {ω : Ω | ancestorAt M n p ω = n} :=
        (measurable_ancestorAt_selectorSigma M n hpk) (measurableSet_singleton n)
      exact measurable_const.indicator ((selectorSigma_le_processSigma Y M k) _ hA_sel)
    have hind_IJ : IndepFun (I p) (J p) P := by
      have hind := indep_M_processSigma hY_meas hM_meas hY_indep hM_indep hYM_indep k
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hind (hI_meas_Mk p).comap_le hJ_proc.comap_le
    have hY_blk :
        Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M) {⟨true, k⟩}]
          (fun ω ↦ h p * ‖Y k ω‖) :=
      measurable_const.mul (measurable_norm.comp
        (measurable_Y_blockSigma Y M (Set.mem_singleton (⟨true, k⟩ : (_ : Bool) × ℕ))))
    have hS_union : MeasurableSpace.comap (fun ω ↦ I p ω * J p ω) inferInstance ≤
        TauCeti.Probability.blockSigma (combinedNoise Y M)
          ({⟨false, k⟩} ∪ {q : (_ : Bool) × ℕ | q.2 < k}) := by
      have hI_u :
          Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M)
            ({⟨false, k⟩} ∪ {q : (_ : Bool) × ℕ | q.2 < k})] (I p) :=
        (hI_meas_blk p).mono (TauCeti.Probability.blockSigma_mono Set.subset_union_left) le_rfl
      have hJ_u :
          Measurable[TauCeti.Probability.blockSigma (combinedNoise Y M)
            ({⟨false, k⟩} ∪ {q : (_ : Bool) × ℕ | q.2 < k})] (J p) := by
        have hproc_eq : processSigma Y M k =
            TauCeti.Probability.blockSigma (combinedNoise Y M) {q : (_ : Bool) × ℕ | q.2 < k} :=
          processSigma_def Y M k
        rw [hproc_eq] at hJ_proc
        exact hJ_proc.mono (TauCeti.Probability.blockSigma_mono Set.subset_union_right) le_rfl
      exact (hI_u.mul hJ_u).comap_le
    have hind_Y_IJ : IndepFun (fun ω ↦ h p * ‖Y k ω‖) (fun ω ↦ I p ω * J p ω) P := by
      have hdisj : Disjoint ({⟨true, k⟩} : Set ((_ : Bool) × ℕ))
          ({⟨false, k⟩} ∪ {q : (_ : Bool) × ℕ | q.2 < k}) := by
        rw [Set.disjoint_singleton_left]
        rintro (h1 | h2)
        · cases h1
        · exact lt_irrefl k h2
      have hind := indep_blockSigma_combinedNoise hY_meas hM_meas hY_indep hM_indep hYM_indep hdisj
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le hind hY_blk.comap_le hS_union
    have hA_meas : MeasurableSet {ω : Ω | ancestorAt M n p ω = n} :=
      ((measurable_ancestorAt_selectorSigma M n hpk).mono
        (selectorSigma_le_processSigma Y M k) le_rfl |>.mono
        (processSigma_le hY_meas hM_meas k) le_rfl) (measurableSet_singleton n)
    have hI_meas : Measurable (I p) := (hI_meas_Mk p).mono (hM_meas k).comap_le le_rfl
    have hJ_meas : Measurable (J p) := hJ_proc.mono (processSigma_le hY_meas hM_meas k) le_rfl
    have hY_int : Integrable (fun ω ↦ h p * ‖Y k ω‖) P :=
      (integrable_norm_of_hasLaw (hY_law k hk1) hK_int).const_mul (h p)
    have hIJ_int : Integrable (fun ω ↦ I p ω * J p ω) P := by
      refine Integrable.of_bound (hI_meas.mul hJ_meas).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ ?_)
      by_cases h1 : parentIdx k (M k ω) = p <;>
        by_cases h2 : ancestorAt M n p ω = n <;> simp [I, J, h1, h2]
    have h_e2 : ∫ ω, (h p * ‖Y k ω‖) * (I p ω * J p ω) ∂P =
        (k : ℝ)⁻¹ * (∫ y : E, ‖y‖ ∂K) * (h p * P.real {ω : Ω | ancestorAt M n p ω = n}) := by
      rw [hind_Y_IJ.integral_fun_mul_eq_mul_integral hY_int.aestronglyMeasurable
          hIJ_int.aestronglyMeasurable,
        hind_IJ.integral_fun_mul_eq_mul_integral hI_meas.aestronglyMeasurable
          hJ_meas.aestronglyMeasurable,
        integral_const_mul, integral_norm_of_hasLaw (hY_law k hk1),
        integral_indicator_parentIdx_eq (hM_meas k) hp (hM_law k hk1),
        integral_indicator_const (1 : ℝ) hA_meas, smul_eq_mul, mul_one]
      ring
    rw [h_e1, h_e2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  have hvals : ∀ p ∈ Icc 1 k,
      h p * P.real {ω : Ω | ancestorAt M n p ω = n} =
        if p = n then h n else if n + 1 ≤ p then h p * (n : ℝ)⁻¹ else 0 := by
    intro p _
    by_cases hpn : p ≤ n
    · rw [measureReal_ancestorAt_eq_of_le hpn]
      split_ifs with h1 h2
      · subst h1; ring
      · omega
      · ring
    · have hnp : n + 1 ≤ p := by omega
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ (h hnp).elim,
        measureReal_ancestorAt_eq_inv hM_meas hM_indep hM_law hn hnp]
  rw [Finset.sum_congr rfl hvals]
  have hsplit_Icc : Icc 1 k = insert n (Icc 1 (n - 1) ∪ Icc (n + 1) k) := by
    ext p; simp only [mem_Icc, mem_insert, mem_union]; omega
  have hdisj_LR : Disjoint (Icc 1 (n - 1)) (Icc (n + 1) k) := by
    rw [Finset.disjoint_left]; intro p h1 h2; simp only [mem_Icc] at h1 h2; omega
  have hn_notMem : n ∉ Icc 1 (n - 1) ∪ Icc (n + 1) k := by
    simp only [mem_union, mem_Icc]; omega
  rw [hsplit_Icc, Finset.sum_insert hn_notMem, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    Finset.sum_union hdisj_LR]
  have hlow : ∑ p ∈ Icc 1 (n - 1),
      (if p = n then h n else if n + 1 ≤ p then h p * (n : ℝ)⁻¹ else 0) = 0 := by
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have hpl : p ≤ n - 1 := (mem_Icc.mp hp).2
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have hhigh : ∑ p ∈ Icc (n + 1) k,
      (if p = n then h n else if n + 1 ≤ p then h p * (n : ℝ)⁻¹ else 0) =
      (n : ℝ)⁻¹ * ∑ p ∈ Icc (n + 1) k, h p := by
    have hcongr : ∀ p ∈ Icc (n + 1) k,
        (if p = n then h n else if n + 1 ≤ p then h p * (n : ℝ)⁻¹ else 0) =
        (n : ℝ)⁻¹ * h p := by
      intro p hp
      have hp1 := (mem_Icc.mp hp).1
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr fun h ↦ (h hp1).elim, mul_comm]
    rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum]
  rw [hlow, zero_add, hhigh]

/-- Sample average $W_{n,m}(\omega) = \frac{1}{m} \sum_{i=1}^m \tilde{V}_n(i)(\omega)$. -/
noncomputable def subtreeDispAvg [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n m : ℕ) (ω : Ω) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i ∈ Icc 1 m, subtreeDispBound h Y M n i ω

omit mΩ in
/-- Definitional expansion of the sample average `subtreeDispAvg`. -/
theorem subtreeDispAvg_def [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n m : ℕ) (ω : Ω) :
    subtreeDispAvg h Y M n m ω =
      (m : ℝ)⁻¹ * ∑ i ∈ Icc 1 m, subtreeDispBound h Y M n i ω := by
  rfl

omit mΩ in
/-- The sample average $W_{n,m}$ is nonnegative whenever $h_k \ge 0$ for all $k \ge 1$. -/
theorem subtreeDispAvg_nonneg [SeminormedAddCommGroup E]
    {h : ℕ → ℝ} (hh : ∀ k, 1 ≤ k → 0 ≤ h k)
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) (ω : Ω) :
    0 ≤ subtreeDispAvg h Y M n m ω :=
  mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ subtreeDispBound_nonneg hh Y M hn i ω)

omit mΩ in
private lemma subtreeDispAvg_of_le [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {n m : ℕ} (hmn : m ≤ n) (ω : Ω) :
    subtreeDispAvg h Y M n m ω = 0 := by
  rw [subtreeDispAvg]
  have hsum : ∑ i ∈ Icc 1 m, subtreeDispBound h Y M n i ω = 0 :=
    Finset.sum_eq_zero fun i hi ↦
      subtreeDispBound_of_le h Y M ((mem_Icc.mp hi).2.trans hmn) ω
  rw [hsum, mul_zero]

omit mΩ in
private lemma subtreeDispAvg_succ [Norm E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (ω : Ω) :
    subtreeDispAvg h Y M n (m + 1) ω =
      ((m : ℝ) / ((m : ℝ) + 1)) * subtreeDispAvg h Y M n m ω +
        ((m : ℝ) + 1)⁻¹ * subtreeDispBound h Y M n (m + 1) ω := by
  have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have hnotmem : m + 1 ∉ Icc 1 m := by simp
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm1_ne : (m : ℝ) + 1 ≠ 0 := by positivity
  simp only [subtreeDispAvg, Nat.cast_add, Nat.cast_one]
  rw [hIcc, sum_insert hnotmem]
  set S : ℝ := ∑ i ∈ Icc 1 m, subtreeDispBound h Y M n i ω
  field_simp [hm_ne, hm1_ne]
  ring

omit mΩ in
/-- The sample average $W_{n,m}$ is measurable with respect to $\mathcal{F}_{\ge n}$. -/
theorem measurable_subtreeDispAvg_futureSigma
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ) (n m : ℕ) :
    Measurable[futureSigma Y M n] (subtreeDispAvg h Y M n m) := by
  let _ : MeasurableSpace Ω := futureSigma Y M n
  exact measurable_const.mul
    (Finset.measurable_sum (Icc 1 m) fun i _ ↦
      measurable_subtreeDispBound_futureSigma h Y M n i)

omit [IsProbabilityMeasure P] in
/-- The sample average $W_{n,m}$ is integrable when $K$ has finite first moment. -/
theorem integrable_subtreeDispAvg
    [NormedAddCommGroup E] [MeasurableSpace E]
    {K : Measure E} (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hM_meas : ∀ k, Measurable (M k))
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    Integrable (subtreeDispAvg h Y M n m) P := by
  unfold subtreeDispAvg
  exact (integrable_finsetSum (Icc 1 m) fun i _ ↦
    integrable_subtreeDispBound h hM_meas hY_law hK_int hn i).const_mul _

/-- Deterministic tail bound $\eta_n = \mathbb{E}[\|Y_1\|] \left(h_n +
\sum_{p = n + 1}^\infty \frac{h_p}{p}\right)$, governing $n \cdot \mathbb{E}[W_{n,m}]$. -/
noncomputable def tailBandwidthBound
    [Norm E] [MeasurableSpace E] (K : Measure E) (h : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∫ y : E, ‖y‖ ∂K) * (h n + ∑' k : ℕ, h (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ))

/-- The deterministic tail bandwidth bound $\eta_n$ converges to $0$ as $n \to \infty$. -/
theorem tendsto_tailBandwidthBound_zero
    [NormedAddCommGroup E] [MeasurableSpace E]
    (K : Measure E) {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ)) :
    Tendsto (tailBandwidthBound K h) atTop (𝓝 0) := by
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    tendsto_bandwidth_zero hδ (abs_bandwidth_le_of_nonneg_of_le hh_nonneg hh_le)
  have hh_sum : Summable (fun n : ℕ ↦ h n / (n : ℝ)) :=
    summable_div_nat_of_le_mul_rpow_neg hδ hh_nonneg hh_le
  have htail_zero :
      Tendsto (fun n : ℕ ↦ ∑' k : ℕ, h (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ))
        atTop (𝓝 0) :=
    (tendsto_tsum_nat_add_zero hh_sum).comp (tendsto_add_atTop_nat 1)
  have hcomb :
      Tendsto (fun n : ℕ ↦
        (∫ y : E, ‖y‖ ∂K) * (h n + ∑' k : ℕ, h (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ)))
        atTop (𝓝 ((∫ y : E, ‖y‖ ∂K) * (0 + 0))) :=
    tendsto_const_nhds.mul (hh_zero.add htail_zero)
  rw [add_zero, mul_zero] at hcomb
  exact hcomb

private lemma sum_Ico_inv_mul_succ_le {a : ℕ} (ha : 1 ≤ a) (b : ℕ) :
    ∑ k ∈ Ico a b, ((k : ℝ) * ((k : ℝ) + 1))⁻¹ ≤ (a : ℝ)⁻¹ := by
  by_cases hab : a ≤ b
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    have hid : ∀ d : ℕ,
        ∑ k ∈ Ico a (a + d), ((k : ℝ) * ((k : ℝ) + 1))⁻¹ =
          (a : ℝ)⁻¹ - ((a + d : ℕ) : ℝ)⁻¹ := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have hle : a ≤ a + d := Nat.le_add_right a d
        rw [Nat.add_succ, Finset.sum_Ico_succ_top hle, ih]
        have ha1 : ((a + d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have ha2 : ((a + d : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        change (a : ℝ)⁻¹ - ((a + d : ℕ) : ℝ)⁻¹ + (((a + d : ℕ) : ℝ) *
          (((a + d : ℕ) : ℝ) + 1))⁻¹ = (a : ℝ)⁻¹ - (((a + d + 1 : ℕ) : ℝ))⁻¹
        have hcast : ((a + d + 1 : ℕ) : ℝ) = ((a + d : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [ha1, ha2]
        ring
    rw [hid d]
    exact sub_le_self _ (by positivity)
  · have hemp : Ico a b = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, sum_empty]
    positivity

/-- Uniform expectation bound $\mathbb{E}[W_{n,m}] \le \eta_n / n$ for every horizon $n \ge 1$
and sample size $m \in \mathbb{N}$. -/
theorem integral_subtreeDispAvg_le
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {K : Measure E}
    {h : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k)) (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P) (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∫ ω, subtreeDispAvg h Y M n m ω ∂P ≤ tailBandwidthBound K h n / (n : ℝ) := by
  have hh_sum : Summable (fun k : ℕ ↦ h k / (k : ℝ)) :=
    summable_div_nat_of_le_mul_rpow_neg hδ hh_nonneg hh_le
  have htail_nonneg : 0 ≤ tailBandwidthBound K h n / (n : ℝ) := by
    refine div_nonneg (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) ?_) (Nat.cast_nonneg n)
    refine add_nonneg (hh_nonneg n hn) (tsum_nonneg fun k ↦ ?_)
    exact div_nonneg (hh_nonneg (k + (n + 1)) (by omega)) (Nat.cast_nonneg _)
  by_cases hnm : m ≤ n
  · have hzero : subtreeDispAvg h Y M n m = fun _ ↦ 0 := by
      ext ω; exact subtreeDispAvg_of_le h Y M hnm ω
    rw [hzero, integral_zero]
    exact htail_nonneg
  · have hstep : ∀ k : ℕ, n ≤ k →
        ∫ ω, subtreeDispAvg h Y M n (k + 1) ω ∂P =
          ∫ ω, subtreeDispAvg h Y M n k ω ∂P +
            (∫ y : E, ‖y‖ ∂K) * (((k : ℝ) * ((k : ℝ) + 1))⁻¹ *
              (h n + (n : ℝ)⁻¹ * ∑ p ∈ Icc (n + 1) k, h p)) := by
      intro k hnk
      have hk1 : 1 ≤ k := hn.trans hnk
      have hsucc : subtreeDispAvg h Y M n (k + 1) =
          fun ω ↦ ((k : ℝ) / ((k : ℝ) + 1)) * subtreeDispAvg h Y M n k ω +
            ((k : ℝ) + 1)⁻¹ * subtreeDispBound h Y M n (k + 1) ω := by
        ext ω; exact subtreeDispAvg_succ h Y M hk1 n ω
      have hJ_int := integrable_subtreeDispAvg h hM_meas hY_law hK_int hn k
      have hV_int := integrable_subtreeDispBound h hM_meas hY_law hK_int hn (k + 1)
      rw [hsucc, integral_add (hJ_int.const_mul _) (hV_int.const_mul _),
        integral_const_mul, integral_const_mul,
        integral_subtreeDispBound_succ h hY_meas hM_meas hY_indep hM_indep hYM_indep
          hY_law hM_law hK_int hn hnk]
      have hW_eq : ∫ ω, subtreeDispAvg h Y M n k ω ∂P =
          (k : ℝ)⁻¹ * ∑ p ∈ Icc 1 k, ∫ ω, subtreeDispBound h Y M n p ω ∂P := by
        have havg : subtreeDispAvg h Y M n k =
            fun ω ↦ (k : ℝ)⁻¹ * ∑ p ∈ Icc 1 k, subtreeDispBound h Y M n p ω := rfl
        rw [havg, integral_const_mul, integral_finsetSum (Icc 1 k)
          (fun p _ ↦ integrable_subtreeDispBound h hM_meas hY_law hK_int hn p)]
      rw [← hW_eq]
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk_ne, hk1_ne]
      ring
    have hexact : ∀ d : ℕ,
        ∫ ω, subtreeDispAvg h Y M n (n + d) ω ∂P =
          (∫ y : E, ‖y‖ ∂K) * ∑ k ∈ Ico n (n + d),
            ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * (h n + (n : ℝ)⁻¹ * ∑ p ∈ Icc (n + 1) k, h p) := by
      intro d
      induction d with
      | zero =>
        have hzero : subtreeDispAvg h Y M n (n + 0) = fun _ ↦ 0 := by
          ext ω; exact subtreeDispAvg_of_le h Y M (by omega) ω
        rw [hzero, integral_zero, Nat.add_zero, Finset.Ico_self, sum_empty, mul_zero]
      | succ d ih =>
        rw [Nat.add_succ, hstep (n + d) (Nat.le_add_right n d), ih,
          Finset.sum_Ico_succ_top (Nat.le_add_right n d), mul_add]
        ring
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ m)
    rw [hexact d]
    set S_sum : ℝ := ∑ k ∈ Ico n (n + d),
      ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * (h n + (n : ℝ)⁻¹ * ∑ p ∈ Icc (n + 1) k, h p)
    have hS_le : S_sum ≤
        (n : ℝ)⁻¹ * (h n + ∑' k : ℕ, h (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ)) := by
      have hsplit : S_sum =
          h n * ∑ k ∈ Ico n (n + d), ((k : ℝ) * ((k : ℝ) + 1))⁻¹ +
            (n : ℝ)⁻¹ * ∑ k ∈ Ico n (n + d),
              ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * ∑ p ∈ Icc (n + 1) k, h p := by
        dsimp [S_sum]
        have hterm : ∀ k ∈ Ico n (n + d),
            ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * (h n + (n : ℝ)⁻¹ * ∑ p ∈ Icc (n + 1) k, h p) =
            ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * h n +
              (n : ℝ)⁻¹ * (((k : ℝ) * ((k : ℝ) + 1))⁻¹ * ∑ p ∈ Icc (n + 1) k, h p) :=
          fun k _ ↦ by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
          ← Finset.mul_sum, mul_comm (h n)]
      have h1 : h n * ∑ k ∈ Ico n (n + d), ((k : ℝ) * ((k : ℝ) + 1))⁻¹ ≤ h n * (n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_left (sum_Ico_inv_mul_succ_le hn (n + d)) (hh_nonneg n hn)
      have hswap :
          ∑ k ∈ Ico n (n + d), ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * ∑ p ∈ Icc (n + 1) k, h p =
          ∑ p ∈ Ico (n + 1) (n + d), h p * ∑ k ∈ Ico p (n + d),
            ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
        have hrow : ∀ k ∈ Ico n (n + d),
            ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * ∑ p ∈ Icc (n + 1) k, h p =
            ∑ p ∈ Ico (n + 1) (n + d),
              if p ≤ k then ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * h p else 0 := by
          intro k hk
          have hkm := (mem_Ico.mp hk).2
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
          ext p; simp only [mem_Icc, mem_filter, mem_Ico]; omega
        rw [Finset.sum_congr rfl hrow, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hnp1 : n + 1 ≤ p := (mem_Ico.mp hp).1
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun k _ ↦ mul_comm _ _)
        ext k; simp only [mem_filter, mem_Ico]; omega
      have h2 : ∑ k ∈ Ico n (n + d), ((k : ℝ) * ((k : ℝ) + 1))⁻¹ * ∑ p ∈ Icc (n + 1) k, h p ≤
          ∑' k : ℕ, h (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ) := by
        rw [hswap]
        calc ∑ p ∈ Ico (n + 1) (n + d), h p * ∑ k ∈ Ico p (n + d),
                ((k : ℝ) * ((k : ℝ) + 1))⁻¹
            ≤ ∑ p ∈ Ico (n + 1) (n + d), h p / (p : ℝ) := by
              refine Finset.sum_le_sum fun p hp ↦ ?_
              have hp1 : 1 ≤ p := by have := (mem_Ico.mp hp).1; omega
              rw [div_eq_mul_inv]
              exact mul_le_mul_of_nonneg_left (sum_Ico_inv_mul_succ_le hp1 (n + d))
                (hh_nonneg p hp1)
          _ ≤ ∑' k : ℕ, h (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ) := by
              have hinj : Function.Injective (fun k : ℕ ↦ k + (n + 1)) :=
                add_left_injective (n + 1)
              have hsub : Ico (n + 1) (n + d) =
                  (Finset.range (n + d - (n + 1))).map ⟨_, hinj⟩ := by
                ext p
                simp only [mem_Ico, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
                exact ⟨fun ⟨h1, h2⟩ ↦ ⟨p - (n + 1), by omega, by omega⟩,
                  fun ⟨j, hj, hjp⟩ ↦ by omega⟩
              rw [hsub, Finset.sum_map]
              exact (hh_sum.comp_injective hinj).sum_le_tsum _ fun k _ ↦
                div_nonneg (hh_nonneg (k + (n + 1)) (by omega)) (Nat.cast_nonneg _)
      calc S_sum
          ≤ h n * (n : ℝ)⁻¹ + (n : ℝ)⁻¹ *
              ∑' k : ℕ, h (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ) := by
            rw [hsplit]; exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by positivity))
        _ = (n : ℝ)⁻¹ * (h n + ∑' k : ℕ, h (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ)) := by ring
    calc (∫ y : E, ‖y‖ ∂K) * S_sum
        ≤ (∫ y : E, ‖y‖ ∂K) *
            ((n : ℝ)⁻¹ * (h n + ∑' k : ℕ, h (k + (n + 1)) / ((k + (n + 1) : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hS_le (integral_nonneg fun _ ↦ norm_nonneg _)
      _ = tailBandwidthBound K h n / (n : ℝ) := by
          rw [tailBandwidthBound, div_eq_mul_inv]; ring

end SubtreeDispExpectation

end Papers.arxiv_2605_14008
