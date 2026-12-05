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

public import Papers.arxiv_2605_14008.GenealogyNormBounds

import Mathlib.Analysis.PSeries

/-!
# Almost-Sure Compact Support, Theorem 1, and Recursive Process Unboundedness

This module completes the formalization of Section 3.6 (lines 302–306) and Section 2 (Theorem 1
`\label{thm-kde-conv}`, lines 146–148, the moment corollaries on lines 154–158, and the recursive
process unboundedness and descendant lower bound on lines 159–166) of T. Hilbert, *Predictive
Inference via Kernel Density Estimates* (`arXiv:2605.14008v1`), re-exporting the genealogy path
norm bounds from `Papers.arxiv_2605_14008.GenealogyNormBounds`. All results are proved under
standard Lean axioms.

## Main results

1. **Portmanteau tail vanishing and almost-sure compact support of the KDE limit measure
   (Section 3.6, lines 302–305)**:
   - `Papers.arxiv_2605_14008.kdePredMeasure_compl_closedBall_le` (equation 304):
     $P_m(\{x : \|x\| > R + \epsilon\}) \le K(\{y : h_m \|y\| > \epsilon\}) \to 0$.
   - `Papers.arxiv_2605_14008.ae_compactSupport_kdeLimitMeasure`: almost surely there exists a
     compact set $V \subseteq E$ supporting the weak limit $P(\omega)$.
2. **Theorem 1 and Section 2 moment corollaries (Section 2, lines 146–158)**:
   - `Papers.arxiv_2605_14008.thm_kde_conv` (Theorem 1): full Theorem 1
     yielding a measurable random probability measure $P_\infty$ with almost-sure weak convergence,
     almost-sure compact support, and almost-sure boundedness of $(X_n)$, together with its
     canonical probability-space specialization `thm_kde_conv_canonical`.
   - `Papers.arxiv_2605_14008.thm_kde_conv_of_moment`,
     `Papers.arxiv_2605_14008.thm_kde_conv_sixth_moment` (line 156),
     `Papers.arxiv_2605_14008.thm_kde_conv_dim_plus_four_moment` (line 157), and
     `Papers.arxiv_2605_14008.thm_kde_conv_exp_tails` (line 158).
3. **Recursive process unboundedness and descendant lower bound (Section 2, lines 159–166)**:
   - `Papers.arxiv_2605_14008.ae_unbounded_recursiveProcess` and
     `Papers.arxiv_2605_14008.prob_unbounded_recursiveProcess_eq_one` (line 161):
     $\mathbb{P}(\sup_{n \in \mathbb{N}} \|\tilde{X}_n\| = \infty) = 1$.
   - `Papers.arxiv_2605_14008.recursivePredMeasure_gt_ge_descendantRatio` (equation 164):
     $\tilde{P}_m(\{x : |x| > M\}) \ge \tilde{p}_m$.

## Source correspondence

- `main.tex` (`arXiv:2605.14008v1`):
  - Section 2, Theorem 1 (`\label{thm-kde-conv}`, lines 146–148):
    `thm_kde_conv`, `thm_kde_conv_canonical`.
  - Section 2, moment corollaries (lines 154–158):
    `thm_kde_conv_of_moment`, `thm_kde_conv_sixth_moment`, `thm_kde_conv_dim_plus_four_moment`,
    `thm_kde_conv_exp_tails`.
  - Section 2, recursive process unboundedness and descendant lower bound (lines 159–166):
    `ae_unbounded_recursiveProcess`, `prob_unbounded_recursiveProcess_eq_one`,
    `recursivePredMeasure_gt_ge_descendantRatio`.
  - Section 3.6 (lines 302–306):
    `kdePredMeasure_compl_closedBall_le`, `tendsto_measure_gt_smul_norm_zero`,
    `compactSupport_of_bddAbove_of_tendsto`, `ae_compactSupport_kdeLimitMeasure`.

## Formalization Notes

None. (See `Papers/arxiv_2605_14008/README.md` (`## Formalization Notes`) for the three minor
intermediate display-equation repairs in Section 3.6 carried out in `PolyaTree.lean`,
`PolyaGenealogy.lean`, and `GenealogyNormBounds.lean`.)
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology RealInnerProductSpace ENNReal NNReal

namespace Papers.arxiv_2605_14008

variable {Ω E : Type*}

/-! ## Section 2: Portmanteau Tail Vanishing and Compact Support of the Limit Measure -/

section CompactSupport

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Tail bound for the KDE predictive measure outside a closed ball of radius $R + \epsilon$
(Section 3.6, equation 304): if $\|X_i(\omega)\| \le R$ for all $i \in \{1, \ldots, m\}$ and
$h_m \ge 0$, then
$P_m(\omega)(\{x : \|x\| > R + \epsilon\}) \le K(\{y : h_m \|y\| > \epsilon\})$. -/
theorem kdePredMeasure_compl_closedBall_le
    (K : Measure E) (h : ℕ → ℝ) (X : ℕ → Ω → E)
    {m : ℕ} (hm : 1 ≤ m) (hhm : 0 ≤ h m)
    {R ε : ℝ} (ω : Ω)
    (hR : ∀ i ∈ Icc 1 m, ‖X i ω‖ ≤ R) :
    kdePredMeasure K h X m ω ((Metric.closedBall (0 : E) (R + ε))ᶜ) ≤
      K {y : E | ε < h m * ‖y‖} := by
  have hm_ne : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_top : (m : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top m
  have hopen : IsOpen ((Metric.closedBall (0 : E) (R + ε))ᶜ) :=
    Metric.isClosed_closedBall.isOpen_compl
  rw [kdePredMeasure_of_one_le K h X hm ω, smul_apply, sum_apply, smul_eq_mul]
  have hterm : ∀ i ∈ Icc 1 m,
      kdeKernelComponent K (X i ω) (h m) ((Metric.closedBall (0 : E) (R + ε))ᶜ) ≤
      K {y : E | ε < h m * ‖y‖} := by
    intro i hi
    have hmap_meas : Measurable (fun y : E ↦ X i ω + h m • y) := by fun_prop
    rw [kdeKernelComponent_def, Measure.map_apply hmap_meas hopen.measurableSet]
    refine measure_mono fun y hy ↦ ?_
    simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
      not_le] at hy
    simp only [Set.mem_ofPred_eq]
    have htri : ‖X i ω + h m • y‖ ≤ ‖X i ω‖ + h m * ‖y‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hhm]
    linarith [hR i hi]
  calc ((m : ℝ≥0∞)⁻¹) *
        ∑ i ∈ Icc 1 m,
          kdeKernelComponent K (X i ω) (h m) ((Metric.closedBall (0 : E) (R + ε))ᶜ)
      ≤ ((m : ℝ≥0∞)⁻¹) * ∑ _i ∈ Icc 1 m, K {y : E | ε < h m * ‖y‖} :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) zero_le
    _ = K {y : E | ε < h m * ‖y‖} := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel_right, nsmul_eq_mul,
          ← mul_assoc, ENNReal.inv_mul_cancel hm_ne hm_top, one_mul]

omit [NormedSpace ℝ E] [BorelSpace E] in
/-- If $h_m \to 0$ with $h_m \ge 0$ and $\int \|y\| \, dK(y) < \infty$, then for every
$\epsilon > 0$, $K(\{y : h_m \|y\| > \epsilon\}) \to 0$ as $m \to \infty$
(Section 3.6, equation 304). -/
theorem tendsto_measure_gt_smul_norm_zero
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {h : ℕ → ℝ} (hh_nonneg : ∀ᶠ m in atTop, 0 ≤ h m)
    (hh_zero : Tendsto h atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m : ℕ ↦ K {y : E | ε < h m * ‖y‖}) atTop (𝓝 0) := by
  have hreal : Tendsto (fun m : ℕ ↦ K.real {y : E | ε < h m * ‖y‖}) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (hh_zero.mul_const ((∫ y, ‖y‖ ∂K) / ε)))
    filter_upwards [hh_nonneg] with m hhm
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hsub : {y : E | ε < h m * ‖y‖} ⊆ {y : E | ε ≤ h m * ‖y‖} := fun y hy ↦ by
      simp only [Set.mem_ofPred_eq] at hy ⊢
      exact le_of_lt hy
    have hmarkov :=
      mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun y ↦ mul_nonneg hhm (norm_nonneg y))
        (hK_int.const_mul (h m)) ε
    rw [integral_const_mul] at hmarkov
    calc K.real {y : E | ε < h m * ‖y‖}
        ≤ K.real {y : E | ε ≤ h m * ‖y‖} := measureReal_mono hsub (measure_ne_top K _)
      _ ≤ (h m * ∫ y, ‖y‖ ∂K) / ε := (le_div_iff₀' hε).mpr hmarkov
      _ = h m * ((∫ y, ‖y‖ ∂K) / ε) := mul_div_assoc _ _ _
  have h_ennreal := ENNReal.tendsto_ofReal hreal
  rw [ENNReal.ofReal_zero] at h_ennreal
  refine h_ennreal.congr fun m ↦ ?_
  exact ENNReal.ofReal_toReal (measure_ne_top K _)

/-- Deterministic Portmanteau step (Section 3.6, lines 302–305): if at a sample point $\omega$,
$(\|X_n(\omega)\|)_{n \in \mathbb{N}}$ is bounded above by $R \ge 0$ and the KDE predictive
probability measures $P_m(\omega)$ converge weakly to $P_\infty$, then for every $\epsilon > 0$,
$P_\infty(\{x : \|x\| > R + \epsilon\}) = 0$, and in particular $P_\infty$ is supported on the
compact closed ball $V = \mathrm{closedBall}(0, R + 1)$. -/
theorem compactSupport_of_bddAbove_of_tendsto
    [ProperSpace E]
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {h : ℕ → ℝ} (hh_pos : ∀ m, 1 ≤ m → 0 < h m)
    (hh_zero : Tendsto h atTop (𝓝 0))
    (X : ℕ → Ω → E)
    {ω : Ω} {P_lim : ProbabilityMeasure E}
    (hbdd : BddAbove (Set.range (fun n : ℕ ↦ ‖X n ω‖)))
    (hconv : Tendsto (fun m : ℕ ↦ kdePredProbMeasure K h X m ω) atTop (𝓝 P_lim)) :
    ∃ V : Set E, IsCompact V ∧ (P_lim : Measure E) Vᶜ = 0 ∧ (P_lim : Measure E) V = 1 := by
  rcases hbdd with ⟨R₀, hR₀⟩
  set R : ℝ := max R₀ 0
  have hR_bound : ∀ n : ℕ, ‖X n ω‖ ≤ R := fun n ↦
    (hR₀ ⟨n, rfl⟩).trans (le_max_left R₀ 0)
  set V : Set E := Metric.closedBall (0 : E) (R + 1)
  have hV_compact : IsCompact V := isCompact_closedBall (0 : E) (R + 1)
  have hVc_open : IsOpen Vᶜ := Metric.isClosed_closedBall.isOpen_compl
  have hport := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hconv hVc_open
  have hlim_zero :
      Tendsto (fun m : ℕ ↦ (kdePredProbMeasure K h X m ω : Measure E) Vᶜ)
        atTop (𝓝 0) := by
    have hle : ∀ᶠ m in atTop,
        (kdePredProbMeasure K h X m ω : Measure E) Vᶜ ≤
          K {y : E | (1 : ℝ) < h m * ‖y‖} := by
      filter_upwards [eventually_ge_atTop 1] with m hm
      rw [coe_kdePredProbMeasure]
      exact kdePredMeasure_compl_closedBall_le K h X hm (hh_pos m hm).le ω
        (fun i _ ↦ hR_bound i)
    have hK_tendsto : Tendsto (fun m : ℕ ↦ K {y : E | (1 : ℝ) < h m * ‖y‖}) atTop (𝓝 0) :=
      tendsto_measure_gt_smul_norm_zero K hK_int
        (by filter_upwards [eventually_ge_atTop 1] with m hm using (hh_pos m hm).le)
        hh_zero zero_lt_one
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hK_tendsto
      (Eventually.of_forall fun _ ↦ zero_le) hle
  have hVc_zero : (P_lim : Measure E) Vᶜ = 0 := by
    rw [hlim_zero.liminf_eq] at hport
    exact nonpos_iff_eq_zero.mp hport
  have hV_one : (P_lim : Measure E) V = 1 :=
    (prob_compl_eq_zero_iff Metric.isClosed_closedBall.measurableSet).mp hVc_zero
  exact ⟨V, hV_compact, hVc_zero, hV_one⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Almost-sure compact support of the KDE limit measure (Section 3.6, lines 302–305):
given almost-sure weak convergence $P_n(\omega) \xrightarrow{w} P_\infty(\omega)$ and
$\mathbb{E}[\|Y_1\|^{1/c}] < \infty$ for some $0 < c < \delta$, almost surely there exists a
compact set $V \subseteq E$ such that $P_\infty(\omega)(V^c) = 0$ and
$P_\infty(\omega)(V) = 1$. -/
theorem ae_compactSupport_kdeLimitMeasure
    [ProperSpace E]
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {h : ℕ → ℝ} {C δ c : ℝ} (hC : 0 < C) (hc0 : 0 < c) (hcδ : c < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    (hM_meas : ∀ k, Measurable (M k))
    (hM_indep : iIndepFun M P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K)
    {P_lim : Ω → ProbabilityMeasure E}
    (hconv : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
        atTop (𝓝 (P_lim ω))) :
    ∀ᵐ ω ∂P, ∃ V : Set E, IsCompact V ∧
      (P_lim ω : Measure E) Vᶜ = 0 ∧ (P_lim ω : Measure E) V = 1 := by
  have hδ : 0 < δ := hc0.trans hcδ
  have hh_nonneg : ∀ n, 1 ≤ n → 0 ≤ h n := fun n hn ↦ (hh_pos n hn).le
  have hh_zero : Tendsto h atTop (𝓝 0) :=
    tendsto_bandwidth_zero hδ (abs_bandwidth_le_of_nonneg_of_le hh_nonneg hh_le)
  have hbdd :=
    ae_bddAbove_norm_kdeProcess h Y M hM_meas hM_indep hY_law hM_law hC.le hc0 hcδ
      hh_nonneg hh_le hK_moment
  filter_upwards [hbdd, hconv] with ω hω_bdd hω_conv
  exact compactSupport_of_bddAbove_of_tendsto K hK_int hh_pos hh_zero (kdeProcess h Y M)
    hω_bdd hω_conv

end CompactSupport

/-! ## Section 3: Theorem 1 and Section 2 Moment Corollaries -/

section Theorem1

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]

/-- **Theorem 1** (Weak convergence for the KDE process, Section 2,
lines 146–148):
Suppose $0 < h_n \le C n^{-\delta}$ for some $C, \delta > 0$, and suppose
$\mathbb{E}[\|Y_1\|] < \infty$. Then:
1. There exists a measurable random probability measure
   $P_\infty : \Omega \to \mathrm{ProbabilityMeasure}\ E$
   (specifically `kdeLimitProbMeasure K h Y M`) such that
   $P_n(\omega) \xrightarrow{w} P_\infty(\omega)$ almost surely.
2. Additionally, if $\mathbb{E}[\|Y_1\|^{1/c}] < \infty$ for some $0 < c < \delta$, then
   $P_\infty(\omega)$ is almost surely supported on a random compact set $V \subseteq E$
   ($(P_\infty(\omega) : \mathrm{Measure}\ E)(V^c) = 0$ and
   $(P_\infty(\omega) : \mathrm{Measure}\ E)(V) = 1$), and
   $\mathbb{P}(\sup_{n \in \mathbb{N}} \|X_n\| < \infty) = 1$. -/
theorem thm_kde_conv
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {h : ℕ → ℝ} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_lim : Ω → ProbabilityMeasure E,
      Measurable P_lim ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      P {ω : Ω |
        Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))} = 1 ∧
      (∀ {c : ℝ}, 0 < c → c < δ →
        Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K →
        (∀ᵐ ω ∂P, ∃ V : Set E, IsCompact V ∧
          (P_lim ω : Measure E) Vᶜ = 0 ∧ (P_lim ω : Measure E) V = 1) ∧
        P {ω : Ω | BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1) := by
  have hconv :=
    ae_tendsto_kdePredProbMeasure K hδ hh_pos hh_le hK_int hY_meas hM_meas hY_indep hM_indep
      hYM_indep hY_law hM_law
  refine ⟨kdeLimitProbMeasure K h Y M, measurable_kdeLimitProbMeasure K h hY_meas hM_meas,
    hconv, prob_eq_one_of_ae hconv, fun {c} hc0 hcδ hK_moment ↦ ⟨?_, ?_⟩⟩
  · exact ae_compactSupport_kdeLimitMeasure K hK_int hC hc0 hcδ hh_pos hh_le Y M hM_meas hM_indep
      hY_law hM_law hK_moment hconv
  · exact prob_bddAbove_norm_kdeProcess_eq_one h Y M hM_meas hM_indep hY_law hM_law hC.le hc0 hcδ
      (fun k hk ↦ (hh_pos k hk).le) hh_le hK_moment

/-- Canonical probability-space realization of **Theorem 1**:
on the canonical infinite product space
$(\mathrm{CanonicalSpace}\ E, \mathrm{canonicalMeasure}\ K)$, every kernel $K$ with finite first
moment and bandwidth $0 < h_n \le C n^{-\delta}$ ($C, \delta > 0$) satisfies all conclusions of
Theorem 1 unconditionally, with a measurable limiting random probability measure $P_\infty$. -/
theorem thm_kde_conv_canonical
    (K : Measure E) [IsProbabilityMeasure K]
    (hK_int : Integrable (fun y : E ↦ ‖y‖) K)
    {h : ℕ → ℝ} {C δ : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ)) :
    ∃ P_lim : CanonicalSpace E → ProbabilityMeasure E,
      Measurable P_lim ∧
      (∀ᵐ ω ∂(canonicalMeasure K),
        Tendsto (fun n : ℕ ↦
          kdePredProbMeasure K h (kdeProcess h canonicalY canonicalM) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      canonicalMeasure K {ω : CanonicalSpace E |
        Tendsto (fun n : ℕ ↦
          kdePredProbMeasure K h (kdeProcess h canonicalY canonicalM) n ω)
          atTop (𝓝 (P_lim ω))} = 1 ∧
      (∀ {c : ℝ}, 0 < c → c < δ →
        Integrable (fun y : E ↦ ‖y‖ ^ (1 / c)) K →
        (∀ᵐ ω ∂(canonicalMeasure K),
          ∃ V : Set E, IsCompact V ∧
            (P_lim ω : Measure E) Vᶜ = 0 ∧ (P_lim ω : Measure E) V = 1) ∧
        canonicalMeasure K
          {ω : CanonicalSpace E |
            BddAbove (Set.range (fun n : ℕ ↦
              ‖kdeProcess h canonicalY canonicalM n ω‖))} = 1) :=
  thm_kde_conv K hK_int hC hδ hh_pos hh_le
    measurable_canonicalY measurable_canonicalM
    (iIndepFun_canonicalY K) (iIndepFun_canonicalM K) (indepFun_canonicalY_canonicalM K)
    (fun k _ ↦ hasLaw_canonicalY K k)
    (fun _ hk ↦ hasLaw_canonicalM K hk)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Any probability measure $K$ with finite $p$-th moment ($p \ge 1$) has finite first moment. -/
theorem integrable_norm_of_integrable_rpow
    (K : Measure E) [IsProbabilityMeasure K]
    {p : ℝ} (hp1 : 1 ≤ p)
    (hK_p : Integrable (fun y : E ↦ ‖y‖ ^ p) K) :
    Integrable (fun y : E ↦ ‖y‖) K := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hK_p)
    measurable_norm.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg y)]
  change ‖y‖ ≤ 1 + ‖y‖ ^ p
  by_cases h1 : ‖y‖ ≤ 1
  · linarith [Real.rpow_nonneg (norm_nonneg y) p]
  · linarith [Real.self_le_rpow_of_one_le (le_of_not_ge h1) hp1]

/-- General $p$-th moment corollary of Theorem 1: if $0 < h_n \le C n^{-\delta}$ ($C, \delta > 0$)
and $\int \|y\|^p \, dK(y) < \infty$ for some $p > \max(1, 1 / \delta)$ (equivalently $p \ge 1$
and $1 / \delta < p$), then there exists a measurable random probability measure $P_\infty$ such
that $P_n \xrightarrow{w} P_\infty$ a.s., $P_\infty$ is a.s. compactly supported, and
$\mathbb{P}(\sup_{n \in \mathbb{N}} \|X_n\| < \infty) = 1$. -/
theorem thm_kde_conv_of_moment
    (K : Measure E) [IsProbabilityMeasure K]
    {h : ℕ → ℝ} {C δ p : ℝ} (hC : 0 < C) (hδ : 0 < δ)
    (hp1 : 1 ≤ p) (hpδ : 1 / δ < p)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ p) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_lim : Ω → ProbabilityMeasure E,
      Measurable P_lim ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      (∀ᵐ ω ∂P, ∃ V : Set E, IsCompact V ∧
        (P_lim ω : Measure E) Vᶜ = 0 ∧ (P_lim ω : Measure E) V = 1) ∧
      P {ω : Ω | BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  have hK_int : Integrable (fun y : E ↦ ‖y‖) K :=
    integrable_norm_of_integrable_rpow K hp1 hK_moment
  obtain ⟨P_lim, hmeas, hconv, _, hcompact⟩ :=
    thm_kde_conv K hK_int hC hδ hh_pos hh_le hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law
      hM_law
  have hc0 : 0 < 1 / p := one_div_pos.mpr hp_pos
  have hcδ : 1 / p < δ := (one_div_lt hp_pos hδ).mpr hpδ
  have hK_c : Integrable (fun y : E ↦ ‖y‖ ^ (1 / (1 / p))) K := by
    simpa [one_div_one_div] using hK_moment
  exact ⟨P_lim, hmeas, hconv, hcompact hc0 hcδ hK_c⟩

/-- Section 2 sixth-moment corollary (lines 154–156): for standard univariate AMISE bandwidth decay
$0 < h_n \le C n^{-1/5}$, if $K$ has finite sixth moment $\int \|y\|^6 \, dK(y) < \infty$, then
there exists a measurable random probability measure $P_\infty$ such that
$P_n \xrightarrow{w} P_\infty$ almost surely, $P_\infty$ almost surely has compact support, and
$\mathbb{P}(\sup_{n \in \mathbb{N}} \|X_n\| < \infty) = 1$. -/
theorem thm_kde_conv_sixth_moment
    (K : Measure E) [IsProbabilityMeasure K]
    {h : ℕ → ℝ} {C : ℝ} (hC : 0 < C)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-(1 / 5 : ℝ)))
    (hK_sixth : Integrable (fun y : E ↦ ‖y‖ ^ (6 : ℝ)) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_lim : Ω → ProbabilityMeasure E,
      Measurable P_lim ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      (∀ᵐ ω ∂P, ∃ V : Set E, IsCompact V ∧
        (P_lim ω : Measure E) Vᶜ = 0 ∧ (P_lim ω : Measure E) V = 1) ∧
      P {ω : Ω | BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1 :=
  thm_kde_conv_of_moment K hC (by norm_num : (0 : ℝ) < 1 / 5) (by norm_num : (1 : ℝ) ≤ 6)
    (by norm_num : 1 / (1 / 5 : ℝ) < 6) hh_pos hh_le hK_sixth hY_meas hM_meas hY_indep hM_indep
    hYM_indep hY_law hM_law

/-- Section 2 $d$-dimensional bandwidth corollary (line 157): on a $d$-dimensional real inner
product space $E$ (`Module.finrank ℝ E = d`) with bandwidth decay
$0 < h_n \le C n^{-1/(d + 4)}$, if $\int \|y\|^p \, dK(y) < \infty$ for any $p > d + 4$ (e.g.,
$p = d + 5$, specializing to $p = 6$ when $d = 1$), then there exists a measurable random
probability measure $P_\infty$ such that $P_n \xrightarrow{w} P_\infty$ almost surely, $P_\infty$
almost surely has compact support, and $\mathbb{P}(\sup_{n \in \mathbb{N}} \|X_n\| < \infty) = 1$.
Note that Theorem 1 requires the strict inequality $0 < c < \delta = 1 / (d + 4)$, i.e.,
$p = 1 / c > d + 4$, whereas `main.tex:157` summarizes this informally as "$d + 4$ moments"
following the sixth-moment ($d = 1$, $p = 6 > 5$) remark on line 156. -/
theorem thm_kde_conv_dim_plus_four_moment
    (K : Measure E) [IsProbabilityMeasure K]
    (d : ℕ) (hdim : Module.finrank ℝ E = d)
    {h : ℕ → ℝ} {C p : ℝ} (hC : 0 < C)
    (hp : (d : ℝ) + 4 < p)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-(1 / ((d : ℝ) + 4))))
    (hK_moment : Integrable (fun y : E ↦ ‖y‖ ^ p) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_lim : Ω → ProbabilityMeasure E,
      Measurable P_lim ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      (∀ᵐ ω ∂P, ∃ V : Set E, IsCompact V ∧
        (P_lim ω : Measure E) Vᶜ = 0 ∧ (P_lim ω : Measure E) V = 1) ∧
      P {ω : Ω | BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1 := by
  subst hdim
  have hd4_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) + 4 := by positivity
  have hδ : 0 < 1 / ((Module.finrank ℝ E : ℝ) + 4) := one_div_pos.mpr hd4_pos
  have hp1 : 1 ≤ p := by
    have hd0 : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) := Nat.cast_nonneg _
    linarith
  have hpδ : 1 / (1 / ((Module.finrank ℝ E : ℝ) + 4)) < p := by
    rw [one_div_one_div]
    exact hp
  exact thm_kde_conv_of_moment K hC hδ hp1 hpδ hh_pos hh_le hK_moment hY_meas hM_meas hY_indep
    hM_indep hYM_indep hY_law hM_law

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- If $K$ has an integrable exponential moment $\int \exp(\alpha \|y\|) \, dK(y) < \infty$ with
$\alpha > 0$, then every natural power $\|y\|^m$ ($m \in \mathbb{N}$) is integrable under $K$. -/
theorem integrable_rpow_nat_of_exp_tails
    (K : Measure E) {α : ℝ} (hα : 0 < α)
    (hK_exp : Integrable (fun y : E ↦ Real.exp (α * ‖y‖)) K) (m : ℕ) :
    Integrable (fun y : E ↦ ‖y‖ ^ (m : ℝ)) K := by
  have hαm_pos : 0 < α ^ m := pow_pos hα m
  have hm_fact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  refine Integrable.mono' (hK_exp.const_mul ((m.factorial : ℝ) / α ^ m))
    (measurable_norm.pow_const (m : ℝ)).aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), Real.rpow_natCast]
  have hpow := Real.pow_div_factorial_le_exp (x := α * ‖y‖) (mul_nonneg hα.le (norm_nonneg y)) m
  rw [mul_pow, div_le_iff₀ hm_fact_pos] at hpow
  calc ‖y‖ ^ m
      = (α ^ m)⁻¹ * (α ^ m * ‖y‖ ^ m) := by
        rw [← mul_assoc, inv_mul_cancel₀ hαm_pos.ne', one_mul]
    _ ≤ (α ^ m)⁻¹ * (Real.exp (α * ‖y‖) * (m.factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr hαm_pos.le)
    _ = ((m.factorial : ℝ) / α ^ m) * Real.exp (α * ‖y‖) := by ring

/-- Section 2 exponential-tails corollary (line 158): when $K$ has exponential tails
($\int \exp(\alpha \|y\|) \, dK(y) < \infty$ for some $\alpha > 0$), for *any* bandwidth decay
rate $\delta > 0$ with $0 < h_n \le C n^{-\delta}$, there exists a measurable random probability
measure $P_\infty$ such that $P_n$ converges weakly almost surely to $P_\infty$, $P_\infty$ almost
surely has compact support, and $\mathbb{P}(\sup_{n \in \mathbb{N}} \|X_n\| < \infty) = 1$. -/
theorem thm_kde_conv_exp_tails
    (K : Measure E) [IsProbabilityMeasure K]
    {h : ℕ → ℝ} {C δ α : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hα : 0 < α)
    (hh_pos : ∀ n, 1 ≤ n → 0 < h n)
    (hh_le : ∀ n, 1 ≤ n → h n ≤ C * (n : ℝ) ^ (-δ))
    (hK_exp : Integrable (fun y : E ↦ Real.exp (α * ‖y‖)) K)
    {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P) :
    ∃ P_lim : Ω → ProbabilityMeasure E,
      Measurable P_lim ∧
      (∀ᵐ ω ∂P,
        Tendsto (fun n : ℕ ↦ kdePredProbMeasure K h (kdeProcess h Y M) n ω)
          atTop (𝓝 (P_lim ω))) ∧
      (∀ᵐ ω ∂P, ∃ V : Set E, IsCompact V ∧
        (P_lim ω : Measure E) Vᶜ = 0 ∧ (P_lim ω : Measure E) V = 1) ∧
      P {ω : Ω | BddAbove (Set.range (fun n : ℕ ↦ ‖kdeProcess h Y M n ω‖))} = 1 := by
  set m : ℕ := ⌈1 / δ⌉₊ + 1
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ m)
  have hmδ : 1 / δ < (m : ℝ) := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil (1 / δ)]
  have hK_m : Integrable (fun y : E ↦ ‖y‖ ^ (m : ℝ)) K :=
    integrable_rpow_nat_of_exp_tails K hα hK_exp m
  exact thm_kde_conv_of_moment K hC hδ hm1 hmδ hh_pos hh_le hK_m hY_meas hM_meas hY_indep
    hM_indep hYM_indep hY_law hM_law

end Theorem1

/-! ## Section 4: Section 2 Recursive Process Unboundedness and Descendant Lower Bound -/

section RecursiveUnbounded

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [MeasurableSpace E] [BorelSpace E] in
/-- In the recursive process $\tilde{X}_{k+1} = \tilde{X}_{M_k} + h_{M_k} Y_k$ with
$\tilde{X}_1 = 0$, whenever $\mathrm{parentIdx}(k, M_k(\omega)) = 1$ ($k \ge 1$) we have
$\|\tilde{X}_{k+1}(\omega)\| = |h_1| \, \|Y_k(\omega)\|$ (Section 2, line 161). -/
theorem norm_recursiveProcess_succ_of_parentIdx_eq_one
    (h : ℕ → ℝ) (Y : ℕ → Ω → E) (M : ℕ → Ω → ℕ)
    {k : ℕ} (hk : 1 ≤ k) {ω : Ω} (hparent : parentIdx k (M k ω) = 1) :
    ‖recursiveProcess h Y M (k + 1) ω‖ = |h 1| * ‖Y k ω‖ := by
  rw [recursiveProcess_succ h Y M hk ω, hparent, recursiveProcess_one, zero_add, norm_smul,
    Real.norm_eq_abs]

/-- Whenever $h_1 > 0$ and $K(\{y \in E : \|y\| > r\}) > 0$ for a threshold $r = R / h_1$, the
recursive process $(\tilde{X}_n)_{n \ge 1}$ exceeds $R$ in norm at least once almost surely:
$\mathbb{P}(\exists n \ge 1, \|\tilde{X}_n\| > R) = 1$ (Section 2, line 161). -/
theorem ae_exists_gt_norm_recursiveProcess
    {K : Measure E} [IsProbabilityMeasure K]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hh1 : 0 < h 1) (R : ℝ)
    (hK_pos : 0 < K {y : E | R / h 1 < ‖y‖}) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, 1 ≤ n ∧ R < ‖recursiveProcess h Y M n ω‖ := by
  set U : Set E := {y : E | R / h 1 < ‖y‖}
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_const measurable_norm
  set p_R : ℝ := K.real U
  have hp_pos : 0 < p_R :=
    ENNReal.toReal_pos hK_pos.ne' (measure_ne_top K U)
  set A : ℕ → Set (E × ℕ) := fun i ↦ U ×ˢ (parentIdx (i + 1) ⁻¹' {1})
  have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦
    hU_meas.prod ((measurable_of_countable (parentIdx (i + 1))) (measurableSet_singleton 1))
  set E_miss : ℕ → Set Ω := fun i ↦ (fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' (A i)ᶜ
  have hE_meas_comap : ∀ i,
      MeasurableSet[MeasurableSpace.comap (fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) inferInstance]
        (E_miss i) := fun i ↦
    ⟨(A i)ᶜ, (hA_meas i).compl, rfl⟩
  have hE_meas_sigma : ∀ i N : ℕ, i < N →
      MeasurableSet[processSigma Y M (N + 1)] (E_miss i) := by
    intro i N hiN
    have hi_lt : i + 1 < N + 1 := Nat.succ_lt_succ hiN
    have hpair_sigma :
        Measurable[processSigma Y M (N + 1)] (fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) :=
      (measurable_Y_processSigma Y M hi_lt).prodMk (measurable_M_processSigma Y M hi_lt)
    exact hpair_sigma (hA_meas i).compl
  have hE_prob : ∀ i : ℕ, P.real (E_miss i) = 1 - p_R / ((i : ℝ) + 1) := by
    intro i
    have hi1 : 1 ≤ i + 1 := Nat.succ_le_succ (Nat.zero_le i)
    have hZ_meas : Measurable (fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) :=
      (hY_meas (i + 1)).prodMk (hM_meas (i + 1))
    have hHit_meas : MeasurableSet ((fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' A i) :=
      hZ_meas (hA_meas i)
    have hHit_eq : (fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' A i =
        (Y (i + 1)) ⁻¹' U ∩ (M (i + 1)) ⁻¹' (parentIdx (i + 1) ⁻¹' {1}) := rfl
    have hind_YM := indepFun_Y_M_at hYM_indep (i + 1)
    have hmul : P ((fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' A i) =
        P ((Y (i + 1)) ⁻¹' U) * P ((M (i + 1)) ⁻¹' (parentIdx (i + 1) ⁻¹' {1})) := by
      rw [hHit_eq]
      exact hind_YM.measure_inter_preimage_eq_mul U (parentIdx (i + 1) ⁻¹' {1}) hU_meas trivial
    have hY_prob : P.real ((Y (i + 1)) ⁻¹' U) = p_R := by
      dsimp [p_R]
      rw [measureReal_def, ← Measure.map_apply (hY_meas (i + 1)) hU_meas,
        (hY_law (i + 1) hi1).map_eq, ← measureReal_def]
    have hM_prob : P.real ((M (i + 1)) ⁻¹' (parentIdx (i + 1) ⁻¹' {1})) =
        ((i : ℝ) + 1)⁻¹ := by
      have hset_eq : (M (i + 1)) ⁻¹' (parentIdx (i + 1) ⁻¹' {1}) =
          {ω : Ω | parentIdx (i + 1) (M (i + 1) ω) = 1} := rfl
      have hprob := measureReal_parentIdx_eq (mem_Icc.mpr ⟨le_rfl, hi1⟩) (hM_law (i + 1) hi1)
      rw [hset_eq, hprob, Nat.cast_add, Nat.cast_one]
    have hHit_real :
        P.real ((fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' A i) =
          p_R / ((i : ℝ) + 1) := by
      rw [measureReal_def, hmul, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hY_prob, hM_prob, div_eq_mul_inv]
    change P.real ((fun ω ↦ (Y (i + 1) ω, M (i + 1) ω)) ⁻¹' A i)ᶜ =
      1 - p_R / ((i : ℝ) + 1)
    rw [measureReal_compl hHit_meas, probReal_univ, hHit_real]
  have hprod_ennreal : ∀ N : ℕ,
      P (⋂ i ∈ range N, E_miss i) = ∏ i ∈ range N, P (E_miss i) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      have hsplit : (⋂ i ∈ range (N + 1), E_miss i) =
          E_miss N ∩ (⋂ i ∈ range N, E_miss i) := by
        ext ω
        simp only [mem_range, Nat.lt_succ_iff, Set.mem_iInter, Set.mem_inter_iff]
        exact ⟨fun h ↦ ⟨h N le_rfl, fun i hi ↦ h i hi.le⟩,
          fun ⟨hN, hlt⟩ i hi ↦ hi.eq_or_lt.elim (fun h ↦ h ▸ hN) (fun h ↦ hlt i h)⟩
      have hinter_sigma : MeasurableSet[processSigma Y M (N + 1)] (⋂ i ∈ range N, E_miss i) :=
        MeasurableSet.biInter (range N).countable_toSet fun i hi ↦
          hE_meas_sigma i N (mem_range.mp hi)
      have hind := indep_pair_processSigma hY_meas hM_meas hY_indep hM_indep hYM_indep (N + 1)
      rw [hsplit,
        (hind.indepSet_of_measurableSet (hE_meas_comap N) hinter_sigma).measure_inter_eq_mul,
        ih, Finset.prod_range_succ, mul_comm]
  have hinter_le : ∀ N : ℕ,
      P.real (⋂ i : ℕ, E_miss i) ≤
        Real.exp (- p_R * ∑ i ∈ range N, (1 / ((i : ℝ) + 1))) := by
    intro N
    have hsub : (⋂ i : ℕ, E_miss i) ⊆ ⋂ i ∈ range N, E_miss i :=
      fun ω hω ↦ Set.mem_biInter fun i _ ↦ Set.mem_iInter.mp hω i
    have hprod_real :
        P.real (⋂ i ∈ range N, E_miss i) = ∏ i ∈ range N, P.real (E_miss i) := by
      rw [measureReal_def, hprod_ennreal N, ENNReal.toReal_prod]
      rfl
    have hsum_eq :
        ∑ i ∈ range N, (- (p_R / ((i : ℝ) + 1))) =
          - p_R * ∑ i ∈ range N, (1 / ((i : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    calc P.real (⋂ i : ℕ, E_miss i)
        ≤ P.real (⋂ i ∈ range N, E_miss i) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ = ∏ i ∈ range N, (1 - p_R / ((i : ℝ) + 1)) := by
          rw [hprod_real]
          exact Finset.prod_congr rfl fun i _ ↦ hE_prob i
      _ ≤ ∏ i ∈ range N, Real.exp (- (p_R / ((i : ℝ) + 1))) := by
          refine Finset.prod_le_prod₀ (fun i _ ↦ ?_) fun i _ ↦ ?_
          · rw [← hE_prob i]; exact measureReal_nonneg
          · linarith [Real.add_one_le_exp (- (p_R / ((i : ℝ) + 1)))]
      _ = Real.exp (- p_R * ∑ i ∈ range N, (1 / ((i : ℝ) + 1))) := by
          rw [← Real.exp_sum, hsum_eq]
  have hlim_zero :
      Tendsto (fun N : ℕ ↦ Real.exp (- p_R * ∑ i ∈ range N, (1 / ((i : ℝ) + 1))))
        atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp ?_
    have hneg : -p_R < 0 := neg_lt_zero.mpr hp_pos
    exact Tendsto.const_mul_atTop_of_neg hneg Real.tendsto_sum_range_one_div_nat_succ_atTop
  have hreal_zero : P.real (⋂ i : ℕ, E_miss i) = 0 :=
    le_antisymm (ge_of_tendsto' hlim_zero hinter_le) measureReal_nonneg
  have hP_zero : P (⋂ i : ℕ, E_miss i) = 0 :=
    (measureReal_eq_zero_iff (measure_ne_top P _)).mp hreal_zero
  have hae_not_inter : ∀ᵐ ω ∂P, ω ∉ ⋂ i : ℕ, E_miss i :=
    compl_mem_ae_iff.mpr hP_zero
  filter_upwards [hae_not_inter] with ω hω
  rw [Set.mem_iInter, not_forall] at hω
  rcases hω with ⟨i, hi_not⟩
  simp only [E_miss, A, Set.mem_preimage, Set.mem_compl_iff, not_not,
    Set.mem_prod, Set.mem_singleton_iff, U, Set.mem_ofPred_eq] at hi_not
  rcases hi_not with ⟨hnorm, hparent⟩
  refine ⟨i + 2, by omega, ?_⟩
  have hrec :=
    norm_recursiveProcess_succ_of_parentIdx_eq_one h Y M (Nat.succ_le_succ (Nat.zero_le i)) hparent
  rw [hrec, abs_of_pos hh1]
  exact (div_lt_iff₀' hh1).mp hnorm

/-- When $h_1 > 0$ and the kernel $K$ has unbounded support
($\forall r > 0, K(\{y : \|y\| > r\}) > 0$, such as $K = |N(0, 1)|$ or $K = N(0, 1)$), the
recursive process $(\tilde{X}_n)_{n \in \mathbb{N}}$ is almost surely unbounded:
$\mathbb{P}(\sup_{n \in \mathbb{N}} \|\tilde{X}_n\| = \infty) = 1$
(Section 2, line 161). -/
theorem ae_unbounded_recursiveProcess
    {K : Measure E} [IsProbabilityMeasure K]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hh1 : 0 < h 1)
    (hK_unbounded : ∀ r : ℝ, 0 < K {y : E | r < ‖y‖}) :
    ∀ᵐ ω ∂P, ¬ BddAbove (Set.range (fun n : ℕ ↦ ‖recursiveProcess h Y M n ω‖)) := by
  have hall : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ (k : ℝ) < ‖recursiveProcess h Y M n ω‖ :=
    ae_all_iff.mpr fun k ↦
      ae_exists_gt_norm_recursiveProcess h hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law
        hM_law hh1 (k : ℝ) (hK_unbounded ((k : ℝ) / h 1))
  filter_upwards [hall] with ω hω
  rintro ⟨B, hB⟩
  obtain ⟨k, hk⟩ := exists_nat_gt B
  obtain ⟨n, _, hn⟩ := hω k
  have hle : ‖recursiveProcess h Y M n ω‖ ≤ B := hB ⟨n, rfl⟩
  linarith

/-- Probability-one form of `ae_unbounded_recursiveProcess`:
$\mathbb{P}(\sup_{n \in \mathbb{N}} \|\tilde{X}_n\| = \infty) = 1$, in contrast to
$\mathbb{P}(\sup_{n \in \mathbb{N}} \|X_n\| < \infty) = 1$ for the KDE process
(Section 2, line 161). -/
theorem prob_unbounded_recursiveProcess_eq_one
    {K : Measure E} [IsProbabilityMeasure K]
    (h : ℕ → ℝ) {Y : ℕ → Ω → E} {M : ℕ → Ω → ℕ}
    (hY_meas : ∀ k, Measurable (Y k))
    (hM_meas : ∀ k, Measurable (M k))
    (hY_indep : iIndepFun Y P)
    (hM_indep : iIndepFun M P)
    (hYM_indep : IndepFun (fun ω k ↦ Y k ω) (fun ω k ↦ M k ω) P)
    (hY_law : ∀ k, 1 ≤ k → HasLaw (Y k) K P)
    (hM_law : ∀ k, 1 ≤ k → HasLaw (M k) (uniformOn (Icc 1 k : Set ℕ)) P)
    (hh1 : 0 < h 1)
    (hK_unbounded : ∀ r : ℝ, 0 < K {y : E | r < ‖y‖}) :
    P {ω : Ω | ¬ BddAbove (Set.range (fun n : ℕ ↦ ‖recursiveProcess h Y M n ω‖))} = 1 :=
  prob_eq_one_of_ae
    (ae_unbounded_recursiveProcess h hY_meas hM_meas hY_indep hM_indep hYM_indep hY_law hM_law hh1
      hK_unbounded)

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- For a 1-dimensional non-negative recursive process ($E = \mathbb{R}$, $h_k \ge 0$,
$Y_k(\omega) \ge 0$ for all $k \ge 1$), every vertex $j \ge 1$ lies at or above its ancestor at any
horizon $n \ge 1$:
$\tilde{X}_{\mathrm{ancestorAt}(M, n, j, \omega)}(\omega) \le \tilde{X}_j(\omega)$
(Section 2, lines 160–166). -/
theorem recursiveProcess_ancestorAt_le
    (h : ℕ → ℝ) (Y : ℕ → Ω → ℝ) (M : ℕ → Ω → ℕ)
    {n : ℕ} (hn : 1 ≤ n)
    (hh_nonneg : ∀ k, 1 ≤ k → 0 ≤ h k)
    {ω : Ω} (hY_nonneg : ∀ k, 1 ≤ k → 0 ≤ Y k ω)
    {j : ℕ} (hj : 1 ≤ j) :
    recursiveProcess h Y M (ancestorAt M n j ω) ω ≤ recursiveProcess h Y M j ω := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases hle : j ≤ n
    · rw [ancestorAt_of_le M hle ω]
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      have hnk : n ≤ k := by omega
      have hk1 : 1 ≤ k := hn.trans hnk
      rw [ancestorAt_succ_of_le M hn hnk ω, recursiveProcess_succ h Y M hk1 ω]
      set p := parentIdx k (M k ω)
      have hp1 : 1 ≤ p := one_le_parentIdx k (M k ω)
      have hp_lt : p < k + 1 := Nat.lt_succ_of_le (parentIdx_le hk1 (M k ω))
      have hih := ih p hp_lt hp1
      have hstep_nonneg : 0 ≤ h p • Y k ω :=
        mul_nonneg (hh_nonneg p hp1) (hY_nonneg k hk1)
      linarith

omit [MeasurableSpace Ω] [IsProbabilityMeasure P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
/-- Descendant lower bound for the recursive predictive measure when $K([0, \infty)) = 1$
(Section 2, equation 164):
if $1 \le n \le m$, $h_k \ge 0$ and $Y_k(\omega) \ge 0$ for all $k \ge 1$, and
$\tilde{X}_n(\omega) > R$, then
$\tilde{P}_m(\omega)(\{x \in \mathbb{R} : |x| > R\}) \ge \tilde{p}_m(\omega) =
\frac{1}{m} |\{j \in \{n, \ldots, m\} : \mathrm{ancestorAt}(M, n, j, \omega) = n\}| =
\frac{1 + L_{n, n}^{(m - n)}(\omega)}{m}$. -/
theorem recursivePredMeasure_gt_ge_descendantRatio
    (K : Measure ℝ) [IsProbabilityMeasure K]
    (hK_supp : K (Set.Ici (0 : ℝ)) = 1)
    (h : ℕ → ℝ) (Y : ℕ → Ω → ℝ) (M : ℕ → Ω → ℕ)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m)
    (hh_nonneg : ∀ k, 1 ≤ k → 0 ≤ h k)
    {ω : Ω} (hY_nonneg : ∀ k, 1 ≤ k → 0 ≤ Y k ω)
    {R : ℝ} (hXn_gt : R < recursiveProcess h Y M n ω) :
    (((1 + descendantCountPartial M n n (m - n) ω : ℕ) : ℝ) / (m : ℝ)) ≤
      (recursivePredMeasure K h (recursiveProcess h Y M) m ω).real {x : ℝ | R < |x|} ∧
    (1 + descendantCountPartial M n n (m - n) ω) =
      ((Icc n m).filter (fun j ↦ ancestorAt M n j ω = n)).card := by
  have hm1 : 1 ≤ m := hn.trans hnm
  have hsub_add : n + (m - n) = m := Nat.add_sub_of_le hnm
  have hcard_eq :
      1 + descendantCountPartial M n n (m - n) ω =
        ((Icc n m).filter (fun j ↦ ancestorAt M n j ω = n)).card := by
    have hsplit : Icc n m = insert n (Icc (n + 1) m) := by
      ext j; simp only [mem_Icc, mem_insert]; omega
    have hnotMem : n ∉ (Icc (n + 1) m).filter (fun j ↦ ancestorAt M n j ω = n) := by
      intro hmem
      have := (mem_Icc.mp (mem_of_mem_filter n hmem)).1
      omega
    rw [hsplit, Finset.filter_insert,
      ite_eq_left_iff.mpr fun h ↦ (h (ancestorAt_of_le M le_rfl ω)).elim,
      Finset.card_insert_of_notMem hnotMem, add_comm 1,
      descendantCountPartial_def, hsub_add]
  refine ⟨?_, hcard_eq⟩
  set U : Set ℝ := {x : ℝ | R < |x|}
  have hU_meas : MeasurableSet U := measurableSet_lt measurable_const measurable_norm
  rw [measureReal_def, recursivePredMeasure_of_one_le K h (recursiveProcess h Y M) hm1 ω,
    smul_apply, sum_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_sum
      (fun i _ ↦ measure_ne_top _ _)]
  set D := (Icc 1 m).filter (fun j ↦ ancestorAt M n j ω = n)
  have hD_card : D.card = 1 + descendantCountPartial M n n (m - n) ω := by
    have hD_eq := card_filter_ancestorAt_Icc M (mem_Icc.mpr ⟨hn, le_rfl⟩) (m - n) ω
    rwa [hsub_add] at hD_eq
  have hK_compl_zero : K (Set.Ici (0 : ℝ))ᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_Ici).mpr hK_supp
  have hterm_one : ∀ j ∈ D,
      (kdeKernelComponent K (recursiveProcess h Y M j ω) (h j) U).toReal = 1 := by
    intro j hj
    have hj_mem : j ∈ Icc 1 m := mem_of_mem_filter j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp hj_mem).1
    have hanc : ancestorAt M n j ω = n := (mem_filter.mp hj).2
    have hXj_ge : recursiveProcess h Y M n ω ≤ recursiveProcess h Y M j ω := by
      have hle := recursiveProcess_ancestorAt_le h Y M hn hh_nonneg hY_nonneg hj1
      rwa [hanc] at hle
    have hmap_meas : Measurable (fun y : ℝ ↦ recursiveProcess h Y M j ω + h j • y) :=
      measurable_const.add (measurable_id.const_smul (h j))
    rw [kdeKernelComponent_def, Measure.map_apply hmap_meas hU_meas]
    have hsub : Set.Ici (0 : ℝ) ⊆ (fun y : ℝ ↦ recursiveProcess h Y M j ω + h j • y) ⁻¹' U := by
      intro y hy
      simp only [Set.mem_Ici] at hy
      simp only [Set.mem_preimage, U, Set.mem_ofPred_eq, smul_eq_mul]
      have hpos : R < recursiveProcess h Y M j ω + h j * y := by
        have hmul_nonneg : 0 ≤ h j * y := mul_nonneg (hh_nonneg j hj1) hy
        linarith
      exact hpos.trans_le (le_abs_self _)
    have hcompl_zero : K ((fun y : ℝ ↦ recursiveProcess h Y M j ω + h j • y) ⁻¹' U)ᶜ = 0 :=
      measure_mono_null (Set.compl_subset_compl.mpr hsub) hK_compl_zero
    have hprob_one : K ((fun y : ℝ ↦ recursiveProcess h Y M j ω + h j • y) ⁻¹' U) = 1 :=
      (prob_compl_eq_zero_iff (hmap_meas hU_meas)).mp hcompl_zero
    rw [hprob_one, ENNReal.toReal_one]
  rw [div_eq_inv_mul]
  gcongr
  calc ((1 + descendantCountPartial M n n (m - n) ω : ℕ) : ℝ)
      = (D.card : ℝ) := by rw [hD_card]
    _ = ∑ _j ∈ D, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = ∑ j ∈ D,
          (kdeKernelComponent K (recursiveProcess h Y M j ω) (h j) U).toReal :=
        (Finset.sum_congr rfl hterm_one).symm
    _ ≤ ∑ j ∈ Icc 1 m,
          (kdeKernelComponent K (recursiveProcess h Y M j ω) (h j) U).toReal :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ ↦ ENNReal.toReal_nonneg)

end RecursiveUnbounded

end Papers.arxiv_2605_14008
