module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Oren Yakir, "Dragon curves
   in Littlewood roots", arXiv:2606.25440, https://arxiv.org/abs/2606.25440. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.AntiConcentration.ComplexLittlewoodOfford
public import Papers.arxiv_2606_25440.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Order.IntermediateValue

/-!
# Source Discrepancy Witnesses for `arXiv:2606.25440`

This module constructs explicit deterministic and probabilistic counterexamples on genuine
Littlewood series, compact subsets of the open unit disk $\mathbb{D}$, and
`ProbabilityTheory.rademacherMeasure` demonstrating two boundary-interior statement omissions in
`main.tex`:

1. In Theorem 1 (`main.tex:228–230`), for an arbitrary compact set
   $K \subset \mathbb{D}$ (which may have empty interior, such as $K = \{1/2\}$), a $\kappa$-good
   Littlewood series $P \in \mathcal{L}_\infty$ with root $\alpha \in K$ need not admit prefix
   roots $\alpha_n \in K$; rather, as used in Claim 6
   (`main.tex:402`) and the proof
   (`main.tex:451`), $\alpha_n \in \mathbb{D}$ lies in a small disk
   $\mathbb{D}(\alpha, r_0) \subset \mathbb{D}$ around $\alpha$ (and hence in $K$ whenever
   $\alpha \in \mathrm{interior}(K)$).
2. In Claim 10 (`main.tex:630–640`), under
   `ProbabilityTheory.rademacherMeasure`, a positive-probability cylinder event of realizations $F$
   admits a root $\alpha_c \in (0, 3/4) \subset \mathbb{D}$; taking the singleton compact set
   $K = \{\alpha_c\}$ gives $K \cap \mathcal{Z}(F) = \{\alpha_c\}$ while $F_n(\alpha_c)$ and
   $F_{n+1}(\alpha_c)$ cannot both vanish, refuting unrestricted eventual equality
   $K \cap \mathcal{Z}(F_n) = \{\alpha_{1,n}, \dots, \alpha_{m,n}\}$ when $\mathcal{Z}(F)$ meets
   $\partial K$.

## Main declarations

* `Papers.arxiv_2606_25440.errataSeries`: the Littlewood series
  $P(z) = 1 - \sum_{k=1}^\infty z^k$.
* `Papers.arxiv_2606_25440.errata_counterexample_singleton_compact`: formal disproof of the
  unrestricted $\alpha_n \in K$ assertion on $K = \{1/2\} \subset \mathbb{D}$ for `errataSeries`.
* `Papers.arxiv_2606_25440.not_ae_exists_strict_compact_root_labeling`: formal disproof of the
  unrestricted compact-subset root-labeling equality in Claim 10 under
  `ProbabilityTheory.rademacherMeasure`.

## Source correspondence

- `main.tex` (`arXiv:2606.25440`):
  - Theorem 1 (L228–L230):
    `errata_counterexample_singleton_compact`.
  - Claim 10 (L630–L640):
    `not_ae_exists_strict_compact_root_labeling`.
-/

public section

namespace Papers.arxiv_2606_25440

open Filter Metric Set Topology
open scoped ENNReal

/-- The Littlewood sign sequence `(1, -1, -1, -1, ...)`, representing
$P(z) = 1 - \sum_{k=1}^\infty z^k$. -/
@[expose] def errataSeries (k : ℕ) : Bool :=
  decide (k = 0)

/-- The series `errataSeries` vanishes at $z = 1/2$. -/
theorem errataSeries_eval_half :
    littlewoodSeriesEval errataSeries (1 / 2 : ℂ) = 0 := by
  have hhalf : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  rw [littlewoodSeriesEval_eq_littlewoodExtensionEval 0 errataSeries hhalf,
    littlewoodExtensionEval_apply, littlewoodPolyEval_apply, Finset.sum_range_one]
  have htail : littlewoodSeriesEval (fun k ↦ errataSeries (k + 1)) (1 / 2 : ℂ) = -2 := by
    have hgeom : littlewoodSeriesEval (fun k ↦ errataSeries (k + 1)) (1 / 2 : ℂ) =
        -((1 : ℂ) - (1 / 2 : ℂ))⁻¹ := by
      rw [littlewoodSeriesEval_apply, ← tsum_geometric_of_norm_lt_one hhalf, ← tsum_neg]
      refine tsum_congr fun k ↦ ?_
      simp [errataSeries]
    rw [hgeom]
    norm_num
  rw [htail]
  simp only [pow_zero, mul_one, zero_add, pow_one, errataSeries, decide_true,
    littlewoodSign_true]
  norm_num

/-- Each degree-$n$ prefix of `errataSeries` evaluates to $(1/2)^n$ at $z = 1/2$. -/
theorem errataSeries_polyEval_half (n : ℕ) :
    littlewoodPolyEval n errataSeries (1 / 2 : ℂ) = (1 / 2 : ℂ) ^ n := by
  induction n with
  | zero =>
    rw [littlewoodPolyEval_apply, Finset.sum_range_one]
    simp [errataSeries]
  | succ n ih =>
    rw [littlewoodPolyEval_apply, Finset.sum_range_succ, ← littlewoodPolyEval_apply, ih]
    simp only [errataSeries, Nat.succ_ne_zero, decide_false, littlewoodSign_false]
    ring

/-- The derivative of `errataSeries` at $z = 1/2$ equals $-4$. -/
theorem errataSeries_deriv_half :
    deriv (littlewoodSeriesEval errataSeries) (1 / 2 : ℂ) = -4 := by
  have h1 := iteratedDeriv_littlewoodSeriesEval 1 errataSeries (1 / 2 : ℂ)
    (by norm_num [Metric.mem_ball])
  rw [iteratedDeriv_one] at h1
  rw [h1]
  have hsum : (∑' k : ℕ, littlewoodSign (errataSeries (k + 1)) *
      (Nat.descFactorial (k + 1) 1 : ℂ) * (1 / 2 : ℂ) ^ k) =
      -(∑' k : ℕ, ((k + 1 : ℂ) * (1 / 2 : ℂ) ^ k)) := by
    rw [← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    simp only [errataSeries, Nat.add_eq_zero_iff, one_ne_zero, and_false, decide_false,
      littlewoodSign_false, Nat.descFactorial_one, Nat.cast_add, Nat.cast_one]
    ring
  rw [hsum]
  have hderiv_geom : HasDerivAt (fun z : ℂ ↦ (1 - z)⁻¹)
      (-(-1) / ((1 - (1 / 2 : ℂ)) ^ 2)) (1 / 2 : ℂ) := by
    have hsub : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) (1 / 2 : ℂ) :=
      (hasDerivAt_id (1 / 2 : ℂ)).const_sub 1
    exact hsub.inv (by norm_num : (1 : ℂ) - 1 / 2 ≠ 0)
  have hseries_eq : ∀ᶠ z in 𝓝 (1 / 2 : ℂ),
      (∑' k : ℕ, z ^ k) = (1 - z)⁻¹ := by
    have hopen : IsOpen (Metric.ball (0 : ℂ) 1) := Metric.isOpen_ball
    filter_upwards [hopen.mem_nhds (by norm_num [Metric.mem_ball] :
      (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1)] with z hz
    simp only [Metric.mem_ball, dist_zero_right] at hz
    exact tsum_geometric_of_norm_lt_one hz
  have htsum_deriv : HasDerivAt (fun z : ℂ ↦ ∑' k : ℕ, z ^ k)
      (-(-1) / ((1 - (1 / 2 : ℂ)) ^ 2)) (1 / 2 : ℂ) :=
    hderiv_geom.congr_of_eventuallyEq hseries_eq
  have htermwise : HasDerivAt (fun z : ℂ ↦ ∑' k : ℕ, z ^ k)
      (∑' k : ℕ, ((k + 1 : ℂ) * (1 / 2 : ℂ) ^ k)) (1 / 2 : ℂ) := by
    have hball_open : IsOpen (Metric.ball (0 : ℂ) (3 / 4 : ℝ)) := Metric.isOpen_ball
    have hmem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) (3 / 4 : ℝ) := by
      norm_num [Metric.mem_ball]
    have hd : ∀ (k : ℕ) (z : ℂ), z ∈ Metric.ball (0 : ℂ) (3 / 4 : ℝ) →
        HasDerivAt (fun w : ℂ ↦ w ^ k) ((k : ℂ) * z ^ (k - 1)) z := fun k z _ ↦
      hasDerivAt_pow k z
    have hbound : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℂ) (3 / 4 : ℝ),
        ‖(k : ℂ) * z ^ (k - 1)‖ ≤ (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1) := by
      intro k z hz
      simp only [Metric.mem_ball, dist_zero_right] at hz
      rw [norm_mul, norm_natCast, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz.le _)
        (Nat.cast_nonneg k)
    have hsum_bound : Summable fun k : ℕ ↦ (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1) := by
      rw [← summable_nat_add_iff 1]
      have h0 := summable_descFactorial_mul_pow 1 (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)
      simpa [Nat.descFactorial_one] using h0
    have hsum0 : Summable fun k : ℕ ↦ ((1 / 2 : ℂ) ^ k) :=
      summable_geometric_of_norm_lt_one (by norm_num)
    have hmain := hasDerivAt_tsum_of_isPreconnected hsum_bound hball_open
      (convex_ball (0 : ℂ) (3 / 4 : ℝ)).isPreconnected hd hbound (y := (1 / 2 : ℂ)) hmem hsum0
      hmem
    have hshift : (∑' k : ℕ, ((k : ℂ) * (1 / 2 : ℂ) ^ (k - 1))) =
        ∑' k : ℕ, ((k + 1 : ℂ) * (1 / 2 : ℂ) ^ k) := by
      have hsumm : Summable fun k : ℕ ↦ ((k : ℂ) * (1 / 2 : ℂ) ^ (k - 1)) :=
        Summable.of_norm_bounded (g := fun k : ℕ ↦ (k : ℝ) * (3 / 4 : ℝ) ^ (k - 1))
          hsum_bound fun k ↦ hbound k (1 / 2 : ℂ) hmem
      rw [hsumm.tsum_eq_zero_add]
      simp
    rw [← hshift]
    exact hmain
  have heq := htermwise.unique htsum_deriv
  rw [heq]
  norm_num

/-- Counterexample showing that for $K = \{1/2\} \subset \mathbb{D}$ and
$P = \mathrm{errataSeries}$, $K$ is compact, $P$ is $1$-good with respect to $K$, and
$P(1/2) = 0$, yet for every $n \in \mathbb{N}$ there is no $\alpha_n \in K$ with
$P_n(\alpha_n) = 0$. -/
theorem errata_counterexample_singleton_compact :
    let K : Set ℂ := {(1 / 2 : ℂ)}
    IsCompact K ∧ K ⊆ Metric.ball (0 : ℂ) 1 ∧
      IsKappaGood K 1 errataSeries ∧
      (1 / 2 : ℂ) ∈ K ∧ littlewoodSeriesEval errataSeries (1 / 2 : ℂ) = 0 ∧
      ∀ n : ℕ, ¬ ∃ α_n ∈ K, littlewoodPolyEval n errataSeries α_n = 0 := by
  refine ⟨isCompact_singleton, ?_, ?_, mem_singleton _, errataSeries_eval_half, ?_⟩
  · intro z hz
    rw [mem_singleton_iff.mp hz]
    norm_num [Metric.mem_ball]
  · intro α hα _
    rw [mem_singleton_iff.mp hα, errataSeries_deriv_half]
    norm_num
  · rintro n ⟨α_n, hα_n, hzero⟩
    rw [mem_singleton_iff.mp hα_n, errataSeries_polyEval_half] at hzero
    exact pow_ne_zero n (by norm_num) hzero

private lemma exists_nonzero_root_of_cylinder {c : ℕ → Bool}
    (hc : ∀ k ∈ Finset.range 5, c k = decide (k = 0)) :
    ∃ α_c ∈ Metric.ball (0 : ℂ) 1, α_c ≠ 0 ∧ littlewoodSeriesEval c α_c = 0 := by
  let φ : ℝ → ℝ := fun r ↦ ∑' k : ℕ, ProbabilityTheory.rademacherBoolSign (c k) * r ^ k
  have hsum_geom : Summable fun k : ℕ ↦ (3 / 4 : ℝ) ^ k :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hterm_bound : ∀ (k : ℕ) {r : ℝ}, r ∈ Icc (0 : ℝ) (3 / 4) →
      ‖ProbabilityTheory.rademacherBoolSign (c k) * r ^ k‖ ≤ (3 / 4 : ℝ) ^ k := by
    intro k r hr
    rw [Real.norm_eq_abs, abs_mul, ProbabilityTheory.abs_rademacherBoolSign, one_mul,
      abs_pow, abs_of_nonneg hr.1]
    exact pow_le_pow_left₀ hr.1 hr.2 k
  have hcont : ContinuousOn φ (Icc (0 : ℝ) (3 / 4)) :=
    continuousOn_tsum (fun k ↦ (continuous_const.mul (continuous_pow k)).continuousOn)
      hsum_geom fun k r hr ↦ hterm_bound k hr
  have hφ_complex : ∀ r : ℝ, ((φ r : ℝ) : ℂ) = littlewoodSeriesEval c (r : ℂ) := fun r ↦ by
    dsimp only [φ]
    rw [Complex.ofReal_tsum, littlewoodSeriesEval_apply]
    refine tsum_congr fun k ↦ ?_
    rw [littlewoodSign_def, Complex.ofReal_mul, Complex.ofReal_pow]
  have hφ0 : φ 0 = 1 := Complex.ofReal_injective <| by
    rw [hφ_complex 0, Complex.ofReal_zero, littlewoodSeriesEval_zero, hc 0 (by simp)]
    simp
  have hφ34 : φ (3 / 4) ≤ 0 := by
    have hsumm34 : Summable fun k : ℕ ↦
        ProbabilityTheory.rademacherBoolSign (c k) * (3 / 4 : ℝ) ^ k :=
      Summable.of_norm_bounded hsum_geom fun k ↦ hterm_bound k ⟨by norm_num, le_rfl⟩
    have hsplit : φ (3 / 4) =
        (∑ k ∈ Finset.range 5, ProbabilityTheory.rademacherBoolSign (c k) * (3 / 4 : ℝ) ^ k) +
          ∑' k : ℕ, ProbabilityTheory.rademacherBoolSign (c (k + 5)) *
            (3 / 4 : ℝ) ^ (k + 5) := by
      dsimp only [φ]
      exact (hsumm34.sum_add_tsum_nat_add 5).symm
    have hpref : (∑ k ∈ Finset.range 5,
        ProbabilityTheory.rademacherBoolSign (c k) * (3 / 4 : ℝ) ^ k) = -269 / 256 := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one,
        hc 0 (by simp), hc 1 (by simp), hc 2 (by simp), hc 3 (by simp), hc 4 (by simp)]
      norm_num
    have htail : (∑' k : ℕ, ProbabilityTheory.rademacherBoolSign (c (k + 5)) *
        (3 / 4 : ℝ) ^ (k + 5)) ≤ 243 / 256 := by
      have hsumm_shift : Summable fun k : ℕ ↦
          ‖ProbabilityTheory.rademacherBoolSign (c (k + 5)) * (3 / 4 : ℝ) ^ (k + 5)‖ :=
        ((summable_nat_add_iff 5).mpr hsumm34).norm
      have h1 : (∑' k : ℕ, ProbabilityTheory.rademacherBoolSign (c (k + 5)) *
          (3 / 4 : ℝ) ^ (k + 5)) ≤
          ∑' k : ℕ, ‖ProbabilityTheory.rademacherBoolSign (c (k + 5)) *
            (3 / 4 : ℝ) ^ (k + 5)‖ :=
        (le_abs_self _).trans (norm_tsum_le_tsum_norm hsumm_shift)
      have h2 : (∑' k : ℕ, ‖ProbabilityTheory.rademacherBoolSign (c (k + 5)) *
          (3 / 4 : ℝ) ^ (k + 5)‖) = 243 / 256 := by
        have hcongr : (∑' k : ℕ, ‖ProbabilityTheory.rademacherBoolSign (c (k + 5)) *
            (3 / 4 : ℝ) ^ (k + 5)‖) =
            (3 / 4 : ℝ) ^ 5 * ∑' k : ℕ, (3 / 4 : ℝ) ^ k := by
          rw [← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, ProbabilityTheory.abs_rademacherBoolSign, one_mul,
            abs_of_nonneg (by positivity), pow_add, mul_comm]
        rw [hcongr, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
      linarith
    linarith
  have hmem0 : (0 : ℝ) ∈ φ '' Icc (0 : ℝ) (3 / 4) :=
    intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 3 / 4) hcont ⟨hφ34, by linarith⟩
  rcases hmem0 with ⟨r₀, hr₀_mem, hr₀_zero⟩
  have hr₀_ne : r₀ ≠ 0 := by
    rintro rfl
    linarith
  refine ⟨(r₀ : ℂ), ?_, Complex.ofReal_ne_zero.mpr hr₀_ne, ?_⟩
  · simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr₀_mem.1]
    linarith [hr₀_mem.2]
  · rw [← hφ_complex r₀, hr₀_zero, Complex.ofReal_zero]

/-- Disproof of the unrestricted compact-subset equality $K \cap \mathcal{Z}(F_n) =
\{\alpha_{1,n}, \dots, \alpha_{m,n}\}$ in Claim 10 (`main.tex:630–640`) under
`ProbabilityTheory.rademacherMeasure`: on a cylinder event of probability $1/32 > 0$, every
realization $F$ has a root $\alpha_c \in (0, 3/4) \subset \mathbb{D}$, and taking the singleton
compact set $K = \{\alpha_c\}$ makes $K \cap \mathcal{Z}(F) = \{\alpha_c\}$ ($m \ge 1$) while
$F_n(\alpha_c)$ and $F_{n+1}(\alpha_c)$ cannot both vanish. -/
theorem not_ae_exists_strict_compact_root_labeling :
    ¬ (∀ᵐ c ∂ProbabilityTheory.rademacherMeasure,
      ∀ (K : Set ℂ), IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
        ∃ (m : ℕ) (α : Fin m → ℂ) (α_n : ℕ → Fin m → ℂ),
          Set.range α = K ∩ {z | littlewoodSeriesEval c z = 0} ∧
          (∀ᶠ n in atTop, Set.range (α_n n) = K ∩ {z | littlewoodPolyEval n c z = 0}) ∧
          ∀ i : Fin m, Tendsto (fun n ↦ α_n n i) atTop (𝓝 (α i))) := by
  intro hae
  let p₀ : Finset.range 5 → Bool := fun k ↦ decide (k.1 = 0)
  let E : Set (ℕ → Bool) := (Finset.range 5).restrict ⁻¹' {p₀}
  have hmeas_E : ProbabilityTheory.rademacherMeasure E ≠ 0 := by
    have hmp := ProbabilityTheory.measurePreserving_restrict_rademacherMeasure (Finset.range 5)
    rw [hmp.measure_preimage (MeasurableSet.singleton p₀).nullMeasurableSet,
      ProbabilityTheory.uniformBoolCubeMeasure_singleton]
    exact ENNReal.inv_ne_zero.mpr (ENNReal.pow_ne_top (by norm_num))
  have hsub : E ⊆ {c : ℕ → Bool |
      ¬ ∀ (K : Set ℂ), IsCompact K → K ⊆ Metric.ball (0 : ℂ) 1 →
        ∃ (m : ℕ) (α : Fin m → ℂ) (α_n : ℕ → Fin m → ℂ),
          Set.range α = K ∩ {z | littlewoodSeriesEval c z = 0} ∧
          (∀ᶠ n in atTop, Set.range (α_n n) = K ∩ {z | littlewoodPolyEval n c z = 0}) ∧
          ∀ i : Fin m, Tendsto (fun n ↦ α_n n i) atTop (𝓝 (α i))} := by
    intro c hc hlabel
    have hck : ∀ k ∈ Finset.range 5, c k = decide (k = 0) := fun k hk ↦
      congr_fun (mem_singleton_iff.mp hc) ⟨k, hk⟩
    obtain ⟨α_c, hα_ball, hα_ne, hα_root⟩ := exists_nonzero_root_of_cylinder hck
    obtain ⟨m, α, α_n, hrange, hevent, _⟩ :=
      hlabel {α_c} isCompact_singleton (singleton_subset_iff.mpr hα_ball)
    have hmem_range : α_c ∈ Set.range α := by
      rw [hrange]
      exact ⟨mem_singleton α_c, hα_root⟩
    rcases hmem_range with ⟨i₀, _⟩
    have hboth := hevent.and ((tendsto_add_atTop_nat 1).eventually hevent)
    obtain ⟨n, hn, hn1⟩ := hboth.exists
    have hpoly_n : littlewoodPolyEval n c α_c = 0 := by
      have hi : α_n n i₀ ∈ ({α_c} : Set ℂ) ∩ {z | littlewoodPolyEval n c z = 0} := by
        rw [← hn]
        exact mem_range_self i₀
      rcases hi with ⟨h1, h2⟩
      rwa [mem_singleton_iff.mp h1] at h2
    have hpoly_n1 : littlewoodPolyEval (n + 1) c α_c = 0 := by
      have hi : α_n (n + 1) i₀ ∈
          ({α_c} : Set ℂ) ∩ {z | littlewoodPolyEval (n + 1) c z = 0} := by
        rw [← hn1]
        exact mem_range_self i₀
      rcases hi with ⟨h1, h2⟩
      rwa [mem_singleton_iff.mp h1] at h2
    have hstep : littlewoodSign (c (n + 1)) * α_c ^ (n + 1) = 0 := by
      rw [littlewoodPolyEval_apply, Finset.sum_range_succ, ← littlewoodPolyEval_apply,
        hpoly_n, zero_add] at hpoly_n1
      exact hpoly_n1
    have hsign_ne : littlewoodSign (c (n + 1)) ≠ 0 := by
      intro h0
      have hn0 := congr_arg norm h0
      simp only [norm_littlewoodSign, norm_zero, one_ne_zero] at hn0
    exact mul_ne_zero hsign_ne (pow_ne_zero (n + 1) hα_ne) hstep
  exact hmeas_E (MeasureTheory.measure_mono_null hsub (MeasureTheory.ae_iff.mp hae))

end Papers.arxiv_2606_25440
