module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vedat Levi Alev, Uriya A. First,
   "Hypergraph Samplers: Typical and Worst Case Behavior", arXiv:2601.20039,
   https://arxiv.org/abs/2601.20039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2601_20039.Defs
public import TauCeti.Probability.Distributions.Hypergeometric.Basic

import PaperLib.Probability.Distributions.HypergeometricBinomialTV
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Factorial.BigOperators
import TauCeti.Probability.Distributions.Hypergeometric.Sampling
import TauCeti.Probability.Distributions.Hypergeometric.Symmetry
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Discrete Probability Preliminaries and Typical-Case Hit-Count Variance Bounds

Formalization of §1.2 (`IsSampler.isChernoffSampler`), §2.1 (`fac:andrei`, `fac:pafnuty`,
`fac:chernoff`, and the upper bound of `thm:binhyp`), and the core variance and Chebyshev
machinery of §3 (`cl:tent`, `lem:hypg`, `cor:event-bd`) from Vedat Levi Alev and Uriya A. First,
*Hypergraph Samplers: Typical and Worst Case Behavior* (`arXiv:2601.20039`).

## Main declarations

- `IsSampler.isChernoffSampler`: sampler-to-Chernoff-sampler implication.
- `discrete_markov_ineq`, `discrete_chebyshev_ineq`, `binomial_chernoff_gt_le`,
  `hypergeometric_chernoff_gt_le`, `distTV_hypergeometric_binomial_le`: §2.1 discrete probability
  facts and normalized Ehm–Künsch upper bound.
- `hypgC`, `hypgC'`, `distA`, `distB`, `chernoffA`, `chernoffB`, `corThm0Const`: explicit
  typical-case constants.
- `expectation_edgesWithHits_div`, `expectation_edgesWithHits_div_eq_choose`,
  `variance_edgesWithHits_div_le_tent`, `variance_edgesWithHits_div_le`,
  `prob_abs_hitsLaw_sub_ge_le`: exact first moment, repaired second-moment variance bound, and
  pointwise Chebyshev concentration for `|E_r(A)| / |E|`.

## Source correspondence

`main.tex` (`arXiv:2601.20039`):
- `\label{eq:eps_sampler}`, `\label{eq:chernoff_show}` (§1.2): `IsSampler.isChernoffSampler`.
- `\label{fac:andrei}`, `\label{thm:binhyp}` (§2.1):
  `discrete_markov_ineq`, `discrete_chebyshev_ineq`, `binomial_chernoff_gt_le`,
  `hypergeometric_chernoff_gt_le`, `distTV_hypergeometric_binomial_le`.
- `\label{cl:tent}` (§3.3): `variance_edgesWithHits_div_le_tent`.
- `\label{lem:hypg}` (§3, §3.3): `hypgC`, `hypgC'`, `expectation_edgesWithHits_div`,
  `expectation_edgesWithHits_div_eq_choose`, `variance_edgesWithHits_div_le`.
- `\label{cor:event-bd}` (§3): `prob_abs_hitsLaw_sub_ge_le`.

## Formalization notes

In `\label{cl:tent}`, and `\label{cor:event-bd}` of `arXiv:2601.20039`, the
count of hyperedges intersecting a fixed `k`-edge `e` includes `f = e` (`≤ k * D`), so
`(D - 1) / |E|` is repaired to `D / |E|`. See `Papers/arxiv_2601_20039/README.md`.
-/

public section

namespace Papers.arxiv_2601_20039

open MeasureTheory ProbabilityTheory
open scoped Finset ENNReal

noncomputable section

/-! ### Section 1: Sampler-to-Chernoff-sampler bridge and discrete probability facts -/

section SamplerAndPrelimFacts

variable {V E : Type*}

/-- Every `(ε, p)`-sampler on a multi-hypergraph with at least one edge is an
`(ε, p)`-Chernoff sampler. -/
theorem IsSampler.isChernoffSampler [DecidableEq V] {H : MultiHypergraph V E} {k : ℕ} {ε : ℝ}
    {p : unitInterval} (hE : H.edges.Nonempty) (hsamp : IsSampler H k ε p) :
    IsChernoffSampler H k ε (p : ℝ) := by
  intro η hη0 _ A hAsub hAcard
  have : IsProbabilityMeasure (hitsLaw H A) := isProbabilityMeasure_hitsLaw H A hE
  let S : Set ℕ := {j : ℕ | (k : ℝ) * η ≤ |(j : ℝ) - (p : ℝ) * (k : ℝ)|}
  have htv := abs_measureReal_sub_le_distTV (hitsLaw H A) (ProbabilityTheory.binomial k p) S
  have hbin : (ProbabilityTheory.binomial k p).real S ≤ 2 * Real.exp (-2 * (k : ℝ) * η ^ 2) := by
    simpa [S, mul_comm (p : ℝ) (k : ℝ)] using
      PaperLib.ProbabilityTheory.binomial_real_abs_sub_ge_le_exp k p hη0.le
  linarith [(le_abs_self _).trans (htv.trans (hsamp A hAsub hAcard))]

/-- Markov's inequality for nonnegative real-valued random variables: `P[X > t] ≤ E[X] / t` for
every `t > 0`. -/
theorem discrete_markov_ineq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X μ)
    {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < X ω} ≤ (∫ ω, X ω ∂μ) / t := by
  have hsub : {ω | t < X ω} ⊆ {ω | t ≤ X ω} := fun _ hω ↦ le_of_lt (Set.mem_ofPred.mp hω)
  have hmono : μ.real {ω | t < X ω} ≤ μ.real {ω | t ≤ X ω} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hX_nn) hX_int t
  exact hmono.trans ((le_div_iff₀ ht).mpr (by linarith))

/-- Chebyshev's inequality for square-integrable real-valued random variables:
`P[|X - E[X]| > t] ≤ Var(X) / t²` for every `t > 0`. -/
theorem discrete_chebyshev_ineq {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : MemLp X 2 μ) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t < |X ω - ∫ ω', X ω' ∂μ|} ≤ ProbabilityTheory.variance X μ / t ^ 2 := by
  have hsub : {ω | t < |X ω - ∫ ω', X ω' ∂μ|} ⊆ {ω | t ≤ |X ω - ∫ ω', X ω' ∂μ|} :=
    fun _ hω ↦ le_of_lt (Set.mem_ofPred.mp hω)
  have hmono : μ.real {ω | t < |X ω - ∫ ω', X ω' ∂μ|} ≤ μ.real {ω | t ≤ |X ω - ∫ ω', X ω' ∂μ|} :=
    measureReal_mono hsub (measure_ne_top μ _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ProbabilityTheory.meas_ge_le_variance_div_sq hX ht)
  rw [ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _))]
    at hreal
  exact hmono.trans hreal

/-- Two-sided additive Hoeffding–Chernoff bound for the binomial distribution `Bin(k, p)`:
`P[|X - p k| > k η] ≤ 2 exp(-2 k η²)` for all `η > 0`. -/
theorem binomial_chernoff_gt_le (k : ℕ) (p : unitInterval) {η : ℝ} (hη : 0 < η) :
    (ProbabilityTheory.binomial k p).real {j : ℕ | (k : ℝ) * η < |(j : ℝ) - (p : ℝ) * (k : ℝ)|} ≤
      2 * Real.exp (-2 * (k : ℝ) * η ^ 2) := by
  simpa [mul_comm (p : ℝ) (k : ℝ)] using
    PaperLib.ProbabilityTheory.binomial_real_abs_sub_gt_le_exp k p hη.le

/-- Two-sided additive Hoeffding–Chernoff bound for the hypergeometric distribution `Hyp(n, m, k)`
with `m = p * n`: `P[|X - p k| > k η] ≤ 2 exp(-2 k η²)` for all `η > 0`. -/
theorem hypergeometric_chernoff_gt_le {n m k : ℕ} {p η : ℝ} (hm : m ≤ n) (hk : k ≤ n)
    (hn : 0 < n) (hmp : (m : ℝ) = p * (n : ℝ)) (hη : 0 < η) :
    (TauCeti.Probability.hypergeometricMeasure n m k).real
        {j : ℕ | (k : ℝ) * η < |(j : ℝ) - p * (k : ℝ)|} ≤
      2 * Real.exp (-2 * (k : ℝ) * η ^ 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp_div : (m : ℝ) / (n : ℝ) = p := by rw [hmp, mul_div_cancel_right₀ _ hn_ne]
  simpa [hp_div, mul_comm p (k : ℝ)] using
    PaperLib.ProbabilityTheory.hypergeometricMeasure_real_abs_sub_gt_le_exp hm hk hη.le

/-- Normalized total-variation upper bound between `Hyp(n, m, k)` and `Bin(k, p)` for `p = m / n`:
`distTV (hypergeometricMeasure n m k) (binomial k p) ≤ (k - 1) / (n - 1)`. -/
theorem distTV_hypergeometric_binomial_le {n m k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hmn : m ≤ n) (hn2 : 2 ≤ n) (p : unitInterval) (hp : (p : ℝ) = (m : ℝ) / (n : ℝ)) :
    distTV (TauCeti.Probability.hypergeometricMeasure n m k) (ProbabilityTheory.binomial k p) ≤
      ((k : ℝ) - 1) / ((n : ℝ) - 1) := by
  rw [distTV_def]
  have h := PaperLib.ProbabilityTheory.tvDist_hypergeometricMeasure_binomial_le hk hkn hmn hn2 p hp
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

end SamplerAndPrelimFacts

/-! ### Section 2: Typical-case constants -/

section Constants

/-- First variance constant `C_{lem:hypg}(k, r, p)` from the main typical-case variance lemma. -/
def hypgC (k r : ℕ) (p : ℝ) : ℝ :=
  2 * Real.exp 1 * (k.choose r : ℝ) ^ 2 * p ^ (2 * r) * (1 - p) ^ (2 * (k - r)) *
    (k : ℝ) * (((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ))

lemma hypgC_def (k r : ℕ) (p : ℝ) :
    hypgC k r p = 2 * Real.exp 1 * (k.choose r : ℝ) ^ 2 * p ^ (2 * r) *
      (1 - p) ^ (2 * (k - r)) * (k : ℝ) * (((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ)) := by rfl

/-- Second variance constant `C'_{lem:hypg}(k, r, p)` from the main typical-case variance lemma. -/
def hypgC' (k r : ℕ) (p : ℝ) : ℝ :=
  p ^ r * (1 - p) ^ (k - r) * (13 / 10 : ℝ) * (k : ℝ) * (k.choose r : ℝ)

lemma hypgC'_def (k r : ℕ) (p : ℝ) :
    hypgC' k r p = p ^ r * (1 - p) ^ (k - r) * (13 / 10 : ℝ) * (k : ℝ) * (k.choose r : ℝ) := by
  rfl

/-- First total-variation constant `a_{thm:dist}(k, p)` for typical hypergeometric convergence. -/
def distA (k : ℕ) (p : ℝ) : ℝ :=
  (Real.exp 1 / 2) * (k : ℝ) * ((k : ℝ) + 1) ^ 2 * (((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ))

lemma distA_def (k : ℕ) (p : ℝ) :
    distA k p = (Real.exp 1 / 2) * (k : ℝ) * ((k : ℝ) + 1) ^ 2 *
      (((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ)) := by rfl

/-- Second total-variation constant `b_{thm:dist}(k)` for typical hypergeometric convergence. -/
def distB (k : ℕ) : ℝ := (13 / 40 : ℝ) * (k : ℝ) * ((k : ℝ) + 1) ^ 2

lemma distB_def (k : ℕ) : distB k = (13 / 40 : ℝ) * (k : ℝ) * ((k : ℝ) + 1) ^ 2 := by rfl

/-- First typical-Chernoff constant `a_{thm:chernoff}(k, p, η)`. -/
def chernoffA (k : ℕ) (p η : ℝ) : ℝ := 16 * distA k p * Real.exp (-4 * (k : ℝ) * η ^ 2)

lemma chernoffA_def (k : ℕ) (p η : ℝ) :
    chernoffA k p η = 16 * distA k p * Real.exp (-4 * (k : ℝ) * η ^ 2) := by rfl

/-- Second typical-Chernoff constant `b_{thm:chernoff}(k, η)`. -/
def chernoffB (k : ℕ) (η : ℝ) : ℝ := 8 * distB k * Real.exp (-2 * (k : ℝ) * η ^ 2)

lemma chernoffB_def (k : ℕ) (η : ℝ) :
    chernoffB k η = 8 * distB k * Real.exp (-2 * (k : ℝ) * η ^ 2) := by rfl

/-- Absolute constant `C_{cor:thm0} = 114` for typical disjointness and confinement bounds. -/
def corThm0Const : ℝ := 114

lemma corThm0Const_def : corThm0Const = 114 := by rfl

/-- `distA k p` is nonnegative for `1 ≤ k` and `p ∈ (0, 1)`. -/
lemma distA_nonneg {k : ℕ} {p : ℝ} (hk : 1 ≤ k) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ distA k p := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have : 0 ≤ ((k : ℝ) - 1) / (p * (1 - p)) + 4 * (k : ℝ) := by
    linarith [div_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith) (mul_pos hp0 hq).le]
  rw [distA_def]; positivity

/-- `distB k` is nonnegative for all `k`. -/
lemma distB_nonneg (k : ℕ) : 0 ≤ distB k := by rw [distB_def]; positivity

end Constants

/-! ### Section 3: Exact expectation, variance bound, and pointwise Chebyshev concentration -/

section VarianceAndPointwise

variable {V E : Type*}

/-- Real probability under `uniformOn s` equals filtered cardinality divided by `#s`. -/
lemma uniformOn_finset_real_eq_card_div {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (s : Finset α) (S : Set α) :
    (ProbabilityTheory.uniformOn (s : Set α)).real S =
      (@Finset.card α (@Finset.filter α (· ∈ S) (Classical.decPred _) s) : ℝ) / (#s : ℝ) := by
  classical
  rw [Measure.real, ← ProbabilityTheory.uniformOn_inter_self s.finite_toSet]
  have hinter : (s : Set α) ∩ S = ((s.filter (· ∈ S) : Finset α) : Set α) := by ext x; simp
  rw [hinter, ProbabilityTheory.uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _), ENNReal.toReal_div]; simp

/-- Average over `m`-subsets `A ⊆ U` of the indicator `#(A ∩ t) = r` equals the hypergeometric
point mass `(hypergeometricMeasure #U m #t).real {r}`. -/
lemma avg_indicator_card_inter_eq [DecidableEq V] (U t : Finset V) (ht : t ⊆ U) (m r : ℕ) :
    (#(U.powersetCard m) : ℝ)⁻¹ *
        ∑ A ∈ U.powersetCard m, (if #(A ∩ t) = r then (1 : ℝ) else 0) =
      (TauCeti.Probability.hypergeometricMeasure #U m #t).real {r} := by
  let _ : MeasurableSpace (Finset V) := ⊤
  have : MeasurableSingletonClass (Finset V) := ⟨fun _ ↦ trivial⟩
  set s : Finset (Finset V) := U.powersetCard m
  have hcard : ∑ A ∈ s, (if #(A ∩ t) = r then (1 : ℝ) else 0) =
      (#(s.filter fun A ↦ #(A ∩ t) = r) : ℝ) := by rw [Finset.card_filter]; push_cast; rfl
  rw [hcard, ← div_eq_inv_mul]
  have hmap := Finset.measureReal_map_uniformOn_finset_apply s (fun A ↦ #(A ∩ t))
    (measurableSet_singleton r)
  rw [Finset.map_card_inter_uniformOn_powersetCard, Finset.inter_eq_right.mpr ht,
    TauCeti.Probability.hypergeometricMeasure_comm] at hmap
  simpa [Set.mem_singleton_iff] using hmap.symm

private lemma card_filter_powersetCard_inter_disjoint [DecidableEq V] {U e f : Finset V}
    {m r : ℕ} (he : e ⊆ U) (hf : f ⊆ U) (hdisj : Disjoint e f) (h2r : 2 * r ≤ m) :
    #((U.powersetCard m).filter fun A ↦ #(A ∩ e) = r ∧ #(A ∩ f) = r) =
      (#e).choose r * (#f).choose r * (#(U \ (e ∪ f))).choose (m - 2 * r) := by
  have hcard :
      #((U.powersetCard m).filter fun A ↦ #(A ∩ e) = r ∧ #(A ∩ f) = r) =
        #((e.powersetCard r ×ˢ f.powersetCard r) ×ˢ (U \ (e ∪ f)).powersetCard (m - 2 * r)) := by
    refine Finset.card_nbij' (fun A ↦ ((A ∩ e, A ∩ f), A \ (e ∪ f)))
      (fun p ↦ p.1.1 ∪ p.1.2 ∪ p.2) ?_ ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA
      rcases hA with ⟨⟨hAU, hAm⟩, hAe, hAf⟩
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
      have hdisjA : Disjoint (A ∩ e) (A ∩ f) :=
        hdisj.mono Finset.inter_subset_right Finset.inter_subset_right
      have hinter : #(A ∩ (e ∪ f)) = 2 * r := by
        rw [Finset.inter_union_distrib_left, Finset.card_union_of_disjoint hdisjA, hAe, hAf]; omega
      have := Finset.card_sdiff_add_card_inter A (e ∪ f)
      exact ⟨⟨⟨Finset.inter_subset_right, hAe⟩, ⟨Finset.inter_subset_right, hAf⟩⟩,
        ⟨Finset.sdiff_subset_sdiff hAU Finset.Subset.rfl, by omega⟩⟩
    · rintro ⟨⟨a, b⟩, c⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨⟨hae, har⟩, ⟨hbf, hbr⟩⟩, ⟨hcU, hcm⟩⟩
      have hab : Disjoint a b := hdisj.mono hae hbf
      have hce : Disjoint c e := Finset.disjoint_of_subset_left hcU
        (Finset.sdiff_disjoint.mono_right Finset.subset_union_left)
      have hcf : Disjoint c f := Finset.disjoint_of_subset_left hcU
        (Finset.sdiff_disjoint.mono_right Finset.subset_union_right)
      have habc : Disjoint (a ∪ b) c :=
        Finset.disjoint_union_left.mpr ⟨hce.symm.mono_left hae, hcf.symm.mono_left hbf⟩
      have hint_e : (a ∪ b ∪ c) ∩ e = a := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        grind [Finset.disjoint_left.mp hdisj, Finset.disjoint_left.mp hce]
      have hint_f : (a ∪ b ∪ c) ∩ f = b := by
        ext x; simp only [Finset.mem_inter, Finset.mem_union]
        grind [Finset.disjoint_left.mp hdisj, Finset.disjoint_left.mp hcf]
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, hint_e, hint_f]
      refine ⟨⟨Finset.union_subset (Finset.union_subset (hae.trans he) (hbf.trans hf))
        (hcU.trans Finset.sdiff_subset), ?_⟩, har, hbr⟩
      rw [Finset.card_union_of_disjoint habc, Finset.card_union_of_disjoint hab, har, hbr, hcm]
      omega
    · intro A _; ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    · rintro ⟨⟨a, b⟩, c⟩ hp
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard] at hp
      rcases hp with ⟨⟨⟨hae, _⟩, ⟨hbf, _⟩⟩, ⟨hcU, _⟩⟩
      have hce : Disjoint c e := Finset.disjoint_of_subset_left hcU
        (Finset.sdiff_disjoint.mono_right Finset.subset_union_left)
      have hcf : Disjoint c f := Finset.disjoint_of_subset_left hcU
        (Finset.sdiff_disjoint.mono_right Finset.subset_union_right)
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> ext x <;>
        simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_union] <;>
        grind [Finset.disjoint_left.mp hdisj, Finset.disjoint_left.mp hce,
          Finset.disjoint_left.mp hcf]
  simpa only [Finset.card_product, Finset.card_powersetCard, mul_assoc] using hcard

private lemma card_intersecting_edges_le [DecidableEq V] {H : MultiHypergraph V E} {k D : ℕ}
    (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D) {e : E} (he : e ∈ H.edges) :
    #(H.edges.filter fun f ↦ (H.inc e ∩ H.inc f).Nonempty) ≤ k * D := by
  classical
  have hsub : H.edges.filter (fun f ↦ (H.inc e ∩ H.inc f).Nonempty) ⊆
      (H.inc e).biUnion (fun v ↦ H.incEdges v) := fun f hf ↦ by
    rcases Finset.mem_filter.mp hf with ⟨hfE, ⟨v, hv⟩⟩
    rcases Finset.mem_inter.mp hv with ⟨hve, hvf⟩
    exact Finset.mem_biUnion.mpr ⟨v, hve, MultiHypergraph.mem_incEdges_iff.mpr ⟨hfE, hvf⟩⟩
  calc #(H.edges.filter fun f ↦ (H.inc e ∩ H.inc f).Nonempty)
      ≤ #((H.inc e).biUnion fun v ↦ H.incEdges v) := Finset.card_le_card hsub
    _ ≤ ∑ v ∈ H.inc e, #(H.incEdges v) := Finset.card_biUnion_le
    _ = ∑ v ∈ H.inc e, H.degree v := Finset.sum_congr rfl fun _ _ ↦ (H.degree_def _).symm
    _ ≤ ∑ _v ∈ H.inc e, D := Finset.sum_le_sum fun v hv ↦ hdeg v (H.inc_subset_verts he hv)
    _ = k * D := by rw [Finset.sum_const, smul_eq_mul, hunif e he]

/-- Exact expectation of `|E_r(A)| / |E|` over a uniformly random `m`-element vertex subset `A`
of a `k`-uniform multi-hypergraph `H`: it equals the hypergeometric probability mass at `r`. -/
theorem expectation_edgesWithHits_div [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k m : ℕ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (r : ℕ) :
    ∫ A, (#(edgesWithHits H A r) : ℝ) / (#H.edges : ℝ)
        ∂ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V)) =
      (TauCeti.Probability.hypergeometricMeasure #H.verts m k).real {r} := by
  classical
  have hEne : (#H.edges : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hE)
  rw [Finset.integral_uniformOn_finset, smul_eq_mul]
  have hinner : ∀ A : Finset V, (#(edgesWithHits H A r) : ℝ) / (#H.edges : ℝ) =
      (#H.edges : ℝ)⁻¹ * ∑ e ∈ H.edges, (if #(A ∩ H.inc e) = r then (1 : ℝ) else 0) := fun A ↦ by
    rw [div_eq_inv_mul, edgesWithHits_def, Finset.card_filter]; congr 1; push_cast
    exact Finset.sum_congr rfl fun e _ ↦ by rw [Finset.inter_comm]
  simp_rw [hinner, ← Finset.mul_sum]; rw [mul_left_comm, Finset.sum_comm, Finset.mul_sum]
  have hterm : ∀ e ∈ H.edges, (#(H.verts.powersetCard m) : ℝ)⁻¹ *
        ∑ A ∈ H.verts.powersetCard m, (if #(A ∩ H.inc e) = r then (1 : ℝ) else 0) =
      (TauCeti.Probability.hypergeometricMeasure #H.verts m k).real {r} := fun e he ↦ by
    rw [avg_indicator_card_inter_eq H.verts (H.inc e) (H.inc_subset_verts he) m r, hunif e he]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hEne, one_mul]

/-- Explicit binomial-coefficient form of `expectation_edgesWithHits_div` for `r ≤ m`. -/
theorem expectation_edgesWithHits_div_eq_choose [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k m r : ℕ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hr : r ≤ m) :
    ∫ A, (#(edgesWithHits H A r) : ℝ) / (#H.edges : ℝ)
        ∂ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V)) =
      ((k.choose r : ℝ) * ((#H.verts - k).choose (m - r) : ℝ)) / ((#H.verts).choose m : ℝ) := by
  obtain ⟨e₀, he₀⟩ := hE
  have hk_le : k ≤ #H.verts := hunif e₀ he₀ ▸ Finset.card_le_card (H.inc_subset_verts he₀)
  rw [expectation_edgesWithHits_div ⟨e₀, he₀⟩ hunif r,
    TauCeti.Probability.hypergeometricMeasure_comm,
    TauCeti.Probability.hypergeometricMeasure_real_singleton hk_le r, ite_eq_left_iff.mpr
      (fun hnot ↦ absurd hr hnot)]

/-- Second-moment upper bound on the variance of `|E_r(A)| / |E|` over uniformly random
`m`-element subsets `A` of a `k`-uniform hypergraph with maximum degree at most `D`, using the
repaired intersecting-edge count `k * D` (which accounts for self-intersection `f = e`). -/
theorem variance_edgesWithHits_div_le_tent [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k D m r : ℕ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D)
    (h2r : 2 * r ≤ m) (hm : m ≤ #H.verts) :
    ProbabilityTheory.variance (fun A ↦ (#(edgesWithHits H A r) : ℝ) / (#H.edges : ℝ))
        (ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))) ≤
      (k.choose r : ℝ) ^ 2 *
          ((((#H.verts - 2 * k).choose (m - 2 * r) : ℝ) / ((#H.verts).choose m : ℝ)) -
            (((#H.verts - k).choose (m - r) : ℝ) / ((#H.verts).choose m : ℝ)) ^ 2) +
        (k * D : ℝ) / (#H.edges : ℝ) * (k.choose r : ℝ) *
          (((#H.verts - k).choose (m - r) : ℝ) / ((#H.verts).choose m : ℝ)) := by
  classical
  set s : Finset (Finset V) := H.verts.powersetCard m
  set μ : Measure (Finset V) := ProbabilityTheory.uniformOn (s : Set (Finset V))
  set Y : Finset V → ℝ := fun A ↦ (#(edgesWithHits H A r) : ℝ) / (#H.edges : ℝ)
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn s.finite_toSet
      (Finset.powersetCard_nonempty.mpr hm)
  have hY_memLp : MemLp Y 2 μ :=
    (memLp_two_iff_integrable_sq (Finset.aemeasurable_uniformOn_finset s Y).aestronglyMeasurable).2
      (Finset.integrable_uniformOn_finset s _)
  have hEpos : (0 : ℝ) < (#H.edges : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hE)
  have hr : r ≤ m := by omega
  have hmean : ∫ A, Y A ∂μ =
      (k.choose r : ℝ) * (((#H.verts - k).choose (m - r) : ℝ) / ((#H.verts).choose m : ℝ)) := by
    rw [expectation_edgesWithHits_div_eq_choose hE hunif hr, mul_div_assoc]
  rw [ProbabilityTheory.variance_eq_sub hY_memLp]
  have hsq : ∫ A, (Y ^ 2) A ∂μ =
      ((#H.edges : ℝ) ^ 2)⁻¹ * ∑ e ∈ H.edges, ∑ f ∈ H.edges, (#s : ℝ)⁻¹ * ∑ A ∈ s,
        (if #(A ∩ H.inc e) = r ∧ #(A ∩ H.inc f) = r then (1 : ℝ) else 0) := by
    rw [Finset.integral_uniformOn_finset, smul_eq_mul]
    have hY2 : ∀ A : Finset V, (Y ^ 2) A = ((#H.edges : ℝ) ^ 2)⁻¹ * ∑ e ∈ H.edges, ∑ f ∈ H.edges,
        (if #(A ∩ H.inc e) = r ∧ #(A ∩ H.inc f) = r then (1 : ℝ) else 0) := fun A ↦ by
      simp only [Pi.pow_apply, Y, div_eq_inv_mul, edgesWithHits_def, Finset.card_filter]
      rw [mul_pow, inv_pow]; congr 1; push_cast; rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.inter_comm (H.inc e) A, Finset.inter_comm (H.inc f) A]
      by_cases he : #(A ∩ H.inc e) = r <;> by_cases hf : #(A ∩ H.inc f) = r <;> simp [he, hf]
    simp_rw [hY2, ← Finset.mul_sum]; rw [mul_left_comm]
    refine congrArg (fun z : ℝ ↦ ((#H.edges : ℝ) ^ 2)⁻¹ * ((#s : ℝ)⁻¹ * z)) ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hsq]
  have hsplit : ∀ e ∈ H.edges,
      ∑ f ∈ H.edges, (#s : ℝ)⁻¹ * ∑ A ∈ s,
          (if #(A ∩ H.inc e) = r ∧ #(A ∩ H.inc f) = r then (1 : ℝ) else 0) ≤
        (#H.edges : ℝ) * ((k.choose r : ℝ) ^ 2 *
          (((#H.verts - 2 * k).choose (m - 2 * r) : ℝ) / ((#H.verts).choose m : ℝ))) +
        (k * D : ℝ) * ((k.choose r : ℝ) *
          (((#H.verts - k).choose (m - r) : ℝ) / ((#H.verts).choose m : ℝ))) := fun e he ↦ by
    let P : E → Prop := fun f ↦ (H.inc e ∩ H.inc f).Nonempty
    rw [← Finset.sum_filter_add_sum_filter_not H.edges P]
    have hk_le : k ≤ #H.verts := hunif e he ▸ Finset.card_le_card (H.inc_subset_verts he)
    have hsingle : (#s : ℝ)⁻¹ * ∑ A ∈ s, (if #(A ∩ H.inc e) = r then (1 : ℝ) else 0) =
        (k.choose r : ℝ) *
          (((#H.verts - k).choose (m - r) : ℝ) / ((#H.verts).choose m : ℝ)) := by
      rw [avg_indicator_card_inter_eq H.verts (H.inc e) (H.inc_subset_verts he) m r, hunif e he,
        TauCeti.Probability.hypergeometricMeasure_comm,
        TauCeti.Probability.hypergeometricMeasure_real_singleton hk_le r,
        ite_eq_left_iff.mpr (fun hnot ↦ absurd hr hnot), mul_div_assoc]
    have h_inter : ∑ f ∈ H.edges.filter P, (#s : ℝ)⁻¹ * ∑ A ∈ s,
          (if #(A ∩ H.inc e) = r ∧ #(A ∩ H.inc f) = r then (1 : ℝ) else 0) ≤
        (k * D : ℝ) * ((k.choose r : ℝ) *
          (((#H.verts - k).choose (m - r) : ℝ) / ((#H.verts).choose m : ℝ))) := by
      refine (Finset.sum_le_sum fun f _ ↦ (mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun A _ ↦ by
          by_cases h1 : #(A ∩ H.inc e) = r <;> by_cases h2 : #(A ∩ H.inc f) = r <;> simp [h1, h2])
        (inv_nonneg.mpr (Nat.cast_nonneg _))).trans_eq hsingle).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_intersecting_edges_le hunif hdeg he) (by positivity)
    have h_disj : ∑ f ∈ H.edges.filter (fun f ↦ ¬ P f), (#s : ℝ)⁻¹ * ∑ A ∈ s,
          (if #(A ∩ H.inc e) = r ∧ #(A ∩ H.inc f) = r then (1 : ℝ) else 0) ≤
        (#H.edges : ℝ) * ((k.choose r : ℝ) ^ 2 *
          (((#H.verts - 2 * k).choose (m - 2 * r) : ℝ) / ((#H.verts).choose m : ℝ))) := by
      have heq : ∀ f ∈ H.edges.filter (fun f ↦ ¬ P f), (#s : ℝ)⁻¹ * ∑ A ∈ s,
            (if #(A ∩ H.inc e) = r ∧ #(A ∩ H.inc f) = r then (1 : ℝ) else 0) =
          (k.choose r : ℝ) ^ 2 *
            (((#H.verts - 2 * k).choose (m - 2 * r) : ℝ) / ((#H.verts).choose m : ℝ)) := by
        intro f hf
        rcases Finset.mem_filter.mp hf with ⟨hfE, hnotP⟩
        have hdisj_ef : Disjoint (H.inc e) (H.inc f) :=
          Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnotP)
        have hsdiff : #(H.verts \ (H.inc e ∪ H.inc f)) = #H.verts - 2 * k := by
          rw [Finset.card_sdiff_of_subset
              (Finset.union_subset (H.inc_subset_verts he) (H.inc_subset_verts hfE)),
            Finset.card_union_of_disjoint hdisj_ef, hunif e he, hunif f hfE, two_mul]
        rw [show ∑ A ∈ s, (if #(A ∩ H.inc e) = r ∧ #(A ∩ H.inc f) = r then (1 : ℝ) else 0) =
            (#(s.filter fun A ↦ #(A ∩ H.inc e) = r ∧ #(A ∩ H.inc f) = r) : ℝ) by
          rw [Finset.card_filter]; push_cast; rfl,
          card_filter_powersetCard_inter_disjoint (H.inc_subset_verts he) (H.inc_subset_verts hfE)
            hdisj_ef h2r, hunif e he, hunif f hfE, hsdiff,
          show #s = (#H.verts).choose m from Finset.card_powersetCard m H.verts]
        push_cast; ring
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))) (by positivity)
    linarith
  have hle := Finset.sum_le_sum hsplit
  rw [Finset.sum_const, nsmul_eq_mul] at hle
  have hsum_all :
      ((#H.edges : ℝ) ^ 2)⁻¹ * ∑ e ∈ H.edges, ∑ f ∈ H.edges, (#s : ℝ)⁻¹ * ∑ A ∈ s,
          (if #(A ∩ H.inc e) = r ∧ #(A ∩ H.inc f) = r then (1 : ℝ) else 0) ≤
        (k.choose r : ℝ) ^ 2 *
          (((#H.verts - 2 * k).choose (m - 2 * r) : ℝ) / ((#H.verts).choose m : ℝ)) +
        (k * D : ℝ) / (#H.edges : ℝ) * (k.choose r : ℝ) *
          (((#H.verts - k).choose (m - r) : ℝ) / ((#H.verts).choose m : ℝ)) :=
    (mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ ((#H.edges : ℝ) ^ 2)⁻¹)).trans_eq
      (by field_simp [hEpos.ne'])
  rw [hmean]
  have hmean_sq :
      (k.choose r : ℝ) ^ 2 *
          (((#H.verts - k).choose (m - r) : ℝ) / ((#H.verts).choose m : ℝ)) ^ 2 =
        ((k.choose r : ℝ) *
          (((#H.verts - k).choose (m - r) : ℝ) / ((#H.verts).choose m : ℝ))) ^ 2 := by ring
  linarith [hsum_all, hmean_sq]

private lemma choose_sub_mul_descFactorial_eq {n m k' r' s' : ℕ}
    (hk' : r' + s' = k') (hr' : r' ≤ m) (hs' : s' ≤ n - m) (hm : m ≤ n) :
    (n - k').choose (m - r') * n.descFactorial k' =
      n.choose m * m.descFactorial r' * (n - m).descFactorial s' := by
  have hkn : k' ≤ n := by omega
  have hmr_le : m - r' ≤ n - k' := by omega
  have hsub : (n - k') - (m - r') = (n - m) - s' := by omega
  refine Nat.eq_of_mul_eq_mul_right
    (Nat.mul_pos (Nat.factorial_pos (m - r')) (Nat.factorial_pos ((n - m) - s'))) ?_
  calc (n - k').choose (m - r') * n.descFactorial k' *
          (Nat.factorial (m - r') * Nat.factorial ((n - m) - s'))
      = ((n - k').choose (m - r') * Nat.factorial (m - r') *
          Nat.factorial ((n - k') - (m - r'))) * n.descFactorial k' := by rw [hsub]; ring
    _ = Nat.factorial (n - k') * n.descFactorial k' := by
          rw [Nat.choose_mul_factorial_mul_factorial hmr_le]
    _ = Nat.factorial n := Nat.factorial_mul_descFactorial hkn
    _ = n.choose m * Nat.factorial m * Nat.factorial (n - m) :=
          (Nat.choose_mul_factorial_mul_factorial hm).symm
    _ = n.choose m * (Nat.factorial (m - r') * m.descFactorial r') *
          (Nat.factorial ((n - m) - s') * (n - m).descFactorial s') := by
          rw [Nat.factorial_mul_descFactorial hr', Nat.factorial_mul_descFactorial hs']
    _ = n.choose m * m.descFactorial r' * (n - m).descFactorial s' *
          (Nat.factorial (m - r') * Nat.factorial ((n - m) - s')) := by ring

private lemma choose_sub_div_choose_eq_prod {n m k' r' s' : ℕ} {p : ℝ}
    (hk' : r' + s' = k') (hr' : r' ≤ m) (hs' : s' ≤ n - m) (hm : m ≤ n)
    (hp0 : 0 < p) (hp1 : p < 1) (hmp : (m : ℝ) = p * (n : ℝ)) :
    (((n - k').choose (m - r') : ℝ) / (n.choose m : ℝ)) =
      p ^ r' * (1 - p) ^ s' *
        (∏ i ∈ Finset.range r', (((n : ℝ) - (i : ℝ) / p) / ((n : ℝ) - (i : ℝ)))) *
        (∏ j ∈ Finset.range s',
          (((n : ℝ) - (j : ℝ) / (1 - p)) / ((n : ℝ) - ((r' + j : ℕ) : ℝ)))) := by
  have hkn : k' ≤ n := by omega
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hdf : ∀ {a b : ℕ}, b ≤ a → (a.descFactorial b : ℝ) =
      ∏ i ∈ Finset.range b, ((a : ℝ) - (i : ℝ)) := fun hba ↦ by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi ↦
      Nat.cast_sub (le_trans (le_of_lt (Finset.mem_range.mp hi)) hba)
  have hnat : (((n - k').choose (m - r') : ℝ) * (n.descFactorial k' : ℝ)) =
      (n.choose m : ℝ) * (m.descFactorial r' : ℝ) * ((n - m).descFactorial s' : ℝ) := by
    exact_mod_cast choose_sub_mul_descFactorial_eq hk' hr' hs' hm
  have hratio : (((n - k').choose (m - r') : ℝ) / (n.choose m : ℝ)) =
      ((m.descFactorial r' : ℝ) * ((n - m).descFactorial s' : ℝ)) / (n.descFactorial k' : ℝ) := by
    rw [div_eq_div_iff (Nat.cast_pos.mpr (Nat.choose_pos hm)).ne'
      (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkn)).ne']; linarith
  rw [hratio, hdf hr', hdf hs', hdf hkn, ← hk', Finset.prod_range_add]
  have h1 : ∏ i ∈ Finset.range r', ((m : ℝ) - (i : ℝ)) =
      p ^ r' * ∏ i ∈ Finset.range r', ((n : ℝ) - (i : ℝ) / p) := by
    rw [show p ^ r' = ∏ _i ∈ Finset.range r', p by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ by rw [hmp]; field_simp [hp0.ne']
  have h2 : ∏ j ∈ Finset.range s', (((n - m : ℕ) : ℝ) - (j : ℝ)) =
      (1 - p) ^ s' * ∏ j ∈ Finset.range s', ((n : ℝ) - (j : ℝ) / (1 - p)) := by
    rw [show (1 - p) ^ s' = ∏ _j ∈ Finset.range s', (1 - p) by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Nat.cast_sub hm, hmp]; field_simp [hq.ne']
  rw [h1, h2, Finset.prod_div_distrib, Finset.prod_div_distrib]; ring

private lemma choose_sub_div_choose_le {n m k' r' s' : ℕ} {p : ℝ}
    (hk' : r' + s' = k') (hk'1 : 1 ≤ k') (hk'n : k' ≤ n) (hr' : r' ≤ m) (hs' : s' ≤ n - m)
    (hm : m ≤ n) (hp0 : 0 < p) (hp1 : p < 1) (hmp : (m : ℝ) = p * (n : ℝ)) :
    (((n - k').choose (m - r') : ℝ) / (n.choose m : ℝ)) ≤
      p ^ r' * (1 - p) ^ s' * (1 + ((k' : ℝ) - 1) / ((n : ℝ) - ((k' : ℝ) - 1))) ^ k' := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  have hden : 0 < (n : ℝ) - ((k' : ℝ) - 1) := by linarith [Nat.cast_le (α := ℝ).mpr hk'n]
  set B : ℝ := 1 + ((k' : ℝ) - 1) / ((n : ℝ) - ((k' : ℝ) - 1))
  have hB_eq : B = (n : ℝ) / ((n : ℝ) - ((k' : ℝ) - 1)) := by
    simp only [B]; field_simp [hden.ne']; ring
  have hB_ge1 : 1 ≤ B := by
    have : (1 : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hk'1
    simp only [B]; linarith [div_nonneg (show 0 ≤ (k' : ℝ) - 1 by linarith) hden.le]
  have hf1_nn : ∀ i ∈ Finset.range r',
      0 ≤ ((n : ℝ) - (i : ℝ) / p) / ((n : ℝ) - (i : ℝ)) := fun i hi ↦ by
    have hir : i < r' := Finset.mem_range.mp hi
    have hni : 0 < (n : ℝ) - (i : ℝ) := by linarith [Nat.cast_lt (α := ℝ).mpr (by omega : i < n)]
    have him : (i : ℝ) ≤ (n : ℝ) * p := by
      linarith [hmp ▸ Nat.cast_le (α := ℝ).mpr (by omega : i ≤ m)]
    exact div_nonneg (by linarith [(div_le_iff₀ hp0).mpr him]) hni.le
  have hf2_nn : ∀ j ∈ Finset.range s',
      0 ≤ ((n : ℝ) - (j : ℝ) / (1 - p)) / ((n : ℝ) - ((r' + j : ℕ) : ℝ)) := fun j hj ↦ by
    have hjs : j < s' := Finset.mem_range.mp hj
    have hnj : 0 < (n : ℝ) - ((r' + j : ℕ) : ℝ) := by
      linarith [Nat.cast_lt (α := ℝ).mpr (by omega : r' + j < n)]
    have hjm : (j : ℝ) ≤ (n : ℝ) * (1 - p) := by
      have : (j : ℝ) ≤ ((n - m : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
      rw [Nat.cast_sub hm, hmp] at this; linarith
    exact div_nonneg (by linarith [(div_le_iff₀ hq).mpr hjm]) hnj.le
  rw [choose_sub_div_choose_eq_prod hk' hr' hs' hm hp0 hp1 hmp]
  have hp1_le : ∏ i ∈ Finset.range r',
      (((n : ℝ) - (i : ℝ) / p) / ((n : ℝ) - (i : ℝ))) ≤ B ^ r' := by
    rw [show B ^ r' = ∏ _i ∈ Finset.range r', B by simp]
    refine Finset.prod_le_prod₀ hf1_nn fun i hi ↦ ?_
    have hir : i < r' := Finset.mem_range.mp hi
    have hni : 0 < (n : ℝ) - (i : ℝ) := by linarith [Nat.cast_lt (α := ℝ).mpr (by omega : i < n)]
    have hi_le : (i : ℝ) ≤ (i : ℝ) / p :=
      (le_div_iff₀ hp0).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
    exact ((div_le_one hni).mpr (by linarith)).trans hB_ge1
  have hp2_le : ∏ j ∈ Finset.range s',
      (((n : ℝ) - (j : ℝ) / (1 - p)) / ((n : ℝ) - ((r' + j : ℕ) : ℝ))) ≤ B ^ s' := by
    rw [show B ^ s' = ∏ _j ∈ Finset.range s', B by simp]
    refine Finset.prod_le_prod₀ hf2_nn fun j hj ↦ ?_
    have hjs : j < s' := Finset.mem_range.mp hj
    have hrj_le : ((r' + j : ℕ) : ℝ) ≤ (k' : ℝ) - 1 := by
      have : ((r' + j : ℕ) : ℝ) + 1 ≤ (k' : ℝ) := by exact_mod_cast (by omega : r' + j + 1 ≤ k')
      linarith
    have hnj : 0 < (n : ℝ) - ((r' + j : ℕ) : ℝ) := by linarith
    rw [hB_eq]
    exact (div_le_div_of_nonneg_right
        (by linarith [div_nonneg (Nat.cast_nonneg (α := ℝ) j) hq.le]) hnj.le).trans
      (div_le_div_of_nonneg_left (Nat.cast_nonneg n) hden (by linarith))
  have hprod := mul_le_mul hp1_le hp2_le (Finset.prod_nonneg hf2_nn) (by positivity)
  rw [← pow_add, hk'] at hprod
  rw [mul_assoc (p ^ r' * (1 - p) ^ s')]; exact mul_le_mul_of_nonneg_left hprod (by positivity)

private lemma choose_sub_div_choose_ge {n m k r s : ℕ} {p c : ℝ}
    (hk : r + s = k) (hkn : k ≤ n) (hr : r ≤ m) (hs : s ≤ n - m) (hm : m ≤ n)
    (hp0 : 0 < p) (hp1 : p < 1) (hmp : (m : ℝ) = p * (n : ℝ)) (hn_pos : (0 : ℝ) < (n : ℝ))
    (hc_le : c / (n : ℝ) ≤ 1)
    (hcr : ∀ i < r, (i : ℝ) / p ≤ c) (hcs : ∀ j < s, (j : ℝ) / (1 - p) ≤ c) :
    p ^ r * (1 - p) ^ s * (1 - c / (n : ℝ)) ^ k ≤
      (((n - k).choose (m - r) : ℝ) / (n.choose m : ℝ)) := by
  have h1c_nn : 0 ≤ 1 - c / (n : ℝ) := sub_nonneg.mpr hc_le
  have hcn : c ≤ (n : ℝ) := (div_le_one hn_pos).mp hc_le
  have hstep : ∀ {a t : ℝ}, a ≤ c → 0 ≤ t → 0 < (n : ℝ) - t →
      1 - c / (n : ℝ) ≤ ((n : ℝ) - a) / ((n : ℝ) - t) := fun {a t} hac ht hnt ↦ by
    calc 1 - c / (n : ℝ) = ((n : ℝ) - c) / (n : ℝ) := by field_simp [hn_pos.ne']
      _ ≤ ((n : ℝ) - a) / (n : ℝ) := div_le_div_of_nonneg_right (by linarith) hn_pos.le
      _ ≤ ((n : ℝ) - a) / ((n : ℝ) - t) :=
          div_le_div_of_nonneg_left (by linarith) hnt (by linarith)
  rw [choose_sub_div_choose_eq_prod hk hr hs hm hp0 hp1 hmp]
  have hp1_ge : (1 - c / (n : ℝ)) ^ r ≤
      ∏ i ∈ Finset.range r, (((n : ℝ) - (i : ℝ) / p) / ((n : ℝ) - (i : ℝ))) := by
    rw [show (1 - c / (n : ℝ)) ^ r = ∏ _i ∈ Finset.range r, (1 - c / (n : ℝ)) by simp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ h1c_nn) fun i hi ↦ ?_
    have hir : i < r := Finset.mem_range.mp hi
    exact hstep (hcr i hir) (Nat.cast_nonneg i)
      (by linarith [Nat.cast_lt (α := ℝ).mpr (by omega : i < n)])
  have hp2_ge : (1 - c / (n : ℝ)) ^ s ≤
      ∏ j ∈ Finset.range s, (((n : ℝ) - (j : ℝ) / (1 - p)) / ((n : ℝ) - ((r + j : ℕ) : ℝ))) := by
    rw [show (1 - c / (n : ℝ)) ^ s = ∏ _j ∈ Finset.range s, (1 - c / (n : ℝ)) by simp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ h1c_nn) fun j hj ↦ ?_
    have hjs : j < s := Finset.mem_range.mp hj
    exact hstep (hcs j hjs) (Nat.cast_nonneg (r + j))
      (by linarith [Nat.cast_lt (α := ℝ).mpr (by omega : r + j < n)])
  have hprod := mul_le_mul hp1_ge hp2_ge (pow_nonneg h1c_nn s) ((pow_nonneg h1c_nn r).trans hp1_ge)
  rw [← pow_add, hk] at hprod
  rw [mul_assoc (p ^ r * (1 - p) ^ s)]; exact mul_le_mul_of_nonneg_left hprod (by positivity)

private lemma exp_quarter_le : Real.exp (1 / 4 : ℝ) ≤ 13 / 10 := by
  have h4 : (Real.exp (1 / 4 : ℝ)) ^ 4 < (13 / 10 : ℝ) ^ 4 := by
    rw [← Real.exp_nat_mul, show (4 : ℕ) * (1 / 4 : ℝ) = 1 by norm_num]
    linarith [Real.exp_one_lt_d9]
  exact (lt_of_pow_lt_pow_left₀ 4 (by norm_num) h4).le

/-- Main variance bound for `|E_r(A)| / |E|` over uniformly random `m`-element vertex subsets `A`
with `m = p * |V|` in a `k`-uniform multi-hypergraph of maximum degree at most `D` (using the
repaired `D / |E|` term). -/
theorem variance_edgesWithHits_div_le [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k D m r : ℕ} {p : ℝ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D)
    (hk : 1 ≤ k) (hr : r ≤ k) (hp0 : 0 < p) (hp1 : p < 1) (hm : (m : ℝ) = p * (#H.verts : ℝ))
    (hn : max (4 * (k : ℝ) ^ 2)
      (max (2 * (r : ℝ) / p) (2 * ((k - r : ℕ) : ℝ) / (1 - p))) ≤ (#H.verts : ℝ)) :
    ProbabilityTheory.variance (fun A ↦ (#(edgesWithHits H A r) : ℝ) / (#H.edges : ℝ))
        (ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))) ≤
      hypgC k r p / (#H.verts : ℝ) + hypgC' k r p * (D : ℝ) / (#H.edges : ℝ) := by
  set n : ℕ := #H.verts; set s : ℕ := k - r; set q : ℝ := 1 - p
  have hq : 0 < q := sub_pos.mpr hp1
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_4k2 : 4 * (k : ℝ) ^ 2 ≤ (n : ℝ) := (le_max_left _ _).trans hn
  have hn_2r : 2 * (r : ℝ) / p ≤ (n : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn_2s : 2 * (s : ℝ) / q ≤ (n : ℝ) := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by nlinarith only [hk_r, hn_4k2]
  have hm_le_n : m ≤ n := by
    exact_mod_cast (show (m : ℝ) ≤ (n : ℝ) by rw [hm]; nlinarith only [hp1, hn_pos])
  have h2r_le_m : 2 * r ≤ m := by
    exact_mod_cast (((div_le_iff₀ hp0).mp hn_2r).trans_eq (by rw [hm]; ring) : (2 * r : ℝ) ≤ m)
  have h2s_le_nm : 2 * s ≤ n - m := by
    have : (2 * s : ℝ) ≤ ((n - m : ℕ) : ℝ) := by
      rw [Nat.cast_sub hm_le_n, hm]; linarith only [(div_le_iff₀ hq).mp hn_2s]
    exact_mod_cast this
  have h2k_le_n : 2 * k ≤ n := by
    exact_mod_cast (show (2 * k : ℝ) ≤ (n : ℝ) by nlinarith only [hk_r, hn_4k2])
  have htent := variance_edgesWithHits_div_le_tent hE hunif hdeg h2r_le_m hm_le_n
  have hterm2 :
      (((n - k).choose (m - r) : ℝ) / (n.choose m : ℝ)) ≤ p ^ r * q ^ s * (13 / 10 : ℝ) := by
    have hsand := choose_sub_div_choose_le (Nat.add_sub_of_le hr) hk (by omega) (by omega)
      (by omega) hm_le_n hp0 hp1 hm
    have hden1 : 0 < (n : ℝ) - ((k : ℝ) - 1) := by nlinarith only [hk_r, hn_4k2]
    have hadd1 := Real.add_one_le_exp (((k : ℝ) - 1) / ((n : ℝ) - ((k : ℝ) - 1)))
    have hexp_arg : (k : ℝ) * (((k : ℝ) - 1) / ((n : ℝ) - ((k : ℝ) - 1))) ≤ 1 / 4 := by
      rw [mul_div_assoc', div_le_iff₀ hden1]; nlinarith only [hk_r, hn_4k2]
    have hbase_nn : 0 ≤ 1 + ((k : ℝ) - 1) / ((n : ℝ) - ((k : ℝ) - 1)) := by
      linarith only [div_nonneg (show 0 ≤ (k : ℝ) - 1 by linarith only [hk_r]) hden1.le]
    exact hsand.trans (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ hbase_nn
      (by linarith only [hadd1]) k).trans
      (((Real.exp_nat_mul _ k).symm ▸ Real.exp_le_exp.mpr hexp_arg).trans exp_quarter_le))
      (by positivity))
  have h2_sand := choose_sub_div_choose_le (by omega : 2 * r + 2 * s = 2 * k) (by omega) h2k_le_n
    h2r_le_m h2s_le_nm hm_le_n hp0 hp1 hm
  let c : ℝ := max (if r = 0 then 0 else ((r : ℝ) - 1) / p)
    (if s = 0 then 0 else ((s : ℝ) - 1) / q)
  have hc_nn : 0 ≤ c := le_trans (by
    split_ifs with hr0
    · exact le_rfl
    · exact div_nonneg
        (by linarith [Nat.one_le_cast (α := ℝ).mpr (Nat.pos_of_ne_zero hr0)]) hp0.le)
    (le_max_left _ _)
  have hc_le_n2 : c / (n : ℝ) ≤ 1 / 2 := by
    rw [div_le_iff₀ hn_pos]; refine max_le ?_ ?_ <;> split_ifs
    · linarith only [hn_pos]
    · rw [div_le_iff₀ hp0]; linarith only [(div_le_iff₀ hp0).mp hn_2r, hp0]
    · linarith only [hn_pos]
    · rw [div_le_iff₀ hq]; linarith only [(div_le_iff₀ hq).mp hn_2s, hq]
  have hc_le_kpq : c ≤ ((k : ℝ) - 1) / (p * q) := by
    have hpq_le_p : p * q ≤ p := by nlinarith only [hp0, hp1]
    have hpq_le_q : p * q ≤ q := by nlinarith only [hp0, hq]
    refine max_le ?_ ?_ <;> split_ifs
    · exact div_nonneg (by linarith only [hk_r]) (by positivity)
    · exact (div_le_div_of_nonneg_right (by linarith [Nat.cast_le (α := ℝ).mpr hr]) hp0.le).trans
        (div_le_div_of_nonneg_left (by linarith only [hk_r]) (by positivity) hpq_le_p)
    · exact div_nonneg (by linarith only [hk_r]) (by positivity)
    · exact (div_le_div_of_nonneg_right
        (by linarith [Nat.cast_le (α := ℝ).mpr (Nat.sub_le k r)]) hq.le).trans
        (div_le_div_of_nonneg_left (by linarith only [hk_r]) (by positivity) hpq_le_q)
  have hc_r : ∀ i < r, (i : ℝ) / p ≤ c := fun i hi ↦ by
    have hr0 : r ≠ 0 := by omega
    have h1 : (i : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hi
    exact (div_le_div_of_nonneg_right (by linarith only [h1]) hp0.le).trans
      ((by simp [hr0] : ((r : ℝ) - 1) / p = if r = 0 then 0 else ((r : ℝ) - 1) / p).trans_le
        (le_max_left _ _))
  have hc_s : ∀ j < s, (j : ℝ) / (1 - p) ≤ c := fun j hj ↦ by
    have hs0 : s ≠ 0 := by omega
    have h1 : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast hj
    exact (div_le_div_of_nonneg_right (by linarith only [h1]) hq.le).trans
      ((by simp [hs0, q] :
          ((s : ℝ) - 1) / (1 - p) = if s = 0 then 0 else ((s : ℝ) - 1) / q).trans_le
        (le_max_right _ _))
  set x : ℝ := 1 - c / (n : ℝ)
  set y : ℝ := 1 + (2 * (k : ℝ) - 1) / ((n : ℝ) - (2 * (k : ℝ) - 1))
  have hden2 : 0 < (n : ℝ) - (2 * (k : ℝ) - 1) := by nlinarith only [hk_r, hn_4k2]
  have hx0 : 0 ≤ x := by simp only [x]; linarith only [hc_le_n2]
  have h1_lo := choose_sub_div_choose_ge (Nat.add_sub_of_le hr) (by omega) (by omega) (by omega)
    hm_le_n hp0 hp1 hm hn_pos (by linarith only [hc_le_n2]) hc_r hc_s
  have h1_lo_sq :
      p ^ (2 * r) * q ^ (2 * s) * x ^ (2 * k) ≤
        (((n - k).choose (m - r) : ℝ) / (n.choose m : ℝ)) ^ 2 := by
    refine le_trans (le_of_eq ?_)
      (pow_le_pow_left₀ (by positivity : 0 ≤ p ^ r * q ^ s * x ^ k) h1_lo 2)
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm r 2, mul_comm s 2, mul_comm k 2]
  have hxy : x ≤ y := by
    have h1 : 0 ≤ (2 * (k : ℝ) - 1) / ((n : ℝ) - (2 * (k : ℝ) - 1)) :=
      div_nonneg (by linarith only [hk_r]) hden2.le
    have h2 : 0 ≤ c / (n : ℝ) := div_nonneg hc_nn hn_pos.le
    simp only [x, y]; linarith only [h1, h2]
  have hpow_diff : y ^ (2 * k) - x ^ (2 * k) ≤ (2 * (k : ℝ)) * y ^ (2 * k - 1) * (y - x) := by
    have h1 := rpow_sub_rpow_le_mul hx0 hxy
      (Or.inl (by exact_mod_cast (by omega : 1 ≤ 2 * k) : (1 : ℝ) ≤ (2 * k : ℕ)))
    have hsub1 : (((2 * k : ℕ) : ℝ) - 1) = ((2 * k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast; ring
    rw [Real.rpow_natCast, Real.rpow_natCast, hsub1, Real.rpow_natCast] at h1
    simpa [Nat.cast_mul, Nat.cast_ofNat] using h1
  have hy_pow : y ^ (2 * k - 1) ≤ Real.exp 1 := by
    have hadd := Real.add_one_le_exp ((2 * (k : ℝ) - 1) / ((n : ℝ) - (2 * (k : ℝ) - 1)))
    have hexp_arg :
        ((2 * k - 1 : ℕ) : ℝ) * ((2 * (k : ℝ) - 1) / ((n : ℝ) - (2 * (k : ℝ) - 1))) ≤ 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * k)]; push_cast
      rw [mul_div_assoc', div_le_one hden2]; nlinarith only [hk_r, hn_4k2]
    exact (pow_le_pow_left₀ (hx0.trans hxy) (by simp only [y]; linarith only [hadd]) _).trans
      ((Real.exp_nat_mul _ _).symm ▸ Real.exp_le_exp.mpr hexp_arg)
  have hyx_le : y - x ≤ (1 / (n : ℝ)) * (((k : ℝ) - 1) / (p * q) + 4 * (k : ℝ)) := by
    have h1 : (2 * (k : ℝ) - 1) / ((n : ℝ) - (2 * (k : ℝ) - 1)) ≤ 4 * (k : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ hden2 hn_pos]; nlinarith only [hk_r, hn_4k2]
    exact (show y - x = (2 * (k : ℝ) - 1) / ((n : ℝ) - (2 * (k : ℝ) - 1)) + c / (n : ℝ) by
      simp only [x, y]; ring).trans_le
      ((add_le_add h1 (div_le_div_of_nonneg_right hc_le_kpq hn_pos.le)).trans_eq (by ring))
  have hterm1 :
      (((n - 2 * k).choose (m - 2 * r) : ℝ) / (n.choose m : ℝ)) -
          (((n - k).choose (m - r) : ℝ) / (n.choose m : ℝ)) ^ 2 ≤
        p ^ (2 * r) * q ^ (2 * s) * (2 * Real.exp 1 * (k : ℝ) *
          (((k : ℝ) - 1) / (p * q) + 4 * (k : ℝ)) / (n : ℝ)) := by
    have h2_sand' : (((n - 2 * k).choose (m - 2 * r) : ℝ) / (n.choose m : ℝ)) ≤
        p ^ (2 * r) * q ^ (2 * s) * y ^ (2 * k) := by
      simpa [y, Nat.cast_mul, Nat.cast_ofNat] using h2_sand
    have hdiff_le : y ^ (2 * k) - x ^ (2 * k) ≤
        2 * Real.exp 1 * (k : ℝ) * (((k : ℝ) - 1) / (p * q) + 4 * (k : ℝ)) / (n : ℝ) :=
      hpow_diff.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hy_pow (by positivity)) hyx_le
        (sub_nonneg.mpr hxy) (by positivity)).trans_eq (by ring))
    exact ((sub_le_sub h2_sand' h1_lo_sq).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
  refine (htent.trans (add_le_add (mul_le_mul_of_nonneg_left hterm1 (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hterm2 (by positivity)))).trans_eq ?_
  rw [hypgC_def, hypgC'_def]; ring

/-- Pointwise Chebyshev deviation bound for the fraction of hyperedges hitting a uniformly random
`m`-element vertex subset `A` exactly `r` times (repaired `D / |E|` term). -/
theorem prob_abs_hitsLaw_sub_ge_le [DecidableEq V] [MeasurableSpace (Finset V)]
    [MeasurableSingletonClass (Finset V)] {H : MultiHypergraph V E} {k D m r : ℕ} {p ε : ℝ}
    (hE : H.edges.Nonempty) (hunif : H.IsUniform k) (hdeg : ∀ v ∈ H.verts, H.degree v ≤ D)
    (hk : 1 ≤ k) (hr : r ≤ k) (hp0 : 0 < p) (hp1 : p < 1) (hm : (m : ℝ) = p * (#H.verts : ℝ))
    (hn : max (4 * (k : ℝ) ^ 2)
      (max (2 * (r : ℝ) / p) (2 * ((k - r : ℕ) : ℝ) / (1 - p))) ≤ (#H.verts : ℝ))
    (hε : 0 < ε) :
    (ProbabilityTheory.uniformOn (H.verts.powersetCard m : Set (Finset V))).real
        {A | ε ≤ |(hitsLaw H A).real {r} -
          (TauCeti.Probability.hypergeometricMeasure #H.verts m k).real {r}|} ≤
      (1 / ε ^ 2) * (hypgC k r p / (#H.verts : ℝ) + hypgC' k r p * (D : ℝ) / (#H.edges : ℝ)) := by
  set s : Finset (Finset V) := H.verts.powersetCard m
  set μ : Measure (Finset V) := ProbabilityTheory.uniformOn (s : Set (Finset V))
  set X : Finset V → ℝ := fun A ↦ (#(edgesWithHits H A r) : ℝ) / (#H.edges : ℝ)
  have hm_le : m ≤ #H.verts := by
    have h4 : 4 * (k : ℝ) ^ 2 ≤ (#H.verts : ℝ) := (le_max_left _ _).trans hn
    have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact_mod_cast (show (m : ℝ) ≤ (#H.verts : ℝ) by rw [hm]; nlinarith only [hp1, h1, h4])
  have : IsProbabilityMeasure μ :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn s.finite_toSet
      (Finset.powersetCard_nonempty.mpr hm_le)
  have hX_memLp : MemLp X 2 μ :=
    (memLp_two_iff_integrable_sq (Finset.aemeasurable_uniformOn_finset s X).aestronglyMeasurable).2
      (Finset.integrable_uniformOn_finset s _)
  have hmean : ∫ A, X A ∂μ = (TauCeti.Probability.hypergeometricMeasure #H.verts m k).real {r} :=
    expectation_edgesWithHits_div hE hunif r
  have hset : {A : Finset V | ε ≤ |(hitsLaw H A).real {r} -
        (TauCeti.Probability.hypergeometricMeasure #H.verts m k).real {r}|} =
      {A : Finset V | ε ≤ |X A - ∫ B, X B ∂μ|} := by
    ext A; simp only [Set.mem_ofPred_eq, hmean, hitsLaw_real_singleton, X]
  rw [hset, Measure.real]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (ProbabilityTheory.meas_ge_le_variance_div_sq hX_memLp hε)
  rw [ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg _ _) (sq_nonneg _))]
    at hreal
  exact (hreal.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left
    (variance_edgesWithHits_div_le hE hunif hdeg hk hr hp0 hp1 hm hn) (by positivity))

end VarianceAndPointwise

end

end Papers.arxiv_2601_20039
