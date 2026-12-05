module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang,
"Capacity of Uniform Noise Channels Under Average Input Power Constraints",
arXiv:2607.14352 (v1), https://arxiv.org/abs/2607.14352.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_14352.Defs

import PaperLib.InformationTheory.Entropy.JaynesEntropy.Basic
import Mathlib.Algebra.Order.Interval.Set.Group
import Papers.arxiv_2607_14352.MomentFunction
import TauCeti.Analysis.SpecialFunctions.Log.MulLog

/-!
# Output Entropy Maximization for Uniform Noise Channels

This module formalizes the lattice periodization integral decomposition on $\mathbb{R}$ and the
constrained differential entropy maximization theorem (`\label{lem:entmax}`) for the additive
uniform noise channel $Y = X + Z_v$ with $Z_v \sim \mathrm{Unif}([-v, v))$:

1. **Lattice periodization integral decomposition on $\mathbb{R}$**:
   partitioning $\mathbb{R}$ into pairwise disjoint intervals $[-v + 2kv, v + 2kv)$ and
   $(-v + 2kv, v + 2kv]$ ($k \in \mathbb{Z}$), almost-everywhere summability and periodized
   integration formulas for integrable functions on $\mathbb{R}$, and the Tonelli-style converse for
   nonnegative measurable functions.
2. **Feasibility, moments, and differential entropy of `optimalOutputPDF`**:
   lattice periodization `latticePeriodize v (optimalOutputPDF lam v) s = (2 * v)⁻¹`, continuity,
   integrability, unit mass, `IsProbabilityDensity`, finite second moment equal to
   `uniformChannelQ v lam`, `Integrable` of $g_{\lambda, v} \log g_{\lambda, v}$, and the exact
   differential entropy formula `shannonDiffEntropy_optimalOutputPDF`.
3. **Cross-entropy identity and automatic $f \log f$ integrability for feasible densities**:
   for any probability density $f$ with finite second moment and a.e. constant lattice periodization
   $(2v)^{-1}$ on $[-v, v)$, integrability and evaluation of
   $-\int_{\mathbb{R}} f(y) \log g_{\lambda, v}(y)\,dy$, the a.e. uniform bound
   $f(y) \le (2v)^{-1}$, and automatic integrability of $y \mapsto f(y) \log f(y)$.
4. **Constrained entropy maximization and uniqueness (`\label{lem:entmax}`)**:
   the sharp upper bound $h(f) \le h(g_{\lambda, v})$ under $\mathbb{E}[Y^2] \le q = Q_v(\lambda)$
   and $\mathsf{P}_{\Lambda_v} f = (2v)^{-1}$ a.e. on $[-v, v)$, together with the equality
   characterization $h(f) = h(g_{\lambda, v}) \iff f =ᵐ[\mathrm{volume}] g_{\lambda, v}$.

## Main declarations

- `Papers.«arxiv-2607.14352».iUnion_Ico_two_mul`,
  `Papers.«arxiv-2607.14352».iUnion_Ioc_two_mul`,
  `Papers.«arxiv-2607.14352».pairwise_disjoint_Ico_two_mul`,
  `Papers.«arxiv-2607.14352».pairwise_disjoint_Ioc_two_mul`,
  `Papers.«arxiv-2607.14352».ae_summable_periodize_of_integrable`,
  `Papers.«arxiv-2607.14352».ae_summable_periodize_Ico_of_integrable`,
  `Papers.«arxiv-2607.14352».integrableOn_latticePeriodize_Ioc_of_integrable`,
  `Papers.«arxiv-2607.14352».integrableOn_latticePeriodize_Ico_of_integrable`,
  `Papers.«arxiv-2607.14352».integral_eq_setIntegral_latticePeriodize_Ioc`,
  `Papers.«arxiv-2607.14352».integral_eq_setIntegral_latticePeriodize_Ico`,
  `Papers.«arxiv-2607.14352».integrable_of_nonneg_latticePeriodize_Ioc`.
- `Papers.«arxiv-2607.14352».hasSum_optimalOutputPDF_periodize`,
  `Papers.«arxiv-2607.14352».summable_optimalOutputPDF_periodize`,
  `Papers.«arxiv-2607.14352».latticePeriodize_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».continuous_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».integrable_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».integral_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».isProbabilityDensity_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».hasSum_sq_mul_optimalOutputPDF_periodize`,
  `Papers.«arxiv-2607.14352».hasFiniteSecondMoment_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».densitySecondMoment_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».log_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».integrable_mul_log_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».shannonDiffEntropy_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».shannonDiffEntropy_optimalOutputPDF_of_eq`.
- `Papers.«arxiv-2607.14352».integrable_mul_log_optimalOutputPDF_of_feasible`,
  `Papers.«arxiv-2607.14352».neg_integral_mul_log_optimalOutputPDF_of_feasible`,
  `Papers.«arxiv-2607.14352».ae_le_inv_two_mul_of_latticePeriodize`,
  `Papers.«arxiv-2607.14352».integrable_mul_log_of_feasible`.
- `Papers.«arxiv-2607.14352».shannonDiffEntropy_le_optimalOutputPDF`,
  `Papers.«arxiv-2607.14352».shannonDiffEntropy_eq_optimalOutputPDF_iff`.

## Source correspondence

- `main.tex`, `\label{lem:entmax}`, `\label{eqn:entmax}`,
  `\label{eqn:hg}`, `\label{eqn:D}`, `\label{eqn:1}`, `\label{eqn:2}`, `\label{eqn:4}`, and
  `\label{eqn:3}`: all declarations in Sections 2–4 below.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_14352

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Topology

/-! ### 1. Lattice Periodization Integral Decomposition on `ℝ` -/

section LatticeDecomposition

private lemma add_two_mul_zsmul_eq (a v : ℝ) (k : ℤ) :
    a + k • (2 * v) = a + 2 * (k : ℝ) * v := by
  rw [zsmul_eq_mul]
  ring

private lemma neg_add_succ_two_mul_eq (v : ℝ) (k : ℤ) :
    -v + (k + 1) • (2 * v) = v + 2 * (k : ℝ) * v := by
  rw [zsmul_eq_mul]
  push_cast
  ring

/-- For $v > 0$, the half-open intervals $[-v + 2kv, v + 2kv)$ ($k \in \mathbb{Z}$) cover
$\mathbb{R}$. -/
theorem iUnion_Ico_two_mul {v : ℝ} (hv : 0 < v) :
    ⋃ k : ℤ, Set.Ico (-v + 2 * (k : ℝ) * v) (v + 2 * (k : ℝ) * v) = Set.univ := by
  rw [← iUnion_Ico_add_zsmul (a := -v) (p := 2 * v) (by positivity)]
  exact iUnion_congr fun k ↦ by rw [neg_add_succ_two_mul_eq, add_two_mul_zsmul_eq]

/-- For $v > 0$, the half-open intervals $(-v + 2kv, v + 2kv]$ ($k \in \mathbb{Z}$) cover
$\mathbb{R}$. -/
theorem iUnion_Ioc_two_mul {v : ℝ} (hv : 0 < v) :
    ⋃ k : ℤ, Set.Ioc (-v + 2 * (k : ℝ) * v) (v + 2 * (k : ℝ) * v) = Set.univ := by
  rw [← iUnion_Ioc_add_zsmul (a := -v) (p := 2 * v) (by positivity)]
  exact iUnion_congr fun k ↦ by rw [neg_add_succ_two_mul_eq, add_two_mul_zsmul_eq]

/-- For any real $v$, the intervals $[-v + 2kv, v + 2kv)$ ($k \in \mathbb{Z}$) are pairwise
disjoint. -/
theorem pairwise_disjoint_Ico_two_mul (v : ℝ) :
    Pairwise (fun m n : ℤ ↦ Disjoint (Set.Ico (-v + 2 * (m : ℝ) * v) (v + 2 * (m : ℝ) * v))
      (Set.Ico (-v + 2 * (n : ℝ) * v) (v + 2 * (n : ℝ) * v))) := by
  have h := Set.pairwise_disjoint_Ico_add_zsmul (-v) (2 * v)
  intro m n hmn
  simpa only [Function.onFun, zsmul_eq_mul, Int.cast_add, Int.cast_one,
    show ∀ k : ℤ, -v + (k : ℝ) * (2 * v) = -v + 2 * (k : ℝ) * v from fun _ ↦ by ring,
    show ∀ k : ℤ, -v + ((k : ℝ) + 1) * (2 * v) = v + 2 * (k : ℝ) * v from fun _ ↦ by ring]
    using h hmn

/-- For any real $v$, the intervals $(-v + 2kv, v + 2kv]$ ($k \in \mathbb{Z}$) are pairwise
disjoint. -/
theorem pairwise_disjoint_Ioc_two_mul (v : ℝ) :
    Pairwise (fun m n : ℤ ↦ Disjoint (Set.Ioc (-v + 2 * (m : ℝ) * v) (v + 2 * (m : ℝ) * v))
      (Set.Ioc (-v + 2 * (n : ℝ) * v) (v + 2 * (n : ℝ) * v))) := by
  have h := Set.pairwise_disjoint_Ioc_add_zsmul (-v) (2 * v)
  intro m n hmn
  simpa only [Function.onFun, zsmul_eq_mul, Int.cast_add, Int.cast_one,
    show ∀ k : ℤ, -v + (k : ℝ) * (2 * v) = -v + 2 * (k : ℝ) * v from fun _ ↦ by ring,
    show ∀ k : ℤ, -v + ((k : ℝ) + 1) * (2 * v) = v + 2 * (k : ℝ) * v from fun _ ↦ by ring]
    using h hmn

private lemma preimage_add_two_mul_Ioc (v : ℝ) (k : ℤ) :
    (fun s : ℝ ↦ s + 2 * (k : ℝ) * v) ⁻¹'
      Set.Ioc (-v + 2 * (k : ℝ) * v) (v + 2 * (k : ℝ) * v) = Set.Ioc (-v) v := by
  ext s
  simp only [Set.mem_preimage, Set.mem_Ioc]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

private lemma measurePreserving_add_two_mul (v : ℝ) (k : ℤ) :
    MeasurePreserving (fun s : ℝ ↦ s + 2 * (k : ℝ) * v) volume volume :=
  measurePreserving_add_right volume (2 * (k : ℝ) * v)

private lemma measurableEmbedding_add_two_mul (v : ℝ) (k : ℤ) :
    MeasurableEmbedding (fun s : ℝ ↦ s + 2 * (k : ℝ) * v) :=
  measurableEmbedding_addRight (2 * (k : ℝ) * v)

private lemma setLIntegral_Ioc_add_two_mul (v : ℝ) (g : ℝ → ℝ≥0∞) (k : ℤ) :
    ∫⁻ s in Set.Ioc (-v) v, g (s + 2 * (k : ℝ) * v) =
      ∫⁻ y in Set.Ioc (-v + 2 * (k : ℝ) * v) (v + 2 * (k : ℝ) * v), g y := by
  have h := (measurePreserving_add_two_mul v k).setLIntegral_comp_preimage_emb
    (measurableEmbedding_add_two_mul v k) g (Set.Ioc (-v + 2 * (k : ℝ) * v) (v + 2 * (k : ℝ) * v))
  rwa [preimage_add_two_mul_Ioc] at h

private lemma setIntegral_Ioc_add_two_mul (v : ℝ) (h : ℝ → ℝ) (k : ℤ) :
    ∫ s in Set.Ioc (-v) v, h (s + 2 * (k : ℝ) * v) =
      ∫ y in Set.Ioc (-v + 2 * (k : ℝ) * v) (v + 2 * (k : ℝ) * v), h y := by
  have heq := (measurePreserving_add_two_mul v k).setIntegral_preimage_emb
    (measurableEmbedding_add_two_mul v k) h (Set.Ioc (-v + 2 * (k : ℝ) * v) (v + 2 * (k : ℝ) * v))
  rwa [preimage_add_two_mul_Ioc] at heq

private lemma integrableOn_Ioc_add_two_mul {v : ℝ} {h : ℝ → ℝ} (hh : Integrable h volume)
    (k : ℤ) :
    IntegrableOn (fun s ↦ h (s + 2 * (k : ℝ) * v)) (Set.Ioc (-v) v) volume := by
  have h1 : IntegrableOn h (Set.Ioc (-v + 2 * (k : ℝ) * v) (v + 2 * (k : ℝ) * v)) volume :=
    hh.integrableOn
  have h2 := ((measurePreserving_add_two_mul v k).integrableOn_comp_preimage
    (measurableEmbedding_add_two_mul v k)).mpr h1
  rwa [preimage_add_two_mul_Ioc] at h2

private lemma lintegral_lattice_eq_setLIntegral_tsum_Ioc {v : ℝ} (hv : 0 < v)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g volume) :
    ∫⁻ y, g y = ∫⁻ s in Set.Ioc (-v) v, ∑' k : ℤ, g (s + 2 * (k : ℝ) * v) := by
  have hmeas (k : ℤ) : AEMeasurable (fun s : ℝ ↦ g (s + 2 * (k : ℝ) * v))
      (volume.restrict (Set.Ioc (-v) v)) :=
    (hg.comp_quasiMeasurePreserving
      (measurePreserving_add_two_mul v k).quasiMeasurePreserving).mono_measure
      Measure.restrict_le_self
  rw [← setLIntegral_univ, ← iUnion_Ioc_two_mul hv,
    lintegral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_two_mul v)]
  simp_rw [← setLIntegral_Ioc_add_two_mul]
  exact (lintegral_tsum hmeas).symm

/-- For any integrable function $h : \mathbb{R} \to \mathbb{R}$ and $v > 0$, the periodized series
$k \mapsto h(s + 2kv)$ is summable for Lebesgue-almost every $s \in (-v, v]$. -/
theorem ae_summable_periodize_of_integrable {v : ℝ} (hv : 0 < v) {h : ℝ → ℝ}
    (hh : Integrable h volume) :
    ∀ᵐ s ∂(volume.restrict (Set.Ioc (-v) v)), Summable (fun k : ℤ ↦ h (s + 2 * (k : ℝ) * v)) := by
  have hen : ∫⁻ s in Set.Ioc (-v) v, ∑' k : ℤ, ‖h (s + 2 * (k : ℝ) * v)‖ₑ ≠ ∞ := by
    rw [← lintegral_lattice_eq_setLIntegral_tsum_Ioc hv hh.1.aemeasurable.eNorm]
    exact hh.2.ne
  have hmeas : AEMeasurable (fun s : ℝ ↦ ∑' k : ℤ, ‖h (s + 2 * (k : ℝ) * v)‖ₑ)
      (volume.restrict (Set.Ioc (-v) v)) :=
    AEMeasurable.tsum fun k ↦
      (hh.1.aemeasurable.eNorm.comp_quasiMeasurePreserving
        (measurePreserving_add_two_mul v k).quasiMeasurePreserving).mono_measure
        Measure.restrict_le_self
  filter_upwards [ae_lt_top' hmeas hen] with s hs
  exact Summable.of_nnNorm <| ENNReal.tsum_coe_ne_top_iff_summable.mp hs.ne

/-- For any integrable function $h : \mathbb{R} \to \mathbb{R}$ and $v > 0$, the periodized series
$k \mapsto h(s + 2kv)$ is summable for Lebesgue-almost every $s \in [-v, v)$. -/
theorem ae_summable_periodize_Ico_of_integrable {v : ℝ} (hv : 0 < v) {h : ℝ → ℝ}
    (hh : Integrable h volume) :
    ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)), Summable (fun k : ℤ ↦ h (s + 2 * (k : ℝ) * v)) :=
  (ae_restrict_of_ae_eq_of_ae_restrict Ico_ae_eq_Ioc.symm)
    (ae_summable_periodize_of_integrable hv hh)

/-- For any integrable function $h : \mathbb{R} \to \mathbb{R}$ and $v > 0$, the periodized function
`latticePeriodize v h` is integrable on $(-v, v]$. -/
theorem integrableOn_latticePeriodize_Ioc_of_integrable {v : ℝ} (hv : 0 < v) {h : ℝ → ℝ}
    (hh : Integrable h volume) :
    IntegrableOn (latticePeriodize v h) (Set.Ioc (-v) v) volume := by
  have hterm_int (k : ℤ) :
      IntegrableOn (fun s ↦ h (s + 2 * (k : ℝ) * v)) (Set.Ioc (-v) v) volume :=
    integrableOn_Ioc_add_two_mul hh k
  have hmeas : AEStronglyMeasurable (latticePeriodize v h) (volume.restrict (Set.Ioc (-v) v)) := by
    have htend : Tendsto (fun n : ℕ ↦ Finset.Icc (-(n : ℤ)) n) atTop atTop := by
      refine tendsto_atTop.mpr fun s ↦ ?_
      rw [eventually_atTop]
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨0, fun _ _ ↦ Finset.empty_subset _⟩
      · obtain ⟨k0, hk0⟩ := s.exists_max_image id hs
        obtain ⟨k1, hk1⟩ := s.exists_min_image id hs
        refine ⟨max k0.natAbs k1.natAbs, fun n hn x hx ↦ Finset.mem_Icc.mpr ?_⟩
        have hx0 : x ≤ k0 := hk0.2 x hx
        have hx1 : k1 ≤ x := hk1.2 x hx
        omega
    have hlim : ∀ᵐ s ∂(volume.restrict (Set.Ioc (-v) v)),
        Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc (-(n : ℤ)) n, h (s + 2 * (k : ℝ) * v))
          atTop (𝓝 (latticePeriodize v h s)) := by
      filter_upwards [ae_summable_periodize_of_integrable hv hh] with s hs
      rw [latticePeriodize_def]
      exact hs.hasSum.comp htend
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ (hterm_int k).1) hlim
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral]
  have hle : ∫⁻ s in Set.Ioc (-v) v, ‖latticePeriodize v h s‖ₑ ≤
      ∫⁻ s in Set.Ioc (-v) v, ∑' k : ℤ, ‖h (s + 2 * (k : ℝ) * v)‖ₑ := by
    refine setLIntegral_mono_ae' measurableSet_Ioc ?_
    filter_upwards with s _
    rw [latticePeriodize_def]
    exact eNorm_tsum_le_tsum_eNorm
  refine hle.trans_lt ?_
  rw [← lintegral_lattice_eq_setLIntegral_tsum_Ioc hv hh.1.aemeasurable.eNorm]
  exact hh.2

/-- For any integrable function $h : \mathbb{R} \to \mathbb{R}$ and $v > 0$, the periodized function
`latticePeriodize v h` is integrable on $[-v, v)$. -/
theorem integrableOn_latticePeriodize_Ico_of_integrable {v : ℝ} (hv : 0 < v) {h : ℝ → ℝ}
    (hh : Integrable h volume) :
    IntegrableOn (latticePeriodize v h) (Set.Ico (-v) v) volume :=
  (integrableOn_latticePeriodize_Ioc_of_integrable hv hh).congr_set_ae Ico_ae_eq_Ioc

/-- For any integrable function $h : \mathbb{R} \to \mathbb{R}$ and $v > 0$,
$\int_{\mathbb{R}} h(y)\,dy = \int_{(-v, v]} \mathsf{P}_{\Lambda_v} h(s)\,ds$. -/
theorem integral_eq_setIntegral_latticePeriodize_Ioc {v : ℝ} (hv : 0 < v) {h : ℝ → ℝ}
    (hh : Integrable h volume) :
    ∫ y : ℝ, h y = ∫ s in Set.Ioc (-v) v, latticePeriodize v h s := by
  have hsum_en : (∑' k : ℤ, ∫⁻ s in Set.Ioc (-v) v, ‖h (s + 2 * (k : ℝ) * v)‖ₑ) ≠ ∞ := by
    have hmeas (k : ℤ) : AEMeasurable (fun s : ℝ ↦ ‖h (s + 2 * (k : ℝ) * v)‖ₑ)
        (volume.restrict (Set.Ioc (-v) v)) :=
      (hh.1.aemeasurable.eNorm.comp_quasiMeasurePreserving
        (measurePreserving_add_two_mul v k).quasiMeasurePreserving).mono_measure
        Measure.restrict_le_self
    rw [← lintegral_tsum hmeas, ← lintegral_lattice_eq_setLIntegral_tsum_Ioc hv
      hh.1.aemeasurable.eNorm]
    exact hh.2.ne
  have htsum :
      ∫ s in Set.Ioc (-v) v, latticePeriodize v h s =
        ∑' k : ℤ, ∫ s in Set.Ioc (-v) v, h (s + 2 * (k : ℝ) * v) := by
    simp_rw [latticePeriodize_def]
    exact integral_tsum (fun k ↦ (integrableOn_Ioc_add_two_mul hh k).1) hsum_en
  rw [htsum]
  simp_rw [setIntegral_Ioc_add_two_mul]
  rw [← integral_iUnion (fun _ ↦ measurableSet_Ioc) (pairwise_disjoint_Ioc_two_mul v)
      hh.integrableOn,
    iUnion_Ioc_two_mul hv, setIntegral_univ]

/-- For any integrable function $h : \mathbb{R} \to \mathbb{R}$ and $v > 0$,
$\int_{\mathbb{R}} h(y)\,dy = \int_{[-v, v)} \mathsf{P}_{\Lambda_v} h(s)\,ds$. -/
theorem integral_eq_setIntegral_latticePeriodize_Ico {v : ℝ} (hv : 0 < v) {h : ℝ → ℝ}
    (hh : Integrable h volume) :
    ∫ y : ℝ, h y = ∫ s in Set.Ico (-v) v, latticePeriodize v h s := by
  rw [integral_eq_setIntegral_latticePeriodize_Ioc hv hh, integral_Ico_eq_integral_Ioc]

/-- Tonelli-style converse for nonnegative measurable functions on $\mathbb{R}$: if $h \ge 0$ is
a.e. measurable, $k \mapsto h(s + 2kv)$ is summable for a.e. $s \in (-v, v]$, and
`latticePeriodize v h` is integrable on $(-v, v]$, then $h$ is integrable on $\mathbb{R}$ and
$\int_{\mathbb{R}} h(y)\,dy = \int_{(-v, v]} \mathsf{P}_{\Lambda_v} h(s)\,ds$. -/
theorem integrable_of_nonneg_latticePeriodize_Ioc {v : ℝ} (hv : 0 < v) {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) (hnn : ∀ y, 0 ≤ h y)
    (hsum : ∀ᵐ s ∂(volume.restrict (Set.Ioc (-v) v)),
      Summable (fun k : ℤ ↦ h (s + 2 * (k : ℝ) * v)))
    (hint : IntegrableOn (latticePeriodize v h) (Set.Ioc (-v) v) volume) :
    Integrable h volume ∧
      ∫ y : ℝ, h y = ∫ s in Set.Ioc (-v) v, latticePeriodize v h s := by
  have hen : ∫⁻ y, ‖h y‖ₑ < ∞ := by
    have hae :
        (fun s : ℝ ↦ ∑' k : ℤ, ‖h (s + 2 * (k : ℝ) * v)‖ₑ) =ᵐ[volume.restrict (Set.Ioc (-v) v)]
          fun s ↦ ‖latticePeriodize v h s‖ₑ := by
      filter_upwards [hsum] with s hs
      have htsum_eq : ∑' k : ℤ, ENNReal.ofReal (h (s + 2 * (k : ℝ) * v)) =
          ENNReal.ofReal (latticePeriodize v h s) := by
        rw [latticePeriodize_def]
        exact (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ hnn _) hs).symm
      have hnonneg_per : 0 ≤ latticePeriodize v h s := by
        rw [latticePeriodize_def]
        exact tsum_nonneg fun k ↦ hnn _
      simpa only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn _),
        abs_of_nonneg hnonneg_per] using htsum_eq
    rw [lintegral_lattice_eq_setLIntegral_tsum_Ioc hv hm.aemeasurable.eNorm,
      lintegral_congr_ae hae]
    exact hint.2
  have hh : Integrable h volume := ⟨hm, hen⟩
  exact ⟨hh, integral_eq_setIntegral_latticePeriodize_Ioc hv hh⟩

end LatticeDecomposition

/-! ### 2. Feasibility, Moments, and Differential Entropy of `optimalOutputPDF` -/

section OptimalOutputProperties

private lemma optimalOutputPDF_shift_eq_inv_mul_pmf (lam v s : ℝ) (k : ℤ) :
    optimalOutputPDF lam v (s + 2 * (k : ℝ) * v) =
      (2 * v)⁻¹ * uniformChannelLatticePMF lam v s k := by
  rw [optimalOutputPDF_eq_div_theta, uniformChannelTheta_add_two_mul,
    uniformChannelLatticePMF_def]
  ring

/-- For $\lambda > 0$, $v > 0$, and $s \in \mathbb{R}$, the periodized series
$\sum_{k \in \mathbb{Z}} g_{\lambda, v}(s + 2kv)$ has sum $(2v)^{-1}$. -/
theorem hasSum_optimalOutputPDF_periodize {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    HasSum (fun k : ℤ ↦ optimalOutputPDF lam v (s + 2 * (k : ℝ) * v)) (2 * v)⁻¹ := by
  have h := (hasSum_uniformChannelLatticePMF hlam hv s).mul_left (2 * v)⁻¹
  rw [mul_one] at h
  exact h.congr_fun fun k ↦ optimalOutputPDF_shift_eq_inv_mul_pmf lam v s k

/-- Summability of $k \mapsto g_{\lambda, v}(s + 2kv)$ for $\lambda > 0$, $v > 0$, and
$s \in \mathbb{R}$. -/
theorem summable_optimalOutputPDF_periodize {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    Summable (fun k : ℤ ↦ optimalOutputPDF lam v (s + 2 * (k : ℝ) * v)) :=
  (hasSum_optimalOutputPDF_periodize hlam hv s).summable

/-- Lattice periodization identity $\mathsf{P}_{\Lambda_v} g_{\lambda, v}(s) = (2v)^{-1}$ for all
$\lambda > 0$, $v > 0$, and $s \in \mathbb{R}$. -/
theorem latticePeriodize_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (s : ℝ) :
    latticePeriodize v (optimalOutputPDF lam v) s = (2 * v)⁻¹ := by
  rw [latticePeriodize_def]
  exact (hasSum_optimalOutputPDF_periodize hlam hv s).tsum_eq

/-- Continuity of `optimalOutputPDF lam v` on $\mathbb{R}$ for $\lambda > 0$ and $v > 0$. -/
theorem continuous_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Continuous (optimalOutputPDF lam v) := by
  have hfun : optimalOutputPDF lam v =
      fun y : ℝ ↦ Real.exp (-lam * y ^ 2) / (2 * v * uniformChannelTheta lam v y) :=
    funext (optimalOutputPDF_eq_div_theta lam v)
  rw [hfun]
  exact (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).div
    (continuous_const.mul (continuous_uniformChannelTheta_right hlam hv))
    fun y ↦ mul_ne_zero (by positivity) (uniformChannelTheta_pos hlam hv y).ne'

/-- Global Lebesgue integrability of `optimalOutputPDF lam v` on $\mathbb{R}$ for $\lambda > 0$
and $v > 0$. -/
theorem integrable_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Integrable (optimalOutputPDF lam v) volume := by
  have hper : latticePeriodize v (optimalOutputPDF lam v) = fun _ ↦ (2 * v)⁻¹ :=
    funext (latticePeriodize_optimalOutputPDF hlam hv)
  refine (integrable_of_nonneg_latticePeriodize_Ioc hv
    (continuous_optimalOutputPDF hlam hv).aestronglyMeasurable
    (optimalOutputPDF_nonneg hlam hv)
    (ae_of_all _ (summable_optimalOutputPDF_periodize hlam hv)) ?_).1
  rw [hper]
  exact integrableOn_const (by simp [Real.volume_Ioc])

/-- Unit total integral $\int_{\mathbb{R}} g_{\lambda, v}(y)\,dy = 1$ for $\lambda > 0$ and
$v > 0$. -/
theorem integral_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    ∫ y : ℝ, optimalOutputPDF lam v y = 1 := by
  rw [integral_eq_setIntegral_latticePeriodize_Ioc hv (integrable_optimalOutputPDF hlam hv)]
  simp_rw [latticePeriodize_optimalOutputPDF hlam hv]
  rw [setIntegral_const, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
    smul_eq_mul, show v - -v = 2 * v by ring, mul_inv_cancel₀ (by positivity)]

/-- For $\lambda > 0$ and $v > 0$, `optimalOutputPDF lam v` is a Lebesgue probability density on
$\mathbb{R}$. -/
theorem isProbabilityDensity_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    IsProbabilityDensity (optimalOutputPDF lam v) :=
  ⟨optimalOutputPDF_nonneg hlam hv, integrable_optimalOutputPDF hlam hv,
    integral_optimalOutputPDF hlam hv⟩

/-- For $\lambda > 0$, $v > 0$, and $s \in \mathbb{R}$, the quadratically weighted periodized
series $\sum_{k \in \mathbb{Z}} (s + 2kv)^2 g_{\lambda, v}(s + 2kv)$ has sum
$(2v)^{-1} \Omega_{\lambda, v}(s) / \Theta_{\lambda, v}(s)$. -/
theorem hasSum_sq_mul_optimalOutputPDF_periodize {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (s : ℝ) :
    HasSum (fun k : ℤ ↦
      (s + 2 * (k : ℝ) * v) ^ 2 * optimalOutputPDF lam v (s + 2 * (k : ℝ) * v))
      ((2 * v)⁻¹ * (uniformChannelOmega lam v s / uniformChannelTheta lam v s)) := by
  have h := (summable_uniformChannelOmega_term hlam hv s).hasSum.mul_left
    ((2 * v)⁻¹ / uniformChannelTheta lam v s)
  rw [← uniformChannelOmega_def,
    show ((2 * v)⁻¹ / uniformChannelTheta lam v s) * uniformChannelOmega lam v s =
      (2 * v)⁻¹ * (uniformChannelOmega lam v s / uniformChannelTheta lam v s) by ring] at h
  refine h.congr_fun fun k ↦ ?_
  rw [optimalOutputPDF_eq_div_theta, uniformChannelTheta_add_two_mul]
  ring

private lemma continuous_omega_div_theta_right {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Continuous (fun s : ℝ ↦ uniformChannelOmega lam v s / uniformChannelTheta lam v s) :=
  (continuous_uniformChannelOmega_right hlam hv).div
    (continuous_uniformChannelTheta_right hlam hv)
    fun s ↦ (uniformChannelTheta_pos hlam hv s).ne'

/-- For $\lambda > 0$ and $v > 0$, `optimalOutputPDF lam v` has finite second moment. -/
theorem hasFiniteSecondMoment_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    HasFiniteSecondMoment (optimalOutputPDF lam v) := by
  refine ⟨isProbabilityDensity_optimalOutputPDF hlam hv, ?_⟩
  let h : ℝ → ℝ := fun y ↦ ‖y‖ ^ 2 * optimalOutputPDF lam v y
  have hsum (s : ℝ) :
      HasSum (fun k : ℤ ↦ h (s + 2 * (k : ℝ) * v))
        ((2 * v)⁻¹ * (uniformChannelOmega lam v s / uniformChannelTheta lam v s)) := by
    refine (hasSum_sq_mul_optimalOutputPDF_periodize hlam hv s).congr_fun fun k ↦ ?_
    dsimp only [h]
    rw [Real.norm_eq_abs, sq_abs]
  have hper : latticePeriodize v h =
      fun s : ℝ ↦ (2 * v)⁻¹ * (uniformChannelOmega lam v s / uniformChannelTheta lam v s) := by
    funext s
    rw [latticePeriodize_def]
    exact (hsum s).tsum_eq
  refine (integrable_of_nonneg_latticePeriodize_Ioc (h := h) hv
    ((continuous_norm.pow 2).mul (continuous_optimalOutputPDF hlam hv)).aestronglyMeasurable
    (fun y ↦ mul_nonneg (sq_nonneg _) (optimalOutputPDF_nonneg hlam hv y))
    (ae_of_all _ fun s ↦ (hsum s).summable) ?_).1
  rw [hper]
  exact ((continuous_const.mul
    (continuous_omega_div_theta_right hlam hv)).integrableOn_Icc).mono_set
    Set.Ioc_subset_Icc_self

/-- The second moment of `optimalOutputPDF lam v` equals `uniformChannelQ v lam` for
$\lambda > 0$ and $v > 0$. -/
theorem densitySecondMoment_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    densitySecondMoment (optimalOutputPDF lam v) = uniformChannelQ v lam := by
  let h : ℝ → ℝ := fun y ↦ ‖y‖ ^ 2 * optimalOutputPDF lam v y
  have hper : latticePeriodize v h =
      fun s : ℝ ↦ (2 * v)⁻¹ * (uniformChannelOmega lam v s / uniformChannelTheta lam v s) := by
    funext s
    rw [latticePeriodize_def]
    refine ((hasSum_sq_mul_optimalOutputPDF_periodize hlam hv s).congr_fun fun k ↦ ?_).tsum_eq
    dsimp only [h]
    rw [Real.norm_eq_abs, sq_abs]
  rw [densitySecondMoment_def,
    integral_eq_setIntegral_latticePeriodize_Ioc (h := h) hv
      (hasFiniteSecondMoment_optimalOutputPDF hlam hv).2,
    hper, integral_const_mul, ← uniformChannelQ_def]

/-- Pointwise logarithm formula
$\log g_{\lambda, v}(y) = -\lambda y^2 - \log(2v) - \log \Theta_{\lambda, v}([y]_v)$ for
$\lambda > 0$ and $v > 0$. -/
theorem log_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (y : ℝ) :
    Real.log (optimalOutputPDF lam v y) =
      -lam * y ^ 2 - Real.log (2 * v) -
        Real.log (uniformChannelTheta lam v (periodicResidue v y)) := by
  have hθ : 0 < uniformChannelTheta lam v (periodicResidue v y) :=
    uniformChannelTheta_pos hlam hv (periodicResidue v y)
  have h2v : 0 < 2 * v := by positivity
  rw [optimalOutputPDF_def, Real.log_div (Real.exp_pos _).ne' (mul_pos h2v hθ).ne',
    Real.log_exp, Real.log_mul h2v.ne' hθ.ne', sub_sub]

end OptimalOutputProperties

/-! ### 3. Cross-Entropy Identity and Automatic `f log f` Integrability for Feasible Densities -/

section FeasibleCrossEntropy

private lemma continuous_log_uniformChannelTheta_periodicResidue {lam v : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) :
    Continuous (fun y : ℝ ↦ Real.log (uniformChannelTheta lam v (periodicResidue v y))) := by
  have hfun : (fun y : ℝ ↦ Real.log (uniformChannelTheta lam v (periodicResidue v y))) =
      fun y : ℝ ↦ Real.log (uniformChannelTheta lam v y) := by
    funext y
    rw [uniformChannelTheta_periodicResidue]
  rw [hfun]
  exact (continuous_uniformChannelTheta_right hlam hv).log
    fun y ↦ (uniformChannelTheta_pos hlam hv y).ne'

private lemma exists_norm_log_uniformChannelTheta_le {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    ∃ C : ℝ, ∀ y : ℝ, ‖Real.log (uniformChannelTheta lam v (periodicResidue v y))‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s : ℝ ↦ Real.log (uniformChannelTheta lam v s))
    ((continuous_uniformChannelTheta_right hlam hv).log
      fun s ↦ (uniformChannelTheta_pos hlam hv s).ne').continuousOn
  refine ⟨C, fun y ↦ hC (periodicResidue v y) ?_⟩
  exact Set.Ico_subset_Icc_self (periodicResidue_mem_Ico hv y)

private lemma integrable_mul_log_theta_of_integrable {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    {f : ℝ → ℝ} (hf : Integrable f volume) :
    Integrable (fun y : ℝ ↦ f y * Real.log (uniformChannelTheta lam v (periodicResidue v y)))
      volume := by
  obtain ⟨C, hC⟩ := exists_norm_log_uniformChannelTheta_le hlam hv
  have h1 := hf.bdd_mul (c := C)
    (continuous_log_uniformChannelTheta_periodicResidue hlam hv).aestronglyMeasurable
    (ae_of_all _ hC)
  exact h1.congr (ae_of_all _ fun y ↦ mul_comm _ _)

private lemma integral_mul_log_theta_eq_setIntegral_Ico {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∫ y : ℝ, f y * Real.log (uniformChannelTheta lam v (periodicResidue v y)) =
      ∫ s in Set.Ico (-v) v,
        latticePeriodize v f s * Real.log (uniformChannelTheta lam v s) := by
  rw [integral_eq_setIntegral_latticePeriodize_Ico hv
    (integrable_mul_log_theta_of_integrable hlam hv hf)]
  refine setIntegral_congr_fun measurableSet_Ico fun s hs ↦ ?_
  rw [latticePeriodize_def, latticePeriodize_def, ← tsum_mul_right]
  congr 1
  funext k
  rw [periodicResidue_add_two_mul hv s k, periodicResidue_of_mem_Ico hv hs]

/-- For $\lambda > 0$, $v > 0$, and any density $f$ with `HasFiniteSecondMoment f`, the cross-term
$y \mapsto f(y) \log g_{\lambda, v}(y)$ is Lebesgue integrable on $\mathbb{R}$. -/
theorem integrable_mul_log_optimalOutputPDF_of_feasible {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    {f : ℝ → ℝ} (hf : HasFiniteSecondMoment f) :
    Integrable (fun y : ℝ ↦ f y * Real.log (optimalOutputPDF lam v y)) volume := by
  have hrew : (fun y : ℝ ↦ f y * Real.log (optimalOutputPDF lam v y)) =
      fun y : ℝ ↦
        -lam * (‖y‖ ^ 2 * f y) - Real.log (2 * v) * f y -
          f y * Real.log (uniformChannelTheta lam v (periodicResidue v y)) := by
    funext y
    rw [log_optimalOutputPDF hlam hv y, Real.norm_eq_abs, sq_abs]
    ring
  rw [hrew]
  exact ((hf.2.const_mul (-lam)).sub (hf.1.integrable.const_mul (Real.log (2 * v)))).sub
    (integrable_mul_log_theta_of_integrable hlam hv hf.1.integrable)

/-- Cross-entropy evaluation (`\label{eqn:1}`–`\label{eqn:3}`): for $\lambda > 0$, $v > 0$, and any
density $f$ with `HasFiniteSecondMoment f` and $\mathsf{P}_{\Lambda_v} f(s) = (2v)^{-1}$ for a.e.
$s \in [-v, v)$,
$-\int_{\mathbb{R}} f(y) \log g_{\lambda, v}(y)\,dy =
\lambda \mathbb{E}_f[Y^2] + \log(2v) + (2v)^{-1} \int_{[-v, v)} \log \Theta_{\lambda, v}(s)\,ds$. -/
theorem neg_integral_mul_log_optimalOutputPDF_of_feasible {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    {f : ℝ → ℝ} (hf : HasFiniteSecondMoment f)
    (hper : ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)), latticePeriodize v f s = (2 * v)⁻¹) :
    -∫ y : ℝ, f y * Real.log (optimalOutputPDF lam v y) =
      lam * densitySecondMoment f + Real.log (2 * v) +
        (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v, Real.log (uniformChannelTheta lam v s) := by
  have h1 : Integrable (fun y : ℝ ↦ -lam * (‖y‖ ^ 2 * f y)) volume := hf.2.const_mul (-lam)
  have h2 : Integrable (fun y : ℝ ↦ Real.log (2 * v) * f y) volume :=
    hf.1.integrable.const_mul (Real.log (2 * v))
  have h3 : Integrable
      (fun y : ℝ ↦ f y * Real.log (uniformChannelTheta lam v (periodicResidue v y))) volume :=
    integrable_mul_log_theta_of_integrable hlam hv hf.1.integrable
  have hrew : (fun y : ℝ ↦ f y * Real.log (optimalOutputPDF lam v y)) =
      fun y : ℝ ↦
        (-lam * (‖y‖ ^ 2 * f y) - Real.log (2 * v) * f y) -
          f y * Real.log (uniformChannelTheta lam v (periodicResidue v y)) := by
    funext y
    rw [log_optimalOutputPDF hlam hv y, Real.norm_eq_abs, sq_abs]
    ring
  have hθ_eq :
      ∫ s in Set.Ico (-v) v, latticePeriodize v f s * Real.log (uniformChannelTheta lam v s) =
        (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v, Real.log (uniformChannelTheta lam v s) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hper] with s hs
    rw [hs]
  have hint_eq :
      ∫ y : ℝ, f y * Real.log (optimalOutputPDF lam v y) =
        -lam * densitySecondMoment f - Real.log (2 * v) -
          (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v, Real.log (uniformChannelTheta lam v s) := by
    rw [hrew,
      integral_sub (f := fun y ↦ -lam * (‖y‖ ^ 2 * f y) - Real.log (2 * v) * f y)
        (g := fun y ↦ f y * Real.log (uniformChannelTheta lam v (periodicResidue v y)))
        (h1.sub h2) h3,
      integral_sub (f := fun y ↦ -lam * (‖y‖ ^ 2 * f y))
        (g := fun y ↦ Real.log (2 * v) * f y) h1 h2,
      integral_const_mul, integral_const_mul, ← densitySecondMoment_def,
      hf.1.integral_eq_one, mul_one,
      integral_mul_log_theta_eq_setIntegral_Ico hlam hv hf.1.integrable, hθ_eq]
  rw [hint_eq]
  ring

/-- Integrability of $y \mapsto g_{\lambda, v}(y) \log g_{\lambda, v}(y)$ on $\mathbb{R}$ for
$\lambda > 0$ and $v > 0$. -/
theorem integrable_mul_log_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    Integrable (fun y : ℝ ↦ optimalOutputPDF lam v y * Real.log (optimalOutputPDF lam v y))
      volume :=
  integrable_mul_log_optimalOutputPDF_of_feasible hlam hv
    (hasFiniteSecondMoment_optimalOutputPDF hlam hv)

/-- Exact differential entropy of `optimalOutputPDF lam v` for $\lambda > 0$ and $v > 0$:
$h(g_{\lambda, v}) = \lambda Q_v(\lambda) + \log(2v) +
(2v)^{-1} \int_{[-v, v)} \log \Theta_{\lambda, v}(s)\,ds$. -/
theorem shannonDiffEntropy_optimalOutputPDF {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) :
    shannonDiffEntropy (optimalOutputPDF lam v) =
      lam * uniformChannelQ v lam + Real.log (2 * v) +
        (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v, Real.log (uniformChannelTheta lam v s) := by
  rw [shannonDiffEntropy_def,
    neg_integral_mul_log_optimalOutputPDF_of_feasible hlam hv
      (hasFiniteSecondMoment_optimalOutputPDF hlam hv)
      (ae_of_all _ (latticePeriodize_optimalOutputPDF hlam hv)),
    densitySecondMoment_optimalOutputPDF hlam hv]

/-- Exact differential entropy formula (`\label{eqn:hg}`) when $Q_v(\lambda) = q$:
$h(g_{\lambda, v}) = \lambda q + \log(2v) +
(2v)^{-1} \int_{[-v, v)} \log \Theta_{\lambda, v}(s)\,ds$. -/
theorem shannonDiffEntropy_optimalOutputPDF_of_eq {lam v q : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hQ : uniformChannelQ v lam = q) :
    shannonDiffEntropy (optimalOutputPDF lam v) =
      lam * q + Real.log (2 * v) +
        (2 * v)⁻¹ * ∫ s in Set.Ico (-v) v, Real.log (uniformChannelTheta lam v s) := by
  rw [shannonDiffEntropy_optimalOutputPDF hlam hv, hQ]

/-- Any probability density $f$ whose lattice periodization equals $(2v)^{-1}$ a.e. on $[-v, v)$
satisfies the global a.e. upper bound $f(y) \le (2v)^{-1}$. -/
theorem ae_le_inv_two_mul_of_latticePeriodize {v : ℝ} (hv : 0 < v) {f : ℝ → ℝ}
    (hf : IsProbabilityDensity f)
    (hper : ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)), latticePeriodize v f s = (2 * v)⁻¹) :
    ∀ᵐ y : ℝ ∂volume, f y ≤ (2 * v)⁻¹ := by
  have hsum_ae :
      ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ico (-v) v →
        Summable (fun j : ℤ ↦ f (s + 2 * (j : ℝ) * v)) :=
    (ae_restrict_iff' measurableSet_Ico).mp
      (ae_summable_periodize_Ico_of_integrable hv hf.integrable)
  have hper_ae :
      ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ico (-v) v → latticePeriodize v f s = (2 * v)⁻¹ :=
    (ae_restrict_iff' measurableSet_Ico).mp hper
  have hbase (k : ℤ) :
      ∀ᵐ s : ℝ ∂volume, s ∈ Set.Ico (-v) v → f (s + 2 * (k : ℝ) * v) ≤ (2 * v)⁻¹ := by
    filter_upwards [hsum_ae, hper_ae] with s hs hps hmem
    rw [← hps hmem, latticePeriodize_def]
    exact (hs hmem).le_tsum k fun j _ ↦ hf.nonneg (s + 2 * (j : ℝ) * v)
  have hpull (k : ℤ) :
      ∀ᵐ y : ℝ ∂volume,
        y - 2 * (k : ℝ) * v ∈ Set.Ico (-v) v →
          f (y - 2 * (k : ℝ) * v + 2 * (k : ℝ) * v) ≤ (2 * v)⁻¹ :=
    (measurePreserving_sub_right volume (2 * (k : ℝ) * v)).quasiMeasurePreserving.ae (hbase k)
  filter_upwards [ae_all_iff.mpr hpull] with y hy
  have hmem : y - 2 * (periodicQuotient v y : ℝ) * v ∈ Set.Ico (-v) v := by
    rw [← periodicResidue_def]
    exact periodicResidue_mem_Ico hv y
  simpa only [sub_add_cancel] using hy (periodicQuotient v y) hmem

/-- Automatic Lebesgue integrability of $y \mapsto f(y) \log f(y)$ for any density $f$ satisfying
`HasFiniteSecondMoment f` and $\mathsf{P}_{\Lambda_v} f(s) = (2v)^{-1}$ for a.e.
$s \in [-v, v)$. -/
theorem integrable_mul_log_of_feasible {v : ℝ} (hv : 0 < v) {f : ℝ → ℝ}
    (hf : HasFiniteSecondMoment f)
    (hper : ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)), latticePeriodize v f s = (2 * v)⁻¹) :
    Integrable (fun y : ℝ ↦ f y * Real.log (f y)) volume := by
  let g := optimalOutputPDF 1 v
  have hg_int : Integrable g volume := integrable_optimalOutputPDF one_pos hv
  have hfg_int : Integrable (fun y : ℝ ↦ f y * Real.log (g y)) volume :=
    integrable_mul_log_optimalOutputPDF_of_feasible one_pos hv hf
  have hL_int : Integrable (fun y : ℝ ↦ f y * Real.log (g y) + (f y - g y)) volume :=
    hfg_int.add (hf.1.integrable.sub hg_int)
  have hU_int : Integrable (fun y : ℝ ↦ (1 + (2 * v)⁻¹) * f y) volume :=
    hf.1.integrable.const_mul (1 + (2 * v)⁻¹)
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ f y * Real.log (f y)) volume :=
    (Real.continuous_mul_log.comp_aestronglyMeasurable hf.1.integrable.1)
  refine (hL_int.norm.add hU_int.norm).mono' hmeas ?_
  filter_upwards [ae_le_inv_two_mul_of_latticePeriodize hv hf.1 hper] with y hfy_le
  have hfy_nn : 0 ≤ f y := hf.1.nonneg y
  have hgy_pos : 0 < g y := optimalOutputPDF_pos one_pos hv y
  have hlower : f y * Real.log (g y) + (f y - g y) ≤ f y * Real.log (f y) := by
    have hklein :=
      Real.sub_le_mul_log_sub_mul_log hfy_nn hgy_pos.le (fun h0 ↦ absurd h0 hgy_pos.ne')
    linarith
  have hupper : f y * Real.log (f y) ≤ (1 + (2 * v)⁻¹) * f y := by
    rcases hfy_nn.eq_or_lt with h0 | hfy_pos
    · simp [← h0]
    · have hlog : Real.log (f y) ≤ 1 + (2 * v)⁻¹ := by
        have h1 := Real.log_le_sub_one_of_pos hfy_pos
        linarith
      nlinarith
  rw [Real.norm_eq_abs, Pi.add_apply, Real.norm_eq_abs, Real.norm_eq_abs]
  rcases le_total 0 (f y * Real.log (f y)) with hpos | hneg
  · rw [abs_of_nonneg hpos]
    exact le_add_of_nonneg_of_le (abs_nonneg _) (hupper.trans (le_abs_self _))
  · rw [abs_of_nonpos hneg]
    have h1 : -(f y * Real.log (f y)) ≤ |f y * Real.log (g y) + (f y - g y)| :=
      (neg_le_neg hlower).trans (neg_le_abs _)
    linarith [abs_nonneg ((1 + (2 * v)⁻¹) * f y)]

end FeasibleCrossEntropy

/-! ### 4. Constrained Entropy Maximization and Uniqueness (`\label{lem:entmax}`) -/

section ConstrainedEntropyMaximization

private lemma shannonDiffEntropy_optimalOutputPDF_sub_eq {lam v q : ℝ} (hlam : 0 < lam)
    (hv : 0 < v) (hQ : uniformChannelQ v lam = q) {f : ℝ → ℝ} (hf : HasFiniteSecondMoment f)
    (hper : ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)), latticePeriodize v f s = (2 * v)⁻¹) :
    Integrable (fun y : ℝ ↦ f y * Real.log (f y / optimalOutputPDF lam v y)) volume ∧
      shannonDiffEntropy (optimalOutputPDF lam v) - shannonDiffEntropy f =
        densityRelEntropy volume f (optimalOutputPDF lam v) +
          lam * (q - densitySecondMoment f) := by
  have hf_log : Integrable (fun y : ℝ ↦ f y * Real.log (f y)) volume :=
    integrable_mul_log_of_feasible hv hf hper
  have hfg_log : Integrable (fun y : ℝ ↦ f y * Real.log (optimalOutputPDF lam v y)) volume :=
    integrable_mul_log_optimalOutputPDF_of_feasible hlam hv hf
  have hdiv_eq : (fun y : ℝ ↦ f y * Real.log (f y / optimalOutputPDF lam v y)) =
      fun y : ℝ ↦ f y * Real.log (f y) - f y * Real.log (optimalOutputPDF lam v y) := by
    funext y
    by_cases hy : f y = 0
    · simp [hy]
    · rw [Real.log_div hy (optimalOutputPDF_pos hlam hv y).ne', mul_sub]
  have hdiv_int :
      Integrable (fun y : ℝ ↦ f y * Real.log (f y / optimalOutputPDF lam v y)) volume := by
    rw [hdiv_eq]
    exact hf_log.sub hfg_log
  refine ⟨hdiv_int, ?_⟩
  have hcross := neg_integral_mul_log_optimalOutputPDF_of_feasible hlam hv hf hper
  have hopt := shannonDiffEntropy_optimalOutputPDF_of_eq hlam hv hQ
  have hent_f : shannonDiffEntropy f = -∫ y : ℝ, f y * Real.log (f y) := shannonDiffEntropy_def f
  have hrel :
      densityRelEntropy volume f (optimalOutputPDF lam v) =
        (∫ y : ℝ, f y * Real.log (f y)) -
          ∫ y : ℝ, f y * Real.log (optimalOutputPDF lam v y) := by
    rw [densityRelEntropy_def, hdiv_eq, integral_sub hf_log hfg_log]
  linarith

private lemma densityRelEntropy_nonneg_of_pos {f g : ℝ → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hg_pos : ∀ y, 0 < g y)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hint_eq : ∫ y, f y = ∫ y, g y)
    (hdiv_int : Integrable (fun y ↦ f y * Real.log (f y / g y)) volume) :
    0 ≤ densityRelEntropy volume f g := by
  let D : ℝ → ℝ := fun y ↦ f y * Real.log (f y / g y) - (f y - g y)
  have hD_nn : ∀ y, 0 ≤ D y := fun y ↦ by
    dsimp only [D]
    rcases (hf_nn y).eq_or_lt with h0 | hfy_pos
    · rw [← h0, zero_mul, zero_sub, zero_sub, neg_neg]
      exact (hg_pos y).le
    · have hle : Real.log (g y / f y) + 1 ≤ g y / f y := by
        calc Real.log (g y / f y) + 1
            ≤ Real.exp (Real.log (g y / f y)) := Real.add_one_le_exp _
          _ = g y / f y := Real.exp_log (div_pos (hg_pos y) hfy_pos)
      have hmul : f y * Real.log (g y / f y) + f y ≤ g y := by
        have h := mul_le_mul_of_nonneg_left hle hfy_pos.le
        rwa [mul_add, mul_one, mul_div_cancel₀ _ hfy_pos.ne'] at h
      have hlog : Real.log (f y / g y) = -Real.log (g y / f y) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog]
      linarith
  have hD_int : Integrable D volume := hdiv_int.sub (hf_int.sub hg_int)
  have hD_integral : ∫ y, D y = densityRelEntropy volume f g := by
    dsimp only [D]
    have hfg_int : Integrable (fun y ↦ f y - g y) volume := hf_int.sub hg_int
    rw [integral_sub hdiv_int hfg_int, integral_sub hf_int hg_int, hint_eq, sub_self,
      sub_zero, densityRelEntropy_def]
  rw [← hD_integral]
  exact integral_nonneg hD_nn

private lemma ae_eq_of_densityRelEntropy_eq_zero {f g : ℝ → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hg_pos : ∀ y, 0 < g y)
    (hf_int : Integrable f volume) (hg_int : Integrable g volume)
    (hint_eq : ∫ y, f y = ∫ y, g y)
    (hdiv_int : Integrable (fun y ↦ f y * Real.log (f y / g y)) volume)
    (hzero : densityRelEntropy volume f g = 0) :
    f =ᵐ[volume] g := by
  let D : ℝ → ℝ := fun y ↦ f y * Real.log (f y / g y) - (f y - g y)
  have hD_nn : ∀ y, 0 ≤ D y := fun y ↦ by
    dsimp only [D]
    rcases (hf_nn y).eq_or_lt with h0 | hfy_pos
    · rw [← h0, zero_mul, zero_sub, zero_sub, neg_neg]
      exact (hg_pos y).le
    · have hle : Real.log (g y / f y) + 1 ≤ g y / f y := by
        calc Real.log (g y / f y) + 1
            ≤ Real.exp (Real.log (g y / f y)) := Real.add_one_le_exp _
          _ = g y / f y := Real.exp_log (div_pos (hg_pos y) hfy_pos)
      have hmul : f y * Real.log (g y / f y) + f y ≤ g y := by
        have h := mul_le_mul_of_nonneg_left hle hfy_pos.le
        rwa [mul_add, mul_one, mul_div_cancel₀ _ hfy_pos.ne'] at h
      have hlog : Real.log (f y / g y) = -Real.log (g y / f y) := by
        rw [← Real.log_inv, inv_div]
      rw [hlog]
      linarith
  have hD_int : Integrable D volume := hdiv_int.sub (hf_int.sub hg_int)
  have hD_integral : ∫ y, D y = 0 := by
    dsimp only [D]
    have hfg_int : Integrable (fun y ↦ f y - g y) volume := hf_int.sub hg_int
    rw [integral_sub hdiv_int hfg_int, integral_sub hf_int hg_int, hint_eq, sub_self,
      sub_zero, ← densityRelEntropy_def, hzero]
  have hD_ae : D =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hD_nn) hD_int).mp hD_integral
  filter_upwards [hD_ae] with y hy
  dsimp only [D, Pi.zero_apply] at hy
  rcases (hf_nn y).eq_or_lt with h0 | hfy_pos
  · rw [← h0, zero_mul, zero_sub, zero_sub, neg_neg] at hy
    exact absurd hy (hg_pos y).ne'
  · by_contra hne
    have hdiv_ne : g y / f y ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hfy_pos.ne').mp h1).symm
    have hlog_ne : Real.log (g y / f y) ≠ 0 := by
      intro h0
      apply hdiv_ne
      calc g y / f y = Real.exp (Real.log (g y / f y)) :=
            (Real.exp_log (div_pos (hg_pos y) hfy_pos)).symm
        _ = Real.exp 0 := by rw [h0]
        _ = 1 := Real.exp_zero
    have hlt : Real.log (g y / f y) + 1 < g y / f y := by
      calc Real.log (g y / f y) + 1
          < Real.exp (Real.log (g y / f y)) := Real.add_one_lt_exp hlog_ne
        _ = g y / f y := Real.exp_log (div_pos (hg_pos y) hfy_pos)
    have hmul : f y * Real.log (g y / f y) + f y < g y := by
      have h := mul_lt_mul_of_pos_left hlt hfy_pos
      rwa [mul_add, mul_one, mul_div_cancel₀ _ hfy_pos.ne'] at h
    have hlog : Real.log (f y / g y) = -Real.log (g y / f y) := by
      rw [← Real.log_inv, inv_div]
    rw [hlog] at hy
    linarith

/-- Constrained differential entropy upper bound (`\label{lem:entmax}`): if $\lambda > 0$, $v > 0$,
$Q_v(\lambda) = q$, and $f$ is any probability density with `HasFiniteSecondMoment f`,
$\mathbb{E}_f[Y^2] \le q$, and $\mathsf{P}_{\Lambda_v} f(s) = (2v)^{-1}$ for a.e.
$s \in [-v, v)$, then $h(f) \le h(g_{\lambda, v})$. -/
theorem shannonDiffEntropy_le_optimalOutputPDF {lam v q : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hQ : uniformChannelQ v lam = q) {f : ℝ → ℝ} (hf : HasFiniteSecondMoment f)
    (hmom : densitySecondMoment f ≤ q)
    (hper : ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)), latticePeriodize v f s = (2 * v)⁻¹) :
    shannonDiffEntropy f ≤ shannonDiffEntropy (optimalOutputPDF lam v) := by
  obtain ⟨hdiv_int, hdiff⟩ := shannonDiffEntropy_optimalOutputPDF_sub_eq hlam hv hQ hf hper
  have hg_prob := isProbabilityDensity_optimalOutputPDF hlam hv
  have hkl : 0 ≤ densityRelEntropy volume f (optimalOutputPDF lam v) :=
    densityRelEntropy_nonneg_of_pos hf.1.nonneg (optimalOutputPDF_pos hlam hv)
      hf.1.integrable hg_prob.integrable
      (hf.1.integral_eq_one.trans hg_prob.integral_eq_one.symm)
      hdiv_int
  have hslack : 0 ≤ lam * (q - densitySecondMoment f) :=
    mul_nonneg hlam.le (sub_nonneg.mpr hmom)
  linarith

/-- Uniqueness of the constrained entropy maximizer (`\label{lem:entmax}`): under the hypotheses of
`shannonDiffEntropy_le_optimalOutputPDF`, $h(f) = h(g_{\lambda, v})$ if and only if
$f =ᵐ[\mathrm{volume}] g_{\lambda, v}$. -/
theorem shannonDiffEntropy_eq_optimalOutputPDF_iff {lam v q : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hQ : uniformChannelQ v lam = q) {f : ℝ → ℝ} (hf : HasFiniteSecondMoment f)
    (hmom : densitySecondMoment f ≤ q)
    (hper : ∀ᵐ s ∂(volume.restrict (Set.Ico (-v) v)), latticePeriodize v f s = (2 * v)⁻¹) :
    shannonDiffEntropy f = shannonDiffEntropy (optimalOutputPDF lam v) ↔
      f =ᵐ[volume] optimalOutputPDF lam v := by
  refine ⟨fun heq ↦ ?_, fun hae ↦ ?_⟩
  · obtain ⟨hdiv_int, hdiff⟩ := shannonDiffEntropy_optimalOutputPDF_sub_eq hlam hv hQ hf hper
    have hg_prob := isProbabilityDensity_optimalOutputPDF hlam hv
    have hkl : 0 ≤ densityRelEntropy volume f (optimalOutputPDF lam v) :=
      densityRelEntropy_nonneg_of_pos hf.1.nonneg (optimalOutputPDF_pos hlam hv)
        hf.1.integrable hg_prob.integrable
        (hf.1.integral_eq_one.trans hg_prob.integral_eq_one.symm)
        hdiv_int
    have hslack : 0 ≤ lam * (q - densitySecondMoment f) :=
      mul_nonneg hlam.le (sub_nonneg.mpr hmom)
    have hkl_zero : densityRelEntropy volume f (optimalOutputPDF lam v) = 0 := by linarith
    exact ae_eq_of_densityRelEntropy_eq_zero hf.1.nonneg (optimalOutputPDF_pos hlam hv)
      hf.1.integrable hg_prob.integrable
      (hf.1.integral_eq_one.trans hg_prob.integral_eq_one.symm)
      hdiv_int hkl_zero
  · rw [shannonDiffEntropy_def, shannonDiffEntropy_def]
    exact congrArg Neg.neg (integral_congr_ae (hae.mono fun y hy ↦ by dsimp only; rw [hy]))

end ConstrainedEntropyMaximization

end Papers.arxiv_2607_14352
end
