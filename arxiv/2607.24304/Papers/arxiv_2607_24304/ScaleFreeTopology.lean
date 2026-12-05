module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantari Ghosh, Saumik Bhattacharya,
   Partha Pratim Chakrabarti, "Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping
   Points in Networked Langevin Dynamics AI Sycophancy", arXiv:2607.24304 (v1),
   https://arxiv.org/abs/2607.24304v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Pareto
public import Papers.arxiv_2607_24304.MicroscopicNetwork
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Continuous Scale-Free Degree Distribution and Hub Topological Weight

This module formalizes the continuous power-law scale-free network degree distribution, global
average degree, hub pool cutoff inversion, effective topological weight `ω_SF`, and
ultra-heterogeneous `γ → 2⁺` and homogeneous `γ → ∞` limits from Section 2.1 (*The Microscopic
Coupled Equations*) of Sayantari Ghosh, Saumik Bhattacharya, and Partha Pratim Chakrabarti,
*"Teacher Knows It Best: Spontaneous Symmetry Breaking and Tipping Points in Networked Langevin
Dynamics AI Sycophancy"* (`arXiv:2607.24304v1`).

## Main declarations

* `Papers.arxiv_2607_24304.scaleFreeDensity`: continuous power-law degree density
  `P(k) = (γ - 1) m^(γ - 1) k^(-γ)` on `[m, ∞)`, defined canonically via
  `ProbabilityTheory.paretoPDFReal m (γ - 1)`, with explicit tail `IntegrableOn` witnesses.
* `Papers.arxiv_2607_24304.scaleFreeAvgDegree`: global average degree
  `⟨k⟩ = m (γ - 1) / (γ - 2)`, verified equal both to `∫_{m}^∞ k P(k) dk` and to the mean of
  `ProbabilityTheory.paretoMeasure m (γ - 1)`.
* `Papers.arxiv_2607_24304.poolCutoff`: hub degree cutoff `K_pool = m (ρ / f)^(-1 / (γ - 1))`
  and exact inversion of `ρ = f ∫_{K_pool}^∞ P(k) dk`.
* `Papers.arxiv_2607_24304.omegaSF`: effective scale-free topological weight
  `ω_SF(ρ, γ, f) = f^(1 / (γ - 1)) ρ^((γ - 2) / (γ - 1))`, strict hub amplification
  `ρ < ω_SF(ρ, γ, f) < f`, ultra-heterogeneous limit `ω_SF(ρ, γ, f) → f` as `γ → 2⁺`, and
  homogeneous limit `ω_SF(ρ, γ, f) → ω_ER(ρ)` as `γ → ∞`.
* `Papers.arxiv_2607_24304.errata_line483_counterexample`: genuine-carrier counterexample to the
  intermediate omitted-cutoff expression printed on `main.tex` L483.

## Source correspondence

* Continuous power-law degree distribution and global average degree:
  `main.tex` L470–474.
* Hub pool cutoff and inversion: `main.tex` L475–480.
* Effective scale-free topological weight `ω_SF`, Erdős–Rényi comparison, and `γ → 2` limit:
  `main.tex` L459–461, L481–486.

## Formalization Notes

* In `main.tex` L483 (`arXiv:2607.24304v1`), the intermediate display
  `(f / ⟨k⟩) [((γ - 1) / (γ - 2)) m^(γ - 1)]` omits the cutoff factor `K_pool^(2 - γ)` from
  `∫_{K_pool}^∞ k P(k) dk`; line L484 immediately restores this factor to yield the exact formula
  `f (m / K_pool)^(γ - 2) = f^(1 / (γ - 1)) ρ^((γ - 2) / (γ - 1))`. See
  `errata_line483_counterexample`, `integral_mul_scaleFreeDensity_Ici`, and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_24304

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

/-- Continuous power-law degree density `P(k) = (γ - 1) m^(γ - 1) k^(-γ)` on `[m, ∞)` (and `0`
below `m`), represented canonically by `ProbabilityTheory.paretoPDFReal m (γ - 1)`. -/
noncomputable def scaleFreeDensity (m γ k : ℝ) : ℝ :=
  ProbabilityTheory.paretoPDFReal m (γ - 1) k

lemma scaleFreeDensity_def (m γ k : ℝ) :
    scaleFreeDensity m γ k = ProbabilityTheory.paretoPDFReal m (γ - 1) k := by rfl

/-- On `[m, ∞)` with `m > 0` and `γ > 1`, `scaleFreeDensity m γ k` equals
`(γ - 1) * m ^ (γ - 1) * k ^ (-γ)`. -/
theorem scaleFreeDensity_of_le {m γ k : ℝ} (hm : 0 < m) (hγ : 1 < γ) (hk : m ≤ k) :
    scaleFreeDensity m γ k = (γ - 1) * m ^ (γ - 1) * k ^ (-γ) := by
  have hr : 0 ≤ γ - 1 := by linarith
  have hkpos : 0 < k := lt_of_lt_of_le hm hk
  have hpdf := ProbabilityTheory.paretoPDF_of_le (t := m) (r := γ - 1) hk
  have hnn1 : 0 ≤ ProbabilityTheory.paretoPDFReal m (γ - 1) k :=
    ProbabilityTheory.paretoPDFReal_nonneg hm.le hr k
  have hnn2 : 0 ≤ (γ - 1) * m ^ (γ - 1) * k ^ (-(γ - 1 + 1)) := by positivity
  have heq : ProbabilityTheory.paretoPDFReal m (γ - 1) k =
      (γ - 1) * m ^ (γ - 1) * k ^ (-(γ - 1 + 1)) :=
    (ENNReal.ofReal_eq_ofReal_iff hnn1 hnn2).mp hpdf
  unfold scaleFreeDensity
  rw [heq]
  ring_nf

/-- Below the minimum degree `m`, `scaleFreeDensity` vanishes. -/
theorem scaleFreeDensity_of_lt {m γ k : ℝ} (hm : 0 ≤ m) (hγ : 1 ≤ γ) (hk : k < m) :
    scaleFreeDensity m γ k = 0 := by
  have hr : 0 ≤ γ - 1 := by linarith
  have hnn : 0 ≤ ProbabilityTheory.paretoPDFReal m (γ - 1) k :=
    ProbabilityTheory.paretoPDFReal_nonneg hm hr k
  have h0 : ENNReal.ofReal (ProbabilityTheory.paretoPDFReal m (γ - 1) k) = 0 :=
    ProbabilityTheory.paretoPDF_of_lt hk
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp h0) hnn

/-- `scaleFreeDensity m γ` is integrable on `[K, ∞)` for `m > 0`, `γ > 1`, and `K ≥ m`. -/
theorem integrableOn_scaleFreeDensity_Ici {m γ K : ℝ} (hm : 0 < m) (hγ : 1 < γ) (hK : m ≤ K) :
    IntegrableOn (scaleFreeDensity m γ) (Ici K) := by
  have hKpos : 0 < K := lt_of_lt_of_le hm hK
  have hcongr : EqOn (fun k : ℝ ↦ (γ - 1) * m ^ (γ - 1) * k ^ (-γ))
      (scaleFreeDensity m γ) (Ici K) :=
    fun k hk ↦ (scaleFreeDensity_of_le hm hγ (hK.trans hk)).symm
  refine IntegrableOn.congr_fun ?_ hcongr measurableSet_Ici
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by linarith) hKpos).const_mul ((γ - 1) * m ^ (γ - 1))

/-- Tail probability mass of the continuous scale-free density above `K ≥ m`:
`∫_{K}^∞ P(k) dk = (m / K) ^ (γ - 1)`. -/
theorem integral_scaleFreeDensity_Ici {m γ K : ℝ} (hm : 0 < m) (hγ : 1 < γ) (hK : m ≤ K) :
    ∫ k in Ici K, scaleFreeDensity m γ k = (m / K) ^ (γ - 1) := by
  have hKpos : 0 < K := lt_of_lt_of_le hm hK
  have hcongr : EqOn (scaleFreeDensity m γ)
      (fun k : ℝ ↦ (γ - 1) * m ^ (γ - 1) * k ^ (-γ)) (Ici K) :=
    fun k hk ↦ scaleFreeDensity_of_le hm hγ (hK.trans hk)
  rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hKpos]
  have hne : -γ + 1 ≠ 0 := by linarith
  rw [div_rpow hm.le hKpos.le]
  have hKpow : K ^ (-γ + 1) = (K ^ (γ - 1))⁻¹ := by
    rw [← rpow_neg hKpos.le]
    congr 1
    ring
  rw [hKpow]
  field_simp [hne]
  ring

/-- The continuous scale-free degree density integrates to `1` over `[m, ∞)`. -/
theorem integral_scaleFreeDensity_Ici_self {m γ : ℝ} (hm : 0 < m) (hγ : 1 < γ) :
    ∫ k in Ici m, scaleFreeDensity m γ k = 1 := by
  rw [integral_scaleFreeDensity_Ici hm hγ le_rfl, div_self hm.ne', one_rpow]

/-- Closed-form global average degree `⟨k⟩ = m (γ - 1) / (γ - 2)` of a continuous scale-free
network with minimum degree `m > 0` and power-law exponent `γ > 2`. -/
noncomputable def scaleFreeAvgDegree (m γ : ℝ) : ℝ :=
  m * ((γ - 1) / (γ - 2))

lemma scaleFreeAvgDegree_def (m γ : ℝ) :
    scaleFreeAvgDegree m γ = m * ((γ - 1) / (γ - 2)) := by rfl

/-- For `m > 0` and `γ > 2`, the global average degree `⟨k⟩` is strictly positive. -/
theorem scaleFreeAvgDegree_pos {m γ : ℝ} (hm : 0 < m) (hγ : 2 < γ) :
    0 < scaleFreeAvgDegree m γ := by
  unfold scaleFreeAvgDegree
  have h1 : 0 < γ - 1 := by linarith
  have h2 : 0 < γ - 2 := by linarith
  positivity

/-- The degree-weighted density `k ↦ k * scaleFreeDensity m γ k` is integrable on `[K, ∞)` for
`m > 0`, `γ > 2`, and `K ≥ m`. -/
theorem integrableOn_mul_scaleFreeDensity_Ici {m γ K : ℝ} (hm : 0 < m) (hγ : 2 < γ) (hK : m ≤ K) :
    IntegrableOn (fun k : ℝ ↦ k * scaleFreeDensity m γ k) (Ici K) := by
  have hKpos : 0 < K := lt_of_lt_of_le hm hK
  have hγ1 : 1 < γ := by linarith
  have hcongr : EqOn (fun k : ℝ ↦ ((γ - 1) * m ^ (γ - 1)) * k ^ (1 - γ))
      (fun k : ℝ ↦ k * scaleFreeDensity m γ k) (Ici K) := by
    intro k hk
    dsimp only
    have hkpos : 0 < k := lt_of_lt_of_le hKpos hk
    rw [scaleFreeDensity_of_le hm hγ1 (hK.trans hk)]
    calc (γ - 1) * m ^ (γ - 1) * k ^ (1 - γ)
        = (γ - 1) * m ^ (γ - 1) * (k ^ (1 : ℝ) * k ^ (-γ)) := by
          rw [← rpow_add hkpos]; ring_nf
      _ = k * ((γ - 1) * m ^ (γ - 1) * k ^ (-γ)) := by rw [rpow_one]; ring
  refine IntegrableOn.congr_fun ?_ hcongr measurableSet_Ici
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_Ioi_rpow_of_lt (by linarith) hKpos).const_mul ((γ - 1) * m ^ (γ - 1))

/-- Tail first moment of the continuous scale-free distribution above any cutoff `K ≥ m`:
`∫_{K}^∞ k P(k) dk = ((γ - 1) / (γ - 2)) m^(γ - 1) K^(2 - γ)`. -/
theorem integral_mul_scaleFreeDensity_Ici {m γ K : ℝ} (hm : 0 < m) (hγ : 2 < γ) (hK : m ≤ K) :
    ∫ k in Ici K, k * scaleFreeDensity m γ k =
      ((γ - 1) / (γ - 2)) * m ^ (γ - 1) * K ^ (2 - γ) := by
  have hKpos : 0 < K := lt_of_lt_of_le hm hK
  have hγ1 : 1 < γ := by linarith
  have hcongr : EqOn (fun k : ℝ ↦ k * scaleFreeDensity m γ k)
      (fun k : ℝ ↦ ((γ - 1) * m ^ (γ - 1)) * k ^ (1 - γ)) (Ici K) := by
    intro k hk
    dsimp only
    have hkpos : 0 < k := lt_of_lt_of_le hKpos hk
    rw [scaleFreeDensity_of_le hm hγ1 (hK.trans hk)]
    calc k * ((γ - 1) * m ^ (γ - 1) * k ^ (-γ))
        = (γ - 1) * m ^ (γ - 1) * (k ^ (1 : ℝ) * k ^ (-γ)) := by rw [rpow_one]; ring
      _ = (γ - 1) * m ^ (γ - 1) * k ^ (1 - γ) := by
          rw [← rpow_add hkpos]
          ring_nf
  rw [setIntegral_congr_fun measurableSet_Ici hcongr, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hKpos]
  have h2 : γ - 2 ≠ 0 := by linarith
  have h2' : 2 - γ ≠ 0 := by linarith
  have hexp : (1 - γ) + 1 = 2 - γ := by ring
  rw [hexp]
  field_simp [h2, h2']
  ring

/-- Global average degree identity `∫_{m}^∞ k P(k) dk = m (γ - 1) / (γ - 2)` for `m > 0, γ > 2`. -/
theorem integral_mul_scaleFreeDensity_Ici_self {m γ : ℝ} (hm : 0 < m) (hγ : 2 < γ) :
    ∫ k in Ici m, k * scaleFreeDensity m γ k = scaleFreeAvgDegree m γ := by
  rw [integral_mul_scaleFreeDensity_Ici hm hγ le_rfl]
  unfold scaleFreeAvgDegree
  have hm_pow : m ^ (γ - 1) * m ^ (2 - γ) = m := by
    rw [← rpow_add hm]
    have hexp : (γ - 1) + (2 - γ) = 1 := by ring
    rw [hexp, rpow_one]
  calc ((γ - 1) / (γ - 2)) * m ^ (γ - 1) * m ^ (2 - γ)
      = ((γ - 1) / (γ - 2)) * (m ^ (γ - 1) * m ^ (2 - γ)) := by ring
    _ = m * ((γ - 1) / (γ - 2)) := by rw [hm_pow]; ring

/-- Measure-theoretic Pareto expectation bridge: the mean of `ProbabilityTheory.paretoMeasure`
with scale `m` and shape `γ - 1` equals `scaleFreeAvgDegree m γ`. -/
theorem integral_id_paretoMeasure_eq_scaleFreeAvgDegree {m γ : ℝ} (hm : 0 < m) (hγ : 2 < γ) :
    ∫ k : ℝ, k ∂ProbabilityTheory.paretoMeasure m (γ - 1) = scaleFreeAvgDegree m γ := by
  rw [TauCeti.Probability.integral_id_paretoMeasure hm (by linarith)]
  unfold scaleFreeAvgDegree
  have hsub : γ - 1 - 1 = γ - 2 := by ring
  rw [hsub]
  ring

/-- Hub degree cutoff `K_pool = m (ρ / f)^(-1 / (γ - 1))` above which hubs are targeted with
conversion efficiency `f` to achieve aware fraction `ρ`. -/
noncomputable def poolCutoff (m γ f ρ : ℝ) : ℝ :=
  m * (ρ / f) ^ (-(1 / (γ - 1)))

lemma poolCutoff_def (m γ f ρ : ℝ) :
    poolCutoff m γ f ρ = m * (ρ / f) ^ (-(1 / (γ - 1))) := by rfl

/-- Under `0 < m`, `1 < γ`, and `0 < ρ ≤ f`, the hub pool cutoff satisfies `m ≤ K_pool` (and
hence `0 < K_pool`). -/
theorem le_poolCutoff {m γ f ρ : ℝ} (hm : 0 < m) (hγ : 1 < γ) (hρ : 0 < ρ) (hρf : ρ ≤ f) :
    m ≤ poolCutoff m γ f ρ := by
  unfold poolCutoff
  have hf : 0 < f := lt_of_lt_of_le hρ hρf
  have hdiv_pos : 0 < ρ / f := div_pos hρ hf
  have hdiv_le : ρ / f ≤ 1 := (div_le_one hf).mpr hρf
  have hexp_neg : -(1 / (γ - 1)) ≤ 0 := by
    have : 0 ≤ 1 / (γ - 1) := by positivity
    linarith
  have hge1 : 1 ≤ (ρ / f) ^ (-(1 / (γ - 1))) :=
    one_le_rpow_of_pos_of_le_one_of_nonpos hdiv_pos hdiv_le hexp_neg
  exact le_mul_of_one_le_right hm.le hge1

/-- Exact inversion of the hub pool cutoff: for `K ≥ m`, the converted tail fraction equals `ρ`
if and only if `K = poolCutoff m γ f ρ`. -/
theorem converted_tail_eq_iff_poolCutoff {m γ f ρ K : ℝ} (hm : 0 < m) (hγ : 1 < γ)
    (hρ : 0 < ρ) (hρf : ρ ≤ f) (hK : m ≤ K) :
    f * ∫ k in Ici K, scaleFreeDensity m γ k = ρ ↔ K = poolCutoff m γ f ρ := by
  have hf : 0 < f := lt_of_lt_of_le hρ hρf
  have hKpos : 0 < K := lt_of_lt_of_le hm hK
  have hγ_ne : γ - 1 ≠ 0 := by linarith
  rw [integral_scaleFreeDensity_Ici hm hγ hK]
  constructor
  · intro h
    have hpow : (m / K) ^ (γ - 1) = ρ / f := by
      apply (eq_div_iff hf.ne').mpr
      linarith
    have hinv : ((m / K) ^ (γ - 1)) ^ (1 / (γ - 1)) = (ρ / f) ^ (1 / (γ - 1)) := by
      rw [hpow]
    rw [← rpow_mul (div_nonneg hm.le hKpos.le), mul_one_div_cancel hγ_ne, rpow_one] at hinv
    have hrf_pos : 0 < (ρ / f) ^ (1 / (γ - 1)) := rpow_pos_of_pos (div_pos hρ hf) _
    have hK_eq : K = m / (ρ / f) ^ (1 / (γ - 1)) := by
      field_simp [hKpos.ne', hrf_pos.ne'] at hinv ⊢
      linarith
    rw [hK_eq, poolCutoff_def, div_eq_mul_inv, ← rpow_neg (div_nonneg hρ.le hf.le)]
  · rintro rfl
    unfold poolCutoff
    have hrf_pos : 0 < ρ / f := div_pos hρ hf
    have hratio : m / (m * (ρ / f) ^ (-(1 / (γ - 1)))) = (ρ / f) ^ (1 / (γ - 1)) := by
      rw [div_mul_eq_div_div, div_self hm.ne', one_div, ← rpow_neg hrf_pos.le, neg_neg]
    rw [hratio, ← rpow_mul hrf_pos.le, one_div_mul_cancel hγ_ne, rpow_one,
      mul_div_cancel₀ _ hf.ne']

/-- Evaluating the converted tail probability at `poolCutoff m γ f ρ` recovers `ρ`. -/
theorem converted_tail_poolCutoff {m γ f ρ : ℝ} (hm : 0 < m) (hγ : 1 < γ)
    (hρ : 0 < ρ) (hρf : ρ ≤ f) :
    f * ∫ k in Ici (poolCutoff m γ f ρ), scaleFreeDensity m γ k = ρ :=
  (converted_tail_eq_iff_poolCutoff hm hγ hρ hρf (le_poolCutoff hm hγ hρ hρf)).mpr rfl

/-- Effective scale-free topological interaction weight
`ω_SF(ρ, γ, f) = f ^ (1 / (γ - 1)) * ρ ^ ((γ - 2) / (γ - 1))`. -/
noncomputable def omegaSF (ρ γ f : ℝ) : ℝ :=
  f ^ (1 / (γ - 1)) * ρ ^ ((γ - 2) / (γ - 1))

lemma omegaSF_def (ρ γ f : ℝ) :
    omegaSF ρ γ f = f ^ (1 / (γ - 1)) * ρ ^ ((γ - 2) / (γ - 1)) := by rfl

/-- Normalized tail degree integral at an arbitrary cutoff `K ≥ m`:
`(f / ⟨k⟩) ∫_{K}^∞ k P(k) dk = f (m / K) ^ (γ - 2)`. -/
theorem normalized_tail_first_moment_eq {m γ f K : ℝ} (hm : 0 < m) (hγ : 2 < γ) (hK : m ≤ K) :
    (f / scaleFreeAvgDegree m γ) * ∫ k in Ici K, k * scaleFreeDensity m γ k =
      f * (m / K) ^ (γ - 2) := by
  have hKpos : 0 < K := lt_of_lt_of_le hm hK
  have h1 : γ - 1 ≠ 0 := by linarith
  have h2 : γ - 2 ≠ 0 := by linarith
  rw [integral_mul_scaleFreeDensity_Ici hm hγ hK, scaleFreeAvgDegree_def,
    div_rpow hm.le hKpos.le]
  have hm_split : m ^ (γ - 1) = m * m ^ (γ - 2) := by
    conv_lhs => rw [show γ - 1 = 1 + (γ - 2) by ring, rpow_add hm, rpow_one]
  have hK_inv : K ^ (2 - γ) = (K ^ (γ - 2))⁻¹ := by
    rw [← rpow_neg hKpos.le]
    congr 1
    ring
  rw [hm_split, hK_inv]
  field_simp [hm.ne', h1, h2]

/-- Exact scale-free topological weight derivation: the normalized first moment of `P(k)` over the
converted hub pool `[K_pool, ∞)` equals `omegaSF ρ γ f = f^(1/(γ-1)) ρ^((γ-2)/(γ-1))`. -/
theorem scaleFree_edge_fraction_eq_omegaSF {m γ f ρ : ℝ} (hm : 0 < m) (hγ : 2 < γ)
    (hρ : 0 < ρ) (hρf : ρ ≤ f) :
    (f / scaleFreeAvgDegree m γ) *
        ∫ k in Ici (poolCutoff m γ f ρ), k * scaleFreeDensity m γ k =
      omegaSF ρ γ f := by
  have hγ1 : 1 < γ := by linarith
  have hf : 0 < f := lt_of_lt_of_le hρ hρf
  have hrf_pos : 0 < ρ / f := div_pos hρ hf
  have hγ_ne : γ - 1 ≠ 0 := by linarith
  rw [normalized_tail_first_moment_eq hm hγ (le_poolCutoff hm hγ1 hρ hρf)]
  unfold poolCutoff omegaSF
  have hratio : m / (m * (ρ / f) ^ (-(1 / (γ - 1)))) = (ρ / f) ^ (1 / (γ - 1)) := by
    rw [div_mul_eq_div_div, div_self hm.ne', one_div, ← rpow_neg hrf_pos.le, neg_neg]
  rw [hratio, ← rpow_mul hrf_pos.le, div_rpow hρ.le hf.le]
  have hexp : 1 / (γ - 1) * (γ - 2) = (γ - 2) / (γ - 1) := one_div_mul_eq_div (γ - 1) (γ - 2)
  rw [hexp, div_eq_mul_inv, ← rpow_neg hf.le]
  calc f * (ρ ^ ((γ - 2) / (γ - 1)) * f ^ (-((γ - 2) / (γ - 1))))
      = (f ^ (1 : ℝ) * f ^ (-((γ - 2) / (γ - 1)))) * ρ ^ ((γ - 2) / (γ - 1)) := by
        rw [rpow_one]; ring
    _ = f ^ (1 / (γ - 1)) * ρ ^ ((γ - 2) / (γ - 1)) := by
        rw [← rpow_add hf]
        congr 2
        field_simp [hγ_ne]
        ring

/-- Counterexample for the intermediate typographical omission on `main.tex` L483
(`arXiv:2607.24304v1`): for `(m, γ, f, ρ) = (2, 3, 1/2, 1/8)` (satisfying `m > 0`, `γ > 2`,
`0 < ρ < f ≤ 1`, with `K_pool = 4`), omitting `K_pool^(2 - γ)` from the intermediate tail
integral yields `1`, whereas the true normalized integral is `1 / 4`. -/
theorem errata_line483_counterexample :
    ∃ m γ f ρ : ℝ, 0 < m ∧ 2 < γ ∧ 0 < ρ ∧ ρ < f ∧ f ≤ 1 ∧
      (f / scaleFreeAvgDegree m γ) *
          ∫ k in Ici (poolCutoff m γ f ρ), k * scaleFreeDensity m γ k ≠
        (f / scaleFreeAvgDegree m γ) * (((γ - 1) / (γ - 2)) * m ^ (γ - 1)) := by
  refine ⟨2, 3, 1 / 2, 1 / 8, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [scaleFree_edge_fraction_eq_omegaSF (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  unfold omegaSF scaleFreeAvgDegree
  intro h
  have h1 : (1 : ℝ) / (3 - 1) = 1 / 2 := by norm_num
  have h2 : ((3 : ℝ) - 2) / (3 - 1) = 1 / 2 := by norm_num
  have h3 : (3 : ℝ) - 1 = 2 := by norm_num
  rw [h1, h2, h3] at h
  have hmul : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = 1 / 16 := by
    rw [mul_pow, ← rpow_natCast, ← rpow_natCast, ← rpow_mul (by norm_num),
      ← rpow_mul (by norm_num)]
    norm_num
  have hrhs : (1 / 2 / (2 * (2 / (3 - 2))) * (2 / (3 - 2) * (2 : ℝ) ^ (2 : ℝ))) = 1 := by
    rw [rpow_two]
    norm_num
  rw [hrhs] at h
  rw [h] at hmul
  norm_num at hmul

/-- Ultra-heterogeneous scale-free limit: for fixed `ρ > 0` and `f > 0`, as `γ → 2⁺`,
`omegaSF ρ γ f → f`. -/
theorem tendsto_omegaSF_nhdsGT_two {ρ f : ℝ} (hρ : 0 < ρ) (hf : 0 < f) :
    Tendsto (fun γ : ℝ ↦ omegaSF ρ γ f) (𝓝[>] 2) (𝓝 f) := by
  have hcont : ContinuousAt (fun γ : ℝ ↦ omegaSF ρ γ f) 2 := by
    unfold omegaSF
    have h1 : ContinuousAt (fun γ : ℝ ↦ 1 / (γ - 1)) 2 :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (by norm_num)
    have h2 : ContinuousAt (fun γ : ℝ ↦ (γ - 2) / (γ - 1)) 2 :=
      (continuousAt_id.sub continuousAt_const).div
        (continuousAt_id.sub continuousAt_const) (by norm_num)
    exact (ContinuousAt.rpow continuousAt_const h1 (Or.inl hf.ne')).mul
      (ContinuousAt.rpow continuousAt_const h2 (Or.inl hρ.ne'))
  have heval : omegaSF ρ 2 f = f := by
    unfold omegaSF
    norm_num
  exact (heval ▸ hcont.tendsto).mono_left nhdsWithin_le_nhds

/-- Disproportionate hub amplification in scale-free networks: for `γ > 2` and `0 < ρ < f`, the
effective edge weight strictly exceeds the homogeneous population fraction (`ρ < ω_SF(ρ, γ, f)`)
while remaining strictly below the conversion efficiency `f`. -/
theorem rho_lt_omegaSF_and_omegaSF_lt_f {ρ γ f : ℝ} (hγ : 2 < γ) (hρ : 0 < ρ) (hρf : ρ < f) :
    ρ < omegaSF ρ γ f ∧ omegaSF ρ γ f < f := by
  have hf : 0 < f := lt_trans hρ hρf
  have hden : 0 < γ - 1 := by linarith
  have hexp1 : 0 < 1 / (γ - 1) := by positivity
  have hexp2 : 0 < (γ - 2) / (γ - 1) := div_pos (by linarith) hden
  have hsum : 1 / (γ - 1) + (γ - 2) / (γ - 1) = 1 := by
    field_simp [hden.ne']
    ring
  constructor
  · have hratio_gt : 1 < (f / ρ) ^ (1 / (γ - 1)) :=
      Real.one_lt_rpow ((one_lt_div hρ).mpr hρf) hexp1
    have hrewrite : omegaSF ρ γ f = ρ * (f / ρ) ^ (1 / (γ - 1)) := by
      unfold omegaSF
      rw [div_rpow hf.le hρ.le]
      have hρ_pow_ne : ρ ^ (1 / (γ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hρ _).ne'
      have hρ_add : ρ ^ ((γ - 2) / (γ - 1)) * ρ ^ (1 / (γ - 1)) = ρ := by
        rw [← Real.rpow_add hρ]
        have : (γ - 2) / (γ - 1) + 1 / (γ - 1) = 1 := by linarith
        rw [this, Real.rpow_one]
      field_simp [hρ_pow_ne]
      exact hρ_add
    rw [hrewrite]
    exact lt_mul_of_one_lt_right hρ hratio_gt
  · have hratio_lt : (ρ / f) ^ ((γ - 2) / (γ - 1)) < 1 :=
      Real.rpow_lt_one (div_nonneg hρ.le hf.le) ((div_lt_one hf).mpr hρf) hexp2
    have hrewrite : omegaSF ρ γ f = f * (ρ / f) ^ ((γ - 2) / (γ - 1)) := by
      unfold omegaSF
      rw [div_rpow hρ.le hf.le]
      have hf_pow_ne : f ^ ((γ - 2) / (γ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hf _).ne'
      have hf_add : f ^ (1 / (γ - 1)) * f ^ ((γ - 2) / (γ - 1)) = f := by
        rw [← Real.rpow_add hf, hsum, Real.rpow_one]
      field_simp [hf_pow_ne]
      exact hf_add
    rw [hrewrite]
    exact mul_lt_of_lt_one_right hf hratio_lt

/-- Homogeneous steep-tail limit: for fixed `ρ > 0` and `f > 0`, as `γ → ∞`, `omegaSF ρ γ f`
converges to the Erdős–Rényi weight `omegaER ρ = ρ` independently of `f`. -/
theorem tendsto_omegaSF_atTop {ρ f : ℝ} (hρ : 0 < ρ) (hf : 0 < f) :
    Tendsto (fun γ : ℝ ↦ omegaSF ρ γ f) atTop (𝓝 (omegaER ρ)) := by
  unfold omegaSF
  rw [omegaER_apply]
  have hsub : Tendsto (fun γ : ℝ ↦ γ - 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop (-1) tendsto_id
  have hexp1 : Tendsto (fun γ : ℝ ↦ 1 / (γ - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsub
  have hexp2 : Tendsto (fun γ : ℝ ↦ (γ - 2) / (γ - 1)) atTop (𝓝 1) := by
    have hcongr : (fun γ : ℝ ↦ (γ - 2) / (γ - 1)) =ᶠ[atTop] fun γ : ℝ ↦ 1 - 1 / (γ - 1) := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with γ hγ
      have hne : γ - 1 ≠ 0 := by linarith
      field_simp [hne]
      ring
    simpa using (tendsto_const_nhds.sub hexp1).congr' hcongr.symm
  have hmul : Tendsto (fun γ : ℝ ↦ f ^ (1 / (γ - 1)) * ρ ^ ((γ - 2) / (γ - 1)))
      atTop (𝓝 (f ^ (0 : ℝ) * ρ ^ (1 : ℝ))) :=
    (Tendsto.rpow tendsto_const_nhds hexp1 (Or.inl hf.ne')).mul
      (Tendsto.rpow tendsto_const_nhds hexp2 (Or.inl hρ.ne'))
  simpa using hmul

end Papers.arxiv_2607_24304
