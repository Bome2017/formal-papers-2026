module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Leonidas Kordalis and Samis Trevezas, "Discrete time-multidimensional renewal theory and
applications", arXiv:2606.31455v1 (staged 2026-06-30), https://arxiv.org/abs/2606.31455v1. Original
paper copyright (c) 2026 Leonidas Kordalis and Samis Trevezas, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2606.31455/README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2606_31455.Convolution
public import TauCeti.Probability.Renewal.Count

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Renewal.Measure

/-!
# Multi-Time Renewal Chains, Renewal Equations, and Embedded Chains (`arXiv:2606.31455`)

Formalizes the probabilistic Section 2 examples (`\label{ex:cdf-pmf}`, `\label{ex:sums-iid}`) and
Section 3 (`\label{sec:multitime-renewal-theory}`, Subsections 3.1--3.4 through
`\label{rem:pgf-renewal}`, excluding coordinate-projection covariance deferred to
`RenewalProjections.lean`) of Leonidas Kordalis and Samis Trevezas,
*"Discrete time-multidimensional renewal theory and applications"* (`arXiv:2606.31455`,
`main.tex`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2606.31455»`:
- `pmfToMultiSeq`, `pmfSeq`, `cdfSeq`, `pmfCDF`: embeddings into `MultiSeq d`, with
  `cdfSeq_eq_convConstOne_mul_pmfSeq` ($F = s_d * f$) and `pmfSeq_eq_convDiff_mul_cdfSeq`
  ($f = \delta_d * F$).
- `renewalEpoch`, `pmfSeq_renewalEpoch`, `cdfSeq_renewalEpoch`, `cdfSeq_renewalEpoch_succ`:
  renewal jump chain $S_n = \sum_{i=0}^{n-1} X_i$, pmf $f^{(n)}$, and cdf $F_{n+1} = f^{(n)} * F$.
- `coordArr`, `l1Arr`, `marginalCount`, `multiCountENNReal`, `multiCount`, `renewalFunc`:
  counting process $N(k) = \sup\{n : S_n \le_d k\}$, marginal identity
  `multiCount_eq_iInf_marginalCount`, and renewal function $M(k) = \mathbb{E}[N(k)]$.
- `measureReal_le_multiCount`, `measureReal_multiCount_le`, `measureReal_multiCount_eq`:
  distribution identities for $N(k)$ (`\label{prop:dist-N}`).
- `integrable_multiCount`, `hasSum_cdfSeq_renewalFunc`, `multiCount_eq_first_step`,
  `renewalFunc_eq_renewalEq`, `renewalFunc_eq_convInv_mul_cdfSeq`: renewal equation $M = F + f * M$
  and $M = (e_0 - f)^{(-1)} * F$ (`\label{prop:renewal-eq-M}`, `\label{cor:M-explicit}`).
- `IsRenewalEq`, `isRenewalEq_iff_eq_convInv_mul`, `existsUnique_isRenewalEq`: general renewal
  equation $g = b + f * g$ and uniqueness (`\label{def:general-renewal}`,
  `\label{thm:general-renewal-solution}`).
- `embeddedPMFSeq`, `embeddedPMF`, `hasSum_neumann_convInv`, `hasSum_pow_convInv_one_sub`:
  embedded batch-free chain $f^*$, conversion formulas (`\label{rem:no-batch}`), and Neumann
  series $(e_0 - \alpha f)^{(-1)} = \sum_{n \ge 0} \alpha^n f^{(n)}$ for $|\alpha f(0_d)| < 1$.
- `isRenewalEq_iff_toMvPowerSeriesEquiv`, `isRenewalEq_iff_toMvPowerSeriesEquiv_inv_mul`: formal
  power series form in $\mathbb{R}[[x_1,\dots,x_d]]$ (`\label{rem:pgf-renewal}`).
- `canonicalRenewalMeasure`, `renewalFunc_canonical_eq_embedded`: canonical i.i.d.\ product
  realization on $\mathbb{N} \to \mathbb{N}^d$ and embedded conversion.

## Source correspondence

- `\label{ex:cdf-pmf}`, `\label{ex:sums-iid}`, `\eqref{eq:F-n-conv}`: `pmfSeq`, `cdfSeq`,
  `cdfSeq_eq_convConstOne_mul_pmfSeq`, `pmfSeq_eq_convDiff_mul_cdfSeq`, `renewalEpoch`,
  `pmfSeq_renewalEpoch`, `cdfSeq_renewalEpoch`, `cdfSeq_renewalEpoch_succ`.
- `\label{subsec:renewal-chain-counting}`: `coordArr`, `l1Arr`, `marginalCount`, `multiCount`,
  `renewalFunc`, `le_multiCount_iff`, `ae_exists_not_renewalEpoch_le`,
  `multiCount_eq_iInf_marginalCount`, `multiCount_le_l1Norm_of_ne_zero`.
- `\label{prop:dist-N}`: `measureReal_le_multiCount`, `measureReal_multiCount_le`,
  `measureReal_multiCount_eq`.
- `\label{prop:renewal-eq-M}`, `\label{cor:M-explicit}`: `integrable_multiCount`,
  `hasSum_cdfSeq_renewalFunc`, `multiCount_eq_first_step`, `renewalFunc_eq_renewalEq`,
  `renewalFunc_eq_convInv_mul_cdfSeq`, `convInv_one_sub_eq_sum_of_apply_zero_eq_zero`,
  `renewalFunc_eq_sum_cdfSeq_of_apply_zero_eq_zero`.
- `\label{def:general-renewal}`, `\label{thm:general-renewal-solution}`: `IsRenewalEq`,
  `isRenewalEq_iff_eq_convInv_mul`, `existsUnique_isRenewalEq`.
- `\label{rem:no-batch}`: `embeddedPMFSeq`, `embeddedPMF`, `eq_smul_add_embeddedPMFSeq`,
  `one_sub_eq_smul_one_sub_embeddedPMFSeq`, `convInv_one_sub_eq_smul_embedded`,
  `isRenewalEq_iff_embedded`, `convInv_one_sub_mul_cdf_eq_embedded`, `hasSum_neumann_convInv`,
  `canonicalRenewalMeasure`, `renewalFunc_canonical_eq_embedded`.
- `\label{rem:pgf-renewal}`: `isRenewalEq_iff_toMvPowerSeriesEquiv`,
  `isUnit_one_sub_toMvPowerSeriesEquiv_iff`, `toMvPowerSeriesEquiv_convInv_one_sub`,
  `isRenewalEq_iff_toMvPowerSeriesEquiv_inv_mul`.

-/

public section

namespace Papers.arxiv_2606_31455

open Filter Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

section PMFAndCDF

/-- Embed a probability mass function `f : PMF (Fin d → ℕ)` into `MultiSeq d`. -/
noncomputable def pmfToMultiSeq {d : ℕ} (f : PMF (Fin d → ℕ)) : MultiSeq d where
  toFun k := (f k).toReal

/-- Definitional formula for `pmfToMultiSeq`. -/
theorem pmfToMultiSeq_def {d : ℕ} (f : PMF (Fin d → ℕ)) :
    pmfToMultiSeq f = ⟨fun k ↦ (f k).toReal⟩ := (rfl)

@[simp] theorem pmfToMultiSeq_apply {d : ℕ} (f : PMF (Fin d → ℕ)) (k : Fin d → ℕ) :
    pmfToMultiSeq f k = (f k).toReal := (rfl)

theorem pmfToMultiSeq_nonneg {d : ℕ} (f : PMF (Fin d → ℕ)) (k : Fin d → ℕ) :
    0 ≤ pmfToMultiSeq f k := ENNReal.toReal_nonneg

theorem pmfToMultiSeq_le_one {d : ℕ} (f : PMF (Fin d → ℕ)) (k : Fin d → ℕ) :
    pmfToMultiSeq f k ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (f.coe_le_one k)

theorem hasSum_pmfToMultiSeq {d : ℕ} (f : PMF (Fin d → ℕ)) :
    HasSum (fun k : Fin d → ℕ ↦ pmfToMultiSeq f k) 1 := by
  have h1 : HasSum (fun k : Fin d → ℕ ↦ (f k).toNNReal) 1 := by
    rw [← ENNReal.hasSum_coe]
    simpa [ENNReal.coe_toNNReal (f.apply_ne_top _)] using f.hasSum_coe_one
  exact NNReal.hasSum_coe.mpr h1

theorem pmfToMultiSeq_zero_lt_one_iff {d : ℕ} (f : PMF (Fin d → ℕ)) :
    pmfToMultiSeq f 0 < 1 ↔ f 0 < 1 := by
  rw [pmfToMultiSeq_apply]
  refine ⟨fun h ↦ by_contra fun hge ↦ ?_, fun h ↦ by
    simpa using (ENNReal.toReal_lt_toReal (f.apply_ne_top 0) ENNReal.one_ne_top).mpr h⟩
  rw [not_lt] at hge
  have h1 : f 0 = 1 := le_antisymm (f.coe_le_one 0) hge
  simp [h1] at h

/-- Law pmf sequence $k \mapsto \mathbb{P}(Y = k)$ of an $\mathbb{N}^d$-valued random vector `Y`. -/
noncomputable def pmfSeq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Y : Ω → Fin d → ℕ) : MultiSeq d where
  toFun k := P.real {ω | Y ω = k}

/-- Definitional formula for `pmfSeq`. -/
theorem pmfSeq_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (Y : Ω → Fin d → ℕ) :
    pmfSeq P Y = ⟨fun k ↦ P.real {ω | Y ω = k}⟩ := (rfl)

@[simp] theorem pmfSeq_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Y : Ω → Fin d → ℕ) (k : Fin d → ℕ) :
    pmfSeq P Y k = P.real {ω | Y ω = k} := (rfl)

theorem pmfSeq_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Y : Ω → Fin d → ℕ) (k : Fin d → ℕ) :
    0 ≤ pmfSeq P Y k := measureReal_nonneg

theorem pmfSeq_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Fin d → ℕ) (k : Fin d → ℕ) :
    pmfSeq P Y k ≤ 1 := by simp [pmfSeq_apply]

theorem pmfSeq_eq_pmfToMultiSeq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {Y : Ω → Fin d → ℕ} {f : PMF (Fin d → ℕ)}
    (hY : AEMeasurable Y P) (hlaw : P.map Y = f.toMeasure) :
    pmfSeq P Y = pmfToMultiSeq f := by
  ext k
  have hk : MeasurableSet ({k} : Set (Fin d → ℕ)) := measurableSet_singleton k
  change P.real (Y ⁻¹' {k}) = (f k).toReal
  rw [← map_measureReal_apply_of_aemeasurable hY hk, hlaw, measureReal_def,
    PMF.toMeasure_apply_singleton f k hk]

/-- Multi-index cumulative distribution function $k \mapsto \mathbb{P}(Y \le_d k)$. -/
noncomputable def cdfSeq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Y : Ω → Fin d → ℕ) : MultiSeq d where
  toFun k := P.real {ω | Y ω ≤ k}

/-- Definitional formula for `cdfSeq`. -/
theorem cdfSeq_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) (Y : Ω → Fin d → ℕ) :
    cdfSeq P Y = ⟨fun k ↦ P.real {ω | Y ω ≤ k}⟩ := (rfl)

@[simp] theorem cdfSeq_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Y : Ω → Fin d → ℕ) (k : Fin d → ℕ) :
    cdfSeq P Y k = P.real {ω | Y ω ≤ k} := (rfl)

theorem cdfSeq_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (Y : Ω → Fin d → ℕ) (k : Fin d → ℕ) :
    0 ≤ cdfSeq P Y k := measureReal_nonneg

theorem cdfSeq_le_one {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (Y : Ω → Fin d → ℕ) (k : Fin d → ℕ) :
    cdfSeq P Y k ≤ 1 := by simp [cdfSeq_apply]

/-- Cumulative distribution function $F = s_d * f$ associated directly with a `PMF (Fin d → ℕ)`. -/
noncomputable def pmfCDF {d : ℕ} (f : PMF (Fin d → ℕ)) : MultiSeq d :=
  convConstOne d * pmfToMultiSeq f

/-- Definitional formula for `pmfCDF`. -/
theorem pmfCDF_def {d : ℕ} (f : PMF (Fin d → ℕ)) :
    pmfCDF f = convConstOne d * pmfToMultiSeq f := (rfl)

@[simp] theorem pmfCDF_apply {d : ℕ} (f : PMF (Fin d → ℕ)) (k : Fin d → ℕ) :
    pmfCDF f k = ∑ ℓ ∈ boxIic k, (f ℓ).toReal := by
  rw [pmfCDF_def, convConstOne_mul_apply]; rfl

/-- Example `\label{ex:cdf-pmf}` (inversion on `PMF`): $f = \delta_d * F$. -/
theorem pmfToMultiSeq_eq_convDiff_mul_pmfCDF {d : ℕ} (f : PMF (Fin d → ℕ)) :
    pmfToMultiSeq f = convDiff d * pmfCDF f := by
  rw [pmfCDF_def, ← mul_assoc, mul_comm (convDiff d), convConstOne_mul_convDiff, one_mul]

/-- Example `\label{ex:cdf-pmf}` (pointwise sum): $F(k) = \sum_{\ell \le_d k} f(\ell)$. -/
theorem cdfSeq_apply_eq_sum {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → Fin d → ℕ} (hY : AEMeasurable Y P)
    (k : Fin d → ℕ) :
    cdfSeq P Y k = ∑ ℓ ∈ boxIic k, pmfSeq P Y ℓ := by
  have hpre : {ω | Y ω ≤ k} = Y ⁻¹' (boxIic k : Set (Fin d → ℕ)) := by
    ext ω; simp [Set.mem_preimage, mem_boxIic]
  have hs : MeasurableSet (boxIic k : Set (Fin d → ℕ)) := Finset.measurableSet _
  rw [cdfSeq_apply, hpre, ← map_measureReal_apply_of_aemeasurable hY hs,
    ← sum_measureReal_singleton (boxIic k)]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [map_measureReal_apply_of_aemeasurable hY (measurableSet_singleton ℓ)]; rfl

/-- Example `\label{ex:cdf-pmf}`: $F = s_d * f$ for any $\mathbb{N}^d$-valued random vector. -/
theorem cdfSeq_eq_convConstOne_mul_pmfSeq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → Fin d → ℕ} (hY : AEMeasurable Y P) :
    cdfSeq P Y = convConstOne d * pmfSeq P Y := by
  ext k; rw [convConstOne_mul_apply]; exact cdfSeq_apply_eq_sum hY k

/-- Example `\label{ex:cdf-pmf}`: conversely, $f = \delta_d * F$. -/
theorem pmfSeq_eq_convDiff_mul_cdfSeq {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → Fin d → ℕ} (hY : AEMeasurable Y P) :
    pmfSeq P Y = convDiff d * cdfSeq P Y := by
  rw [cdfSeq_eq_convConstOne_mul_pmfSeq hY, ← mul_assoc, mul_comm (convDiff d),
    convConstOne_mul_convDiff, one_mul]

/-- Explicit finite-difference formula for $f = \delta_d * F$ (`\label{ex:cdf-pmf}`). -/
theorem pmfSeq_apply_eq_diff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → Fin d → ℕ} (hY : AEMeasurable Y P)
    (k : Fin d → ℕ) :
    pmfSeq P Y k =
      ∑ ℓ ∈ boxIic (fun _ ↦ 1) ∩ boxIic k, (-1 : ℝ) ^ l1Norm ℓ * cdfSeq P Y (k - ℓ) := by
  rw [pmfSeq_eq_convDiff_mul_cdfSeq hY, convDiff_mul_apply]

theorem cdfSeq_eq_pmfCDF_of_map {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → Fin d → ℕ} {f : PMF (Fin d → ℕ)}
    (hY : AEMeasurable Y P) (hlaw : P.map Y = f.toMeasure) :
    cdfSeq P Y = pmfCDF f := by
  rw [cdfSeq_eq_convConstOne_mul_pmfSeq hY, pmfSeq_eq_pmfToMultiSeq hY hlaw, pmfCDF_def]

end PMFAndCDF

section RenewalChain

/-- Multi-time renewal epoch (jump chain) $S_n = \sum_{i=0}^{n-1} X_i$ on $\mathbb{N}^d$ with
$S_0 = 0_d$ (`\label{subsec:renewal-chain-counting}`). -/
def renewalEpoch {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (n : ℕ) (ω : Ω) : Fin d → ℕ :=
  ∑ i ∈ Finset.range n, X i ω

/-- Definitional formula for `renewalEpoch`. -/
theorem renewalEpoch_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (n : ℕ) (ω : Ω) :
    renewalEpoch X n ω = ∑ i ∈ Finset.range n, X i ω := (rfl)

@[simp] theorem renewalEpoch_zero {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (ω : Ω) :
    renewalEpoch X 0 ω = 0 := by simp [renewalEpoch_def]

@[simp] theorem renewalEpoch_one {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (ω : Ω) :
    renewalEpoch X 1 ω = X 0 ω := by simp [renewalEpoch_def]

theorem renewalEpoch_succ {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (n : ℕ) (ω : Ω) :
    renewalEpoch X (n + 1) ω = renewalEpoch X n ω + X n ω := by
  simp [renewalEpoch_def, Finset.sum_range_succ]

theorem renewalEpoch_add {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (m n : ℕ) (ω : Ω) :
    renewalEpoch X (m + n) ω =
      renewalEpoch X m ω + renewalEpoch (fun i ↦ X (m + i)) n ω := by
  simp [renewalEpoch_def, Finset.sum_range_add]

theorem monotone_renewalEpoch {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (ω : Ω) :
    Monotone fun n ↦ renewalEpoch X n ω :=
  monotone_nat_of_le_succ fun n ↦ by rw [renewalEpoch_succ]; exact le_self_add

theorem l1Norm_renewalEpoch {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (n : ℕ) (ω : Ω) :
    l1Norm (renewalEpoch X n ω) = ∑ i ∈ Finset.range n, l1Norm (X i ω) := by
  simp only [renewalEpoch_def, l1Norm_def, Finset.sum_apply]; rw [Finset.sum_comm]

@[fun_prop] theorem measurable_renewalEpoch {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, Measurable (X n)) (n : ℕ) :
    Measurable (renewalEpoch X n) := by
  simp only [funext (renewalEpoch_def X n)]
  exact Finset.measurable_fun_sum (Finset.range n) fun i _ ↦ hX i

@[fun_prop] theorem aemeasurable_renewalEpoch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (n : ℕ) :
    AEMeasurable (renewalEpoch X n) P := by
  simp only [funext (renewalEpoch_def X n)]
  exact Finset.aemeasurable_fun_sum (Finset.range n) fun i _ ↦ hX i

/-- Example `\label{ex:sums-iid}` (part 1): for i.i.d.\ increments $(X_n)$, the pmf of
$S_n$ is the $n$-fold convolution power $f^{(n)}$. -/
theorem pmfSeq_renewalEpoch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (n : ℕ) :
    pmfSeq P (renewalEpoch X n) = (pmfSeq P (X 0)) ^ n := by
  have := hindep.isProbabilityMeasure
  have hXmeas : ∀ m, AEMeasurable (X m) P := fun m ↦ (hid m).aemeasurable_fst
  induction n with
  | zero =>
    ext k
    rw [pow_zero, one_eq_convUnit, convUnit_apply, pmfSeq_apply]
    simp only [renewalEpoch_zero]
    by_cases hk : k = 0
    · subst hk; simp [probReal_univ]
    · have hne : {ω : Ω | (0 : Fin d → ℕ) = k} = ∅ := by ext ω; simp [Ne.symm hk]
      simp [hne, hk]
  | succ n ih =>
    have hind : IndepFun (renewalEpoch X n) (X n) P := by
      have hfun : renewalEpoch X n = ∑ j ∈ Finset.range n, X j := by
        ext ω; simp [renewalEpoch_def, Finset.sum_apply]
      rw [hfun]
      exact hindep.indepFun_finsetSum_of_notMem₀ hXmeas
        (s := Finset.range n) (i := n) Finset.notMem_range_self
    have hSn : AEMeasurable (renewalEpoch X n) P := aemeasurable_renewalEpoch hXmeas n
    ext k
    rw [pow_succ, mul_apply, pmfSeq_apply]
    have hset : {ω | renewalEpoch X (n + 1) ω = k} =
        ⋃ ℓ ∈ boxIic k, ({ω | renewalEpoch X n ω = ℓ} ∩ {ω | X n ω = k - ℓ}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, mem_boxIic,
        renewalEpoch_succ]
      refine ⟨fun h ↦ ⟨renewalEpoch X n ω, fun u ↦ ?_, rfl, funext fun u ↦ ?_⟩, ?_⟩
      · have hu : renewalEpoch X n ω u + X n ω u = k u := congr_fun h u
        exact hu ▸ Nat.le_add_right _ _
      · have hu : renewalEpoch X n ω u + X n ω u = k u := congr_fun h u
        exact Nat.eq_sub_of_add_eq' hu
      · rintro ⟨ℓ, hℓ, rfl, hsub⟩; rw [hsub]; ext u
        simp only [Pi.add_apply, Pi.sub_apply]; exact Nat.add_sub_of_le (hℓ u)
    have hdisj : Set.PairwiseDisjoint (boxIic k : Set (Fin d → ℕ))
        (fun ℓ ↦ {ω | renewalEpoch X n ω = ℓ} ∩ {ω | X n ω = k - ℓ}) :=
      fun _ _ _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.1.symm.trans hb.1)
    have hnull : ∀ ℓ ∈ boxIic k,
        NullMeasurableSet ({ω | renewalEpoch X n ω = ℓ} ∩ {ω | X n ω = k - ℓ}) P := fun ℓ _ ↦
      (hSn.nullMeasurableSet_preimage (measurableSet_singleton ℓ)).inter
        ((hXmeas n).nullMeasurableSet_preimage (measurableSet_singleton (k - ℓ)))
    rw [hset, measureReal_biUnion_finset₀ hdisj.aedisjoint hnull]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hm : P ({ω | renewalEpoch X n ω = ℓ} ∩ {ω | X n ω = k - ℓ}) =
        P {ω | renewalEpoch X n ω = ℓ} * P {ω | X n ω = k - ℓ} := by
      change P (renewalEpoch X n ⁻¹' {ℓ} ∩ X n ⁻¹' {k - ℓ}) =
        P (renewalEpoch X n ⁻¹' {ℓ}) * P (X n ⁻¹' {k - ℓ})
      exact indepFun_iff_measure_inter_preimage_eq_mul.mp hind
        {ℓ} {k - ℓ} (measurableSet_singleton ℓ) (measurableSet_singleton (k - ℓ))
    have hreal : P.real ({ω | renewalEpoch X n ω = ℓ} ∩ {ω | X n ω = k - ℓ}) =
        P.real {ω | renewalEpoch X n ω = ℓ} * P.real {ω | X n ω = k - ℓ} := by
      rw [measureReal_def, hm, ENNReal.toReal_mul]; rfl
    have hSnℓ : P.real {ω | renewalEpoch X n ω = ℓ} = (pmfSeq P (X 0) ^ n) ℓ := by
      simpa [pmfSeq_apply] using congrArg (fun a : MultiSeq d ↦ a ℓ) ih
    have hXnℓ : P.real {ω | X n ω = k - ℓ} = pmfSeq P (X 0) (k - ℓ) := by
      rw [pmfSeq_apply, measureReal_def, measureReal_def]
      change (P (X n ⁻¹' {k - ℓ})).toReal = (P (X 0 ⁻¹' {k - ℓ})).toReal
      rw [(hid n).measure_mem_eq (measurableSet_singleton (k - ℓ))]
    rw [hreal, hSnℓ, hXnℓ]

/-- Example `\label{ex:sums-iid}` (part 2): the cdf of $S_n$ is $s_d * f^{(n)}$. -/
theorem cdfSeq_renewalEpoch {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (n : ℕ) :
    cdfSeq P (renewalEpoch X n) = convConstOne d * (pmfSeq P (X 0)) ^ n := by
  have := hindep.isProbabilityMeasure
  have hS := aemeasurable_renewalEpoch (fun m ↦ (hid m).aemeasurable_fst) n
  rw [cdfSeq_eq_convConstOne_mul_pmfSeq hS, pmfSeq_renewalEpoch hindep hid n]

/-- Equation `\eqref{eq:F-n-conv}` (`\label{ex:sums-iid}` part 3): $F_{n+1} = f^{(n)} * F$. -/
theorem cdfSeq_renewalEpoch_succ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (n : ℕ) :
    cdfSeq P (renewalEpoch X (n + 1)) = (pmfSeq P (X 0)) ^ n * cdfSeq P (X 0) := by
  have := hindep.isProbabilityMeasure
  have hX0 : AEMeasurable (X 0) P := (hid 0).aemeasurable_fst
  rw [cdfSeq_renewalEpoch hindep hid (n + 1), pow_succ, ← mul_assoc, mul_comm (convConstOne d),
    mul_assoc, ← cdfSeq_eq_convConstOne_mul_pmfSeq hX0]

/-- Coordinatewise `ℝ≥0`-valued increment process $X_n^{[u]}$. -/
def coordArr {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (X n ω u : ℝ≥0)

/-- Definitional formula for `coordArr`. -/
theorem coordArr_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) (n : ℕ) (ω : Ω) :
    coordArr X u n ω = (X n ω u : ℝ≥0) := (rfl)

@[simp] theorem coordArr_apply {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (u : Fin d)
    (n : ℕ) (ω : Ω) : coordArr X u n ω = (X n ω u : ℝ≥0) := (rfl)

theorem arrival_coordArr {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (u : Fin d) (n : ℕ)
    (ω : Ω) :
    TauCeti.Probability.arrival (coordArr X u) n ω = (renewalEpoch X n ω u : ℝ≥0) := by
  simp [TauCeti.Probability.arrival_def, renewalEpoch_def, Finset.sum_apply]

theorem iIndepFun_coordArr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P) (u : Fin d) :
    iIndepFun (coordArr X u) P :=
  hindep.comp (fun _ k ↦ (k u : ℝ≥0)) (fun _ ↦ measurable_of_countable _)

theorem identDistrib_coordArr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (u : Fin d) (n : ℕ) :
    IdentDistrib (coordArr X u n) (coordArr X u 0) P P :=
  (hid n).comp (measurable_of_countable fun k : Fin d → ℕ ↦ (k u : ℝ≥0))

/-- $\ell^1$-norm `ℝ≥0`-valued increment process $|X_n|_1$. -/
def l1Arr {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (l1Norm (X n ω) : ℝ≥0)

/-- Definitional formula for `l1Arr`. -/
theorem l1Arr_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (n : ℕ) (ω : Ω) :
    l1Arr X n ω = (l1Norm (X n ω) : ℝ≥0) := (rfl)

@[simp] theorem l1Arr_apply {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (n : ℕ) (ω : Ω) :
    l1Arr X n ω = (l1Norm (X n ω) : ℝ≥0) := (rfl)

theorem arrival_l1Arr {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (n : ℕ) (ω : Ω) :
    TauCeti.Probability.arrival (l1Arr X) n ω = (l1Norm (renewalEpoch X n ω) : ℝ≥0) := by
  simp [TauCeti.Probability.arrival_def, l1Norm_renewalEpoch]

theorem iIndepFun_l1Arr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P) : iIndepFun (l1Arr X) P :=
  hindep.comp (fun _ k ↦ (l1Norm k : ℝ≥0)) (fun _ ↦ measurable_of_countable _)

theorem identDistrib_l1Arr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (n : ℕ) :
    IdentDistrib (l1Arr X n) (l1Arr X 0) P P :=
  (hid n).comp (measurable_of_countable fun k : Fin d → ℕ ↦ (l1Norm k : ℝ≥0))

theorem l1Arr_zero_eq_zero_iff {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (ω : Ω) :
    l1Arr X 0 ω = 0 ↔ X 0 ω = 0 := by simp [l1Arr_apply, l1Norm_eq_zero_iff]

/-- Marginal univariate counting process $N^{[u]}(k_u) = \sup\{n \in \mathbb{N} : S_n^{[u]} \le
k_u\}$ (`\label{subsec:renewal-chain-counting}`). -/
noncomputable def marginalCount {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (u : Fin d) (k : ℕ) (ω : Ω) : ℕ :=
  TauCeti.Probability.renewalCountNat (coordArr X u) (k : ℝ≥0) ω

/-- Definitional formula for `marginalCount`. -/
theorem marginalCount_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (u : Fin d) (k : ℕ) (ω : Ω) :
    marginalCount X u k ω = TauCeti.Probability.renewalCountNat (coordArr X u) (k : ℝ≥0) ω :=
  (rfl)

@[simp] theorem marginalCount_apply {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (u : Fin d) (k : ℕ) (ω : Ω) :
    marginalCount X u k ω = TauCeti.Probability.renewalCountNat (coordArr X u) (k : ℝ≥0) ω :=
  (rfl)

theorem le_marginalCount_iff {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} {u : Fin d} {ω : Ω}
    (hω : Tendsto (fun n ↦ renewalEpoch X n ω u) atTop atTop) {n k : ℕ} :
    n ≤ marginalCount X u k ω ↔ renewalEpoch X n ω u ≤ k := by
  have ht : Tendsto (fun n ↦ TauCeti.Probability.arrival (coordArr X u) n ω) atTop atTop := by
    simp_rw [arrival_coordArr]; exact tendsto_natCast_atTop_atTop.comp hω
  rw [marginalCount_apply, TauCeti.Probability.le_renewalCountNat_iff ht, arrival_coordArr]
  exact Nat.cast_le

/-- Extended-valued multi-time counting process $N_\infty(k) = \#\{n \ge 1 : S_n \le_d k\}$. -/
noncomputable def multiCountENNReal {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (k : Fin d → ℕ) (ω : Ω) : ℝ≥0∞ :=
  ∑' n : ℕ, if renewalEpoch X (n + 1) ω ≤ k then 1 else 0

/-- Definitional formula for `multiCountENNReal`. -/
theorem multiCountENNReal_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (k : Fin d → ℕ) (ω : Ω) :
    multiCountENNReal X k ω = ∑' n : ℕ, if renewalEpoch X (n + 1) ω ≤ k then 1 else 0 := (rfl)

@[fun_prop]
theorem measurable_multiCountENNReal {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, Measurable (X n)) (k : Fin d → ℕ) :
    Measurable (multiCountENNReal X k) := by
  simp only [funext (multiCountENNReal_def X k)]
  refine Measurable.tsum fun n ↦ Measurable.ite ?_ measurable_const measurable_const
  have hset : {a | renewalEpoch X (n + 1) a ≤ k} =
      renewalEpoch X (n + 1) ⁻¹' (boxIic k : Set (Fin d → ℕ)) := by ext a; simp
  rw [hset]
  exact (measurable_renewalEpoch hX (n + 1)) (Finset.measurableSet _)

@[fun_prop]
theorem aemeasurable_multiCountENNReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (k : Fin d → ℕ) :
    AEMeasurable (multiCountENNReal X k) P := by
  refine (measurable_multiCountENNReal (fun n ↦ (hX n).measurable_mk) k).aemeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun n ↦ (hX n).ae_eq_mk.symm] with ω hω
  simp only [multiCountENNReal_def]
  refine tsum_congr fun n ↦ ?_
  have heq : renewalEpoch (fun m ↦ (hX m).mk (X m)) (n + 1) ω = renewalEpoch X (n + 1) ω := by
    simp only [renewalEpoch_def]; exact Finset.sum_congr rfl fun i _ ↦ hω i
  rw [heq]

private lemma multiCountENNReal_eq_sum_range {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} {n : ℕ} (h : ¬ renewalEpoch X (n + 1) ω ≤ k) :
    multiCountENNReal X k ω =
      ∑ j ∈ Finset.range n, if renewalEpoch X (j + 1) ω ≤ k then 1 else 0 := by
  rw [multiCountENNReal_def]
  refine tsum_eq_sum fun j hj ↦ ite_eq_right fun hle ↦ h ?_
  rw [Finset.mem_range, not_lt] at hj
  exact (monotone_renewalEpoch X ω (Nat.succ_le_succ hj)).trans hle

@[simp]
theorem natCast_le_multiCountENNReal_iff {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} {n : ℕ} :
    (n : ℝ≥0∞) ≤ multiCountENNReal X k ω ↔ renewalEpoch X n ω ≤ k := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases n with _ | n
    · simp
    by_contra hnot
    have hle : multiCountENNReal X k ω ≤ n := by
      rw [multiCountENNReal_eq_sum_range hnot]
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ ↦ ?_).trans (by simp)
      split_ifs <;> simp
    exact absurd (h.trans hle) (by rw [Nat.cast_le]; omega)
  · calc (n : ℝ≥0∞) = ∑ j ∈ Finset.range n, (1 : ℝ≥0∞) := by simp
      _ = ∑ j ∈ Finset.range n, if renewalEpoch X (j + 1) ω ≤ k then 1 else 0 :=
        Finset.sum_congr rfl fun j hj ↦
          (ite_eq_left <| (monotone_renewalEpoch X ω (Finset.mem_range.1 hj)).trans h).symm
      _ ≤ multiCountENNReal X k ω := sum_le_tsum _

theorem multiCountENNReal_eq_natCast_iff {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} {n : ℕ} :
    multiCountENNReal X k ω = n ↔
      renewalEpoch X n ω ≤ k ∧ ¬ renewalEpoch X (n + 1) ω ≤ k := by
  refine ⟨fun h ↦ ⟨natCast_le_multiCountENNReal_iff.1 h.ge, fun h' ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have hle := natCast_le_multiCountENNReal_iff.2 h'
    rw [h, Nat.cast_le] at hle; omega
  · rw [multiCountENNReal_eq_sum_range h₂]
    calc ∑ j ∈ Finset.range n, (if renewalEpoch X (j + 1) ω ≤ k then 1 else 0 : ℝ≥0∞)
        = ∑ j ∈ Finset.range n, (1 : ℝ≥0∞) :=
          Finset.sum_congr rfl fun j hj ↦
            ite_eq_left <| (monotone_renewalEpoch X ω (Finset.mem_range.1 hj)).trans h₁
      _ = n := by simp

@[simp]
theorem multiCountENNReal_eq_top_iff {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} :
    multiCountENNReal X k ω = ⊤ ↔ ∀ n, renewalEpoch X n ω ≤ k := by
  refine ⟨fun h n ↦ natCast_le_multiCountENNReal_iff.1 (h ▸ le_top), fun h ↦ ?_⟩
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hne
  exact (natCast_le_multiCountENNReal_iff.2 (h n)).not_gt hn

@[simp]
theorem multiCountENNReal_lt_top_iff {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} :
    multiCountENNReal X k ω < ⊤ ↔ ∃ n, ¬ renewalEpoch X n ω ≤ k := by
  simp [lt_top_iff_ne_top, multiCountENNReal_eq_top_iff]

theorem exists_multiCountENNReal_eq_natCast {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} (h : multiCountENNReal X k ω ≠ ⊤) :
    ∃ n : ℕ, multiCountENNReal X k ω = n := by
  classical
  have hex := multiCountENNReal_lt_top_iff.1 (lt_top_iff_ne_top.2 h)
  obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 :=
    Nat.exists_eq_add_one.2 <| Nat.pos_of_ne_zero fun h0 ↦ by simpa [h0] using Nat.find_spec hex
  refine ⟨m, multiCountENNReal_eq_natCast_iff.2 ⟨not_not.mp (Nat.find_min hex (by omega)), ?_⟩⟩
  simpa [hm] using Nat.find_spec hex

theorem multiCountENNReal_le_l1Arr_renewalCount {Ω : Type*} {d : ℕ}
    (X : ℕ → Ω → Fin d → ℕ) (k : Fin d → ℕ) (ω : Ω) :
    multiCountENNReal X k ω ≤ TauCeti.Probability.renewalCount (l1Arr X) (l1Norm k : ℝ≥0) ω := by
  rw [multiCountENNReal_def, TauCeti.Probability.renewalCount_def]
  refine tsum_le_tsum fun n ↦ ?_
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso; apply h2
    rw [arrival_l1Arr, Nat.cast_le, l1Norm_def, l1Norm_def]
    exact Finset.sum_le_sum fun u _ ↦ h1 u
  · exact zero_le
  · exact le_rfl

theorem multiCountENNReal_eq_first_step {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (k : Fin d → ℕ) (ω : Ω) :
    multiCountENNReal X k ω =
      if X 0 ω ≤ k then 1 + multiCountENNReal (fun n ω ↦ X (n + 1) ω) (k - X 0 ω) ω else 0 := by
  split_ifs with h0
  · rw [multiCountENNReal_def, tsum_eq_zero_add' CompleteLattice.summable]
    have hfirst : (if renewalEpoch X (0 + 1) ω ≤ k then (1 : ℝ≥0∞) else 0) = 1 := by simp [h0]
    rw [hfirst, multiCountENNReal_def]
    congr 1; refine tsum_congr fun n ↦ ?_
    have hshift : renewalEpoch X (n + 1 + 1) ω ≤ k ↔
        renewalEpoch (fun m ω ↦ X (m + 1) ω) (n + 1) ω ≤ k - X 0 ω := by
      have heq : renewalEpoch X (n + 1 + 1) ω =
          X 0 ω + renewalEpoch (fun m ω ↦ X (m + 1) ω) (n + 1) ω := by
        simpa [add_comm] using renewalEpoch_add X 1 (n + 1) ω
      rw [heq]; refine ⟨fun h u ↦ Nat.le_sub_of_add_le' (h u), fun h u ↦ ?_⟩
      calc X 0 ω u + renewalEpoch (fun m ω ↦ X (m + 1) ω) (n + 1) ω u
          ≤ X 0 ω u + (k u - X 0 ω u) := Nat.add_le_add_left (h u) _
        _ = k u := Nat.add_sub_of_le (h0 u)
    simp [hshift]
  · rw [multiCountENNReal_def, tsum_congr fun n ↦ ite_eq_right fun hn ↦ ?_, tsum_zero]
    have h0' : renewalEpoch X 1 ω ≤ k :=
      (monotone_renewalEpoch X ω (Nat.succ_le_succ (Nat.zero_le n))).trans hn
    exact absurd (by simpa using h0') h0

/-- Natural-valued multi-time counting process $N(k) = \sup\{n \in \mathbb{N} : S_n \le_d k\}$
(`\eqref{eq:N-def}`), taking value `0` on explosive paths. -/
noncomputable def multiCount {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (k : Fin d → ℕ) (ω : Ω) : ℕ :=
  ⌊(multiCountENNReal X k ω).toReal⌋₊

/-- Definitional formula for `multiCount`. -/
theorem multiCount_def {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ) (k : Fin d → ℕ) (ω : Ω) :
    multiCount X k ω = ⌊(multiCountENNReal X k ω).toReal⌋₊ := (rfl)

theorem multiCount_eq_sSup {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (k : Fin d → ℕ) (ω : Ω) :
    multiCount X k ω = sSup {n : ℕ | renewalEpoch X n ω ≤ k} := by
  by_cases hex : ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ k
  · obtain ⟨m, hm⟩ := exists_multiCountENNReal_eq_natCast (multiCountENNReal_lt_top_iff.mpr hex).ne
    obtain ⟨hle, hgt⟩ := multiCountENNReal_eq_natCast_iff.mp hm
    have hmc : multiCount X k ω = m := by simp [multiCount_def, hm]
    have hset : {n : ℕ | renewalEpoch X n ω ≤ k} = Set.Iic m := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_Iic]
      refine ⟨fun hn ↦ by_contra fun hnm ↦ ?_, fun hn ↦ (monotone_renewalEpoch X ω hn).trans hle⟩
      exact hgt ((monotone_renewalEpoch X ω (not_le.mp hnm)).trans hn)
    rw [hmc, hset, csSup_Iic]
  · push Not at hex
    have htop : multiCountENNReal X k ω = ⊤ := multiCountENNReal_eq_top_iff.mpr hex
    have hset : {n : ℕ | renewalEpoch X n ω ≤ k} = Set.univ := by ext n; simp [hex n]
    simp [multiCount_def, htop, hset]

theorem natCast_multiCount_eq {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} (h : ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ k) :
    (multiCount X k ω : ℝ≥0∞) = multiCountENNReal X k ω := by
  obtain ⟨m, hm⟩ := exists_multiCountENNReal_eq_natCast (multiCountENNReal_lt_top_iff.mpr h).ne
  simp [multiCount_def, hm]

theorem natCast_multiCount_le {Ω : Type*} {d : ℕ} (X : ℕ → Ω → Fin d → ℕ)
    (k : Fin d → ℕ) (ω : Ω) :
    (multiCount X k ω : ℝ≥0∞) ≤ multiCountENNReal X k ω := by
  by_cases h : ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ k
  · exact (natCast_multiCount_eq h).le
  · push Not at h; rw [multiCountENNReal_eq_top_iff.mpr h]; exact le_top

@[fun_prop] theorem measurable_multiCount {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, Measurable (X n)) (k : Fin d → ℕ) :
    Measurable (multiCount X k) := by
  simp only [funext (multiCount_def X k)]
  exact (measurable_multiCountENNReal hX k).ennreal_toReal.nat_floor

@[fun_prop] theorem aemeasurable_multiCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hX : ∀ n, AEMeasurable (X n) P) (k : Fin d → ℕ) :
    AEMeasurable (multiCount X k) P := by
  simp only [funext (multiCount_def X k)]
  exact Nat.measurable_floor.comp_aemeasurable
    (aemeasurable_multiCountENNReal hX k).ennreal_toReal

theorem multiCount_le_renewalCountNat {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω}
    (hω : Tendsto (fun n ↦ TauCeti.Probability.arrival (l1Arr X) n ω) atTop atTop) :
    multiCount X k ω ≤ TauCeti.Probability.renewalCountNat (l1Arr X) (l1Norm k : ℝ≥0) ω := by
  rw [← Nat.cast_le (α := ℝ≥0∞), TauCeti.Probability.natCast_renewalCountNat hω]
  exact (natCast_multiCount_le X k ω).trans (multiCountENNReal_le_l1Arr_renewalCount X k ω)

/-- Remark `\label{rem:N-S}`: $N(k) \ge n \iff S_n \le_d k$ on non-explosive paths. -/
theorem le_multiCount_iff {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} (h : ∃ m : ℕ, ¬ renewalEpoch X m ω ≤ k) {n : ℕ} :
    n ≤ multiCount X k ω ↔ renewalEpoch X n ω ≤ k := by
  rw [← Nat.cast_le (α := ℝ≥0∞), natCast_multiCount_eq h, natCast_le_multiCountENNReal_iff]

theorem multiCount_eq_iff {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} (h : ∃ m : ℕ, ¬ renewalEpoch X m ω ≤ k) {n : ℕ} :
    multiCount X k ω = n ↔ renewalEpoch X n ω ≤ k ∧ ¬ renewalEpoch X (n + 1) ω ≤ k := by
  rw [← Nat.cast_inj (R := ℝ≥0∞), natCast_multiCount_eq h, multiCountENNReal_eq_natCast_iff]

theorem monotone_multiCount {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} {ω : Ω}
    (hω : ∀ k : Fin d → ℕ, ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ k) :
    Monotone fun k ↦ multiCount X k ω := fun k₁ k₂ hkl ↦ by
  rw [le_multiCount_iff (hω k₂)]
  exact ((le_multiCount_iff (hω k₁)).mp le_rfl).trans hkl

/-- Almost sure non-explosion of `renewalEpoch` under $f(0_d) < 1$ (`\label{rem:N-S}`). -/
theorem ae_exists_not_renewalEpoch_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ k : Fin d → ℕ, ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ k := by
  have hl1_zero : P {ω | l1Arr X 0 ω = 0} < 1 := by
    convert hzero using 2; ext ω; simp [l1Norm_eq_zero_iff]
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop
    (iIndepFun_l1Arr hindep) (identDistrib_l1Arr hid) hl1_zero] with ω hω k
  obtain ⟨n, hn⟩ := (tendsto_atTop_atTop.mp hω) ((l1Norm k + 1 : ℕ) : ℝ≥0)
  refine ⟨n, fun hle ↦ ?_⟩
  have h1 : ((l1Norm k + 1 : ℕ) : ℝ≥0) ≤ (l1Norm (renewalEpoch X n ω) : ℝ≥0) := by
    simpa [arrival_l1Arr] using hn n le_rfl
  have h1' : l1Norm k + 1 ≤ l1Norm (renewalEpoch X n ω) := Nat.cast_le.mp h1
  have h2 : l1Norm (renewalEpoch X n ω) ≤ l1Norm k := Finset.sum_le_sum fun u _ ↦ hle u
  omega

theorem ae_natCast_multiCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ k : Fin d → ℕ, (multiCount X k ω : ℝ≥0∞) = multiCountENNReal X k ω := by
  filter_upwards [ae_exists_not_renewalEpoch_le hindep hid hzero] with ω hω k
  exact natCast_multiCount_eq (hω k)

/-- Equation `\eqref{eq:N-min-marginals}`: when $d \ge 1$ and every coordinate diverges,
$N(k) = \min_{1 \le u \le d} N^{[u]}(k_u)$. -/
theorem multiCount_eq_iInf_marginalCount {Ω : Type*} {d : ℕ} [NeZero d]
    {X : ℕ → Ω → Fin d → ℕ} {ω : Ω}
    (hdiv : ∀ u : Fin d, Tendsto (fun n ↦ renewalEpoch X n ω u) atTop atTop)
    (k : Fin d → ℕ) :
    multiCount X k ω =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ marginalCount X u (k u) ω) := by
  have hfin : ∃ m : ℕ, ¬ renewalEpoch X m ω ≤ k := by
    obtain ⟨m, hm⟩ := (tendsto_atTop_atTop.mp (hdiv 0)) (k 0 + 1)
    exact ⟨m, fun hle ↦ by have := (hm m le_rfl).trans (hle 0); omega⟩
  have hiff : ∀ n : ℕ, n ≤ multiCount X k ω ↔
      n ≤ Finset.univ.inf' Finset.univ_nonempty (fun u ↦ marginalCount X u (k u) ω) := by
    intro n; rw [le_multiCount_iff hfin, Finset.le_inf'_iff]
    exact ⟨fun h u _ ↦ (le_marginalCount_iff (hdiv u)).mpr (h u),
      fun h u ↦ (le_marginalCount_iff (hdiv u)).mp (h u (Finset.mem_univ u))⟩
  exact Nat.le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

theorem ae_tendsto_coordArr_atTop {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hmarg : ∀ u : Fin d, P {ω | X 0 ω u = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ u : Fin d, Tendsto (fun n ↦ renewalEpoch X n ω u) atTop atTop := by
  rw [ae_all_iff]; intro u
  have hzu : P {ω | coordArr X u 0 ω = 0} < 1 := by simpa [coordArr_apply] using hmarg u
  filter_upwards [TauCeti.Probability.ae_tendsto_arrival_atTop
    (iIndepFun_coordArr hindep u) (identDistrib_coordArr hid u) hzu] with ω hω
  simp_rw [arrival_coordArr] at hω; exact tendsto_natCast_atTop_iff.mp hω

theorem ae_multiCount_eq_iInf_marginalCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} [NeZero d] {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P)
    (hmarg : ∀ u : Fin d, P {ω | X 0 ω u = 0} < 1) :
    ∀ᵐ ω ∂P, ∀ k : Fin d → ℕ, multiCount X k ω =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ marginalCount X u (k u) ω) := by
  filter_upwards [ae_tendsto_coordArr_atTop hindep hid hmarg] with ω hω k
  exact multiCount_eq_iInf_marginalCount hω k

/-- Deterministic bound under `\eqref{eq:no-zero-vector}` (L679): if $X_i(\omega) \neq 0_d$ for
all $i$, then $N(k)(\omega) \le |k|_1$. -/
theorem multiCount_le_l1Norm_of_ne_zero {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {ω : Ω} (hne : ∀ i : ℕ, X i ω ≠ 0) (k : Fin d → ℕ) :
    multiCount X k ω ≤ l1Norm k := by
  have hl1 : ∀ n : ℕ, n ≤ l1Norm (renewalEpoch X n ω) := fun n ↦ by
    rw [l1Norm_renewalEpoch]
    have hge : ∀ i : ℕ, 1 ≤ l1Norm (X i ω) := fun i ↦
      Nat.pos_of_ne_zero fun h0 ↦ hne i (l1Norm_eq_zero_iff.mp h0)
    calc n = ∑ _i ∈ Finset.range n, 1 := by simp
      _ ≤ ∑ i ∈ Finset.range n, l1Norm (X i ω) := Finset.sum_le_sum fun i _ ↦ hge i
  have hfin : ∃ m : ℕ, ¬ renewalEpoch X m ω ≤ k := by
    refine ⟨l1Norm k + 1, fun hle ↦ ?_⟩
    have h1 := hl1 (l1Norm k + 1)
    have h2 : l1Norm (renewalEpoch X (l1Norm k + 1) ω) ≤ l1Norm k :=
      Finset.sum_le_sum fun u _ ↦ hle u
    omega
  have hle : renewalEpoch X (multiCount X k ω) ω ≤ k := (le_multiCount_iff hfin).mp le_rfl
  exact (hl1 _).trans (Finset.sum_le_sum fun u _ ↦ hle u)

/-- Almost sure bound $N(k) \le |k|_1$ under $f(0_d) = 0$ (`\eqref{eq:no-zero-vector}`, L679). -/
theorem ae_multiCount_le_l1Norm_of_apply_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} = 0) :
    ∀ᵐ ω ∂P, ∀ k : Fin d → ℕ, multiCount X k ω ≤ l1Norm k := by
  have hne : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω ≠ 0 := by
    rw [ae_all_iff]; intro i
    have h0 : P {ω | X i ω = 0} = 0 := by
      change P (X i ⁻¹' {0}) = 0
      rw [(hid i).measure_mem_eq (measurableSet_singleton 0)]; exact hzero
    exact ae_iff.mpr (by simpa using h0)
  filter_upwards [hne] with ω hω k
  exact multiCount_le_l1Norm_of_ne_zero hω k

/-- Multi-time renewal function $M(k) = \mathbb{E}[N(k)]$ (`\label{subsec:renewal-chain-counting}`).
-/
noncomputable def renewalFunc {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) : MultiSeq d where
  toFun k := ∫ ω, (multiCount X k ω : ℝ) ∂P

/-- Definitional formula for `renewalFunc`. -/
theorem renewalFunc_def {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) :
    renewalFunc P X = ⟨fun k ↦ ∫ ω, (multiCount X k ω : ℝ) ∂P⟩ := (rfl)

@[simp] theorem renewalFunc_apply {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (k : Fin d → ℕ) :
    renewalFunc P X k = ∫ ω, (multiCount X k ω : ℝ) ∂P := (rfl)

theorem renewalFunc_nonneg {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (X : ℕ → Ω → Fin d → ℕ) (k : Fin d → ℕ) :
    0 ≤ renewalFunc P X k := integral_nonneg fun _ ↦ Nat.cast_nonneg _

end RenewalChain

section DistributionsAndRenewalEq

/-- Proposition `\label{prop:dist-N}` (survival function):
$\mathbb{P}(N(k) \ge n) = F_n(k)$. -/
theorem measureReal_le_multiCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1)
    (k : Fin d → ℕ) (n : ℕ) :
    P.real {ω | n ≤ multiCount X k ω} = cdfSeq P (renewalEpoch X n) k := by
  have hae : ({ω | n ≤ multiCount X k ω} : Set Ω) =ᵐ[P] {ω | renewalEpoch X n ω ≤ k} := by
    filter_upwards [ae_exists_not_renewalEpoch_le hindep hid hzero] with ω hω
    exact le_multiCount_iff (hω k)
  rw [cdfSeq_apply, measureReal_congr hae]

/-- Proposition `\label{prop:dist-N}` (cdf): $\mathbb{P}(N(k) \le n) = 1 - F_{n+1}(k)$. -/
theorem measureReal_multiCount_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1)
    (k : Fin d → ℕ) (n : ℕ) :
    P.real {ω | multiCount X k ω ≤ n} = 1 - cdfSeq P (renewalEpoch X (n + 1)) k := by
  have := hindep.isProbabilityMeasure
  have hm := aemeasurable_multiCount (fun m ↦ (hid m).aemeasurable_fst) k
  have hcompl : ({ω | multiCount X k ω ≤ n} : Set Ω) = {ω | n + 1 ≤ multiCount X k ω}ᶜ := by
    ext ω; simp
  have hnull : NullMeasurableSet {ω | n + 1 ≤ multiCount X k ω} P := by
    change NullMeasurableSet (multiCount X k ⁻¹' Set.Ici (n + 1)) P
    exact hm.nullMeasurableSet_preimage measurableSet_Ici
  rw [hcompl, probReal_compl_eq_one_sub₀ hnull,
    measureReal_le_multiCount hindep hid hzero k (n + 1)]

/-- Proposition `\label{prop:dist-N}` (pmf): $\mathbb{P}(N(k) = n) = F_n(k) - F_{n+1}(k)$. -/
theorem measureReal_multiCount_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1)
    (k : Fin d → ℕ) (n : ℕ) :
    P.real {ω | multiCount X k ω = n} =
      cdfSeq P (renewalEpoch X n) k - cdfSeq P (renewalEpoch X (n + 1)) k := by
  have := hindep.isProbabilityMeasure
  have hm := aemeasurable_multiCount (fun m ↦ (hid m).aemeasurable_fst) k
  have hsdiff : ({ω | multiCount X k ω = n} : Set Ω) =
      {ω | n ≤ multiCount X k ω} \ {ω | n + 1 ≤ multiCount X k ω} := by
    ext ω; simp; omega
  have hsub : {ω | n + 1 ≤ multiCount X k ω} ⊆ {ω | n ≤ multiCount X k ω} :=
    fun ω h ↦ Nat.le_trans (Nat.le_succ n) h
  have hnull : NullMeasurableSet {ω | n + 1 ≤ multiCount X k ω} P := by
    change NullMeasurableSet (multiCount X k ⁻¹' Set.Ici (n + 1)) P
    exact hm.nullMeasurableSet_preimage measurableSet_Ici
  have hadd := measureReal_inter_add_sdiff₀ (μ := P) (s := {ω | n ≤ multiCount X k ω}) hnull
  rw [Set.inter_eq_right.mpr hsub, ← hsdiff] at hadd
  rw [← measureReal_le_multiCount hindep hid hzero k n,
    ← measureReal_le_multiCount hindep hid hzero k (n + 1)]
  linarith

/-- Integrability of `multiCount X k` under $f(0_d) < 1$
(`\label{subsec:renewal-equation-solution}`). -/
theorem integrable_multiCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1)
    (k : Fin d → ℕ) :
    Integrable (fun ω ↦ (multiCount X k ω : ℝ)) P := by
  have := hindep.isProbabilityMeasure
  have hm := aemeasurable_multiCount (fun m ↦ (hid m).aemeasurable_fst) k
  refine ⟨((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
    hm).aestronglyMeasurable, ?_⟩
  have hfin_lt : ∫⁻ ω, (multiCount X k ω : ℝ≥0∞) ∂P < ∞ := by
    calc ∫⁻ ω, (multiCount X k ω : ℝ≥0∞) ∂P
        ≤ ∫⁻ ω, TauCeti.Probability.renewalCount (l1Arr X) (l1Norm k : ℝ≥0) ω ∂P :=
          lintegral_mono fun ω ↦
            (natCast_multiCount_le X k ω).trans (multiCountENNReal_le_l1Arr_renewalCount X k ω)
      _ = (P.map (l1Arr X 0)).renewalFunction (l1Norm k : ℝ≥0) :=
          TauCeti.Probability.lintegral_renewalCount (iIndepFun_l1Arr hindep)
            (identDistrib_l1Arr hid) _
      _ < ∞ := by
          have hprob : IsProbabilityMeasure (P.map (l1Arr X 0)) :=
            (Measure.isProbabilityMeasure_map_iff (identDistrib_l1Arr hid 0).aemeasurable_fst).mpr
              ‹_›
          refine Measure.renewalFunction_lt_top (P.map (l1Arr X 0)) ?_ _
          rw [Measure.map_apply_of_aemeasurable (identDistrib_l1Arr hid 0).aemeasurable_fst
            (measurableSet_singleton 0)]
          convert hzero using 2; ext ω; simp [l1Norm_eq_zero_iff]
  have hen : (fun ω ↦ ‖(multiCount X k ω : ℝ)‖ₑ) = fun ω ↦ (multiCount X k ω : ℝ≥0∞) := by
    ext ω; simp
  simpa [HasFiniteIntegral, hen] using hfin_lt

/-- Series representation $M(k) = \sum_{n=0}^{\infty} F_{n+1}(k)$
(`\label{subsec:renewal-equation-solution}`). -/
theorem hasSum_cdfSeq_renewalFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1)
    (k : Fin d → ℕ) :
    HasSum (fun n : ℕ ↦ cdfSeq P (renewalEpoch X (n + 1)) k) (renewalFunc P X k) := by
  have := hindep.isProbabilityMeasure
  have hXmeas : ∀ m, AEMeasurable (X m) P := fun m ↦ (hid m).aemeasurable_fst
  have hS : ∀ n : ℕ, AEMeasurable (renewalEpoch X (n + 1)) P := fun n ↦
    aemeasurable_renewalEpoch hXmeas (n + 1)
  have hnull : ∀ n : ℕ, NullMeasurableSet {ω | renewalEpoch X (n + 1) ω ≤ k} P := fun n ↦ by
    have hpre : {ω | renewalEpoch X (n + 1) ω ≤ k} =
        renewalEpoch X (n + 1) ⁻¹' (boxIic k : Set (Fin d → ℕ)) := by ext ω; simp
    rw [hpre]; exact (hS n).nullMeasurableSet_preimage (Finset.measurableSet _)
  have hterm : ∀ n ω, (if renewalEpoch X (n + 1) ω ≤ k then (1 : ℝ≥0∞) else 0) =
      ({ω | renewalEpoch X (n + 1) ω ≤ k}).indicator (fun _ ↦ 1) ω := fun n ω ↦ by
    by_cases h : renewalEpoch X (n + 1) ω ≤ k <;> simp [h]
  have hlin : ∫⁻ ω, multiCountENNReal X k ω ∂P =
      ∑' n : ℕ, P {ω | renewalEpoch X (n + 1) ω ≤ k} := by
    simp only [multiCountENNReal_def, hterm]
    rw [lintegral_tsum fun n ↦ aemeasurable_const.indicator₀ (hnull n)]
    exact tsum_congr fun n ↦ by rw [lintegral_indicator_const₀ (hnull n), one_mul]
  have heq_ae : ∫⁻ ω, (multiCount X k ω : ℝ≥0∞) ∂P = ∫⁻ ω, multiCountENNReal X k ω ∂P :=
    lintegral_congr_ae <| by
      filter_upwards [ae_natCast_multiCount hindep hid hzero] with ω hω; exact hω k
  have hlt : ∫⁻ ω, (multiCount X k ω : ℝ≥0∞) ∂P < ∞ := by
    have hen : (fun ω ↦ ‖(multiCount X k ω : ℝ)‖ₑ) = fun ω ↦ (multiCount X k ω : ℝ≥0∞) := by
      ext ω; simp
    simpa [HasFiniteIntegral, hen] using (integrable_multiCount hindep hid hzero k).2
  have hs : Summable fun n : ℕ ↦ cdfSeq P (renewalEpoch X (n + 1)) k := by
    simpa [cdfSeq_apply, measureReal_def] using
      ENNReal.summable_toReal (by rw [← hlin, ← heq_ae]; exact hlt.ne)
  have hval : ∑' n : ℕ, cdfSeq P (renewalEpoch X (n + 1)) k = renewalFunc P X k := by
    calc ∑' n : ℕ, cdfSeq P (renewalEpoch X (n + 1)) k
        = (∑' n : ℕ, P {ω | renewalEpoch X (n + 1) ω ≤ k}).toReal :=
          (ENNReal.tsum_toReal_eq fun n ↦ measure_ne_top P _).symm
      _ = (∫⁻ ω, (multiCount X k ω : ℝ≥0∞) ∂P).toReal := by rw [← hlin, ← heq_ae]
      _ = ∫ ω, (multiCount X k ω : ℝ) ∂P := by
          have hm : AEStronglyMeasurable (fun ω ↦ (multiCount X k ω : ℝ)) P :=
            ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp_aemeasurable
              (aemeasurable_multiCount hXmeas k)).aestronglyMeasurable
          rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity) hm]
          congr 1; exact lintegral_congr fun ω ↦ by rw [ENNReal.ofReal_natCast]
  exact hval ▸ hs.hasSum

/-- First-step pathwise decomposition of `multiCount` on non-explosive paths
(`\label{prop:renewal-eq-M}`). -/
theorem multiCount_eq_first_step {Ω : Type*} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ}
    {k : Fin d → ℕ} {ω : Ω} (h : ∃ n : ℕ, ¬ renewalEpoch X n ω ≤ k) :
    multiCount X k ω =
      if X 0 ω ≤ k then 1 + multiCount (fun n ω ↦ X (n + 1) ω) (k - X 0 ω) ω else 0 := by
  rw [← Nat.cast_inj (R := ℝ≥0∞), natCast_multiCount_eq h, multiCountENNReal_eq_first_step]
  split_ifs with hx0
  · have hshift : ∃ n : ℕ, ¬ renewalEpoch (fun m ω ↦ X (m + 1) ω) n ω ≤ k - X 0 ω := by
      obtain ⟨n, hn⟩ := h
      refine ⟨n, fun hle ↦ hn ((monotone_renewalEpoch X ω (Nat.le_succ n)).trans ?_)⟩
      have heq : renewalEpoch X (n + 1) ω =
          X 0 ω + renewalEpoch (fun m ω ↦ X (m + 1) ω) n ω := by
        simpa [add_comm] using renewalEpoch_add X 1 n ω
      change renewalEpoch X (n + 1) ω ≤ k
      rw [heq]; intro u
      calc X 0 ω u + renewalEpoch (fun m ω ↦ X (m + 1) ω) n ω u
          ≤ X 0 ω u + (k u - X 0 ω u) := Nat.add_le_add_left (hle u) _
        _ = k u := Nat.add_sub_of_le (hx0 u)
    rw [Nat.cast_add, Nat.cast_one, natCast_multiCount_eq hshift]
  · simp

/-- Proposition `\label{prop:renewal-eq-M}` (`\eqref{eq:renewal-eq-M}`):
the renewal function satisfies $M = F + f * M$. -/
theorem renewalFunc_eq_renewalEq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1) :
    renewalFunc P X = cdfSeq P (X 0) + pmfSeq P (X 0) * renewalFunc P X := by
  ext k
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_cdfSeq_renewalFunc hindep hid hzero k)
  simp only [Finset.sum_range_one, zero_add] at hshift
  have h1 : renewalEpoch X 1 = X 0 := funext (renewalEpoch_one X)
  rw [h1] at hshift
  have htail : HasSum (fun n : ℕ ↦ cdfSeq P (renewalEpoch X (n + 1 + 1)) k)
      ((pmfSeq P (X 0) * renewalFunc P X) k) := by
    have hconv : (fun n : ℕ ↦ cdfSeq P (renewalEpoch X (n + 1 + 1)) k) =
        fun n : ℕ ↦ ∑ ℓ ∈ boxIic k,
          pmfSeq P (X 0) ℓ * cdfSeq P (renewalEpoch X (n + 1)) (k - ℓ) := by
      ext n
      rw [cdfSeq_renewalEpoch_succ hindep hid (n + 1), pow_succ', mul_assoc,
        ← cdfSeq_renewalEpoch_succ hindep hid n, mul_apply]
    rw [hconv, mul_apply]
    exact hasSum_sum fun ℓ _ ↦ (hasSum_cdfSeq_renewalFunc hindep hid hzero (k - ℓ)).mul_left _
  have hsub := hshift.sub htail
  have hz : (fun n ↦ cdfSeq P (renewalEpoch X (n + 1 + 1)) k -
      cdfSeq P (renewalEpoch X (n + 1 + 1)) k) = 0 := by ext n; simp
  rw [hz] at hsub
  have heq0 := hsub.unique hasSum_zero
  simp only [add_apply]
  linarith

end DistributionsAndRenewalEq

section GeneralRenewalEquation

/-- Definition `\label{def:general-renewal}` (`\eqref{eq:renewal-equation}`):
a discrete multi-time renewal equation has the form $g = b + f * g$. -/
def IsRenewalEq {d : ℕ} (f b g : MultiSeq d) : Prop :=
  g = b + f * g

/-- Definitional characterization of `IsRenewalEq`. -/
theorem isRenewalEq_def {d : ℕ} (f b g : MultiSeq d) :
    IsRenewalEq f b g ↔ g = b + f * g := Iff.rfl

@[simp] theorem isRenewalEq_iff {d : ℕ} (f b g : MultiSeq d) :
    IsRenewalEq f b g ↔ g = b + f * g := Iff.rfl

/-- Invertibility of $e_0 - f$ whenever $f(0_d) \neq 1$. -/
theorem isUnit_one_sub_of_apply_zero_ne_one {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) :
    IsUnit (1 - f) := by rw [isUnit_iff_apply_zero_ne_zero]; simp [sub_ne_zero.mpr hf.symm]

/-- Invertibility of $e_0 - f$ when $f(0_d) < 1$ (`\label{thm:general-renewal-solution}`). -/
theorem isUnit_one_sub_of_apply_zero_lt_one {d : ℕ} {f : MultiSeq d} (hf : f 0 < 1) :
    IsUnit (1 - f) := isUnit_one_sub_of_apply_zero_ne_one hf.ne

/-- Equivalence characterizing solutions of `g = b + f * g` (`\label{thm:general-renewal-solution}`,
`\eqref{eq:general-solution}`). -/
theorem isRenewalEq_iff_eq_convInv_mul {d : ℕ} {f b g : MultiSeq d} (hf : f 0 ≠ 1) :
    IsRenewalEq f b g ↔ g = convInv (1 - f) * b := by
  have h0 : (1 - f) 0 ≠ 0 := by simp [sub_ne_zero.mpr hf.symm]
  rw [isRenewalEq_iff]; refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · have hmul : (1 - f) * g = b := by
      calc (1 - f) * g = g - f * g := by ring
        _ = b := (eq_sub_of_add_eq hg.symm).symm
    calc g = (convInv (1 - f) * (1 - f)) * g := by rw [convInv_mul h0, one_mul]
      _ = convInv (1 - f) * b := by rw [mul_assoc, hmul]
  · have hmul : (1 - f) * g = b := by rw [hg, ← mul_assoc, mul_convInv h0, one_mul]
    calc g = (1 - f) * g + f * g := by ring
      _ = b + f * g := by rw [hmul]

/-- Theorem `\label{thm:general-renewal-solution}` (`\eqref{eq:general-solution}`):
for $f(0_d) \neq 1$, $g = b + f * g$ has a unique solution $g = (e_0 - f)^{(-1)} * b$. -/
theorem existsUnique_isRenewalEq {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) (b : MultiSeq d) :
    ∃! g : MultiSeq d, IsRenewalEq f b g :=
  ⟨convInv (1 - f) * b, (isRenewalEq_iff_eq_convInv_mul hf).mpr rfl,
    fun _ hg ↦ (isRenewalEq_iff_eq_convInv_mul hf).mp hg⟩

/-- Theorem `\label{thm:general-renewal-solution}` under $f(0_d) < 1$: $(e_0 - f)$ is a unit and
$g = b + f * g$ has a unique solution. -/
theorem existsUnique_isRenewalEq_of_lt_one {d : ℕ} {f : MultiSeq d} (hf : f 0 < 1)
    (b : MultiSeq d) : IsUnit (1 - f) ∧ ∃! g : MultiSeq d, IsRenewalEq f b g :=
  ⟨isUnit_one_sub_of_apply_zero_lt_one hf, existsUnique_isRenewalEq hf.ne b⟩

/-- Renewal-equation formulation of Proposition `\label{prop:renewal-eq-M}`. -/
theorem isRenewalEq_renewalFunc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1) :
    IsRenewalEq (pmfSeq P (X 0)) (cdfSeq P (X 0)) (renewalFunc P X) :=
  (isRenewalEq_iff _ _ _).mpr (renewalFunc_eq_renewalEq hindep hid hzero)

/-- Corollary `\label{cor:M-explicit}` (`\eqref{eq:renewal-function}`):
$M = (e_0 - f)^{(-1)} * F$. -/
theorem renewalFunc_eq_convInv_mul_cdfSeq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} < 1) :
    renewalFunc P X = convInv (1 - pmfSeq P (X 0)) * cdfSeq P (X 0) := by
  have := hindep.isProbabilityMeasure
  have hlt1 : pmfSeq P (X 0) 0 < 1 := by
    rw [pmfSeq_apply, measureReal_def]
    simpa using (ENNReal.toReal_lt_toReal (measure_ne_top P _) ENNReal.one_ne_top).mpr hzero
  exact (isRenewalEq_iff_eq_convInv_mul hlt1.ne).mp (isRenewalEq_renewalFunc hindep hid hzero)

/-- When $f(0_d) = 0$, $(e_0 - f)^{(-1)}$ is a finite truncated geometric sum at every
multi-index $k$ (`\label{cor:M-explicit}`). -/
theorem convInv_one_sub_eq_sum_of_apply_zero_eq_zero {d : ℕ} {f : MultiSeq d} (hf0 : f 0 = 0)
    (k : Fin d → ℕ) :
    convInv (1 - f) k = ∑ n ∈ Finset.range (l1Norm k + 1), (f ^ n) k := by
  have h10 : (1 - f) 0 = 1 := by simp [hf0]
  have hnorm : normalize (1 - f) = 1 - f := by ext m; simp [normalize_apply, hf0]
  rw [convInv_apply, h10, inv_one, one_mul, hnorm]; simp only [sub_sub_cancel]

/-- Corollary `\label{cor:M-explicit}` (finite sum under $f(0_d) = 0$):
$M(k) = \sum_{n=1}^{|k|_1} F_n(k)$. -/
theorem renewalFunc_eq_sum_cdfSeq_of_apply_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} {X : ℕ → Ω → Fin d → ℕ} (hindep : iIndepFun X P)
    (hid : ∀ n, IdentDistrib (X n) (X 0) P P) (hzero : P {ω | X 0 ω = 0} = 0)
    (k : Fin d → ℕ) :
    renewalFunc P X k = ∑ n ∈ Finset.Icc 1 (l1Norm k), cdfSeq P (renewalEpoch X n) k := by
  have := hindep.isProbabilityMeasure
  have hlt1 : P {ω | X 0 ω = 0} < 1 := by rw [hzero]; exact zero_lt_one
  have hf0 : pmfSeq P (X 0) 0 = 0 := by simp [pmfSeq_apply, measureReal_def, hzero]
  have hsum := hasSum_cdfSeq_renewalFunc hindep hid hlt1 k
  have hvan : ∀ m : ℕ, m ∉ Finset.range (l1Norm k) →
      cdfSeq P (renewalEpoch X (m + 1)) k = 0 := by
    intro m hm; rw [Finset.mem_range, not_lt] at hm
    rw [cdfSeq_renewalEpoch hindep hid (m + 1), convConstOne_mul_apply]
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_; rw [mem_boxIic] at hℓ
    exact pow_eq_zero_of_sum_lt hf0 (by
      have := Finset.sum_le_sum fun u (_ : u ∈ Finset.univ) ↦ hℓ u
      simpa [l1Norm_def] using lt_of_le_of_lt this (Nat.lt_succ_of_le hm))
  have heq : renewalFunc P X k =
      ∑ m ∈ Finset.range (l1Norm k), cdfSeq P (renewalEpoch X (m + 1)) k := by
    rw [← hsum.tsum_eq]; exact tsum_eq_sum hvan
  rw [heq]; refine Finset.sum_bij' (fun m _ ↦ m + 1) (fun n _ ↦ n - 1)
    (fun m hm ↦ by rw [Finset.mem_range] at hm; simp only [Finset.mem_Icc]; omega)
    (fun n hn ↦ by simp only [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega)
    (fun _ _ ↦ by omega) (fun _ hn ↦ by simp only [Finset.mem_Icc] at hn; omega) (fun _ _ ↦ rfl)

end GeneralRenewalEquation

section EmbeddedChainAndNeumann

/-- Embedded (batch-free) sequence $f^*$ (`\label{rem:no-batch}`, `\eqref{eq:f-star-def}`):
$f^*(0_d) = 0$ and $f^*(k) = f(k) / (1 - f(0_d))$ for $k \neq 0_d$ (totalized to `0` at $1$). -/
noncomputable def embeddedPMFSeq {d : ℕ} (f : MultiSeq d) : MultiSeq d where
  toFun k := if k = 0 then 0 else f k / (1 - f 0)

/-- Definitional formula for `embeddedPMFSeq`. -/
theorem embeddedPMFSeq_def {d : ℕ} (f : MultiSeq d) :
    embeddedPMFSeq f = ⟨fun k ↦ if k = 0 then 0 else f k / (1 - f 0)⟩ := (rfl)

@[simp] theorem embeddedPMFSeq_apply {d : ℕ} (f : MultiSeq d) (k : Fin d → ℕ) :
    embeddedPMFSeq f k = if k = 0 then 0 else f k / (1 - f 0) := (rfl)

theorem embeddedPMFSeq_zero {d : ℕ} (f : MultiSeq d) : embeddedPMFSeq f 0 = 0 := by simp

theorem embeddedPMFSeq_of_ne_zero {d : ℕ} (f : MultiSeq d) {k : Fin d → ℕ} (hk : k ≠ 0) :
    embeddedPMFSeq f k = f k / (1 - f 0) := by simp [hk]

theorem exists_ne_zero_mem_support {d : ℕ} {f : PMF (Fin d → ℕ)} (hf : f 0 < 1) :
    ∃ a ∈ ({0} : Set (Fin d → ℕ))ᶜ, a ∈ f.support := by
  by_contra hnone; push Not at hnone
  have hsub : f.support ⊆ {0} := fun a ha ↦ by_contra fun ha0 ↦ hnone a ha0 ha
  have h1 : f 0 = 1 := by
    simpa [PMF.toOuterMeasure_apply_singleton] using
      (PMF.toOuterMeasure_apply_eq_one_iff (p := f) (s := {0})).mpr hsub
  exact hf.ne h1

/-- Embedded (batch-free) `PMF (Fin d → ℕ)` conditioned on $X \neq 0_d$ (`\label{rem:no-batch}`,
`\eqref{eq:f-star-def}`). -/
noncomputable def embeddedPMF {d : ℕ} (f : PMF (Fin d → ℕ)) (hf : f 0 < 1) :
    PMF (Fin d → ℕ) :=
  f.filter ({0} : Set (Fin d → ℕ))ᶜ (exists_ne_zero_mem_support hf)

/-- Definitional formula for `embeddedPMF`. -/
theorem embeddedPMF_def {d : ℕ} (f : PMF (Fin d → ℕ)) (hf : f 0 < 1) :
    embeddedPMF f hf = f.filter ({0} : Set (Fin d → ℕ))ᶜ (exists_ne_zero_mem_support hf) := (rfl)

@[simp] theorem embeddedPMF_apply_zero {d : ℕ} (f : PMF (Fin d → ℕ)) (hf : f 0 < 1) :
    embeddedPMF f hf 0 = 0 := PMF.filter_apply_eq_zero_of_notMem _ (by simp)

private lemma tsum_indicator_compl_zero {d : ℕ} (f : PMF (Fin d → ℕ)) :
    ∑' a : Fin d → ℕ, ({0} : Set (Fin d → ℕ))ᶜ.indicator f a = 1 - f 0 := by
  refine (ENNReal.sub_eq_of_eq_add (f.apply_ne_top 0) ?_).symm
  rw [add_comm, ← f.tsum_coe, tsum_eq_add_tsum_ite (0 : Fin d → ℕ)]
  congr 1; refine tsum_congr fun a ↦ ?_; split_ifs with ha <;> simp [ha]

theorem embeddedPMF_apply_ne_zero {d : ℕ} (f : PMF (Fin d → ℕ)) (hf : f 0 < 1)
    {k : Fin d → ℕ} (hk : k ≠ 0) :
    embeddedPMF f hf k = f k * (1 - f 0)⁻¹ := by
  rw [embeddedPMF_def, PMF.filter_apply, Set.indicator_of_mem (by simp [hk]),
    tsum_indicator_compl_zero f]

theorem pmfToMultiSeq_embeddedPMF {d : ℕ} (f : PMF (Fin d → ℕ)) (hf : f 0 < 1) :
    pmfToMultiSeq (embeddedPMF f hf) = embeddedPMFSeq (pmfToMultiSeq f) := by
  ext k; by_cases hk : k = 0
  · subst hk; simp
  · rw [pmfToMultiSeq_apply, embeddedPMF_apply_ne_zero f hf hk, embeddedPMFSeq_of_ne_zero _ hk,
      ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_sub_of_le (f.coe_le_one 0) ENNReal.one_ne_top, ENNReal.toReal_one,
      div_eq_mul_inv]; rfl

/-- Equation `\eqref{eq:f-decompose}` (`\label{rem:no-batch}`):
$f = p_0 e_0 + (1 - p_0) f^*$. -/
theorem eq_smul_add_embeddedPMFSeq {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) :
    f = (f 0) • 1 + (1 - f 0) • embeddedPMFSeq f := by
  have hq : 1 - f 0 ≠ 0 := sub_ne_zero.mpr hf.symm
  ext k; by_cases hk : k = 0 <;> simp [hk, mul_div_cancel₀ _ hq]

/-- Equation `\eqref{eq:kernel-scale}` (part 1): $e_0 - f = (1 - f(0_d))(e_0 - f^*)$. -/
theorem one_sub_eq_smul_one_sub_embeddedPMFSeq {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) :
    1 - f = (1 - f 0) • (1 - embeddedPMFSeq f) := by
  have hq : 1 - f 0 ≠ 0 := sub_ne_zero.mpr hf.symm
  ext k; by_cases hk : k = 0 <;> simp [hk, mul_div_cancel₀ _ hq]

/-- Equation `\eqref{eq:kernel-scale}` (part 2):
$(e_0 - f)^{(-1)} = \frac{1}{1 - f(0_d)} (e_0 - f^*)^{(-1)}$. -/
theorem convInv_one_sub_eq_smul_embedded {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) :
    convInv (1 - f) = (1 - f 0)⁻¹ • convInv (1 - embeddedPMFSeq f) := by
  have hq : 1 - f 0 ≠ 0 := sub_ne_zero.mpr hf.symm
  have hfstar0 : (1 - embeddedPMFSeq f) 0 ≠ 0 := by simp
  symm; refine eq_convInv_of_mul_eq_one ?_
  calc (1 - f) * ((1 - f 0)⁻¹ • convInv (1 - embeddedPMFSeq f))
      = ((1 - f 0) * (1 - f 0)⁻¹) • ((1 - embeddedPMFSeq f) * convInv (1 - embeddedPMFSeq f)) := by
          rw [one_sub_eq_smul_one_sub_embeddedPMFSeq hf, smul_mul_assoc, mul_smul_comm, smul_smul]
    _ = 1 := by rw [mul_inv_cancel₀ hq, mul_convInv hfstar0, one_smul]

/-- Equation `\eqref{eq:renewal-eq-embedded}`: $g = b + f * g \iff g = \frac{1}{q_0} b + f^* * g$.
-/
theorem isRenewalEq_iff_embedded {d : ℕ} {f b g : MultiSeq d} (hf : f 0 ≠ 1) :
    IsRenewalEq f b g ↔ IsRenewalEq (embeddedPMFSeq f) ((1 - f 0)⁻¹ • b) g := by
  have hfstar0 : embeddedPMFSeq f 0 ≠ 1 := by simp
  rw [isRenewalEq_iff_eq_convInv_mul hf, isRenewalEq_iff_eq_convInv_mul hfstar0,
    convInv_one_sub_eq_smul_embedded hf, smul_mul_assoc, mul_smul_comm]

/-- Equation `\eqref{eq:g-embedded-solution}`:
$(e_0 - f)^{(-1)} * b = \frac{1}{q_0} (e_0 - f^*)^{(-1)} * b$. -/
theorem convInv_one_sub_mul_eq_embedded {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) (b : MultiSeq d) :
    convInv (1 - f) * b = (1 - f 0)⁻¹ • (convInv (1 - embeddedPMFSeq f) * b) := by
  rw [convInv_one_sub_eq_smul_embedded hf, smul_mul_assoc]

/-- Equation `\eqref{eq:F-decompose}`: $F = p_0 s_d + q_0 F^*$. -/
theorem convConstOne_mul_eq_embedded {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) :
    convConstOne d * f =
      (f 0) • convConstOne d + (1 - f 0) • (convConstOne d * embeddedPMFSeq f) := by
  conv_lhs => rw [eq_smul_add_embeddedPMFSeq hf]
  rw [mul_add, mul_smul_comm, mul_one, mul_smul_comm]

/-- Equation `\eqref{eq:M-conversion}` (`\label{rem:no-batch}`):
$M = \frac{1}{q_0} M^* + \frac{p_0}{q_0} s_d$. -/
theorem convInv_one_sub_mul_cdf_eq_embedded {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) :
    convInv (1 - f) * (convConstOne d * f) =
      (1 - f 0)⁻¹ • (convInv (1 - embeddedPMFSeq f) * (convConstOne d * embeddedPMFSeq f)) +
        (f 0 / (1 - f 0)) • convConstOne d := by
  have hq : 1 - f 0 ≠ 0 := sub_ne_zero.mpr hf.symm
  have hfstar0 : (1 - embeddedPMFSeq f) 0 ≠ 0 := by simp
  set fstar := embeddedPMFSeq f; set Fstar := convConstOne d * fstar
  set Mstar := convInv (1 - fstar) * Fstar
  have hsol : IsRenewalEq f (convConstOne d * f)
      ((1 - f 0)⁻¹ • Mstar + (f 0 / (1 - f 0)) • convConstOne d) := by
    rw [isRenewalEq_iff]
    have hmstar : (1 - fstar) * Mstar = Fstar := by
      change (1 - fstar) * (convInv (1 - fstar) * Fstar) = Fstar
      rw [← mul_assoc, mul_convInv hfstar0, one_mul]
    have hsd : (1 - fstar) * convConstOne d = convConstOne d - Fstar := by
      rw [sub_mul, one_mul, mul_comm fstar (convConstOne d)]
    have hleft : (1 - f) * ((1 - f 0)⁻¹ • Mstar + (f 0 / (1 - f 0)) • convConstOne d) =
        convConstOne d * f := by
      calc (1 - f) * ((1 - f 0)⁻¹ • Mstar + (f 0 / (1 - f 0)) • convConstOne d)
          = ((1 - f 0) * (1 - f 0)⁻¹) • ((1 - fstar) * Mstar) +
              ((1 - f 0) * (f 0 / (1 - f 0))) • ((1 - fstar) * convConstOne d) := by
              rw [one_sub_eq_smul_one_sub_embeddedPMFSeq hf, mul_add, smul_mul_assoc,
                mul_smul_comm, smul_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = Fstar + (f 0) • (convConstOne d - Fstar) := by
              rw [mul_inv_cancel₀ hq, one_smul, mul_div_cancel₀ _ hq, hmstar, hsd]
        _ = (f 0) • convConstOne d + (1 - f 0) • Fstar := by
              rw [smul_sub, sub_smul, one_smul]; abel
        _ = convConstOne d * f := (convConstOne_mul_eq_embedded hf).symm
    calc (1 - f 0)⁻¹ • Mstar + (f 0 / (1 - f 0)) • convConstOne d
        = (1 - f) * ((1 - f 0)⁻¹ • Mstar + (f 0 / (1 - f 0)) • convConstOne d) +
            f * ((1 - f 0)⁻¹ • Mstar + (f 0 / (1 - f 0)) • convConstOne d) := by ring
      _ = convConstOne d * f +
            f * ((1 - f 0)⁻¹ • Mstar + (f 0 / (1 - f 0)) • convConstOne d) := by rw [hleft]
  exact ((isRenewalEq_iff_eq_convInv_mul hf).mp hsol).symm

private lemma sum_range_choose_add (m j : ℕ) :
    ∑ a ∈ Finset.range (m + 1), (a + j).choose j = (m + j + 1).choose (j + 1) := by
  have h1 : ∑ a ∈ Finset.range (m + 1), (a + j).choose j =
      ∑ t ∈ Finset.Icc j (m + j), t.choose j :=
    Finset.sum_bij' (fun a _ ↦ a + j) (fun t _ ↦ t - j)
      (fun a ha ↦ by rw [Finset.mem_range] at ha; simp only [Finset.mem_Icc]; omega)
      (fun t ht ↦ by simp only [Finset.mem_Icc] at ht; rw [Finset.mem_range]; omega)
      (fun _ _ ↦ by omega) (fun _ ht ↦ by simp only [Finset.mem_Icc] at ht; omega) (fun _ _ ↦ rfl)
  rw [h1, Nat.sum_Icc_choose (m + j) j]

private lemma hasSum_choose_add_mul_pow (j : ℕ) :
    ∀ {r : ℝ}, |r| < 1 →
      HasSum (fun m : ℕ ↦ ((m + j).choose j : ℝ) * r ^ m) ((1 - r)⁻¹ ^ (j + 1)) := by
  induction j with
  | zero => intro r hr; simpa using hasSum_geometric_of_abs_lt_one hr
  | succ j ih =>
    intro r hr
    have hgeom : HasSum (fun m : ℕ ↦ r ^ m) (1 - r)⁻¹ := hasSum_geometric_of_abs_lt_one hr
    have hnorm1 : Summable fun m : ℕ ↦ ‖((m + j).choose j : ℝ) * r ^ m‖ :=
      (ih (r := |r|) (by simpa using hr)).summable.congr fun m ↦ by simp
    have hnorm2 : Summable fun m : ℕ ↦ ‖r ^ m‖ :=
      (hasSum_geometric_of_abs_lt_one (r := |r|) (by simpa using hr)).summable.congr
        fun m ↦ by simp
    have hprod := hasSum_sum_range_mul_of_summable_norm hnorm1 hnorm2
    rw [(ih hr).tsum_eq, hgeom.tsum_eq, ← pow_succ] at hprod
    refine hprod.congr_fun fun m ↦ ?_
    have hp : ∀ a ∈ Finset.range (m + 1),
        (((a + j).choose j : ℝ) * r ^ a) * r ^ (m - a) = ((a + j).choose j : ℝ) * r ^ m :=
      fun a ha ↦ by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp ha))]
    rw [Finset.sum_congr rfl hp, ← Finset.sum_mul]; congr 1
    exact_mod_cast ((sum_range_choose_add m j).trans
      (congrArg (·.choose (j + 1)) (Nat.add_assoc m j 1))).symm

/-- Neumann series representation (`\label{rem:no-batch}`): for $|\alpha f(0_d)| < 1$,
$\sum_{n \ge 0} \alpha^n f^{(n)}(k) = (e_0 - \alpha f)^{(-1)}(k)$ at every $k \in \mathbb{N}^d$. -/
theorem hasSum_neumann_convInv {d : ℕ} (f : MultiSeq d) (α : ℝ) (hα : |α * f 0| < 1)
    (k : Fin d → ℕ) :
    HasSum (fun n : ℕ ↦ α ^ n * (f ^ n) k) (convInv (1 - α • f) k) := by
  let p₀ : ℝ := f 0; let g : MultiSeq d := f - p₀ • 1
  have hg0 : g 0 = 0 := by simp [g, p₀]
  have hf_eq : f = g + p₀ • 1 := by ext m; simp [g]
  have hpow : ∀ n : ℕ, (f ^ n) k = ∑ j ∈ Finset.range (l1Norm k + 1),
      if j ≤ n then (n.choose j : ℝ) * p₀ ^ (n - j) * (g ^ j) k else 0 := by
    intro n; rw [hf_eq, add_pow]
    have hsum_apply : ∀ s : Finset ℕ, ∀ h : ℕ → MultiSeq d,
        (∑ j ∈ s, h j) k = ∑ j ∈ s, (h j) k := fun s h ↦ by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]
    rw [hsum_apply]
    have hterm : ∀ j : ℕ, (g ^ j * (p₀ • (1 : MultiSeq d)) ^ (n - j) *
        (n.choose j : MultiSeq d)) k = (n.choose j : ℝ) * p₀ ^ (n - j) * (g ^ j) k := fun j ↦ by
      have hp1 : (p₀ • (1 : MultiSeq d)) ^ (n - j) = (p₀ ^ (n - j)) • (1 : MultiSeq d) := by
        rw [smul_pow, one_pow]
      have hnat : (n.choose j : MultiSeq d) = (n.choose j : ℝ) • (1 : MultiSeq d) := by
        rw [Algebra.smul_def, map_natCast, mul_one]
      rw [hp1, hnat, mul_smul_comm, mul_one, mul_smul_comm, mul_one, smul_smul, smul_apply]
    simp_rw [hterm, ← Finset.sum_filter (p := fun j ↦ j ≤ n)]
    have hsub1 : (Finset.range (l1Norm k + 1)).filter (fun j ↦ j ≤ n) ⊆ Finset.range (n + 1) :=
      fun j hj ↦ by rw [Finset.mem_filter, Finset.mem_range] at hj; rw [Finset.mem_range]; omega
    refine (Finset.sum_subset hsub1 fun j hj hnot ↦ ?_).symm
    rw [Finset.mem_range] at hj; rw [Finset.mem_filter, Finset.mem_range, not_and] at hnot
    have hgt : l1Norm k < j := by
      by_contra hle; exact hnot (Nat.lt_succ_of_le (not_lt.mp hle)) (Nat.lt_succ_iff.mp hj)
    rw [pow_eq_zero_of_sum_lt hg0 hgt, mul_zero]
  have hterm_n : ∀ n : ℕ, α ^ n * (f ^ n) k = ∑ j ∈ Finset.range (l1Norm k + 1),
      (if j ≤ n then (n.choose j : ℝ) * (α * p₀) ^ (n - j) else 0) * (α ^ j * (g ^ j) k) := by
    intro n; rw [hpow n, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hjn
    · rw [show α ^ n = α ^ (n - j) * α ^ j from by rw [← pow_add, Nat.sub_add_cancel hjn],
        mul_pow]; ring
    · simp
  have hj_hasSum : ∀ j : ℕ,
      HasSum (fun n : ℕ ↦ (if j ≤ n then (n.choose j : ℝ) * (α * p₀) ^ (n - j) else 0) *
        (α ^ j * (g ^ j) k)) ((1 - α * p₀)⁻¹ ^ (j + 1) * (α ^ j * (g ^ j) k)) := fun j ↦ by
    have hshift : HasSum (fun n : ℕ ↦ if j ≤ n then (n.choose j : ℝ) * (α * p₀) ^ (n - j) else 0)
        ((1 - α * p₀)⁻¹ ^ (j + 1)) := by
      rw [← hasSum_nat_add_iff' j]
      have hz : ∑ i ∈ Finset.range j,
          (if j ≤ i then (i.choose j : ℝ) * (α * p₀) ^ (i - j) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [not_le.mpr (Finset.mem_range.mp hi)]
      rw [hz, sub_zero]
      have hfun : (fun n : ℕ ↦
          if j ≤ n + j then ((n + j).choose j : ℝ) * (α * p₀) ^ (n + j - j) else 0) =
          fun n : ℕ ↦ ((n + j).choose j : ℝ) * (α * p₀) ^ n := by ext n; simp
      rw [hfun]; exact hasSum_choose_add_mul_pow j hα
    exact hshift.mul_right (α ^ j * (g ^ j) k)
  have hsum_all := hasSum_sum fun j (_ : j ∈ Finset.range (l1Norm k + 1)) ↦ hj_hasSum j
  simp_rw [← hterm_n] at hsum_all
  have hr : 1 - α * p₀ ≠ 0 := by
    intro h0; have h1 : |α * f 0| = 1 := by simp [p₀, sub_eq_zero.mp h0 |>.symm]
    linarith
  have h10 : (1 - α • f) 0 = 1 - α * p₀ := by simp [p₀]
  have hnorm_eq : 1 - normalize (1 - α • f) = ((1 - α * p₀)⁻¹ * α) • g := by
    ext m; by_cases hm : m = 0
    · subst hm; have h10' : (convUnit d - α • f) 0 ≠ 0 := by simpa [one_eq_convUnit, p₀] using hr
      rw [sub_apply, one_eq_convUnit, convUnit_zero, normalize_zero h10', sub_self, smul_apply,
        hg0, mul_zero]
    · simp only [sub_apply, one_eq_convUnit, convUnit_apply, ite_eq_right hm, normalize_apply,
        smul_apply, g, p₀, zero_sub, ite_true]; field_simp [hr]; ring
  have hconv : convInv (1 - α • f) k =
      ∑ j ∈ Finset.range (l1Norm k + 1), (1 - α * p₀)⁻¹ ^ (j + 1) * (α ^ j * (g ^ j) k) := by
    rw [convInv_apply, h10, hnorm_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsm : ((((1 - α * p₀)⁻¹ * α) • g) ^ j) k = ((1 - α * p₀)⁻¹ * α) ^ j * (g ^ j) k := by
      rw [smul_pow, smul_apply]
    rw [hsm, mul_pow, pow_succ']; ring
  exact hconv ▸ hsum_all

/-- Specialization $\alpha = 1$ of the Neumann series (`\label{rem:no-batch}`):
for $|f(0_d)| < 1$, $\sum_{n \ge 0} f^{(n)}(k) = (e_0 - f)^{(-1)}(k)$. -/
theorem hasSum_pow_convInv_one_sub {d : ℕ} (f : MultiSeq d) (hf : |f 0| < 1) (k : Fin d → ℕ) :
    HasSum (fun n : ℕ ↦ (f ^ n) k) (convInv (1 - f) k) := by
  simpa using hasSum_neumann_convInv f 1 (by simpa using hf) k

end EmbeddedChainAndNeumann

section FormalPowerSeries

/-- Remark `\label{rem:pgf-renewal}` (`\eqref{eq:pgf-renewal-identity}`):
the renewal equation $g = b + f * g$ is equivalent to $P_g = P_b + P_f P_g$ in
$\mathbb{R}[[x_1,\dots,x_d]]$. -/
theorem isRenewalEq_iff_toMvPowerSeriesEquiv {d : ℕ} (f b g : MultiSeq d) :
    IsRenewalEq f b g ↔
      toMvPowerSeriesEquiv d g =
        toMvPowerSeriesEquiv d b + toMvPowerSeriesEquiv d f * toMvPowerSeriesEquiv d g := by
  rw [isRenewalEq_iff]
  refine ⟨fun h ↦ by conv_lhs => rw [h]; simp [map_add, map_mul], fun h ↦ ?_⟩
  apply (toMvPowerSeriesEquiv d).injective; simpa [map_add, map_mul] using h

@[simp] theorem constantCoeff_one_sub_toMvPowerSeriesEquiv {d : ℕ} (f : MultiSeq d) :
    MvPowerSeries.constantCoeff (1 - toMvPowerSeriesEquiv d f) = 1 - f 0 := by
  rw [map_sub, map_one, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have h0 : (0 : Fin d →₀ ℕ) = piEquivFinsupp d 0 := (piEquivFinsupp d).map_zero.symm
  rw [h0, toMvPowerSeriesEquiv_apply_coeff]

/-- Remark `\label{rem:pgf-renewal}`: $1 - P_f$ is a unit in $\mathbb{R}[[x_1,\dots,x_d]]$ iff
$f(0_d) \neq 1$. -/
theorem isUnit_one_sub_toMvPowerSeriesEquiv_iff {d : ℕ} (f : MultiSeq d) :
    IsUnit (1 - toMvPowerSeriesEquiv d f) ↔ f 0 ≠ 1 := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, constantCoeff_one_sub_toMvPowerSeriesEquiv,
    isUnit_iff_ne_zero, sub_ne_zero]
  exact ne_comm

theorem isUnit_one_sub_toMvPowerSeriesEquiv_of_lt_one {d : ℕ} {f : MultiSeq d} (hf : f 0 < 1) :
    IsUnit (1 - toMvPowerSeriesEquiv d f) := (isUnit_one_sub_toMvPowerSeriesEquiv_iff f).mpr hf.ne

/-- Remark `\label{rem:pgf-renewal}`: $\Phi((e_0 - f)^{(-1)}) = (1 - P_f)^{-1}$ in
$\mathbb{R}[[x_1,\dots,x_d]]$. -/
theorem toMvPowerSeriesEquiv_convInv_one_sub {d : ℕ} {f : MultiSeq d} (hf : f 0 ≠ 1) :
    toMvPowerSeriesEquiv d (convInv (1 - f)) = (1 - toMvPowerSeriesEquiv d f)⁻¹ := by
  have hconst : MvPowerSeries.constantCoeff (1 - toMvPowerSeriesEquiv d f) ≠ 0 := by
    rw [constantCoeff_one_sub_toMvPowerSeriesEquiv]; exact sub_ne_zero.mpr hf.symm
  rw [MvPowerSeries.eq_inv_iff_mul_eq_one hconst]
  have h0 : (1 - f) 0 ≠ 0 := by simp [sub_ne_zero.mpr hf.symm]
  calc toMvPowerSeriesEquiv d (convInv (1 - f)) * (1 - toMvPowerSeriesEquiv d f)
      = toMvPowerSeriesEquiv d (convInv (1 - f) * (1 - f)) := by rw [map_mul, map_sub, map_one]
    _ = 1 := by rw [convInv_mul h0, map_one]

/-- Remark `\label{rem:pgf-renewal}` (`\eqref{eq:pgf-renewal-solution}`):
$g = b + f * g \iff P_g = (1 - P_f)^{-1} P_b$ in $\mathbb{R}[[x_1,\dots,x_d]]$. -/
theorem isRenewalEq_iff_toMvPowerSeriesEquiv_inv_mul {d : ℕ} {f b g : MultiSeq d}
    (hf : f 0 ≠ 1) :
    IsRenewalEq f b g ↔
      toMvPowerSeriesEquiv d g = (1 - toMvPowerSeriesEquiv d f)⁻¹ * toMvPowerSeriesEquiv d b := by
  rw [isRenewalEq_iff_eq_convInv_mul hf, ← toMvPowerSeriesEquiv_convInv_one_sub hf, ← map_mul]
  exact (toMvPowerSeriesEquiv d).apply_eq_iff_eq.symm

end FormalPowerSeries

section CanonicalRealization

/-- Canonical infinite-product probability space realizing an i.i.d.\ sequence with increment
law `f : PMF (Fin d → ℕ)`. -/
noncomputable def canonicalRenewalMeasure {d : ℕ} (f : PMF (Fin d → ℕ)) :
    Measure (ℕ → Fin d → ℕ) :=
  Measure.infinitePi fun _ ↦ f.toMeasure

/-- Definitional formula for `canonicalRenewalMeasure`. -/
theorem canonicalRenewalMeasure_def {d : ℕ} (f : PMF (Fin d → ℕ)) :
    canonicalRenewalMeasure f = Measure.infinitePi fun _ ↦ f.toMeasure := (rfl)

instance instIsProbabilityMeasureCanonicalRenewalMeasure {d : ℕ} (f : PMF (Fin d → ℕ)) :
    IsProbabilityMeasure (canonicalRenewalMeasure f) := by
  rw [canonicalRenewalMeasure_def]; infer_instance

@[simp] theorem canonicalRenewalMeasure_map_eval {d : ℕ} (f : PMF (Fin d → ℕ)) (n : ℕ) :
    (canonicalRenewalMeasure f).map (fun ω ↦ ω n) = f.toMeasure := by
  rw [canonicalRenewalMeasure_def, Measure.infinitePi_map_eval]

theorem iIndepFun_canonicalRenewal {d : ℕ} (f : PMF (Fin d → ℕ)) :
    iIndepFun (fun n (ω : ℕ → Fin d → ℕ) ↦ ω n) (canonicalRenewalMeasure f) := by
  rw [canonicalRenewalMeasure_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _

theorem identDistrib_canonicalRenewal {d : ℕ} (f : PMF (Fin d → ℕ)) (n : ℕ) :
    IdentDistrib (fun ω : ℕ → Fin d → ℕ ↦ ω n) (fun ω ↦ ω 0)
      (canonicalRenewalMeasure f) (canonicalRenewalMeasure f) := by
  rw [canonicalRenewalMeasure_def]; exact Measure.identDistrib_eval_infinitePi f.toMeasure n 0

theorem pmfSeq_canonicalRenewal {d : ℕ} (f : PMF (Fin d → ℕ)) :
    pmfSeq (canonicalRenewalMeasure f) (fun ω : ℕ → Fin d → ℕ ↦ ω 0) = pmfToMultiSeq f :=
  pmfSeq_eq_pmfToMultiSeq (measurable_pi_apply 0).aemeasurable
    (canonicalRenewalMeasure_map_eval f 0)

theorem cdfSeq_canonicalRenewal {d : ℕ} (f : PMF (Fin d → ℕ)) :
    cdfSeq (canonicalRenewalMeasure f) (fun ω : ℕ → Fin d → ℕ ↦ ω 0) = pmfCDF f :=
  cdfSeq_eq_pmfCDF_of_map (measurable_pi_apply 0).aemeasurable
    (canonicalRenewalMeasure_map_eval f 0)

/-- Two i.i.d.\ multi-time renewal chains with the same increment pmf have identical renewal
functions. -/
theorem renewalFunc_eq_of_eq_pmfSeq {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂} {d : ℕ}
    {X₁ : ℕ → Ω₁ → Fin d → ℕ} {X₂ : ℕ → Ω₂ → Fin d → ℕ}
    (hindep₁ : iIndepFun X₁ P₁) (hid₁ : ∀ n, IdentDistrib (X₁ n) (X₁ 0) P₁ P₁)
    (hz₁ : P₁ {ω | X₁ 0 ω = 0} < 1)
    (hindep₂ : iIndepFun X₂ P₂) (hid₂ : ∀ n, IdentDistrib (X₂ n) (X₂ 0) P₂ P₂)
    (hz₂ : P₂ {ω | X₂ 0 ω = 0} < 1)
    (heq : pmfSeq P₁ (X₁ 0) = pmfSeq P₂ (X₂ 0)) :
    renewalFunc P₁ X₁ = renewalFunc P₂ X₂ := by
  have := hindep₁.isProbabilityMeasure; have := hindep₂.isProbabilityMeasure
  have hcdf : cdfSeq P₁ (X₁ 0) = cdfSeq P₂ (X₂ 0) := by
    rw [cdfSeq_eq_convConstOne_mul_pmfSeq (hid₁ 0).aemeasurable_fst,
      cdfSeq_eq_convConstOne_mul_pmfSeq (hid₂ 0).aemeasurable_fst, heq]
  rw [renewalFunc_eq_convInv_mul_cdfSeq hindep₁ hid₁ hz₁,
    renewalFunc_eq_convInv_mul_cdfSeq hindep₂ hid₂ hz₂, heq, hcdf]

/-- Canonical product-measure version of the embedded renewal-function conversion
(`\eqref{eq:M-conversion}`, `\label{rem:no-batch}`). -/
theorem renewalFunc_canonical_eq_embedded {d : ℕ} (f : PMF (Fin d → ℕ)) (hf : f 0 < 1) :
    renewalFunc (canonicalRenewalMeasure f) (fun n ω ↦ ω n) =
      (1 - (f 0).toReal)⁻¹ •
          renewalFunc (canonicalRenewalMeasure (embeddedPMF f hf)) (fun n ω ↦ ω n) +
        ((f 0).toReal / (1 - (f 0).toReal)) • convConstOne d := by
  have hmap0 : ∀ g : PMF (Fin d → ℕ),
      canonicalRenewalMeasure g {ω : ℕ → Fin d → ℕ | ω 0 = 0} = g 0 := fun g ↦ by
    change canonicalRenewalMeasure g ((fun ω : ℕ → Fin d → ℕ ↦ ω 0) ⁻¹' {0}) = g 0
    rw [← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton 0),
      canonicalRenewalMeasure_map_eval,
      PMF.toMeasure_apply_singleton g 0 (measurableSet_singleton 0)]
  have hz : canonicalRenewalMeasure f {ω : ℕ → Fin d → ℕ | ω 0 = 0} < 1 := by rwa [hmap0]
  have hz_emb : canonicalRenewalMeasure (embeddedPMF f hf) {ω : ℕ → Fin d → ℕ | ω 0 = 0} < 1 := by
    rw [hmap0, embeddedPMF_apply_zero]; exact zero_lt_one
  have hM := renewalFunc_eq_convInv_mul_cdfSeq
    (iIndepFun_canonicalRenewal f) (identDistrib_canonicalRenewal f) hz
  have hM_emb := renewalFunc_eq_convInv_mul_cdfSeq
    (iIndepFun_canonicalRenewal (embeddedPMF f hf))
    (identDistrib_canonicalRenewal (embeddedPMF f hf)) hz_emb
  have hcdf_eq : cdfSeq (canonicalRenewalMeasure f) (fun ω ↦ ω 0) =
      convConstOne d * pmfToMultiSeq f := by rw [cdfSeq_canonicalRenewal, pmfCDF_def]
  have hcdf_emb : cdfSeq (canonicalRenewalMeasure (embeddedPMF f hf)) (fun ω ↦ ω 0) =
      convConstOne d * embeddedPMFSeq (pmfToMultiSeq f) := by
    rw [cdfSeq_canonicalRenewal, pmfCDF_def, pmfToMultiSeq_embeddedPMF]
  rw [hM, pmfSeq_canonicalRenewal, hcdf_eq, hM_emb, pmfSeq_canonicalRenewal,
    pmfToMultiSeq_embeddedPMF, hcdf_emb]
  have hf0 : pmfToMultiSeq f 0 ≠ 1 := ((pmfToMultiSeq_zero_lt_one_iff f).mpr hf).ne
  simpa only [pmfToMultiSeq_apply] using convInv_one_sub_mul_cdf_eq_embedded hf0

end CanonicalRealization

end Papers.arxiv_2606_31455
