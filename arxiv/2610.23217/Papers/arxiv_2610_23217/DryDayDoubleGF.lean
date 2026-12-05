module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satya N. Majumdar, Sanjib Sabhapandit,
   Gregory Schehr, "Emergence of Correlations Between Records and Maximum in Random Time
   Series", arXiv:2610.23217 (v1), https://arxiv.org/abs/2610.23217. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23217.Defs
public import Papers.arxiv_2610_23217.DryDayModel
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProductMeasure
import TauCeti.Analysis.Analytic.Binomial
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.RingTheory.Binomial

/-!
# Dry-Day Cumulative Double Generating Function

This module formalizes the wet-day count conditional decomposition (`\label{Binomial}`,
`\label{PqKM}`), the cumulative double generating function of `(K_n, M_n)` (`\label{def_GF3}`),
its `M`-derivative, and the connected double generating functions for the joint CDF and JPDF
from Majumdar, Sabhapandit, and Schehr (`arXiv:2610.23217v1`).

## Main declarations

- `Papers.«arxiv-2610.23217».hasDerivAt_doubleGF`: `M`-derivative of
  `(1 - q v)^{u - 1} / (1 - v g(M))^u` (`\label{def_GF3}`).
- `Papers.«arxiv-2610.23217».integral_comp_wetRecordCount_prefixMax`: binomial mixture
  decomposition of `𝔼[φ(K_n, M_n)]` over the wet-day count `n_W` (`\label{Binomial}`,
  `\label{PqKM}`).
- `Papers.«arxiv-2610.23217».hasSum_doubleGF_wetRecordCount_prefixMax`: double generating
  function `∑_{n=0}^∞ v^n 𝔼[u^{K_n} 1_{M_n ≤ M}] = (1 - q v)^{u - 1} / (1 - v g(M))^u`
  (`\label{def_GF3}`).
- `Papers.«arxiv-2610.23217».hasSum_marginal_wetRecordCount_gf`: marginal double generating
  function `∑_{n=0}^∞ v^n 𝔼[u^{K_n}] = (1 - q v)^{u - 1} / (1 - v)^u`.
- `Papers.«arxiv-2610.23217».hasSum_productDoubleGF_wetRecordCount_prefixMax`: product double
  generating function `∑_{n=0}^∞ v^n 𝔼[u^{K_n}] P(M_n ≤ M)`.
- `Papers.«arxiv-2610.23217».hasSum_connectedDoubleGF_wetRecordCount_prefixMax`: connected
  cumulative double generating function
  `∑_{n=0}^∞ v^n (𝔼[u^{K_n} 1_{M_n ≤ M}] - 𝔼[u^{K_n}] P(M_n ≤ M))`.
- `Papers.«arxiv-2610.23217».hasDerivAt_connectedDoubleGF`: `M`-derivative of the connected
  cumulative double generating function.
- `Papers.«arxiv-2610.23217».hasSum_connectedJpdfDoubleGF`: connected JPDF double generating
  function `∑_{n=0}^∞ v^n ∂_M (𝔼[u^{K_n} 1_{M_n ≤ M}] - 𝔼[u^{K_n}] P(M_n ≤ M))`.

## Source correspondence

- `Draft_prl_sub.tex`, Main Text (`\label{Binomial}`, `\label{PqKM}`, `\label{def_GF3}`,
  lines 137–156).
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2610_23217

/-! ### 1. Derivative of the Double Generating Function -/

/-- `M`-derivative of the cumulative double generating function
`(1 - q v)^{u - 1} / (1 - v g(M))^u` (`Draft_prl_sub.tex`, `\label{def_GF3}`). -/
theorem hasDerivAt_doubleGF
    {q u v M : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt (wetCdf f) (f M) M)
    (hpos : 0 < 1 - v * mixedCdf q f M) :
    HasDerivAt
      (fun M ↦ (1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ u)
      (u * v * (1 - q) * f M * (1 - q * v) ^ (u - 1) /
        (1 - v * mixedCdf q f M) ^ (u + 1)) M := by
  let h : ℝ → ℝ := fun x ↦ 1 - v * mixedCdf q f x
  have hmixed : HasDerivAt (mixedCdf q f) ((1 - q) * f M) M := by
    have heq : mixedCdf q f = fun x ↦ q + (1 - q) * wetCdf f x := by
      ext x; rw [mixedCdf_def]
    rw [heq]
    exact (hf.const_mul (1 - q)).const_add q
  have hh : HasDerivAt h (-v * ((1 - q) * f M)) M := by
    have heq : h = fun x ↦ 1 - v * mixedCdf q f x := rfl
    rw [heq]
    simpa [neg_mul] using (hmixed.const_mul v).const_sub (1 : ℝ)
  have hne : h M ≠ 0 := ne_of_gt hpos
  have hrpow : HasDerivAt (fun x ↦ h x ^ u) (-v * ((1 - q) * f M) * u * h M ^ (u - 1)) M :=
    hh.rpow_const (Or.inl hne)
  have hpow_ne : h M ^ u ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos u)
  have hinv := hrpow.inv hpow_ne
  have hquot := hinv.const_mul ((1 - q * v) ^ (u - 1))
  have hfn :
      (fun y ↦ (1 - q * v) ^ (u - 1) * (fun x ↦ h x ^ u)⁻¹ y) =
      fun y ↦ (1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f y) ^ u := by
    ext y; simp [h, div_eq_mul_inv]
  rw [hfn] at hquot
  refine hquot.congr_deriv ?_
  have hu1 : h M ^ (u + 1) = h M ^ u * h M := by
    rw [Real.rpow_add hpos, Real.rpow_one]
  have hu0 : h M ^ u = h M ^ (u - 1) * h M := by
    have heq : u = (u - 1) + 1 := by ring
    conv_lhs => rw [heq]
    rw [Real.rpow_add hpos, Real.rpow_one]
  have hbase_ne : h M ^ (u - 1) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hpos (u - 1))
  change (1 - q * v) ^ (u - 1) *
      (-(-v * ((1 - q) * f M) * u * h M ^ (u - 1)) / (h M ^ u) ^ 2) =
    u * v * (1 - q) * f M * (1 - q * v) ^ (u - 1) / h M ^ (u + 1)
  rw [hu1, hu0]
  field_simp [hne, hbase_ne]

/-! ### 2. Conditional Decomposition over the Wet-Day Count -/

private lemma measurable_prefixMax_of {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ prefixMax (fun j ↦ X j ω) n) := by
  by_cases hn : 0 < n
  · have heq : (fun ω ↦ prefixMax (fun j ↦ X j ω) n) =
        (Finset.range n).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hn)) X := by
      ext ω; rw [prefixMax_of_pos _ hn]; simp
    rw [heq]
    exact Finset.measurable_sup' _ fun j _ ↦ hmeas j
  · have heq : (fun ω ↦ prefixMax (fun j ↦ X j ω) n) = fun _ ↦ 0 := by
      ext ω; rw [prefixMax_def, dite_eq_right hn]
    rw [heq]
    exact measurable_const

private lemma measurable_wetRecordCount_of {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ wetRecordCount (fun j ↦ X j ω) n) := by
  classical
  simp only [wetRecordCount_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hset : MeasurableSet {ω | IsWetRecord (fun r ↦ X r ω) j} := by
    have heq : {ω | IsWetRecord (fun r ↦ X r ω) j} =
        {ω | 0 < X j ω} ∩ ⋂ r : {r : ℕ // r < j}, {ω | X r.1 ω < X j ω} := by
      ext ω; simp [isWetRecord_iff, ProbabilityTheory.isStrictRecord_iff]
    rw [heq]
    exact (measurableSet_lt measurable_const (hmeas j)).inter
      (MeasurableSet.iInter fun r ↦ measurableSet_lt (hmeas r.1) (hmeas j))
  have hite : (fun ω ↦ wetRecordIndicator (fun r ↦ X r ω) j) =
      fun ω ↦ if IsWetRecord (fun r ↦ X r ω) j then 1 else 0 := by
    ext ω; rw [wetRecordIndicator_def]
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_recordCount_of {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ recordCount (fun j ↦ X j ω) n) := by
  classical
  simp only [recordCount_def]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hset : MeasurableSet {ω | ProbabilityTheory.IsStrictRecord (fun r ↦ X r ω) j} := by
    have heq : {ω | ProbabilityTheory.IsStrictRecord (fun r ↦ X r ω) j} =
        ⋂ r : {r : ℕ // r < j}, {ω | X r.1 ω < X j ω} := by
      ext ω; simp [ProbabilityTheory.isStrictRecord_iff]
    rw [heq]
    exact MeasurableSet.iInter fun r ↦ measurableSet_lt (hmeas r.1) (hmeas j)
  have hite : (fun ω ↦ ProbabilityTheory.recordIndicator (fun r ↦ X r ω) j) =
      fun ω ↦ if ProbabilityTheory.IsStrictRecord (fun r ↦ X r ω) j then 1 else 0 := by
    ext ω; rw [ProbabilityTheory.recordIndicator_def]
  rw [hite]
  exact Measurable.ite hset measurable_const measurable_const

private lemma measurable_wetDayCount_of {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ j, Measurable (X j)) (n : ℕ) :
    Measurable (fun ω ↦ wetDayCount (fun j ↦ X j ω) n) := by
  classical
  have heq : (fun ω ↦ wetDayCount (fun j ↦ X j ω) n) =
      fun ω ↦ ∑ j ∈ Finset.range n, if 0 < X j ω then 1 else 0 := by
    ext ω
    rw [wetDayCount_def, Finset.card_filter]
  rw [heq]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  exact Measurable.ite
    (measurableSet_lt measurable_const (hmeas j)) measurable_const measurable_const

/-- **Conditional expectation decomposition over `wetDayCount` (`\label{Binomial}`,
`\label{PqKM}`):** for `0 < q < 1`, i.i.d. observations `X` with law `dryDayMixture q μf`, and
any integrable observable `φ(K_n, M_n)`, `𝔼[φ(K_n, M_n)]` decomposes binomially over
`n_W ∈ {0, ..., n}`, with `n_W = 0` contributing `q^n φ(0, 0)`. -/
theorem integral_comp_wetRecordCount_prefixMax
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) (n : ℕ)
    {φ : ℕ × ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_int : Integrable (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n,
      prefixMax (fun j ↦ X j ω) n)) P) :
    ∫ ω, φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n) ∂P =
      q ^ n * φ (0, 0) +
        ∑ m ∈ Finset.Icc 1 n,
          (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) *
            ∫ ω, φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)
              ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) := by
  let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
  have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
  have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
    ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
  let g : Ω → ℝ := fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)
  let g' : Ω → ℝ := fun ω ↦
    φ (wetRecordCount (fun j ↦ X' j ω) n, prefixMax (fun j ↦ X' j ω) n)
  have hg'_meas : Measurable g' :=
    hφ_meas.comp ((measurable_wetRecordCount_of hX'meas n).prodMk
      (measurable_prefixMax_of hX'meas n))
  have hg_ae : g =ᵐ[P] g' := by
    filter_upwards [hae] with ω hω
    simp [g, g', hω]
  have hg'_int : Integrable g' P := hφ_int.congr hg_ae
  let E (m : ℕ) : Set Ω := {ω | wetDayCount (fun j ↦ X j ω) n = m}
  let E' (m : ℕ) : Set Ω := {ω | wetDayCount (fun j ↦ X' j ω) n = m}
  have hE'_meas (m : ℕ) : MeasurableSet (E' m) :=
    (measurable_wetDayCount_of hX'meas n) (measurableSet_singleton m)
  have hE_ae (m : ℕ) : E m =ᵐ[P] E' m := by
    filter_upwards [hae] with ω hω
    simp [E, E', hω]
  have huniv : (Set.univ : Set Ω) = ⋃ m ∈ Finset.range (n + 1), E' m := by
    ext ω
    simp only [Set.mem_univ, Set.mem_iUnion, Finset.mem_range, E', Set.mem_ofPred_eq,
      exists_prop, true_iff]
    exact ⟨wetDayCount (fun j ↦ X' j ω) n,
      Nat.lt_succ_of_le (wetDayCount_le (fun j ↦ X' j ω) n), rfl⟩
  have hdisj : (Finset.range (n + 1) : Set ℕ).PairwiseDisjoint E' := by
    intro m₁ _ m₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.symm.trans h2)
  rw [integral_congr_ae hg_ae, ← setIntegral_univ, huniv,
    MeasureTheory.integral_biUnion_finset (Finset.range (n + 1)) (fun m _ ↦ hE'_meas m) hdisj
      (fun m _ ↦ hg'_int.integrableOn),
    Finset.sum_range_succ']
  have h0 : ∫ ω in E' 0, g' ω ∂P = q ^ n * φ (0, 0) := by
    have hae0 : ∀ᵐ ω ∂P, ω ∈ E' 0 → g' ω = φ (0, 0) := by
      have hzero := ae_wetRecordCount_and_prefixMax_eq_zero_of_wetDayCount_eq_zero
        hμf0 hid hmap n
      filter_upwards [hae, hzero] with ω hω h0' hmem
      have hmem0 : wetDayCount (fun j ↦ X j ω) n = 0 := by
        simpa [E', hω] using hmem
      obtain ⟨hk, hm⟩ := h0' hmem0
      simp [g', ← hω, hk, hm]
    rw [setIntegral_congr_ae (hE'_meas 0) hae0, setIntegral_const, smul_eq_mul,
      measureReal_congr (hE_ae 0).symm,
      probReal_wetDayCount_eq (le_of_lt hq0) (le_of_lt hq1) hμf0 hind hid hmap n 0]
    simp
  have hsucc :
      ∑ k ∈ Finset.range n, ∫ ω in E' (k + 1), g' ω ∂P =
      ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) *
          ∫ ω, g ω ∂(P[| E m]) := by
    refine Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k, Nat.succ_le_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun m hm ↦ by
        have hm' := Finset.mem_Icc.mp hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩)
      (fun k hk ↦ ?_)
    have hklt : k < n := Finset.mem_range.mp hk
    let m := k + 1
    have hE_eq : ∫ ω in E' m, g' ω ∂P = ∫ ω in E m, g ω ∂P := by
      rw [setIntegral_congr_ae (hE'_meas m) (hg_ae.symm.mono fun _ h _ ↦ h),
        setIntegral_congr_set (hE_ae m).symm]
    have hPE_real : P.real (E m) = (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) :=
      probReal_wetDayCount_eq (le_of_lt hq0) (le_of_lt hq1) hμf0 hind hid hmap n m
    have hmn : m ≤ n := by omega
    have hPE_pos : 0 < P.real (E m) := by
      rw [hPE_real]
      have hc : (0 : ℝ) < (Nat.choose n m : ℝ) := by exact_mod_cast Nat.choose_pos hmn
      have h1q : 0 < 1 - q := sub_pos.mpr hq1
      positivity
    have hcond_int :
        ∫ ω, g ω ∂(P[| E m]) = (P (E m)).toReal⁻¹ * ∫ ω in E m, g ω ∂P := by
      rw [ProbabilityTheory.cond, integral_smul_measure]
      simp [ENNReal.toReal_inv]
    rw [hE_eq, hcond_int, ← hPE_real, measureReal_def]
    field_simp [ne_of_gt (by rwa [measureReal_def] at hPE_pos : 0 < (P (E m)).toReal)]
  rw [h0, hsucc, add_comm]

/-! ### 3. Double Generating Function of `(K_n, M_n)` -/

private lemma prod_range_one_add_sub_div (m : ℕ) (u : ℝ) :
    ∏ j ∈ Finset.range m, (1 + (u - 1) / ((j : ℝ) + 1)) = Ring.multichoose u m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hmul : ((k + 1 : ℕ) : ℝ) * Ring.multichoose u (k + 1) =
        Ring.multichoose u k * (u + (k : ℝ)) := by
      simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
        TauCeti.Ring.add_one_nsmul_multichoose_add_one u k
    have halg : 1 + (u - 1) / ((k : ℝ) + 1) = (u + (k : ℝ)) / ((k : ℝ) + 1) := by
      field_simp [hk1]
      ring
    rw [halg, ← mul_div_assoc, ← hmul]
    push_cast
    field_simp [hk1]

private lemma natCast_choose_add_eq_multichoose (m r : ℕ) :
    (Nat.choose (m + r) m : ℝ) = Ring.multichoose ((m : ℝ) + 1) r := by
  induction m generalizing r with
  | zero => simp [Ring.multichoose_one]
  | succ k ih =>
    induction r with
    | zero => simp
    | succ s ihr =>
      have hk1 : ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 1 + 1 := by push_cast; ring
      have ihr' : (Nat.choose (k + 1 + s) (k + 1) : ℝ) =
          Ring.multichoose ((k : ℝ) + 1 + 1) s := by
        simpa [Nat.cast_add, Nat.cast_one] using ihr
      rw [hk1, Ring.multichoose_succ_succ, ← ih (s + 1), ← ihr']
      have hnat : Nat.choose (k + 1 + (s + 1)) (k + 1) =
          Nat.choose (k + (s + 1)) k + Nat.choose (k + 1 + s) (k + 1) := by
        rw [show k + 1 + (s + 1) = (k + 1 + s) + 1 by omega,
          show k + (s + 1) = k + 1 + s by omega, Nat.choose_succ_succ]
      exact_mod_cast hnat

private lemma abs_multichoose_le_multichoose_abs (u : ℝ) (m : ℕ) :
    |Ring.multichoose u m| ≤ Ring.multichoose |u| m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : Ring.multichoose u (k + 1) =
        Ring.multichoose u k * (u + (k : ℝ)) / ((k : ℝ) + 1) := by
      have hmul : ((k : ℝ) + 1) * Ring.multichoose u (k + 1) =
          Ring.multichoose u k * (u + (k : ℝ)) := by
        simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          TauCeti.Ring.add_one_nsmul_multichoose_add_one u k
      rw [eq_div_iff (ne_of_gt hk1), mul_comm, hmul]
    have h2 : Ring.multichoose |u| (k + 1) =
        Ring.multichoose |u| k * (|u| + (k : ℝ)) / ((k : ℝ) + 1) := by
      have hmul : ((k : ℝ) + 1) * Ring.multichoose |u| (k + 1) =
          Ring.multichoose |u| k * (|u| + (k : ℝ)) := by
        simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
          TauCeti.Ring.add_one_nsmul_multichoose_add_one |u| k
      rw [eq_div_iff (ne_of_gt hk1), mul_comm, hmul]
    rw [h1, h2, abs_div, abs_mul, abs_of_pos hk1]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hk1)
    have htri : |u + (k : ℝ)| ≤ |u| + (k : ℝ) := by
      calc |u + (k : ℝ)| ≤ |u| + |(k : ℝ)| := abs_add_le u (k : ℝ)
        _ = |u| + (k : ℝ) := by congr 1; exact abs_of_nonneg (Nat.cast_nonneg k)
    exact mul_le_mul ih htri (abs_nonneg _)
      (le_trans (abs_nonneg (Ring.multichoose u k)) ih)

private lemma hasSum_choose_mul_pow_row {a b c : ℝ} (ha : |a| < 1) (m : ℕ) :
    HasSum (fun r : ℕ ↦ (Nat.choose (m + r) m : ℝ) * a ^ r * (b * c ^ m))
      ((b * (c / (1 - a)) ^ m) * (1 - a)⁻¹) := by
  have h1a_pos : 0 < 1 - a := sub_pos.mpr (abs_lt.mp ha).2
  have hbin := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (m : ℝ) + 1) ha
  have hpow : 1 / (1 - a) ^ ((m : ℝ) + 1) = (1 - a) ^ (-((m : ℝ) + 1)) := by
    rw [one_div, Real.rpow_neg (le_of_lt h1a_pos)]
  have heq : (fun r : ℕ ↦ (Nat.choose (m + r) m : ℝ) * a ^ r) =
      fun r : ℕ ↦ Ring.multichoose ((m : ℝ) + 1) r * a ^ r := by
    funext r; rw [natCast_choose_add_eq_multichoose]
  have hbin' : HasSum (fun r : ℕ ↦ (Nat.choose (m + r) m : ℝ) * a ^ r)
      ((1 - a) ^ (-((m : ℝ) + 1))) := by
    rw [heq, ← hpow]
    exact hbin
  have hmul := hbin'.mul_right (b * c ^ m)
  have hrhs : (1 - a) ^ (-((m : ℝ) + 1)) * (b * c ^ m) =
      (b * (c / (1 - a)) ^ m) * (1 - a)⁻¹ := by
    have hr : (1 - a) ^ (-((m : ℝ) + 1)) = ((1 - a)⁻¹) ^ m * (1 - a)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt h1a_pos), Real.rpow_add h1a_pos, Real.rpow_natCast,
        Real.rpow_one, mul_inv, inv_pow]
    rw [hr, div_pow, inv_pow]
    ring
  rwa [hrhs] at hmul

private lemma proj_measurePreserving (μf : Measure ℝ) [IsProbabilityMeasure μf] (m : ℕ) :
    MeasurePreserving (fun (z : ℕ → ℝ) (i : Fin m) ↦ z i.1)
      (Measure.infinitePi fun _ : ℕ ↦ μf) (Measure.pi fun _ : Fin m ↦ μf) := by
  let proj : (ℕ → ℝ) → (Fin m → ℝ) := fun z i ↦ z i.1
  have hproj_meas : Measurable proj := measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1
  refine ⟨hproj_meas, (Measure.pi_eq fun A hA ↦ ?_).symm⟩
  rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hA)]
  let idxSet : Finset ℕ := (Finset.univ : Finset (Fin m)).image Fin.val
  have hpre : proj ⁻¹' Set.univ.pi A =
      (idxSet : Set ℕ).pi (fun k ↦ if hk : k < m then A ⟨k, hk⟩ else Set.univ) := by
    ext z
    simp only [proj, idxSet, Set.mem_preimage, Set.mem_pi, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range]
    refine ⟨fun h k ⟨i, hi⟩ ↦ ?_, fun h i _ ↦ ?_⟩
    · subst hi; rw [dite_eq_left i.2]; exact h i (Set.mem_univ i)
    · have hk := h i.1 ⟨i, rfl⟩; rwa [dite_eq_left i.2] at hk
  rw [hpre, Measure.infinitePi_pi _ (fun k _ ↦ by
      split_ifs with hk
      · exact hA ⟨k, hk⟩
      · exact MeasurableSet.univ),
    Finset.prod_image (fun a _ b _ h ↦ Fin.ext h)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [dite_eq_left i.2]

private def pairOfFinSeq (m : ℕ) (y : Fin m → ℝ) : ℕ × ℝ :=
  (recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m,
   prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m)

private lemma measurable_pairOfFinSeq (m : ℕ) : Measurable (pairOfFinSeq m) := by
  classical
  refine Measurable.prodMk ?_ ?_
  · change Measurable (fun y : Fin m → ℝ ↦
      recordCount (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m)
    simp only [recordCount_def]
    refine Finset.measurable_sum _ fun j hj ↦ ?_
    have hjlt : j < m := Finset.mem_range.mp hj
    have hset : MeasurableSet {y : Fin m → ℝ |
        IsStrictRecord (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j} := by
      have heq : {y : Fin m → ℝ |
          IsStrictRecord (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j} =
          ⋂ r : {r : ℕ // r < j},
            {y : Fin m → ℝ | y ⟨r.1, lt_trans r.2 hjlt⟩ < y ⟨j, hjlt⟩} := by
        ext y
        simp only [Set.mem_ofPred_eq, ProbabilityTheory.isStrictRecord_iff, Set.mem_iInter,
          Subtype.forall]
        refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
        · have h1 := h r hr
          rwa [dite_eq_left (lt_trans hr hjlt), dite_eq_left hjlt] at h1
        · rw [dite_eq_left (lt_trans hr hjlt), dite_eq_left hjlt]
          exact h r hr
      rw [heq]
      exact MeasurableSet.iInter fun r ↦
        measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)
    have hite : (fun y : Fin m → ℝ ↦
        ProbabilityTheory.recordIndicator (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j) =
        fun y ↦ if IsStrictRecord (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) j
          then 1 else 0 := by
      ext y
      rw [ProbabilityTheory.recordIndicator_def]
    rw [hite]
    exact Measurable.ite hset measurable_const measurable_const
  · change Measurable (fun y : Fin m → ℝ ↦
      prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m)
    by_cases hm : 0 < m
    · have heq : (fun y : Fin m → ℝ ↦
          prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m) =
          (Finset.range m).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm))
            (fun j y ↦ if hk : j < m then y ⟨j, hk⟩ else 0) := by
        ext y; rw [prefixMax_of_pos _ hm]; simp
      rw [heq]
      refine Finset.measurable_sup' _ fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      have heqj : (fun y : Fin m → ℝ ↦ if hk : j < m then y ⟨j, hk⟩ else 0) =
          fun y ↦ y ⟨j, hjlt⟩ := by
        ext y; rw [dite_eq_left hjlt]
      rw [heqj]
      exact measurable_pi_apply (X := fun _ : Fin m ↦ ℝ) ⟨j, hjlt⟩
    · have heq : (fun y : Fin m → ℝ ↦
          prefixMax (fun k ↦ if hk : k < m then y ⟨k, hk⟩ else 0) m) = fun _ ↦ 0 := by
        ext y
        rw [prefixMax_def, dite_eq_right hm]
      rw [heq]
      exact measurable_const

private lemma recordIndicator_trunc_eq (z : ℕ → ℝ) {m j : ℕ} (hj : j < m) :
    ProbabilityTheory.recordIndicator (fun r ↦ if _hr : r < m then z r else 0) j =
      ProbabilityTheory.recordIndicator z j := by
  have hiff : ProbabilityTheory.IsStrictRecord (fun r ↦ if _hr : r < m then z r else 0) j ↔
      ProbabilityTheory.IsStrictRecord z j := by
    rw [ProbabilityTheory.isStrictRecord_iff, ProbabilityTheory.isStrictRecord_iff]
    refine ⟨fun h r hr ↦ ?_, fun h r hr ↦ ?_⟩
    · have h1 := h r hr
      rwa [dite_eq_left (lt_trans hr hj), dite_eq_left hj] at h1
    · rw [dite_eq_left (lt_trans hr hj), dite_eq_left hj]
      exact h r hr
  by_cases hrec : ProbabilityTheory.IsStrictRecord z j
  · rw [(ProbabilityTheory.recordIndicator_eq_one_iff _ j).mpr (hiff.mpr hrec),
      (ProbabilityTheory.recordIndicator_eq_one_iff _ j).mpr hrec]
  · rw [(ProbabilityTheory.recordIndicator_eq_zero_iff _ j).mpr (mt hiff.mp hrec),
      (ProbabilityTheory.recordIndicator_eq_zero_iff _ j).mpr hrec]

private lemma integral_pi_doubleGF_term
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf] {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hF : μf.real (Set.Ioc 0 M) = wetCdf f M) (u : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ y : Fin m → ℝ,
        u ^ (pairOfFinSeq m y).1 * (Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) (pairOfFinSeq m y).2
        ∂(Measure.pi fun _ : Fin m ↦ μf) =
      Ring.multichoose u m * (wetCdf f M) ^ m := by
  let ρinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μf
  have hindInf : iIndepFun (fun (k : ℕ) (z : ℕ → ℝ) ↦ z k) ρinf :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μf)
  have hidInf (j : ℕ) : IdentDistrib (fun z : ℕ → ℝ ↦ z j) (fun z : ℕ → ℝ ↦ z 0) ρinf ρinf :=
    Measure.identDistrib_eval_infinitePi μf j 0
  have hmap0 : ρinf.map (fun z : ℕ → ℝ ↦ z 0) = μf :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μf) 0).map_eq
  have : NullSingletonClass (ρinf.map (fun z : ℕ → ℝ ↦ z 0)) := by rwa [hmap0]
  let proj : (ℕ → ℝ) → (Fin m → ℝ) := fun z i ↦ z i.1
  have hproj := proj_measurePreserving μf m
  let φ : ℕ × ℝ → ℝ := fun p ↦ u ^ p.1 * (Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) p.2
  have hφ_meas : Measurable φ :=
    (Measurable.of_discrete.comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Iic).comp measurable_snd)
  have hcomp_meas : Measurable (φ ∘ pairOfFinSeq m) := hφ_meas.comp (measurable_pairOfFinSeq m)
  change ∫ y : Fin m → ℝ, (φ ∘ pairOfFinSeq m) y ∂(Measure.pi fun _ : Fin m ↦ μf) = _
  rw [← hproj.map_eq, integral_map hproj.measurable.aemeasurable hcomp_meas.aestronglyMeasurable]
  let Kinf : (ℕ → ℝ) → ℕ := fun z ↦ recordCount (fun k ↦ z k) m
  let Minf : (ℕ → ℝ) → ℝ := fun z ↦ prefixMax (fun k ↦ z k) m
  have hrew : (fun z : ℕ → ℝ ↦ (φ ∘ pairOfFinSeq m) (proj z)) =
      fun z ↦ u ^ Kinf z * (Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) (Minf z) := by
    funext z
    dsimp only [Function.comp_apply, φ, pairOfFinSeq, proj, Kinf, Minf]
    congr 2
    · rw [recordCount_def, recordCount_def]
      refine Finset.sum_congr rfl fun j hj ↦ recordIndicator_trunc_eq z (Finset.mem_range.mp hj)
    · rw [prefixMax_of_pos _ hm, prefixMax_of_pos _ hm]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun j hj ↦ ?_
        have hjlt : j < m := Finset.mem_range.mp hj
        rw [dite_eq_left hjlt]
        exact Finset.le_sup' (fun k ↦ z k) hj
      · refine Finset.sup'_le _ _ fun j hj ↦ ?_
        have hjlt : j < m := Finset.mem_range.mp hj
        calc z j = if hk : j < m then z j else 0 := by rw [dite_eq_left hjlt]
          _ ≤ (Finset.range m).sup' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hm))
              (fun k ↦ if hk : k < m then z k else 0) :=
              Finset.le_sup' (fun k ↦ if hk : k < m then z k else 0) hj
  rw [hrew]
  have hind_base :=
    ProbabilityTheory.indepFun_recordIndicators_prefixMax_of_iIndepFun_noAtoms hindInf hidInf hm
  have hind_KM : IndepFun (fun z ↦ u ^ Kinf z)
      (fun z ↦ (Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) (Minf z)) ρinf := by
    have hφk : Measurable (fun v : Fin m → ℕ ↦ u ^ (∑ k : Fin m, v k)) := Measurable.of_discrete
    have hψm : Measurable (fun x : ℝ ↦ (Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) x) :=
      measurable_const.indicator measurableSet_Iic
    refine (hind_base.comp hφk hψm).congr (Filter.Eventually.of_forall fun z ↦ ?_)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    · dsimp only [Function.comp_apply, Kinf]
      rw [recordCount_def, Fin.sum_univ_eq_sum_range]
    · dsimp only [Function.comp_apply, Minf]
      congr 1
      rw [prefixMax_of_pos _ hm]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ ↦ ?_
        exact Finset.le_sup' (fun k ↦ z k) (Finset.mem_range.mpr i.2)
      · refine Finset.sup'_le _ _ fun k hk ↦ ?_
        exact Finset.le_sup' (fun i : Fin m ↦ z i.1) (Finset.mem_univ ⟨k, Finset.mem_range.mp hk⟩)
  have hKinf_meas : Measurable Kinf :=
    measurable_recordCount_of (fun k ↦ measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) k) m
  have hMinf_meas : Measurable Minf :=
    measurable_prefixMax_of (fun k ↦ measurable_pi_apply (X := fun _ : ℕ ↦ ℝ) k) m
  have h1_meas : AEStronglyMeasurable (fun z : ℕ → ℝ ↦ u ^ Kinf z) ρinf :=
    ((Measurable.of_discrete (f := fun k : ℕ ↦ u ^ k)).comp hKinf_meas).aestronglyMeasurable
  have h2_meas : AEStronglyMeasurable
      (fun z : ℕ → ℝ ↦ (Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) (Minf z)) ρinf :=
    ((measurable_const.indicator measurableSet_Iic).comp hMinf_meas).aestronglyMeasurable
  rw [hind_KM.integral_fun_mul_eq_mul_integral h1_meas h2_meas]
  have hK_int : ∫ z : ℕ → ℝ, u ^ Kinf z ∂ρinf = Ring.multichoose u m := by
    dsimp only [Kinf]
    simp_rw [recordCount_def]
    rw [ProbabilityTheory.integral_pow_recordCount_of_iIndepFun_noAtoms hindInf hidInf m u,
      prod_range_one_add_sub_div]
  have hM_int : ∫ z : ℕ → ℝ, (Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) (Minf z) ∂ρinf =
      (wetCdf f M) ^ m := by
    have hset : {z : ℕ → ℝ | Minf z ≤ M} = ⋂ j ∈ Finset.range m, (fun z ↦ z j) ⁻¹' Set.Iic M := by
      ext z
      simp only [Minf, prefixMax_le_iff hm, Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
        Set.mem_preimage, Set.mem_Iic]
    have hind_pre :
        (fun z : ℕ → ℝ ↦ (Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) (Minf z)) =
          (Minf ⁻¹' Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) := by
      ext z; rfl
    rw [hind_pre, integral_indicator (hMinf_meas measurableSet_Iic), setIntegral_const,
      smul_eq_mul, mul_one]
    change ρinf.real {z : ℕ → ℝ | Minf z ≤ M} = (wetCdf f M) ^ m
    rw [measureReal_def, hset,
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindInf (Finset.range m)
        (sets := fun _ ↦ Set.Iic M) (fun _ _ ↦ measurableSet_Iic),
      ENNReal.toReal_prod]
    have hterm (j : ℕ) (_hj : j ∈ Finset.range m) :
        (ρinf ((fun z : ℕ → ℝ ↦ z j) ⁻¹' Set.Iic M)).toReal = wetCdf f M := by
      rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Iic,
        (hidInf j).map_eq, hmap0, ← measureReal_def]
      have hsplit : Set.Iic M = Set.Iic 0 ∪ Set.Ioc 0 M := (Set.Iic_union_Ioc_eq_Iic hM).symm
      have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioc 0 M) := Set.Iic_disjoint_Ioc le_rfl
      rw [hsplit, measureReal_union hdisj measurableSet_Ioc, measureReal_def, hμf0,
        ENNReal.toReal_zero, zero_add, hF]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]
  rw [hK_int, hM_int]

/-- **Cumulative double generating function (`\label{def_GF3}`):** for `0 < q < 1`, an atomless
wet-day law `μf` supported on `(0, ∞)` with CDF `wetCdf f M`, `0 ≤ M`, `|v| < 1`, and `u : ℝ`,
`∑_{n=0}^∞ v^n 𝔼[u^{K_n} 1_{M_n ≤ M}] = (1 - q v)^{u - 1} / (1 - v g(M))^u`. -/
theorem hasSum_doubleGF_wetRecordCount_prefixMax
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hF : μf.real (Set.Ioc 0 M) = wetCdf f M)
    {u v : ℝ} (hv : |v| < 1) :
    HasSum
      (fun n : ℕ ↦ v ^ n * ∫ ω,
        u ^ wetRecordCount (fun j ↦ X j ω) n *
          {ω' | prefixMax (fun j ↦ X j ω') n ≤ M}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P)
      ((1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ u) := by
  let F : ℝ := wetCdf f M
  have hF0 : 0 ≤ F := by dsimp only [F]; rw [← hF]; exact measureReal_nonneg
  have hF1 : F ≤ 1 := by dsimp only [F]; rw [← hF]; exact measureReal_le_one
  let term : ℕ × ℕ → ℝ := fun p ↦
    (Nat.choose (p.1 + p.2) p.1 : ℝ) * (q * v) ^ p.2 *
      (Ring.multichoose u p.1 * ((1 - q) * F * v) ^ p.1)
  have hcoeff (n : ℕ) :
      v ^ n * ∫ ω,
        u ^ wetRecordCount (fun j ↦ X j ω) n *
          {ω' | prefixMax (fun j ↦ X j ω') n ≤ M}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
        ∑ p ∈ Finset.antidiagonal n, term p := by
    let φ : ℕ × ℝ → ℝ := fun p ↦ u ^ p.1 * (Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) p.2
    have hφ_meas : Measurable φ :=
      (Measurable.of_discrete.comp measurable_fst).mul
        ((measurable_const.indicator measurableSet_Iic).comp measurable_snd)
    let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
    have hX'meas (j : ℕ) : Measurable (X' j) := (hid j).aemeasurable_fst.measurable_mk
    have hae : ∀ᵐ ω ∂P, ∀ j, X j ω = X' j ω :=
      ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk
    have hφ_ae :
        (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) =ᵐ[P]
          fun ω ↦ φ (wetRecordCount (fun j ↦ X' j ω) n, prefixMax (fun j ↦ X' j ω) n) := by
      filter_upwards [hae] with ω hω
      simp [hω]
    have hφ_aem : AEStronglyMeasurable
        (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) P :=
      (hφ_meas.comp ((measurable_wetRecordCount_of hX'meas n).prodMk
        (measurable_prefixMax_of hX'meas n))).aestronglyMeasurable.congr hφ_ae.symm
    have hKbound (x : ℕ → ℝ) : wetRecordCount x n ≤ n := by
      classical
      rw [wetRecordCount_def]
      calc ∑ j ∈ Finset.range n, wetRecordIndicator x j
          ≤ ∑ _j ∈ Finset.range n, 1 := Finset.sum_le_sum fun j _ ↦ by
            rw [wetRecordIndicator_def]; split_ifs <;> norm_num
        _ = n := by simp
    have hφ_int : Integrable
        (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) P := by
      refine (integrable_const (∑ k ∈ Finset.range (n + 1), |u| ^ k)).mono' hφ_aem ?_
      filter_upwards with ω
      dsimp only [φ]
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      have hind_le :
          |(Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) (prefixMax (fun j ↦ X j ω) n)| ≤ 1 := by
        rw [Set.indicator_apply]
        split_ifs <;> simp
      have hpow_le :
          |u| ^ wetRecordCount (fun j ↦ X j ω) n ≤ ∑ k ∈ Finset.range (n + 1), |u| ^ k :=
        Finset.single_le_sum (fun k _ ↦ pow_nonneg (abs_nonneg u) k)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hKbound _)))
      calc |u| ^ wetRecordCount (fun j ↦ X j ω) n *
              |(Set.Iic M).indicator (fun _ ↦ (1 : ℝ)) (prefixMax (fun j ↦ X j ω) n)|
          ≤ |u| ^ wetRecordCount (fun j ↦ X j ω) n * 1 :=
            mul_le_mul_of_nonneg_left hind_le (pow_nonneg (abs_nonneg u) _)
        _ ≤ ∑ k ∈ Finset.range (n + 1), |u| ^ k := by simpa using hpow_le
    have hind_eq :
        (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) =
          fun ω ↦ u ^ wetRecordCount (fun j ↦ X j ω) n *
            {ω' | prefixMax (fun j ↦ X j ω') n ≤ M}.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      simp [φ, Set.indicator_apply]
    rw [← hind_eq,
      integral_comp_wetRecordCount_prefixMax hq0 hq1 hμf0 hind hid hmap n hφ_meas hφ_int]
    have h0_val : φ (0, 0) = 1 := by simp [φ, hM]
    have hm_val (m : ℕ) (hm : m ∈ Finset.Icc 1 n) :
        ∫ ω, φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)
            ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) =
          Ring.multichoose u m * F ^ m := by
      have hm' := Finset.mem_Icc.mp hm
      have hlaw := hasLaw_wetRecordCount_prefixMax_cond_wetDayCount hq0 hq1 hμf0 hind hid hmap
        hm'.1 hm'.2
      have hcomp := (hasLaw_map hφ_meas.aemeasurable).comp hlaw
      change ∫ ω, id ((φ ∘ fun ω ↦
          (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) ω)
          ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) = _
      rw [← integral_map hcomp.aemeasurable measurable_id.aestronglyMeasurable, hcomp.map_eq,
        integral_map hφ_meas.aemeasurable measurable_id.aestronglyMeasurable]
      simp only [id_eq]
      change ∫ x : ℕ × ℝ, φ x ∂((Measure.pi fun _ : Fin m ↦ μf).map (pairOfFinSeq m)) = _
      rw [integral_map (measurable_pairOfFinSeq m).aemeasurable hφ_meas.aestronglyMeasurable]
      exact integral_pi_doubleGF_term hμf0 hM hF u hm'.1
    rw [h0_val, mul_one, Finset.sum_congr rfl fun m hm ↦ by rw [hm_val m hm]]
    have hsum_range :
        q ^ n + ∑ m ∈ Finset.Icc 1 n, (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) *
            (Ring.multichoose u m * F ^ m) =
          ∑ m ∈ Finset.range (n + 1),
            (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (Ring.multichoose u m * F ^ m) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
        Ring.multichoose_zero_right, mul_one]
      have hIcc : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
        ext m
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, heq⟩ ↦ by omega⟩
      rw [hIcc, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h), add_comm]
    rw [hsum_range, Finset.mul_sum,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun m r ↦ term (m, r)) n]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    dsimp only [term]
    rw [Nat.add_sub_cancel' hmn, mul_pow, mul_pow, mul_pow]
    have hvpow : v ^ n = v ^ (n - m) * v ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmn]
    rw [hvpow]
    ring
  have hqv_abs : |q * v| < 1 := by
    rw [abs_mul, abs_of_pos hq0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (le_of_lt hq1)) hv
  have h1qv_pos : 0 < 1 - q * v := sub_pos.mpr (abs_lt.mp hqv_abs).2
  have h1qva_pos : 0 < 1 - q * |v| := by
    have : q * |v| < 1 := lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (le_of_lt hq1)) hv
    linarith
  let y : ℝ := (1 - q) * F * v / (1 - q * v)
  have hy_abs : |y| < 1 := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hle : (1 - q) * F * |v| < 1 - q * |v| := by
      have h1 : (1 - q) * F * |v| ≤ (1 - q) * 1 * |v| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF1 (le_of_lt h1q)) (abs_nonneg v)
      have h2 : (1 - q) * |v| < 1 - q * |v| := by linarith
      linarith
    have hden : 1 - q * |v| ≤ 1 - q * v := by
      have : q * v ≤ q * |v| := mul_le_mul_of_nonneg_left (le_abs_self v) (le_of_lt hq0)
      linarith
    have hnum : |(1 - q) * F * v| = (1 - q) * F * |v| := by
      rw [abs_mul, abs_mul, abs_of_pos h1q, abs_of_nonneg hF0]
    dsimp only [y]
    rw [abs_div, abs_of_pos h1qv_pos, hnum, div_lt_one h1qv_pos]
    exact lt_of_lt_of_le hle hden
  have hya_abs : (1 - q) * F * |v| / (1 - q * |v|) < 1 := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have h1 : (1 - q) * F * |v| ≤ (1 - q) * |v| := by
      calc (1 - q) * F * |v| ≤ (1 - q) * 1 * |v| :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF1 (le_of_lt h1q)) (abs_nonneg v)
        _ = (1 - q) * |v| := by ring
    have h2 : (1 - q) * |v| < 1 - q * |v| := by linarith
    rw [div_lt_one h1qva_pos]
    linarith
  have hinner (m : ℕ) :
      HasSum (fun r : ℕ ↦ term (m, r))
        ((Ring.multichoose u m * y ^ m) * (1 - q * v)⁻¹) :=
    hasSum_choose_mul_pow_row hqv_abs m
  have hs_term : Summable term := by
    let ya : ℝ := (1 - q) * F * |v| / (1 - q * |v|)
    let B : ℕ × ℕ → ℝ := fun p ↦
      (Nat.choose (p.1 + p.2) p.1 : ℝ) * (q * |v|) ^ p.2 *
        (Ring.multichoose |u| p.1 * ((1 - q) * F * |v|) ^ p.1)
    have hB_nonneg : ∀ p : ℕ × ℕ, 0 ≤ B p := fun p ↦ by
      have h1 : 0 ≤ Ring.multichoose |u| p.1 :=
        le_trans (abs_nonneg (Ring.multichoose u p.1)) (abs_multichoose_le_multichoose_abs u p.1)
      have h1q : 0 ≤ 1 - q := le_of_lt (sub_pos.mpr hq1)
      have hq' : 0 ≤ q := le_of_lt hq0
      positivity
    have hqva : |(q * |v|)| < 1 := by
      rw [abs_of_nonneg (mul_nonneg (le_of_lt hq0) (abs_nonneg v))]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (le_of_lt hq1)) hv
    have hB_inner (m : ℕ) :
        HasSum (fun r : ℕ ↦ B (m, r))
          ((Ring.multichoose |u| m * ya ^ m) * (1 - q * |v|)⁻¹) :=
      hasSum_choose_mul_pow_row hqva m
    have hB_outer : Summable fun m : ℕ ↦ ∑' r : ℕ, B (m, r) := by
      have heq : (fun m : ℕ ↦ ∑' r : ℕ, B (m, r)) =
          fun m : ℕ ↦ (Ring.multichoose |u| m * ya ^ m) * (1 - q * |v|)⁻¹ := by
        funext m; exact (hB_inner m).tsum_eq
      rw [heq]
      have hya : |ya| < 1 := by
        have h1q : 0 ≤ 1 - q := le_of_lt (sub_pos.mpr hq1)
        have hya0 : 0 ≤ ya := div_nonneg (mul_nonneg (mul_nonneg h1q hF0) (abs_nonneg v))
          (le_of_lt h1qva_pos)
        rwa [abs_of_nonneg hya0]
      exact (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one hya).summable.mul_right _
    have hB_sum : Summable B :=
      (summable_prod_of_nonneg hB_nonneg).mpr ⟨fun m ↦ (hB_inner m).summable, hB_outer⟩
    refine Summable.of_norm_bounded hB_sum fun p ↦ ?_
    dsimp only [term, B]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_pow, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_pos hq0,
      abs_of_pos (sub_pos.mpr hq1), abs_of_nonneg hF0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right (abs_multichoose_le_multichoose_abs u p.1) (by positivity)
  have houter :
      HasSum (fun m : ℕ ↦ (Ring.multichoose u m * y ^ m) * (1 - q * v)⁻¹)
        ((1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ u) := by
    have hbin := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := u) hy_abs).mul_right
      ((1 - q * v)⁻¹)
    have hrhs : (1 / (1 - y) ^ u) * (1 - q * v)⁻¹ =
        (1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ u := by
      have h1y_eq : 1 - y = (1 - v * mixedCdf q f M) / (1 - q * v) := by
        dsimp only [y, F]
        rw [mixedCdf_def]
        field_simp [ne_of_gt h1qv_pos]
        ring
      have h1vg_pos : 0 < 1 - v * mixedCdf q f M := by
        have hg0 : 0 ≤ mixedCdf q f M := by
          rw [mixedCdf_def]
          exact add_nonneg (le_of_lt hq0) (mul_nonneg (le_of_lt (sub_pos.mpr hq1)) hF0)
        have hg1 : mixedCdf q f M ≤ 1 := by
          rw [mixedCdf_def]
          nlinarith [sub_pos.mpr hq1]
        have hvg_abs : |v * mixedCdf q f M| < 1 := by
          rw [abs_mul, abs_of_nonneg hg0]
          exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hg1) hv
        linarith [(abs_lt.mp hvg_abs).2]
      rw [h1y_eq, Real.div_rpow (le_of_lt h1vg_pos) (le_of_lt h1qv_pos)]
      have hpow_sub : (1 - q * v) ^ (u - 1) = (1 - q * v) ^ u * (1 - q * v)⁻¹ := by
        rw [Real.rpow_sub h1qv_pos, Real.rpow_one, div_eq_mul_inv]
      rw [hpow_sub]
      have ha : (1 - q * v) ^ u ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1qv_pos u)
      have hb : (1 - v * mixedCdf q f M) ^ u ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos h1vg_pos u)
      field_simp [ha, hb]
    rwa [hrhs] at hbin
  have hfib := hs_term.hasSum.prod_fiberwise hinner
  have hsum_eq : ∑' p : ℕ × ℕ, term p = (1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ u :=
    hfib.unique houter
  have hterm_sum : HasSum term ((1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ u) := by
    rw [← hsum_eq]; exact hs_term.hasSum
  have hanti :
      HasSum (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, term p)
        ((1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ u) := by
    refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).hasSum_iff.mpr hterm_sum).sigma
      fun n ↦ ?_
    change HasSum (fun x : ↥(Finset.antidiagonal n) ↦ term x.1)
      (∑ p ∈ Finset.antidiagonal n, term p)
    rw [← Finset.sum_finset_coe]
    exact hasSum_fintype _
  simpa only [hcoeff] using hanti

/-! ### 4. Connected Double Generating Function -/

private lemma sum_Icc_one_eq_sum_range (n : ℕ) (a : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 n, a m = ∑ j ∈ Finset.range n, a (j + 1) := by
  have h : Finset.Icc 1 n = (Finset.range n).image (· + 1) := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨m - 1, by omega, by omega⟩, fun ⟨k, hk, he⟩ ↦ by omega⟩
  rw [h, Finset.sum_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]

private lemma q_pow_add_sum_Icc_eq (n : ℕ) (q : ℝ) (g : ℕ → ℝ) (hg0 : g 0 = 1) :
    q ^ n + ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * g m =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * g m := by
  rw [Finset.sum_range_succ', sum_Icc_one_eq_sum_range, add_comm]
  simp [hg0]

private lemma integral_pi_pow_recordCount
    {μf : Measure ℝ} [IsProbabilityMeasure μf] [NullSingletonClass μf] (u : ℝ) (m : ℕ) :
    ∫ y : Fin m → ℝ, u ^ (pairOfFinSeq m y).1 ∂(Measure.pi fun _ : Fin m ↦ μf) =
      Ring.multichoose u m := by
  let ρinf : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μf
  have : NullSingletonClass (ρinf.map (fun z : ℕ → ℝ ↦ z 0)) := by
    rwa [(measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μf) 0).map_eq]
  have hproj := proj_measurePreserving μf m
  change ∫ y : Fin m → ℝ, ((fun k : ℕ ↦ u ^ k) ∘ Prod.fst ∘ pairOfFinSeq m) y
      ∂(Measure.pi fun _ : Fin m ↦ μf) = _
  rw [← hproj.map_eq, integral_map hproj.measurable.aemeasurable
    ((Measurable.of_discrete (f := fun k : ℕ ↦ u ^ k)).comp
      (measurable_fst.comp (measurable_pairOfFinSeq m))).aestronglyMeasurable]
  have hrew :
      (fun z : ℕ → ℝ ↦ ((fun k : ℕ ↦ u ^ k) ∘ Prod.fst ∘ pairOfFinSeq m) (fun i ↦ z i.1)) =
      fun z ↦ u ^ ∑ j ∈ Finset.range m, ProbabilityTheory.recordIndicator (fun k ↦ z k) j := by
    funext z; dsimp only [Function.comp_apply, pairOfFinSeq]; congr 1; rw [recordCount_def]
    exact Finset.sum_congr rfl fun j hj ↦ recordIndicator_trunc_eq z (Finset.mem_range.mp hj)
  rw [hrew, ProbabilityTheory.integral_pow_recordCount_of_iIndepFun_noAtoms
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μf))
    (fun j ↦ Measure.identDistrib_eval_infinitePi μf j 0) m u, prod_range_one_add_sub_div]

private lemma integral_pow_wetRecordCount_mul_ind_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) (n : ℕ) (u c : ℝ)
    {S : Set ℝ} (hSm : MeasurableSet S) (h0 : (0 : ℝ) ∈ S)
    (hpi : ∀ m ∈ Finset.Icc 1 n,
      ∫ y : Fin m → ℝ, u ^ (pairOfFinSeq m y).1 *
          S.indicator (fun _ ↦ (1 : ℝ)) (pairOfFinSeq m y).2
        ∂(Measure.pi fun _ : Fin m ↦ μf) = Ring.multichoose u m * c ^ m) :
    ∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n *
        S.indicator (fun _ ↦ (1 : ℝ)) (prefixMax (fun j ↦ X j ω) n) ∂P =
      q ^ n + ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * (Ring.multichoose u m * c ^ m) := by
  let φ : ℕ × ℝ → ℝ := fun p ↦ u ^ p.1 * S.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hφ_meas : Measurable φ := (Measurable.of_discrete.comp measurable_fst).mul
    ((measurable_const.indicator hSm).comp measurable_snd)
  let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
  have hφ_ae :
      (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) =ᵐ[P]
        fun ω ↦ φ (wetRecordCount (fun j ↦ X' j ω) n, prefixMax (fun j ↦ X' j ω) n) := by
    filter_upwards [ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk] with ω hω
    simp [X', hω]
  have hφ_aem : AEStronglyMeasurable
      (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) P :=
    (hφ_meas.comp ((measurable_wetRecordCount_of
      (fun j ↦ (hid j).aemeasurable_fst.measurable_mk) n).prodMk
      (measurable_prefixMax_of (fun j ↦ (hid j).aemeasurable_fst.measurable_mk)
        n))).aestronglyMeasurable.congr hφ_ae.symm
  have hφ_int : Integrable
      (fun ω ↦ φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) P := by
    classical
    refine (integrable_const (∑ k ∈ Finset.range (n + 1), |u| ^ k)).mono' hφ_aem ?_
    filter_upwards with ω
    have hind_le : |S.indicator (fun _ ↦ (1 : ℝ)) (prefixMax (fun j ↦ X j ω) n)| ≤ 1 := by
      rw [Set.indicator_apply]; split_ifs <;> simp
    have hKbound : wetRecordCount (fun j ↦ X j ω) n ≤ n := by
      rw [wetRecordCount_def]
      exact (Finset.sum_le_sum (g := fun _ ↦ (1 : ℕ)) fun j _ ↦ by
        rw [wetRecordIndicator_def]; split_ifs <;> norm_num).trans_eq (by simp)
    dsimp only [φ]; rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact le_trans (mul_le_of_le_one_right (pow_nonneg (abs_nonneg u) _) hind_le)
      (Finset.single_le_sum (fun k _ ↦ pow_nonneg (abs_nonneg u) k)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hKbound)))
  change ∫ ω, φ (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n) ∂P = _
  rw [integral_comp_wetRecordCount_prefixMax hq0 hq1 hμf0 hind hid hmap n hφ_meas hφ_int,
    show φ (0, 0) = 1 by simp [φ, h0], mul_one]
  refine congrArg (q ^ n + ·) (Finset.sum_congr rfl fun m hm ↦ congrArg _ ?_)
  have hm' := Finset.mem_Icc.mp hm
  have hcomp := (hasLaw_map hφ_meas.aemeasurable).comp
    (hasLaw_wetRecordCount_prefixMax_cond_wetDayCount hq0 hq1 hμf0 hind hid hmap hm'.1 hm'.2)
  change ∫ ω, id ((φ ∘ fun ω ↦
      (wetRecordCount (fun j ↦ X j ω) n, prefixMax (fun j ↦ X j ω) n)) ω)
      ∂(P[| {ω | wetDayCount (fun j ↦ X j ω) n = m}]) = _
  rw [← integral_map hcomp.aemeasurable measurable_id.aestronglyMeasurable, hcomp.map_eq,
    integral_map hφ_meas.aemeasurable measurable_id.aestronglyMeasurable]
  simp only [id_eq]
  exact (integral_map (measurable_pairOfFinSeq m).aemeasurable
    hφ_meas.aestronglyMeasurable).trans (hpi m hm)

private lemma integral_pow_wetRecordCount_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) (n : ℕ) (u : ℝ) :
    ∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P =
      q ^ n + ∑ m ∈ Finset.Icc 1 n,
        (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * Ring.multichoose u m := by
  simpa using integral_pow_wetRecordCount_mul_ind_eq hq0 hq1 hμf0 hind hid hmap n u 1
    MeasurableSet.univ (Set.mem_univ 0) fun m _ ↦ by
      simpa using integral_pi_pow_recordCount u m

private lemma multichoose_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : 0 ≤ Ring.multichoose r m :=
  le_trans (abs_nonneg _)
    (by simpa [abs_of_nonneg hr] using abs_multichoose_le_multichoose_abs r m)

private lemma add_one_mul_multichoose_real (x : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * Ring.multichoose x (k + 1) = Ring.multichoose x k * (x + (k : ℝ)) := by
  simpa [nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
    TauCeti.Ring.add_one_nsmul_multichoose_add_one x k

private lemma multichoose_mono_left {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (m : ℕ) :
    Ring.multichoose r m ≤ Ring.multichoose s m := by
  induction m with
  | zero => simp
  | succ k ih =>
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    rw [add_one_mul_multichoose_real, add_one_mul_multichoose_real]
    exact mul_le_mul ih (by linarith) (by positivity) (multichoose_nonneg (le_trans hr hrs) k)

private lemma multichoose_mono_right {r : ℝ} (hr : 1 ≤ r) {m n : ℕ} (hmn : m ≤ n) :
    Ring.multichoose r m ≤ Ring.multichoose r n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    refine le_trans ih (le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < (k : ℝ) + 1))
    rw [add_one_mul_multichoose_real, mul_comm ((k : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α := ℝ) k])
      (multichoose_nonneg (le_trans zero_le_one hr) k)

private lemma add_one_mul_multichoose_succ (u : ℝ) (j : ℕ) :
    ((j : ℝ) + 1) * Ring.multichoose u (j + 1) = u * Ring.multichoose (u + 1) j := by
  induction j with
  | zero => simp
  | succ k ih =>
    have h1 := add_one_mul_multichoose_real u (k + 1)
    have h2 := add_one_mul_multichoose_real (u + 1) k
    push_cast at h1 h2 ⊢
    apply mul_left_cancel₀ (by positivity : (k : ℝ) + 1 ≠ 0)
    calc ((k : ℝ) + 1) * (((k : ℝ) + 1 + 1) * Ring.multichoose u (k + 1 + 1))
        = (((k : ℝ) + 1) * Ring.multichoose u (k + 1)) * (u + ((k : ℝ) + 1)) := by rw [h1]; ring
      _ = u * (Ring.multichoose (u + 1) k * ((u + 1) + (k : ℝ))) := by rw [ih]; ring
      _ = ((k : ℝ) + 1) * (u * Ring.multichoose (u + 1) (k + 1)) := by rw [← h2]; ring

private lemma hasSum_antidiagonal_choose_multichoose
    (k₀ : ℕ) (r₀ : ℝ) {a b : ℝ} (ha : |a| < 1) (hba : |b| / (1 - |a|) < 1) :
    HasSum
      (fun k : ℕ ↦ ∑ p ∈ Finset.antidiagonal k,
        (Nat.choose (k₀ + p.1 + p.2) (k₀ + p.1) : ℝ) * a ^ p.2 *
          (Ring.multichoose r₀ p.1 * b ^ p.1))
      ((1 / (1 - b / (1 - a)) ^ r₀) * (1 - a)⁻¹ ^ (k₀ + 1)) := by
  let T : ℕ × ℕ → ℝ := fun p ↦
    (Nat.choose (k₀ + p.1 + p.2) (k₀ + p.1) : ℝ) * a ^ p.2 * (Ring.multichoose r₀ p.1 * b ^ p.1)
  have h1a_pos : 0 < 1 - a := sub_pos.mpr (abs_lt.mp ha).2
  have h1aa_pos : 0 < 1 - |a| := by linarith
  have hrow {x y c : ℝ} (hx : |x| < 1) (j : ℕ) :
      HasSum (fun r : ℕ ↦ (Nat.choose (k₀ + j + r) (k₀ + j) : ℝ) * x ^ r * (c * y ^ j))
        ((c * (y / (1 - x)) ^ j) * (1 - x)⁻¹ ^ (k₀ + 1)) := by
    have h := (hasSum_choose_mul_pow_row (b := (1 : ℝ)) (c := (1 : ℝ)) hx (k₀ + j)).mul_right
      (c * y ^ j)
    rw [show (fun r : ℕ ↦ ((Nat.choose ((k₀ + j) + r) (k₀ + j) : ℝ) * x ^ r *
          (1 * (1 : ℝ) ^ (k₀ + j))) * (c * y ^ j)) =
        fun r : ℕ ↦ (Nat.choose (k₀ + j + r) (k₀ + j) : ℝ) * x ^ r * (c * y ^ j) from
      funext fun r ↦ by rw [one_pow, mul_one, mul_one],
      show ((1 * (1 / (1 - x)) ^ (k₀ + j)) * (1 - x)⁻¹) * (c * y ^ j) =
        (c * (y / (1 - x)) ^ j) * (1 - x)⁻¹ ^ (k₀ + 1) from by
        rw [one_mul, one_div, div_eq_mul_inv, mul_pow, pow_add, pow_succ]; ring] at h
    exact h
  have hy_abs : |b / (1 - a)| < 1 := by
    rw [abs_div, abs_of_pos h1a_pos]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (abs_nonneg b) h1aa_pos
      (by linarith [le_abs_self a])) hba
  have hs_T : Summable T := by
    let B : ℕ × ℕ → ℝ := fun p ↦ (Nat.choose (k₀ + p.1 + p.2) (k₀ + p.1) : ℝ) * |a| ^ p.2 *
      (Ring.multichoose |r₀| p.1 * |b| ^ p.1)
    have hB_in (j : ℕ) : HasSum (fun r : ℕ ↦ B (j, r))
        ((Ring.multichoose |r₀| j * (|b| / (1 - |a|)) ^ j) * (1 - |a|)⁻¹ ^ (k₀ + 1)) :=
      hrow (by simpa : |(abs a)| < 1) j
    have hB_out : Summable fun j : ℕ ↦ ∑' r : ℕ, B (j, r) := by
      rw [show (fun j : ℕ ↦ ∑' r : ℕ, B (j, r)) = _ from funext fun j ↦ (hB_in j).tsum_eq]
      exact (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (by
        rwa [abs_of_nonneg (div_nonneg (abs_nonneg b) (le_of_lt h1aa_pos))])).summable.mul_right _
    refine Summable.of_norm_bounded ((summable_prod_of_nonneg fun p ↦ by
      have := multichoose_nonneg (abs_nonneg r₀) p.1; positivity).mpr
      ⟨fun j ↦ (hB_in j).summable, hB_out⟩) fun p ↦ ?_
    dsimp only [T, B]; rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (abs_multichoose_le_multichoose_abs r₀ p.1) (by positivity))
      (by positivity)
  have hT_sum : HasSum T ((1 / (1 - b / (1 - a)) ^ r₀) * (1 - a)⁻¹ ^ (k₀ + 1)) := by
    have houter := (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := r₀)
      hy_abs).mul_right ((1 - a)⁻¹ ^ (k₀ + 1))
    rw [← (hs_T.hasSum.prod_fiberwise fun j ↦ hrow ha j).unique houter]; exact hs_T.hasSum
  refine ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd).hasSum_iff.mpr hT_sum).sigma
    fun k ↦ ?_
  change HasSum (fun x : ↥(Finset.antidiagonal k) ↦ T x.1) (∑ p ∈ Finset.antidiagonal k, T p)
  rw [← Finset.sum_finset_coe]; exact hasSum_fintype _

/-- Marginal double generating function of the wet-day record count in the dry-day model:
`∑_{n=0}^∞ v^n 𝔼[u^{K_n}] = (1 - q v)^{u - 1} / (1 - v)^u`. -/
theorem hasSum_marginal_wetRecordCount_gf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf)
    {u v : ℝ} (hv : |v| < 1) :
    HasSum
      (fun n : ℕ ↦ v ^ n * ∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P)
      ((1 - q * v) ^ (u - 1) / (1 - v) ^ u) := by
  have hqv_abs : |q * v| < 1 := by
    rw [abs_mul, abs_of_pos hq0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (le_of_lt hq1)) hv
  have hba : |(1 - q) * v| / (1 - |q * v|) < 1 := by
    rw [abs_mul, abs_of_pos (sub_pos.mpr hq1), div_lt_one (by linarith), abs_mul, abs_of_pos hq0]
    linarith
  have h1qv : 0 < 1 - q * v := sub_pos.mpr (abs_lt.mp hqv_abs).2
  have h1v : 0 < 1 - v := sub_pos.mpr (abs_lt.mp hv).2
  have hsum := hasSum_antidiagonal_choose_multichoose 0 u hqv_abs hba
  have hrhs : (1 / (1 - (1 - q) * v / (1 - q * v)) ^ u) * (1 - q * v)⁻¹ ^ (0 + 1) =
      (1 - q * v) ^ (u - 1) / (1 - v) ^ u := by
    rw [show 1 - (1 - q) * v / (1 - q * v) = (1 - v) / (1 - q * v) by
        field_simp [ne_of_gt h1qv]; ring,
      Real.div_rpow (le_of_lt h1v) (le_of_lt h1qv), zero_add, pow_one,
      show (1 - q * v) ^ (u - 1) = (1 - q * v) ^ u * (1 - q * v)⁻¹ by
        rw [Real.rpow_sub h1qv, Real.rpow_one, div_eq_mul_inv]]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos h1qv u), ne_of_gt (Real.rpow_pos_of_pos h1v u)]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  rw [integral_pow_wetRecordCount_eq hq0 hq1 hμf0 hind hid hmap n u,
    q_pow_add_sum_Icc_eq n q (Ring.multichoose u) (by simp), Finset.mul_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ (fun m r ↦
      (Nat.choose (0 + m + r) (0 + m) : ℝ) * (q * v) ^ r *
        (Ring.multichoose u m * ((1 - q) * v) ^ m)) n]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [zero_add, Nat.add_sub_cancel' hmn, mul_pow, mul_pow,
    show v ^ n = v ^ (n - m) * v ^ m by rw [← pow_add, Nat.sub_add_cancel hmn]]
  ring

private lemma mixedCdf_bounds {q F v : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hF0 : 0 ≤ F) (hF1 : F ≤ 1) (hv : |v| < 1) :
    0 ≤ q + (1 - q) * F ∧ q + (1 - q) * F ≤ 1 ∧ |v * (q + (1 - q) * F)| < 1 := by
  have hg0 : 0 ≤ q + (1 - q) * F := add_nonneg hq0 (mul_nonneg (sub_nonneg.mpr hq1) hF0)
  have hg1 : q + (1 - q) * F ≤ 1 := by nlinarith
  refine ⟨hg0, hg1, ?_⟩
  rw [abs_mul, abs_of_nonneg hg0]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg v) hg1) hv

private lemma probReal_prefixMax_le_eq_mixedCdf_pow
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hF : μf.real (Set.Ioc 0 M) = wetCdf f M)
    (n : ℕ) :
    P.real {ω | prefixMax (fun j ↦ X j ω) n ≤ M} = (mixedCdf q f M) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [prefixMax_zero, hM]
  · have : IsProbabilityMeasure (dryDayMixture q μf) :=
      isProbabilityMeasure_dryDayMixture (le_of_lt hq0) (le_of_lt hq1) μf
    have hmix_Iic : (dryDayMixture q μf).real (Set.Iic M) = mixedCdf q f M := by
      rw [(Set.Iic_union_Ioc_eq_Iic hM).symm,
        measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, mixedCdf_def]
      congr 1
      · rw [measureReal_def, dryDayMixture_def, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_of_mem (Set.mem_Iic.mpr le_rfl),
          Pi.one_apply, smul_eq_mul, mul_one, hμf0, smul_zero, add_zero,
          ENNReal.toReal_ofReal (le_of_lt hq0)]
      · rw [measureReal_def, dryDayMixture_def, add_apply, smul_apply, smul_apply,
          Measure.dirac_apply' _ measurableSet_Ioc,
          Set.indicator_of_notMem (fun h : (0 : ℝ) ∈ Set.Ioc 0 M ↦ lt_irrefl 0 h.1),
          smul_zero, zero_add, smul_eq_mul, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (sub_nonneg.mpr (le_of_lt hq1)), ← measureReal_def, hF]
    let X' : ℕ → Ω → ℝ := fun j ↦ (hid j).aemeasurable_fst.mk (X j)
    have hset_ae : {ω | prefixMax (fun j ↦ X j ω) n ≤ M} =ᵐ[P]
        {ω | prefixMax (fun j ↦ X' j ω) n ≤ M} := by
      filter_upwards [ae_all_iff.mpr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk] with ω hω
      simp [X', hω]
    rw [measureReal_congr hset_ae, measureReal_def,
      show {ω | prefixMax (fun j ↦ X' j ω) n ≤ M} =
        ⋂ j ∈ Finset.range n, X' j ⁻¹' Set.Iic M from by ext ω; simp [prefixMax_le_iff hn],
      iIndepFun_iff_measure_inter_preimage_eq_mul.mp
        (hind.congr fun j ↦ (hid j).aemeasurable_fst.ae_eq_mk)
        (Finset.range n) (sets := fun _ ↦ Set.Iic M) (fun _ _ ↦ measurableSet_Iic),
      ENNReal.toReal_prod, Finset.prod_congr rfl fun j _ ↦ show
        (P (X' j ⁻¹' Set.Iic M)).toReal = mixedCdf q f M from by
          rw [← Measure.map_apply (hid j).aemeasurable_fst.measurable_mk measurableSet_Iic,
            ← Measure.map_congr (hid j).aemeasurable_fst.ae_eq_mk, (hid j).map_eq, hmap,
            ← measureReal_def, hmix_Iic],
      Finset.prod_const, Finset.card_range]

/-- Product double generating function `∑_{n=0}^∞ v^n 𝔼[u^{K_n}] P(M_n ≤ M)` in the
dry-day model. -/
theorem hasSum_productDoubleGF_wetRecordCount_prefixMax
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hF : μf.real (Set.Ioc 0 M) = wetCdf f M)
    {u v : ℝ} (hv : |v| < 1) :
    HasSum
      (fun n : ℕ ↦
        v ^ n *
          ((∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P) *
            P.real {ω | prefixMax (fun j ↦ X j ω) n ≤ M}))
      ((1 - q * v * mixedCdf q f M) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ u) := by
  have hvg : |v * mixedCdf q f M| < 1 := by
    rw [mixedCdf_def]
    exact (mixedCdf_bounds (F := wetCdf f M) (le_of_lt hq0) (le_of_lt hq1)
      (by rw [← hF]; exact measureReal_nonneg) (by rw [← hF]; exact measureReal_le_one) hv).2.2
  have hmarg := hasSum_marginal_wetRecordCount_gf hq0 hq1 hμf0 hind hid hmap (u := u)
    (v := v * mixedCdf q f M) hvg
  simp_rw [probReal_prefixMax_le_eq_mixedCdf_pow hq0 hq1 hμf0 hind hid hmap hM hF]
  rw [show q * (v * mixedCdf q f M) = q * v * mixedCdf q f M by ring] at hmarg
  exact hmarg.congr_fun fun n ↦ by simp only [mul_pow]; ring

/-- Connected cumulative double generating function
`∑_{n=0}^∞ v^n (𝔼[u^{K_n} 1_{M_n ≤ M}] - 𝔼[u^{K_n}] P(M_n ≤ M))` in the dry-day model. -/
theorem hasSum_connectedDoubleGF_wetRecordCount_prefixMax
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hF : μf.real (Set.Ioc 0 M) = wetCdf f M)
    {u v : ℝ} (hv : |v| < 1) :
    HasSum
      (fun n : ℕ ↦
        v ^ n *
          ((∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n *
              {ω' | prefixMax (fun j ↦ X j ω') n ≤ M}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) -
            (∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P) *
              P.real {ω | prefixMax (fun j ↦ X j ω) n ≤ M}))
      (((1 - q * v) ^ (u - 1) - (1 - q * v * mixedCdf q f M) ^ (u - 1)) /
        (1 - v * mixedCdf q f M) ^ u) := by
  have hsub := (hasSum_doubleGF_wetRecordCount_prefixMax hq0 hq1 hμf0 hind hid hmap hM hF
    (u := u) hv).sub (hasSum_productDoubleGF_wetRecordCount_prefixMax hq0 hq1 hμf0 hind hid hmap
    hM hF (u := u) hv)
  simpa only [← mul_sub, ← sub_div] using hsub

private lemma hasDerivAt_mixedCdf {q M : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt (wetCdf f) (f M) M) :
    HasDerivAt (mixedCdf q f) ((1 - q) * f M) M := by
  have heq : mixedCdf q f = fun x ↦ q + (1 - q) * wetCdf f x := by ext x; rw [mixedCdf_def]
  rw [heq]; exact (hf.const_mul (1 - q)).const_add q

private lemma hasDerivAt_productGF {q u w : ℝ} (hw1 : 0 < 1 - w) (hqw1 : 0 < 1 - q * w) :
    HasDerivAt (fun z ↦ (1 - q * z) ^ (u - 1) / (1 - z) ^ u)
      ((1 - q * w) ^ (u - 2) * (u * (1 - q) + q * (1 - w)) / (1 - w) ^ (u + 1)) w := by
  have hnum := (by simpa using ((hasDerivAt_id w).const_mul q).const_sub (1 : ℝ) :
    HasDerivAt (fun z ↦ 1 - q * z) (-q) w).rpow_const (p := u - 1) (Or.inl (ne_of_gt hqw1))
  have hden := (by simpa using (hasDerivAt_id w).const_sub (1 : ℝ) :
    HasDerivAt (fun z ↦ 1 - z) (-1) w).rpow_const (p := u) (Or.inl (ne_of_gt hw1))
  refine (hnum.div hden (ne_of_gt (Real.rpow_pos_of_pos hw1 u))).congr_deriv ?_
  rw [show u - 1 - 1 = u - 2 by ring,
    show (1 - w) ^ (u + 1) = (1 - w) ^ u * (1 - w) by rw [Real.rpow_add hw1, Real.rpow_one],
    show (1 - w) ^ u = (1 - w) ^ (u - 1) * (1 - w) by
      conv_lhs => rw [show u = (u - 1) + 1 by ring, Real.rpow_add hw1, Real.rpow_one],
    show (1 - q * w) ^ (u - 1) = (1 - q * w) ^ (u - 2) * (1 - q * w) by
      conv_lhs => rw [show u - 1 = (u - 2) + 1 by ring, Real.rpow_add hqw1, Real.rpow_one]]
  field_simp [ne_of_gt hw1, ne_of_gt hqw1, ne_of_gt (Real.rpow_pos_of_pos hw1 (u - 1)),
    ne_of_gt (Real.rpow_pos_of_pos hqw1 (u - 2))]
  ring

/-- `M`-derivative of the connected cumulative double generating function. -/
theorem hasDerivAt_connectedDoubleGF
    {q u v M : ℝ} {f : ℝ → ℝ}
    (hf : HasDerivAt (wetCdf f) (f M) M)
    (hposD : 0 < 1 - v * mixedCdf q f M)
    (hposB : 0 < 1 - q * v * mixedCdf q f M) :
    HasDerivAt
      (fun x ↦
        ((1 - q * v) ^ (u - 1) - (1 - q * v * mixedCdf q f x) ^ (u - 1)) /
          (1 - v * mixedCdf q f x) ^ u)
      (((v * (1 - q) * f M) / (1 - v * mixedCdf q f M) ^ (u + 1)) *
        (u * (1 - q * v) ^ (u - 1) -
          (1 - q * v * mixedCdf q f M) ^ (u - 2) *
            (u * (1 - q) + q * (1 - v * mixedCdf q f M))))
      M := by
  have hsub := (hasDerivAt_doubleGF (u := u) (v := v) hf hposD).sub
    ((hasDerivAt_productGF (q := q) (u := u) (w := v * mixedCdf q f M)
      hposD (by simpa [mul_assoc] using hposB)).comp M ((hasDerivAt_mixedCdf hf).const_mul v))
  rw [show ((fun x ↦ (1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f x) ^ u) -
        (fun z ↦ (1 - q * z) ^ (u - 1) / (1 - z) ^ u) ∘ fun y ↦ v * mixedCdf q f y) =
      fun x ↦ ((1 - q * v) ^ (u - 1) - (1 - q * v * mixedCdf q f x) ^ (u - 1)) /
        (1 - v * mixedCdf q f x) ^ u from by
      ext x; simp only [Pi.sub_apply, Function.comp_apply, ← sub_div, mul_assoc]] at hsub
  refine hsub.congr_deriv ?_
  rw [show 1 - q * (v * mixedCdf q f M) = 1 - q * v * mixedCdf q f M by ring]; ring

private lemma abs_integral_pow_wetRecordCount_le
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf) (n : ℕ) (u : ℝ) :
    |∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P| ≤ Ring.multichoose (max 1 |u|) n := by
  rw [integral_pow_wetRecordCount_eq hq0 hq1 hμf0 hind hid hmap n u,
    q_pow_add_sum_Icc_eq n q (Ring.multichoose u) (by simp)]
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr (le_of_lt hq1); have hq' : 0 ≤ q := le_of_lt hq0
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ Finset.range (n + 1),
          |(Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * Ring.multichoose u m|
      ≤ ∑ m ∈ Finset.range (n + 1),
          (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) * Ring.multichoose (max 1 |u|) n := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (le_trans (abs_multichoose_le_multichoose_abs u m)
          (le_trans (multichoose_mono_left (abs_nonneg u) (le_max_right 1 |u|) m)
            (multichoose_mono_right (le_max_left 1 |u|)
              (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))))) (by positivity)
    _ = Ring.multichoose (max 1 |u|) n := by
        rw [← Finset.sum_mul]
        have hbin : ∑ m ∈ Finset.range (n + 1),
            (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) = ((1 - q) + q) ^ n := by
          rw [add_pow]; exact Finset.sum_congr rfl fun m _ ↦ by ring
        simp [hbin]

private lemma hasSum_joint_deriv_term
    {q u v M : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hv : |v| < 1)
    {f : ℝ → ℝ} (hF0 : 0 ≤ wetCdf f M) (hF1 : wetCdf f M ≤ 1) :
    HasSum
      (fun n : ℕ ↦
        v ^ n * ∑ m ∈ Finset.Icc 1 n,
          (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) *
            (Ring.multichoose u m * ((m : ℝ) * (wetCdf f M) ^ (m - 1) * f M)))
      ((u * v * (1 - q) * f M) * (1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ (u + 1)) := by
  let F : ℝ := wetCdf f M
  have hqv_abs : |q * v| < 1 := by
    rw [abs_mul, abs_of_pos hq0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg v) (le_of_lt hq1)) hv
  have hba : |(1 - q) * F * v| / (1 - |q * v|) < 1 := by
    have h1q : 0 < 1 - q := sub_pos.mpr hq1
    have hle : (1 - q) * F * |v| ≤ (1 - q) * 1 * |v| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF1 (le_of_lt h1q)) (abs_nonneg v)
    rw [abs_mul, abs_mul, abs_of_pos h1q, abs_of_nonneg hF0, div_lt_one (by linarith),
      abs_mul, abs_of_pos hq0]; linarith
  have hsum := (hasSum_antidiagonal_choose_multichoose 1 (u + 1) hqv_abs hba).mul_left
    (u * v * (1 - q) * f M)
  have h1qv : 0 < 1 - q * v := sub_pos.mpr (abs_lt.mp hqv_abs).2
  have h1vg : 0 < 1 - v * mixedCdf q f M := sub_pos.mpr (abs_lt.mp (by rw [mixedCdf_def]; exact
    (mixedCdf_bounds (F := F) (le_of_lt hq0) (le_of_lt hq1) hF0 hF1 hv).2.2)).2
  have hrhs :
      (u * v * (1 - q) * f M) *
          ((1 / (1 - (1 - q) * F * v / (1 - q * v)) ^ (u + 1)) * (1 - q * v)⁻¹ ^ (1 + 1)) =
        (u * v * (1 - q) * f M) * (1 - q * v) ^ (u - 1) / (1 - v * mixedCdf q f M) ^ (u + 1) := by
    rw [show 1 - (1 - q) * F * v / (1 - q * v) = (1 - v * mixedCdf q f M) / (1 - q * v) by
        dsimp only [F]; rw [mixedCdf_def]; field_simp [ne_of_gt h1qv]; ring,
      Real.div_rpow (le_of_lt h1vg) (le_of_lt h1qv), one_div_div,
      show (1 - q * v) ^ (u + 1) = (1 - q * v) ^ (u - 1) * (1 - q * v) ^ 2 by
        conv_lhs => rw [show u + 1 = (u - 1) + 2 by ring, Real.rpow_add h1qv]; norm_num]
    have hinv2 : (1 - q * v) ^ 2 * (1 - q * v)⁻¹ ^ (1 + 1) = 1 := by
      rw [show (1 + 1 : ℕ) = 2 from rfl, ← mul_pow, mul_inv_cancel₀ (ne_of_gt h1qv), one_pow]
    linear_combination ((u * v * (1 - q) * f M) * (1 - q * v) ^ (u - 1) /
      (1 - v * mixedCdf q f M) ^ (u + 1)) * hinv2
  rw [hrhs] at hsum
  have hterm_eq (k : ℕ) :
      v ^ (k + 1) * ∑ m ∈ Finset.Icc 1 (k + 1),
          (Nat.choose (k + 1) m : ℝ) * (1 - q) ^ m * q ^ (k + 1 - m) *
            (Ring.multichoose u m * ((m : ℝ) * F ^ (m - 1) * f M)) =
        (u * v * (1 - q) * f M) * ∑ p ∈ Finset.antidiagonal k,
          (Nat.choose (1 + p.1 + p.2) (1 + p.1) : ℝ) * (q * v) ^ p.2 *
            (Ring.multichoose (u + 1) p.1 * ((1 - q) * F * v) ^ p.1) := by
    rw [sum_Icc_one_eq_sum_range, Finset.mul_sum,
      Nat.sum_antidiagonal_eq_sum_range_succ (fun j r ↦
        (Nat.choose (1 + j + r) (1 + j) : ℝ) * (q * v) ^ r *
          (Ring.multichoose (u + 1) j * ((1 - q) * F * v) ^ j)) k, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hmult' : Ring.multichoose u (j + 1) * ((j + 1 : ℕ) : ℝ) =
        u * Ring.multichoose (u + 1) j := by
      rw [mul_comm]; push_cast; exact add_one_mul_multichoose_succ u j
    have hvpow : v ^ (k + 1) = v * v ^ (k - j) * v ^ j := by
      conv_lhs => rw [show k + 1 = 1 + (k - j) + j by omega, pow_add, pow_add, pow_one]
    rw [show 1 + j + (k - j) = k + 1 by omega, show 1 + j = j + 1 by omega,
      show k + 1 - (j + 1) = k - j by omega, Nat.add_sub_cancel, hvpow, pow_succ' (1 - q) j,
      mul_pow, mul_pow, mul_pow, ← mul_assoc (Ring.multichoose u (j + 1)),
      ← mul_assoc (Ring.multichoose u (j + 1)), hmult']
    ring
  simpa using (hasSum_nat_add_iff 1 (f := fun n ↦ v ^ n * ∑ m ∈ Finset.Icc 1 n,
    (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) *
      (Ring.multichoose u m * ((m : ℝ) * F ^ (m - 1) * f M)))).mp (hsum.congr_fun hterm_eq)

private lemma hasSum_marginal_deriv_term
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf)
    {f : ℝ → ℝ} {M : ℝ} (hF : μf.real (Set.Ioc 0 M) = wetCdf f M)
    {u v : ℝ} (hv : |v| < 1) :
    HasSum
      (fun n : ℕ ↦
        v ^ n *
          ((∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P) *
            ((n : ℝ) * (mixedCdf q f M) ^ (n - 1) * ((1 - q) * f M))))
      (((v * (1 - q) * f M) / (1 - v * mixedCdf q f M) ^ (u + 1)) *
        ((1 - q * v * mixedCdf q f M) ^ (u - 2) *
          (u * (1 - q) + q * (1 - v * mixedCdf q f M)))) := by
  let A : ℕ → ℝ := fun n ↦ ∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P
  let g : ℝ := mixedCdf q f M
  have hg_bds := mixedCdf_bounds (F := wetCdf f M) (le_of_lt hq0) (le_of_lt hq1)
    (by rw [← hF]; exact measureReal_nonneg) (by rw [← hF]; exact measureReal_le_one) hv
  have hg0 : 0 ≤ g := by simpa [g, mixedCdf_def] using hg_bds.1
  have hg1 : g ≤ 1 := by simpa [g, mixedCdf_def] using hg_bds.2.1
  let w : ℝ := v * g
  have hw_abs : |w| < 1 := by simpa [w, g, mixedCdf_def] using hg_bds.2.2
  let R : ℝ := (|v| + 1) / 2
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR_lt1 : R < 1 := by dsimp only [R]; linarith
  let t : Set ℝ := Set.Ioo (-R) R
  have hw_mem : w ∈ t := abs_lt.mp (by
    have : |w| ≤ |v| := by
      rw [abs_mul, abs_of_nonneg hg0]; exact mul_le_of_le_one_right (abs_nonneg v) hg1
    dsimp only [R]; linarith)
  let G : ℕ → ℝ → ℝ := fun n z ↦ A n * z ^ n
  let G' : ℕ → ℝ → ℝ := fun n z ↦ A n * ((n : ℝ) * z ^ (n - 1))
  let U : ℝ := max 1 |u|
  let ubound : ℕ → ℝ := fun n ↦ Ring.multichoose U n * ((n : ℝ) * R ^ (n - 1))
  have hubound_sum : Summable ubound := (summable_nat_add_iff 1).mp (by
    rw [show (fun k : ℕ ↦ ubound (k + 1)) =
        fun k : ℕ ↦ U * (Ring.multichoose (U + 1) k * R ^ k) from funext fun k ↦ by
      dsimp only [ubound]; rw [Nat.add_sub_cancel]
      have hmult := add_one_mul_multichoose_succ U k
      push_cast; rw [← mul_assoc, mul_comm (Ring.multichoose U (k + 1)), hmult, mul_assoc]]
    exact (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := U + 1)
      (by rw [abs_of_pos hR_pos]; exact hR_lt1)).summable.mul_left U)
  have hG'_bound : ∀ n z, z ∈ t → ‖G' n z‖ ≤ ubound n := fun n z hz ↦ by
    dsimp only [G', ubound]; rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_pow]
    exact mul_le_mul (abs_integral_pow_wetRecordCount_le hq0 hq1 hμf0 hind hid hmap n u)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg z) (le_of_lt (abs_lt.mpr hz)) _)
        (Nat.cast_nonneg n)) (by positivity) (multichoose_nonneg (by positivity) n)
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hubound_sum isOpen_Ioo isPreconnected_Ioo
    (fun n z _ ↦ (hasDerivAt_pow n z).const_mul (A n)) hG'_bound
    (⟨by linarith, hR_pos⟩ : (0 : ℝ) ∈ t)
    (((hasSum_marginal_wetRecordCount_gf hq0 hq1 hμf0 hind hid hmap (u := u)
      (show |(0 : ℝ)| < 1 by norm_num)).summable).congr fun n ↦ by dsimp only [G, A]; ring)
    hw_mem
  have htsum_eq :
      (fun z ↦ ∑' n, G n z) =ᶠ[nhds w] fun z ↦ (1 - q * z) ^ (u - 1) / (1 - z) ^ u := by
    filter_upwards [Ioo_mem_nhds hw_mem.1 hw_mem.2] with z hz
    have hsum := hasSum_marginal_wetRecordCount_gf hq0 hq1 hμf0 hind hid hmap (u := u)
      (lt_trans (abs_lt.mpr hz) hR_lt1)
    exact (hsum.congr_fun fun n ↦ show G n z = z ^ n * A n by
      dsimp only [G, A]; ring).tsum_eq
  have hqw1 : 0 < 1 - q * w := sub_pos.mpr (abs_lt.mp (by
    rw [abs_mul, abs_of_pos hq0]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg w) (le_of_lt hq1)) hw_abs)).2
  have hderiv_eq := (htsum_deriv.congr_of_eventuallyEq htsum_eq.symm).unique
    (hasDerivAt_productGF (sub_pos.mpr (abs_lt.mp hw_abs).2) hqw1)
  have hscaled := (hderiv_eq ▸
    (Summable.of_norm_bounded hubound_sum fun n ↦ hG'_bound n w hw_mem).hasSum).mul_left
    (v * (1 - q) * f M)
  rwa [show (fun n : ℕ ↦ (v * (1 - q) * f M) * G' n w) =
      fun n : ℕ ↦ v ^ n * (A n * ((n : ℝ) * g ^ (n - 1) * ((1 - q) * f M))) from
      funext fun n ↦ by cases n with
        | zero => simp [G']
        | succ k => dsimp only [G', w]; rw [Nat.add_sub_cancel, mul_pow, pow_succ']; ring,
    show (v * (1 - q) * f M) *
        ((1 - q * w) ^ (u - 2) * (u * (1 - q) + q * (1 - w)) / (1 - w) ^ (u + 1)) =
      ((v * (1 - q) * f M) / (1 - v * g) ^ (u + 1)) *
        ((1 - q * v * g) ^ (u - 2) * (u * (1 - q) + q * (1 - v * g))) from by
      dsimp only [w]; ring] at hscaled

/-- Double generating function of the connected joint probability density function in the
dry-day model. -/
theorem hasSum_connectedJpdfDoubleGF
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μf : Measure ℝ} [IsProbabilityMeasure μf] (hμf0 : μf (Set.Iic 0) = 0)
    [NullSingletonClass μf]
    (hind : iIndepFun X P) (hid : ∀ j, IdentDistrib (X j) (X 0) P P)
    (hmap : P.map (X 0) = dryDayMixture q μf)
    {f : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hF : ∀ᶠ x in nhds M, μf.real (Set.Ioc 0 x) = wetCdf f x)
    (hf_deriv : HasDerivAt (wetCdf f) (f M) M)
    {u v : ℝ} (hv : |v| < 1) :
    HasSum
      (fun n : ℕ ↦
        v ^ n *
          deriv (fun x : ℝ ↦
            (∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n *
                {ω' | prefixMax (fun j ↦ X j ω') n ≤ x}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) -
              (∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P) *
                P.real {ω | prefixMax (fun j ↦ X j ω) n ≤ x}) M)
      (((v * (1 - q) * f M) / (1 - v * mixedCdf q f M) ^ (u + 1)) *
        (u * (1 - q * v) ^ (u - 1) -
          (1 - q * v * mixedCdf q f M) ^ (u - 2) *
            (u * (1 - q) + q * (1 - v * mixedCdf q f M)))) := by
  have hFM : μf.real (Set.Ioc 0 M) = wetCdf f M := hF.self_of_nhds
  have hF0 : 0 ≤ wetCdf f M := by rw [← hFM]; exact measureReal_nonneg
  have hF1 : wetCdf f M ≤ 1 := by rw [← hFM]; exact measureReal_le_one
  let A (n : ℕ) : ℝ := ∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n ∂P
  have hmixed := hasDerivAt_mixedCdf (q := q) hf_deriv
  have hderiv_eq (n : ℕ) :
      deriv (fun x : ℝ ↦
          (∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n *
              {ω' | prefixMax (fun j ↦ X j ω') n ≤ x}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) -
            A n * P.real {ω | prefixMax (fun j ↦ X j ω) n ≤ x}) M =
        (∑ m ∈ Finset.Icc 1 n,
          (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) *
            (Ring.multichoose u m * ((m : ℝ) * (wetCdf f M) ^ (m - 1) * f M))) -
          A n * ((n : ℝ) * (mixedCdf q f M) ^ (n - 1) * ((1 - q) * f M)) := by
    have hev :
        (fun x : ℝ ↦
          (∫ ω, u ^ wetRecordCount (fun j ↦ X j ω) n *
              {ω' | prefixMax (fun j ↦ X j ω') n ≤ x}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P) -
            A n * P.real {ω | prefixMax (fun j ↦ X j ω) n ≤ x}) =ᶠ[nhds M]
        fun x ↦ (q ^ n + ∑ m ∈ Finset.Icc 1 n,
            (Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m) *
              (Ring.multichoose u m * (wetCdf f x) ^ m)) - A n * (mixedCdf q f x) ^ n := by
      filter_upwards [Filter.Eventually.and (Ioi_mem_nhds hM) hF] with x ⟨hxpos, hxF⟩
      have hx0 : 0 ≤ x := le_of_lt hxpos
      simp_rw [show ∀ ω, {ω' | prefixMax (fun j ↦ X j ω') n ≤ x}.indicator (fun _ ↦ (1 : ℝ)) ω =
          (Set.Iic x).indicator (fun _ ↦ (1 : ℝ)) (prefixMax (fun j ↦ X j ω) n) from
        fun ω ↦ by simp [Set.indicator_apply]]
      rw [integral_pow_wetRecordCount_mul_ind_eq hq0 hq1 hμf0 hind hid hmap n u
          (wetCdf f x) measurableSet_Iic (Set.mem_Iic.mpr hx0)
          fun m hm ↦ integral_pi_doubleGF_term hμf0 hx0 hxF u (Finset.mem_Icc.mp hm).1,
        probReal_prefixMax_le_eq_mixedCdf_pow hq0 hq1 hμf0 hind hid hmap hx0 hxF n]
    exact ((((HasDerivAt.fun_sum fun m _ ↦
        ((hf_deriv.pow m).const_mul (Ring.multichoose u m)).const_mul
          ((Nat.choose n m : ℝ) * (1 - q) ^ m * q ^ (n - m))).const_add (q ^ n)).sub
      ((hmixed.pow n).const_mul (A n))).congr_of_eventuallyEq hev).deriv
  have hsub := (hasSum_joint_deriv_term (u := u) hq0 hq1 hv hF0 hF1).sub
    (hasSum_marginal_deriv_term hq0 hq1 hμf0 hind hid hmap hFM (u := u) hv)
  convert hsub using 1
  · ext n; rw [hderiv_eq n, mul_sub]
  · ring

end Papers.arxiv_2610_23217
