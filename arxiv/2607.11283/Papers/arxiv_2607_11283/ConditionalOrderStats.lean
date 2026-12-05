module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Labouriau, "Markov Properties of
   $k$-Record Processes via Order Statistics", arXiv:2607.11283v2,
   https://arxiv.org/abs/2607.11283. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11283.Defs
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.OrderStatistic.Joint
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Conditional Upper Order Statistics (Section 3.2, Lemmas 3.4 and 3.5)

This module formalizes the first part of Section 3.2 (`\label{subsec:one-dimensional-process}`)
of Rodrigo Labouriau, *Markov Properties of $k$-Record Processes via Order Statistics*
(`arXiv:2607.11283v2`), including:

1. **Transformed uniform observations $Z_i = F(X_i)$ and $V_n = Z_{n-k+1:n}$**:
   `uniformTransformedObs`, `runningUniformKthOrderStat`, and the pathwise identity
   $V_n = F(U_n)$ (`runningUniformKthOrderStat_eq_cdf_runningKthOrderStat`).
2. **Lemma 3.4 (`\label{lem:conditional-upper-uniform-order-stats}`)**:
   joint, marginal, and conditional densities of the upper uniform order statistics
   (`upperUniformOrderStatJointDensity`, `kthUniformOrderStatMarginalDensity`,
   `upperUniformConditionalDensity`, `upperUniformOrderStatJointDensity_div_marginal`), the
   conditional uniform identity `cond_uniformMeasure_zero_one_Ioi`, and the probabilistic
   disintegration `measureReal_runningUniform_and_strictlyUpper_eq_integral`.
3. **Lemma 3.5 (`\label{lem:conditional-upper-order-stats}`)**:
   the quantile order-statistic commutation `orderStatistic_quantile_eq`, the conditional
   disintegration `measureReal_runningKthOrderStat_and_strictlyUpper_eq_integral` of
   $(X_{n-k+2:n}, \dots, X_{n:n})$ given $U_n = x$ into the order statistics of $k - 1$
   i.i.d. draws from $F_x$ (`cond (P.map (X 0)) (Set.Ioi x)`), and the natural-filtration
   disintegration `measure_runningOrderStatHistory_and_strictlyUpper_eq_lintegral`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Function
open PaperLib.ProbabilityTheory (sortTuple sortTuple_def measurable_sortTuple)
open scoped ENNReal Topology Finset

namespace Papers.arxiv_2607_11283

/-! ### 1. Transformed Uniform Sample $Z_i = F(X_i)$ and $V_n = Z_{n-k+1:n}$ -/

/-- The transformed observations $Z_i = F(X_i)$ (Section 3.2, line 315). -/
def uniformTransformedObs {Ω : Type*} (F : ℝ → ℝ) (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  F (X i ω)

theorem uniformTransformedObs_def {Ω : Type*} (F : ℝ → ℝ) (X : ℕ → Ω → ℝ) (i : ℕ) :
    uniformTransformedObs F X i = fun ω ↦ F (X i ω) := by rfl

@[simp]
theorem uniformTransformedObs_apply {Ω : Type*} (F : ℝ → ℝ) (X : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :
    uniformTransformedObs F X i ω = F (X i ω) := by rfl

/-- The running $k$-th largest order statistic $V_n = Z_{n-k+1:n}$ of the transformed sample
$Z_i = F(X_i)$ (Section 3.2, line 319). -/
noncomputable def runningUniformKthOrderStat {Ω : Type*} (F : ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (k n : ℕ) (ω : Ω) : ℝ :=
  runningKthOrderStat (uniformTransformedObs F X) k n ω

theorem runningUniformKthOrderStat_def {Ω : Type*} (F : ℝ → ℝ) (X : ℕ → Ω → ℝ) (k n : ℕ) :
    runningUniformKthOrderStat F X k n =
      runningKthOrderStat (uniformTransformedObs F X) k n := by rfl

@[simp]
theorem runningUniformKthOrderStat_apply {Ω : Type*} (F : ℝ → ℝ) (X : ℕ → Ω → ℝ)
    (k n : ℕ) (ω : Ω) :
    runningUniformKthOrderStat F X k n ω =
      runningKthOrderStat (uniformTransformedObs F X) k n ω := by rfl

/-- For any monotone function $F : \mathbb{R} \to \mathbb{R}$ (in particular $F = \text{cdf }\mu$)
and $1 \le k \le n$, the transformed running order statistic satisfies $V_n = F(U_n)$
(Section 3.2, line 323). -/
theorem runningUniformKthOrderStat_eq_cdf_runningKthOrderStat {Ω : Type*}
    {F : ℝ → ℝ} (hF : Monotone F) (X : ℕ → Ω → ℝ)
    {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (ω : Ω) :
    runningUniformKthOrderStat F X k n ω = F (runningKthOrderStat X k n ω) := by
  rw [runningUniformKthOrderStat_apply,
    runningKthOrderStat_eq_orderStatistic (uniformTransformedObs F X) hk hkn ω,
    runningKthOrderStat_eq_orderStatistic X hk hkn ω]
  exact TauCeti.orderStatistic_comp_of_monotone F hF ⟨n - k, by omega⟩ (fun j : Fin n ↦ X j ω)

/-! ### 2. Lemma 3.4: Conditional Distribution of Upper Uniform Order Statistics -/

/-- The joint density $f_n(u_1, \dots, u_k) = \frac{n!}{(n-k)!} u_1^{n-k}
\mathbf{1}_{\{0 < u_1 < \dots < u_k < 1\}}$ of the upper $k$ order statistics
$(Z_{n-k+1:n}, \dots, Z_{n:n})$ of a uniform$(0, 1)$ sample of size $n$
(Lemma 3.4 proof, lines 346–351). -/
noncomputable def upperUniformOrderStatJointDensity (n k : ℕ) (u : Fin k → ℝ) : ℝ :=
  if h : 1 ≤ k ∧ k ≤ n ∧ StrictMono u ∧ ∀ i : Fin k, u i ∈ Set.Ioo (0 : ℝ) 1 then
    (n.factorial : ℝ) / ((n - k).factorial : ℝ) * (u ⟨0, h.1⟩) ^ (n - k)
  else 0

theorem upperUniformOrderStatJointDensity_def (n k : ℕ) :
    upperUniformOrderStatJointDensity n k = fun u : Fin k → ℝ ↦
      if h : 1 ≤ k ∧ k ≤ n ∧ StrictMono u ∧ ∀ i : Fin k, u i ∈ Set.Ioo (0 : ℝ) 1 then
        (n.factorial : ℝ) / ((n - k).factorial : ℝ) * (u ⟨0, h.1⟩) ^ (n - k)
      else 0 := by rfl

@[simp]
theorem upperUniformOrderStatJointDensity_apply (n k : ℕ) (u : Fin k → ℝ) :
    upperUniformOrderStatJointDensity n k u =
      if h : 1 ≤ k ∧ k ≤ n ∧ StrictMono u ∧ ∀ i : Fin k, u i ∈ Set.Ioo (0 : ℝ) 1 then
        (n.factorial : ℝ) / ((n - k).factorial : ℝ) * (u ⟨0, h.1⟩) ^ (n - k)
      else 0 := by rfl

/-- The marginal density $f_{V_n}(u) = \frac{n!}{(n-k)!(k-1)!} u^{n-k} (1 - u)^{k-1}
\mathbf{1}_{(0, 1)}(u)$ of $V_n = Z_{n-k+1:n}$ for $1 \le k \le n$
(Lemma 3.4 proof, lines 354–361). -/
noncomputable def kthUniformOrderStatMarginalDensity (n k : ℕ) (u : ℝ) : ℝ :=
  if 1 ≤ k ∧ k ≤ n ∧ u ∈ Set.Ioo (0 : ℝ) 1 then
    (n.factorial : ℝ) / (((n - k).factorial : ℝ) * ((k - 1).factorial : ℝ)) *
      u ^ (n - k) * (1 - u) ^ (k - 1)
  else 0

theorem kthUniformOrderStatMarginalDensity_def (n k : ℕ) :
    kthUniformOrderStatMarginalDensity n k = fun u : ℝ ↦
      if 1 ≤ k ∧ k ≤ n ∧ u ∈ Set.Ioo (0 : ℝ) 1 then
        (n.factorial : ℝ) / (((n - k).factorial : ℝ) * ((k - 1).factorial : ℝ)) *
          u ^ (n - k) * (1 - u) ^ (k - 1)
      else 0 := by rfl

@[simp]
theorem kthUniformOrderStatMarginalDensity_apply (n k : ℕ) (u : ℝ) :
    kthUniformOrderStatMarginalDensity n k u =
      if 1 ≤ k ∧ k ≤ n ∧ u ∈ Set.Ioo (0 : ℝ) 1 then
        (n.factorial : ℝ) / (((n - k).factorial : ℝ) * ((k - 1).factorial : ℝ)) *
          u ^ (n - k) * (1 - u) ^ (k - 1)
      else 0 := by rfl

/-- The conditional density
$\frac{(k-1)!}{(1 - u)^{k-1}} \mathbf{1}_{\{u < v_1 < \dots < v_{k-1} < 1\}}$
of $(Z_{n-k+2:n}, \dots, Z_{n:n})$ given $V_n = u \in (0, 1)$ for $k \ge 1$, coinciding with the
joint density of the order statistics of $k - 1$ independent random variables uniformly distributed
on $(u, 1)$ (Lemma 3.4 proof, lines 368–374). -/
noncomputable def upperUniformConditionalDensity (k : ℕ) (u : ℝ) (v : Fin (k - 1) → ℝ) : ℝ :=
  if 1 ≤ k ∧ u ∈ Set.Ioo (0 : ℝ) 1 ∧ StrictMono v ∧ ∀ i : Fin (k - 1), v i ∈ Set.Ioo u 1 then
    ((k - 1).factorial : ℝ) / (1 - u) ^ (k - 1)
  else 0

theorem upperUniformConditionalDensity_def (k : ℕ) (u : ℝ) :
    upperUniformConditionalDensity k u = fun v : Fin (k - 1) → ℝ ↦
      if 1 ≤ k ∧ u ∈ Set.Ioo (0 : ℝ) 1 ∧ StrictMono v ∧ ∀ i : Fin (k - 1), v i ∈ Set.Ioo u 1 then
        ((k - 1).factorial : ℝ) / (1 - u) ^ (k - 1)
      else 0 := by rfl

@[simp]
theorem upperUniformConditionalDensity_apply (k : ℕ) (u : ℝ) (v : Fin (k - 1) → ℝ) :
    upperUniformConditionalDensity k u v =
      if 1 ≤ k ∧ u ∈ Set.Ioo (0 : ℝ) 1 ∧ StrictMono v ∧ ∀ i : Fin (k - 1), v i ∈ Set.Ioo u 1 then
        ((k - 1).factorial : ℝ) / (1 - u) ^ (k - 1)
      else 0 := by rfl

/-- **Lemma 3.4 density quotient identity** (lines 369–373):
for $1 \le k \le n$, $u \in (0, 1)$, and $v = (u_2, \dots, u_k) \in \mathbb{R}^{k-1}$ satisfying
$u < u_2 < \dots < u_k < 1$, the ratio of the joint density $f_n(u, u_2, \dots, u_k)$ to the
marginal density $f_{V_n}(u)$ equals the conditional order-statistic density
$\frac{(k-1)!}{(1-u)^{k-1}}$. -/
theorem upperUniformOrderStatJointDensity_div_marginal {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) {v : Fin (k - 1) → ℝ}
    (hv_mono : StrictMono v) (hv_mem : ∀ i : Fin (k - 1), v i ∈ Set.Ioo u 1) :
    upperUniformOrderStatJointDensity n k
        (Fin.cons (α := fun _ ↦ ℝ) u v ∘ Fin.cast (Nat.sub_add_cancel hk).symm) /
      kthUniformOrderStatMarginalDensity n k u =
        upperUniformConditionalDensity k u v := by
  let w : Fin k → ℝ := Fin.cons (α := fun _ ↦ ℝ) u v ∘ Fin.cast (Nat.sub_add_cancel hk).symm
  have hw_zero : w ⟨0, hk⟩ = u := by simp [w]
  have hw_succ (i : Fin (k - 1)) : w ⟨i.1 + 1, by omega⟩ = v i := by
    change Fin.cons (α := fun _ ↦ ℝ) u v i.succ = v i; simp
  have hw_mono : StrictMono w := fun a b hab ↦ by
    have hab' : a.1 < b.1 := hab
    have ha_lt : a.1 < k := a.isLt
    have hb_lt : b.1 < k := b.isLt
    by_cases ha : a.1 = 0
    · let ib : Fin (k - 1) := ⟨b.1 - 1, by omega⟩
      rw [show a = ⟨0, hk⟩ from Fin.ext ha, hw_zero,
        show b = ⟨ib.1 + 1, by omega⟩ from Fin.ext (by dsimp [ib]; omega), hw_succ]
      exact (hv_mem ib).1
    · let ia : Fin (k - 1) := ⟨a.1 - 1, by omega⟩
      let ib : Fin (k - 1) := ⟨b.1 - 1, by omega⟩
      rw [show a = ⟨ia.1 + 1, by omega⟩ from Fin.ext (by dsimp [ia]; omega), hw_succ,
        show b = ⟨ib.1 + 1, by omega⟩ from Fin.ext (by dsimp [ib]; omega), hw_succ]
      exact hv_mono (Fin.mk_lt_mk.mpr (by omega))
  have hw_mem : ∀ i : Fin k, w i ∈ Set.Ioo (0 : ℝ) 1 := fun i ↦ by
    have hi_lt : i.1 < k := i.isLt
    by_cases hi : i.1 = 0
    · rwa [show i = ⟨0, hk⟩ from Fin.ext hi, hw_zero]
    · let ii : Fin (k - 1) := ⟨i.1 - 1, by omega⟩
      rw [show i = ⟨ii.1 + 1, by omega⟩ from Fin.ext (by dsimp [ii]; omega), hw_succ]
      exact ⟨hu.1.trans (hv_mem ii).1, (hv_mem ii).2⟩
  have hcond_w : 1 ≤ k ∧ k ≤ n ∧ StrictMono w ∧ ∀ i : Fin k, w i ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hk, hkn, hw_mono, hw_mem⟩
  have hcond_v :
      1 ≤ k ∧ u ∈ Set.Ioo (0 : ℝ) 1 ∧ StrictMono v ∧ ∀ i : Fin (k - 1), v i ∈ Set.Ioo u 1 :=
    ⟨hk, hu, hv_mono, hv_mem⟩
  have hcond_u : 1 ≤ k ∧ k ≤ n ∧ u ∈ Set.Ioo (0 : ℝ) 1 := ⟨hk, hkn, hu⟩
  change upperUniformOrderStatJointDensity n k w / kthUniformOrderStatMarginalDensity n k u =
    upperUniformConditionalDensity k u v
  rw [upperUniformOrderStatJointDensity_apply, kthUniformOrderStatMarginalDensity_apply,
    upperUniformConditionalDensity_apply]
  split_ifs
  rw [hw_zero]
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hnk_ne : ((n - k).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k))
  have hk1_ne : ((k - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - 1))
  have hu_pow_ne : u ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hu.1.ne'
  have h1u_pow_ne : (1 - u) ^ (k - 1) ≠ 0 := pow_ne_zero (k - 1) (sub_ne_zero.mpr hu.2.ne')
  field_simp [hn_ne, hnk_ne, hk1_ne, hu_pow_ne, h1u_pow_ne]

/-- Conditioning the uniform measure on $(0, 1)$ on the upper ray $(u, \infty)$ for $u \in (0, 1)$
yields the uniform measure on $(u, 1)$ (Lemma 3.4, line 337). -/
theorem cond_uniformMeasure_zero_one_Ioi {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    cond (TauCeti.Probability.uniformMeasure 0 1) (Set.Ioi u) =
      TauCeti.Probability.uniformMeasure u 1 := by
  ext s hs
  rw [cond_apply measurableSet_Ioi, TauCeti.Probability.uniformMeasure_apply,
    TauCeti.Probability.uniformMeasure_apply, TauCeti.Probability.uniformMeasure_apply]
  have hIoi : Set.Ioi u ∩ Set.Ioc (0 : ℝ) 1 = Set.Ioc u 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨hux, _, hx1⟩ ↦ ⟨hux, hx1⟩, fun ⟨hux, hx1⟩ ↦ ⟨hux, hu.1.trans hux, hx1⟩⟩
  have hIoi_s : Set.Ioi u ∩ s ∩ Set.Ioc (0 : ℝ) 1 = s ∩ Set.Ioc u 1 := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc]
    exact ⟨fun ⟨⟨hux, hxs⟩, _, hx1⟩ ↦ ⟨hxs, hux, hx1⟩,
      fun ⟨hxs, hux, hx1⟩ ↦ ⟨⟨hux, hxs⟩, hu.1.trans hux, hx1⟩⟩
  rw [hIoi, hIoi_s, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, inv_one, one_mul, one_mul]

/-- **Lemma 3.4 (`\label{lem:conditional-upper-uniform-order-stats}`)**:
For i.i.d. $\text{Uniform}(0, 1)$ random variables $Z_0, Z_1, \dots$ and $1 \le k \le n$, the
conditional distribution of $(Z_{n-k+2:n}, \dots, Z_{n:n})$ given
$V_n = Z_{n-k+1:n} = u \in (0, 1)$ coincides with the distribution of the order statistics of
$k - 1$ independent random variables uniformly distributed on $(u, 1)$. -/
theorem measureReal_runningUniform_and_strictlyUpper_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ j, HasLaw (Z j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hmeas : ∀ j, Measurable (Z j)) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ioo (0 : ℝ) 1)
    {S : Set (Fin (k - 1) → ℝ)} (hS : MeasurableSet S) :
    P.real {ω | runningKthOrderStat Z k n ω ∈ A ∧ strictlyUpperOrderStatVec Z k n ω ∈ S} =
      ∫ u in A,
        ((Measure.pi fun _ : Fin (k - 1) ↦ cond (P.map (Z 0)) (Set.Ioi u)).map
          (sortTuple (k - 1))).real S
          ∂(P.map (runningKthOrderStat Z k n)) := by
  have hident : ∀ j, IdentDistrib (Z j) (Z 0) P P := fun j ↦
    { aemeasurable_fst := (hmeas j).aemeasurable
      aemeasurable_snd := (hmeas 0).aemeasurable
      map_eq := (hlaw j).map_eq.trans (hlaw 0).map_eq.symm }
  have hmap0 : P.map (Z 0) = TauCeti.Probability.uniformMeasure 0 1 := (hlaw 0).map_eq
  let _ : NullSingletonClass (P.map (Z 0)) := by
    rw [hmap0, TauCeti.Probability.uniformMeasure_eq_withDensity]
    infer_instance
  have hA_lt : A ⊆ {u | cdf (P.map (Z 0)) u < 1} := by
    intro u huA
    have hu : u ∈ Set.Ioo (0 : ℝ) 1 := hA_sub huA
    rw [Set.mem_ofPred_eq, hmap0, TauCeti.Probability.cdf_uniformMeasure zero_lt_one u]
    have h1 : ¬ u ≤ 0 := not_le.mpr hu.1
    have h2 : ¬ 1 ≤ u := not_le.mpr hu.2
    simp [h1, h2, hu.2]
  have hthr_fun : runningKthOrderStat Z k n = thresholdOrderStat Z n (k - 1) :=
    funext fun ω ↦ runningKthOrderStat_eq_thresholdOrderStat Z hk hkn ω
  rw [hthr_fun, strictlyUpperOrderStatVec_def]
  exact measureReal_threshold_and_upperOrderStats_eq_integral
    hindep hident hmeas (by omega : k - 1 < n) hA hA_lt hS

/-- **Lemma 3.4 (`\label{lem:conditional-upper-uniform-order-stats}`, explicit
$\text{Uniform}(u, 1)$ form)**:
In Lemma 3.4, the conditional measure `cond (P.map (Z 0)) (Set.Ioi u)` equals
`TauCeti.Probability.uniformMeasure u 1` for every $u \in A \subseteq (0, 1)$. -/
theorem measureReal_runningUniform_and_strictlyUpper_eq_integral_uniformMeasure
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {Z : ℕ → Ω → ℝ} (hindep : iIndepFun Z P)
    (hlaw : ∀ j, HasLaw (Z j) (TauCeti.Probability.uniformMeasure 0 1) P)
    (hmeas : ∀ j, Measurable (Z j)) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_sub : A ⊆ Set.Ioo (0 : ℝ) 1)
    {S : Set (Fin (k - 1) → ℝ)} (hS : MeasurableSet S) :
    P.real {ω | runningKthOrderStat Z k n ω ∈ A ∧ strictlyUpperOrderStatVec Z k n ω ∈ S} =
      ∫ u in A,
        ((Measure.pi fun _ : Fin (k - 1) ↦ TauCeti.Probability.uniformMeasure u 1).map
          (sortTuple (k - 1))).real S
          ∂(P.map (runningKthOrderStat Z k n)) := by
  rw [measureReal_runningUniform_and_strictlyUpper_eq_integral hindep hlaw hmeas hk hkn hA
    hA_sub hS]
  refine setIntegral_congr_fun hA fun u huA ↦ ?_
  rw [(hlaw 0).map_eq, cond_uniformMeasure_zero_one_Ioi (hA_sub huA)]

/-! ### 3. Lemma 3.5: Conditional Upper Order Statistics on the Original Scale -/

/-- Quantile order-statistic identity (Lemma 3.5 proof, lines 401–404):
since the generalized inverse $Q = \mu.\text{quantile}$ is non-decreasing on $(0, 1)$, it commutes
with order statistics for any sample $Z : \text{Fin } n \to (0, 1)$. -/
theorem orderStatistic_quantile_eq {n : ℕ} (μ : Measure ℝ) {Z : Fin n → ℝ}
    (hZ : ∀ j : Fin n, Z j ∈ Set.Ioo (0 : ℝ) 1) (r : Fin n) :
    TauCeti.orderStatistic r (fun j ↦ μ.quantile (Z j)) =
      μ.quantile (TauCeti.orderStatistic r Z) :=
  TauCeti.orderStatistic_comp_of_monotoneOn μ.quantile μ.monotoneOn_quantile hZ r

/-- **Lemma 3.5 (`\label{lem:conditional-upper-order-stats}`)**:
For i.i.d. observations $X_0, X_1, \dots$ with continuous common distribution function
$F = \text{cdf }(P.\text{map }(X_0))$ and $1 \le k \le n$, conditionally on $U_n = x$ (for $x$ with
$F(x) < 1$), the random vector $(X_{n-k+2:n}, \dots, X_{n:n})$ has the same distribution as the
order statistics of $k - 1$ independent random variables with distribution function $F_x$
(`cond (P.map (X 0)) (Set.Ioi x)`). -/
theorem measureReal_runningKthOrderStat_and_strictlyUpper_eq_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_lt : A ⊆ {x | cdf (P.map (X 0)) x < 1})
    {S : Set (Fin (k - 1) → ℝ)} (hS : MeasurableSet S) :
    P.real {ω | runningKthOrderStat X k n ω ∈ A ∧ strictlyUpperOrderStatVec X k n ω ∈ S} =
      ∫ x in A,
        ((Measure.pi fun _ : Fin (k - 1) ↦ cond (P.map (X 0)) (Set.Ioi x)).map
          (sortTuple (k - 1))).real S
          ∂(P.map (runningKthOrderStat X k n)) := by
  let _ : NullSingletonClass (P.map (X 0)) :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff (P.map (X 0)) x).mp hcont.continuousAt⟩
  have hthr_fun : runningKthOrderStat X k n = thresholdOrderStat X n (k - 1) :=
    funext fun ω ↦ runningKthOrderStat_eq_thresholdOrderStat X hk hkn ω
  rw [hthr_fun, strictlyUpperOrderStatVec_def]
  exact measureReal_threshold_and_upperOrderStats_eq_integral
    hindep hident hmeas (by omega : k - 1 < n) hA hA_lt hS

private lemma runningKthOrderStat_le_of_le {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) (ω : Ω) :
    runningKthOrderStat X k m ω ≤ runningKthOrderStat X k n ω := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    exact ih.trans (runningKthOrderStat_le_add_one X hk (hkm.trans hmn) ω)

/-- For every $m \in \{k, \dots, n\}$, $U_m(\omega)$ equals the $(m - k + 1)$-th order statistic of
the prefix $(X_0(\omega), \dots, X_{m-1}(\omega))$ truncated above at $U_n(\omega)$. -/
theorem runningKthOrderStat_eq_orderStatistic_min {Ω : Type*} (X : ℕ → Ω → ℝ)
    {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) (hmn : m ≤ n) (ω : Ω) :
    runningKthOrderStat X k m ω =
      TauCeti.orderStatistic ⟨m - k, by omega⟩
        (fun j : Fin m ↦ min (X j ω) (runningKthOrderStat X k n ω)) := by
  have hmono : Monotone (fun z : ℝ ↦ min z (runningKthOrderStat X k n ω)) :=
    fun _ _ h ↦ min_le_min_right _ h
  have hcomp := TauCeti.orderStatistic_comp_of_monotone
    (fun z : ℝ ↦ min z (runningKthOrderStat X k n ω)) hmono ⟨m - k, by omega⟩
    (fun j : Fin m ↦ X j ω)
  dsimp only [Function.comp_def] at hcomp
  rw [hcomp, ← runningKthOrderStat_eq_orderStatistic X hk hkm ω,
    min_eq_left (runningKthOrderStat_le_of_le X hk hkm hmn ω)]

/-! #### Natural-Filtration Chamber Decomposition for Lemma 3.5 and Theorem 3.6 -/

private lemma measure_Ioi_ne_zero_of_cdf_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ] {q : ℝ}
    (hq : cdf μ q < 1) : μ (Set.Ioi q) ≠ 0 := by
  intro h0
  have hr : μ.real (Set.Ioi q) = 0 := by simp [measureReal_def, h0]
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf] at hr
  linarith

theorem measure_Ioi_eq_zero_of_not_cdf_lt_one {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {q : ℝ} (hq : ¬ cdf μ q < 1) : μ (Set.Ioi q) = 0 := by
  have h1 : cdf μ q = 1 := le_antisymm (cdf_le_one μ q) (not_lt.mp hq)
  have hr : μ.real (Set.Ioi q) = 0 := by
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, h1, sub_self]
  exact (measureReal_eq_zero_iff).mp hr

private def splitFinEquiv (m r : ℕ) :
    (Fin (m + 1 + r) → ℝ) ≃ ((Fin m → ℝ) × ℝ) × (Fin r → ℝ) where
  toFun y :=
    ((fun i : Fin m ↦ y ⟨i.1, by omega⟩, y ⟨m, by omega⟩),
      fun j : Fin r ↦ y ⟨m + 1 + j.1, by omega⟩)
  invFun z l :=
    if h1 : l.1 < m then z.1.1 ⟨l.1, h1⟩
    else if _ : l.1 = m then z.1.2
    else z.2 ⟨l.1 - (m + 1), by omega⟩
  left_inv y := by
    funext l
    by_cases h1 : l.1 < m
    · simp [h1]
    · by_cases h2 : l.1 = m
      · have hl : (⟨m, by omega⟩ : Fin (m + 1 + r)) = l := Fin.ext h2.symm
        simp [h2, hl]
      · simp [h1, h2, show m + 1 + (l.1 - (m + 1)) = l.1 by omega]
  right_inv z := by
    rcases z with ⟨⟨u, q⟩, v⟩
    refine Prod.ext (Prod.ext (funext fun i ↦ by simp [i.isLt]) (by simp)) (funext fun j ↦ ?_)
    simp [show ¬ m + 1 + j.1 < m by omega, show m + 1 + j.1 ≠ m by omega,
      show m + 1 + j.1 - (m + 1) = j.1 by omega]

private def splitFinMeasurableEquiv (m r : ℕ) :
    (Fin (m + 1 + r) → ℝ) ≃ᵐ ((Fin m → ℝ) × ℝ) × (Fin r → ℝ) where
  toEquiv := splitFinEquiv m r
  measurable_toFun :=
    ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
      (measurable_pi_apply _)).prodMk (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
  measurable_invFun := measurable_pi_iff.mpr fun l ↦ by
    dsimp [splitFinEquiv]
    split_ifs
    · exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_fst)
    · exact measurable_snd.comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

private lemma strictMono_splitFin_iff (m r : ℕ) (y : Fin (m + 1 + r) → ℝ) :
    StrictMono y ↔
      (StrictMono (splitFinMeasurableEquiv m r y).1.1 ∧
          ∀ i : Fin m, (splitFinMeasurableEquiv m r y).1.1 i <
            (splitFinMeasurableEquiv m r y).1.2) ∧
        (StrictMono (splitFinMeasurableEquiv m r y).2 ∧
          ∀ j : Fin r, (splitFinMeasurableEquiv m r y).1.2 <
            (splitFinMeasurableEquiv m r y).2 j) := by
  change StrictMono y ↔
    (StrictMono (fun i : Fin m ↦ y ⟨i.1, by omega⟩) ∧
        ∀ i : Fin m, y ⟨i.1, by omega⟩ < y ⟨m, by omega⟩) ∧
      (StrictMono (fun j : Fin r ↦ y ⟨m + 1 + j.1, by omega⟩) ∧
        ∀ j : Fin r, y ⟨m, by omega⟩ < y ⟨m + 1 + j.1, by omega⟩)
  refine ⟨fun hy ↦ ⟨⟨fun _ _ h ↦ hy (Fin.mk_lt_mk.mpr h),
      fun i ↦ hy (Fin.mk_lt_mk.mpr i.isLt)⟩,
    ⟨fun _ _ h ↦ hy (Fin.mk_lt_mk.mpr (by omega)),
      fun _ ↦ hy (Fin.mk_lt_mk.mpr (by omega))⟩⟩, ?_⟩
  rintro ⟨⟨hlo, hlo_lt⟩, ⟨hhi, hhi_gt⟩⟩ a b hab
  have hab' : a.1 < b.1 := hab
  have ha_lt : a.1 < m + 1 + r := a.isLt
  have hb_lt : b.1 < m + 1 + r := b.isLt
  by_cases ha : a.1 < m
  · by_cases hb : b.1 < m
    · exact hlo (a := ⟨a.1, ha⟩) (b := ⟨b.1, hb⟩) hab'
    · by_cases hbm : b.1 = m
      · simpa only [← (Fin.ext hbm : b = ⟨m, by omega⟩)] using hlo_lt ⟨a.1, ha⟩
      · have hb_eq : b = ⟨m + 1 + (b.1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
        simpa only [← hb_eq] using (hlo_lt ⟨a.1, ha⟩).trans (hhi_gt ⟨b.1 - (m + 1), by omega⟩)
  · by_cases ham : a.1 = m
    · have ha_eq : a = ⟨m, by omega⟩ := Fin.ext ham
      have hb_eq : b = ⟨m + 1 + (b.1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
      simpa only [← ha_eq, ← hb_eq] using hhi_gt ⟨b.1 - (m + 1), by omega⟩
    · have ha_eq : a = ⟨m + 1 + (a.1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
      have hb_eq : b = ⟨m + 1 + (b.1 - (m + 1)), by omega⟩ := Fin.ext (by dsimp; omega)
      simpa only [← ha_eq, ← hb_eq] using
        hhi (a := ⟨a.1 - (m + 1), by omega⟩) (b := ⟨b.1 - (m + 1), by omega⟩)
          (Fin.mk_lt_mk.mpr (by omega))

private lemma measurePreserving_splitFin (μ : Measure ℝ) [IsProbabilityMeasure μ] (m r : ℕ) :
    MeasurePreserving (splitFinMeasurableEquiv m r)
      (Measure.pi fun _ : Fin (m + 1 + r) ↦ μ)
      (((Measure.pi fun _ : Fin m ↦ μ).prod μ).prod (Measure.pi fun _ : Fin r ↦ μ)) := by
  refine ⟨(splitFinMeasurableEquiv m r).measurable, ?_⟩
  let e₁ : Fin (m + 1 + r) ≃ (Fin m ⊕ Unit) ⊕ Fin r :=
    { toFun := fun l ↦
        if h1 : l.1 < m then Sum.inl (Sum.inl ⟨l.1, h1⟩)
        else if _ : l.1 = m then Sum.inl (Sum.inr ())
        else Sum.inr ⟨l.1 - (m + 1), by omega⟩
      invFun := fun s ↦ match s with
        | Sum.inl (Sum.inl i) => ⟨i.1, by omega⟩
        | Sum.inl (Sum.inr ()) => ⟨m, by omega⟩
        | Sum.inr j => ⟨m + 1 + j.1, by omega⟩
      left_inv := fun l ↦ by
        by_cases h1 : l.1 < m
        · simp [h1]
        · by_cases h2 : l.1 = m
          · simp [h2, (Fin.ext h2.symm : (⟨m, by omega⟩ : Fin (m + 1 + r)) = l)]
          · ext; simp [h1, h2]; omega
      right_inv := fun s ↦ by
        rcases s with (i | ⟨⟩) | j
        · simp [i.isLt]
        · simp
        · simp [show ¬ m + 1 + j.1 < m by omega, show m + 1 + j.1 ≠ m by omega,
            show m + 1 + j.1 - (m + 1) = j.1 by omega] }
  let mp₁ := measurePreserving_piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin r ↦ μ) e₁
  let mp₂ := measurePreserving_sumPiEquivProdPi (fun _ : (Fin m ⊕ Unit) ⊕ Fin r ↦ μ)
  let mp₃ := measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ μ)
  let mp₄ := measurePreserving_funUnique μ Unit
  let mp_left := ((MeasurePreserving.id (Measure.pi fun _ : Fin m ↦ μ)).prod mp₄).comp mp₃
  let mp_all := (mp_left.prod (MeasurePreserving.id (Measure.pi fun _ : Fin r ↦ μ))).comp
    (mp₂.comp mp₁)
  have hfun : (splitFinMeasurableEquiv m r : (Fin (m + 1 + r) → ℝ) → _) =
      Prod.map (Prod.map id (MeasurableEquiv.funUnique Unit ℝ) ∘
        MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Unit ↦ ℝ)) id ∘
      MeasurableEquiv.sumPiEquivProdPi (fun _ : (Fin m ⊕ Unit) ⊕ Fin r ↦ ℝ) ∘
      MeasurableEquiv.piCongrLeft (fun _ : (Fin m ⊕ Unit) ⊕ Fin r ↦ ℝ) e₁ := by
    funext y
    refine Prod.ext (Prod.ext (funext fun i ↦ ?_) ?_) (funext fun j ↦ ?_)
    · dsimp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
        MeasurableEquiv.funUnique]
      change y ⟨i.1, by omega⟩ = _
      simpa [e₁] using (Equiv.piCongrLeft_apply_apply
        (fun _ : (Fin m ⊕ Unit) ⊕ Fin r ↦ ℝ) e₁ y (e₁.symm (Sum.inl (Sum.inl i)))).symm
    · dsimp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
        MeasurableEquiv.funUnique]
      change y ⟨m, by omega⟩ = _
      simpa [e₁] using (Equiv.piCongrLeft_apply_apply
        (fun _ : (Fin m ⊕ Unit) ⊕ Fin r ↦ ℝ) e₁ y (e₁.symm (Sum.inl (Sum.inr ())))).symm
    · dsimp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft,
        MeasurableEquiv.funUnique]
      change y ⟨m + 1 + j.1, by omega⟩ = _
      simpa [e₁, show ¬ m + 1 + j.1 < m by omega, show m + 1 + j.1 ≠ m by omega] using
        (Equiv.piCongrLeft_apply_apply
          (fun _ : (Fin m ⊕ Unit) ⊕ Fin r ↦ ℝ) e₁ y (e₁.symm (Sum.inr j))).symm
  rw [hfun]
  exact mp_all.map_eq

private lemma pi_cond_Ioi_eq_smul_restrict (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℕ)
    (q : ℝ) :
    (Measure.pi fun _ : Fin r ↦ cond μ (Set.Ioi q)) =
      ((μ (Set.Ioi q))⁻¹ ^ r) •
        (Measure.pi fun _ : Fin r ↦ μ).restrict (Set.univ.pi fun _ : Fin r ↦ Set.Ioi q) := by
  let _ : IsFiniteMeasure (cond μ (Set.Ioi q)) := by
    by_cases h0 : μ (Set.Ioi q) = 0
    · rw [cond_eq_zero_of_meas_eq_zero h0]; infer_instance
    · let _ := cond_isProbabilityMeasure h0; infer_instance
  refine Measure.pi_eq (μ := fun _ : Fin r ↦ cond μ (Set.Ioi q)) fun s hs ↦ ?_
  have hinter : Set.univ.pi s ∩ Set.univ.pi (fun _ : Fin r ↦ Set.Ioi q) =
      Set.univ.pi (fun i ↦ Set.Ioi q ∩ s i) := by ext x; simp [and_comm, forall_and]
  rw [smul_apply, Measure.restrict_apply (MeasurableSet.univ_pi hs), hinter, Measure.pi_pi,
    smul_eq_mul, show (μ (Set.Ioi q))⁻¹ ^ r = ∏ _ : Fin r, (μ (Set.Ioi q))⁻¹ by simp,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ (cond_apply measurableSet_Ioi μ (s i)).symm

private lemma map_sortTuple_pi (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (r : ℕ) :
    (Measure.pi fun _ : Fin r ↦ μ).map (sortTuple r) =
      r.factorial • (Measure.pi fun _ : Fin r ↦ μ).restrict {v : Fin r → ℝ | StrictMono v} := by
  rw [show sortTuple r = fun x i ↦ TauCeti.orderStatistic i x from
    funext fun x ↦ sortTuple_def r x]
  exact TauCeti.Probability.map_orderStatistics_pi

private lemma upper_chamber_eq_mul_sorted_cond (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (r : ℕ) {q : ℝ} (hq : cdf μ q < 1) {S : Set (Fin r → ℝ)}
    (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin r ↦ μ)
        (S ∩ {v : Fin r → ℝ | StrictMono v ∧ ∀ j : Fin r, q < v j}) =
      ((r.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ r) *
        ((Measure.pi fun _ : Fin r ↦ cond μ (Set.Ioi q)).map (sortTuple r)) S := by
  let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi hq
  let _ : NullSingletonClass (cond μ (Set.Ioi q)) := nullSingletonClass_cond_Ioi μ q
  have hpow0 : μ (Set.Ioi q) ^ r ≠ 0 := pow_ne_zero r (measure_Ioi_ne_zero_of_cdf_lt_one hq)
  have hpow_top : μ (Set.Ioi q) ^ r ≠ ⊤ := ENNReal.pow_ne_top (measure_ne_top μ _)
  have hfac0 : (r.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfac_top : (r.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hset : S ∩ {v : Fin r → ℝ | StrictMono v} ∩ (Set.univ.pi fun _ : Fin r ↦ Set.Ioi q) =
      S ∩ {v : Fin r → ℝ | StrictMono v ∧ ∀ j : Fin r, q < v j} := by
    ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioi]; tauto
  rw [map_sortTuple_pi, smul_apply, Measure.restrict_apply hS, pi_cond_Ioi_eq_smul_restrict,
    smul_apply, Measure.restrict_apply (hS.inter TauCeti.measurableSet_setOf_strictMono), hset,
    nsmul_eq_mul, smul_eq_mul]
  have hcancel : (r.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ r *
      (r.factorial : ℝ≥0∞) * (μ (Set.Ioi q))⁻¹ ^ r = 1 := by
    rw [mul_assoc ((r.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ r),
      ← ENNReal.inv_pow, mul_comm (r.factorial : ℝ≥0∞), ← mul_assoc,
      mul_assoc ((r.factorial : ℝ≥0∞)⁻¹), ENNReal.mul_inv_cancel hpow0 hpow_top, mul_one,
      ENNReal.inv_mul_cancel hfac0 hfac_top]
  rw [← mul_assoc, ← mul_assoc, hcancel, one_mul]

private lemma upper_chamber_univ (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (r : ℕ) {q : ℝ} (hq : cdf μ q < 1) :
    (Measure.pi fun _ : Fin r ↦ μ)
        {v : Fin r → ℝ | StrictMono v ∧ ∀ j : Fin r, q < v j} =
      (r.factorial : ℝ≥0∞)⁻¹ * μ (Set.Ioi q) ^ r := by
  let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi hq
  have _ : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin r ↦ cond μ (Set.Ioi q)).map (sortTuple r)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_sortTuple r).aemeasurable).mpr inferInstance
  simpa only [Set.univ_inter, measure_univ, mul_one] using
    upper_chamber_eq_mul_sorted_cond μ r hq MeasurableSet.univ

private lemma upper_chamber_eq_zero_of_not_cdf_lt_one (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {r : ℕ} (hr : 1 ≤ r) {q : ℝ} (hq : ¬ cdf μ q < 1) (S : Set (Fin r → ℝ)) :
    (Measure.pi fun _ : Fin r ↦ μ)
      (S ∩ {v : Fin r → ℝ | StrictMono v ∧ ∀ j : Fin r, q < v j}) = 0 := by
  refine measure_mono_null (t := Set.univ.pi fun _ : Fin r ↦ Set.Ioi q)
    (fun v hv i _ ↦ hv.2.2 i) ?_
  rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    measure_Ioi_eq_zero_of_not_cdf_lt_one hq, zero_pow (by omega)]

private lemma upper_chamber_eq_univ_mul_sorted_cond (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (r : ℕ) (q : ℝ) {S : Set (Fin r → ℝ)} (hS : MeasurableSet S) :
    (Measure.pi fun _ : Fin r ↦ μ)
        (S ∩ {v : Fin r → ℝ | StrictMono v ∧ ∀ j : Fin r, q < v j}) =
      (Measure.pi fun _ : Fin r ↦ μ)
        {v : Fin r → ℝ | StrictMono v ∧ ∀ j : Fin r, q < v j} *
      ((Measure.pi fun _ : Fin r ↦ cond μ (Set.Ioi q)).map (sortTuple r)) S := by
  by_cases hq : cdf μ q < 1
  · rw [upper_chamber_eq_mul_sorted_cond μ r hq hS, upper_chamber_univ μ r hq]
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hchamber : {v : Fin 0 → ℝ | StrictMono v ∧ ∀ j : Fin 0, q < v j} = Set.univ := by
        ext v; simp [StrictMono]
      have hsort : sortTuple 0 = (id : (Fin 0 → ℝ) → (Fin 0 → ℝ)) :=
        funext fun v ↦ Subsingleton.elim _ _
      have hpi_eq : (Measure.pi fun _ : Fin 0 ↦ cond μ (Set.Ioi q)) =
          (Measure.pi fun _ : Fin 0 ↦ μ) := by
        let _ : IsFiniteMeasure (cond μ (Set.Ioi q)) := by
          rw [cond_eq_zero_of_meas_eq_zero (measure_Ioi_eq_zero_of_not_cdf_lt_one hq)]
          infer_instance
        refine Measure.pi_eq fun s _ ↦ by rw [Measure.pi_pi]; simp
      rw [hchamber, Set.inter_univ, measure_univ, one_mul, hsort, Measure.map_id, hpi_eq]
    · rw [upper_chamber_eq_zero_of_not_cdf_lt_one μ hr hq S,
        show (Measure.pi fun _ : Fin r ↦ μ)
          {v : Fin r → ℝ | StrictMono v ∧ ∀ j : Fin r, q < v j} = 0 by
          simpa only [Set.univ_inter] using
            upper_chamber_eq_zero_of_not_cdf_lt_one μ hr hq Set.univ,
        zero_mul]

private lemma measurable_upperSliceMass (μ : Measure ℝ) [IsProbabilityMeasure μ] (r : ℕ)
    {U : Set (ℝ × (Fin r → ℝ))} (hU : MeasurableSet U) :
    Measurable fun q : ℝ ↦ (Measure.pi fun _ : Fin r ↦ μ)
      {v : Fin r → ℝ | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin r, q < v j} := by
  let S_hi : Set (ℝ × (Fin r → ℝ)) := {p | StrictMono p.2 ∧ ∀ j : Fin r, p.1 < p.2 j}
  have hS_hi : MeasurableSet S_hi := by
    rw [show S_hi = (Prod.snd ⁻¹' {x : Fin r → ℝ | StrictMono x}) ∩
        ⋂ j : Fin r, {p : ℝ × (Fin r → ℝ) | p.1 < p.2 j} by ext p; simp [S_hi]]
    exact (TauCeti.measurableSet_setOf_strictMono.preimage measurable_snd).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
  have hU' : MeasurableSet (U ∩ S_hi) := hU.inter hS_hi
  have hEq : (fun q : ℝ ↦ (Measure.pi fun _ : Fin r ↦ μ)
      {v : Fin r → ℝ | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin r, q < v j}) =
      fun q ↦ ∫⁻ v, (U ∩ S_hi).indicator 1 (q, v) ∂(Measure.pi fun _ : Fin r ↦ μ) := by
    funext q
    rw [← show Prod.mk q ⁻¹' (U ∩ S_hi) =
        {v | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin r, q < v j} from rfl,
      ← lintegral_indicator_one (hU'.preimage measurable_prodMk_left)]
    rfl
  rw [hEq]
  exact (measurable_const.indicator hU').lintegral_prod_right'

/-- Measurability of the conditional upper order-statistic slice probability
$q \mapsto \mathbb{P}((Y_{(1)}, \dots, Y_{(r)}) \in U_q)$ where $Y_1, \dots, Y_r$ are i.i.d.
from `cond μ (Set.Ioi q)`. -/
theorem measurable_sortedCondSlice (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (r : ℕ) {U : Set (ℝ × (Fin r → ℝ))} (hU : MeasurableSet U) :
    Measurable fun q : ℝ ↦
      ((Measure.pi fun _ : Fin r ↦ cond μ (Set.Ioi q)).map (sortTuple r))
        {v : Fin r → ℝ | (q, v) ∈ U} := by
  let kernelMeas : ℝ → ℝ≥0∞ := fun q ↦
    (r.factorial : ℝ≥0∞) * (μ (Set.Ioi q))⁻¹ ^ r *
      (Measure.pi fun _ : Fin r ↦ μ)
        {v : Fin r → ℝ | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin r, q < v j}
  have hkernelMeas : Measurable kernelMeas := by
    have hIoi_meas : Measurable (fun q : ℝ ↦ μ (Set.Ioi q)) :=
      (show Antitone (fun q : ℝ ↦ μ (Set.Ioi q)) from fun _ _ hq ↦
        measure_mono (Set.Ioi_subset_Ioi hq)).measurable
    exact (measurable_const.mul ((hIoi_meas.inv).pow_const r)).mul
      (measurable_upperSliceMass μ r hU)
  suffices hEq : (fun q : ℝ ↦
      ((Measure.pi fun _ : Fin r ↦ cond μ (Set.Ioi q)).map (sortTuple r))
        {v : Fin r → ℝ | (q, v) ∈ U}) = kernelMeas by rwa [hEq]
  funext q
  have hUq : MeasurableSet {v : Fin r → ℝ | (q, v) ∈ U} := hU.preimage measurable_prodMk_left
  by_cases hq : cdf μ q < 1
  · let _ : IsProbabilityMeasure (cond μ (Set.Ioi q)) := isProbabilityMeasure_cond_Ioi hq
    let _ : NullSingletonClass (cond μ (Set.Ioi q)) := nullSingletonClass_cond_Ioi μ q
    have hset : {v : Fin r → ℝ | (q, v) ∈ U} ∩ {v : Fin r → ℝ | StrictMono v} ∩
        (Set.univ.pi fun _ : Fin r ↦ Set.Ioi q) =
        {v : Fin r → ℝ | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin r, q < v j} := by
      ext v; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Ioi]; tauto
    dsimp only [kernelMeas]
    rw [map_sortTuple_pi, smul_apply, Measure.restrict_apply hUq, pi_cond_Ioi_eq_smul_restrict,
      smul_apply, Measure.restrict_apply (hUq.inter TauCeti.measurableSet_setOf_strictMono), hset,
      nsmul_eq_mul, smul_eq_mul, ← mul_assoc]
  · rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hchamber : {v : Fin 0 → ℝ | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin 0, q < v j} =
          {v : Fin 0 → ℝ | (q, v) ∈ U} := by ext v; simp [StrictMono]
      have hsort : sortTuple 0 = (id : (Fin 0 → ℝ) → (Fin 0 → ℝ)) :=
        funext fun v ↦ Subsingleton.elim _ _
      have hpi_eq : (Measure.pi fun _ : Fin 0 ↦ cond μ (Set.Ioi q)) =
          (Measure.pi fun _ : Fin 0 ↦ μ) := by
        let _ : IsFiniteMeasure (cond μ (Set.Ioi q)) := by
          rw [cond_eq_zero_of_meas_eq_zero (measure_Ioi_eq_zero_of_not_cdf_lt_one hq)]
          infer_instance
        refine Measure.pi_eq fun s _ ↦ by rw [Measure.pi_pi]; simp
      dsimp only [kernelMeas]
      rw [Nat.factorial_zero, Nat.cast_one, pow_zero, mul_one, one_mul, hchamber, hsort,
        Measure.map_id, hpi_eq]
    · have hpi0 : (Measure.pi fun _ : Fin r ↦ cond μ (Set.Ioi q)) = 0 := by
        rw [cond_eq_zero_of_meas_eq_zero (measure_Ioi_eq_zero_of_not_cdf_lt_one hq)]
        refine Measure.pi_eq fun s _ ↦ by simp [zero_pow (by omega : r ≠ 0)]
      have hset0 : {v : Fin r → ℝ | (q, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin r, q < v j} =
          {v | (q, v) ∈ U} ∩ {v | StrictMono v ∧ ∀ j : Fin r, q < v j} := rfl
      dsimp only [kernelMeas]
      rw [hpi0, Measure.map_zero, FunLike.coe_zero, Pi.zero_apply, hset0,
        upper_chamber_eq_zero_of_not_cdf_lt_one μ hr hq {v | (q, v) ∈ U}, mul_zero]

private noncomputable def tupleThr (m r : ℕ) (x : Fin (m + 1 + r) → ℝ) : ℝ :=
  TauCeti.orderStatistic ⟨m, by omega⟩ x

private noncomputable def tupleUpper (m r : ℕ) (x : Fin (m + 1 + r) → ℝ) : Fin r → ℝ :=
  fun j ↦ TauCeti.orderStatistic ⟨m + 1 + j.1, by omega⟩ x

private noncomputable def tupleTrunc (m r : ℕ) (x : Fin (m + 1 + r) → ℝ) :
    Fin (m + 1 + r) → ℝ :=
  fun j ↦ min (x j) (tupleThr m r x)

private def truncFromLo (m r : ℕ) (σ : Equiv.Perm (Fin (m + 1 + r)))
    (p : (Fin m → ℝ) × ℝ) : Fin (m + 1 + r) → ℝ :=
  fun j ↦ if h : (σ.symm j).1 < m then p.1 ⟨(σ.symm j).1, h⟩ else p.2

private lemma measurable_tupleThr (m r : ℕ) : Measurable (tupleThr m r) :=
  TauCeti.measurable_orderStatistic ⟨m, by omega⟩

private lemma measurable_tupleUpper (m r : ℕ) : Measurable (tupleUpper m r) :=
  measurable_pi_iff.mpr fun j ↦ TauCeti.measurable_orderStatistic ⟨m + 1 + j.1, by omega⟩

private lemma measurable_tupleTrunc (m r : ℕ) : Measurable (tupleTrunc m r) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).min (measurable_tupleThr m r)

private lemma measurable_truncFromLo (m r : ℕ) (σ : Equiv.Perm (Fin (m + 1 + r))) :
    Measurable (truncFromLo m r σ) := by
  refine measurable_pi_iff.mpr fun j ↦ ?_
  dsimp [truncFromLo]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact measurable_snd

private lemma tuple_on_chamber (m r : ℕ) (σ : Equiv.Perm (Fin (m + 1 + r)))
    {x : Fin (m + 1 + r) → ℝ} (hx : StrictMono (x ∘ σ)) :
    tupleThr m r x = (splitFinMeasurableEquiv m r (x ∘ σ)).1.2 ∧
      tupleUpper m r x = (splitFinMeasurableEquiv m r (x ∘ σ)).2 ∧
      tupleTrunc m r x = truncFromLo m r σ (splitFinMeasurableEquiv m r (x ∘ σ)).1 := by
  have hord (i : Fin (m + 1 + r)) : TauCeti.orderStatistic i x = (x ∘ σ) i := by
    rw [TauCeti.orderStatistic_def]
    exact congrFun (Tuple.unique_monotone (Tuple.monotone_sort x) hx.monotone) i
  have hthr : tupleThr m r x = (splitFinMeasurableEquiv m r (x ∘ σ)).1.2 :=
    hord ⟨m, by omega⟩
  have hup : tupleUpper m r x = (splitFinMeasurableEquiv m r (x ∘ σ)).2 :=
    funext fun j ↦ hord ⟨m + 1 + j.1, by omega⟩
  refine ⟨hthr, hup, ?_⟩
  funext j
  change min (x j) (tupleThr m r x) =
    if h : (σ.symm j).1 < m then (x ∘ σ) ⟨(σ.symm j).1, by omega⟩ else (x ∘ σ) ⟨m, by omega⟩
  rw [hthr]
  change min (x j) ((x ∘ σ) ⟨m, by omega⟩) = _
  have hxj : x j = (x ∘ σ) (σ.symm j) := by simp
  rw [hxj]
  split_ifs with h
  · have hlt : (x ∘ σ) (σ.symm j) < (x ∘ σ) ⟨m, by omega⟩ := hx (Fin.mk_lt_mk.mpr h)
    rw [min_eq_left hlt.le]
  · have hle : (x ∘ σ) ⟨m, by omega⟩ ≤ (x ∘ σ) (σ.symm j) :=
      hx.monotone (Fin.le_def.mpr (not_lt.mp h))
    rw [min_eq_right hle]

private lemma chamber_setLIntegral_tupleTrunc (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (m r : ℕ) (σ : Equiv.Perm (Fin (m + 1 + r)))
    {B : Set (Fin (m + 1 + r) → ℝ)} (hB : MeasurableSet B)
    {U : Set (ℝ × (Fin r → ℝ))} (hU : MeasurableSet U)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x in {x : Fin (m + 1 + r) → ℝ | StrictMono (x ∘ σ)} ∩
        {x | tupleTrunc m r x ∈ B ∧ (tupleThr m r x, tupleUpper m r x) ∈ U},
        f (tupleThr m r x) ∂(Measure.pi fun _ : Fin (m + 1 + r) ↦ μ) =
      ∫⁻ p in {p : (Fin m → ℝ) × ℝ | StrictMono p.1 ∧ ∀ i : Fin m, p.1 i < p.2} ∩
          truncFromLo m r σ ⁻¹' B,
        f p.2 * (Measure.pi fun _ : Fin r ↦ μ)
          {v : Fin r → ℝ | (p.2, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin r, p.2 < v j}
        ∂((Measure.pi fun _ : Fin m ↦ μ).prod μ) := by
  let ρm : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ
  let ρr : Measure (Fin r → ℝ) := Measure.pi fun _ : Fin r ↦ μ
  let ρ : Measure (Fin (m + 1 + r) → ℝ) := Measure.pi fun _ : Fin (m + 1 + r) ↦ μ
  let Φ : (Fin (m + 1 + r) → ℝ) → ((Fin m → ℝ) × ℝ) × (Fin r → ℝ) :=
    fun x ↦ splitFinMeasurableEquiv m r (x ∘ σ)
  have hperm : MeasurePreserving (fun x : Fin (m + 1 + r) → ℝ ↦ x ∘ σ) ρ ρ := by
    convert measurePreserving_piCongrLeft (fun _ : Fin (m + 1 + r) ↦ μ) σ.symm using 1
    funext x i
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  have hΦ : MeasurePreserving Φ ρ ((ρm.prod μ).prod ρr) :=
    (measurePreserving_splitFin μ m r).comp hperm
  let S_lo : Set ((Fin m → ℝ) × ℝ) := {p | StrictMono p.1 ∧ ∀ i : Fin m, p.1 i < p.2}
  let S_hi : Set (ℝ × (Fin r → ℝ)) := {p | StrictMono p.2 ∧ ∀ j : Fin r, p.1 < p.2 j}
  have hS_lo : MeasurableSet S_lo := by
    have hEq : S_lo = (Prod.fst ⁻¹' {x : Fin m → ℝ | StrictMono x}) ∩
        ⋂ i : Fin m, {p : (Fin m → ℝ) × ℝ | p.1 i < p.2} := by ext p; simp [S_lo]
    rw [hEq]
    exact (TauCeti.measurableSet_setOf_strictMono.preimage measurable_fst).inter
      (MeasurableSet.iInter fun i ↦
        measurableSet_lt ((measurable_pi_apply i).comp measurable_fst) measurable_snd)
  have hS_hi : MeasurableSet S_hi := by
    have hEq : S_hi = (Prod.snd ⁻¹' {x : Fin r → ℝ | StrictMono x}) ∩
        ⋂ j : Fin r, {p : ℝ × (Fin r → ℝ) | p.1 < p.2 j} := by ext p; simp [S_hi]
    rw [hEq]
    exact (TauCeti.measurableSet_setOf_strictMono.preimage measurable_snd).inter
      (MeasurableSet.iInter fun j ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd))
  let A_lo : Set ((Fin m → ℝ) × ℝ) := S_lo ∩ truncFromLo m r σ ⁻¹' B
  have hA_lo : MeasurableSet A_lo := hS_lo.inter (hB.preimage (measurable_truncFromLo m r σ))
  let D : Set (((Fin m → ℝ) × ℝ) × (Fin r → ℝ)) :=
    {z | z.1 ∈ A_lo ∧ (z.1.2, z.2) ∈ U ∩ S_hi}
  have hD : MeasurableSet D :=
    (hA_lo.preimage measurable_fst).inter
      ((hU.inter hS_hi).preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hpre : {x : Fin (m + 1 + r) → ℝ | StrictMono (x ∘ σ)} ∩
      {x | tupleTrunc m r x ∈ B ∧ (tupleThr m r x, tupleUpper m r x) ∈ U} = Φ ⁻¹' D := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, D, A_lo, S_lo, S_hi]
    constructor
    · rintro ⟨hx, htr, hU'⟩
      obtain ⟨hthr, hup, htrunc⟩ := tuple_on_chamber m r σ hx
      have hsplit := (strictMono_splitFin_iff m r (x ∘ σ)).mp hx
      refine ⟨⟨hsplit.1, ?_⟩, ?_, hsplit.2⟩
      · simpa only [Φ, htrunc] using htr
      · simpa only [Φ, hthr, hup] using hU'
    · rintro ⟨⟨hlo, htr⟩, hU', hhi⟩
      have hx : StrictMono (x ∘ σ) := (strictMono_splitFin_iff m r (x ∘ σ)).mpr ⟨hlo, hhi⟩
      obtain ⟨hthr, hup, htrunc⟩ := tuple_on_chamber m r σ hx
      refine ⟨hx, ?_, ?_⟩
      · simpa only [htrunc] using htr
      · simpa only [hthr, hup] using hU'
  have hfun_eq :
      (Φ ⁻¹' D).indicator (fun x ↦ f (tupleThr m r x)) =
        fun x ↦ D.indicator (fun z ↦ f z.1.2) (Φ x) := by
    funext x
    by_cases hx : x ∈ Φ ⁻¹' D
    · have hx_ch : StrictMono (x ∘ σ) := by
        rw [← hpre] at hx
        exact hx.1
      obtain ⟨hthr, _, _⟩ := tuple_on_chamber m r σ hx_ch
      simp [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mp hx), Φ, hthr]
    · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show Φ x ∉ D from hx)]
  have hC_meas : MeasurableSet ({x : Fin (m + 1 + r) → ℝ | StrictMono (x ∘ σ)} ∩
      {x | tupleTrunc m r x ∈ B ∧ (tupleThr m r x, tupleUpper m r x) ∈ U}) := by
    rw [hpre]
    exact hD.preimage hΦ.measurable
  rw [← lintegral_indicator hC_meas]
  simp_rw [hpre, hfun_eq]
  have hmeas_ind : Measurable (D.indicator (fun z : ((Fin m → ℝ) × ℝ) × (Fin r → ℝ) ↦ f z.1.2)) :=
    (hf.comp (measurable_snd.comp measurable_fst)).indicator hD
  rw [hΦ.lintegral_comp hmeas_ind, lintegral_prod _ hmeas_ind.aemeasurable]
  rw [← lintegral_indicator hA_lo]
  refine lintegral_congr fun p ↦ ?_
  by_cases hp : p ∈ A_lo
  · simp only [Set.indicator_of_mem hp]
    let S_p : Set (Fin r → ℝ) :=
      {v : Fin r → ℝ | (p.2, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin r, p.2 < v j}
    have hsec : (fun v : Fin r → ℝ ↦ D.indicator (fun z ↦ f z.1.2) (p, v)) =
        S_p.indicator (fun _ ↦ f p.2) := by
      funext v
      by_cases hv : v ∈ S_p
      · have hD_mem : (p, v) ∈ D := ⟨hp, hv.1, hv.2⟩
        rw [Set.indicator_of_mem hD_mem, Set.indicator_of_mem hv]
      · have hD_not : (p, v) ∉ D := fun h ↦ hv ⟨h.2.1, h.2.2⟩
        rw [Set.indicator_of_notMem hD_not, Set.indicator_of_notMem hv]
    have hsec_meas : MeasurableSet S_p :=
      (hU.inter hS_hi).preimage measurable_prodMk_left
    rw [hsec, lintegral_indicator hsec_meas, setLIntegral_const]
  · simp only [Set.indicator_of_notMem hp]
    have hD_not (v : Fin r → ℝ) : (p, v) ∉ D := fun h ↦ hp h.1
    have hsec0 (v : Fin r → ℝ) : D.indicator (fun z ↦ f z.1.2) (p, v) = 0 :=
      Set.indicator_of_notMem (hD_not v) (fun z ↦ f z.1.2)
    simp_rw [hsec0, lintegral_zero]

private lemma pi_tupleTrunc_and_upper_eq_setLIntegral (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (m r : ℕ)
    {B : Set (Fin (m + 1 + r) → ℝ)} (hB : MeasurableSet B)
    {U : Set (ℝ × (Fin r → ℝ))} (hU : MeasurableSet U) :
    (Measure.pi fun _ : Fin (m + 1 + r) ↦ μ)
        {x | tupleTrunc m r x ∈ B ∧ (tupleThr m r x, tupleUpper m r x) ∈ U} =
      ∫⁻ x in {x | tupleTrunc m r x ∈ B},
        ((Measure.pi fun _ : Fin r ↦ cond μ (Set.Ioi (tupleThr m r x))).map (sortTuple r))
          {v : Fin r → ℝ | (tupleThr m r x, v) ∈ U}
        ∂(Measure.pi fun _ : Fin (m + 1 + r) ↦ μ) := by
  classical
  let ρ : Measure (Fin (m + 1 + r) → ℝ) := Measure.pi fun _ : Fin (m + 1 + r) ↦ μ
  let C : Equiv.Perm (Fin (m + 1 + r)) → Set (Fin (m + 1 + r) → ℝ) :=
    fun σ ↦ {x | StrictMono (x ∘ σ)}
  have hmono : MeasurableSet {x : Fin (m + 1 + r) → ℝ | StrictMono x} :=
    TauCeti.measurableSet_setOf_strictMono
  have hC (σ) : MeasurableSet (C σ) :=
    hmono.preimage (Measurable.of_eval fun i ↦ measurable_pi_apply (σ i))
  have hdis : Pairwise (Disjoint on C) := by
    intro σ τ hστ
    refine disjoint_left.mpr fun x hxσ hxτ ↦ hστ ?_
    have heq := Tuple.unique_monotone hxσ.monotone hxτ.monotone
    have hinj : Injective x := hxσ.injective.of_comp_right σ.surjective
    exact DFunLike.ext _ _ fun i ↦ hinj (congrFun heq i)
  have hcover : ∀ᵐ x ∂ρ, x ∈ ⋃ σ, C σ := by
    have hne : ∀ᵐ x ∂ρ, ∀ i j : Fin (m + 1 + r), i ≠ j → x i ≠ x j := by
      refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
      by_cases hij : i = j
      · exact Filter.Eventually.of_forall fun _ h ↦ (h hij).elim
      · simpa only [Measure.infinitePi_eq_pi] using
          (TauCeti.Probability.ae_eval_ne_eval_infinitePi
            (fun _ : Fin (m + 1 + r) ↦ μ) hij).mono fun _ hx _ ↦ hx
    filter_upwards [hne] with x hx
    refine mem_iUnion.mpr ⟨Tuple.sort x, ?_⟩
    exact (Tuple.monotone_sort x).strictMono_of_injective
      ((injective_iff_pairwise_ne.mpr hx).comp (Tuple.sort x).injective)
  have hpart : ρ = Measure.sum fun σ ↦ ρ.restrict (C σ) := by
    rw [← Measure.restrict_iUnion hdis hC, Measure.restrict_eq_self_of_ae_mem hcover]
  let kernelFun : ℝ → ℝ≥0∞ := fun q ↦
    ((Measure.pi fun _ : Fin r ↦ cond μ (Set.Ioi q)).map (sortTuple r))
      {v : Fin r → ℝ | (q, v) ∈ U}
  have hkernel_meas : Measurable kernelFun := measurable_sortedCondSlice μ r hU
  have hchamber_eq (σ : Equiv.Perm (Fin (m + 1 + r))) :
      ρ (C σ ∩ {x | tupleTrunc m r x ∈ B ∧ (tupleThr m r x, tupleUpper m r x) ∈ U}) =
        ∫⁻ x in C σ ∩ {x | tupleTrunc m r x ∈ B}, kernelFun (tupleThr m r x) ∂ρ := by
    have h1 := chamber_setLIntegral_tupleTrunc μ m r σ hB hU (f := fun _ ↦ 1) measurable_const
    simp only [setLIntegral_one, one_mul] at h1
    have h2 := chamber_setLIntegral_tupleTrunc μ m r σ hB MeasurableSet.univ
      (f := kernelFun) hkernel_meas
    simp only [Set.mem_univ, true_and, and_true] at h2
    change ρ (C σ ∩ {x | tupleTrunc m r x ∈ B ∧ (tupleThr m r x, tupleUpper m r x) ∈ U}) = _ at h1
    change (∫⁻ x in C σ ∩ {x | tupleTrunc m r x ∈ B}, kernelFun (tupleThr m r x) ∂ρ) = _ at h2
    rw [h1, h2]
    refine lintegral_congr fun p ↦ ?_
    have hUq : MeasurableSet {v : Fin r → ℝ | (p.2, v) ∈ U} := hU.preimage measurable_prodMk_left
    have hset : {v : Fin r → ℝ | (p.2, v) ∈ U ∧ StrictMono v ∧ ∀ j : Fin r, p.2 < v j} =
        {v | (p.2, v) ∈ U} ∩ {v : Fin r → ℝ | StrictMono v ∧ ∀ j : Fin r, p.2 < v j} := rfl
    rw [hset, upper_chamber_eq_univ_mul_sorted_cond μ r p.2 hUq, mul_comm]
  have hE1 : MeasurableSet {x : Fin (m + 1 + r) → ℝ |
      tupleTrunc m r x ∈ B ∧ (tupleThr m r x, tupleUpper m r x) ∈ U} :=
    (hB.preimage (measurable_tupleTrunc m r)).inter
      (hU.preimage ((measurable_tupleThr m r).prodMk (measurable_tupleUpper m r)))
  have hE2 : MeasurableSet {x : Fin (m + 1 + r) → ℝ | tupleTrunc m r x ∈ B} :=
    hB.preimage (measurable_tupleTrunc m r)
  change ρ {x | tupleTrunc m r x ∈ B ∧ (tupleThr m r x, tupleUpper m r x) ∈ U} =
    ∫⁻ x in {x | tupleTrunc m r x ∈ B}, kernelFun (tupleThr m r x) ∂ρ
  conv_lhs => rw [hpart]
  conv_rhs => rw [hpart]
  rw [Measure.sum_apply _ hE1, Measure.restrict_sum _ hE2, lintegral_sum_measure]
  refine tsum_congr fun σ ↦ ?_
  rw [Measure.restrict_apply hE1, Set.inter_comm _ (C σ),
    Measure.restrict_restrict hE2, Set.inter_comm _ (C σ), hchamber_eq σ]

/-- **Natural-filtration disintegration of the upper order statistics**
(Lemma 3.5 and Theorem 3.6 proof, lines 524–536):
For i.i.d. observations $X_0, X_1, \dots$ with continuous common CDF, $1 \le k \le n$, any event
$E$ measurable with respect to $\sigma(U_k, \dots, U_n)$, and any measurable set
$U \subseteq \mathbb{R} \times \mathbb{R}^{k-1}$, the conditional distribution of
$(X_{n-k+2:n}, \dots, X_{n:n})$ given $\sigma(U_k, \dots, U_n)$ depends only on $U_n$ and coincides
with the order statistics of $k - 1$ i.i.d. draws from `cond (P.map (X 0)) (Set.Ioi (U_n ω))`. -/
theorem measure_runningOrderStatHistory_and_strictlyUpper_eq_lintegral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ j, IdentDistrib (X j) (X 0) P P) (hmeas : ∀ j, Measurable (X j))
    (hcont : Continuous (cdf (P.map (X 0)))) {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {E : Set Ω}
    (hE : MeasurableSet[MeasurableSpace.comap
      (fun ω (i : Fin (n - k + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) inferInstance] E)
    {U : Set (ℝ × (Fin (k - 1) → ℝ))} (hU : MeasurableSet U) :
    P (E ∩ {ω | (runningKthOrderStat X k n ω, strictlyUpperOrderStatVec X k n ω) ∈ U}) =
      ∫⁻ ω in E,
        ((Measure.pi fun _ : Fin (k - 1) ↦
          cond (P.map (X 0)) (Set.Ioi (runningKthOrderStat X k n ω))).map (sortTuple (k - 1)))
          {v : Fin (k - 1) → ℝ | (runningKthOrderStat X k n ω, v) ∈ U}
        ∂P := by
  let μ : Measure ℝ := P.map (X 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hmeas 0).aemeasurable).mpr inferInstance
  let _ : NullSingletonClass μ :=
    ⟨fun x ↦ (Measure.continuousAt_cdf_iff μ x).mp hcont.continuousAt⟩
  obtain ⟨H, hH, rfl⟩ := hE
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + (k - 1) := ⟨n - k, by omega⟩
  let prefixX : Ω → Fin (m + 1 + (k - 1)) → ℝ := fun ω l ↦ X l ω
  have hprefix_meas : Measurable prefixX := measurable_pi_iff.mpr fun l ↦ hmeas l
  have hlaw_prefix : HasLaw prefixX (Measure.pi fun _ : Fin (m + 1 + (k - 1)) ↦ μ) P :=
    (hindep.precomp Fin.val_injective).hasLaw_pi fun l ↦
      ⟨(hmeas l).aemeasurable, (hident l).map_eq⟩
  have hthr_eq (ω : Ω) :
      runningKthOrderStat X k (m + 1 + (k - 1)) ω = tupleThr m (k - 1) (prefixX ω) := by
    rw [runningKthOrderStat_eq_orderStatistic X hk hkn ω]
    exact congrArg (fun idx ↦ TauCeti.orderStatistic idx (prefixX ω)) (Fin.ext (by dsimp; omega))
  have hup_eq (ω : Ω) :
      strictlyUpperOrderStatVec X k (m + 1 + (k - 1)) ω = tupleUpper m (k - 1) (prefixX ω) := by
    funext j
    rw [strictlyUpperOrderStatVec_eq_orderStatistic X hk hkn ω j]
    exact congrArg (fun idx ↦ TauCeti.orderStatistic idx (prefixX ω)) (Fin.ext (by dsimp; omega))
  let histFromTrunc :
      (Fin (m + 1 + (k - 1)) → ℝ) → Fin (m + 1 + (k - 1) - k + 1) → ℝ :=
    fun w i ↦ TauCeti.orderStatistic ⟨i.1, by omega⟩
      (fun j : Fin (k + i.1) ↦ w ⟨j.1, by omega⟩)
  have hhist_meas : Measurable histFromTrunc := measurable_pi_iff.mpr fun i ↦ by
    have hi : i.1 < m + 1 + (k - 1) - k + 1 := i.isLt
    exact (TauCeti.measurable_orderStatistic ⟨i.1, by omega⟩).comp
      (measurable_pi_iff.mpr fun j : Fin (k + i.1) ↦
        measurable_pi_apply (⟨j.1, by omega⟩ : Fin (m + 1 + (k - 1))))
  have hhist_eq (ω : Ω) :
      (fun i : Fin (m + 1 + (k - 1) - k + 1) ↦ runningKthOrderStat X k (k + i.1) ω) =
        histFromTrunc (tupleTrunc m (k - 1) (prefixX ω)) := by
    funext i
    have hi : i.1 < m + 1 + (k - 1) - k + 1 := i.isLt
    rw [runningKthOrderStat_eq_orderStatistic_min X hk (Nat.le_add_right k i.1)
      (by omega : k + i.1 ≤ m + 1 + (k - 1)) ω]
    dsimp [histFromTrunc, tupleTrunc, prefixX]
    rw [hthr_eq ω, show (⟨k + i.1 - k, by omega⟩ : Fin (k + i.1)) = ⟨i.1, by omega⟩ from
      Fin.ext (by dsimp; omega)]
  let B : Set (Fin (m + 1 + (k - 1)) → ℝ) := histFromTrunc ⁻¹' H
  have hB : MeasurableSet B := hH.preimage hhist_meas
  have hpre_E :
      (fun ω (i : Fin (m + 1 + (k - 1) - k + 1)) ↦ runningKthOrderStat X k (k + i.1) ω) ⁻¹' H =
        prefixX ⁻¹' {x | tupleTrunc m (k - 1) x ∈ B} := by
    ext ω; simp only [Set.mem_preimage, Set.mem_ofPred_eq, hhist_eq ω, B]
  have hpre_inter :
      prefixX ⁻¹' {x | tupleTrunc m (k - 1) x ∈ B} ∩
          {ω | (runningKthOrderStat X k (m + 1 + (k - 1)) ω,
            strictlyUpperOrderStatVec X k (m + 1 + (k - 1)) ω) ∈ U} =
        prefixX ⁻¹'
          {x | tupleTrunc m (k - 1) x ∈ B ∧
            (tupleThr m (k - 1) x, tupleUpper m (k - 1) x) ∈ U} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, hthr_eq ω, hup_eq ω]
  rw [hpre_E, hpre_inter]
  have hmeas_lhs : MeasurableSet
      {x : Fin (m + 1 + (k - 1)) → ℝ |
        tupleTrunc m (k - 1) x ∈ B ∧ (tupleThr m (k - 1) x, tupleUpper m (k - 1) x) ∈ U} :=
    (hB.preimage (measurable_tupleTrunc m (k - 1))).inter
      (hU.preimage
        ((measurable_tupleThr m (k - 1)).prodMk (measurable_tupleUpper m (k - 1))))
  have hmeas_B : MeasurableSet {x : Fin (m + 1 + (k - 1)) → ℝ | tupleTrunc m (k - 1) x ∈ B} :=
    hB.preimage (measurable_tupleTrunc m (k - 1))
  rw [← Measure.map_apply hprefix_meas hmeas_lhs, hlaw_prefix.map_eq,
    pi_tupleTrunc_and_upper_eq_setLIntegral μ m (k - 1) hB hU, ← hlaw_prefix.map_eq]
  have hmap_int := setLIntegral_map hmeas_B
    ((measurable_sortedCondSlice μ (k - 1) hU).comp (measurable_tupleThr m (k - 1)))
    hprefix_meas (μ := P)
  dsimp only [Function.comp_def] at hmap_int
  rw [hmap_int]
  exact setLIntegral_congr_fun (hmeas_B.preimage hprefix_meas) fun ω _ ↦ by rw [hthr_eq ω]

end Papers.arxiv_2607_11283
