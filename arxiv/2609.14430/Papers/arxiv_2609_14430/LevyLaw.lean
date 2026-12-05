module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Osekowski, "On the weighted weak-type
   constant for the dyadic square function", arXiv:2609.14430, https://arxiv.org/abs/2609.14430.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic

import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Discrete Conditional Law and Characteristic Functions for Lemma 2.5

This module defines the discrete geometric-power law of the independent stage variables
$\xi_1, \dots, \xi_{2^N}$ appearing in the proof of Lemma 2.5 of Adam Osękowski
(`arXiv:2609.14430`), characterizes it via pushforward measures, constructs its canonical product
realization, and establishes the product formula for the characteristic function of the normalized
sum $\eta_N = (\xi_1 + \dots + \xi_{2^N}) / (N 2^N)$.

## Main declarations

* `Papers.arxiv_2609_14430.osekowskiXiProb`: the discrete probability weights
  $4^{-n} \cdot 3 / (1 - 4^{-N})$ for $1 \le n \le N$.
* `Papers.arxiv_2609_14430.osekowskiXiMeasure`: the canonical probability measure on $\mathbb{R}$
  supported on $\{4^{n-1} : 1 \le n \le N\}$ for $N \ge 1$.
* `Papers.arxiv_2609_14430.HasOsekowskiXiLaw`: predicate asserting that a real random variable
  $\xi$ is almost everywhere measurable and assigns probability `osekowskiXiProb N n` to
  $4^{n-1}$ for each $1 \le n \le N$, characterized by `hasOsekowskiXiLaw_iff_map_eq`.
* `Papers.arxiv_2609_14430.osekowskiXiCharFun`,
  `Papers.arxiv_2609_14430.charFun_osekowskiXiMeasure`: explicit characteristic function
  $\psi_{\xi_1}(s)$.
* `Papers.arxiv_2609_14430.osekowskiEtaSum`, `Papers.arxiv_2609_14430.osekowskiEtaMeasure`,
  `Papers.arxiv_2609_14430.charFun_map_osekowskiEtaSum`,
  `Papers.arxiv_2609_14430.sum_Icc_inv_four_pow_complex`: the normalized sum $\eta_N$, its
  canonical distribution, geometric series helper, and the product formula
  $\psi_{\eta_N}(t) = \psi_{\xi_1}(t/(N 2^N))^{2^N}$.

## Source correspondence

* `weak_square_example.tex`, Section 2.1 `\eqref{cond_dist}` (line 289) and Section 2.2
  (lines 390–392): `osekowskiXiProb`, `osekowskiXiMeasure`, `HasOsekowskiXiLaw`,
  `hasOsekowskiXiLaw_iff_map_eq`.
* `weak_square_example.tex`, Section 2.2 `\eqref{chpsi}` (lines 395–402):
  `osekowskiXiCharFun`, `charFun_osekowskiXiMeasure`, `osekowskiEtaSum`,
  `charFun_map_osekowskiEtaSum`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped Topology ENNReal RealInnerProductSpace

namespace Papers.arxiv_2609_14430

/-! ### Canonical Discrete Law of $\xi_k$ and `HasOsekowskiXiLaw` -/

/-- Discrete probability weight $4^{-n} \cdot 3 / (1 - 4^{-N})$ assigned to the value $4^{n-1}$
for $1 \le n \le N$. -/
noncomputable def osekowskiXiProb (N n : ℕ) : ℝ :=
  (4 : ℝ)⁻¹ ^ n * (3 / (1 - (4 : ℝ)⁻¹ ^ N))

lemma osekowskiXiProb_def (N n : ℕ) :
    osekowskiXiProb N n = (4 : ℝ)⁻¹ ^ n * (3 / (1 - (4 : ℝ)⁻¹ ^ N)) := by
  rfl

lemma one_sub_inv_four_pow_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < 1 - (4 : ℝ)⁻¹ ^ N := by
  have hlt : (4 : ℝ)⁻¹ ^ N < 1 := pow_lt_one₀ (by positivity) (by norm_num) (by omega)
  linarith

lemma one_sub_inv_four_pow_complex_ne_zero {N : ℕ} (hN : 1 ≤ N) :
    1 - (4 : ℂ)⁻¹ ^ N ≠ 0 := by
  have hcast : ((1 - (4 : ℝ)⁻¹ ^ N : ℝ) : ℂ) = 1 - (4 : ℂ)⁻¹ ^ N := by
    push_cast
    rfl
  rw [← hcast, Complex.ofReal_ne_zero]
  exact (one_sub_inv_four_pow_pos hN).ne'

/-- For $N \ge 1$ and every $n \in \mathbb{N}$, the weight `osekowskiXiProb N n` is strictly
positive. -/
theorem osekowskiXiProb_pos {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    0 < osekowskiXiProb N n := by
  rw [osekowskiXiProb_def]
  have hden := one_sub_inv_four_pow_pos hN
  positivity

/-- For $N \ge 1$ and every $n \in \mathbb{N}$, the weight `osekowskiXiProb N n` is nonnegative. -/
theorem osekowskiXiProb_nonneg {N : ℕ} (hN : 1 ≤ N) (n : ℕ) :
    0 ≤ osekowskiXiProb N n :=
  (osekowskiXiProb_pos hN n).le

lemma Icc_one_succ (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext x
  simp only [Finset.mem_Icc, Finset.mem_insert]
  omega

lemma sum_Icc_inv_four_pow_real (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (4 : ℝ)⁻¹ ^ n = (1 - (4 : ℝ)⁻¹ ^ M) / 3 := by
  induction M with
  | zero => simp
  | succ m ih =>
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [Icc_one_succ, Finset.sum_insert hnotmem, ih, pow_succ]
    ring

lemma sum_Icc_inv_four_pow_complex (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (4 : ℂ)⁻¹ ^ n = (1 - (4 : ℂ)⁻¹ ^ M) / 3 := by
  simpa using congrArg Complex.ofReal (sum_Icc_inv_four_pow_real M)

/-- For $N \ge 1$, the weights `osekowskiXiProb N n` over $1 \le n \le N$ sum to $1$. -/
@[simp, grind =]
theorem sum_osekowskiXiProb {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, osekowskiXiProb N n = 1 := by
  simp only [osekowskiXiProb_def, ← Finset.sum_mul]
  rw [sum_Icc_inv_four_pow_real]
  have hne : 1 - (4 : ℝ)⁻¹ ^ N ≠ 0 := (one_sub_inv_four_pow_pos hN).ne'
  rw [div_mul_div_comm, mul_comm]
  exact div_self (mul_ne_zero (by norm_num) hne)

/-- Canonical discrete probability measure on $\mathbb{R}$ assigning mass `osekowskiXiProb N n` to
$4^{n-1}$ for each $1 \le n \le N$ when $N \ge 1$, and $\delta_0$ when $N = 0$. -/
noncomputable def osekowskiXiMeasure (N : ℕ) : Measure ℝ :=
  if 1 ≤ N then
    ∑ n ∈ Finset.Icc 1 N,
      ENNReal.ofReal (osekowskiXiProb N n) • Measure.dirac ((4 : ℝ) ^ (n - 1))
  else
    Measure.dirac 0

lemma osekowskiXiMeasure_def (N : ℕ) :
    osekowskiXiMeasure N =
      if 1 ≤ N then
        ∑ n ∈ Finset.Icc 1 N,
          ENNReal.ofReal (osekowskiXiProb N n) • Measure.dirac ((4 : ℝ) ^ (n - 1))
      else
        Measure.dirac 0 := by
  rfl

/-- Explicit sum representation of `osekowskiXiMeasure N` when $1 \le N$. -/
theorem osekowskiXiMeasure_of_one_le {N : ℕ} (hN : 1 ≤ N) :
    osekowskiXiMeasure N =
      ∑ n ∈ Finset.Icc 1 N,
        ENNReal.ofReal (osekowskiXiProb N n) • Measure.dirac ((4 : ℝ) ^ (n - 1)) := by
  simp [osekowskiXiMeasure_def, hN]

@[simp, grind =]
lemma osekowskiXiMeasure_zero : osekowskiXiMeasure 0 = Measure.dirac 0 := by
  simp [osekowskiXiMeasure_def]

/-- For every $N \in \mathbb{N}$, `osekowskiXiMeasure N` is a probability measure on
$\mathbb{R}$. -/
instance instIsProbabilityMeasureOsekowskiXiMeasure (N : ℕ) :
    IsProbabilityMeasure (osekowskiXiMeasure N) := by
  constructor
  by_cases hN : 1 ≤ N
  · rw [osekowskiXiMeasure_of_one_le hN]
    simp only [sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ ↦ osekowskiXiProb_nonneg hN n),
      sum_osekowskiXiProb hN, ENNReal.ofReal_one]
  · have h0 : N = 0 := by omega
    subst h0
    simp

private lemma four_pow_pred_injOn (N : ℕ) :
    Set.InjOn (fun n : ℕ ↦ (4 : ℝ) ^ (n - 1)) ↑(Finset.Icc 1 N) := by
  intro m hm n hn hmn
  simp only [Finset.coe_Icc, Set.mem_Icc] at hm hn
  have hpow : m - 1 = n - 1 := pow_right_injective₀ (by positivity) (by norm_num) hmn
  omega

/-- Under `osekowskiXiMeasure N` ($N \ge 1$), the singleton $\{4^{n-1}\}$ has measure
`ENNReal.ofReal (osekowskiXiProb N n)` for every $1 \le n \le N$. -/
theorem osekowskiXiMeasure_singleton {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Icc 1 N) :
    osekowskiXiMeasure N {(4 : ℝ) ^ (n - 1)} = ENNReal.ofReal (osekowskiXiProb N n) := by
  rw [osekowskiXiMeasure_of_one_le hN]
  simp only [sum_apply, smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _), smul_eq_mul]
  rw [Finset.sum_eq_single n]
  · simp
  · intro m hm hmn
    have hne : (4 : ℝ) ^ (m - 1) ≠ (4 : ℝ) ^ (n - 1) := fun heq ↦
      hmn (four_pow_pred_injOn N hm hn heq)
    simp [Set.indicator_of_notMem, hne]
  · intro hnotmem
    exact absurd hn hnotmem

/-- Under `osekowskiXiMeasure N` ($N \ge 1$), the real-valued measure of $\{4^{n-1}\}$ equals
`osekowskiXiProb N n` for every $1 \le n \le N$. -/
@[simp, grind =]
theorem osekowskiXiMeasure_real_singleton {N n : ℕ} (hN : 1 ≤ N) (hn : n ∈ Finset.Icc 1 N) :
    (osekowskiXiMeasure N).real {(4 : ℝ) ^ (n - 1)} = osekowskiXiProb N n := by
  rw [measureReal_def, osekowskiXiMeasure_singleton hN hn,
    ENNReal.toReal_ofReal (osekowskiXiProb_nonneg hN n)]

/-- Predicate asserting that a real random variable $\xi$ on $(\Omega, P)$ is $P$-almost everywhere
measurable and takes each value $4^{n-1}$ ($1 \le n \le N$) with probability
`osekowskiXiProb N n`. -/
def HasOsekowskiXiLaw (N : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : Ω → ℝ) :
    Prop :=
  AEMeasurable ξ P ∧
    ∀ n ∈ Finset.Icc 1 N, P.real {ω | ξ ω = (4 : ℝ) ^ (n - 1)} = osekowskiXiProb N n

lemma hasOsekowskiXiLaw_def (N : ℕ) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (ξ : Ω → ℝ) :
    HasOsekowskiXiLaw N P ξ ↔
      AEMeasurable ξ P ∧
        ∀ n ∈ Finset.Icc 1 N, P.real {ω | ξ ω = (4 : ℝ) ^ (n - 1)} = osekowskiXiProb N n := by
  rfl

/-- Extract almost-everywhere measurability from `HasOsekowskiXiLaw`. -/
theorem HasOsekowskiXiLaw.aemeasurable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} (hξ : HasOsekowskiXiLaw N P ξ) :
    AEMeasurable ξ P := by
  exact hξ.1

/-- Extract the point-mass probability formula from `HasOsekowskiXiLaw`. -/
theorem HasOsekowskiXiLaw.measureReal_eq {N n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : Ω → ℝ} (hξ : HasOsekowskiXiLaw N P ξ) (hn : n ∈ Finset.Icc 1 N) :
    P.real {ω | ξ ω = (4 : ℝ) ^ (n - 1)} = osekowskiXiProb N n := by
  exact hξ.2 n hn

/-- For $N \ge 1$ and a probability measure $P$, `HasOsekowskiXiLaw N P ξ` is equivalent to
almost-everywhere measurability of $\xi$ together with the pushforward identity
`P.map ξ = osekowskiXiMeasure N`. -/
theorem hasOsekowskiXiLaw_iff_map_eq {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Ω → ℝ} :
    HasOsekowskiXiLaw N P ξ ↔ AEMeasurable ξ P ∧ P.map ξ = osekowskiXiMeasure N := by
  constructor
  · rintro ⟨hmeas, hprob⟩
    refine ⟨hmeas, ?_⟩
    let μ : Measure ℝ := P.map ξ
    have hμ_sing (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
        μ {(4 : ℝ) ^ (n - 1)} = ENNReal.ofReal (osekowskiXiProb N n) := by
      have hmap : μ {(4 : ℝ) ^ (n - 1)} = P {ω | ξ ω = (4 : ℝ) ^ (n - 1)} :=
        Measure.map_apply_of_aemeasurable hmeas (measurableSet_singleton _)
      rw [hmap, ← ofReal_measureReal (s := {ω | ξ ω = (4 : ℝ) ^ (n - 1)}), hprob n hn]
    let S : Set ℝ := ⋃ n ∈ Finset.Icc 1 N, {(4 : ℝ) ^ (n - 1)}
    have hS_meas : MeasurableSet S :=
      Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_singleton _
    have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ)
        (fun n ↦ ({(4 : ℝ) ^ (n - 1)} : Set ℝ)) := by
      intro m hm n hn hmn
      exact Set.disjoint_singleton.mpr fun heq ↦ hmn (four_pow_pred_injOn N hm hn heq)
    have hμS : μ S = 1 := by
      rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _)]
      calc
        ∑ n ∈ Finset.Icc 1 N, μ {(4 : ℝ) ^ (n - 1)}
          = ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (osekowskiXiProb N n) :=
            Finset.sum_congr rfl hμ_sing
        _ = ENNReal.ofReal (∑ n ∈ Finset.Icc 1 N, osekowskiXiProb N n) :=
            (ENNReal.ofReal_sum_of_nonneg fun n _ ↦ osekowskiXiProb_nonneg hN n).symm
        _ = 1 := by rw [sum_osekowskiXiProb hN, ENNReal.ofReal_one]
    have hμSc : μ Sᶜ = 0 := by
      have huniv : μ S + μ Sᶜ = 1 := by
        rw [measure_add_measure_compl hS_meas, measure_univ]
      rw [hμS] at huniv
      exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (huniv.trans (add_zero 1).symm)
    ext A hA
    have hAS : A = (A ∩ S) ∪ (A \ S) := (Set.inter_union_sdiff A S).symm
    have hA_diff : μ (A \ S) = 0 := measure_mono_null (Set.sdiff_subset_compl A S) hμSc
    have hA_split : μ A = μ (A ∩ S) := by
      calc
        μ A = μ ((A ∩ S) ∪ (A \ S)) := congrArg μ hAS
        _ = μ (A ∩ S) + μ (A \ S) := measure_union disjoint_inf_sdiff (hA.diff hS_meas)
        _ = μ (A ∩ S) := by rw [hA_diff, add_zero]
    have hinter_eq : A ∩ S = ⋃ n ∈ Finset.Icc 1 N, A ∩ {(4 : ℝ) ^ (n - 1)} := by
      simp only [S, Set.inter_iUnion]
    have hdisj_A : Set.PairwiseDisjoint (↑(Finset.Icc 1 N) : Set ℕ)
        (fun n ↦ A ∩ {(4 : ℝ) ^ (n - 1)}) :=
      fun m hm n hn hmn ↦ (hdisj hm hn hmn).mono Set.inter_subset_right Set.inter_subset_right
    rw [hA_split, hinter_eq,
      measure_biUnion_finset hdisj_A (fun _ _ ↦ hA.inter (measurableSet_singleton _)),
      osekowskiXiMeasure_of_one_le hN]
    simp only [sum_apply, smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    by_cases hmem : (4 : ℝ) ^ (n - 1) ∈ A
    · have hinter : A ∩ {(4 : ℝ) ^ (n - 1)} = {(4 : ℝ) ^ (n - 1)} :=
        Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr hmem)
      rw [hinter, hμ_sing n hn, Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
    · have hinter : A ∩ {(4 : ℝ) ^ (n - 1)} = ∅ :=
        Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_right.mpr hmem)
      rw [hinter, measure_empty, Set.indicator_of_notMem hmem, mul_zero]
  · rintro ⟨hmeas, hmap⟩
    refine ⟨hmeas, fun n hn ↦ ?_⟩
    have hpre : {ω | ξ ω = (4 : ℝ) ^ (n - 1)} = ξ ⁻¹' {(4 : ℝ) ^ (n - 1)} := rfl
    rw [hpre, ← map_measureReal_apply_of_aemeasurable hmeas (measurableSet_singleton _), hmap,
      osekowskiXiMeasure_real_singleton hN hn]

/-- If $\xi$ satisfies `HasOsekowskiXiLaw N P ξ` under a probability measure $P$ with $N \ge 1$,
its pushforward measure equals `osekowskiXiMeasure N`. -/
theorem HasOsekowskiXiLaw.map_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : HasOsekowskiXiLaw N P ξ) (hN : 1 ≤ N) :
    P.map ξ = osekowskiXiMeasure N :=
  ((hasOsekowskiXiLaw_iff_map_eq hN P).mp hξ).2

/-- Concrete single-variable witness: the identity map on
$(\mathbb{R}, \mathrm{osekowskiXiMeasure}\ N)$ satisfies `HasOsekowskiXiLaw N` for every
$N \ge 1$. -/
theorem hasOsekowskiXiLaw_id {N : ℕ} (hN : 1 ≤ N) :
    HasOsekowskiXiLaw N (osekowskiXiMeasure N) id := by
  rw [hasOsekowskiXiLaw_iff_map_eq hN]
  exact ⟨aemeasurable_id, Measure.map_id⟩

/-- Concrete product-space witness: the coordinate projections on the $2^N$-fold product of
`osekowskiXiMeasure N` are mutually independent. -/
theorem iIndepFun_osekowskiPi_eval (N : ℕ) :
    ProbabilityTheory.iIndepFun (fun (k : Fin (2 ^ N)) (ω : Fin (2 ^ N) → ℝ) ↦ ω k)
      (Measure.pi (fun _ : Fin (2 ^ N) ↦ osekowskiXiMeasure N)) :=
  ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)

/-- Concrete product-space witness: for $N \ge 1$, every coordinate projection on the $2^N$-fold
product of `osekowskiXiMeasure N` satisfies `HasOsekowskiXiLaw N`. -/
theorem hasOsekowskiXiLaw_pi_eval {N : ℕ} (hN : 1 ≤ N) (k : Fin (2 ^ N)) :
    HasOsekowskiXiLaw N (Measure.pi (fun _ : Fin (2 ^ N) ↦ osekowskiXiMeasure N))
      (fun ω ↦ ω k) := by
  rw [hasOsekowskiXiLaw_iff_map_eq hN]
  exact ⟨(measurable_pi_apply k).aemeasurable,
    (MeasureTheory.measurePreserving_eval (fun _ : Fin (2 ^ N) ↦ osekowskiXiMeasure N) k).map_eq⟩

/-! ### Characteristic Function $\psi_{\xi_1}$ and Normalized Sum $\eta_N$ -/

/-- Explicit characteristic function $\psi_{\xi_1}(s)$ of `osekowskiXiMeasure N` at
$s \in \mathbb{R}$. -/
noncomputable def osekowskiXiCharFun (N : ℕ) (s : ℝ) : ℂ :=
  (3 / (1 - (4 : ℂ)⁻¹ ^ N)) *
    ∑ n ∈ Finset.Icc 1 N, (4 : ℂ)⁻¹ ^ n * Complex.exp (((4 : ℂ) ^ (n - 1)) * (s : ℂ) * Complex.I)

lemma osekowskiXiCharFun_def (N : ℕ) (s : ℝ) :
    osekowskiXiCharFun N s =
      (3 / (1 - (4 : ℂ)⁻¹ ^ N)) *
        ∑ n ∈ Finset.Icc 1 N,
          (4 : ℂ)⁻¹ ^ n * Complex.exp (((4 : ℂ) ^ (n - 1)) * (s : ℂ) * Complex.I) := by
  rfl

/-- For $N \ge 1$, the characteristic function of `osekowskiXiMeasure N` equals
`osekowskiXiCharFun N`. -/
@[simp, grind =]
theorem charFun_osekowskiXiMeasure {N : ℕ} (hN : 1 ≤ N) (s : ℝ) :
    charFun (osekowskiXiMeasure N) s = osekowskiXiCharFun N s := by
  rw [charFun_apply_real, osekowskiXiMeasure_of_one_le hN]
  have hint : ∀ n ∈ Finset.Icc 1 N,
      Integrable (fun x : ℝ ↦ Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I))
        (ENNReal.ofReal (osekowskiXiProb N n) • Measure.dirac ((4 : ℝ) ^ (n - 1))) := by
    intro n _
    refine ((BoundedContinuousFunction.integrable
      (Measure.dirac ((4 : ℝ) ^ (n - 1)))
      (BoundedContinuousFunction.innerProbChar s)).congr ?_).smul_measure ENNReal.ofReal_ne_top
    exact ae_of_all _ fun x ↦ by simp [BoundedContinuousFunction.innerProbChar_apply, mul_comm]
  rw [integral_finsetSum_measure hint]
  simp only [integral_smul_measure, integral_dirac,
    ENNReal.toReal_ofReal (osekowskiXiProb_nonneg hN _), Complex.real_smul]
  rw [osekowskiXiCharFun_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [osekowskiXiProb_def]
  push_cast
  have hexp : (s : ℂ) * (4 : ℂ) ^ (n - 1) * Complex.I =
      (4 : ℂ) ^ (n - 1) * (s : ℂ) * Complex.I := by ring
  rw [hexp]
  ring

/-- For $N \ge 1$ and a probability measure $P$, any random variable $\xi$ satisfying
`HasOsekowskiXiLaw N P ξ` has characteristic function `osekowskiXiCharFun N`. -/
theorem HasOsekowskiXiLaw.charFun_map_eq {N : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ}
    (hξ : HasOsekowskiXiLaw N P ξ) (hN : 1 ≤ N) (s : ℝ) :
    charFun (P.map ξ) s = osekowskiXiCharFun N s := by
  rw [hξ.map_eq hN, charFun_osekowskiXiMeasure hN]

/-- Normalized sum $\eta_N(\omega) = (\sum_{k=1}^{2^N} \xi_k(\omega)) / (N 2^N)$ of a family of
$2^N$ real random variables. -/
noncomputable def osekowskiEtaSum (N : ℕ) {Ω : Type*} (ξ : Fin (2 ^ N) → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ k : Fin (2 ^ N), ξ k ω) / ((N : ℝ) * (2 : ℝ) ^ N)

lemma osekowskiEtaSum_def (N : ℕ) {Ω : Type*} (ξ : Fin (2 ^ N) → Ω → ℝ) :
    osekowskiEtaSum N ξ = fun ω ↦ (∑ k : Fin (2 ^ N), ξ k ω) / ((N : ℝ) * (2 : ℝ) ^ N) := by
  rfl

@[simp, grind =]
lemma osekowskiEtaSum_apply (N : ℕ) {Ω : Type*} (ξ : Fin (2 ^ N) → Ω → ℝ) (ω : Ω) :
    osekowskiEtaSum N ξ ω = (∑ k : Fin (2 ^ N), ξ k ω) / ((N : ℝ) * (2 : ℝ) ^ N) := by
  rfl

/-- Almost-everywhere measurability of `osekowskiEtaSum N ξ` from componentwise almost-everywhere
measurability. -/
theorem aemeasurable_osekowskiEtaSum {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ξ : Fin (2 ^ N) → Ω → ℝ} (hξ : ∀ k, AEMeasurable (ξ k) P) :
    AEMeasurable (osekowskiEtaSum N ξ) P :=
  (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hξ k).div_const _

/-- Canonical distribution on $\mathbb{R}$ of the normalized sum $\eta_N$, defined as the
pushforward of the $2^N$-fold product of `osekowskiXiMeasure N` under `osekowskiEtaSum`. -/
noncomputable def osekowskiEtaMeasure (N : ℕ) : Measure ℝ :=
  (Measure.pi (fun _ : Fin (2 ^ N) ↦ osekowskiXiMeasure N)).map
    (osekowskiEtaSum N (fun k ω ↦ ω k))

lemma osekowskiEtaMeasure_def (N : ℕ) :
    osekowskiEtaMeasure N =
      (Measure.pi (fun _ : Fin (2 ^ N) ↦ osekowskiXiMeasure N)).map
        (osekowskiEtaSum N (fun k ω ↦ ω k)) := by
  rfl

/-- For every $N \in \mathbb{N}$, `osekowskiEtaMeasure N` is a probability measure on
$\mathbb{R}$. -/
instance instIsProbabilityMeasureOsekowskiEtaMeasure (N : ℕ) :
    IsProbabilityMeasure (osekowskiEtaMeasure N) := by
  rw [osekowskiEtaMeasure_def]
  infer_instance

/-- Characteristic function of the normalized sum $\eta_N$ of $2^N$ independent random variables
with law `HasOsekowskiXiLaw N`:
$\psi_{\eta_N}(t) = \psi_{\xi_1}(t / (N 2^N))^{2^N}$. -/
theorem charFun_map_osekowskiEtaSum {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin (2 ^ N) → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ k, HasOsekowskiXiLaw N P (ξ k)) (t : ℝ) :
    charFun (P.map (osekowskiEtaSum N ξ)) t =
      (osekowskiXiCharFun N (t / ((N : ℝ) * (2 : ℝ) ^ N))) ^ (2 ^ N) := by
  have hmeas : ∀ k, AEMeasurable (ξ k) P := fun k ↦ (hlaw k).aemeasurable
  have hsum_meas : AEMeasurable (fun ω ↦ ∑ k : Fin (2 ^ N), ξ k ω) P :=
    Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ hmeas k
  have hfun : osekowskiEtaSum N ξ =
      fun ω ↦ (((N : ℝ) * (2 : ℝ) ^ N)⁻¹) * ∑ k : Fin (2 ^ N), ξ k ω := by
    ext ω
    rw [osekowskiEtaSum_apply, div_eq_inv_mul]
  rw [hfun, charFun_map_mul_comp hsum_meas, inv_mul_eq_div]
  have hprod := congrFun (hindep.charFun_map_fun_sum_eq_prod hmeas) (t / ((N : ℝ) * (2 : ℝ) ^ N))
  rw [hprod, Finset.prod_apply]
  simp only [(hlaw _).charFun_map_eq hN, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Characteristic function of the canonical normalized-sum distribution `osekowskiEtaMeasure N`
for $N \ge 1$. -/
@[simp, grind =]
theorem charFun_osekowskiEtaMeasure {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    charFun (osekowskiEtaMeasure N) t =
      (osekowskiXiCharFun N (t / ((N : ℝ) * (2 : ℝ) ^ N))) ^ (2 ^ N) :=
  charFun_map_osekowskiEtaSum hN (Measure.pi (fun _ : Fin (2 ^ N) ↦ osekowskiXiMeasure N))
    (iIndepFun_osekowskiPi_eval N) (hasOsekowskiXiLaw_pi_eval hN) t

/-- Any independent family of $2^N$ random variables ($N \ge 1$) with law `HasOsekowskiXiLaw N`
induces the exact canonical pushforward law `osekowskiEtaMeasure N` under `osekowskiEtaSum`. -/
theorem map_osekowskiEtaSum_eq {N : ℕ} (hN : 1 ≤ N) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {ξ : Fin (2 ^ N) → Ω → ℝ}
    (hindep : ProbabilityTheory.iIndepFun ξ P)
    (hlaw : ∀ k, HasOsekowskiXiLaw N P (ξ k)) :
    P.map (osekowskiEtaSum N ξ) = osekowskiEtaMeasure N := by
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_map_osekowskiEtaSum hN P hindep hlaw t, charFun_osekowskiEtaMeasure hN t]

end Papers.arxiv_2609_14430
