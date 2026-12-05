module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Dey, I. Cherkaoui, "Deterministic
   Johnson--Lindenstrauss Projections from Pisot $β$-Transformations for Zero-Knowledge Private
   Routing", arXiv:2608.13078 (v1), https://arxiv.org/abs/2608.13078v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13078.Defs
public import PaperLib.Dynamics.IntervalMap.BetaSpectralGap
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Dimension-Free Bias and $1/m$ Variance Decay of Pisot Projections

This module formalizes Section 3, Lemma 1 (`\label{lem:bias}`, "Bias is dimension-free") and
Lemma 2 (`\label{lem:var}`, "Variance falls as $1/m$") of I. Dey and I. Cherkaoui,
*Deterministic Johnson--Lindenstrauss Projections from Pisot $\beta$-Transformations for
Zero-Knowledge Private Routing* (`arXiv:2608.13078v1`), under almost-everywhere boundedness of the
observable and standard Lean axioms.

## Main results

* `Papers.arxiv_2608_13078.integral_sqNormEstimator_eq`: stationarity identity
  $\mathbb{E} S(u) = \sum_{j, j'} u_j u_{j'} r_{g|j - j'|}$.
* `Papers.arxiv_2608_13078.lem_bias_general`, `Papers.arxiv_2608_13078.lem_bias`, and
  `abs_expectation_sqNormEstimator_sub_one_le_biasBound`: Lemma 1, proving $\big|\mathbb{E} S(u)
  - \|u\|_2^2\big| \le b(g)$.
* `Papers.arxiv_2608_13078.biasBound_le_half_eps_iff`,
  `Papers.arxiv_2608_13078.biasBound_le_half_eps_of_gap`, and
  `Papers.arxiv_2608_13078.not_biasBound_le_half_eps_of_paper_gap`: exact sampling-gap threshold
  and counterexample showing that $\log(4C/\varepsilon)/\log(1/\theta)$ does not suffice.
* `Papers.arxiv_2608_13078.not_row_orbit_lag_ge_mul_d`,
  `Papers.arxiv_2608_13078.row_orbit_separation_le`,
  `Papers.arxiv_2608_13078.abs_cov_rowEnergy_le_of_fourPointDecay`,
  `Papers.arxiv_2608_13078.lem_var_sup_norm`, and
  `Papers.arxiv_2608_13078.lem_var_sup_norm_betaMap`: Lemma 2 (a), deriving the $O(d^2 / m)$
  sup-norm variance bound from `HasFourPointDecay` and unconditionally specializing it to every
  $\beta > 1$ on `Dynamics.betaMap β` and `Dynamics.parryMeasure β`.
* `Papers.arxiv_2608_13078.sum_abs_autocorrelation_le_one_add_biasBound` and
  `Papers.arxiv_2608_13078.lem_var_dimension_free`: Lemma 2 (b), proving the dimension-free
  $O(1 / m)$ variance bound $\mathrm{Var}(S(u)) \le (2(1 + b(g))^2 + K_4) / m$ from
  `HasSpectralGapDecay` and `HasSummableFourthCumulants`.
-/

public section

namespace Papers.arxiv_2608_13078

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Stationarity Expansion of $\mathbb{E}[S(u)]$ -/

private lemma integrable_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {μ : Measure ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum' s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma memLp_finset_sum' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {μ : Measure ℝ} {p : ℝ≥0∞} (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun x ↦ ∑ i ∈ s, f i x) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_pisotMatrix_entry {T : ℝ → ℝ} {ψ : ℝ → ℝ}
    (hT : Measurable T) (hψ : Measurable ψ) (g m d : ℕ) (i : Fin m) (j : Fin d) :
    Measurable fun x₀ : ℝ ↦ pisotMatrix T ψ g m d x₀ i j := by
  have hfun : (fun x₀ : ℝ ↦ pisotMatrix T ψ g m d x₀ i j) =
      fun x₀ : ℝ ↦ ψ ((T^[(i.1 * d + j.1) * g]) x₀) :=
    funext fun x₀ ↦ pisotMatrix_apply T ψ g m d x₀ i j
  rw [hfun]
  exact hψ.comp (hT.iterate ((i.1 * d + j.1) * g))

private lemma memLp_iterate_mul_of_bdd {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (a b : ℕ) :
    MemLp (fun x ↦ ψ ((T^[a]) x) * ψ ((T^[b]) x)) 2 μ := by
  have hm : Measurable fun x ↦ ψ ((T^[a]) x) * ψ ((T^[b]) x) :=
    (hψ.comp (hT.iterate a).measurable).mul (hψ.comp (hT.iterate b).measurable)
  refine MemLp.of_bound hm.aestronglyMeasurable (B ^ 2) ?_
  filter_upwards [(hT.iterate a).quasiMeasurePreserving.ae hB,
    (hT.iterate b).quasiMeasurePreserving.ae hB] with x ha hb
  rw [Real.norm_eq_abs, abs_mul, sq]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private lemma memLp_pisotMatrix_mul_of_bdd {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (g m d : ℕ) (i i' : Fin m) (j j' : Fin d) :
    MemLp (fun x₀ : ℝ ↦
      pisotMatrix T ψ g m d x₀ i j * pisotMatrix T ψ g m d x₀ i' j') 2 μ := by
  simpa only [pisotMatrix_apply] using
    memLp_iterate_mul_of_bdd hT hψ hB ((i.1 * d + j.1) * g) ((i'.1 * d + j'.1) * g)

private lemma integrable_pisotMatrix_mul_of_bdd {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (g m d : ℕ) (i i' : Fin m) (j j' : Fin d) :
    Integrable (fun x₀ : ℝ ↦
      pisotMatrix T ψ g m d x₀ i j * pisotMatrix T ψ g m d x₀ i' j') μ :=
  (memLp_pisotMatrix_mul_of_bdd hT hψ hB g m d i i' j j').integrable one_le_two

/-- By stationarity (`MeasurePreserving T μ μ`), the expected product of two entries in row $i$
equals the autocorrelation at lag $g |j - j'|$.
Source: Section 3, proof of Lemma 1, line 64 of `arXiv:2608.13078v1`. -/
theorem integral_pisotMatrix_mul_eq_autocorrelation {T : ℝ → ℝ} {μ : Measure ℝ}
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    (g m d : ℕ) (i : Fin m) (j j' : Fin d) :
    (∫ x₀, pisotMatrix T ψ g m d x₀ i j * pisotMatrix T ψ g m d x₀ i j' ∂μ) =
      autocorrelation T μ ψ (g * Int.natAbs ((j.1 : ℤ) - (j'.1 : ℤ))) := by
  simp only [pisotMatrix_apply]
  rw [integral_iterate_mul_eq_autocorrelation hT hψ]
  congr 1
  have hdiff : (((i.1 * d + j.1) * g : ℕ) : ℤ) - (((i.1 * d + j'.1) * g : ℕ) : ℤ) =
      (g : ℤ) * ((j.1 : ℤ) - (j'.1 : ℤ)) := by push_cast; ring
  rw [hdiff, Int.natAbs_mul, Int.natAbs_natCast]

/-- Expansion of the single-row energy $\langle a_i(x_0), u\rangle^2$ as a double sum over
column pairs $(j, j')$. -/
lemma rowEnergy_eq_double_sum (T : ℝ → ℝ) (ψ : ℝ → ℝ) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) (x₀ : ℝ) :
    rowEnergy T ψ g m d u i x₀ =
      ∑ j : Fin d, ∑ j' : Fin d,
        (u j * u j') * (pisotMatrix T ψ g m d x₀ i j * pisotMatrix T ψ g m d x₀ i j') := by
  rw [rowEnergy_apply, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j' _ ↦ by ring

/-- By stationarity, the expected energy of row $i$ is
$\sum_{j, j'} u_j u_{j'} r_{g|j - j'|}$, independent of the row index $i$.
Source: Section 3, proof of Lemma 1, line 64 of `arXiv:2608.13078v1`. -/
theorem integral_rowEnergy_eq {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    (∫ x₀, rowEnergy T ψ g m d u i x₀ ∂μ) =
      ∑ j : Fin d, ∑ j' : Fin d,
        u j * u j' * autocorrelation T μ ψ (g * Int.natAbs ((j.1 : ℤ) - (j'.1 : ℤ))) := by
  have hfun : (fun x₀ : ℝ ↦ rowEnergy T ψ g m d u i x₀) = fun x₀ : ℝ ↦ ∑ j : Fin d, ∑ j' : Fin d,
      (u j * u j') * (pisotMatrix T ψ g m d x₀ i j * pisotMatrix T ψ g m d x₀ i j') :=
    funext (rowEnergy_eq_double_sum T ψ g m d u i)
  rw [hfun, integral_finset_sum' _ fun j _ ↦ integrable_finset_sum' _ fun j' _ ↦
    (integrable_pisotMatrix_mul_of_bdd hT hψ hB g m d i i j j').const_mul _]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finset_sum' _ fun j' _ ↦
    (integrable_pisotMatrix_mul_of_bdd hT hψ hB g m d i i j j').const_mul _]
  refine Finset.sum_congr rfl fun j' _ ↦ ?_
  rw [integral_const_mul, integral_pisotMatrix_mul_eq_autocorrelation hT hψ]

private lemma integrable_rowEnergy_of_bdd {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    Integrable (rowEnergy T ψ g m d u i) μ := by
  have hfun : rowEnergy T ψ g m d u i = fun x₀ ↦ ∑ j : Fin d, ∑ j' : Fin d,
      (u j * u j') * (pisotMatrix T ψ g m d x₀ i j * pisotMatrix T ψ g m d x₀ i j') :=
    funext (rowEnergy_eq_double_sum T ψ g m d u i)
  rw [hfun]
  exact integrable_finset_sum' _ fun j _ ↦ integrable_finset_sum' _ fun j' _ ↦
    (integrable_pisotMatrix_mul_of_bdd hT hψ hB g m d i i j j').const_mul _

/-- Stationarity formula for the expected squared-norm estimator:
$\mathbb{E} S(u) = \sum_{j, j'} u_j u_{j'} r_{g|j - j'|}$.
Source: Section 3, proof of Lemma 1, line 64 of `arXiv:2608.13078v1`. -/
theorem integral_sqNormEstimator_eq {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (g : ℕ) {m : ℕ} (hm : 0 < m) (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    (∫ x₀, sqNormEstimator T ψ g m d u x₀ ∂μ) =
      ∑ j : Fin d, ∑ j' : Fin d,
        u j * u j' * autocorrelation T μ ψ (g * Int.natAbs ((j.1 : ℤ) - (j'.1 : ℤ))) := by
  have hfun : (fun x₀ : ℝ ↦ sqNormEstimator T ψ g m d u x₀) =
      fun x₀ : ℝ ↦ (1 / (m : ℝ)) * ∑ i : Fin m, rowEnergy T ψ g m d u i x₀ :=
    funext (sqNormEstimator_def T ψ g m d u)
  rw [hfun, integral_const_mul, integral_finset_sum' _ fun i _ ↦
    integrable_rowEnergy_of_bdd hT hψ hB g m d u i]
  simp_rw [integral_rowEnergy_eq hT hψ hB g m d u]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← mul_assoc, one_div_mul_cancel (Nat.cast_ne_zero.mpr hm.ne'), one_mul]

/-! ### Section 3, Lemma 1: Bias is Dimension-Free -/

/-- Index pairs $(j, j') \in \mathrm{Fin}\,d \times \mathrm{Fin}\,d$ separated by positive column
lag $j' - j = k$. -/
def lagPairs (d k : ℕ) : Finset (Fin d × Fin d) :=
  Finset.univ.filter fun p : Fin d × Fin d ↦ p.1.1 + k = p.2.1

@[simp]
lemma mem_lagPairs {d k : ℕ} {p : Fin d × Fin d} :
    p ∈ lagPairs d k ↔ p.1.1 + k = p.2.1 := by
  simp [lagPairs]

private lemma injOn_fst_lagPairs (d k : ℕ) :
    Set.InjOn Prod.fst (lagPairs d k : Set (Fin d × Fin d)) := by
  intro p hp q hq hfst
  simp only [Finset.mem_coe, mem_lagPairs] at hp hq
  have h1 : p.1.1 = q.1.1 := congrArg Fin.val hfst
  ext <;> [exact h1; omega]

private lemma card_lagPairs_le (d k : ℕ) : (lagPairs d k).card ≤ d := by
  simpa [Finset.card_univ, Fintype.card_fin] using
    Finset.card_le_card_of_injOn Prod.fst (fun _ _ ↦ Finset.mem_univ _) (injOn_fst_lagPairs d k)

/-- Cauchy--Schwarz lag bound from the proof of Lemma 1:
for every lag $k$, $\sum_{j + k < d} |u_j u_{j+k}| \le \|u\|_2^2$.
Source: Section 3, proof of Lemma 1, line 64 of `arXiv:2608.13078v1`. -/
theorem sum_abs_mul_lagPairs_le_norm_sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    (∑ p ∈ lagPairs d k, |u p.1 * u p.2|) ≤ ‖u‖ ^ 2 := by
  have hsum2 : 2 * (∑ p ∈ lagPairs d k, |u p.1 * u p.2|) ≤
      (∑ p ∈ lagPairs d k, u p.1 ^ 2) + ∑ p ∈ lagPairs d k, u p.2 ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    rw [abs_mul, ← mul_assoc]
    exact (two_mul_le_add_sq (|u p.1|) (|u p.2|)).trans (by simp [sq_abs])
  have hinj2 : Set.InjOn Prod.snd (lagPairs d k : Set (Fin d × Fin d)) := by
    intro p hp q hq hsnd
    simp only [Finset.mem_coe, mem_lagPairs] at hp hq
    have h2 : p.2.1 = q.2.1 := congrArg Fin.val hsnd
    ext <;> [omega; exact h2]
  have hle1 : (∑ p ∈ lagPairs d k, u p.1 ^ 2) ≤ ∑ i : Fin d, u i ^ 2 := by
    rw [← Finset.sum_image (f := fun i : Fin d ↦ u i ^ 2) (injOn_fst_lagPairs d k)]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (u i)
  have hle2 : (∑ p ∈ lagPairs d k, u p.2 ^ 2) ≤ ∑ i : Fin d, u i ^ 2 := by
    rw [← Finset.sum_image (f := fun i : Fin d ↦ u i ^ 2) hinj2]
    exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (u i)
  have hnorm : (∑ i : Fin d, u i ^ 2) = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  linarith

private lemma sum_geom_Ico_one_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    (∑ k ∈ Finset.Ico 1 d, r ^ k) ≤ r / (1 - r) := by
  rcases le_or_gt d 1 with hd | hd
  · rw [Finset.Ico_eq_empty_of_le hd, Finset.sum_empty]
    exact div_nonneg hr0 (by linarith)
  · rw [le_div_iff₀ (by linarith)]
    have htel : (∑ k ∈ Finset.Ico 1 d, r ^ k) * (r - 1) = r ^ d - r := by
      have h1 : (∑ k ∈ Finset.Ico 1 d, r ^ k) * (r - 1) =
          ∑ k ∈ Finset.Ico 1 d, (r ^ (k + 1) - r ^ k) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [h1, Finset.sum_Ico_sub (fun k ↦ r ^ k) hd.le, pow_one]
    linarith [pow_nonneg hr0 d]

private lemma sum_geom_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, r ^ k) ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (by linarith), geom_sum_mul_neg]
  linarith [pow_nonneg hr0 n]

private lemma sum_double_fin_eq_diag_add_two_lagPairs {d : ℕ} (F : Fin d → Fin d → ℝ)
    (hsym : ∀ i j : Fin d, F i j = F j i) :
    (∑ i : Fin d, ∑ j : Fin d, F i j) =
      (∑ i : Fin d, F i i) + 2 * ∑ k ∈ Finset.Ico 1 d, ∑ p ∈ lagPairs d k, F p.1 p.2 := by
  rw [← Fintype.sum_prod_type']
  let sEq := Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 = p.2
  let sLt := Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 < p.2
  let sGt := Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 < p.1
  have hpart : (Finset.univ : Finset (Fin d × Fin d)) = sEq ∪ (sLt ∪ sGt) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, sEq, sLt, sGt,
      true_and, true_iff]
    rcases lt_trichotomy i j with h | rfl | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr h)
  have hd1 : Disjoint sEq (sLt ∪ sGt) := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, sEq, sLt, sGt,
      true_and] at h1 h2
    rcases h2 with h2 | h2 <;> subst h1 <;> exact lt_irrefl _ h2
  have hd2 : Disjoint sLt sGt := Finset.disjoint_left.mpr fun ⟨i, j⟩ h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, sLt, sGt, true_and] at h1 h2
    exact lt_asymm h1 h2
  change (∑ p ∈ (Finset.univ : Finset (Fin d × Fin d)), F p.1 p.2) = _
  rw [hpart, Finset.sum_union hd1, Finset.sum_union hd2]
  have hdiag : (∑ p ∈ sEq, F p.1 p.2) = ∑ i : Fin d, F i i := by
    refine Finset.sum_bij (fun p _ ↦ p.1) (fun _ _ ↦ Finset.mem_univ _) ?_
      (fun i _ ↦ ⟨(i, i), by simp [sEq], rfl⟩) ?_
    · intro p₁ hp₁ p₂ hp₂ hfst
      simp only [Finset.mem_filter, Finset.mem_univ, sEq, true_and] at hp₁ hp₂
      ext <;> [exact congrArg Fin.val hfst; rw [← hp₁, ← hp₂, hfst]]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, sEq, true_and] at hp; rw [hp]
  have hswap : (∑ p ∈ sGt, F p.1 p.2) = ∑ p ∈ sLt, F p.1 p.2 := by
    refine Finset.sum_bij (fun p _ ↦ p.swap) (fun ⟨_, _⟩ hp ↦ by simpa [sLt, sGt] using hp)
      (fun _ _ _ _ h ↦ Prod.swap_injective h)
      (fun ⟨i, j⟩ hp ↦ ⟨(j, i), by simpa [sLt, sGt] using hp, rfl⟩) (fun ⟨i, j⟩ _ ↦ hsym i j)
  have hlag : (∑ p ∈ sLt, F p.1 p.2) = ∑ k ∈ Finset.Ico 1 d, ∑ p ∈ lagPairs d k, F p.1 p.2 := by
    rw [← Finset.sum_biUnion]
    · congr 1
      ext ⟨i, j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, sLt, true_and, Finset.mem_biUnion,
        Finset.mem_Ico, mem_lagPairs]
      exact ⟨fun hij ↦ ⟨j.1 - i.1, ⟨by have : i.1 < j.1 := hij; omega,
        by have : i.1 < j.1 := hij; omega⟩, by have : i.1 < j.1 := hij; omega⟩,
        fun ⟨_, ⟨_, _⟩, hsum⟩ ↦ Fin.lt_def.mpr (by omega)⟩
    · intro k₁ _ k₂ _ hk
      exact Finset.disjoint_left.mpr fun p h1 h2 ↦ by
        rw [mem_lagPairs] at h1 h2; omega
  rw [hdiag, hswap, hlag]; ring

/-- **Lemma 1 (general vector version)**:
For every vector $u \in \mathbb{R}^d$,
$\big|\mathbb{E} S(u) - \|u\|_2^2\big| \le
\frac{2 C \theta^g}{1 - \theta^g}\|u\|_2^2 = b(g)\|u\|_2^2$.
Source: Section 3, Lemma 1, lines 60--65 of `arXiv:2608.13078v1`. -/
theorem lem_bias_general {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    {g : ℕ} (hg : 1 ≤ g) {m : ℕ} (hm : 0 < m) (d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    |(∫ x₀, sqNormEstimator T ψ g m d u x₀ ∂μ) - ‖u‖ ^ 2| ≤
      biasBound C θ g * ‖u‖ ^ 2 := by
  rw [integral_sqNormEstimator_eq hT hψ hB g hm d u]
  let F : Fin d → Fin d → ℝ := fun j j' ↦
    u j * u j' * autocorrelation T μ ψ (g * Int.natAbs ((j.1 : ℤ) - (j'.1 : ℤ)))
  have hsym : ∀ i j : Fin d, F i j = F j i := fun i j ↦ by
    dsimp [F]
    have habs : Int.natAbs ((i.1 : ℤ) - (j.1 : ℤ)) = Int.natAbs ((j.1 : ℤ) - (i.1 : ℤ)) := by
      rw [← Int.natAbs_neg]; congr 1; ring
    rw [habs, mul_comm (u i) (u j)]
  rw [sum_double_fin_eq_diag_add_two_lagPairs F hsym]
  have hdiag : (∑ i : Fin d, F i i) = ‖u‖ ^ 2 := by
    dsimp [F]
    simp only [sub_self, Int.natAbs_zero, mul_zero, hsg.autocorrelation_zero_eq_one, mul_one]
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs, sq]
  rw [hdiag, add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h1 : |∑ k ∈ Finset.Ico 1 d, ∑ p ∈ lagPairs d k, F p.1 p.2| ≤
      ∑ k ∈ Finset.Ico 1 d, (C * (θ ^ g) ^ k) * ‖u‖ ^ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans ?_)
    have hlag_eq : (∑ p ∈ lagPairs d k, |F p.1 p.2|) =
        |autocorrelation T μ ψ (g * k)| * ∑ p ∈ lagPairs d k, |u p.1 * u p.2| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [mem_lagPairs] at hp
      dsimp [F]
      rw [show Int.natAbs ((p.1.1 : ℤ) - (p.2.1 : ℤ)) = k by omega, abs_mul, mul_comm]
    rw [hlag_eq]
    exact mul_le_mul (by rw [← pow_mul]; exact hsg.abs_autocorrelation_le (g * k))
      (sum_abs_mul_lagPairs_le_norm_sq u k) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (mul_nonneg hsg.nonneg_C (pow_nonneg (pow_nonneg hsg.nonneg_θ g) k))
  have h2 : 2 * (∑ k ∈ Finset.Ico 1 d, (C * (θ ^ g) ^ k) * ‖u‖ ^ 2) ≤
      biasBound C θ g * ‖u‖ ^ 2 := by
    have hfac : 2 * (∑ k ∈ Finset.Ico 1 d, (C * (θ ^ g) ^ k) * ‖u‖ ^ 2) =
        (2 * C * ∑ k ∈ Finset.Ico 1 d, (θ ^ g) ^ k) * ‖u‖ ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [hfac]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖u‖)
    rw [biasBound_def, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left
      (sum_geom_Ico_one_le (pow_nonneg hsg.nonneg_θ g)
        (pow_lt_one₀ hsg.nonneg_θ hsg.θ_lt_one (by omega)) d)
      (mul_nonneg (by norm_num) hsg.nonneg_C)
  exact (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans h2

/-- **Lemma 1 (Bias is dimension-free)**:
For every unit vector $u$ ($\|u\|_2 = 1$),
$\big|\mathbb{E} S(u) - \|u\|_2^2\big| \le 2 C \theta^g / (1 - \theta^g) =: b(g)$.
Source: Section 3, Lemma 1, lines 60--62 of `arXiv:2608.13078v1`. -/
theorem lem_bias {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    {g : ℕ} (hg : 1 ≤ g) {m : ℕ} (hm : 0 < m) {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    |(∫ x₀, sqNormEstimator T ψ g m d u x₀ ∂μ) - ‖u‖ ^ 2| ≤
      2 * C * θ ^ g / (1 - θ ^ g) := by
  have h := lem_bias_general hT hψ hB hsg hg hm d u
  rw [hu, one_pow, mul_one, biasBound_def] at h
  simpa [hu] using h

/-- Unit-vector form of Lemma 1 written directly as
$|\mathbb{E} S(u) - 1| \le b(g)$. -/
theorem abs_expectation_sqNormEstimator_sub_one_le_biasBound
    {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C θ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ)
    {g : ℕ} (hg : 1 ≤ g) {m : ℕ} (hm : 0 < m) {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    |(∫ x₀, sqNormEstimator T ψ g m d u x₀ ∂μ) - 1| ≤ biasBound C θ g := by
  simpa [hu] using lem_bias_general hT hψ hB hsg hg hm d u

/-- Sampling-gap threshold from Section 3, line 66:
if $g \ge \log(4C/\varepsilon)/\log(1/\theta)$, then the numerator term satisfies
$2 C \theta^g \le \varepsilon / 2$. -/
theorem two_mul_pow_le_half_eps_of_gap {C θ ε : ℝ} {g : ℕ}
    (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε)
    (hgap : Real.log (4 * C / ε) / Real.log (1 / θ) ≤ (g : ℝ)) :
    2 * C * θ ^ g ≤ ε / 2 := by
  have hlog : 0 < Real.log (1 / θ) := by
    rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hθ0 hθ1)
  have hle : 4 * C / ε ≤ (θ ^ g)⁻¹ := by
    have hmul := (div_le_iff₀ hlog).mp hgap
    rw [← Real.log_pow (1 / θ) g, Real.log_le_log_iff (by positivity) (by positivity),
      one_div, inv_pow] at hmul
    exact hmul
  have hθg : 0 < θ ^ g := pow_pos hθ0 g
  have h1 : 4 * C / ε * θ ^ g ≤ 1 := by
    calc 4 * C / ε * θ ^ g ≤ (θ ^ g)⁻¹ * θ ^ g := mul_le_mul_of_nonneg_right hle hθg.le
      _ = 1 := inv_mul_cancel₀ hθg.ne'
  have h2 := mul_le_mul_of_nonneg_left h1 hε.le
  rw [← mul_assoc, mul_div_cancel₀ _ hε.ne', mul_one] at h2
  linarith

/-- Exact equivalence for the bias-threshold condition $b(g) \le \varepsilon / 2$:
$2 C \theta^g / (1 - \theta^g) \le \varepsilon / 2$ holds if and only if
$g \ge \log((4C + \varepsilon)/\varepsilon)/\log(1/\theta)$.
Source: sharp repair of Section 3, line 66 of `arXiv:2608.13078v1`. -/
theorem biasBound_le_half_eps_iff {C θ ε : ℝ} {g : ℕ}
    (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hg : 1 ≤ g) :
    biasBound C θ g ≤ ε / 2 ↔
      Real.log ((4 * C + ε) / ε) / Real.log (1 / θ) ≤ (g : ℝ) := by
  have hθg : 0 < θ ^ g := pow_pos hθ0 g
  have hθg_lt : θ ^ g < 1 := pow_lt_one₀ hθ0.le hθ1 (by omega)
  have hlog : 0 < Real.log (1 / θ) := by
    rw [one_div, Real.log_inv]; exact neg_pos.mpr (Real.log_neg hθ0 hθ1)
  rw [biasBound_def, div_le_iff₀ (by linarith), div_le_iff₀ hlog,
    ← Real.log_pow (1 / θ) g, Real.log_le_log_iff (by positivity) (by positivity),
    one_div, inv_pow, div_le_iff₀ hε]
  constructor <;> intro h
  · have hmul : (4 * C + ε) * θ ^ g ≤ ε := by linarith
    have := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hθg.le)
    rwa [mul_assoc, mul_inv_cancel₀ hθg.ne', mul_one, mul_comm ε] at this
  · have := mul_le_mul_of_nonneg_right h hθg.le
    rw [mul_comm ((θ ^ g)⁻¹) ε, mul_assoc, inv_mul_cancel₀ hθg.ne', mul_one] at this
    linarith

/-- Exact sampling-gap threshold ensuring $b(g) = 2C\theta^g/(1 - \theta^g) \le \varepsilon / 2$:
$g \ge \log((4C + \varepsilon)/\varepsilon)/\log(1/\theta)$ implies $b(g) \le \varepsilon / 2$.
Source: Section 3, line 66 and Theorem 1, line 77 of `arXiv:2608.13078v1`. -/
theorem biasBound_le_half_eps_of_gap {C θ ε : ℝ} {g : ℕ}
    (hC : 0 < C) (hθ0 : 0 < θ) (hθ1 : θ < 1) (hε : 0 < ε) (hg : 1 ≤ g)
    (hgap : Real.log ((4 * C + ε) / ε) / Real.log (1 / θ) ≤ (g : ℝ)) :
    biasBound C θ g ≤ ε / 2 :=
  (biasBound_le_half_eps_iff hC hθ0 hθ1 hε hg).mpr hgap

/-- Counterexample refuting the denominator-free gap threshold in Section 3, line 66 of
`arXiv:2608.13078v1`: for $C = 1$, $\theta = 1/2$, $\varepsilon = 1/2$, and $g = 3$, one has
$g \ge \log(4C/\varepsilon)/\log(1/\theta)$ yet $b(g) = 2/7 > 1/4 = \varepsilon/2$. -/
theorem not_biasBound_le_half_eps_of_paper_gap :
    ∃ (C θ ε : ℝ) (g : ℕ),
      0 < C ∧ 0 < θ ∧ θ < 1 ∧ 0 < ε ∧ ε < 1 ∧ 1 ≤ g ∧
      Real.log (4 * C / ε) / Real.log (1 / θ) ≤ (g : ℝ) ∧
      ε / 2 < biasBound C θ g := by
  refine ⟨1, 1 / 2, 1 / 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by decide, ?_, by rw [biasBound_def]; norm_num⟩
  have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show (4 * (1 : ℝ) / (1 / 2)) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
    show (1 : ℝ) / (1 / 2) = 2 by norm_num, Real.log_pow, Nat.cast_ofNat,
    mul_div_cancel_right₀ _ hlog2]

/-! ### Section 3, Lemma 2: Row-Energy Bounds and Variance Decomposition -/

private lemma rowEnergy_le_sup_norm_of_forall_col {T : ℝ → ℝ} {ψ : ℝ → ℝ} {B : ℝ}
    {g m d : ℕ} {u : EuclideanSpace ℝ (Fin d)} {i : Fin m} {x₀ : ℝ}
    (hcol : ∀ j : Fin d, |pisotMatrix T ψ g m d x₀ i j| ≤ B) :
    rowEnergy T ψ g m d u i x₀ ≤ B ^ 2 * (d : ℝ) * ‖u‖ ^ 2 := by
  rw [rowEnergy_def]
  have hsq : ⟪pisotRow T ψ g m d x₀ i, u⟫ ^ 2 ≤ ‖pisotRow T ψ g m d x₀ i‖ ^ 2 * ‖u‖ ^ 2 := by
    calc ⟪pisotRow T ψ g m d x₀ i, u⟫ ^ 2 = |⟪pisotRow T ψ g m d x₀ i, u⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖pisotRow T ψ g m d x₀ i‖ * ‖u‖) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
      _ = ‖pisotRow T ψ g m d x₀ i‖ ^ 2 * ‖u‖ ^ 2 := mul_pow _ _ 2
  refine hsq.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg ‖u‖))
  rw [EuclideanSpace.norm_sq_eq]
  have hrow : (∑ j : Fin d, ‖pisotRow T ψ g m d x₀ i j‖ ^ 2) ≤ ∑ _j : Fin d, B ^ 2 :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [pisotRow_apply, Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hcol j) 2
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] using hrow

/-- Pointwise Cauchy--Schwarz sup-norm bound on a single row's energy:
if $|\psi(x)| \le B$ for all $x$, then $\langle a_i(x_0), u\rangle^2 \le B^2 d \|u\|_2^2$.
Source: Section 3, proof of Lemma 2, line 72 of `arXiv:2608.13078v1`. -/
theorem rowEnergy_le_sup_norm {T : ℝ → ℝ} {ψ : ℝ → ℝ} {B : ℝ}
    (hB : ∀ x, |ψ x| ≤ B) (g m d : ℕ) (u : EuclideanSpace ℝ (Fin d))
    (i : Fin m) (x₀ : ℝ) :
    rowEnergy T ψ g m d u i x₀ ≤ B ^ 2 * (d : ℝ) * ‖u‖ ^ 2 :=
  rowEnergy_le_sup_norm_of_forall_col fun _ ↦ by rw [pisotMatrix_apply]; exact hB _

/-- Almost-everywhere Cauchy--Schwarz sup-norm bound on a single row's energy under a
measure-preserving map `T` and an a.e.-bounded observable `ψ`. -/
theorem ae_rowEnergy_le_sup_norm {T : ℝ → ℝ} {μ : Measure ℝ}
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B)
    (g m d : ℕ) (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    ∀ᵐ x₀ ∂μ, rowEnergy T ψ g m d u i x₀ ≤ B ^ 2 * (d : ℝ) * ‖u‖ ^ 2 := by
  have hall : ∀ᵐ x₀ ∂μ, ∀ j : Fin d, |ψ ((T^[(i.1 * d + j.1) * g]) x₀)| ≤ B :=
    ae_all_iff.mpr fun j ↦ (hT.iterate ((i.1 * d + j.1) * g)).quasiMeasurePreserving.ae hB
  filter_upwards [hall] with x₀ hx₀
  exact rowEnergy_le_sup_norm_of_forall_col fun j ↦ by rw [pisotMatrix_apply]; exact hx₀ j

/-- Any a.e.-bounded measurable observable $\psi$ under a measure-preserving map $T$ induces $L^2$
row-energy observables `rowEnergy T ψ g m d u i`. -/
theorem memLp_rowEnergy_of_bdd {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i : Fin m) :
    MemLp (rowEnergy T ψ g m d u i) 2 μ := by
  have hmeas : Measurable (rowEnergy T ψ g m d u i) := by
    rw [show rowEnergy T ψ g m d u i = fun x₀ ↦
      (∑ j : Fin d, pisotMatrix T ψ g m d x₀ i j * u j) ^ 2 from
      funext (rowEnergy_apply T ψ g m d u i)]
    exact (Finset.measurable_sum _ fun j _ ↦
      (measurable_pisotMatrix_entry hT.measurable hψ g m d i j).mul measurable_const).pow_const 2
  refine MemLp.of_bound hmeas.aestronglyMeasurable (B ^ 2 * (d : ℝ) * ‖u‖ ^ 2) ?_
  filter_upwards [ae_rowEnergy_le_sup_norm hT hB g m d u i] with x₀ hx₀
  rwa [Real.norm_eq_abs, abs_of_nonneg (rowEnergy_nonneg T ψ g m d u i x₀)]

/-- Any a.e.-bounded measurable observable $\psi$ under a measure-preserving map $T$ induces an
$L^2$ squared-norm estimator `sqNormEstimator T ψ g m d u`. -/
theorem memLp_sqNormEstimator_of_bdd {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    MemLp (sqNormEstimator T ψ g m d u) 2 μ := by
  rw [show sqNormEstimator T ψ g m d u = fun x₀ ↦
    (1 / (m : ℝ)) * ∑ i : Fin m, rowEnergy T ψ g m d u i x₀ from
    funext (sqNormEstimator_def T ψ g m d u)]
  exact (memLp_finset_sum' Finset.univ fun i _ ↦
    memLp_rowEnergy_of_bdd hT hψ hB g m d u i).const_mul (1 / (m : ℝ))

/-- Elementary sup-norm diagonal variance bound from Lemma 2:
if $|\psi(x)| \le B$ a.e. and $\|u\|_2 = 1$, then
$\mathrm{Var}(\langle a_i, u\rangle^2) \le B^4 d^2$.
Source: Section 3, proof of Lemma 2, line 72 of `arXiv:2608.13078v1`. -/
theorem variance_rowEnergy_le_sup_norm {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (g m d : ℕ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (i : Fin m) :
    variance (rowEnergy T ψ g m d u i) μ ≤ B ^ 4 * (d : ℝ) ^ 2 := by
  refine (variance_le_expectation_sq
    (memLp_rowEnergy_of_bdd hT hψ hB g m d u i).aestronglyMeasurable).trans ?_
  have hle : (∫ x₀, (rowEnergy T ψ g m d u i x₀) ^ 2 ∂μ) ≤
      ∫ _x₀, (B ^ 4 * (d : ℝ) ^ 2) ∂μ := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (integrable_const _) ?_
    filter_upwards [ae_rowEnergy_le_sup_norm hT hB g m d u i] with x₀ h1
    rw [hu, one_pow, mul_one] at h1
    have h2 := pow_le_pow_left₀ (rowEnergy_nonneg T ψ g m d u i x₀) h1 2
    linarith [show (B ^ 2 * (d : ℝ)) ^ 2 = B ^ 4 * (d : ℝ) ^ 2 by ring]
  simpa [integral_const, probReal_univ] using hle

/-- Variance decomposition of $S(u)$ into row-energy covariances:
$\mathrm{Var}(S(u)) = m^{-2}\sum_{i, i'}
\mathrm{Cov}(\langle a_i, u\rangle^2, \langle a_{i'}, u\rangle^2)$.
Source: Section 3, proof of Lemma 2, line 72 of `arXiv:2608.13078v1`. -/
theorem variance_sqNormEstimator_eq_sum_cov {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (g m d : ℕ) (u : EuclideanSpace ℝ (Fin d)) {ψ : ℝ → ℝ}
    (hmem : ∀ i : Fin m, MemLp (rowEnergy T ψ g m d u i) 2 μ) :
    variance (sqNormEstimator T ψ g m d u) μ =
      (1 / (m : ℝ) ^ 2) *
        ∑ i : Fin m, ∑ i' : Fin m,
          covariance (rowEnergy T ψ g m d u i) (rowEnergy T ψ g m d u i') μ := by
  rw [show sqNormEstimator T ψ g m d u = fun x₀ ↦
      (1 / (m : ℝ)) * ∑ i : Fin m, rowEnergy T ψ g m d u i x₀ from
      funext (sqNormEstimator_def T ψ g m d u),
    variance_const_mul, one_div, inv_pow, ← one_div, variance_fun_sum hmem]

/-- Fourth-order coordinate covariance expansion of the row-energy covariance:
$\mathrm{Cov}(\langle a_i, u\rangle^2, \langle a_{i'}, u\rangle^2) =
\sum_{j_1, j_2, j_3, j_4} u_{j_1} u_{j_2} u_{j_3} u_{j_4}
\mathrm{Cov}(A_{i j_1} A_{i j_2}, A_{i' j_3} A_{i' j_4})$.
Source: Section 3, proof of Lemma 2, lines 72--73 of `arXiv:2608.13078v1`. -/
theorem cov_rowEnergy_eq_sum_fourth_order {T : ℝ → ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) (g m d : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) (i i' : Fin m) :
    covariance (rowEnergy T ψ g m d u i) (rowEnergy T ψ g m d u i') μ =
      ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        (u p.1 * u p.2) * (u q.1 * u q.2) *
          covariance
            (fun x₀ ↦ pisotMatrix T ψ g m d x₀ i p.1 * pisotMatrix T ψ g m d x₀ i p.2)
            (fun x₀ ↦ pisotMatrix T ψ g m d x₀ i' q.1 * pisotMatrix T ψ g m d x₀ i' q.2) μ := by
  let X : Fin d × Fin d → ℝ → ℝ := fun p x₀ ↦
    (u p.1 * u p.2) * (pisotMatrix T ψ g m d x₀ i p.1 * pisotMatrix T ψ g m d x₀ i p.2)
  let Y : Fin d × Fin d → ℝ → ℝ := fun q x₀ ↦
    (u q.1 * u q.2) * (pisotMatrix T ψ g m d x₀ i' q.1 * pisotMatrix T ψ g m d x₀ i' q.2)
  have hX_eq : rowEnergy T ψ g m d u i = fun x₀ ↦ ∑ p : Fin d × Fin d, X p x₀ :=
    funext fun x₀ ↦ by rw [rowEnergy_eq_double_sum, ← Fintype.sum_prod_type']
  have hY_eq : rowEnergy T ψ g m d u i' = fun x₀ ↦ ∑ q : Fin d × Fin d, Y q x₀ :=
    funext fun x₀ ↦ by rw [rowEnergy_eq_double_sum, ← Fintype.sum_prod_type']
  have hX_mem : ∀ p : Fin d × Fin d, MemLp (X p) 2 μ := fun p ↦
    (memLp_pisotMatrix_mul_of_bdd hT hψ hB g m d i i p.1 p.2).const_mul (u p.1 * u p.2)
  have hY_mem : ∀ q : Fin d × Fin d, MemLp (Y q) 2 μ := fun q ↦
    (memLp_pisotMatrix_mul_of_bdd hT hψ hB g m d i' i' q.1 q.2).const_mul (u q.1 * u q.2)
  rw [hX_eq, hY_eq, covariance_fun_sum_fun_sum hX_mem hY_mem]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  dsimp [X, Y]
  rw [covariance_const_mul_left, covariance_const_mul_right]; ring

/-! ### Lemma 2 (a): Elementary Sup-Norm Variance Bound via `HasFourPointDecay` -/

/-- Counterexample refuting the informal claim in Section 3, line 72 of `arXiv:2608.13078v1` that
distinct rows $i \ne i'$ are separated by orbit lag at least $g d |i - i'|$: for $d \ge 2$ and
$g \ge 1$, the last entry of row $0$ lies at orbit time $(d - 1) g$ and the first entry of row $1$
lies at orbit time $d g$, whose separation is $g < g d$. -/
theorem not_row_orbit_lag_ge_mul_d {g d : ℕ} (hg : 1 ≤ g) (hd : 2 ≤ d) :
    ∃ (i i' : Fin 2) (j j' : Fin d),
      i < i' ∧
      (i.1 * d + j.1) * g = (d - 1) * g ∧
      (i'.1 * d + j'.1) * g = d * g ∧
      (i'.1 * d + j'.1) * g - (i.1 * d + j.1) * g = g ∧
      (i'.1 * d + j'.1) * g - (i.1 * d + j.1) * g <
        g * d * Int.natAbs ((i.1 : ℤ) - (i'.1 : ℤ)) := by
  have hsub : d * g - (d - 1) * g = g := by
    rw [← Nat.sub_mul, show d - (d - 1) = 1 by omega, one_mul]
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ⟨d - 1, by omega⟩, ⟨0, by omega⟩, by decide,
    by simp, by simp, by simpa using hsub, ?_⟩
  have hlt : g < g * d := by nlinarith
  simpa [hsub] using hlt

/-- Exact minimum orbit-time separation between distinct rows $i < i'$: every pair of entries
in row $i$ precedes every pair in row $i'$ by at least $g(d(i' - i - 1) + 1)$ steps. -/
lemma row_orbit_separation_le {g m d : ℕ} {i i' : Fin m} (hii' : i < i')
    (j₁ j₂ j₃ j₄ : Fin d) :
    let t₁ := (i.1 * d + j₁.1) * g
    let t₂ := (i.1 * d + j₂.1) * g
    let t₃ := (i'.1 * d + j₃.1) * g
    let t₄ := (i'.1 * d + j₄.1) * g
    max t₁ t₂ ≤ min t₃ t₄ ∧
      g * (d * (i'.1 - i.1 - 1) + 1) ≤ min t₃ t₄ - max t₁ t₂ := by
  have hi : i.1 + 1 ≤ i'.1 := hii'
  have hj12 : max j₁.1 j₂.1 + 1 ≤ d := by have := j₁.2; have := j₂.2; omega
  have hbase : (i.1 * d + max j₁.1 j₂.1) + (d * (i'.1 - i.1 - 1) + 1) ≤
      i'.1 * d + min j₃.1 j₄.1 := by
    have hmul : (i.1 + 1 + (i'.1 - i.1 - 1)) * d = i'.1 * d := by congr 1; omega
    calc (i.1 * d + max j₁.1 j₂.1) + (d * (i'.1 - i.1 - 1) + 1)
        = i.1 * d + (max j₁.1 j₂.1 + 1) + (i'.1 - i.1 - 1) * d := by ring
      _ ≤ i.1 * d + d + (i'.1 - i.1 - 1) * d := by omega
      _ = (i.1 + 1 + (i'.1 - i.1 - 1)) * d := by ring
      _ = i'.1 * d := hmul
      _ ≤ i'.1 * d + min j₃.1 j₄.1 := Nat.le_add_right _ _
  have hmax : max ((i.1 * d + j₁.1) * g) ((i.1 * d + j₂.1) * g) =
      (i.1 * d + max j₁.1 j₂.1) * g := by
    rcases le_total j₁.1 j₂.1 with h | h
    · rw [max_eq_right h, max_eq_right (Nat.mul_le_mul_right g (Nat.add_le_add_left h _))]
    · rw [max_eq_left h, max_eq_left (Nat.mul_le_mul_right g (Nat.add_le_add_left h _))]
  have hmin : min ((i'.1 * d + j₃.1) * g) ((i'.1 * d + j₄.1) * g) =
      (i'.1 * d + min j₃.1 j₄.1) * g := by
    rcases le_total j₃.1 j₄.1 with h | h
    · rw [min_eq_left h, min_eq_left (Nat.mul_le_mul_right g (Nat.add_le_add_left h _))]
    · rw [min_eq_right h, min_eq_right (Nat.mul_le_mul_right g (Nat.add_le_add_left h _))]
  dsimp only
  rw [hmax, hmin]
  have hmul_le : (i.1 * d + max j₁.1 j₂.1) * g + g * (d * (i'.1 - i.1 - 1) + 1) ≤
      (i'.1 * d + min j₃.1 j₄.1) * g := by
    have := Nat.mul_le_mul_right g hbase
    linarith [add_mul (i.1 * d + max j₁.1 j₂.1) (d * (i'.1 - i.1 - 1) + 1) g,
      mul_comm (d * (i'.1 - i.1 - 1) + 1) g]
  exact ⟨by omega, by omega⟩

private lemma measurePreserving_integral_comp' {T : ℝ → ℝ} {μ : Measure ℝ}
    (hT : MeasurePreserving T μ μ) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x, f (T x) ∂μ) = ∫ y, f y ∂μ := by
  have hmap := hT.map_eq
  simpa [hmap] using (integral_map hT.measurable.aemeasurable
    (by rw [hmap]; exact hf.aestronglyMeasurable : AEStronglyMeasurable f (μ.map T))).symm

private lemma abs_cov_ordered_four_le {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C₄ θ : ℝ} (h4 : HasFourPointDecay T μ ψ C₄ θ)
    {t₁ t₂ t₃ t₄ : ℕ} (hsep : max t₁ t₂ ≤ min t₃ t₄) :
    |covariance (fun x ↦ ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x))
      (fun x ↦ ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x)) μ| ≤
      C₄ * θ ^ (min t₃ t₄ - max t₁ t₂) := by
  let s := min t₁ t₂; let a := max t₁ t₂ - s; let b := min t₃ t₄ - s; let c := max t₃ t₄ - s
  have ha0 : s ≤ max t₁ t₂ := min_le_max
  have hb0 : s ≤ min t₃ t₄ := ha0.trans hsep
  have hc0 : s ≤ max t₃ t₄ := hb0.trans min_le_max
  have h12 : (fun x ↦ ψ ((T^[t₁]) x) * ψ ((T^[t₂]) x)) =
      fun x ↦ ψ ((T^[s]) x) * ψ ((T^[a + s]) x) := funext fun x ↦ by
    rw [Nat.sub_add_cancel ha0]
    rcases le_total t₁ t₂ with h | h
    · simp [s, min_eq_left h, max_eq_right h]
    · simp [s, min_eq_right h, max_eq_left h, mul_comm]
  have h34 : (fun x ↦ ψ ((T^[t₃]) x) * ψ ((T^[t₄]) x)) =
      fun x ↦ ψ ((T^[b + s]) x) * ψ ((T^[c + s]) x) := funext fun x ↦ by
    rw [Nat.sub_add_cancel hb0, Nat.sub_add_cancel hc0]
    rcases le_total t₃ t₄ with h | h
    · simp [min_eq_left h, max_eq_right h]
    · simp [min_eq_right h, max_eq_left h, mul_comm]
  let f : ℝ → ℝ := fun y ↦ ψ y * ψ ((T^[a]) y)
  let g : ℝ → ℝ := fun y ↦ ψ ((T^[b]) y) * ψ ((T^[c]) y)
  have hf_meas : Measurable f := hψ.mul (hψ.comp (hT.iterate a).measurable)
  have hg_meas : Measurable g :=
    (hψ.comp (hT.iterate b).measurable).mul (hψ.comp (hT.iterate c).measurable)
  have hshift : covariance (fun x ↦ ψ ((T^[s]) x) * ψ ((T^[a + s]) x))
      (fun x ↦ ψ ((T^[b + s]) x) * ψ ((T^[c + s]) x)) μ = covariance f g μ := by
    rw [covariance_eq_sub (memLp_iterate_mul_of_bdd hT hψ hB s (a + s))
        (memLp_iterate_mul_of_bdd hT hψ hB (b + s) (c + s)),
      covariance_eq_sub (by simpa [f] using memLp_iterate_mul_of_bdd hT hψ hB 0 a)
        (memLp_iterate_mul_of_bdd hT hψ hB b c)]
    have h1 : (fun x ↦ ψ ((T^[s]) x) * ψ ((T^[a + s]) x)) = fun x ↦ f ((T^[s]) x) :=
      funext fun x ↦ by simp [f, Function.iterate_add_apply]
    have h2 : (fun x ↦ ψ ((T^[b + s]) x) * ψ ((T^[c + s]) x)) = fun x ↦ g ((T^[s]) x) :=
      funext fun x ↦ by simp [g, Function.iterate_add_apply]
    have h12' : ((fun x ↦ ψ ((T^[s]) x) * ψ ((T^[a + s]) x)) *
        fun x ↦ ψ ((T^[b + s]) x) * ψ ((T^[c + s]) x)) = fun x ↦ (f * g) ((T^[s]) x) :=
      funext fun x ↦ by simp [f, g, Function.iterate_add_apply]
    rw [h12', h1, h2, measurePreserving_integral_comp' (hT.iterate s) (hf_meas.mul hg_meas),
      measurePreserving_integral_comp' (hT.iterate s) hf_meas,
      measurePreserving_integral_comp' (hT.iterate s) hg_meas]
  rw [h12, h34, hshift]
  have hgap : b - a = min t₃ t₄ - max t₁ t₂ := by omega
  simpa [f, g, hgap] using h4.abs_cov_pair_le a b c (by omega) (by omega)

/-- Off-diagonal row-energy covariance bound derived from `HasFourPointDecay`:
for distinct rows $i \ne i'$ and any unit vector $u \in \mathbb{R}^d$,
$|\mathrm{Cov}(\langle a_i, u\rangle^2, \langle a_{i'}, u\rangle^2)| \le
C_4 d^2 \theta^{g(d(|i - i'| - 1) + 1)}$. -/
theorem abs_cov_rowEnergy_le_of_fourPointDecay {T : ℝ → ℝ} {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B) {C₄ θ : ℝ} (h4 : HasFourPointDecay T μ ψ C₄ θ)
    {g m d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    {i i' : Fin m} (hne : i ≠ i') :
    |covariance (rowEnergy T ψ g m d u i) (rowEnergy T ψ g m d u i') μ| ≤
      C₄ * (d : ℝ) ^ 2 * θ ^ (g * (d * (Int.natAbs ((i.1 : ℤ) - (i'.1 : ℤ)) - 1) + 1)) := by
  suffices hlt : ∀ a b : Fin m, a < b →
      |covariance (rowEnergy T ψ g m d u a) (rowEnergy T ψ g m d u b) μ| ≤
        C₄ * (d : ℝ) ^ 2 * θ ^ (g * (d * (b.1 - a.1 - 1) + 1)) by
    rcases lt_or_gt_of_ne hne with hab | hba
    · simpa [show Int.natAbs ((i.1 : ℤ) - (i'.1 : ℤ)) = i'.1 - i.1 by
        have : i.1 < i'.1 := hab; omega] using hlt i i' hab
    · rw [covariance_comm]
      simpa [show Int.natAbs ((i.1 : ℤ) - (i'.1 : ℤ)) = i.1 - i'.1 by
        have : i'.1 < i.1 := hba; omega] using hlt i' i hba
  intro a b hab
  rw [cov_rowEnergy_eq_sum_fourth_order hT hψ hB g m d u a b]
  set E : ℕ := g * (d * (b.1 - a.1 - 1) + 1)
  have hterm (p q : Fin d × Fin d) :
      |((u p.1 * u p.2) * (u q.1 * u q.2)) *
        covariance
          (fun x₀ ↦ pisotMatrix T ψ g m d x₀ a p.1 * pisotMatrix T ψ g m d x₀ a p.2)
          (fun x₀ ↦ pisotMatrix T ψ g m d x₀ b q.1 * pisotMatrix T ψ g m d x₀ b q.2) μ| ≤
        (|u p.1| * |u p.2| * (|u q.1| * |u q.2|)) * (C₄ * θ ^ E) := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    simp only [pisotMatrix_apply]
    obtain ⟨hle, hsep⟩ := row_orbit_separation_le (g := g) hab p.1 p.2 q.1 q.2
    exact (abs_cov_ordered_four_le hT hψ hB h4 hle).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h4.nonneg_θ h4.θ_lt_one.le hsep)
        h4.nonneg_C₄)
  have hsum_le :
      |∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (u p.1 * u p.2) * (u q.1 * u q.2) *
          covariance
            (fun x₀ ↦ pisotMatrix T ψ g m d x₀ a p.1 * pisotMatrix T ψ g m d x₀ a p.2)
            (fun x₀ ↦ pisotMatrix T ψ g m d x₀ b q.1 * pisotMatrix T ψ g m d x₀ b q.2) μ| ≤
        (∑ j : Fin d, |u j|) ^ 4 * (C₄ * θ ^ E) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun p _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ ↦ hterm p q)).trans_eq ?_
    simp_rw [← Finset.sum_mul]
    congr 1
    have hsq : (∑ p : Fin d × Fin d, |u p.1| * |u p.2|) = (∑ j : Fin d, |u j|) ^ 2 := by
      rw [Fintype.sum_prod_type, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
    have h4s : (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        |u p.1| * |u p.2| * (|u q.1| * |u q.2|)) =
        (∑ p : Fin d × Fin d, |u p.1| * |u p.2|) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    rw [h4s, hsq]; ring
  have hcs : (∑ j : Fin d, |u j|) ^ 2 ≤ (d : ℝ) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
      (fun _ ↦ (1 : ℝ)) (fun j ↦ |u j|)
    have hnorm : (∑ j : Fin d, |u j| ^ 2) = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at hsq
      simpa [Real.norm_eq_abs] using hsq.symm
    have hsum1 : (∑ _j : Fin d, (1 : ℝ) ^ 2) = (d : ℝ) := by simp
    have h1 : (∑ j : Fin d, 1 * |u j|) = ∑ j : Fin d, |u j| :=
      Finset.sum_congr rfl fun j _ ↦ one_mul _
    rwa [h1, hsum1, hnorm, mul_one] at h
  have h4_le : (∑ j : Fin d, |u j|) ^ 4 ≤ (d : ℝ) ^ 2 := by
    calc (∑ j : Fin d, |u j|) ^ 4 = ((∑ j : Fin d, |u j|) ^ 2) ^ 2 := by ring
      _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hcs 2
  exact hsum_le.trans
    ((mul_le_mul_of_nonneg_right h4_le
      (mul_nonneg h4.nonneg_C₄ (pow_nonneg h4.nonneg_θ E))).trans_eq (by ring))

/-- Sup-norm variance constant
$V_0^{\mathrm{sup}} := \left(B^4 + \frac{2 C_4 \theta^g}{1 - \theta^{g d}}\right) d^2 =
O(d^2)$ for the elementary sup-norm variance estimate in Lemma 2.
Source: Section 3, Lemma 2, lines 69--72 of `arXiv:2608.13078v1`. -/
noncomputable def supNormVarianceConst (B C₄ θ : ℝ) (g d : ℕ) : ℝ :=
  (B ^ 4 + 2 * C₄ * θ ^ g / (1 - θ ^ (g * d))) * (d : ℝ) ^ 2

lemma supNormVarianceConst_def (B C₄ θ : ℝ) (g d : ℕ) :
    supNormVarianceConst B C₄ θ g d =
      (B ^ 4 + 2 * C₄ * θ ^ g / (1 - θ ^ (g * d))) * (d : ℝ) ^ 2 := by rfl

/-- **Lemma 2 (a) — Elementary sup-norm variance bound via four-point decay**:
If $|\psi(x)| \le B$ a.e. and `HasFourPointDecay T μ ψ C₄ θ` holds, then for every unit vector
$u \in \mathbb{R}^d$, $\mathrm{Var}(S(u)) \le V_0^{\mathrm{sup}} / m$ with
$V_0^{\mathrm{sup}} = (B^4 + 2 C_4 \theta^g / (1 - \theta^{g d})) d^2$.
Source: Section 3, Lemma 2, lines 68--72 of `arXiv:2608.13078v1`. -/
theorem lem_var_sup_norm {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B)
    {C₄ θ : ℝ} (h4 : HasFourPointDecay T μ ψ C₄ θ)
    {g : ℕ} (hg : 1 ≤ g) {m : ℕ} (hm : 0 < m) {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    variance (sqNormEstimator T ψ g m d u) μ ≤
      supNormVarianceConst B C₄ θ g d / (m : ℝ) := by
  have hmem : ∀ i : Fin m, MemLp (rowEnergy T ψ g m d u i) 2 μ :=
    fun i ↦ memLp_rowEnergy_of_bdd hT hψ hB g m d u i
  rw [variance_sqNormEstimator_eq_sum_cov g m d u hmem]
  let F : Fin m → Fin m → ℝ := fun i i' ↦
    covariance (rowEnergy T ψ g m d u i) (rowEnergy T ψ g m d u i') μ
  rw [sum_double_fin_eq_diag_add_two_lagPairs F (fun _ _ ↦ covariance_comm _ _)]
  have hdiag : (∑ i : Fin m, F i i) ≤ (m : ℝ) * (B ^ 4 * (d : ℝ) ^ 2) := by
    calc (∑ i : Fin m, F i i)
        = ∑ i : Fin m, variance (rowEnergy T ψ g m d u i) μ :=
          Finset.sum_congr rfl fun i _ ↦ covariance_self (hmem i).aemeasurable
      _ ≤ ∑ _i : Fin m, (B ^ 4 * (d : ℝ) ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ variance_rowEnergy_le_sup_norm hT hψ hB g m d hu i
      _ = (m : ℝ) * (B ^ 4 * (d : ℝ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hρ0 : 0 ≤ θ ^ (g * d) := pow_nonneg h4.nonneg_θ (g * d)
  have hρ1 : θ ^ (g * d) < 1 :=
    pow_lt_one₀ h4.nonneg_θ h4.θ_lt_one (Nat.mul_pos (by omega) (by omega)).ne'
  have hgeom : (∑ k ∈ Finset.Ico 1 m, (θ ^ (g * d)) ^ (k - 1)) ≤ 1 / (1 - θ ^ (g * d)) := by
    have hbij : (∑ k ∈ Finset.Ico 1 m, (θ ^ (g * d)) ^ (k - 1)) =
        ∑ j ∈ Finset.range (m - 1), (θ ^ (g * d)) ^ j := by
      refine Finset.sum_bij (fun k _ ↦ k - 1)
        (fun k hk ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hk; omega))
        (fun k₁ h1 k₂ h2 h ↦ by rw [Finset.mem_Ico] at h1 h2; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          by omega⟩) (fun _ _ ↦ rfl)
    rw [hbij]; exact sum_geom_range_le hρ0 hρ1 (m - 1)
  have hoff : (∑ k ∈ Finset.Ico 1 m, ∑ p ∈ lagPairs m k, F p.1 p.2) ≤
      (m : ℝ) * (C₄ * (d : ℝ) ^ 2 * θ ^ g * (1 / (1 - θ ^ (g * d)))) := by
    calc (∑ k ∈ Finset.Ico 1 m, ∑ p ∈ lagPairs m k, F p.1 p.2)
        ≤ ∑ k ∈ Finset.Ico 1 m, ∑ _p ∈ lagPairs m k,
            (C₄ * (d : ℝ) ^ 2 * θ ^ g * (θ ^ (g * d)) ^ (k - 1)) := by
          refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun p hp ↦ ?_
          rw [Finset.mem_Ico] at hk; rw [mem_lagPairs] at hp
          have hne : p.1 ≠ p.2 := fun h ↦ by have := congrArg Fin.val h; omega
          have hb := abs_cov_rowEnergy_le_of_fourPointDecay (g := g) hT hψ hB h4 hu hne
          rw [show Int.natAbs ((p.1.1 : ℤ) - (p.2.1 : ℤ)) = k by omega,
            show g * (d * (k - 1) + 1) = g + (g * d) * (k - 1) by ring, pow_add, pow_mul] at hb
          exact (le_abs_self _).trans (by simpa [F, mul_assoc] using hb)
      _ ≤ ∑ k ∈ Finset.Ico 1 m,
            (m : ℝ) * (C₄ * (d : ℝ) ^ 2 * θ ^ g * (θ ^ (g * d)) ^ (k - 1)) :=
          Finset.sum_le_sum fun k _ ↦ by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_lagPairs_le m k))
              (mul_nonneg (mul_nonneg (mul_nonneg h4.nonneg_C₄ (sq_nonneg _))
                (pow_nonneg h4.nonneg_θ g)) (pow_nonneg hρ0 (k - 1)))
      _ = (m : ℝ) * (C₄ * (d : ℝ) ^ 2 * θ ^ g *
            ∑ k ∈ Finset.Ico 1 m, (θ ^ (g * d)) ^ (k - 1)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (m : ℝ) * (C₄ * (d : ℝ) ^ 2 * θ ^ g * (1 / (1 - θ ^ (g * d)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom
            (mul_nonneg (mul_nonneg h4.nonneg_C₄ (sq_nonneg _)) (pow_nonneg h4.nonneg_θ g)))
            (Nat.cast_nonneg m)
  have htotal : (∑ i : Fin m, F i i) + 2 * (∑ k ∈ Finset.Ico 1 m, ∑ p ∈ lagPairs m k, F p.1 p.2) ≤
      (m : ℝ) * supNormVarianceConst B C₄ θ g d := by
    have heq : (m : ℝ) * (B ^ 4 * (d : ℝ) ^ 2) +
        2 * ((m : ℝ) * (C₄ * (d : ℝ) ^ 2 * θ ^ g * (1 / (1 - θ ^ (g * d))))) =
        (m : ℝ) * supNormVarianceConst B C₄ θ g d := by rw [supNormVarianceConst_def]; ring
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  calc (1 / (m : ℝ) ^ 2) *
          ((∑ i : Fin m, F i i) + 2 * ∑ k ∈ Finset.Ico 1 m, ∑ p ∈ lagPairs m k, F p.1 p.2)
      ≤ (1 / (m : ℝ) ^ 2) * ((m : ℝ) * supNormVarianceConst B C₄ θ g d) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = supNormVarianceConst B C₄ θ g d / (m : ℝ) := by field_simp [hm_pos.ne']

/-- Unconditional specialization of Lemma 2 (a) to the $\beta$-transformation `Dynamics.betaMap β`
with its invariant Parry measure `Dynamics.parryMeasure β` and centered normalized coordinate
observable `coordObservable (Dynamics.parryMeasure β)`, valid for every $\beta > 1$. -/
theorem lem_var_sup_norm_betaMap {β : ℝ} (hβ : 1 < β) :
    ∃ V₀ : ℝ, 0 ≤ V₀ ∧
      ∀ (g m d : ℕ) (u : EuclideanSpace ℝ (Fin d)),
        1 ≤ g → 0 < m → 1 ≤ d → ‖u‖ = 1 →
          variance (sqNormEstimator (Dynamics.betaMap β)
            (coordObservable (Dynamics.parryMeasure β)) g m d u)
            (Dynamics.parryMeasure β) ≤
            V₀ * (d : ℝ) ^ 2 / (m : ℝ) := by
  have : IsProbabilityMeasure (Dynamics.parryMeasure β) :=
    Dynamics.isProbabilityMeasure_parryMeasure hβ
  have hT := Dynamics.measurePreserving_betaMap_parryMeasure hβ
  set ψ := coordObservable (Dynamics.parryMeasure β)
  set B := 1 / coordStdDev (Dynamics.parryMeasure β)
  have hψ_meas : Measurable ψ := measurable_coordObservable _
  have hB_ae : ∀ᵐ x ∂(Dynamics.parryMeasure β), |ψ x| ≤ B :=
    ae_abs_coordObservable_parryMeasure_le hβ
  have hB_Ico : ∀ x ∈ Set.Ico (0 : ℝ) 1, |ψ x| ≤ B :=
    fun _ hx ↦ abs_coordObservable_parryMeasure_le hβ hx
  have hbv : BoundedVariationOn ψ (Set.Ico (0 : ℝ) 1) :=
    boundedVariationOn_coordObservable_parryMeasure hβ
  obtain ⟨C, θ, hC, hθ0, hθ1, hdecay⟩ := PaperLib.Dynamics.exists_betaMap_fourPoint_corrDecay hβ
  set C₄ := C * (PaperLib.Dynamics.bvNormIco ψ) ^ 2 * B ^ 2
  have hC₄ : 0 ≤ C₄ := mul_nonneg (mul_nonneg hC.le (sq_nonneg _)) (sq_nonneg _)
  have h4 : HasFourPointDecay (Dynamics.betaMap β) (Dynamics.parryMeasure β) ψ C₄ θ := by
    refine ⟨hC₄, hθ0, hθ1, fun a b c hab hbc ↦ ?_⟩
    rw [covariance_eq_sub (by simpa using memLp_iterate_mul_of_bdd hT hψ_meas hB_ae 0 a)
      (memLp_iterate_mul_of_bdd hT hψ_meas hB_ae b c)]
    simpa [C₄, mul_assoc, mul_comm, mul_left_comm] using
      hdecay ψ B hbv hψ_meas hB_Ico a b c hab hbc
  have hden : 0 < 1 - θ := by linarith
  refine ⟨B ^ 4 + 2 * C₄ / (1 - θ),
    add_nonneg (by positivity) (div_nonneg (mul_nonneg (by norm_num) hC₄) hden.le),
    fun g m d u hg hm hd hu ↦ ?_⟩
  refine (lem_var_sup_norm hT hψ_meas hB_ae h4 hg hm hd hu).trans
    (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg m))
  rw [supNormVarianceConst_def]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hgd : 1 ≤ g * d := Nat.one_le_iff_ne_zero.mpr (Nat.mul_pos (by omega) (by omega)).ne'
  have hθgd : θ ^ (g * d) ≤ θ := by simpa [pow_one] using pow_le_pow_of_le_one hθ0 hθ1.le hgd
  have hfrac : 2 * C₄ * θ ^ g / (1 - θ ^ (g * d)) ≤ 2 * C₄ / (1 - θ) := by
    calc 2 * C₄ * θ ^ g / (1 - θ ^ (g * d))
        ≤ 2 * C₄ * 1 / (1 - θ ^ (g * d)) := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_one₀ hθ0 hθ1.le) (mul_nonneg (by norm_num) hC₄))
          (by linarith)
      _ = 2 * C₄ / (1 - θ ^ (g * d)) := by rw [mul_one]
      _ ≤ 2 * C₄ / (1 - θ) :=
          div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hC₄) hden (by linarith)
  linarith

/-! ### Lemma 2 (b): Dimension-Free $O(1)/m$ Variance Bound -/

/-- Dimension-free variance constant $V_0 := 2(1 + b(g))^2 + K_4$ for Lemma 2,
combining the Wick pairing contribution $2(1 + b(g))^2$ and the fourth-order cumulant budget $K_4$.
Source: Section 3, Lemma 2, lines 68--73 of `arXiv:2608.13078v1`. -/
noncomputable def dimFreeVarianceConst (C θ K₄ : ℝ) (g : ℕ) : ℝ :=
  2 * (1 + biasBound C θ g) ^ 2 + K₄

lemma dimFreeVarianceConst_def (C θ K₄ : ℝ) (g : ℕ) :
    dimFreeVarianceConst C θ K₄ g = 2 * (1 + biasBound C θ g) ^ 2 + K₄ := by rfl

lemma dimFreeVarianceConst_nonneg {C θ K₄ : ℝ} {g : ℕ} (hK₄ : 0 ≤ K₄) :
    0 ≤ dimFreeVarianceConst C θ K₄ g := by
  rw [dimFreeVarianceConst_def]; positivity

private lemma sum_pos_lags_le_half_bias {α : Type*} {s : Finset α} {k : α → ℕ}
    {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hinj : Set.InjOn k (s : Set α)) (hpos : ∀ a ∈ s, 1 ≤ k a) :
    (∑ a ∈ s, C * r ^ (k a)) ≤ C * (r / (1 - r)) := by
  classical
  let N : ℕ := s.sup k + 1
  have hsub : s.image k ⊆ Finset.Ico 1 N := fun n hn ↦ by
    rcases Finset.mem_image.mp hn with ⟨a, ha, rfl⟩
    exact Finset.mem_Ico.mpr ⟨hpos a ha, Nat.lt_succ_of_le (Finset.le_sup ha)⟩
  calc (∑ a ∈ s, C * r ^ (k a))
      = ∑ n ∈ s.image k, C * r ^ n := (Finset.sum_image (f := fun n ↦ C * r ^ n) hinj).symm
    _ ≤ ∑ n ∈ Finset.Ico 1 N, C * r ^ n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ mul_nonneg hC (pow_nonneg hr0 n)
    _ = C * ∑ n ∈ Finset.Ico 1 N, r ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ C * (r / (1 - r)) := mul_le_mul_of_nonneg_left (sum_geom_Ico_one_le hr0 hr1 N) hC

/-- Along any injective finite index family $f : \alpha \to \mathbb{N}$ and any reference index
$p \in \mathbb{N}$, the summed absolute autocorrelations at lags $g|p - f(a)|$ satisfy
$\sum_{a \in \alpha} |r_{g|p - f(a)|}| \le 1 + b(g)$. -/
theorem sum_abs_autocorrelation_le_one_add_biasBound {α : Type*} [Fintype α]
    {T : ℝ → ℝ} {μ : Measure ℝ} {ψ : ℝ → ℝ} {C θ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ) {g : ℕ} (hg : 1 ≤ g)
    (p : ℕ) {f : α → ℕ} (hf : Function.Injective f) :
    (∑ a : α, |autocorrelation T μ ψ (g * Int.natAbs ((p : ℤ) - (f a : ℤ)))|) ≤
      1 + biasBound C θ g := by
  classical
  let sEq := Finset.univ.filter fun a : α ↦ f a = p
  let sGt := Finset.univ.filter fun a : α ↦ p < f a
  let sLt := Finset.univ.filter fun a : α ↦ f a < p
  have hunion : (Finset.univ : Finset α) = sEq ∪ (sGt ∪ sLt) := by
    ext a
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, sEq, sGt, sLt,
      true_and, true_iff]
    rcases lt_trichotomy (f a) p with h | h | h
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have hd1 : Disjoint sEq (sGt ∪ sLt) := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, sEq, sGt, sLt,
      true_and] at h1 h2; omega
  have hd2 : Disjoint sGt sLt := Finset.disjoint_left.mpr fun a h1 h2 ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, sGt, sLt, true_and] at h1 h2; omega
  rw [hunion, Finset.sum_union hd1, Finset.sum_union hd2]
  have hEq : (∑ a ∈ sEq, |autocorrelation T μ ψ (g * Int.natAbs ((p : ℤ) - (f a : ℤ)))|) ≤ 1 := by
    have hcard : sEq.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, sEq, true_and] at ha hb
      exact hf (ha.trans hb.symm)
    calc (∑ a ∈ sEq, |autocorrelation T μ ψ (g * Int.natAbs ((p : ℤ) - (f a : ℤ)))|)
        = ∑ _a ∈ sEq, (1 : ℝ) := Finset.sum_congr rfl fun a ha ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, sEq, true_and] at ha
          rw [ha, sub_self, Int.natAbs_zero, mul_zero, hsg.autocorrelation_zero_eq_one, abs_one]
      _ = (sEq.card : ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hcard
  have hθg0 : 0 ≤ θ ^ g := pow_nonneg hsg.nonneg_θ g
  have hθg1 : θ ^ g < 1 := pow_lt_one₀ hsg.nonneg_θ hsg.θ_lt_one (by omega)
  have hGt : (∑ a ∈ sGt, |autocorrelation T μ ψ (g * Int.natAbs ((p : ℤ) - (f a : ℤ)))|) ≤
      C * (θ ^ g / (1 - θ ^ g)) :=
    (Finset.sum_le_sum fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, sGt, true_and] at ha
      rw [show Int.natAbs ((p : ℤ) - (f a : ℤ)) = f a - p by omega, ← pow_mul]
      exact hsg.abs_autocorrelation_le (g * (f a - p))).trans
      (sum_pos_lags_le_half_bias (s := sGt) (k := fun a ↦ f a - p) hsg.nonneg_C hθg0 hθg1
        (fun a ha b hb heq ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, sGt, true_and] at ha hb
          dsimp only at heq; exact hf (by omega))
        (fun a ha ↦ by simp only [Finset.mem_filter, Finset.mem_univ, sGt, true_and] at ha; omega))
  have hLt : (∑ a ∈ sLt, |autocorrelation T μ ψ (g * Int.natAbs ((p : ℤ) - (f a : ℤ)))|) ≤
      C * (θ ^ g / (1 - θ ^ g)) :=
    (Finset.sum_le_sum fun a ha ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, sLt, true_and] at ha
      rw [show Int.natAbs ((p : ℤ) - (f a : ℤ)) = p - f a by omega, ← pow_mul]
      exact hsg.abs_autocorrelation_le (g * (p - f a))).trans
      (sum_pos_lags_le_half_bias (s := sLt) (k := fun a ↦ p - f a) hsg.nonneg_C hθg0 hθg1
        (fun a ha b hb heq ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, sLt, true_and] at ha hb
          dsimp only at heq; exact hf (by omega))
        (fun a ha ↦ by simp only [Finset.mem_filter, Finset.mem_univ, sLt, true_and] at ha; omega))
  have hbias : 1 + (C * (θ ^ g / (1 - θ ^ g)) + C * (θ ^ g / (1 - θ ^ g))) =
      1 + biasBound C θ g := by rw [biasBound_def]; ring
  linarith

private lemma fin_mul_add_inj {m d : ℕ} {i₁ i₂ : Fin m} {j₁ j₂ : Fin d}
    (h : i₁.1 * d + j₁.1 = i₂.1 * d + j₂.1) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 j₁
  have hdiv : (d * i₁.1 + j₁.1) / d = (d * i₂.1 + j₂.1) / d := by
    rw [mul_comm d i₁.1, mul_comm d i₂.1, h]
  rw [Nat.mul_add_div hd, Nat.mul_add_div hd, Nat.div_eq_of_lt j₁.2, Nat.div_eq_of_lt j₂.2,
    add_zero, add_zero] at hdiv
  exact ⟨Fin.ext hdiv, Fin.ext (by rw [hdiv] at h; omega)⟩

private lemma fourthCumulant_swap_12_34 (T : ℝ → ℝ) (μ : Measure ℝ) (ψ : ℝ → ℝ)
    (t₁ t₂ t₃ t₄ : ℕ) :
    fourthCumulant T μ ψ t₃ t₄ t₁ t₂ = fourthCumulant T μ ψ t₁ t₂ t₃ t₄ := by
  rw [fourthCumulant_swap_13, fourthCumulant_swap_23, fourthCumulant_swap_34,
    fourthCumulant_swap_23]

private lemma abs_mul_four_le_avg_pow_four (a b c d : ℝ) :
    |a * b * (c * d)| ≤ (a ^ 4 + b ^ 4 + c ^ 4 + d ^ 4) / 4 := by
  rw [abs_mul, abs_mul, abs_mul]
  nlinarith [sq_nonneg (a ^ 2 - b ^ 2), sq_nonneg (c ^ 2 - d ^ 2),
    sq_nonneg (|a| * |b| - |c| * |d|), sq_abs a, sq_abs b, sq_abs c, sq_abs d]

private lemma sum_pow_four_le_one {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (∑ j : Fin d, u j ^ 4) ≤ 1 := by
  have hnorm : (∑ j : Fin d, u j ^ 2) = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  calc (∑ j : Fin d, u j ^ 4) ≤ ∑ j : Fin d, u j ^ 2 := Finset.sum_le_sum fun j _ ↦ by
        have hj1 : u j ^ 2 ≤ 1 := by
          rw [← hnorm]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (u k)) (Finset.mem_univ j)
        nlinarith [sq_nonneg (u j)]
    _ = 1 := hnorm

private lemma sum_wick_bound {T : ℝ → ℝ} {μ : Measure ℝ} {ψ : ℝ → ℝ} {C θ : ℝ}
    (hsg : HasSpectralGapDecay T μ ψ C θ) {g m d : ℕ} (hg : 1 ≤ g)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    let R : ℕ → ℕ → ℝ := fun a b ↦
      autocorrelation T μ ψ (g * Int.natAbs ((a : ℤ) - (b : ℤ)))
    (∑ i : Fin m, ∑ i' : Fin m,
        (∑ j₁ : Fin d, ∑ j₃ : Fin d,
          u j₁ * u j₃ * R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)) ^ 2) ≤
      (m : ℝ) * (1 + biasBound C θ g) ^ 2 := by
  intro R
  set M : ℝ := 1 + biasBound C θ g
  have hM0 : 0 ≤ M := by linarith [biasBound_nonneg hsg.nonneg_C hsg.nonneg_θ hsg.θ_lt_one hg]
  have hnorm : (∑ j : Fin d, u j ^ 2) = 1 := by
    have h := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow] at h
    simpa [Real.norm_eq_abs, sq_abs] using h.symm
  have hR_sym : ∀ a b : ℕ, |R a b| = |R b a| := fun a b ↦ by
    dsimp only [R]
    rw [show Int.natAbs ((a : ℤ) - (b : ℤ)) = Int.natAbs ((b : ℤ) - (a : ℤ)) by
      rw [← Int.natAbs_neg]; congr 1; ring]
  have hpair_cs : ∀ i i' : Fin m,
      (∑ j₁ : Fin d, ∑ j₃ : Fin d,
          u j₁ * u j₃ * R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)) ^ 2 ≤
        M * (∑ j₁ : Fin d, ∑ j₃ : Fin d,
          u j₃ ^ 2 * |R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)|) := by
    intro i i'
    have hcs :
        (∑ p : Fin d × Fin d, u p.1 * u p.2 * R (i.1 * d + p.1.1) (i'.1 * d + p.2.1)) ^ 2 ≤
          (∑ p : Fin d × Fin d, u p.1 ^ 2 * |R (i.1 * d + p.1.1) (i'.1 * d + p.2.1)|) *
            (∑ p : Fin d × Fin d, u p.2 ^ 2 * |R (i.1 * d + p.1.1) (i'.1 * d + p.2.1)|) := by
      have habs_sq :
          (∑ p : Fin d × Fin d, u p.1 * u p.2 * R (i.1 * d + p.1.1) (i'.1 * d + p.2.1)) ^ 2 ≤
            (∑ p : Fin d × Fin d,
              (|u p.1| * Real.sqrt |R (i.1 * d + p.1.1) (i'.1 * d + p.2.1)|) *
              (|u p.2| * Real.sqrt |R (i.1 * d + p.1.1) (i'.1 * d + p.2.1)|)) ^ 2 := by
        rw [← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _)
          ((Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun p _ ↦ ?_)) 2
        rw [abs_mul, abs_mul]
        calc |u p.1| * |u p.2| * |R (i.1 * d + p.1.1) (i'.1 * d + p.2.1)|
            = |u p.1| * |u p.2| *
                (Real.sqrt |R (i.1 * d + p.1.1) (i'.1 * d + p.2.1)| *
                  Real.sqrt |R (i.1 * d + p.1.1) (i'.1 * d + p.2.1)|) := by
              rw [Real.mul_self_sqrt (abs_nonneg _)]
          _ = _ := by ring
      refine habs_sq.trans ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
      congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;>
        rw [mul_pow, sq_abs, Real.sq_sqrt (abs_nonneg _)]
    have hfirst :
        (∑ j₁ : Fin d, ∑ j₃ : Fin d, u j₁ ^ 2 * |R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)|) ≤ M := by
      calc (∑ j₁ : Fin d, ∑ j₃ : Fin d, u j₁ ^ 2 * |R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)|)
          = ∑ j₁ : Fin d, u j₁ ^ 2 * ∑ j₃ : Fin d, |R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)| :=
            Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ j₁ : Fin d, u j₁ ^ 2 * M := Finset.sum_le_sum fun j₁ _ ↦
            mul_le_mul_of_nonneg_left
              (sum_abs_autocorrelation_le_one_add_biasBound hsg hg (i.1 * d + j₁.1)
                (f := fun j₃ : Fin d ↦ i'.1 * d + j₃.1)
                (fun a b h ↦ Fin.ext (by dsimp only at h; omega)))
              (sq_nonneg _)
        _ = M := by rw [← Finset.sum_mul, hnorm, one_mul]
    simp_rw [Fintype.sum_prod_type] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right hfirst
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (sq_nonneg _) (abs_nonneg _)))
  calc (∑ i : Fin m, ∑ i' : Fin m,
          (∑ j₁ : Fin d, ∑ j₃ : Fin d,
            u j₁ * u j₃ * R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)) ^ 2)
      ≤ ∑ i : Fin m, ∑ i' : Fin m,
          M * (∑ j₁ : Fin d, ∑ j₃ : Fin d,
            u j₃ ^ 2 * |R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)|) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦ hpair_cs i i'
    _ = M * ∑ i' : Fin m, ∑ j₃ : Fin d, u j₃ ^ 2 *
          ∑ p : Fin m × Fin d, |R (i'.1 * d + j₃.1) (p.1.1 * d + p.2.1)| := by
        simp_rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i' _ ↦ ?_
        have hswap : (∑ i : Fin m, ∑ j₁ : Fin d, ∑ j₃ : Fin d,
              u j₃ ^ 2 * |R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)|) =
            ∑ j₃ : Fin d, ∑ i : Fin m, ∑ j₁ : Fin d,
              u j₃ ^ 2 * |R (i'.1 * d + j₃.1) (i.1 * d + j₁.1)| := by
          trans (∑ i : Fin m, ∑ j₃ : Fin d, ∑ j₁ : Fin d,
              u j₃ ^ 2 * |R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)|)
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ by rw [hR_sym]
        rw [hswap]
        refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ M * ∑ _i' : Fin m, ∑ j₃ : Fin d, u j₃ ^ 2 * M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i' _ ↦ Finset.sum_le_sum fun j₃ _ ↦
          mul_le_mul_of_nonneg_left
            (sum_abs_autocorrelation_le_one_add_biasBound hsg hg (i'.1 * d + j₃.1)
              (f := fun p : Fin m × Fin d ↦ p.1.1 * d + p.2.1)
              (fun _ _ h ↦ let ⟨h1, h2⟩ := fin_mul_add_inj h; Prod.ext h1 h2))
            (sq_nonneg _)) hM0
    _ = (m : ℝ) * M ^ 2 := by
        have hinner : (∑ j₃ : Fin d, u j₃ ^ 2 * M) = M := by rw [← Finset.sum_mul, hnorm, one_mul]
        simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private lemma sum_fourthCumulant_first_bound {T : ℝ → ℝ} {μ : Measure ℝ} {ψ : ℝ → ℝ} {K₄ : ℝ}
    (hcum : HasSummableFourthCumulants T μ ψ K₄) {g m d : ℕ} (hg : 1 ≤ g)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    (∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
        u p.1 ^ 4 * |fourthCumulant T μ ψ ((i.1 * d + p.1.1) * g) ((i.1 * d + p.2.1) * g)
          ((i'.1 * d + q.1.1) * g) ((i'.1 * d + q.2.1) * g)|) ≤
      (m : ℝ) * K₄ := by
  let S : Finset ℕ := (Finset.range (m * d)).image (· * g)
  have hmemS : ∀ (r : Fin m) (j : Fin d), (r.1 * d + j.1) * g ∈ S := fun r j ↦
    Finset.mem_image.mpr ⟨r.1 * d + j.1, Finset.mem_range.mpr
      (by have h1 : r.1 + 1 ≤ m := r.2; have h2 : j.1 < d := j.2; nlinarith), rfl⟩
  have hinner : ∀ (i : Fin m) (j₁ : Fin d),
      (∑ i' : Fin m, ∑ j₂ : Fin d, ∑ q : Fin d × Fin d,
          |fourthCumulant T μ ψ ((i.1 * d + j₁.1) * g) ((i.1 * d + j₂.1) * g)
            ((i'.1 * d + q.1.1) * g) ((i'.1 * d + q.2.1) * g)|) ≤ K₄ := by
    intro i j₁
    let φ : Fin m × Fin d × Fin d × Fin d → ℕ × ℕ × ℕ := fun x ↦
      ((i.1 * d + x.2.1.1) * g, (x.1.1 * d + x.2.2.1.1) * g, (x.1.1 * d + x.2.2.2.1) * g)
    have hφ_inj : Function.Injective φ := by
      intro ⟨i₁, j₂, j₃, j₄⟩ ⟨i₁', j₂', j₃', j₄'⟩ heq
      simp only [φ, Prod.mk.injEq] at heq
      have hg0 : 0 < g := by omega
      have h1 := Nat.mul_right_cancel hg0 heq.1
      have h2 := Nat.mul_right_cancel hg0 heq.2.1
      have h3 := Nat.mul_right_cancel hg0 heq.2.2
      obtain ⟨hi, hj3⟩ := fin_mul_add_inj h2
      subst hi
      simp [Fin.ext (by omega : j₂.1 = j₂'.1), hj3, Fin.ext (by omega : j₄.1 = j₄'.1)]
    have hsub : Finset.univ.image φ ⊆ S ×ˢ (S ×ˢ S) := fun t ht ↦ by
      rcases Finset.mem_image.mp ht with ⟨⟨i', j₂, j₃, j₄⟩, _, rfl⟩
      exact Finset.mem_product.mpr ⟨hmemS i j₂, Finset.mem_product.mpr ⟨hmemS i' j₃, hmemS i' j₄⟩⟩
    let G : ℕ × ℕ × ℕ → ℝ := fun t ↦
      |fourthCumulant T μ ψ ((i.1 * d + j₁.1) * g) t.1 t.2.1 t.2.2|
    have hrew : (∑ i' : Fin m, ∑ j₂ : Fin d, ∑ q : Fin d × Fin d,
          |fourthCumulant T μ ψ ((i.1 * d + j₁.1) * g) ((i.1 * d + j₂.1) * g)
            ((i'.1 * d + q.1.1) * g) ((i'.1 * d + q.2.1) * g)|) =
        ∑ x : Fin m × Fin d × Fin d × Fin d, G (φ x) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Fintype.sum_prod_type]
    rw [hrew, ← Finset.sum_image (f := G) (fun x _ y _ h ↦ hφ_inj h)]
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ abs_nonneg _).trans ?_
    rw [Finset.sum_product]; simp_rw [Finset.sum_product]
    exact hcum.sum_abs_fourthCumulant_le ((i.1 * d + j₁.1) * g) S
  have hreord :
      (∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
          u p.1 ^ 4 * |fourthCumulant T μ ψ ((i.1 * d + p.1.1) * g) ((i.1 * d + p.2.1) * g)
            ((i'.1 * d + q.1.1) * g) ((i'.1 * d + q.2.1) * g)|) =
        ∑ i : Fin m, ∑ j₁ : Fin d, u j₁ ^ 4 *
          (∑ i' : Fin m, ∑ j₂ : Fin d, ∑ q : Fin d × Fin d,
            |fourthCumulant T μ ψ ((i.1 * d + j₁.1) * g) ((i.1 * d + j₂.1) * g)
              ((i'.1 * d + q.1.1) * g) ((i'.1 * d + q.2.1) * g)|) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    trans (∑ i' : Fin m, ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ q : Fin d × Fin d,
        u j₁ ^ 4 * |fourthCumulant T μ ψ ((i.1 * d + j₁.1) * g) ((i.1 * d + j₂.1) * g)
          ((i'.1 * d + q.1.1) * g) ((i'.1 * d + q.2.1) * g)|)
    · exact Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  rw [hreord]
  calc (∑ i : Fin m, ∑ j₁ : Fin d, u j₁ ^ 4 *
          (∑ i' : Fin m, ∑ j₂ : Fin d, ∑ q : Fin d × Fin d,
            |fourthCumulant T μ ψ ((i.1 * d + j₁.1) * g) ((i.1 * d + j₂.1) * g)
              ((i'.1 * d + q.1.1) * g) ((i'.1 * d + q.2.1) * g)|))
      ≤ ∑ _i : Fin m, ∑ j₁ : Fin d, u j₁ ^ 4 * K₄ :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j₁ _ ↦
          mul_le_mul_of_nonneg_left (hinner i j₁) (by positivity)
    _ = (m : ℝ) * ((∑ j₁ : Fin d, u j₁ ^ 4) * K₄) := by
        rw [← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (m : ℝ) * (1 * K₄) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (sum_pow_four_le_one hu) hcum.nonneg_K₄) (Nat.cast_nonneg m)
    _ = (m : ℝ) * K₄ := by rw [one_mul]

/-- **Lemma 2 (b) — Dimension-free $1/m$ variance decay**:
Under spectral-gap two-point decay (`HasSpectralGapDecay T μ ψ C θ`) and uniformly summable
fourth-order cumulants (`HasSummableFourthCumulants T μ ψ K₄`), for every unit vector
$u \in \mathbb{R}^d$,
$\mathrm{Var}(S(u)) \le (2(1 + b(g))^2 + K_4) / m$, with constant independent of $d$ and $m$.
Source: Section 3, Lemma 2, lines 68--73 of `arXiv:2608.13078v1`. -/
theorem lem_var_dimension_free {T : ℝ → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {ψ : ℝ → ℝ} (hψ : Measurable ψ)
    {B : ℝ} (hB : ∀ᵐ x ∂μ, |ψ x| ≤ B)
    {C θ K₄ : ℝ} (hsg : HasSpectralGapDecay T μ ψ C θ)
    (hcum : HasSummableFourthCumulants T μ ψ K₄)
    {g : ℕ} (hg : 1 ≤ g) {m : ℕ} (hm : 0 < m) {d : ℕ}
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) :
    variance (sqNormEstimator T ψ g m d u) μ ≤
      dimFreeVarianceConst C θ K₄ g / (m : ℝ) := by
  have hmem : ∀ i : Fin m, MemLp (rowEnergy T ψ g m d u i) 2 μ :=
    fun i ↦ memLp_rowEnergy_of_bdd hT hψ hB g m d u i
  rw [variance_sqNormEstimator_eq_sum_cov g m d u hmem]
  let R : ℕ → ℕ → ℝ := fun a b ↦
    autocorrelation T μ ψ (g * Int.natAbs ((a : ℤ) - (b : ℤ)))
  let κ : Fin m → Fin m → Fin d × Fin d → Fin d × Fin d → ℝ := fun i i' p q ↦
    fourthCumulant T μ ψ ((i.1 * d + p.1.1) * g) ((i.1 * d + p.2.1) * g)
      ((i'.1 * d + q.1.1) * g) ((i'.1 * d + q.2.1) * g)
  have hnatAbs_mul (a b : ℕ) :
      Int.natAbs (((a * g : ℕ) : ℤ) - ((b * g : ℕ) : ℤ)) =
        g * Int.natAbs ((a : ℤ) - (b : ℤ)) := by
    rw [show ((a * g : ℕ) : ℤ) - ((b * g : ℕ) : ℤ) = (g : ℤ) * ((a : ℤ) - (b : ℤ)) by
      push_cast; ring, Int.natAbs_mul, Int.natAbs_natCast]
  have hrow (i i' : Fin m) :
      covariance (rowEnergy T ψ g m d u i) (rowEnergy T ψ g m d u i') μ =
        2 * (∑ j₁ : Fin d, ∑ j₃ : Fin d,
            u j₁ * u j₃ * R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)) ^ 2 +
          ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
            (u p.1 * u p.2) * (u q.1 * u q.2) * κ i i' p q := by
    rw [cov_rowEnergy_eq_sum_fourth_order hT hψ hB g m d u i i']
    have hterm :
        (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (u p.1 * u p.2) * (u q.1 * u q.2) *
            covariance
              (fun x₀ ↦ pisotMatrix T ψ g m d x₀ i p.1 * pisotMatrix T ψ g m d x₀ i p.2)
              (fun x₀ ↦ pisotMatrix T ψ g m d x₀ i' q.1 * pisotMatrix T ψ g m d x₀ i' q.2) μ) =
          (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (u p.1 * u p.2) * (u q.1 * u q.2) *
            (R (i.1 * d + p.1.1) (i'.1 * d + q.1.1) * R (i.1 * d + p.2.1) (i'.1 * d + q.2.1))) +
          (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (u p.1 * u p.2) * (u q.1 * u q.2) *
            (R (i.1 * d + p.1.1) (i'.1 * d + q.2.1) * R (i.1 * d + p.2.1) (i'.1 * d + q.1.1))) +
          ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
            (u p.1 * u p.2) * (u q.1 * u q.2) * κ i i' p q := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      simp only [pisotMatrix_apply]
      rw [covariance_mul_eq_wick_add_fourthCumulant hT hψ hB]
      simp only [hnatAbs_mul, R, κ]; ring
    have hW1 :
        (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (u p.1 * u p.2) * (u q.1 * u q.2) *
            (R (i.1 * d + p.1.1) (i'.1 * d + q.1.1) * R (i.1 * d + p.2.1) (i'.1 * d + q.2.1))) =
          (∑ j₁ : Fin d, ∑ j₃ : Fin d,
            u j₁ * u j₃ * R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)) ^ 2 := by
      rw [sq]
      calc (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (u p.1 * u p.2) * (u q.1 * u q.2) *
              (R (i.1 * d + p.1.1) (i'.1 * d + q.1.1) * R (i.1 * d + p.2.1) (i'.1 * d + q.2.1)))
          = ∑ j₁ : Fin d, ∑ j₂ : Fin d, ∑ j₃ : Fin d, ∑ j₄ : Fin d,
              (u j₁ * u j₂) * (u j₃ * u j₄) *
                (R (i.1 * d + j₁.1) (i'.1 * d + j₃.1) * R (i.1 * d + j₂.1) (i'.1 * d + j₄.1)) := by
            rw [Fintype.sum_prod_type]
            exact Finset.sum_congr rfl fun j₁ _ ↦
              Finset.sum_congr rfl fun j₂ _ ↦ Fintype.sum_prod_type _
        _ = ∑ j₁ : Fin d, ∑ j₃ : Fin d, ∑ j₂ : Fin d, ∑ j₄ : Fin d,
              (u j₁ * u j₃ * R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)) *
                (u j₂ * u j₄ * R (i.1 * d + j₂.1) (i'.1 * d + j₄.1)) :=
            Finset.sum_congr rfl fun j₁ _ ↦ by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun j₃ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦
                Finset.sum_congr rfl fun j₄ _ ↦ by ring
        _ = (∑ j₁ : Fin d, ∑ j₃ : Fin d,
              u j₁ * u j₃ * R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)) *
            (∑ j₂ : Fin d, ∑ j₄ : Fin d,
              u j₂ * u j₄ * R (i.1 * d + j₂.1) (i'.1 * d + j₄.1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j₃ _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j₂ _ ↦ (Finset.mul_sum _ _ _).symm
    have hW2 :
        (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (u p.1 * u p.2) * (u q.1 * u q.2) *
            (R (i.1 * d + p.1.1) (i'.1 * d + q.2.1) * R (i.1 * d + p.2.1) (i'.1 * d + q.1.1))) =
          (∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d, (u p.1 * u p.2) * (u q.1 * u q.2) *
            (R (i.1 * d + p.1.1) (i'.1 * d + q.1.1) * R (i.1 * d + p.2.1) (i'.1 * d + q.2.1))) :=
      Finset.sum_congr rfl fun p _ ↦
        Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun q ↦ by
          dsimp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]; ring
    rw [hterm, hW2, hW1]; ring
  have hexpand :
      (∑ i : Fin m, ∑ i' : Fin m,
          covariance (rowEnergy T ψ g m d u i) (rowEnergy T ψ g m d u i') μ) =
        2 * (∑ i : Fin m, ∑ i' : Fin m,
            (∑ j₁ : Fin d, ∑ j₃ : Fin d,
              u j₁ * u j₃ * R (i.1 * d + j₁.1) (i'.1 * d + j₃.1)) ^ 2) +
          ∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
            (u p.1 * u p.2) * (u q.1 * u q.2) * κ i i' p q := by
    simp_rw [hrow, Finset.sum_add_distrib]
    simp_rw [← Finset.mul_sum]
  have hWick := sum_wick_bound (m := m) hsg hg hu
  set T₁ : ℝ := ∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
    u p.1 ^ 4 * |κ i i' p q|
  have hT₁_le : T₁ ≤ (m : ℝ) * K₄ := sum_fourthCumulant_first_bound hcum hg hu
  have hT₂ : (∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      u p.2 ^ 4 * |κ i i' p q|) = T₁ :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by
          dsimp only [κ, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
          rw [fourthCumulant_swap_12]
  have hT₃ : (∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      u q.1 ^ 4 * |κ i i' p q|) = T₁ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      dsimp only [κ]; rw [fourthCumulant_swap_12_34]
  have hT₄ : (∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      u q.2 ^ 4 * |κ i i' p q|) = T₁ := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (Equiv.prodComm (Fin d) (Fin d)) _ _ fun _ ↦
      Finset.sum_congr rfl fun _ _ ↦ ?_
    dsimp only [κ, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    rw [fourthCumulant_swap_12_34, fourthCumulant_swap_12]
  have hCum4 : (∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
      (u p.1 * u p.2) * (u q.1 * u q.2) * κ i i' p q) ≤ (m : ℝ) * K₄ := by
    have hstep :
        (∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
            (u p.1 * u p.2) * (u q.1 * u q.2) * κ i i' p q) ≤
          ∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
            ((u p.1 ^ 4 + u p.2 ^ 4 + u q.1 ^ 4 + u q.2 ^ 4) / 4) * |κ i i' p q| :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun i' _ ↦
        Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
          (le_abs_self _).trans (by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              (abs_mul_four_le_avg_pow_four (u p.1) (u p.2) (u q.1) (u q.2)) (abs_nonneg _))
    have hsplit :
        (∑ i : Fin m, ∑ i' : Fin m, ∑ p : Fin d × Fin d, ∑ q : Fin d × Fin d,
            ((u p.1 ^ 4 + u p.2 ^ 4 + u q.1 ^ 4 + u q.2 ^ 4) / 4) * |κ i i' p q|) = T₁ := by
      have hrew : ∀ (i i' : Fin m) (p q : Fin d × Fin d),
          ((u p.1 ^ 4 + u p.2 ^ 4 + u q.1 ^ 4 + u q.2 ^ 4) / 4) * |κ i i' p q| =
            (1 / 4 : ℝ) * (u p.1 ^ 4 * |κ i i' p q| + u p.2 ^ 4 * |κ i i' p q| +
              u q.1 ^ 4 * |κ i i' p q| + u q.2 ^ 4 * |κ i i' p q|) := fun _ _ _ _ ↦ by ring
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hT₂, hT₃, hT₄]; ring
    linarith
  have htotal :
      (∑ i : Fin m, ∑ i' : Fin m,
          covariance (rowEnergy T ψ g m d u i) (rowEnergy T ψ g m d u i') μ) ≤
        (m : ℝ) * dimFreeVarianceConst C θ K₄ g := by
    rw [hexpand, dimFreeVarianceConst_def]; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  calc (1 / (m : ℝ) ^ 2) *
          (∑ i : Fin m, ∑ i' : Fin m,
            covariance (rowEnergy T ψ g m d u i) (rowEnergy T ψ g m d u i') μ)
      ≤ (1 / (m : ℝ) ^ 2) * ((m : ℝ) * dimFreeVarianceConst C θ K₄ g) :=
        mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = dimFreeVarianceConst C θ K₄ g / (m : ℝ) := by field_simp [hm_pos.ne']

end Papers.arxiv_2608_13078
