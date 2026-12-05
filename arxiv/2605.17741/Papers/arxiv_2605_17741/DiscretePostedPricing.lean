module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shumin Ma, Daniel Zhuoyu Long, Lijian Lu,
   "From Optimization to Satisficing: Robust Screening under Distributional Ambiguity",
   arXiv:2605.17741, https://arxiv.org/abs/2605.17741. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_17741/README.md.
-/

public import Papers.arxiv_2605_17741.PostedPricing

/-!
# Empirical and Two-Point Posted Pricing under the Robust Satisficing Framework

Formalization of empirical discrete reference distributions (`discreteUnitDist`),
Proposition 5 (`\label{Prop_DiscretePP}`, `\eqref{Prob_RS2}`), the closed-form two-point
empirical RS-PP characterization (Proposition 6 `\label{Prop_DiscreteSol}`), the numerical
two-point example $\{(0.3, 0.5), (0.7, 0.5)\}$ (lines 802–807), and the counterexample showing
non-concavity and non-uniqueness of maximizers in $p$ (lines 737, 1669–1680), formalized under
standard Lean axioms.

## Main declarations

- **General empirical distributions**: `discreteUnitDist`, `isUnitDist_discreteUnitDist`,
  `ppFragilityAdjRev_discreteUnitDist`, `maxPostedRevenue_discreteUnitDist`,
  `maxPostedRevenue_discreteUnitDist_strictMono`, `isRSPPFeasible_discreteUnitDist_iff`,
  `rsPPOptimalFragility_discreteUnitDist_eq`.
- **Two-point closed-form RS-PP solution (`Prop_DiscreteSol`)**: `twoPointUnitDist`,
  `twoPointOptFragility`, `twoPointOptPrice`, `twoPointMaxFragilityAdjRev_eq`,
  `prop_discreteSol_twoPointUnitDist`, `ppMaxFragilityAdjRev_twoPoint_example`,
  `not_concaveOn_and_nonunique_max_twoPointUnitDist`.

## Source correspondence & errata

`robust-mechanism.tex`: Subsection 4.2.1 (`\label{sec-opt-PP-rs}`,
lines 710–809: Proposition 5 `\label{Prop_DiscretePP}`,
`\eqref{equ-fragility-adjusted-rev-pp-disc}`, Proposition 6 `\label{Prop_DiscreteSol}`) and
Appendix proofs (lines 1627–1680).
Errata addressed here: (1) Proposition 6 requires strict upper target bound $\tau < \Pi_0$ rather
than $\tau \le \Pi_0$ because $\rho^{PP*}(k) < \Pi_0$ for all finite $k > 0$
(`not_exists_isRSPPFeasible_at_maxPostedRevenue` and `prop_discreteSol_twoPointUnitDist`);
(2) $p \mapsto \min\{p, k(\hat{v}_n - p)^+\}$ and $p \mapsto \rho^{PP}(p, k)$ are neither concave
on $[0, 1]$ nor uniquely maximized for general discrete distributions
(`not_concaveOn_and_nonunique_max_twoPointUnitDist`).
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2605_17741

/-! ### 1. General finite-support empirical reference distributions (`Prop_DiscretePP`) -/

/-- Empirical discrete distribution $\sum_{n=0}^{N-1} \alpha_n \delta_{\hat{v}_n}$ on `[0, 1]`. -/
noncomputable def discreteUnitDist {N : ℕ} (v α : Fin N → ℝ) : Measure ℝ :=
  ∑ n : Fin N, ENNReal.ofReal (α n) • Measure.dirac (v n)

/-- Definitional unfolding of `discreteUnitDist`. -/
theorem discreteUnitDist_def {N : ℕ} (v α : Fin N → ℝ) :
    discreteUnitDist v α = ∑ n : Fin N, ENNReal.ofReal (α n) • Measure.dirac (v n) := rfl

/-- If `v n ∈ [0, 1]`, `0 ≤ α n`, and `∑ n, α n = 1`, then `discreteUnitDist v α` is supported on
`[0, 1]`. -/
theorem isUnitDist_discreteUnitDist {N : ℕ} {v α : Fin N → ℝ}
    (hv : ∀ n, v n ∈ Icc (0 : ℝ) 1) (hα : ∀ n, 0 ≤ α n) (hsum : ∑ n, α n = 1) :
    IsUnitDist (discreteUnitDist v α) :=
  isUnitDist_finset_sum Finset.univ (fun n _ ↦ hα n) hsum (fun n _ ↦ isUnitDist_dirac (hv n))

private theorem integrable_and_integral_finset_dirac {N : ℕ} (s : Finset (Fin N))
    {v α : Fin N → ℝ} (hα : ∀ n, 0 ≤ α n) (f : ℝ → ℝ) :
    Integrable f (∑ n ∈ s, ENNReal.ofReal (α n) • Measure.dirac (v n)) ∧
      ∫ x, f x ∂(∑ n ∈ s, ENNReal.ofReal (α n) • Measure.dirac (v n)) =
        ∑ n ∈ s, α n * f (v n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have h1 : Integrable f (ENNReal.ofReal (α i) • Measure.dirac (v i)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
    refine ⟨h1.add_measure ih.1, ?_⟩
    rw [integral_add_measure h1 ih.1, integral_smul_measure, ENNReal.toReal_ofReal (hα i),
      integral_dirac, smul_eq_mul, ih.2]

private theorem integral_discreteUnitDist {N : ℕ} {v α : Fin N → ℝ}
    (_hv : ∀ n, v n ∈ Icc (0 : ℝ) 1) (hα : ∀ n, 0 ≤ α n) (_hsum : ∑ n, α n = 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(discreteUnitDist v α) = ∑ n : Fin N, α n * f (v n) :=
  (integrable_and_integral_finset_dirac Finset.univ hα f).2

/-- Closed-form fragility-adjusted revenue under an empirical distribution:
$\rho^{PP}(p, k) = \sum_{n} \alpha_n \min\{p, k(\hat{v}_n - p)^+\}$. -/
theorem ppFragilityAdjRev_discreteUnitDist {N : ℕ} {v α : Fin N → ℝ}
    (hv : ∀ n, v n ∈ Icc (0 : ℝ) 1) (hα : ∀ n, 0 ≤ α n) (hsum : ∑ n, α n = 1) (p k : ℝ) :
    ppFragilityAdjRev (discreteUnitDist v α) p k =
      ∑ n : Fin N, α n * min p (k * max (v n - p) 0) :=
  integral_discreteUnitDist hv hα hsum _

/-- Empirical posted-price revenue:
$\mathcal{R}_{P_0}(p) = \sum_{n} \alpha_n p \mathbf{1}_{\hat{v}_n \ge p}$. -/
theorem postedRevenue_discreteUnitDist {N : ℕ} {v α : Fin N → ℝ}
    (hv : ∀ n, v n ∈ Icc (0 : ℝ) 1) (hα : ∀ n, 0 ≤ α n) (hsum : ∑ n, α n = 1) (p : ℝ) :
    postedRevenue (discreteUnitDist v α) p =
      ∑ n : Fin N, α n * (if p ≤ v n then p else 0) := by
  have := (isUnitDist_discreteUnitDist hv hα hsum).isProbabilityMeasure
  rw [← expectedRevenue_postedPriceMech p (discreteUnitDist v α),
    DirectMechanism.expectedRevenue_def, integral_discreteUnitDist hv hα hsum]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [postedPriceMech_m]

/-- Empirical monopoly posted-price revenue for sorted valuations
`0 ≤ v 0 ≤ v 1 ≤ ... ≤ v (N - 1) ≤ 1`:
$\Pi_0 = \max_{i} (1 - \sum_{j < i} \alpha_j) \hat{v}_i$. -/
theorem maxPostedRevenue_discreteUnitDist_strictMono {N : ℕ} (hN : 0 < N) {v α : Fin N → ℝ}
    (hv : ∀ n, v n ∈ Icc (0 : ℝ) 1) (hv_mono : StrictMono v)
    (hα : ∀ n, 0 ≤ α n) (hsum : ∑ n, α n = 1) :
    maxPostedRevenue (discreteUnitDist v α) =
      sSup ((fun i : Fin N ↦ (1 - ∑ j : Fin N, if j < i then α j else 0) * v i) '' univ) := by
  have hunit := isUnitDist_discreteUnitDist hv hα hsum
  have := hunit.isProbabilityMeasure
  let f : Fin N → ℝ := fun i ↦ (1 - ∑ j : Fin N, if j < i then α j else 0) * v i
  have hval : ∀ i : Fin N, postedRevenue (discreteUnitDist v α) (v i) = f i := fun i ↦ by
    rw [postedRevenue_discreteUnitDist hv hα hsum (v i)]
    have hsum_split : ∑ n : Fin N, α n * (if v i ≤ v n then v i else 0) =
        (∑ n : Fin N, if i ≤ n then α n else 0) * v i := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [hv_mono.le_iff_le]; split_ifs <;> ring
    have hcomp : ∑ n : Fin N, (if i ≤ n then α n else 0) =
        1 - ∑ j : Fin N, (if j < i then α j else 0) := by
      have := Finset.sum_add_distrib (s := Finset.univ)
        (f := fun j : Fin N ↦ if j < i then α j else 0)
        (g := fun j : Fin N ↦ if i ≤ j then α j else 0)
      have hall : ∀ j : Fin N, (if j < i then α j else 0) + (if i ≤ j then α j else 0) = α j :=
        fun j ↦ by rcases lt_or_ge j i with h | h <;> simp [h, not_lt.mpr, not_le.mpr]
      rw [Finset.sum_congr rfl (fun j _ ↦ hall j), hsum] at this; linarith
    rw [hsum_split, hcomp]
  obtain ⟨p, hp_Icc, hgr⟩ := exists_isGreatest_postedRevenue (discreteUnitDist v α)
  rw [maxPostedRevenue_def, hgr.csSup_eq]
  have hle_rhs : postedRevenue (discreteUnitDist v α) p ≤ sSup (f '' univ) := by
    have hbd : BddAbove (f '' univ) := (Set.finite_univ.image f).bddAbove
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    by_cases hleN : p ≤ v ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    · let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ p ≤ v i
      have hne : S.Nonempty :=
        ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleN⟩⟩
      let i : Fin N := S.min' hne
      have hp_le_vi : p ≤ v i := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
      have hrev_le : postedRevenue (discreteUnitDist v α) p ≤
          postedRevenue (discreteUnitDist v α) (v i) := by
        rw [postedRevenue_discreteUnitDist hv hα hsum p,
          postedRevenue_discreteUnitDist hv hα hsum (v i)]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        by_cases hn : p ≤ v n
        · have hin : i ≤ n := Finset.min'_le S n (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
          have hvi_vn : v i ≤ v n := hv_mono.monotone hin
          simp only [hn, hvi_vn, ↓reduceIte]
          exact mul_le_mul_of_nonneg_left hp_le_vi (hα n)
        · simp only [hn, ↓reduceIte, mul_zero]
          split_ifs
          · exact mul_nonneg (hα n) (hv i).1
          · exact mul_nonneg (hα n) le_rfl
      exact hrev_le.trans ((hval i).symm ▸ le_csSup hbd ⟨i, mem_univ i, rfl⟩)
    · have hzero : postedRevenue (discreteUnitDist v α) p = 0 := by
        rw [postedRevenue_discreteUnitDist hv hα hsum p]
        exact Finset.sum_eq_zero fun n _ ↦ by
          have hn_le : v n ≤ v ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ :=
            hv_mono.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt n.2))
          have hnot : ¬ p ≤ v n := fun h ↦ hleN (h.trans hn_le)
          simp [hnot]
      rw [hzero]
      have hnonneg : 0 ≤ f ⟨0, hN⟩ := by
        have hz : (∑ j : Fin N, if j < ⟨0, hN⟩ then α j else 0) = 0 :=
          Finset.sum_eq_zero fun j _ ↦ by
            split_ifs with hj
            · exact absurd (Fin.lt_def.mp hj) (Nat.not_lt_zero j.1)
            · rfl
        simp only [f, hz, sub_zero, one_mul]; exact (hv ⟨0, hN⟩).1
      exact hnonneg.trans (le_csSup hbd ⟨⟨0, hN⟩, mem_univ _, rfl⟩)
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  refine le_antisymm hle_rhs (csSup_le (Set.univ_nonempty.image f) ?_)
  rintro _ ⟨i, _, rfl⟩; change f i ≤ _; rw [← hval i]; exact hgr.2 ⟨v i, hv i, rfl⟩

/-- **Equivalent RS-PP constraint under an empirical distribution (`Prop_DiscretePP`)**:
`(p, k)` is RS-PP-feasible iff `p ∈ [0, 1]`, `0 < k`, and
$\tau \le \sum_{n} \alpha_n \inf_{v \in [0, 1]} [p \mathbf{1}_{v \ge p} + k|\hat{v}_n - v|]$. -/
theorem isRSPPFeasible_discreteUnitDist_iff {N : ℕ} {v α : Fin N → ℝ}
    (hv : ∀ n, v n ∈ Icc (0 : ℝ) 1) (hα : ∀ n, 0 ≤ α n) (hsum : ∑ n, α n = 1)
    {τ p k : ℝ} :
    IsRSPPFeasible (discreteUnitDist v α) τ p k ↔
      p ∈ Icc (0 : ℝ) 1 ∧ 0 < k ∧
        τ ≤ ∑ n : Fin N, α n *
          sInf ((fun x ↦ (if p ≤ x then p else 0) + k * |x - v n|) '' Icc (0 : ℝ) 1) := by
  rw [isRSPPFeasible_iff_le_ppFragilityAdjRev (isUnitDist_discreteUnitDist hv hα hsum)]
  refine and_congr_right fun hp ↦ and_congr_right fun hk ↦ ?_
  rw [ppFragilityAdjRev_discreteUnitDist hv hα hsum p k]
  have hcongr : ∑ n : Fin N, α n * min p (k * max (v n - p) 0) =
      ∑ n : Fin N, α n *
        sInf ((fun x ↦ (if p ≤ x then p else 0) + k * |x - v n|) '' Icc (0 : ℝ) 1) :=
    Finset.sum_congr rfl fun n _ ↦ by
      rw [sInf_postedPrice_transport_eq_min hp (hv n) hk.le]
  rw [hcongr]

/-- **Equivalent RS-PP formulation under an empirical reference distribution (`Prob_RS2`)**. -/
theorem rsPPOptimalFragility_discreteUnitDist_eq {N : ℕ} {v α : Fin N → ℝ}
    (hv : ∀ n, v n ∈ Icc (0 : ℝ) 1) (hα : ∀ n, 0 ≤ α n) (hsum : ∑ n, α n = 1) (τ : ℝ) :
    rsPPOptimalFragility (discreteUnitDist v α) τ =
      sInf {k : ℝ | 0 < k ∧
        τ ≤ sSup ((fun p ↦ ∑ n : Fin N, α n *
          sInf ((fun x ↦ (if p ≤ x then p else 0) + k * |x - v n|) '' Icc (0 : ℝ) 1)) ''
            Icc (0 : ℝ) 1)} := by
  rw [rsPPOptimalFragility_eq_sInf_ppMaxFragilityAdjRev (isUnitDist_discreteUnitDist hv hα hsum)]
  congr 1; ext k; refine and_congr_right fun hk ↦ ?_
  rw [ppMaxFragilityAdjRev_def]
  have heq : (fun p ↦ ppFragilityAdjRev (discreteUnitDist v α) p k) '' Icc (0 : ℝ) 1 =
      (fun p ↦ ∑ n : Fin N, α n *
        sInf ((fun x ↦ (if p ≤ x then p else 0) + k * |x - v n|) '' Icc (0 : ℝ) 1)) ''
          Icc (0 : ℝ) 1 := by
    refine image_congr fun p hp ↦ ?_
    rw [ppFragilityAdjRev_discreteUnitDist hv hα hsum]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [sInf_postedPrice_transport_eq_min hp (hv n) hk.le]
  rw [heq]

/-! ### 2. Two-point empirical closed form (`Prop_DiscreteSol`) and examples -/

/-- Two-point empirical distribution $\alpha_1 \delta_{v_1} + (1 - \alpha_1) \delta_{v_2}$. -/
noncomputable def twoPointUnitDist (v₁ v₂ α₁ : ℝ) : Measure ℝ :=
  ENNReal.ofReal α₁ • Measure.dirac v₁ + ENNReal.ofReal (1 - α₁) • Measure.dirac v₂

/-- Definitional unfolding of `twoPointUnitDist`. -/
theorem twoPointUnitDist_def (v₁ v₂ α₁ : ℝ) :
    twoPointUnitDist v₁ v₂ α₁ =
      ENNReal.ofReal α₁ • Measure.dirac v₁ + ENNReal.ofReal (1 - α₁) • Measure.dirac v₂ := rfl

private theorem twoPointUnitDist_eq_discreteUnitDist (v₁ v₂ α₁ : ℝ) :
    twoPointUnitDist v₁ v₂ α₁ = discreteUnitDist ![v₁, v₂] ![α₁, 1 - α₁] := by
  simp [twoPointUnitDist, discreteUnitDist, Fin.sum_univ_two]

/-- Support, mean, and monopoly revenue of `twoPointUnitDist v₁ v₂ α₁` for
`0 ≤ v₁ < v₂ ≤ 1` and `α₁ ∈ (0, 1)`. -/
theorem isUnitDist_mean_maxPostedRevenue_twoPointUnitDist {v₁ v₂ α₁ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ < v₂) (hv₂ : v₂ ≤ 1) (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1) :
    IsUnitDist (twoPointUnitDist v₁ v₂ α₁) ∧
      distMean (twoPointUnitDist v₁ v₂ α₁) = α₁ * v₁ + (1 - α₁) * v₂ ∧
      maxPostedRevenue (twoPointUnitDist v₁ v₂ α₁) = max v₁ ((1 - α₁) * v₂) := by
  let v : Fin 2 → ℝ := ![v₁, v₂]
  let α : Fin 2 → ℝ := ![α₁, 1 - α₁]
  have hv : ∀ n, v n ∈ Icc (0 : ℝ) 1 :=
    Fin.forall_fin_two.mpr ⟨⟨hv₁, hv₁₂.le.trans hv₂⟩, ⟨hv₁.trans hv₁₂.le, hv₂⟩⟩
  have hα : ∀ n, 0 ≤ α n := Fin.forall_fin_two.mpr ⟨hα₁.1.le, sub_nonneg.mpr hα₁.2.le⟩
  have hsum : ∑ n : Fin 2, α n = 1 := by simp [α, Fin.sum_univ_two]
  have hv_mono : StrictMono v := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [v]
  rw [twoPointUnitDist_eq_discreteUnitDist]
  have hunit := isUnitDist_discreteUnitDist hv hα hsum
  have hmean : distMean (discreteUnitDist v α) = α₁ * v₁ + (1 - α₁) * v₂ := by
    rw [distMean_def, integral_discreteUnitDist hv hα hsum]; simp [v, α, Fin.sum_univ_two]
  have hmax : maxPostedRevenue (discreteUnitDist v α) = max v₁ ((1 - α₁) * v₂) := by
    rw [maxPostedRevenue_discreteUnitDist_strictMono (by norm_num) hv hv_mono hα hsum]
    have himg : ((fun i : Fin 2 ↦ (1 - ∑ j : Fin 2, if j < i then α j else 0) * v i) '' univ) =
        {v₁, (1 - α₁) * v₂} := by
      ext y; simp only [mem_image, mem_univ, true_and, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp [v, α]
      · rintro (rfl | rfl)
        · exact ⟨0, by simp [v, α]⟩
        · exact ⟨1, by simp [v, α]⟩
    rw [himg, csSup_pair]
  exact ⟨hunit, hmean, hmax⟩

/-- Closed-form minimum RS-PP fragility formula from Proposition 6
for a two-point empirical distribution (`0 < τ < max v₁ ((1 - α₁) * v₂)`). -/
noncomputable def twoPointOptFragility (v₁ v₂ α₁ τ : ℝ) : ℝ :=
  let μ₀ := α₁ * v₁ + (1 - α₁) * v₂
  if τ ≤ (1 - α₁) * v₁ then
    (μ₀ - τ - Real.sqrt ((μ₀ - τ) ^ 2 - 4 * α₁ * τ * (v₂ - v₁))) / (2 * α₁ * (v₂ - v₁))
  else if v₁ ≤ (1 - α₁) * v₂ then τ / ((1 - α₁) * v₂ - τ)
  else τ / (v₁ - τ)

/-- Definitional unfolding of `twoPointOptFragility`. -/
theorem twoPointOptFragility_def (v₁ v₂ α₁ τ : ℝ) :
    twoPointOptFragility v₁ v₂ α₁ τ =
      let μ₀ := α₁ * v₁ + (1 - α₁) * v₂
      if τ ≤ (1 - α₁) * v₁ then
        (μ₀ - τ - Real.sqrt ((μ₀ - τ) ^ 2 - 4 * α₁ * τ * (v₂ - v₁))) / (2 * α₁ * (v₂ - v₁))
      else if v₁ ≤ (1 - α₁) * v₂ then τ / ((1 - α₁) * v₂ - τ)
      else τ / (v₁ - τ) := rfl

/-- Closed-form optimal posted price from Proposition 6 for a
two-point empirical distribution. -/
noncomputable def twoPointOptPrice (v₁ v₂ α₁ τ : ℝ) : ℝ :=
  let k := twoPointOptFragility v₁ v₂ α₁ τ
  if τ ≤ (1 - α₁) * v₁ then (k / (k + 1)) * v₂
  else if v₁ ≤ (1 - α₁) * v₂ then (k / (k + 1)) * v₂
  else (k / (k + 1)) * v₁

/-- Definitional unfolding of `twoPointOptPrice`. -/
theorem twoPointOptPrice_def (v₁ v₂ α₁ τ : ℝ) :
    twoPointOptPrice v₁ v₂ α₁ τ =
      let k := twoPointOptFragility v₁ v₂ α₁ τ
      if τ ≤ (1 - α₁) * v₁ then (k / (k + 1)) * v₂
      else if v₁ ≤ (1 - α₁) * v₂ then (k / (k + 1)) * v₂
      else (k / (k + 1)) * v₁ := rfl

private theorem ppFragilityAdjRev_twoPoint_eq {v₁ v₂ α₁ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ < v₂) (hv₂ : v₂ ≤ 1) (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1) (p k : ℝ) :
    ppFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) p k =
      α₁ * min p (k * max (v₁ - p) 0) + (1 - α₁) * min p (k * max (v₂ - p) 0) := by
  let v : Fin 2 → ℝ := ![v₁, v₂]
  let α : Fin 2 → ℝ := ![α₁, 1 - α₁]
  have hv : ∀ n, v n ∈ Icc (0 : ℝ) 1 :=
    Fin.forall_fin_two.mpr ⟨⟨hv₁, hv₁₂.le.trans hv₂⟩, ⟨hv₁.trans hv₁₂.le, hv₂⟩⟩
  have hα : ∀ n, 0 ≤ α n := Fin.forall_fin_two.mpr ⟨hα₁.1.le, sub_nonneg.mpr hα₁.2.le⟩
  rw [twoPointUnitDist_eq_discreteUnitDist,
    ppFragilityAdjRev_discreteUnitDist hv hα (by simp [α, Fin.sum_univ_two])]
  simp [v, α, Fin.sum_univ_two]

private theorem twoPoint_rev_le_max_candidates {v₁ v₂ α₁ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ < v₂) (hv₂ : v₂ ≤ 1) (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1)
    {p k : ℝ} (_hp : p ∈ Icc (0 : ℝ) 1) (hk : 0 < k) :
    ppFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) p k ≤
      max ((k / (k + 1)) * v₁)
        (max ((1 - α₁) * (k / (k + 1)) * v₂)
          (α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂)) := by
  rw [ppFragilityAdjRev_twoPoint_eq hv₁ hv₁₂ hv₂ hα₁ p k]
  set p₁ := (k / (k + 1)) * v₁ with hp₁_def
  set p₂ := (k / (k + 1)) * v₂ with hp₂_def
  have hα1p : 0 < 1 - α₁ := by linarith [hα₁.2]
  have hB : (1 - α₁) * (k / (k + 1)) * v₂ = (1 - α₁) * p₂ := by rw [hp₂_def]; ring
  have hmax1 : min p (k * max (v₁ - p) 0) ≤ p := min_le_left _ _
  have hmax2 : min p (k * max (v₂ - p) 0) ≤ p := min_le_left _ _
  have hk_v1 : min p (k * max (v₁ - p) 0) ≤ k * max (v₁ - p) 0 := min_le_right _ _
  have hk_v2 : min p (k * max (v₂ - p) 0) ≤ k * max (v₂ - p) 0 := min_le_right _ _
  rcases le_or_gt p p₁ with hp1 | hp1
  · have hle : α₁ * min p (k * max (v₁ - p) 0) + (1 - α₁) * min p (k * max (v₂ - p) 0) ≤ p₁ := by
      have h1 := mul_le_mul_of_nonneg_left (hmax1.trans hp1) hα₁.1.le
      have h2 := mul_le_mul_of_nonneg_left (hmax2.trans hp1) hα1p.le
      linarith
    exact hle.trans (le_max_left _ _)
  · rcases le_or_gt p p₂ with hp2 | hp2
    · rcases le_or_gt p v₁ with hle_v1 | hgt_v1
      · have hv1_term : min p (k * max (v₁ - p) 0) ≤ k * (v₁ - p) :=
          hk_v1.trans_eq (by rw [max_eq_left (sub_nonneg.mpr hle_v1)])
        have hlin : α₁ * min p (k * max (v₁ - p) 0) + (1 - α₁) * min p (k * max (v₂ - p) 0) ≤
            α₁ * (k * (v₁ - p)) + (1 - α₁) * p :=
          add_le_add (mul_le_mul_of_nonneg_left hv1_term hα₁.1.le)
            (mul_le_mul_of_nonneg_left hmax2 hα1p.le)
        let L : ℝ → ℝ := fun q ↦ α₁ * (k * (v₁ - q)) + (1 - α₁) * q
        have hL_max : L p ≤ max (L p₁) (L p₂) := by
          rcases le_total (1 - α₁ - α₁ * k) 0 with hslope | hslope
          · exact (show L p ≤ L p₁ by dsimp [L]; nlinarith).trans (le_max_left _ _)
          · exact (show L p ≤ L p₂ by dsimp [L]; nlinarith).trans (le_max_right _ _)
        have hLp1 : L p₁ = p₁ := by
          dsimp [L]; rw [hp₁_def]; field_simp [show k + 1 ≠ 0 by linarith]; ring
        have hLp2 : L p₂ = α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂ := by
          dsimp [L]; rw [hp₂_def]; field_simp [show k + 1 ≠ 0 by linarith]; ring
        rw [hLp1, hLp2] at hL_max
        exact (hlin.trans hL_max).trans
          (max_le (le_max_left _ _) ((le_max_right _ _).trans (le_max_right _ _)))
      · have hzero1 : min p (k * max (v₁ - p) 0) ≤ 0 :=
          hk_v1.trans_eq (by rw [max_eq_right (sub_nonpos.mpr hgt_v1.le), mul_zero])
        have hle : α₁ * min p (k * max (v₁ - p) 0) + (1 - α₁) * min p (k * max (v₂ - p) 0) ≤
            (1 - α₁) * (k / (k + 1)) * v₂ := by
          have h1 := mul_nonpos_of_nonneg_of_nonpos hα₁.1.le hzero1
          have h2 := mul_le_mul_of_nonneg_left (hmax2.trans hp2) hα1p.le
          linarith [hB]
        exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hp2_le_v2 : p₂ ≤ v₂ := by
        rw [hp₂_def]
        exact mul_le_of_le_one_left (hv₁.trans hv₁₂.le)
          ((div_le_one (by linarith)).mpr (by linarith))
      have hk2_eq : k * max (v₂ - p₂) 0 = p₂ := by
        rw [max_eq_left (sub_nonneg.mpr hp2_le_v2), hp₂_def]
        field_simp [show k + 1 ≠ 0 by linarith]; ring
      have ht1 : min p (k * max (v₁ - p) 0) ≤ k * max (v₁ - p₂) 0 :=
        hk_v1.trans (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hk.le)
      have ht2 : min p (k * max (v₂ - p) 0) ≤ p₂ :=
        (hk_v2.trans (mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) hk.le)).trans_eq
          hk2_eq
      have hsum_le : α₁ * min p (k * max (v₁ - p) 0) + (1 - α₁) * min p (k * max (v₂ - p) 0) ≤
          α₁ * (k * max (v₁ - p₂) 0) + (1 - α₁) * p₂ :=
        add_le_add (mul_le_mul_of_nonneg_left ht1 hα₁.1.le) (mul_le_mul_of_nonneg_left ht2 hα1p.le)
      refine (hsum_le.trans ?_).trans (le_max_right _ _)
      rcases le_or_gt v₁ p₂ with hle | hgt
      · rw [max_eq_right (sub_nonpos.mpr hle), mul_zero, mul_zero, zero_add]
        exact hB.symm.le.trans (le_max_left _ _)
      · rw [max_eq_left (sub_nonneg.mpr hgt.le)]
        have hid : α₁ * (k * (v₁ - p₂)) + (1 - α₁) * p₂ =
            α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂ := by
          rw [hp₂_def]; field_simp [show k + 1 ≠ 0 by linarith]; ring
        exact hid.le.trans (le_max_right _ _)

/-- Exact closed form for `ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) k` (`0 < k`). -/
theorem twoPointMaxFragilityAdjRev_eq {v₁ v₂ α₁ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ < v₂) (hv₂ : v₂ ≤ 1) (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1)
    {k : ℝ} (hk : 0 < k) :
    ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) k =
      max ((k / (k + 1)) * v₁)
        (max ((1 - α₁) * (k / (k + 1)) * v₂)
          (α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂)) := by
  have hunit := (isUnitDist_mean_maxPostedRevenue_twoPointUnitDist hv₁ hv₁₂ hv₂ hα₁).1
  have := hunit.isProbabilityMeasure
  set p₁ := (k / (k + 1)) * v₁ with hp₁_def
  set p₂ := (k / (k + 1)) * v₂ with hp₂_def
  have hp1_le_v1 : p₁ ≤ v₁ := by
    rw [hp₁_def]; exact mul_le_of_le_one_left hv₁ ((div_le_one (by linarith)).mpr (by linarith))
  have hp2_le_v2 : p₂ ≤ v₂ := by
    rw [hp₂_def]
    exact mul_le_of_le_one_left (hv₁.trans hv₁₂.le) ((div_le_one (by linarith)).mpr (by linarith))
  have hp₁_mem : p₁ ∈ Icc (0 : ℝ) 1 :=
    ⟨by rw [hp₁_def]; exact mul_nonneg (div_nonneg hk.le (by linarith)) hv₁,
      hp1_le_v1.trans (hv₁₂.le.trans hv₂)⟩
  have hp₂_mem : p₂ ∈ Icc (0 : ℝ) 1 :=
    ⟨by rw [hp₂_def]; exact mul_nonneg (div_nonneg hk.le (by linarith)) (hv₁.trans hv₁₂.le),
      hp2_le_v2.trans hv₂⟩
  have hval₁ : ppFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) p₁ k = p₁ := by
    rw [ppFragilityAdjRev_twoPoint_eq hv₁ hv₁₂ hv₂ hα₁ p₁ k]
    have hk1 : k * (v₁ - p₁) = p₁ := by
      rw [hp₁_def]; field_simp [show k + 1 ≠ 0 by linarith]; ring
    have hk2 : p₁ ≤ k * (v₂ - p₁) := by
      linarith [mul_le_mul_of_nonneg_left (show v₁ - p₁ ≤ v₂ - p₁ by linarith) hk.le]
    rw [max_eq_left (sub_nonneg.mpr hp1_le_v1), hk1, min_self,
      max_eq_left (sub_nonneg.mpr (hp1_le_v1.trans hv₁₂.le)), min_eq_left hk2]
    ring
  have hval₂ : ppFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) p₂ k =
      max ((1 - α₁) * p₂) (α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂) := by
    rw [ppFragilityAdjRev_twoPoint_eq hv₁ hv₁₂ hv₂ hα₁ p₂ k]
    have hk2 : k * (v₂ - p₂) = p₂ := by
      rw [hp₂_def]; field_simp [show k + 1 ≠ 0 by linarith]; ring
    rw [max_eq_left (sub_nonneg.mpr hp2_le_v2), hk2, min_self]
    rcases le_or_gt v₁ p₂ with hle | hgt
    · have hmax : max (v₁ - p₂) 0 = 0 := max_eq_right (sub_nonpos.mpr hle)
      have hmin : min p₂ (k * 0) = 0 := by rw [mul_zero]; exact min_eq_right hp₂_mem.1
      have hge : α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂ ≤ (1 - α₁) * p₂ := by
        have hdiff : (1 - α₁) * p₂ - (α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂) =
            α₁ * k * (p₂ - v₁) := by
          rw [hp₂_def]; field_simp [show k + 1 ≠ 0 by linarith]; ring
        linarith [mul_nonneg (mul_nonneg hα₁.1.le hk.le) (sub_nonneg.mpr hle)]
      rw [hmax, hmin, mul_zero, zero_add, max_eq_left hge]
    · have hk_lt : k * (v₁ - p₂) < p₂ := by
        linarith [mul_lt_mul_of_pos_left (show v₁ - p₂ < v₂ - p₂ by linarith) hk]
      have hdiff : (1 - α₁) * p₂ + α₁ * (k * (v₁ - p₂)) =
          α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂ := by
        rw [hp₂_def]; field_simp [show k + 1 ≠ 0 by linarith]; ring
      have hle : (1 - α₁) * p₂ ≤ α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂ := by
        linarith [mul_pos (mul_pos hα₁.1 hk) (sub_pos.mpr hgt)]
      rw [max_eq_left (sub_nonneg.mpr hgt.le), min_eq_right hk_lt.le,
        add_comm, hdiff, max_eq_right hle]
  obtain ⟨_, _, hgr_sup⟩ := exists_isGreatest_ppFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) hk.le
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp, hgr⟩ := exists_isGreatest_ppFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) hk.le
    rw [ppMaxFragilityAdjRev_def, hgr.csSup_eq]
    exact twoPoint_rev_le_max_candidates hv₁ hv₁₂ hv₂ hα₁ hp hk
  · have hm1 : p₁ ≤ ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) k :=
      hval₁ ▸ le_csSup hgr_sup.bddAbove (mem_image_of_mem _ hp₁_mem)
    have hm2 : max ((1 - α₁) * p₂) (α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂) ≤
        ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) k :=
      hval₂ ▸ le_csSup hgr_sup.bddAbove (mem_image_of_mem _ hp₂_mem)
    rw [show (1 - α₁) * (k / (k + 1)) * v₂ = (1 - α₁) * p₂ by rw [hp₂_def]; ring]
    exact max_le hm1 hm2

private lemma twoPointMaxFragilityAdjRev_eq_of_gt_branch {v₁ v₂ α₁ τ x : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ < v₂) (hv₂ : v₂ ≤ 1) (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1)
    (hbranch1' : (1 - α₁) * v₁ < τ) (hx : 0 < x)
    (hτx : τ ≤ ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) x) :
    ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) x =
      (x / (x + 1)) * max v₁ ((1 - α₁) * v₂) := by
  have hα1p : 0 < 1 - α₁ := sub_pos.mpr hα₁.2
  have hv21 : 0 < v₂ - v₁ := sub_pos.mpr hv₁₂
  rw [twoPointMaxFragilityAdjRev_eq hv₁ hv₁₂ hv₂ hα₁ hx] at hτx ⊢
  have hmax_of_le : ∀ a b c : ℝ, c ≤ max a b → max a (max b c) = max a b := by
    intro a b c hcab
    rcases le_max_iff.mp hcab with hca | hcb
    · exact le_antisymm (max_le (le_max_left _ _) (max_le (le_max_right _ _) hcab))
        (max_le (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _)))
    · rw [max_eq_left hcb]
  have hmid_le : α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂ ≤
      max ((x / (x + 1)) * v₁) ((1 - α₁) * (x / (x + 1)) * v₂) := by
    by_cases h1 : x * (v₂ - v₁) ≤ v₁
    · by_cases h2 : α₁ * (x + 1) ≤ 1
      · exfalso
        have hx_le2 : x / (x + 1) ≤ 1 - α₁ := by
          rw [div_le_iff₀ (show 0 < x + 1 by linarith)]; linarith
        have hx_le1 : x / (x + 1) * v₂ ≤ v₁ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < x + 1 by linarith)]; linarith
        have hA : (x / (x + 1)) * v₁ ≤ (1 - α₁) * v₁ :=
          mul_le_mul_of_nonneg_right hx_le2 hv₁
        have hB : (1 - α₁) * (x / (x + 1)) * v₂ ≤ (1 - α₁) * v₁ := by nlinarith [hα1p]
        have hC : α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂ ≤ (1 - α₁) * v₁ := by
          have hid : ((1 - α₁) * v₁ -
              (α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂)) * (x + 1) =
              (v₁ - x * (v₂ - v₁)) * (1 - α₁ * (x + 1)) := by
            field_simp [show x + 1 ≠ 0 by linarith]; ring
          have hnonneg : 0 ≤ (v₁ - x * (v₂ - v₁)) * (1 - α₁ * (x + 1)) :=
            mul_nonneg (by linarith) (by linarith)
          nlinarith [show (0 : ℝ) < x + 1 by linarith]
        linarith [max_le hA (max_le hB hC)]
      · have hdiff : (x / (x + 1)) * v₁ -
            (α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂) =
            (α₁ * (x + 1) - 1) * (x / (x + 1)) * (v₂ - v₁) := by
          field_simp [show x + 1 ≠ 0 by linarith]; ring
        have hge0 : 0 ≤ (α₁ * (x + 1) - 1) * (x / (x + 1)) * (v₂ - v₁) :=
          mul_nonneg (mul_nonneg (by linarith) (div_nonneg hx.le (by linarith))) hv21.le
        exact (by linarith : α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂ ≤
          (x / (x + 1)) * v₁).trans (le_max_left _ _)
    · have hx1 : x + 1 ≠ 0 := by linarith
      have hx_le1 : v₁ ≤ x / (x + 1) * v₂ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (show 0 < x + 1 by linarith)]; linarith
      have hdiff : (1 - α₁) * (x / (x + 1)) * v₂ -
          (α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂) =
          α₁ * x * (x / (x + 1) * v₂ - v₁) := by
        field_simp [hx1]; ring
      have hge0 : 0 ≤ α₁ * x * (x / (x + 1) * v₂ - v₁) :=
        mul_nonneg (mul_nonneg hα₁.1.le hx.le) (sub_nonneg.mpr hx_le1)
      exact (by linarith : α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂ ≤
        (1 - α₁) * (x / (x + 1)) * v₂).trans (le_max_right _ _)
  have hfac : max ((x / (x + 1)) * v₁) ((1 - α₁) * (x / (x + 1)) * v₂) =
      (x / (x + 1)) * max v₁ ((1 - α₁) * v₂) := by
    rw [show (1 - α₁) * (x / (x + 1)) * v₂ = (x / (x + 1)) * ((1 - α₁) * v₂) by ring]
    exact (mul_max_of_nonneg _ _ (div_nonneg hx.le (by linarith))).symm
  rw [hmax_of_le _ _ _ hmid_le, hfac]

/-- **Proposition 6**: exact closed-form characterization of
feasibility, optimal fragility `twoPointOptFragility`, and optimal posted price `twoPointOptPrice`
under a non-degenerate two-point empirical distribution (`0 ≤ v₁ < v₂ ≤ 1`, `α₁ ∈ (0, 1)`,
`0 < τ < max v₁ ((1 - α₁) * v₂)`). -/
theorem prop_discreteSol_twoPointUnitDist {v₁ v₂ α₁ τ : ℝ}
    (hv₁ : 0 ≤ v₁) (hv₁₂ : v₁ < v₂) (hv₂ : v₂ ≤ 1) (hα₁ : α₁ ∈ Ioo (0 : ℝ) 1)
    (hτ0 : 0 < τ) :
    ((∃ p k, IsRSPPFeasible (twoPointUnitDist v₁ v₂ α₁) τ p k) ↔
        τ < maxPostedRevenue (twoPointUnitDist v₁ v₂ α₁)) ∧
      (τ < maxPostedRevenue (twoPointUnitDist v₁ v₂ α₁) →
        rsPPOptimalFragility (twoPointUnitDist v₁ v₂ α₁) τ = twoPointOptFragility v₁ v₂ α₁ τ ∧
        IsRSPPFeasible (twoPointUnitDist v₁ v₂ α₁) τ
          (twoPointOptPrice v₁ v₂ α₁ τ) (twoPointOptFragility v₁ v₂ α₁ τ)) := by
  obtain ⟨hunit, hmean, hmax⟩ :=
    isUnitDist_mean_maxPostedRevenue_twoPointUnitDist hv₁ hv₁₂ hv₂ hα₁
  have hv2_pos : 0 < v₂ := hv₁.trans_lt hv₁₂
  have hα1p : 0 < 1 - α₁ := by linarith [hα₁.2]
  have hPi_pos : 0 < maxPostedRevenue (twoPointUnitDist v₁ v₂ α₁) := by
    rw [hmax]; exact lt_max_of_lt_right (mul_pos hα1p hv2_pos)
  refine ⟨exists_isRSPPFeasible_iff_lt_maxPostedRevenue hunit hPi_pos, fun hτPi ↦ ?_⟩
  rw [hmax] at hτPi
  set k := rsPPOptimalFragility (twoPointUnitDist v₁ v₂ α₁) τ
  have hleast := isLeast_rsPPOptimalFragility hunit hτ0 (by rwa [hmax])
  obtain ⟨hk_pos, _⟩ := (exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hunit).mp hleast.1
  have hsat : ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) k = τ :=
    ppMaxFragilityAdjRev_rsPPOptimalFragility hunit hτ0 (by rwa [hmax])
  have hmid_val : ∀ k' : ℝ, 0 < k' →
      let g := fun x ↦ α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂
      g k' = τ ↔ α₁ * (v₂ - v₁) * k' ^ 2 - (α₁ * v₁ + (1 - α₁) * v₂ - τ) * k' + τ = 0 :=
    fun k' hk' ↦ by
      dsimp only
      have hk1 : k' + 1 ≠ 0 := by linarith
      rw [show α₁ * k' * v₁ + (1 / (k' + 1) - α₁) * k' * v₂ =
          (α₁ * k' * (k' + 1) * v₁ + (1 - α₁ * (k' + 1)) * k' * v₂) / (k' + 1) by
        field_simp [hk1], div_eq_iff hk1]
      constructor <;> intro h <;> linarith
  let μ₀ := α₁ * v₁ + (1 - α₁) * v₂
  let Δ := (μ₀ - τ) ^ 2 - 4 * α₁ * τ * (v₂ - v₁)
  have hv21 : 0 < v₂ - v₁ := sub_pos.mpr hv₁₂
  by_cases hbranch1 : τ ≤ (1 - α₁) * v₁
  · have hv1_pos : 0 < v₁ := pos_of_mul_pos_right (hτ0.trans_le hbranch1) hα1p.le
    have hk_bound1 : ∀ {x : ℝ}, 0 < x →
        ((1 - α₁) * (x / (x + 1)) * v₂ ≤ α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂ ↔
          x * (v₂ - v₁) ≤ v₁) := fun {x} hx ↦ by
      have hx1 : 0 < x + 1 := by linarith
      have hdiff : (α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂) - (1 - α₁) * (x / (x + 1)) * v₂ =
          (α₁ * x / (x + 1)) * (v₁ - x * (v₂ - v₁)) := by field_simp [hx1.ne']; ring
      rw [← sub_nonneg, hdiff, mul_nonneg_iff_of_pos_left (div_pos (mul_pos hα₁.1 hx) hx1),
        sub_nonneg]
    have hk_bound2 : ∀ {x : ℝ}, 0 < x →
        ((x / (x + 1)) * v₁ ≤ α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂ ↔
          α₁ * (x + 1) ≤ 1) := fun {x} hx ↦ by
      have hx1 : 0 < x + 1 := by linarith
      have hdiff : (α₁ * x * v₁ + (1 / (x + 1) - α₁) * x * v₂) - (x / (x + 1)) * v₁ =
          ((x / (x + 1)) * (v₂ - v₁)) * (1 - α₁ * (x + 1)) := by field_simp [hx1.ne']; ring
      rw [← sub_nonneg, hdiff, mul_nonneg_iff_of_pos_left (mul_pos (div_pos hx hx1) hv21),
        sub_nonneg]
    let k_thresh := min (v₁ / (v₂ - v₁)) (1 / α₁ - 1)
    have hkt_pos : 0 < k_thresh :=
      lt_min (div_pos hv1_pos hv21) (sub_pos.mpr ((one_lt_div hα₁.1).mpr hα₁.2))
    have hkt_le1 : k_thresh * (v₂ - v₁) ≤ v₁ := (le_div_iff₀ hv21).mp (min_le_left _ _)
    have hkt_le2 : α₁ * (k_thresh + 1) ≤ 1 :=
      (le_div_iff₀' hα₁.1).mp (by linarith [min_le_right (v₁ / (v₂ - v₁)) (1 / α₁ - 1)])
    have hval_kt : ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) k_thresh =
        α₁ * k_thresh * v₁ + (1 / (k_thresh + 1) - α₁) * k_thresh * v₂ := by
      rw [twoPointMaxFragilityAdjRev_eq hv₁ hv₁₂ hv₂ hα₁ hkt_pos,
        max_eq_right ((hk_bound1 hkt_pos).mpr hkt_le1),
        max_eq_right ((hk_bound2 hkt_pos).mpr hkt_le2)]
    have hge_branch1 :
        (1 - α₁) * v₁ ≤ ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) k_thresh := by
      rw [hval_kt]
      have hid : (α₁ * k_thresh * v₁ + (1 / (k_thresh + 1) - α₁) * k_thresh * v₂ -
          (1 - α₁) * v₁) * (k_thresh + 1) =
          -(v₁ - k_thresh * (v₂ - v₁)) * (1 - α₁ * (k_thresh + 1)) := by
        field_simp [show k_thresh + 1 ≠ 0 by linarith]; ring
      rcases le_total (v₁ / (v₂ - v₁)) (1 / α₁ - 1) with hcase | hcase
      · have h0 : v₁ - k_thresh * (v₂ - v₁) = 0 := by
          rw [show k_thresh = v₁ / (v₂ - v₁) from min_eq_left hcase, div_mul_cancel₀ _ hv21.ne',
            sub_self]
        rw [h0, neg_zero, zero_mul] at hid
        nlinarith [show (0 : ℝ) < k_thresh + 1 by linarith]
      · have h0 : 1 - α₁ * (k_thresh + 1) = 0 := by
          rw [show k_thresh = 1 / α₁ - 1 from min_eq_right hcase]; field_simp [hα₁.1.ne']; ring
        rw [h0, mul_zero] at hid
        nlinarith [show (0 : ℝ) < k_thresh + 1 by linarith]
    have hk_le_kt : k ≤ k_thresh :=
      hleast.2 ((exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hunit).mpr
        ⟨hkt_pos, hbranch1.trans hge_branch1⟩)
    have hmid_k : τ = α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂ := by
      rw [← hsat, twoPointMaxFragilityAdjRev_eq hv₁ hv₁₂ hv₂ hα₁ hk_pos,
        max_eq_right ((hk_bound1 hk_pos).mpr
          ((mul_le_mul_of_nonneg_right hk_le_kt hv21.le).trans hkt_le1)),
        max_eq_right ((hk_bound2 hk_pos).mpr
          ((mul_le_mul_of_nonneg_left (add_le_add hk_le_kt le_rfl) hα₁.1.le).trans hkt_le2))]
    have hquad := (hmid_val k hk_pos).mp hmid_k.symm
    have hΔ_eq_k : Δ = (2 * α₁ * (v₂ - v₁) * k - (μ₀ - τ)) ^ 2 := by
      have hid : (2 * α₁ * (v₂ - v₁) * k - (μ₀ - τ)) ^ 2 - Δ =
          4 * α₁ * (v₂ - v₁) * (α₁ * (v₂ - v₁) * k ^ 2 - (μ₀ - τ) * k + τ) := by
        dsimp only [Δ]; ring
      have hz : α₁ * (v₂ - v₁) * k ^ 2 - (μ₀ - τ) * k + τ = 0 := hquad
      rw [hz, mul_zero] at hid; linarith
    have hΔ : 0 ≤ Δ := hΔ_eq_k ▸ sq_nonneg _
    have hμτ : 0 < μ₀ - τ := by
      have h1 : (1 - α₁) * v₁ < α₁ * v₁ + (1 - α₁) * v₂ := by nlinarith [hα₁.1, hv1_pos, hv₁₂]
      dsimp only [μ₀]; linarith
    have hQ_kt : α₁ * (v₂ - v₁) * k_thresh ^ 2 - (μ₀ - τ) * k_thresh + τ ≤ 0 := by
      have hge : τ ≤ α₁ * k_thresh * v₁ + (1 / (k_thresh + 1) - α₁) * k_thresh * v₂ :=
        hbranch1.trans (hval_kt ▸ hge_branch1)
      have hdiff : (α₁ * k_thresh * v₁ + (1 / (k_thresh + 1) - α₁) * k_thresh * v₂ - τ) *
          (k_thresh + 1) = -(α₁ * (v₂ - v₁) * k_thresh ^ 2 - (μ₀ - τ) * k_thresh + τ) := by
        dsimp only [μ₀]; field_simp [show k_thresh + 1 ≠ 0 by linarith]; ring
      linarith [mul_nonneg (sub_nonneg.mpr hge) (show (0 : ℝ) ≤ k_thresh + 1 by linarith)]
    let r₁ := (μ₀ - τ - Real.sqrt Δ) / (2 * α₁ * (v₂ - v₁))
    have hr₁_eq_opt : r₁ = twoPointOptFragility v₁ v₂ α₁ τ := by
      simp [twoPointOptFragility, hbranch1, r₁, μ₀, Δ]
    have hden_pos : 0 < 2 * α₁ * (v₂ - v₁) := mul_pos (mul_pos zero_lt_two hα₁.1) hv21
    have hsqrt_lt : Real.sqrt Δ < μ₀ - τ := by
      rw [Real.sqrt_lt' hμτ]
      have : 0 < 4 * α₁ * τ * (v₂ - v₁) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hα₁.1) hτ0) hv21
      dsimp only [Δ]; linarith
    have hr₁_pos : 0 < r₁ := div_pos (sub_pos.mpr hsqrt_lt) hden_pos
    have hr₁_quad : α₁ * (v₂ - v₁) * r₁ ^ 2 - (μ₀ - τ) * r₁ + τ = 0 := by
      have h1 : 2 * α₁ * (v₂ - v₁) * r₁ - (μ₀ - τ) = -Real.sqrt Δ := by
        have := mul_div_cancel₀ (μ₀ - τ - Real.sqrt Δ) hden_pos.ne'
        linarith [show 2 * α₁ * (v₂ - v₁) * r₁ = 2 * α₁ * (v₂ - v₁) *
          ((μ₀ - τ - Real.sqrt Δ) / (2 * α₁ * (v₂ - v₁))) from rfl]
      have hsq : (2 * α₁ * (v₂ - v₁) * r₁ - (μ₀ - τ)) ^ 2 = Δ := by
        rw [h1, neg_sq, Real.sq_sqrt hΔ]
      have hfac : (2 * α₁ * (v₂ - v₁) * r₁ - (μ₀ - τ)) ^ 2 - Δ =
          4 * α₁ * (v₂ - v₁) * (α₁ * (v₂ - v₁) * r₁ ^ 2 - (μ₀ - τ) * r₁ + τ) := by
        dsimp only [Δ]; ring
      have hzero : 4 * α₁ * (v₂ - v₁) * (α₁ * (v₂ - v₁) * r₁ ^ 2 - (μ₀ - τ) * r₁ + τ) = 0 := by
        linarith
      exact (mul_eq_zero.mp hzero).resolve_left (by linarith)
    have hr₁_le_kt : r₁ ≤ k_thresh := by
      have hsq_le : (2 * α₁ * (v₂ - v₁) * k_thresh - (μ₀ - τ)) ^ 2 ≤ Δ := by
        have hfac : Δ - (2 * α₁ * (v₂ - v₁) * k_thresh - (μ₀ - τ)) ^ 2 =
            -(2 * (2 * α₁ * (v₂ - v₁))) *
              (α₁ * (v₂ - v₁) * k_thresh ^ 2 - (μ₀ - τ) * k_thresh + τ) := by
          dsimp only [Δ]; ring
        have hprod := mul_nonpos_of_nonneg_of_nonpos (by linarith [hden_pos] :
          0 ≤ 2 * (2 * α₁ * (v₂ - v₁))) hQ_kt
        linarith
      have habs : -(Real.sqrt Δ) ≤ 2 * α₁ * (v₂ - v₁) * k_thresh - (μ₀ - τ) :=
        (abs_le_of_sq_le_sq' (hsq_le.trans_eq (Real.sq_sqrt hΔ).symm) (Real.sqrt_nonneg Δ)).1
      exact (div_le_iff₀' hden_pos).mpr (by linarith)
    have hr₁_feas : ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) r₁ = τ := by
      rw [twoPointMaxFragilityAdjRev_eq hv₁ hv₁₂ hv₂ hα₁ hr₁_pos,
        max_eq_right ((hk_bound1 hr₁_pos).mpr
          ((mul_le_mul_of_nonneg_right hr₁_le_kt hv21.le).trans hkt_le1)),
        max_eq_right ((hk_bound2 hr₁_pos).mpr
          ((mul_le_mul_of_nonneg_left (add_le_add hr₁_le_kt le_rfl) hα₁.1.le).trans hkt_le2))]
      exact (hmid_val r₁ hr₁_pos).mpr hr₁_quad
    have hk_le_r₁ : k ≤ r₁ :=
      hleast.2 ((exists_isRSPPFeasible_iff_le_ppMaxFragilityAdjRev hunit).mpr
        ⟨hr₁_pos, hr₁_feas.ge⟩)
    have hr₁_le_k : r₁ ≤ k := by
      have habs : -(Real.sqrt Δ) ≤ 2 * α₁ * (v₂ - v₁) * k - (μ₀ - τ) :=
        (abs_le_of_sq_le_sq' (by rw [Real.sq_sqrt hΔ, ← hΔ_eq_k]) (Real.sqrt_nonneg Δ)).1
      exact (div_le_iff₀' hden_pos).mpr (by linarith)
    have hk_eq : k = twoPointOptFragility v₁ v₂ α₁ τ :=
      (le_antisymm hk_le_r₁ hr₁_le_k).trans hr₁_eq_opt
    have hprice_eq : twoPointOptPrice v₁ v₂ α₁ τ = (k / (k + 1)) * v₂ := by
      simp [twoPointOptPrice, hbranch1, hk_eq]
    refine ⟨hk_eq, (isRSPPFeasible_iff_le_ppFragilityAdjRev hunit).mpr ⟨?_, hk_eq ▸ hk_pos, ?_⟩⟩
    · rw [hprice_eq]
      exact ⟨mul_nonneg (div_nonneg hk_pos.le (by linarith)) hv2_pos.le,
        (mul_le_of_le_one_left hv2_pos.le ((div_le_one (by linarith)).mpr (by linarith))).trans hv₂⟩
    · rw [hprice_eq, ← hk_eq, ppFragilityAdjRev_twoPoint_eq hv₁ hv₁₂ hv₂ hα₁ _ k]
      have hk2_eq : k * (v₂ - (k / (k + 1)) * v₂) = (k / (k + 1)) * v₂ := by
        field_simp [show k + 1 ≠ 0 by linarith]; ring
      have hp2_le_v2 : (k / (k + 1)) * v₂ ≤ v₂ :=
        mul_le_of_le_one_left hv2_pos.le ((div_le_one (by linarith)).mpr (by linarith))
      have hp2_lt_v1 : (k / (k + 1)) * v₂ ≤ v₁ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (show 0 < k + 1 by linarith)]
        have := (mul_le_mul_of_nonneg_right hk_le_kt hv21.le).trans hkt_le1
        linarith [show k * (v₂ - v₁) = k * v₂ - k * v₁ by ring]
      have hk_lt1 : k * (v₁ - (k / (k + 1)) * v₂) ≤ (k / (k + 1)) * v₂ := by
        linarith [mul_lt_mul_of_pos_left (show v₁ - (k / (k + 1)) * v₂ < v₂ - (k / (k + 1)) * v₂ by
          linarith) hk_pos]
      rw [max_eq_left (sub_nonneg.mpr hp2_lt_v1), min_eq_right hk_lt1,
        max_eq_left (sub_nonneg.mpr hp2_le_v2), hk2_eq, min_self]
      have hid : α₁ * (k * (v₁ - k / (k + 1) * v₂)) + (1 - α₁) * (k / (k + 1) * v₂) =
          α₁ * k * v₁ + (1 / (k + 1) - α₁) * k * v₂ := by
        field_simp [show k + 1 ≠ 0 by linarith]; ring
      rw [hid, ← hmid_k]
  · have hbranch1' : (1 - α₁) * v₁ < τ := lt_of_not_ge hbranch1
    have hk_eq_clean : ppMaxFragilityAdjRev (twoPointUnitDist v₁ v₂ α₁) k =
        (k / (k + 1)) * max v₁ ((1 - α₁) * v₂) :=
      twoPointMaxFragilityAdjRev_eq_of_gt_branch hv₁ hv₁₂ hv₂ hα₁ hbranch1' hk_pos hsat.ge
    rw [hsat] at hk_eq_clean
    by_cases hbranch2 : v₁ ≤ (1 - α₁) * v₂
    · have hM_eq : max v₁ ((1 - α₁) * v₂) = (1 - α₁) * v₂ := max_eq_right hbranch2
      rw [hM_eq] at hk_eq_clean hτPi
      have hk_eq : k = twoPointOptFragility v₁ v₂ α₁ τ := by
        have hk1 : k + 1 ≠ 0 := by linarith
        have hden : (1 - α₁) * v₂ - τ ≠ 0 := by linarith
        have hmul : k * ((1 - α₁) * v₂) = τ * (k + 1) := by
          have h1 : k * ((1 - α₁) * v₂) / (k + 1) = τ := by
            linarith [show k / (k + 1) * ((1 - α₁) * v₂) = k * ((1 - α₁) * v₂) / (k + 1) by ring]
          exact (div_eq_iff hk1).mp h1
        simp only [twoPointOptFragility, hbranch1, hbranch2, ↓reduceIte]
        rw [eq_div_iff hden]; linarith
      have hprice_eq : twoPointOptPrice v₁ v₂ α₁ τ = (k / (k + 1)) * v₂ := by
        simp [twoPointOptPrice, hbranch1, hbranch2, hk_eq]
      refine ⟨hk_eq, (isRSPPFeasible_iff_le_ppFragilityAdjRev hunit).mpr ⟨?_, hk_eq ▸ hk_pos, ?_⟩⟩
      · rw [hprice_eq]
        exact ⟨mul_nonneg (div_nonneg hk_pos.le (by linarith)) hv2_pos.le,
          (mul_le_of_le_one_left hv2_pos.le ((div_le_one (by linarith)).mpr (by linarith))).trans
            hv₂⟩
      · rw [hprice_eq, ← hk_eq, ppFragilityAdjRev_twoPoint_eq hv₁ hv₁₂ hv₂ hα₁ _ k]
        have h1_nonneg :
            0 ≤ α₁ * min ((k / (k + 1)) * v₂) (k * max (v₁ - (k / (k + 1)) * v₂) 0) :=
          mul_nonneg hα₁.1.le (le_min (mul_nonneg (div_nonneg hk_pos.le (by linarith)) hv2_pos.le)
            (mul_nonneg hk_pos.le (le_max_right _ _)))
        have h2_eq : min ((k / (k + 1)) * v₂) (k * max (v₂ - (k / (k + 1)) * v₂) 0) =
            (k / (k + 1)) * v₂ := by
          have hk2_eq : k * (v₂ - (k / (k + 1)) * v₂) = (k / (k + 1)) * v₂ := by
            field_simp [show k + 1 ≠ 0 by linarith]; ring
          have hp2_le_v2 : (k / (k + 1)) * v₂ ≤ v₂ :=
            mul_le_of_le_one_left hv2_pos.le ((div_le_one (by linarith)).mpr (by linarith))
          rw [max_eq_left (sub_nonneg.mpr hp2_le_v2), hk2_eq, min_self]
        rw [h2_eq]; linarith
    · have hM_eq : max v₁ ((1 - α₁) * v₂) = v₁ := max_eq_left (le_of_not_ge hbranch2)
      rw [hM_eq] at hk_eq_clean hτPi
      have hk_eq : k = twoPointOptFragility v₁ v₂ α₁ τ := by
        have hk1 : k + 1 ≠ 0 := by linarith
        have hden : v₁ - τ ≠ 0 := by linarith
        have hmul : k * v₁ = τ * (k + 1) := by
          have h1 : k * v₁ / (k + 1) = τ := by
            linarith [show k / (k + 1) * v₁ = k * v₁ / (k + 1) by ring]
          exact (div_eq_iff hk1).mp h1
        simp only [twoPointOptFragility, hbranch1, hbranch2, ↓reduceIte]
        rw [eq_div_iff hden]; linarith
      have hprice_eq : twoPointOptPrice v₁ v₂ α₁ τ = (k / (k + 1)) * v₁ := by
        simp [twoPointOptPrice, hbranch1, hbranch2, hk_eq]
      refine ⟨hk_eq, (isRSPPFeasible_iff_le_ppFragilityAdjRev hunit).mpr ⟨?_, hk_eq ▸ hk_pos, ?_⟩⟩
      · rw [hprice_eq]
        exact ⟨mul_nonneg (div_nonneg hk_pos.le (by linarith)) hv₁,
          (mul_le_of_le_one_left hv₁ ((div_le_one (by linarith)).mpr (by linarith))).trans
            (hv₁₂.le.trans hv₂)⟩
      · rw [hprice_eq, ← hk_eq, ppFragilityAdjRev_twoPoint_eq hv₁ hv₁₂ hv₂ hα₁ _ k]
        have hk1_eq : k * (v₁ - (k / (k + 1)) * v₁) = (k / (k + 1)) * v₁ := by
          field_simp [show k + 1 ≠ 0 by linarith]; ring
        have hp1_le_v1 : (k / (k + 1)) * v₁ ≤ v₁ :=
          mul_le_of_le_one_left hv₁ ((div_le_one (by linarith)).mpr (by linarith))
        have hk2_ge : (k / (k + 1)) * v₁ ≤ k * (v₂ - (k / (k + 1)) * v₁) := by
          have : k * (v₁ - (k / (k + 1)) * v₁) ≤ k * (v₂ - (k / (k + 1)) * v₁) :=
            mul_le_mul_of_nonneg_left (by linarith) hk_pos.le
          linarith
        rw [max_eq_left (sub_nonneg.mpr hp1_le_v1), hk1_eq, min_self,
          max_eq_left (sub_nonneg.mpr (hp1_le_v1.trans hv₁₂.le)), min_eq_left hk2_ge]
        linarith

/-- Closed-form example from Section 4.2.1: for the empirical distribution
$\{(0.3, 0.5), (0.7, 0.5)\}$ (`twoPointUnitDist (3 / 10) (7 / 10) (1 / 2)`),
`ppMaxFragilityAdjRev (twoPointUnitDist (3 / 10) (7 / 10) (1 / 2)) k` equals
`(3 / 20) * k + (7 / 20) * (k * (1 - k) / (1 + k))` for `k ∈ (0, 3/4]` and
`(7 / 20) * (k / (1 + k))` for `k ∈ (3/4, ∞)`. -/
theorem ppMaxFragilityAdjRev_twoPoint_example {k : ℝ} (hk : 0 < k) :
    ppMaxFragilityAdjRev (twoPointUnitDist (3 / 10) (7 / 10) (1 / 2)) k =
      if k ≤ 3 / 4 then (3 / 20) * k + (7 / 20) * (k * (1 - k) / (1 + k))
      else (7 / 20) * (k / (1 + k)) := by
  rw [twoPointMaxFragilityAdjRev_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) hk]
  have hk1 : k + 1 ≠ 0 := by linarith
  have h1_le_2 : (k / (k + 1)) * (3 / 10) ≤ (1 - 1 / 2) * (k / (k + 1)) * (7 / 10) := by
    have : 0 ≤ k / (k + 1) := div_nonneg hk.le (by linarith)
    linarith
  rw [max_eq_right (h1_le_2.trans (le_max_left _ _))]
  have hdiff : (1 / 2 : ℝ) * k * (3 / 10) + (1 / (k + 1) - 1 / 2) * k * (7 / 10) -
      (1 - 1 / 2) * (k / (k + 1)) * (7 / 10) = k * (3 - 4 * k) / (20 * (k + 1)) := by
    field_simp [hk1]; ring
  split_ifs with hle
  · have hge : (1 - 1 / 2) * (k / (k + 1)) * (7 / 10) ≤
        (1 / 2) * k * (3 / 10) + (1 / (k + 1) - 1 / 2) * k * (7 / 10) := by
      have hnonneg : 0 ≤ k * (3 - 4 * k) / (20 * (k + 1)) :=
        div_nonneg (mul_nonneg hk.le (by linarith)) (by linarith)
      linarith
    rw [max_eq_right hge]; field_simp [hk1]; ring
  · have hle' : (1 / 2) * k * (3 / 10) + (1 / (k + 1) - 1 / 2) * k * (7 / 10) ≤
        (1 - 1 / 2) * (k / (k + 1)) * (7 / 10) := by
      have hnonpos : k * (3 - 4 * k) / (20 * (k + 1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hk.le (by linarith))
          (by linarith)
      linarith
    rw [max_eq_left hle']; field_simp [hk1]; ring

/-- **Counterexample to discrete concavity and maximizer uniqueness**:
(1) under `twoPointUnitDist (3 / 10) (7 / 10) (1 / 2)` at `k = 1`,
`p ↦ ppFragilityAdjRev ... p 1` is not concave on `[0, 1]`, and
(2) under `twoPointUnitDist (1 / 2) (3 / 4) (1 / 2)` at `k = 1`, `ppMaxFragilityAdjRev ... 1` is
attained on the entire non-degenerate interval `[1 / 4, 3 / 8]` rather than at a unique price. -/
theorem not_concaveOn_and_nonunique_max_twoPointUnitDist :
    ¬ ConcaveOn ℝ (Icc (0 : ℝ) 1)
        (fun p ↦ ppFragilityAdjRev (twoPointUnitDist (3 / 10) (7 / 10) (1 / 2)) p 1) ∧
      ∀ p ∈ Icc (1 / 4 : ℝ) (3 / 8),
        ppFragilityAdjRev (twoPointUnitDist (1 / 2) (3 / 4) (1 / 2)) p 1 =
          ppMaxFragilityAdjRev (twoPointUnitDist (1 / 2) (3 / 4) (1 / 2)) 1 := by
  constructor
  · intro hconc
    have h14 :
        ppFragilityAdjRev (twoPointUnitDist (3 / 10) (7 / 10) (1 / 2)) (1 / 4) 1 = 3 / 20 := by
      rw [ppFragilityAdjRev_twoPoint_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have h720 :
        ppFragilityAdjRev (twoPointUnitDist (3 / 10) (7 / 10) (1 / 2)) (7 / 20) 1 = 7 / 40 := by
      rw [ppFragilityAdjRev_twoPoint_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have h310 :
        ppFragilityAdjRev (twoPointUnitDist (3 / 10) (7 / 10) (1 / 2)) (3 / 10) 1 = 3 / 20 := by
      rw [ppFragilityAdjRev_twoPoint_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
      norm_num
    have hineq := hconc.2 (show (1 / 4 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (7 / 20 : ℝ) ∈ Icc 0 1 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hineq
    rw [show (1 / 2 : ℝ) * (1 / 4) + (1 / 2) * (7 / 20) = 3 / 10 by norm_num,
      h14, h720, h310] at hineq
    norm_num at hineq
  · have hmax : ppMaxFragilityAdjRev (twoPointUnitDist (1 / 2) (3 / 4) (1 / 2)) 1 = 1 / 4 := by
      rw [twoPointMaxFragilityAdjRev_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        zero_lt_one]
      norm_num
    intro p hp
    rw [hmax, ppFragilityAdjRev_twoPoint_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [max_eq_left (by linarith [hp.2]), min_eq_right (by linarith [hp.1]),
      max_eq_left (by linarith [hp.2]), min_eq_left (by linarith [hp.2])]
    linarith

end Papers.arxiv_2605_17741

