module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junjie Guo, "Forward Tangent-Centered
   Sinkhorn DRO: Exact Nominal Recovery from Optimal Transport to KL", arXiv:2610.30144,
   https://arxiv.org/abs/2610.30144v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_30144.RawCenterAndCanonical
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Topology.MetricSpace.Basic

/-!
# Exact Plan-KL Geometry and Canonical Affine Centering

Proves the exact plan-KL identity, conditional chain-rule decomposition, global Bregman-plan-KL
identity, KL/TV lower bounds, convexity, and zero-budget/KL-ball characterization (`thm:plan-kl`),
together with uniqueness of affine tangent recentering up to the simplex gauge (`prop:canonical`),
for `arXiv:2610.30144`.

## Main declarations

* `Papers.arxiv_2610_30144.bregmanRemainder_eotValue_eq_planKL` and
  `Papers.arxiv_2610_30144.tcDivergence_eq_planKL`: exact plan-KL identities (`thm:plan-kl`).
* `Papers.arxiv_2610_30144.planKL_eq_marginalKL_add_condRowKL`: KL chain-rule decomposition.
* `Papers.arxiv_2610_30144.tcDivergence_ge_marginalKL_and_l1`: KL and total-variation lower
  bounds.
* `Papers.arxiv_2610_30144.convexOn_tcDivergence`,
  `Papers.arxiv_2610_30144.tcAmbiguitySet_zero_and_subset_klBall`, and
  `Papers.arxiv_2610_30144.tcAmbiguitySet_nonempty_compact_convex`: convexity, zero-budget
  collapse, marginal KL ball inclusion, and nonemptiness/compactness (`thm:plan-kl`).
* `Papers.arxiv_2610_30144.prop_canonical`: uniqueness of affine tangent centering
  (`prop:canonical`).

## Source correspondence

* `main.tex`.
* `appendix.tex`.

## Formalization Notes

None.
-/

public section

open Finset Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2610_30144

section PlanKLGeometry

variable {m : ℕ}

/-- Relative entropy (KL divergence) between two $m \times m$ couplings. -/
noncomputable def planKL (P Q : Matrix (Fin m) (Fin m) ℝ) : ℝ :=
  InformationTheory.discreteKLDiv (fun x : Fin m × Fin m ↦ P x.1 x.2)
    (fun x : Fin m × Fin m ↦ Q x.1 x.2)

lemma planKL_eq_sum (P Q : Matrix (Fin m) (Fin m) ℝ) :
    planKL P Q = ∑ j, ∑ i, P j i * Real.log (P j i / Q j i) := by
  rw [planKL, InformationTheory.discreteKLDiv_eq_sum, Fintype.sum_prod_type]

/-- Marginal KL divergence $\mathrm{KL}(q \Vert p) = \sum_j q_j \log(q_j / p_j)$
on $\mathbb{R}^m$. -/
noncomputable def marginalKL (q p : Fin m → ℝ) : ℝ :=
  InformationTheory.discreteKLDiv q p

lemma marginalKL_eq_sum (q p : Fin m → ℝ) :
    marginalKL q p = ∑ j, q j * Real.log (q j / p j) :=
  InformationTheory.discreteKLDiv_eq_sum q p

/-- Row-conditioned kernel $\Pi(\cdot \mid j)$ defined by $\Pi_{ji} / \sum_k \Pi_{jk}$. -/
noncomputable def condRowPlan (P : Matrix (Fin m) (Fin m) ℝ) (j i : Fin m) : ℝ :=
  P j i / ∑ k, P j k

lemma condRowPlan_apply (P : Matrix (Fin m) (Fin m) ℝ) (j i : Fin m) :
    condRowPlan P j i = P j i / ∑ k, P j k :=
  (rfl)

/-- Global Bregman–plan-KL identity: for every $q \in \Delta_m$ and
$r \in \Delta_m^\circ$, $B_{F_{\gamma, p}}(q, r) = \gamma \mathrm{KL}(\Pi_\gamma^{q, p} \Vert
\Pi_\gamma^{r, p})$. -/
theorem bregmanRemainder_eotValue_eq_planKL {q r p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hr : r ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    bregmanRemainder (fun x ↦ eotValue C γ x p) (semiDualPotential C γ r p) q r =
      γ * planKL (optimalPlan C γ q p) (optimalPlan C γ r p) := by
  have hp' := interiorSimplex_subset_simplex m hp
  set P := optimalPlan C γ q p
  set Pr := optimalPlan C γ r p
  set u := semiDualPotential C γ r p
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq hp' C γ)
  obtain ⟨hPr_row, hPc_col⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  change ∀ j, ∑ i, P j i = q j at hPr_row
  change ∀ i, ∑ j, P j i = p i at hPc_col
  have hPr_pos : ∀ j i, 0 < Pr j i := optimalPlan_pos hr hp C hγ
  have hPr_soft (j i : Fin m) : Pr j i = p i * condSoftmax C γ u j i :=
    optimalPlan_eq_mul_condSoftmax hr hp C hγ j i
  have hcell (j i : Fin m) :
      γ * (P j i * Real.log (P j i / Pr j i)) =
        (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) +
          γ * P j i - P j i * (γ * Real.log (p i)) - P j i * u j +
          P j i * (γ * Real.log (∑ k, Real.exp ((u k - C k i) / γ))) := by
    rcases eq_or_lt_of_le (hP0 j i) with h0 | hpos
    · change 0 = P j i at h0
      simp [← h0]
    · have hPr_ji : 0 < Pr j i := hPr_pos j i
      rw [Real.log_div hpos.ne' hPr_ji.ne', hPr_soft j i]
      simp only [condSoftmax_def]
      obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
      have hden : 0 < ∑ k, Real.exp ((u k - C k i) / γ) :=
        Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨j, Finset.mem_univ j⟩
      rw [Real.log_mul (hp0 i).ne' (div_pos (Real.exp_pos _) hden).ne',
        Real.log_div (Real.exp_pos _).ne' hden.ne', Real.log_exp]
      field_simp [hγ.ne']
      ring
  have hsumP : ∑ j, ∑ i, P j i = 1 := by
    simp_rw [hPr_row]
    exact (mem_simplex_iff.1 hq).2
  have hsum_ent : ∑ j, ∑ i, (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) =
      eotValue C γ q p := by
    rw [← eotObjective_def]
    exact (eotValue_eq_eotObjective_optimalPlan hq hp' C γ).symm
  have hsum_plogp : ∑ j, ∑ i, P j i * (γ * Real.log (p i)) = γ * ∑ i, p i * Real.log (p i) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hPc_col i]
    ring
  have hsum_u : ∑ j, ∑ i, P j i * u j = vecDot u q := by
    rw [vecDot_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, hPr_row j]
    ring
  have hsum_A : ∑ j, ∑ i, P j i * (γ * Real.log (∑ k, Real.exp ((u k - C k i) / γ))) =
      logPartitionA C γ p u := by
    rw [Finset.sum_comm, logPartitionA_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_mul, hPc_col i]
    ring
  have hsum_all :
      γ * ∑ j, ∑ i, P j i * Real.log (P j i / Pr j i) =
        eotValue C γ q p + γ - γ * ∑ i, p i * Real.log (p i) -
          vecDot u q + logPartitionA C γ p u := by
    simp_rw [Finset.mul_sum, hcell]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hsumP, hsum_plogp, hsum_u, hsum_A]
    have hsum_ent' :
        (∑ j, ∑ i, C j i * P j i) + γ * (∑ j, ∑ i, P j i * Real.log (P j i) - ∑ j, ∑ i, P j i) =
          eotValue C γ q p := by
      rw [← hsum_ent]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [← hsum_ent', hsumP]
    ring
  rw [planKL_eq_sum, hsum_all, bregmanRemainder_def,
    eotValue_eq_semiDualPotential hr hp C hγ, vecDot_sub_right]
  ring

/-- Exact plan-KL identity (`thm:plan-kl`):
$D_\gamma^{\mathrm{TC}}(q \Vert p) = \gamma \mathrm{KL}(\Pi_\gamma^{q, p} \Vert \Pi_\gamma^{p, p})$
for every $q \in \Delta_m$. -/
theorem tcDivergence_eq_planKL {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    tcDivergence C γ (semiDualPotential C γ p p) q p =
      γ * planKL (optimalPlan C γ q p) (optimalPlan C γ p p) := by
  rw [tcDivergence_def, ← bregmanRemainder_def (fun x ↦ eotValue C γ x p)]
  exact bregmanRemainder_eotValue_eq_planKL hq hp hp C hγ

/-- KL chain-rule decomposition (`thm:plan-kl`):
$D_\gamma^{\mathrm{TC}}(q \Vert p) = \gamma \mathrm{KL}(q \Vert p) + \gamma \sum_{j : q_j > 0}
q_j \mathrm{KL}(\Pi_\gamma^{q, p}(\cdot \mid j) \Vert \Pi_\gamma^{p, p}(\cdot \mid j))$. -/
theorem planKL_eq_marginalKL_add_condRowKL {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    tcDivergence C γ (semiDualPotential C γ p p) q p =
      γ * marginalKL q p +
        γ * ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < q j),
          q j * InformationTheory.discreteKLDiv
            (condRowPlan (optimalPlan C γ q p) j)
            (condRowPlan (optimalPlan C γ p p) j) := by
  obtain ⟨hq0, _⟩ := mem_simplex_iff.1 hq
  obtain ⟨hp0, _⟩ := mem_interiorSimplex_iff.1 hp
  have hp' := interiorSimplex_subset_simplex m hp
  set P := optimalPlan C γ q p
  set Pp := optimalPlan C γ p p
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq hp' C γ)
  obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  change ∀ j, ∑ i, P j i = q j at hPr
  obtain ⟨_, hPpm⟩ := Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hp' hp' C γ)
  obtain ⟨hPpr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPpm
  change ∀ j, ∑ i, Pp j i = p j at hPpr
  have hPp_pos : ∀ j i, 0 < Pp j i := optimalPlan_pos hp hp C hγ
  have hrow_eq (j : Fin m) :
      (∑ i, P j i * Real.log (P j i / Pp j i)) =
        q j * Real.log (q j / p j) +
          if 0 < q j then q j * InformationTheory.discreteKLDiv
            (condRowPlan P j) (condRowPlan Pp j) else 0 := by
    rcases eq_or_lt_of_le (hq0 j) with hqj0 | hqj
    · have hPji0 (i : Fin m) : P j i = 0 := by
        have hsum0 : ∑ i, P j i = 0 := hPr j ▸ hqj0.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hP0 j k).1 hsum0 i (Finset.mem_univ i)
      simp [← hqj0, hPji0]
    · rw [ite_eq_left hqj, InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum]
      have hterm (i : Fin m) :
          P j i * Real.log (P j i / Pp j i) =
            P j i * Real.log (q j / p j) +
              q j * (condRowPlan P j i * Real.log (condRowPlan P j i / condRowPlan Pp j i)) := by
        rcases eq_or_lt_of_le (hP0 j i) with h0 | hpos
        · change 0 = P j i at h0
          simp [condRowPlan_apply, ← h0]
        · change 0 < P j i at hpos
          have hpj : 0 < p j := hp0 j
          have hPpj : 0 < Pp j i := hPp_pos j i
          rw [condRowPlan_apply, condRowPlan_apply, hPr j, hPpr j]
          have hdiv_eq : P j i / Pp j i = (q j / p j) * ((P j i / q j) / (Pp j i / p j)) := by
            field_simp [hqj.ne', hpj.ne', hPpj.ne']
          rw [hdiv_eq, Real.log_mul (div_pos hqj hpj).ne'
            (div_pos (div_pos hpos hqj) (div_pos hPpj hpj)).ne', mul_add]
          congr 1
          field_simp [hqj.ne']
      simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hPr j]
  rw [tcDivergence_eq_planKL hq hp C hγ]
  change γ * planKL P Pp =
    γ * marginalKL q p +
      γ * ∑ j ∈ Finset.univ.filter (fun j ↦ 0 < q j),
        q j * InformationTheory.discreteKLDiv (condRowPlan P j) (condRowPlan Pp j)
  rw [planKL_eq_sum, marginalKL_eq_sum]
  simp only [hrow_eq, Finset.sum_add_distrib]
  rw [← Finset.sum_filter, mul_add]

/-- Data processing inequality for KL under row marginalization. -/
theorem marginalKL_le_planKL {q r p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hr : r ∈ interiorSimplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    marginalKL q r ≤ planKL (optimalPlan C γ q p) (optimalPlan C γ r p) := by
  obtain ⟨hq0, _⟩ := mem_simplex_iff.1 hq
  obtain ⟨hr0, _⟩ := mem_interiorSimplex_iff.1 hr
  have hp' := interiorSimplex_subset_simplex m hp
  set P := optimalPlan C γ q p
  set Pr := optimalPlan C γ r p
  obtain ⟨hP0, hPm⟩ := Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq hp' C γ)
  obtain ⟨hP_row, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
  change ∀ j, ∑ i, P j i = q j at hP_row
  obtain ⟨_, hPrm⟩ := Matrix.mem_transportPolytope.1
    (optimalPlan_mem_transportPolytope (interiorSimplex_subset_simplex m hr) hp' C γ)
  obtain ⟨hPr_row, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPrm
  change ∀ j, ∑ i, Pr j i = r j at hPr_row
  have hPr_pos : ∀ j i, 0 < Pr j i := optimalPlan_pos hr hp C hγ
  have hrow_le (j : Fin m) :
      q j * Real.log (q j / r j) ≤ ∑ i, P j i * Real.log (P j i / Pr j i) := by
    rcases eq_or_lt_of_le (hq0 j) with hqj0 | hqj
    · have hPji0 (i : Fin m) : P j i = 0 := by
        have hsum0 : ∑ i, P j i = 0 := hP_row j ▸ hqj0.symm
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hP0 j k).1 hsum0 i (Finset.mem_univ i)
      simp [← hqj0, hPji0]
    · have hnonneg : 0 ≤ InformationTheory.discreteKLDiv
          (condRowPlan P j) (condRowPlan Pr j) := by
        refine InformationTheory.discreteKLDiv_nonneg ?_ ?_ ?_ ?_ ?_
        · intro i
          rw [condRowPlan_apply, hP_row j]
          exact div_nonneg (hP0 j i) hqj.le
        · intro i
          rw [condRowPlan_apply, hPr_row j]
          exact div_nonneg (hPr_pos j i).le (hr0 j).le
        · simp only [condRowPlan_apply, ← Finset.sum_div, hP_row j]
          exact div_self hqj.ne'
        · simp only [condRowPlan_apply, ← Finset.sum_div, hPr_row j]
          exact div_self (hr0 j).ne'
        · intro i h0
          rw [condRowPlan_apply, hPr_row j] at h0
          exfalso
          exact (div_pos (hPr_pos j i) (hr0 j)).ne' h0
      have hident :
          (∑ i, P j i * Real.log (P j i / Pr j i)) =
            q j * Real.log (q j / r j) +
              q j * InformationTheory.discreteKLDiv (condRowPlan P j) (condRowPlan Pr j) := by
        rw [InformationTheory.discreteKLDiv_eq_sum, Finset.mul_sum]
        have hterm (i : Fin m) :
            P j i * Real.log (P j i / Pr j i) =
              P j i * Real.log (q j / r j) +
                q j * (condRowPlan P j i * Real.log (condRowPlan P j i / condRowPlan Pr j i)) := by
          rcases eq_or_lt_of_le (hP0 j i) with h0 | hpos
          · change 0 = P j i at h0
            simp [condRowPlan_apply, ← h0]
          · change 0 < P j i at hpos
            have hrj : 0 < r j := hr0 j
            have hPrj : 0 < Pr j i := hPr_pos j i
            rw [condRowPlan_apply, condRowPlan_apply, hP_row j, hPr_row j]
            have hdiv_eq : P j i / Pr j i = (q j / r j) * ((P j i / q j) / (Pr j i / r j)) := by
              field_simp [hqj.ne', hrj.ne', hPrj.ne']
            rw [hdiv_eq, Real.log_mul (div_pos hqj hrj).ne'
              (div_pos (div_pos hpos hqj) (div_pos hPrj hrj)).ne', mul_add]
            congr 1
            field_simp [hqj.ne']
        simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hP_row j]
      linarith [mul_nonneg hqj.le hnonneg]
  rw [marginalKL_eq_sum, planKL_eq_sum]
  exact Finset.sum_le_sum fun j _ ↦ hrow_le j

/-- Pinsker's inequality on the simplex: $\frac{1}{2} \|q - r\|_1^2 \le \mathrm{KL}(q \Vert r)$. -/
theorem half_l1Norm_sq_le_marginalKL {q r : Fin m → ℝ}
    (hq : q ∈ simplex m) (hr : r ∈ interiorSimplex m) :
    2⁻¹ * l1Norm (q - r) ^ 2 ≤ marginalKL q r := by
  obtain ⟨hq0, hq1⟩ := mem_simplex_iff.1 hq
  obtain ⟨hr0, hr1⟩ := mem_interiorSimplex_iff.1 hr
  have hterm (j : Fin m) :
      3 * |q j - r j| ^ 2 ≤ (4 * r j + 2 * q j) * (q j * Real.log (q j / r j) - q j + r j) := by
    have hrj : 0 < r j := hr0 j
    set u := q j / r j
    have hu : 0 ≤ u := div_nonneg (hq0 j) hrj.le
    have hsc := three_sq_le_four_add_two_mul_kl hu
    have hmul := mul_le_mul_of_nonneg_left hsc (sq_nonneg (r j))
    have h1 : r j ^ 2 * (3 * (u - 1) ^ 2) = 3 * |q j - r j| ^ 2 := by
      rw [sq_abs]
      dsimp only [u]
      field_simp [hrj.ne']
    have h2 : r j ^ 2 * ((4 + 2 * u) * (u * Real.log u - u + 1)) =
        (4 * r j + 2 * q j) * (q j * Real.log (q j / r j) - q j + r j) := by
      dsimp only [u]
      field_simp [hrj.ne']
    linarith
  have ha (j : Fin m) : 0 ≤ 4 * r j + 2 * q j := by linarith [hr0 j, hq0 j]
  have hb (j : Fin m) : 0 ≤ q j * Real.log (q j / r j) - q j + r j := by
    rcases eq_or_lt_of_le (hq0 j) with h0 | hpos
    · simp [← h0, (hr0 j).le]
    · have hlog : Real.log (r j / q j) ≤ r j / q j - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hr0 j) hpos)
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hdiv : q j * (r j / q j - 1) = r j - q j := by field_simp [hpos.ne']
      rw [Real.log_div (hr0 j).ne' hpos.ne'] at hmul
      rw [Real.log_div hpos.ne' (hr0 j).ne']
      linarith
  have hcs_raw := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin m))
    (fun j ↦ Real.sqrt (4 * r j + 2 * q j))
    (fun j ↦ Real.sqrt (q j * Real.log (q j / r j) - q j + r j))
  have hlhs : 3 * (∑ j : Fin m, |q j - r j|) ^ 2 ≤
      (∑ j : Fin m, Real.sqrt (4 * r j + 2 * q j) *
        Real.sqrt (q j * Real.log (q j / r j) - q j + r j)) ^ 2 := by
    have hpt (j : Fin m) : Real.sqrt 3 * |q j - r j| ≤
        Real.sqrt (4 * r j + 2 * q j) * Real.sqrt (q j * Real.log (q j / r j) - q j + r j) := by
      have hsq : (Real.sqrt 3 * |q j - r j|) ^ 2 ≤
          (Real.sqrt (4 * r j + 2 * q j) *
            Real.sqrt (q j * Real.log (q j / r j) - q j + r j)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (ha j), Real.sq_sqrt (hb j)]
        exact hterm j
      nlinarith [mul_nonneg (Real.sqrt_nonneg 3) (abs_nonneg (q j - r j)),
        mul_nonneg (Real.sqrt_nonneg (4 * r j + 2 * q j))
          (Real.sqrt_nonneg (q j * Real.log (q j / r j) - q j + r j))]
    have hsum_le : Real.sqrt 3 * (∑ j : Fin m, |q j - r j|) ≤
        ∑ j : Fin m, Real.sqrt (4 * r j + 2 * q j) *
          Real.sqrt (q j * Real.log (q j / r j) - q j + r j) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ hpt j
    have hpow := pow_le_pow_left₀
      (mul_nonneg (Real.sqrt_nonneg 3) (Finset.sum_nonneg fun j _ ↦ abs_nonneg _)) hsum_le 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hpow
    exact hpow
  have hrhs1 : (∑ j : Fin m, Real.sqrt (4 * r j + 2 * q j) ^ 2) =
      ∑ j : Fin m, (4 * r j + 2 * q j) :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (ha j)
  have hrhs2 : (∑ j : Fin m, Real.sqrt (q j * Real.log (q j / r j) - q j + r j) ^ 2) =
      ∑ j : Fin m, (q j * Real.log (q j / r j) - q j + r j) :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hb j)
  have hsum1 : (∑ j : Fin m, (4 * r j + 2 * q j)) = 6 := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hr1, hq1]
    norm_num
  have hsum2 : (∑ j : Fin m, (q j * Real.log (q j / r j) - q j + r j)) = marginalKL q r := by
    rw [marginalKL_eq_sum]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hq1, hr1]
    ring
  rw [hrhs1, hrhs2, hsum1, hsum2] at hcs_raw
  rw [l1Norm_def]
  simp only [Pi.sub_apply]
  linarith [hlhs, hcs_raw]

/-- Nonnegativity of $D_\gamma^{\mathrm{TC}}(q \Vert p)$ (`thm:plan-kl`). -/
theorem tcDivergence_nonneg {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    0 ≤ tcDivergence C γ (semiDualPotential C γ p p) q p := by
  rw [tcDivergence_eq_planKL hq hp C hγ]
  refine mul_nonneg hγ.le (InformationTheory.discreteKLDiv_nonneg ?_ ?_ ?_ ?_ ?_)
  · intro x
    exact (Matrix.mem_transportPolytope.1
      (optimalPlan_mem_transportPolytope hq (interiorSimplex_subset_simplex m hp) C γ)).1 x.1 x.2
  · intro x
    exact (optimalPlan_pos hp hp C hγ x.1 x.2).le
  · rw [Fintype.sum_prod_type]
    obtain ⟨_, hPm⟩ := Matrix.mem_transportPolytope.1
      (optimalPlan_mem_transportPolytope hq (interiorSimplex_subset_simplex m hp) C γ)
    obtain ⟨hPr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPm
    simp_rw [hPr]
    exact (mem_simplex_iff.1 hq).2
  · rw [Fintype.sum_prod_type]
    obtain ⟨_, hPpm⟩ := Matrix.mem_transportPolytope.1
      (optimalPlan_mem_transportPolytope
        (interiorSimplex_subset_simplex m hp) (interiorSimplex_subset_simplex m hp) C γ)
    obtain ⟨hPpr, _⟩ := (Matrix.hasMarginals_def _ _ _).1 hPpm
    simp_rw [hPpr]
    exact (mem_interiorSimplex_iff.1 hp).2
  · intro x h0
    exfalso
    exact (optimalPlan_pos hp hp C hγ x.1 x.2).ne' h0

/-- Exact centering (`thm:plan-kl`): $D_\gamma^{\mathrm{TC}}(q \Vert p) = 0 \iff q = p$. -/
theorem tcDivergence_eq_zero_iff {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    tcDivergence C γ (semiDualPotential C γ p p) q p = 0 ↔ q = p := by
  constructor
  · intro h0
    have h1 := half_l1Norm_sq_le_marginalKL hq hp
    have h2 := marginalKL_le_planKL hq hp hp C hγ
    have h3 := tcDivergence_eq_planKL hq hp C hγ
    have hkl_nonneg : 0 ≤ marginalKL q p :=
      le_trans (by positivity) h1
    have hkl0 : marginalKL q p ≤ 0 := by
      have hmul_nonneg : 0 ≤ γ * marginalKL q p := mul_nonneg hγ.le hkl_nonneg
      have hmul_le : γ * marginalKL q p ≤
          γ * planKL (optimalPlan C γ q p) (optimalPlan C γ p p) :=
        mul_le_mul_of_nonneg_left h2 hγ.le
      have hmul_eq : γ * marginalKL q p = 0 := by linarith
      exact nonpos_of_mul_nonpos_right hmul_eq.le hγ
    have hl1_sq : l1Norm (q - p) ^ 2 ≤ 0 := by linarith
    have hl1_zero : l1Norm (q - p) = 0 := by
      nlinarith [sq_nonneg (l1Norm (q - p))]
    rw [l1Norm_def] at hl1_zero
    have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg ((q - p) j)).1 hl1_zero
    ext j
    exact sub_eq_zero.mp (abs_eq_zero.mp (hall j (Finset.mem_univ j)))
  · rintro rfl
    exact tcDivergence_self C γ (semiDualPotential C γ q q) q

/-- KL and total-variation lower bounds (`thm:plan-kl`):
$D_\gamma^{\mathrm{TC}}(q \Vert p) \ge \gamma \mathrm{KL}(q \Vert p) \ge \frac{\gamma}{2}
\|q - p\|_1^2$. -/
theorem tcDivergence_ge_marginalKL_and_l1 {q p : Fin m → ℝ}
    (hq : q ∈ simplex m) (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    γ * marginalKL q p ≤ tcDivergence C γ (semiDualPotential C γ p p) q p ∧
      2⁻¹ * γ * l1Norm (q - p) ^ 2 ≤ γ * marginalKL q p := by
  refine ⟨?_, ?_⟩
  · rw [tcDivergence_eq_planKL hq hp C hγ]
    exact mul_le_mul_of_nonneg_left (marginalKL_le_planKL hq hp hp C hγ) hγ.le
  · have hpinsk := half_l1Norm_sq_le_marginalKL hq hp
    nlinarith

/-- Convexity of $q \mapsto D_\gamma^{\mathrm{TC}}(q \Vert p)$ on $\Delta_m$ (`thm:plan-kl`). -/
theorem convexOn_tcDivergence {p : Fin m → ℝ} (hp : p ∈ simplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) :
    ConvexOn ℝ (simplex m) (fun q ↦ tcDivergence C γ (semiDualPotential C γ p p) q p) := by
  refine ⟨?_, ?_⟩
  · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    obtain ⟨hq₁0, hq₁1⟩ := mem_simplex_iff.1 hq₁
    obtain ⟨hq₂0, hq₂1⟩ := mem_simplex_iff.1 hq₂
    refine mem_simplex_iff.2 ⟨fun j ↦ ?_, ?_⟩
    · exact add_nonneg (mul_nonneg ha (hq₁0 j)) (mul_nonneg hb (hq₂0 j))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hq₁1, hq₂1]
      linarith
  · intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    set P₁ := optimalPlan C γ q₁ p
    set P₂ := optimalPlan C γ q₂ p
    set P := a • P₁ + b • P₂
    obtain ⟨hP₁0, hP₁m⟩ :=
      Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq₁ hp C γ)
    obtain ⟨hP₂0, hP₂m⟩ :=
      Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq₂ hp C γ)
    obtain ⟨hP₁r, hP₁c⟩ := (Matrix.hasMarginals_def _ _ _).1 hP₁m
    obtain ⟨hP₂r, hP₂c⟩ := (Matrix.hasMarginals_def _ _ _).1 hP₂m
    change ∀ j, ∑ i, P₁ j i = q₁ j at hP₁r
    change ∀ i, ∑ j, P₁ j i = p i at hP₁c
    change ∀ j, ∑ i, P₂ j i = q₂ j at hP₂r
    change ∀ i, ∑ j, P₂ j i = p i at hP₂c
    have hP_mem : P ∈ Matrix.transportPolytope (a • q₁ + b • q₂) p := by
      refine Matrix.mem_transportPolytope.2 ⟨fun j i ↦ ?_,
        (Matrix.hasMarginals_def _ _ _).2 ⟨fun j ↦ ?_, fun i ↦ ?_⟩⟩
      · exact add_nonneg (mul_nonneg ha (hP₁0 j i)) (mul_nonneg hb (hP₂0 j i))
      · simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP₁r j, hP₂r j, Pi.add_apply, Pi.smul_apply]
      · simp only [P, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hP₁c i, hP₂c i]
        calc a * p i + b * p i = (a + b) * p i := by ring
          _ = p i := by rw [hab, one_mul]
    have hq_comb : a • q₁ + b • q₂ ∈ simplex m := by
      obtain ⟨hq₁0, hq₁1⟩ := mem_simplex_iff.1 hq₁
      obtain ⟨hq₂0, hq₂1⟩ := mem_simplex_iff.1 hq₂
      refine mem_simplex_iff.2 ⟨fun j ↦ add_nonneg (mul_nonneg ha (hq₁0 j))
        (mul_nonneg hb (hq₂0 j)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hq₁1, hq₂1]
      linarith
    have hobj_conv :
        eotObjective C γ P ≤ a * eotObjective C γ P₁ + b * eotObjective C γ P₂ := by
      rw [eotObjective_def, eotObjective_def, eotObjective_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hx₁ : 0 ≤ P₁ j i := hP₁0 j i
      have hx₂ : 0 ≤ P₂ j i := hP₂0 j i
      have hconv_negMulLog :
          a * Real.negMulLog (P₁ j i) + b * Real.negMulLog (P₂ j i) ≤
            Real.negMulLog (a * P₁ j i + b * P₂ j i) :=
        Real.concaveOn_negMulLog.2 hx₁ hx₂ ha hb hab
      simp only [Real.negMulLog_def] at hconv_negMulLog
      have hP_ji : P j i = a * P₁ j i + b * P₂ j i := rfl
      rw [hP_ji]
      nlinarith
    have hT_le : eotValue C γ (a • q₁ + b • q₂) p ≤
        a * eotValue C γ q₁ p + b * eotValue C γ q₂ p := by
      have h1 := optimalPlan_isMinOn hq_comb hp C γ hP_mem
      rw [← eotValue_eq_eotObjective_optimalPlan hq_comb hp C γ] at h1
      rw [eotValue_eq_eotObjective_optimalPlan hq₁ hp C γ,
        eotValue_eq_eotObjective_optimalPlan hq₂ hp C γ]
      exact h1.trans hobj_conv
    simp only [tcDivergence_def, smul_eq_mul]
    have hlin_vec : vecDot (semiDualPotential C γ p p) ((a • q₁ + b • q₂) - p) =
        a * vecDot (semiDualPotential C γ p p) (q₁ - p) +
          b * vecDot (semiDualPotential C γ p p) (q₂ - p) := by
      simp only [vecDot_def, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      calc semiDualPotential C γ p p j * (a * q₁ j + b * q₂ j - p j)
        _ = semiDualPotential C γ p p j * (a * q₁ j + b * q₂ j - (a + b) * p j) := by
            rw [hab, one_mul]
        _ = a * (semiDualPotential C γ p p j * (q₁ j - p j)) +
              b * (semiDualPotential C γ p p j * (q₂ j - p j)) := by ring
    have hT_pp : a * eotValue C γ p p + b * eotValue C γ p p = eotValue C γ p p := by
      calc a * eotValue C γ p p + b * eotValue C γ p p
        _ = (a + b) * eotValue C γ p p := by ring
        _ = eotValue C γ p p := by rw [hab, one_mul]
    linarith

/-- Zero-budget ambiguity set collapses to `{p}`, and every $\rho$-set lies inside the marginal KL
ball of radius $\rho / \gamma$ (`thm:plan-kl`). -/
theorem tcAmbiguitySet_zero_and_subset_klBall {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ)
    {ρ : ℝ} :
    tcAmbiguitySet C γ (semiDualPotential C γ p p) p 0 = {p} ∧
      tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ ⊆
        {q ∈ simplex m | marginalKL q p ≤ ρ / γ} := by
  have hp' := interiorSimplex_subset_simplex m hp
  refine ⟨?_, ?_⟩
  · ext q
    simp only [mem_tcAmbiguitySet_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hq, hle⟩
      have hge := tcDivergence_nonneg hq hp C hγ
      exact (tcDivergence_eq_zero_iff hq hp C hγ).1 (le_antisymm hle hge)
    · rintro rfl
      refine ⟨hp', ?_⟩
      rw [(tcDivergence_eq_zero_iff hp' hp C hγ).2 rfl]
  · intro q hq_mem
    obtain ⟨hq, hle⟩ := mem_tcAmbiguitySet_iff.1 hq_mem
    refine ⟨hq, ?_⟩
    have hkl := (tcDivergence_ge_marginalKL_and_l1 hq hp C hγ).1
    exact (le_div_iff₀' hγ).mpr (hkl.trans hle)

private lemma continuous_finset_sum' {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun a ↦ ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Nonemptiness, compactness, and convexity of the ambiguity set
$\mathcal{U}_{\rho, \gamma}^{\mathrm{TC}}(p)$ for $\rho \ge 0$ (`thm:plan-kl`,
`main.tex:169`). -/
theorem tcAmbiguitySet_nonempty_compact_convex {p : Fin m → ℝ}
    (hp : p ∈ interiorSimplex m) (C : Matrix (Fin m) (Fin m) ℝ) {γ ρ : ℝ}
    (hγ : 0 < γ) (hρ : 0 ≤ ρ) :
    (tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ).Nonempty ∧
      IsCompact (tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ) ∧
      Convex ℝ (tcAmbiguitySet C γ (semiDualPotential C γ p p) p ρ) := by
  have hp' := interiorSimplex_subset_simplex m hp
  set ν := semiDualPotential C γ p p
  have hconv : Convex ℝ (tcAmbiguitySet C γ ν p ρ) := by
    have hset : tcAmbiguitySet C γ ν p ρ =
        {x | x ∈ simplex m ∧ tcDivergence C γ ν x p ≤ ρ} := by
      ext x
      simp [mem_tcAmbiguitySet_iff]
    rw [hset]
    exact (convexOn_tcDivergence hp' C hγ).convex_le ρ
  refine ⟨⟨p, mem_tcAmbiguitySet_iff.2 ⟨hp', by rw [tcDivergence_self]; exact hρ⟩⟩, ?_, hconv⟩
  let rowSum : Matrix (Fin m) (Fin m) ℝ → (Fin m → ℝ) := fun P j ↦ ∑ i, P j i
  let S : Set (Matrix (Fin m) (Fin m) ℝ) :=
    {P | (∀ j i, 0 ≤ P j i) ∧ (∀ i, ∑ j, P j i = p i) ∧
      eotObjective C γ P - eotValue C γ p p - vecDot ν (rowSum P - p) ≤ ρ}
  have hrow_cont : Continuous rowSum :=
    continuous_pi fun j ↦ continuous_finset_sum' Finset.univ fun i _ ↦
      (continuous_apply i).comp (continuous_apply j)
  have heot_cont : Continuous (eotObjective C γ) := by
    rw [show eotObjective C γ = fun P : Matrix (Fin m) (Fin m) ℝ ↦
        ∑ j, ∑ i, (C j i * P j i + γ * (P j i * Real.log (P j i) - P j i)) from
      funext (eotObjective_def C γ)]
    refine continuous_finset_sum' Finset.univ fun j _ ↦
      continuous_finset_sum' Finset.univ fun i _ ↦ ?_
    have hentry : Continuous fun P : Matrix (Fin m) (Fin m) ℝ ↦ P j i :=
      (continuous_apply i).comp (continuous_apply j)
    exact (continuous_const.mul hentry).add
      (continuous_const.mul ((Real.continuous_mul_log.comp hentry).sub hentry))
  have hdot_cont : Continuous (fun P : Matrix (Fin m) (Fin m) ℝ ↦
      eotObjective C γ P - eotValue C γ p p - vecDot ν (rowSum P - p)) := by
    refine (heot_cont.sub continuous_const).sub ?_
    simp only [vecDot_def, Pi.sub_apply]
    exact continuous_finset_sum' Finset.univ fun j _ ↦
      continuous_const.mul (((continuous_apply j).comp hrow_cont).sub continuous_const)
  have hS_compact : IsCompact S := by
    have hclosed : IsClosed S := by
      have h1 : IsClosed {P : Matrix (Fin m) (Fin m) ℝ | ∀ j i, 0 ≤ P j i} := by
        rw [show {P : Matrix (Fin m) (Fin m) ℝ | ∀ j i, 0 ≤ P j i} =
            ⋂ j : Fin m, ⋂ i : Fin m, {P : Matrix (Fin m) (Fin m) ℝ | 0 ≤ P j i} by
          ext P; simp]
        exact isClosed_iInter fun j ↦ isClosed_iInter fun i ↦
          isClosed_le continuous_const ((continuous_apply i).comp (continuous_apply j))
      have h2 : IsClosed {P : Matrix (Fin m) (Fin m) ℝ | ∀ i, ∑ j, P j i = p i} := by
        rw [show {P : Matrix (Fin m) (Fin m) ℝ | ∀ i, ∑ j, P j i = p i} =
            ⋂ i : Fin m, {P : Matrix (Fin m) (Fin m) ℝ | ∑ j, P j i = p i} by
          ext P; simp]
        exact isClosed_iInter fun i ↦ isClosed_eq
          (continuous_finset_sum' Finset.univ fun j _ ↦
            (continuous_apply i).comp (continuous_apply j))
          continuous_const
      have hS_eq : S =
          ({P : Matrix (Fin m) (Fin m) ℝ | ∀ j i, 0 ≤ P j i} ∩
            {P : Matrix (Fin m) (Fin m) ℝ | ∀ i, ∑ j, P j i = p i}) ∩
          {P : Matrix (Fin m) (Fin m) ℝ |
            eotObjective C γ P - eotValue C γ p p - vecDot ν (rowSum P - p) ≤ ρ} := by
        ext P
        simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
      rw [hS_eq]
      exact (h1.inter h2).inter (isClosed_le hdot_cont continuous_const)
    have hbox : IsCompact (Set.pi Set.univ fun _ : Fin m ↦
        Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hsub : S ⊆ Set.pi Set.univ fun _ : Fin m ↦
        Set.pi Set.univ fun _ : Fin m ↦ Set.Icc (0 : ℝ) 1 := by
      rintro P ⟨hP0, hPc, _⟩ j _ i _
      refine ⟨hP0 j i, ?_⟩
      have hle1 : P j i ≤ ∑ j', P j' i :=
        Finset.single_le_sum (fun j' _ ↦ hP0 j' i) (Finset.mem_univ j)
      have hle2 : p i ≤ ∑ i', p i' :=
        Finset.single_le_sum (fun i' _ ↦ (mem_simplex_iff.1 hp').1 i') (Finset.mem_univ i)
      linarith [hle1, hle2, hPc i, (mem_simplex_iff.1 hp').2]
    exact hbox.of_isClosed_subset hclosed hsub
  have himage : tcAmbiguitySet C γ ν p ρ = rowSum '' S := by
    ext q
    simp only [mem_tcAmbiguitySet_iff, Set.mem_image, S]
    constructor
    · rintro ⟨hq, hD⟩
      refine ⟨optimalPlan C γ q p, ⟨?_, ?_, ?_⟩, ?_⟩
      · exact (Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq hp' C γ)).1
      · intro i
        exact ((Matrix.hasMarginals_def _ _ _).1
          (Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq hp' C γ)).2).2 i
      · have hrow_eq : rowSum (optimalPlan C γ q p) = q := funext fun j ↦
          ((Matrix.hasMarginals_def _ _ _).1
            (Matrix.mem_transportPolytope.1
              (optimalPlan_mem_transportPolytope hq hp' C γ)).2).1 j
        rw [hrow_eq, ← eotValue_eq_eotObjective_optimalPlan hq hp' C γ]
        simpa [tcDivergence_def] using hD
      · exact funext fun j ↦ ((Matrix.hasMarginals_def _ _ _).1
          (Matrix.mem_transportPolytope.1 (optimalPlan_mem_transportPolytope hq hp' C γ)).2).1 j
    · rintro ⟨P, ⟨hP0, hPc, hbud⟩, rfl⟩
      have hq_simp : rowSum P ∈ simplex m := by
        refine mem_simplex_iff.2 ⟨fun j ↦ Finset.sum_nonneg fun i _ ↦ hP0 j i, ?_⟩
        simp only [rowSum]
        rw [Finset.sum_comm (f := fun j i ↦ P j i)]
        simp_rw [hPc]
        exact (mem_simplex_iff.1 hp').2
      have hP_mem : P ∈ Matrix.transportPolytope (rowSum P) p :=
        Matrix.mem_transportPolytope.2
          ⟨hP0, (Matrix.hasMarginals_def _ _ _).2 ⟨fun _ ↦ rfl, hPc⟩⟩
      have hT_le : eotValue C γ (rowSum P) p ≤ eotObjective C γ P := by
        rw [eotValue_eq_eotObjective_optimalPlan hq_simp hp' C γ]
        exact optimalPlan_isMinOn hq_simp hp' C γ hP_mem
      refine ⟨hq_simp, ?_⟩
      rw [tcDivergence_def]
      linarith
  rw [himage]
  exact hS_compact.image hrow_cont

end PlanKLGeometry

section CanonicalCentering

variable {m : ℕ}

/-- Affine-recentered divergence
$D_a(q, p) = T_\gamma(q, p) - T_\gamma(p, p) - a^{\mathsf T}(q - p)$ from `prop:canonical`. -/
noncomputable def affineCorrectedDiv (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p a q : Fin m → ℝ) : ℝ :=
  eotValue C γ q p - eotValue C γ p p - vecDot a (q - p)

lemma affineCorrectedDiv_def (C : Matrix (Fin m) (Fin m) ℝ) (γ : ℝ)
    (p a q : Fin m → ℝ) :
    affineCorrectedDiv C γ p a q = eotValue C γ q p - eotValue C γ p p - vecDot a (q - p) :=
  (rfl)

/-- Proposition `prop:canonical` (Canonical affine correction): $p$ minimizes $D_a(\cdot, p)$ on
$\Delta_m$ if and only if $a - \nu_{\gamma, p} \in \mathrm{span}\{\mathbf{1}\}$, and whenever this
holds $D_a(\cdot, p) = D_\gamma^{\mathrm{TC}}(\cdot \Vert p)$ and $p$ is the unique minimizer. -/
theorem prop_canonical {p : Fin m → ℝ} (hp : p ∈ interiorSimplex m)
    (C : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) (a : Fin m → ℝ) :
    ((∀ q ∈ simplex m, affineCorrectedDiv C γ p a p ≤ affineCorrectedDiv C γ p a q) ↔
      ∃ c : ℝ, ∀ j, a j - semiDualPotential C γ p p j = c) ∧
    ((∃ c : ℝ, ∀ j, a j - semiDualPotential C γ p p j = c) →
      (∀ q ∈ simplex m,
        affineCorrectedDiv C γ p a q = tcDivergence C γ (semiDualPotential C γ p p) q p) ∧
      (∀ q ∈ simplex m, q ≠ p →
        affineCorrectedDiv C γ p a p < affineCorrectedDiv C γ p a q)) := by
  have : NeZero m := neZero_of_mem_simplex (interiorSimplex_subset_simplex m hp)
  obtain ⟨hp0, hp1⟩ := mem_interiorSimplex_iff.1 hp
  have hp' := interiorSimplex_subset_simplex m hp
  have hshift :
      (∃ c : ℝ, ∀ j, a j - semiDualPotential C γ p p j = c) →
        (∀ q ∈ simplex m,
          affineCorrectedDiv C γ p a q = tcDivergence C γ (semiDualPotential C γ p p) q p) ∧
        (∀ q ∈ simplex m, q ≠ p →
          affineCorrectedDiv C γ p a p < affineCorrectedDiv C γ p a q) := by
    rintro ⟨c, hc⟩
    have heq (q : Fin m → ℝ) (hq : q ∈ simplex m) :
        affineCorrectedDiv C γ p a q = tcDivergence C γ (semiDualPotential C γ p p) q p := by
      obtain ⟨_, hq1⟩ := mem_simplex_iff.1 hq
      simp only [affineCorrectedDiv_def, tcDivergence_def]
      have hdot : vecDot a (q - p) = vecDot (semiDualPotential C γ p p) (q - p) := by
        have hdiff : vecDot a (q - p) - vecDot (semiDualPotential C γ p p) (q - p) = 0 := by
          simp only [vecDot_def, Pi.sub_apply]
          have hterm (j : Fin m) :
              a j * (q j - p j) - semiDualPotential C γ p p j * (q j - p j) =
                c * (q j - p j) := by
            have : a j = semiDualPotential C γ p p j + c := by linarith [hc j]
            rw [this]
            ring
          simp_rw [← Finset.sum_sub_distrib, hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
            hq1, hp1, sub_self, mul_zero]
        linarith
      rw [hdot]
    refine ⟨heq, fun q hq hne ↦ ?_⟩
    rw [heq p hp', heq q hq, (tcDivergence_eq_zero_iff hp' hp C hγ).2 rfl]
    have hnonneg := tcDivergence_nonneg hq hp C hγ
    refine lt_of_le_of_ne hnonneg ?_
    intro h0
    exact hne ((tcDivergence_eq_zero_iff hq hp C hγ).1 h0.symm)
  refine ⟨⟨fun hmin ↦ ?_, fun hgauge q hq ↦ ?_⟩, hshift⟩
  · set u := semiDualPotential C γ p p
    have hderiv_eot := hasFDerivWithinAt_eotValue hp hp C hγ
    have hderiv_lin :
        HasFDerivWithinAt (fun q : Fin m → ℝ ↦ eotValue C γ p p + vecDot a (q - p))
          (∑ j, a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
          {q : Fin m → ℝ | ∑ j, q j = 1} p := by
      have h1 : HasFDerivAt (fun q : Fin m → ℝ ↦ eotValue C γ p p + vecDot a (q - p))
          (∑ j, a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) p := by
        have hsum : HasFDerivAt (fun q : Fin m → ℝ ↦ ∑ j, a j * (q j - p j))
            (∑ j, a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) p := by
          refine HasFDerivAt.fun_sum fun j _ ↦ ?_
          exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ)
            j).hasFDerivAt.sub_const (p j)).const_mul (a j)
        exact (hsum.const_add (eotValue C γ p p)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun q ↦ by simp [vecDot_def, Pi.sub_apply])
      exact h1.hasFDerivWithinAt
    have hderiv_D := hderiv_eot.sub hderiv_lin
    have hdir (v : Fin m → ℝ) (hv : ∑ j, v j = 0) :
        vecDot (u - a) v = 0 := by
      have hex_pos : ∃ δ > 0, ∀ t : ℝ, |t| ≤ δ → ∀ j, 0 ≤ p j + t * v j := by
        let M : ℝ := 1 + ∑ j, |v j|
        have hM : 0 < M := by
          have : 0 ≤ ∑ j, |v j| := Finset.sum_nonneg fun j _ ↦ abs_nonneg _
          linarith
        let pmin : ℝ := Finset.univ.inf' Finset.univ_nonempty p
        have hpmin : 0 < pmin := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun j _ ↦ hp0 j
        refine ⟨pmin / M, div_pos hpmin hM, fun t ht j ↦ ?_⟩
        have hvj : |v j| ≤ M := by
          have hle : |v j| ≤ ∑ k : Fin m, |v k| :=
            Finset.single_le_sum (fun k _ ↦ abs_nonneg (v k)) (Finset.mem_univ j)
          linarith
        have htv : |t * v j| ≤ pmin := by
          rw [abs_mul]
          calc |t| * |v j| ≤ (pmin / M) * M :=
                mul_le_mul ht hvj (abs_nonneg _) (div_pos hpmin hM).le
            _ = pmin := div_mul_cancel₀ pmin hM.ne'
        have hpj_ge : pmin ≤ p j := Finset.inf'_le p (Finset.mem_univ j)
        linarith [(abs_le.mp htv).1]
      obtain ⟨δ, hδ, hδ_prop⟩ := hex_pos
      have hline_hasDeriv :
          HasDerivAt (fun t : ℝ ↦ affineCorrectedDiv C γ p a (p + t • v)) (vecDot (u - a) v) 0 := by
        have hline : HasDerivAt (fun t : ℝ ↦ p + t • v) v 0 := by
          have h := (hasDerivAt_const (0 : ℝ) p).add ((hasDerivAt_id (0 : ℝ)).smul_const v)
          exact h.congr_deriv (by simp)
        have hmaps : Set.MapsTo (fun t : ℝ ↦ p + t • v) Set.univ
            {q : Fin m → ℝ | ∑ j, q j = 1} := by
          intro t _
          rw [Set.mem_ofPred_eq]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hp1, hv, mul_zero, add_zero]
        have hderiv_D0 :
            HasFDerivWithinAt ((fun q ↦ eotValue C γ q p) -
                fun q ↦ eotValue C γ p p + vecDot a (q - p))
              (∑ j, semiDualPotential C γ p p j •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j -
                ∑ j, a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
              {q : Fin m → ℝ | ∑ j, q j = 1} (p + (0 : ℝ) • v) := by
          simpa only [zero_smul, add_zero] using hderiv_D
        have hcomp := hderiv_D0.comp_hasDerivWithinAt (0 : ℝ)
          (hline.hasDerivWithinAt (s := Set.univ)) hmaps
        rw [hasDerivWithinAt_univ] at hcomp
        have hcomp' : HasDerivAt (fun t : ℝ ↦ eotValue C γ (p + t • v) p -
            (eotValue C γ p p + vecDot a (p + t • v - p)))
            ((∑ j, semiDualPotential C γ p p j •
                ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j -
              ∑ j, a j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) v) 0 :=
          hcomp
        refine (hcomp'.congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
        · simp only [affineCorrectedDiv_def]
          ring
        · simp only [sub_apply, sum_apply, smul_apply,
            ContinuousLinearMap.proj_apply, smul_eq_mul, vecDot_def, Pi.sub_apply,
            Finset.sum_sub_distrib, sub_mul]
          rfl
      have h0_min : IsLocalMin (fun t : ℝ ↦ affineCorrectedDiv C γ p a (p + t • v)) 0 := by
        refine Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) hδ) fun t ht ↦ ?_
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        have ht_mem : p + t • v ∈ simplex m := by
          refine mem_simplex_iff.2 ⟨fun j ↦ hδ_prop t ht.le j, ?_⟩
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hp1, hv, mul_zero, add_zero]
        simpa using hmin (p + t • v) ht_mem
      exact h0_min.hasDerivAt_eq_zero hline_hasDeriv
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    set cbar : ℝ := (∑ k, (u k - a k)) / (m : ℝ)
    set v : Fin m → ℝ := fun j ↦ (u j - a j) - cbar
    have hv_sum : ∑ j, v j = 0 := by
      simp only [v, cbar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hm_ne]
      ring
    have hv_norm : vecDot (u - a) v = ∑ j, v j ^ 2 := by
      simp only [vecDot_def, Pi.sub_apply]
      have h1 : ∑ j, cbar * v j = 0 := by rw [← Finset.mul_sum, hv_sum, mul_zero]
      have h2 : ∑ j, (u j - a j) * v j = ∑ j, (v j + cbar) * v j :=
        Finset.sum_congr rfl fun j _ ↦ by simp only [v]; ring
      rw [h2]
      simp_rw [add_mul, Finset.sum_add_distrib, sq]
      linarith
    have hsq0 : ∑ j, v j ^ 2 = 0 := by linarith [hdir v hv_sum]
    have hv0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (v j)).1 hsq0
    refine ⟨-cbar, fun j ↦ ?_⟩
    have hj0 : v j = 0 := sq_eq_zero_iff.mp (hv0 j (Finset.mem_univ j))
    dsimp only [v] at hj0
    linarith
  · obtain ⟨heq, _⟩ := hshift hgauge
    rw [heq p hp', heq q hq, (tcDivergence_eq_zero_iff hp' hp C hγ).2 rfl]
    exact tcDivergence_nonneg hq hp C hγ

end CanonicalCentering

end Papers.arxiv_2610_30144

end
