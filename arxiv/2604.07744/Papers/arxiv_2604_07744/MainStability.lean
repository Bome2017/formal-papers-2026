module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Romano Li, Jianfei Cao, "The
   Condition-Number Principle for Prototype Clustering", arXiv:2604.07744 (v1),
   https://arxiv.org/abs/2604.07744v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_07744.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Main Stability Inequality, Condition-Number Bounds, and Diagnostics

Core deterministic stability inequalities and operational diagnostic certificates from Li and Cao
(`arXiv:2604.07744v1`, Sections 3.2–3.3 and Section 6), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_07744.pointwise_cost_misclassification`: pointwise loss penalty incurred by
  a single misclassified observation under prototype displacement $\eta < \gamma$.
- `Papers.arxiv_2604_07744.aggregate_excess_loss_perm`,
  `Papers.arxiv_2604_07744.aggregate_excess_loss`: aggregate excess-loss lower bounds in terms
  of the misclassification rate and prototype displacement.
- `Papers.arxiv_2604_07744.global_stability_mul`,
  `Papers.arxiv_2604_07744.global_stability_delta`,
  `Papers.arxiv_2604_07744.global_stability`: division-free, sharp $\delta$-only, and benchmark
  approximation forms of the global stability inequality.
- `Papers.arxiv_2604_07744.condNumber_stability`,
  `Papers.arxiv_2604_07744.condNumber_stability_zero_disp`: condition-number stability bound and
  its exact zero-displacement specialization.
- `Papers.arxiv_2604_07744.empMargin`, `Papers.arxiv_2604_07744.guardedCondNumber`,
  `Papers.arxiv_2604_07744.optGapProxy`, `Papers.arxiv_2604_07744.stabilityCert`: data-driven
  empirical diagnostic proxies and conservative guarded stability certificates.
- `Papers.arxiv_2604_07744.downstream_functional_stability`,
  `Papers.arxiv_2604_07744.balanceCoeff_lipschitz_hammingDist`: stability of Hamming-Lipschitz
  downstream partition functionals, instantiated concretely on the balance coefficient $c_b$.
- `Papers.arxiv_2604_07744.exists_nondegenerate_global_stability`: non-degenerate Euclidean
  witness in $\mathbb{R}^2$ ($n = 4$, $k = 2$) jointly satisfying all main stability hypotheses.

## Source correspondence (`arXiv:2604.07744v1`)

- `\label{lem:pointwise_cost}`, `\label{eq:pointwise-cost}` (`03-mainresult.tex:65-85`):
  `pointwise_cost_misclassification`.
- `\label{lem:aggregate_gap}`, `\label{eq:aggregate-gap}` (`03-mainresult.tex:87-101`):
  `aggregate_excess_loss_perm`, `aggregate_excess_loss`.
- `\label{thm:main_stability}`, `\label{eq:main_bound}` (`03-mainresult.tex:103-128`):
  `global_stability_mul`, `global_stability_delta`, `global_stability`.
- `\label{cor:kappa_bound}`, `\label{eq:kappa-cor}` (`03-mainresult.tex:143-152`):
  `condNumber_stability`, `condNumber_stability_zero_disp`.
- `\label{subsec:6.4}` (`sec6_diagnostics.tex:14-38`):
  `empMargin`, `guardedCondNumber`, `optGapProxy`, `stabilityCert`,
  `guardedCondNumber_ge_condNumber`, `optGapProxy_nonneg`.
- `\label{subsec:6.5}` (`sec6_diagnostics.tex:44-52`):
  `downstream_functional_stability`, `downstream_functional_condNumber_stability`,
  `balanceCoeff_lipschitz_hammingDist`, `balanceCoeff_stability`.

## Formalization Notes
None in the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2604_07744

open scoped NNReal
open ProbabilityTheory

/-! ### Section 1: Pointwise Misclassification Cost and Aggregate Excess Loss -/

section AggregateLoss

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nontrivial κ] [DecidableEq κ]
  [PseudoMetricSpace X]

/-- Pointwise misclassification loss lower bound: if a point $x_i$ with benchmark label
$j = c^*(i)$ is assigned to a label $l \ne \pi(j)$ under an optimal prototype matching $\pi$
satisfying $\eta < \gamma$, then its loss increases by at least
$\Delta_g(\gamma - \eta; D_{\mathrm{eff}})$. -/
theorem pointwise_cost_misclassification {x : ι → X} {g : ℝ → ℝ} {cStar : ι → κ}
    {θHat θStar : κ → X} (hg : IsAdmissibleLoss g) {π : Equiv.Perm κ}
    (hπ : ∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar)
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    {i : ι} {l : κ} (hne : l ≠ π (cStar i)) :
    uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
        (effRadius x cStar θStar) ≤
      g (dist (x i) (θHat l)) - g (dist (x i) (θStar (cStar i))) := by
  have hne' : π.symm l ≠ cStar i := fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])
  have hmargin : dist (x i) (θStar (cStar i)) + geomMargin x cStar θStar ≤
      dist (x i) (θStar (π.symm l)) :=
    dist_add_geomMargin_le_dist x cStar θStar hne'
  have htri : dist (x i) (θStar (π.symm l)) ≤
      dist (x i) (θHat l) + dist (θHat l) (θStar (π.symm l)) :=
    dist_triangle (x i) (θHat l) (θStar (π.symm l))
  have hdisp : dist (θHat l) (θStar (π.symm l)) ≤ protoDisp θHat θStar := by
    simpa only [Equiv.apply_symm_apply] using hπ (π.symm l)
  have hdist : dist (x i) (θStar (cStar i)) +
      (geomMargin x cStar θStar - protoDisp θHat θStar) ≤ dist (x i) (θHat l) := by
    linarith
  have hmono :
      g (dist (x i) (θStar (cStar i)) + (geomMargin x cStar θStar - protoDisp θHat θStar)) ≤
        g (dist (x i) (θHat l)) :=
    hg.mono (by linarith [dist_nonneg (x := x i) (y := θStar (cStar i)), hη]) hdist
  have hinc :
      uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
          (effRadius x cStar θStar) ≤
        g (dist (x i) (θStar (cStar i)) + (geomMargin x cStar θStar - protoDisp θHat θStar)) -
          g (dist (x i) (θStar (cStar i))) :=
    uniformIncrement_le hg (sub_nonneg.mpr hη.le) dist_nonneg (dist_le_effRadius x cStar θStar i)
  linarith

/-- Permutation-aligned aggregate excess-loss lower bound for any matching $\pi$ attaining
`protoDisp`: the objective excess $\mathcal{L}_n(\hat{\mathcal{C}}, \hat{\theta}) -
\mathcal{L}_n(\mathcal{C}^*, \theta^*)$ is bounded below by the misclassified increment mass minus
the Lipschitz displacement term $n L_g \eta$. -/
theorem aggregate_excess_loss_perm {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {cHat cStar : ι → κ}
    {θHat θStar : κ → X} (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    {π : Equiv.Perm κ} (hπ : ∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar)
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar) :
    (Fintype.card ι : ℝ) * classificationErrorRate Finset.univ cHat (π ∘ cStar) *
        uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
          (effRadius x cStar θStar) -
      (Fintype.card ι : ℝ) * (L_g : ℝ) * protoDisp θHat θStar ≤
    clusteringObj x g cHat θHat - clusteringObj x g cStar θStar := by
  classical
  set Δ := uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
    (effRadius x cStar θStar)
  set η := protoDisp θHat θStar
  set D := effRadius x cStar θStar
  set M := (Finset.univ : Finset ι).filter fun i ↦ cHat i ≠ (π ∘ cStar) i
  set M' := (Finset.univ : Finset ι).filter fun i ↦ ¬ cHat i ≠ (π ∘ cStar) i
  have hobj :
      clusteringObj x g cHat θHat - clusteringObj x g cStar θStar =
        (∑ i ∈ M, (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i))))) +
        (∑ i ∈ M', (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i))))) := by
    rw [clusteringObj_eq_sum, clusteringObj_eq_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ cHat i ≠ (π ∘ cStar) i)]
  have hM : (M.card : ℝ) * Δ ≤
      ∑ i ∈ M, (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i)))) := by
    calc (M.card : ℝ) * Δ = ∑ _i ∈ M, Δ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦
          pointwise_cost_misclassification hg hπ hη (Finset.mem_filter.mp hi).2
  have hM' : -((M'.card : ℝ) * ((L_g : ℝ) * η)) ≤
      ∑ i ∈ M', (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i)))) := by
    calc -((M'.card : ℝ) * ((L_g : ℝ) * η)) = ∑ _i ∈ M', -((L_g : ℝ) * η) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have heq : cHat i = π (cStar i) := not_ne_iff.mp (Finset.mem_filter.mp hi).2
            rw [heq]
            have hD_nn : 0 ≤ D := effRadius_nonneg x cStar θStar
            have hsep_nn : 0 ≤ protoSep θStar := protoSep_nonneg θStar
            have hr1 : dist (x i) (θStar (cStar i)) ≤ D := dist_le_effRadius x cStar θStar i
            have hdisp : dist (θHat (π (cStar i))) (θStar (cStar i)) ≤ η := hπ (cStar i)
            have h1 := dist_triangle (x i) (θHat (π (cStar i))) (θStar (cStar i))
            have h2 := dist_triangle (x i) (θStar (cStar i)) (θHat (π (cStar i)))
            rw [dist_comm (θStar (cStar i)) (θHat (π (cStar i)))] at h2
            have hmem1 : dist (x i) (θStar (cStar i)) ∈ Set.Icc 0 (D + protoSep θStar) :=
              ⟨dist_nonneg, by linarith⟩
            have hmem2 : dist (x i) (θHat (π (cStar i))) ∈ Set.Icc 0 (D + protoSep θStar) :=
              ⟨dist_nonneg, by have := geomMargin_def x cStar θStar; linarith⟩
            have hdd : dist (dist (x i) (θStar (cStar i)))
                (dist (x i) (θHat (π (cStar i)))) ≤ η := by
              rw [Real.dist_eq, abs_sub_le_iff]; constructor <;> linarith
            have hglip := hLip.dist_le_mul _ hmem1 _ hmem2
            rw [Real.dist_eq] at hglip
            have hsub := ((le_abs_self _).trans hglip).trans
              (mul_le_mul_of_nonneg_left hdd L_g.coe_nonneg)
            linarith
  have hM'_card : (M'.card : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq Finset.card_univ
  have hmul : (M'.card : ℝ) * ((L_g : ℝ) * η) ≤ (Fintype.card ι : ℝ) * ((L_g : ℝ) * η) :=
    mul_le_mul_of_nonneg_right hM'_card (mul_nonneg L_g.coe_nonneg (protoDisp_nonneg θHat θStar))
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have herr : (Fintype.card ι : ℝ) * classificationErrorRate Finset.univ cHat (π ∘ cStar) =
      (M.card : ℝ) := by
    rw [classificationErrorRate_apply, Finset.card_univ, mul_div_cancel₀ _ hn.ne']
  rw [hobj, herr]
  linarith

/-- Aggregate excess-loss lower bound in terms of the label-invariant Hamming distance
$d_{\mathrm{Ham}}(\hat{\mathcal{C}}, \mathcal{C}^*)$. Note that $\gamma > 0$ follows automatically
from $0 \le \eta < \gamma$. -/
theorem aggregate_excess_loss {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {cHat cStar : ι → κ}
    {θHat θStar : κ → X} (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar) :
    (Fintype.card ι : ℝ) * hammingDist cHat cStar *
        uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
          (effRadius x cStar θStar) -
      (Fintype.card ι : ℝ) * (L_g : ℝ) * protoDisp θHat θStar ≤
    clusteringObj x g cHat θHat - clusteringObj x g cStar θStar := by
  obtain ⟨π, hπ⟩ := exists_perm_protoDisp θHat θStar
  have hperm := aggregate_excess_loss_perm (cHat := cHat) hg hLip hπ hη
  have hham := hammingDist_le_perm cHat cStar π
  have hΔ_nn := uniformIncrement_nonneg hg (sub_nonneg.mpr hη.le) (effRadius_nonneg x cStar θStar)
  have hmul :
      (Fintype.card ι : ℝ) * hammingDist cHat cStar *
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
            (effRadius x cStar θStar) ≤
        (Fintype.card ι : ℝ) * classificationErrorRate Finset.univ cHat (π ∘ cStar) *
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
            (effRadius x cStar θStar) := by
    gcongr
  linarith

end AggregateLoss

/-! ### Section 2: Global Stability and Condition-Number Bounds -/

section GlobalStability

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nontrivial κ] [DecidableEq κ]
  [PseudoMetricSpace X]

/-- Division-free global stability inequality requiring neither positivity of $\Delta_g$ nor an
explicit benchmark approximation parameter $\delta_{\mathrm{approx}}$. -/
theorem global_stability_mul {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ : ℝ} (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    (hθStar : ∀ j : κ, θStar j ∈ Θ)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ) :
    (Fintype.card ι : ℝ) * hammingDist cHat cStar *
        uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
          (effRadius x cStar θStar) ≤
      δ * optObj κ x g Θ + (Fintype.card ι : ℝ) * (L_g : ℝ) * protoDisp θHat θStar := by
  have hagg := aggregate_excess_loss (cHat := cHat) hg hLip hη
  have hopt : optObj κ x g Θ ≤ clusteringObj x g cStar θStar := optObj_le x hg cStar hθStar
  linarith

/-- Sharp global stability bound in terms of the multiplicative optimization gap $\delta$ alone,
using $\mathsf{OPT}_n \le \mathcal{L}_n(\mathcal{C}^*, \theta^*)$. -/
theorem global_stability_delta {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ : ℝ} (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    (hΔ : 0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ) :
    hammingDist cHat cStar ≤
      (optObj κ x g Θ /
          ((Fintype.card ι : ℝ) *
            uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
              (effRadius x cStar θStar))) * δ +
        ((L_g : ℝ) * protoDisp θHat θStar) /
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
            (effRadius x cStar θStar) := by
  set Δ := uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
    (effRadius x cStar θStar)
  have hmul := global_stability_mul (cHat := cHat) hg hLip hη hθStar hgap
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : hammingDist cHat cStar ≤
      (δ * optObj κ x g Θ + (Fintype.card ι : ℝ) * (L_g : ℝ) * protoDisp θHat θStar) /
        ((Fintype.card ι : ℝ) * Δ) := (le_div_iff₀ (mul_pos hn hΔ)).mpr (by linarith)
  have heq :
      (δ * optObj κ x g Θ + (Fintype.card ι : ℝ) * (L_g : ℝ) * protoDisp θHat θStar) /
          ((Fintype.card ι : ℝ) * Δ) =
        (optObj κ x g Θ / ((Fintype.card ι : ℝ) * Δ)) * δ +
          ((L_g : ℝ) * protoDisp θHat θStar) / Δ := by
    field_simp [hn.ne', hΔ.ne']
  rwa [heq] at hdiv

/-- Global stability inequality bounding the label-invariant Hamming distance
$d_{\mathrm{Ham}}(\hat{\mathcal{C}}, \mathcal{C}^*)$ by the sum of an optimization error term
proportional to $\delta + \delta_{\mathrm{approx}}$ and a prototype displacement term proportional
to $L_g \eta$. Note that $\gamma > 0$ follows automatically from $0 \le \eta < \gamma$. -/
theorem global_stability {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ δApprox : ℝ} (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    (hΔ : 0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ) :
    hammingDist cHat cStar ≤
      (optObj κ x g Θ /
          ((Fintype.card ι : ℝ) *
            uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
              (effRadius x cStar θStar))) * (δ + δApprox) +
        ((L_g : ℝ) * protoDisp θHat θStar) /
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
            (effRadius x cStar θStar) := by
  set Δ := uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
    (effRadius x cStar θStar)
  have hagg := aggregate_excess_loss (cHat := cHat) hg hLip hη
  have hprod : 0 ≤ δApprox * optObj κ x g Θ :=
    mul_nonneg hδapprox_nonneg (optObj_nonneg x hg cStar hθStar)
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv : hammingDist cHat cStar ≤
      ((δ + δApprox) * optObj κ x g Θ +
          (Fintype.card ι : ℝ) * (L_g : ℝ) * protoDisp θHat θStar) /
        ((Fintype.card ι : ℝ) * Δ) := (le_div_iff₀ (mul_pos hn hΔ)).mpr (by nlinarith)
  have heq :
      ((δ + δApprox) * optObj κ x g Θ +
          (Fintype.card ι : ℝ) * (L_g : ℝ) * protoDisp θHat θStar) /
          ((Fintype.card ι : ℝ) * Δ) =
        (optObj κ x g Θ / ((Fintype.card ι : ℝ) * Δ)) * (δ + δApprox) +
          ((L_g : ℝ) * protoDisp θHat θStar) / Δ := by
    field_simp [hn.ne', hΔ.ne']
  rwa [heq] at hdiv

/-- Condition-number form of the stability inequality: whenever
$\Delta_g(\gamma; D_{\mathrm{eff}}) / \Delta_g(\gamma - \eta; D_{\mathrm{eff}}) \le C$, the
misclassification rate is governed by the clustering condition number
$\kappa(g, \gamma, D_{\mathrm{eff}})$ and the relative displacement penalty. Positivity of
$\Delta_g(\gamma; D_{\mathrm{eff}})$ follows automatically from positivity of
$\Delta_g(\gamma - \eta; D_{\mathrm{eff}})$. -/
theorem condNumber_stability {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ δApprox C : ℝ} (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    (hΔ : 0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδ_nonneg : 0 ≤ δ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ)
    (hC : uniformIncrement g (geomMargin x cStar θStar) (effRadius x cStar θStar) /
      uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
        (effRadius x cStar θStar) ≤ C) :
    hammingDist cHat cStar ≤
      C * (condNumber g (geomMargin x cStar θStar) (effRadius x cStar θStar) * (δ + δApprox) +
        ((L_g : ℝ) * protoDisp θHat θStar) /
          uniformIncrement g (geomMargin x cStar θStar) (effRadius x cStar θStar)) := by
  set γ := geomMargin x cStar θStar
  set D := effRadius x cStar θStar
  set η := protoDisp θHat θStar
  set Δ := uniformIncrement g (γ - η) D
  set Δ₀ := uniformIncrement g γ D
  have hmain := global_stability (cHat := cHat) hg hLip hη hΔ hθStar hδapprox_nonneg hgap happrox
  have hD_nn : 0 ≤ D := effRadius_nonneg x cStar θStar
  have hη_nn : 0 ≤ η := protoDisp_nonneg θHat θStar
  have hΔ₀_pos : 0 < Δ₀ :=
    hΔ.trans_le (uniformIncrement_mono_left hg (sub_nonneg.mpr hη.le) (by linarith) hD_nn)
  have hinv : 1 / Δ ≤ C / Δ₀ := by
    have h1 := div_le_div_of_nonneg_right hC hΔ₀_pos.le
    have h2 : (Δ₀ / Δ) / Δ₀ = 1 / Δ := by field_simp [hΔ₀_pos.ne', hΔ.ne']
    rwa [h2] at h1
  have hopt_le := optObj_div_card_le_effRadius x hg cStar hθStar
  have hterm1 : (optObj κ x g Θ / ((Fintype.card ι : ℝ) * Δ)) * (δ + δApprox) ≤
      C * (condNumber g γ D * (δ + δApprox)) := by
    have hsum_nn : 0 ≤ δ + δApprox := add_nonneg hδ_nonneg hδapprox_nonneg
    have hgD : 0 ≤ g D := hg.nonneg hD_nn
    rw [← div_div, div_eq_mul_one_div, condNumber_def]
    calc (optObj κ x g Θ / (Fintype.card ι : ℝ)) * (1 / Δ) * (δ + δApprox)
        ≤ g D * (1 / Δ) * (δ + δApprox) := by gcongr
      _ ≤ g D * (C / Δ₀) * (δ + δApprox) := by gcongr
      _ = C * ((g D / Δ₀) * (δ + δApprox)) := by ring
  have hterm2 : ((L_g : ℝ) * η) / Δ ≤ C * (((L_g : ℝ) * η) / Δ₀) := by
    calc ((L_g : ℝ) * η) / Δ = ((L_g : ℝ) * η) * (1 / Δ) := by rw [div_eq_mul_one_div]
      _ ≤ ((L_g : ℝ) * η) * (C / Δ₀) :=
            mul_le_mul_of_nonneg_left hinv (mul_nonneg L_g.coe_nonneg hη_nn)
      _ = C * (((L_g : ℝ) * η) / Δ₀) := by ring
  calc hammingDist cHat cStar
      ≤ (optObj κ x g Θ / ((Fintype.card ι : ℝ) * Δ)) * (δ + δApprox) +
          ((L_g : ℝ) * η) / Δ := hmain
    _ ≤ C * (condNumber g γ D * (δ + δApprox)) + C * (((L_g : ℝ) * η) / Δ₀) :=
          add_le_add hterm1 hterm2
    _ = C * (condNumber g γ D * (δ + δApprox) + ((L_g : ℝ) * η) / Δ₀) := by ring

/-- Exact zero-displacement specialization of the condition-number bound: when $\eta = 0$ (e.g.,
when a medoid algorithm recovers the benchmark prototypes up to relabeling), no Lipschitz constant
is needed and $d_{\mathrm{Ham}}(\hat{\mathcal{C}}, \mathcal{C}^*) \le
\kappa(g, \gamma, D_{\mathrm{eff}}) (\delta + \delta_{\mathrm{approx}})$ with constant $1$. -/
theorem condNumber_stability_zero_disp {x : ι → X} {g : ℝ → ℝ} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ δApprox : ℝ} (hg : IsAdmissibleLoss g)
    (hγ : 0 < geomMargin x cStar θStar)
    (hΔ₀ : 0 < uniformIncrement g (geomMargin x cStar θStar) (effRadius x cStar θStar))
    (hη0 : protoDisp θHat θStar = 0)
    (hθStar : ∀ j : κ, θStar j ∈ Θ)
    (hδ_nonneg : 0 ≤ δ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ) :
    hammingDist cHat cStar ≤
      condNumber g (geomMargin x cStar θStar) (effRadius x cStar θStar) * (δ + δApprox) := by
  classical
  set γ := geomMargin x cStar θStar
  set D := effRadius x cStar θStar
  set Δ₀ := uniformIncrement g γ D
  obtain ⟨π, hπ⟩ := exists_perm_protoDisp θHat θStar
  have hη_lt : protoDisp θHat θStar < γ := by rwa [hη0]
  set M := (Finset.univ : Finset ι).filter fun i ↦ cHat i ≠ (π ∘ cStar) i
  set M' := (Finset.univ : Finset ι).filter fun i ↦ ¬ cHat i ≠ (π ∘ cStar) i
  have hobj :
      clusteringObj x g cHat θHat - clusteringObj x g cStar θStar =
        (∑ i ∈ M, (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i))))) +
        (∑ i ∈ M', (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i))))) := by
    rw [clusteringObj_eq_sum, clusteringObj_eq_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ cHat i ≠ (π ∘ cStar) i)]
  have hM : (M.card : ℝ) * Δ₀ ≤
      ∑ i ∈ M, (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i)))) := by
    calc (M.card : ℝ) * Δ₀ = ∑ _i ∈ M, Δ₀ := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi ↦ by
            simpa [hη0, γ, D, Δ₀] using
              pointwise_cost_misclassification hg hπ hη_lt (Finset.mem_filter.mp hi).2
  have hM' :
      ∑ i ∈ M', (g (dist (x i) (θHat (cHat i))) - g (dist (x i) (θStar (cStar i)))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have heq : cHat i = π (cStar i) := not_ne_iff.mp (Finset.mem_filter.mp hi).2
    have hd0 : dist (θHat (π (cStar i))) (θStar (cStar i)) = 0 :=
      le_antisymm (by simpa [hη0] using hπ (cStar i)) dist_nonneg
    have hdeq : dist (x i) (θHat (cHat i)) = dist (x i) (θStar (cStar i)) := by
      rw [heq]
      have h1 := dist_triangle (x i) (θStar (cStar i)) (θHat (π (cStar i)))
      have h2 := dist_triangle (x i) (θHat (π (cStar i))) (θStar (cStar i))
      rw [dist_comm (θStar (cStar i)) (θHat (π (cStar i))), hd0] at h1
      rw [hd0] at h2
      linarith
    rw [hdeq, sub_self]
  have hupper : clusteringObj x g cHat θHat - clusteringObj x g cStar θStar ≤
      (δ + δApprox) * optObj κ x g Θ := by
    have hprod : 0 ≤ δApprox * optObj κ x g Θ :=
      mul_nonneg hδapprox_nonneg (optObj_nonneg x hg cStar hθStar)
    nlinarith
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have herr : (Fintype.card ι : ℝ) * classificationErrorRate Finset.univ cHat (π ∘ cStar) =
      (M.card : ℝ) := by
    rw [classificationErrorRate_apply, Finset.card_univ, mul_div_cancel₀ _ hn.ne']
  have hham_mul : (Fintype.card ι : ℝ) * hammingDist cHat cStar * Δ₀ ≤
      (δ + δApprox) * optObj κ x g Θ := by
    have hham := hammingDist_le_perm cHat cStar π
    have hle : (Fintype.card ι : ℝ) * hammingDist cHat cStar * Δ₀ ≤ (M.card : ℝ) * Δ₀ := by
      rw [← herr]; gcongr
    linarith
  have hopt_le := optObj_div_card_le_effRadius x hg cStar hθStar
  have hsum_nonneg : 0 ≤ δ + δApprox := add_nonneg hδ_nonneg hδapprox_nonneg
  have h1 : hammingDist cHat cStar ≤
      ((δ + δApprox) * optObj κ x g Θ) / ((Fintype.card ι : ℝ) * Δ₀) :=
    (le_div_iff₀ (mul_pos hn hΔ₀)).mpr (by linarith)
  have h2 : ((δ + δApprox) * optObj κ x g Θ) / ((Fintype.card ι : ℝ) * Δ₀) =
      (optObj κ x g Θ / (Fintype.card ι : ℝ)) / Δ₀ * (δ + δApprox) := by
    field_simp [hn.ne', hΔ₀.ne']
  rw [condNumber_def]
  calc hammingDist cHat cStar
      ≤ (optObj κ x g Θ / (Fintype.card ι : ℝ)) / Δ₀ * (δ + δApprox) := by rwa [h2] at h1
    _ ≤ g D / Δ₀ * (δ + δApprox) := by gcongr

end GlobalStability

/-! ### Section 3: Data-Driven Stability Certificates -/

section Diagnostics

section EmpiricalMargin

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nontrivial κ] [PseudoMetricSpace X]

/-- Empirical geometric margin $\hat{\gamma} := (\hat{\Delta} - 2 \hat{D})_+$ computed from the
candidate solution $(\hat{\mathcal{C}}, \hat{\theta})$. -/
noncomputable def empMargin (x : ι → X) (cHat : ι → κ) (θHat : κ → X) : ℝ :=
  max 0 (geomMargin x cHat θHat)

/-- Unfolding identity for `empMargin`. -/
lemma empMargin_def (x : ι → X) (cHat : ι → κ) (θHat : κ → X) :
    empMargin x cHat θHat = max 0 (geomMargin x cHat θHat) := by
  rfl

/-- Nonnegativity of `empMargin`. -/
theorem empMargin_nonneg (x : ι → X) (cHat : ι → κ) (θHat : κ → X) :
    0 ≤ empMargin x cHat θHat :=
  le_max_left 0 _

/-- When the empirical geometric margin is nonnegative, `empMargin` coincides with `geomMargin`. -/
theorem empMargin_eq_of_nonneg {x : ι → X} {cHat : ι → κ} {θHat : κ → X}
    (h : 0 ≤ geomMargin x cHat θHat) : empMargin x cHat θHat = geomMargin x cHat θHat :=
  max_eq_right h

/-- When the empirical geometric margin is nonpositive, `empMargin` vanishes. -/
theorem empMargin_eq_zero_of_nonpos {x : ι → X} {cHat : ι → κ} {θHat : κ → X}
    (h : geomMargin x cHat θHat ≤ 0) : empMargin x cHat θHat = 0 :=
  max_eq_left h

end EmpiricalMargin

/-- Guarded clustering condition number
$\hat{\kappa} := \kappa(g, (1 - \alpha)\hat{\gamma}, \hat{D})$ using a conservative margin guard
$\alpha \in [0, 1)$. -/
noncomputable def guardedCondNumber (g : ℝ → ℝ) (α γHat DHat : ℝ) : ℝ :=
  condNumber g ((1 - α) * γHat) DHat

/-- Unfolding identity for `guardedCondNumber`. -/
lemma guardedCondNumber_def (g : ℝ → ℝ) (α γHat DHat : ℝ) :
    guardedCondNumber g α γHat DHat = condNumber g ((1 - α) * γHat) DHat := by
  rfl

/-- With zero guard ($\alpha = 0$), `guardedCondNumber` reduces to `condNumber`. -/
@[simp]
theorem guardedCondNumber_zero (g : ℝ → ℝ) (γHat DHat : ℝ) :
    guardedCondNumber g 0 γHat DHat = condNumber g γHat DHat := by
  simp [guardedCondNumber_def]

/-- Nonnegativity of `guardedCondNumber` for an admissible loss with $\alpha \le 1$,
$\hat{\gamma} \ge 0$, and $\hat{D} \ge 0$. -/
theorem guardedCondNumber_nonneg {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {α γHat DHat : ℝ}
    (hα : α ≤ 1) (hγ : 0 ≤ γHat) (hD : 0 ≤ DHat) :
    0 ≤ guardedCondNumber g α γHat DHat :=
  condNumber_nonneg hg (mul_nonneg (sub_nonneg.mpr hα) hγ) hD

/-- Conservativeness of the margin guard: shrinking $\hat{\gamma}$ to $(1 - \alpha)\hat{\gamma}$
with $0 \le \alpha < 1$ never decreases the condition number. -/
theorem guardedCondNumber_ge_condNumber {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {α γHat DHat : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γHat) (hD : 0 ≤ DHat)
    (hΔ : 0 < uniformIncrement g ((1 - α) * γHat) DHat) :
    condNumber g γHat DHat ≤ guardedCondNumber g α γHat DHat := by
  rw [guardedCondNumber_def, condNumber_def, condNumber_def]
  exact div_le_div_of_nonneg_left (hg.nonneg hD) hΔ
    (uniformIncrement_mono_left hg (mul_pos (sub_pos.mpr hα1) hγ).le (by nlinarith) hD)

/-- Monotonicity of `guardedCondNumber` in the guard level $\alpha$: a larger safety buffer
$\alpha_2 \ge \alpha_1$ yields a more conservative condition number. -/
theorem guardedCondNumber_mono_guard {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {α₁ α₂ γHat DHat : ℝ}
    (hle : α₁ ≤ α₂) (hα₂ : α₂ < 1) (hγ : 0 < γHat) (hD : 0 ≤ DHat)
    (hΔ : 0 < uniformIncrement g ((1 - α₂) * γHat) DHat) :
    guardedCondNumber g α₁ γHat DHat ≤ guardedCondNumber g α₂ γHat DHat := by
  rw [guardedCondNumber_def, guardedCondNumber_def, condNumber_def, condNumber_def]
  exact div_le_div_of_nonneg_left (hg.nonneg hD) hΔ
    (uniformIncrement_mono_left hg (mul_pos (sub_pos.mpr hα₂) hγ).le (by nlinarith) hD)

section OptGapProxy

variable {R : Type*} [Fintype R] [Nonempty R]

/-- Multi-start optimization gap proxy
$\hat{\delta} := (\hat{\mathcal{L}} - \min_{r \in R} \hat{\mathcal{L}}^{(r)}) /
\min_{r \in R} \hat{\mathcal{L}}^{(r)}$. -/
noncomputable def optGapProxy (LHat : ℝ) (LRestarts : R → ℝ) : ℝ :=
  (LHat - Finset.univ.inf' Finset.univ_nonempty LRestarts) /
    Finset.univ.inf' Finset.univ_nonempty LRestarts

/-- Unfolding identity for `optGapProxy`. -/
lemma optGapProxy_def (LHat : ℝ) (LRestarts : R → ℝ) :
    optGapProxy LHat LRestarts =
      (LHat - Finset.univ.inf' Finset.univ_nonempty LRestarts) /
        Finset.univ.inf' Finset.univ_nonempty LRestarts := by
  rfl

/-- Nonnegativity of `optGapProxy` when all restarts have positive objective values and at least
one restart achieves objective value at most $\hat{\mathcal{L}}$. -/
theorem optGapProxy_nonneg {LHat : ℝ} {LRestarts : R → ℝ}
    (hpos : ∀ r : R, 0 < LRestarts r) (hle : ∃ r : R, LRestarts r ≤ LHat) :
    0 ≤ optGapProxy LHat LRestarts := by
  have hinf_pos : 0 < Finset.univ.inf' Finset.univ_nonempty LRestarts :=
    (Finset.lt_inf'_iff _).mpr fun r _ ↦ hpos r
  obtain ⟨r, hr⟩ := hle
  rw [optGapProxy_def]
  exact div_nonneg (sub_nonneg.mpr ((Finset.inf'_le LRestarts (Finset.mem_univ r)).trans hr))
    hinf_pos.le

/-- Any feasible multi-start proxy underestimates the true relative gap relative to a positive
lower bound $\mathsf{OPT} \le \min_r \hat{\mathcal{L}}^{(r)}$. -/
theorem optGapProxy_le_true_gap {LHat opt : ℝ} {LRestarts : R → ℝ}
    (hopt : 0 < opt) (hL : 0 ≤ LHat) (hfeas : ∀ r : R, opt ≤ LRestarts r) :
    optGapProxy LHat LRestarts ≤ (LHat - opt) / opt := by
  set m := Finset.univ.inf' Finset.univ_nonempty LRestarts
  have hm_ge : opt ≤ m := Finset.le_inf' Finset.univ_nonempty LRestarts fun r _ ↦ hfeas r
  have hm_pos : 0 < m := hopt.trans_le hm_ge
  rw [optGapProxy_def, sub_div, sub_div, div_self hm_pos.ne', div_self hopt.ne']
  linarith [div_le_div_of_nonneg_left hL hopt hm_ge]

end OptGapProxy

/-- Data-driven global stability certificate
$\hat{p}_{\mathrm{cert}} := \hat{\kappa} \cdot \hat{\delta}$. -/
noncomputable def stabilityCert (g : ℝ → ℝ) (α γHat DHat δHat : ℝ) : ℝ :=
  guardedCondNumber g α γHat DHat * δHat

/-- Unfolding identity for `stabilityCert`. -/
lemma stabilityCert_def (g : ℝ → ℝ) (α γHat DHat δHat : ℝ) :
    stabilityCert g α γHat DHat δHat = guardedCondNumber g α γHat DHat * δHat := by
  rfl

/-- Nonnegativity of `stabilityCert`. -/
theorem stabilityCert_nonneg {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {α γHat DHat δHat : ℝ}
    (hα : α ≤ 1) (hγ : 0 ≤ γHat) (hD : 0 ≤ DHat) (hδ : 0 ≤ δHat) :
    0 ≤ stabilityCert g α γHat DHat δHat :=
  mul_nonneg (guardedCondNumber_nonneg hg hα hγ hD) hδ

/-- Conservativeness of `stabilityCert` relative to the unguarded product
$\kappa(g, \hat{\gamma}, \hat{D}) \cdot \hat{\delta}$. -/
theorem stabilityCert_ge_unguarded {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {α γHat DHat δHat : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) (hγ : 0 < γHat) (hD : 0 ≤ DHat)
    (hΔ : 0 < uniformIncrement g ((1 - α) * γHat) DHat) (hδ : 0 ≤ δHat) :
    condNumber g γHat DHat * δHat ≤ stabilityCert g α γHat DHat δHat := by
  rw [stabilityCert_def]
  exact mul_le_mul_of_nonneg_right (guardedCondNumber_ge_condNumber hg hα0 hα1 hγ hD hΔ) hδ

end Diagnostics

/-! ### Section 4: Downstream Functional Stability -/

section DownstreamStability

section DownstreamGeneral

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nontrivial κ] [DecidableEq κ]
  [PseudoMetricSpace X]

/-- Stability of any downstream partition functional $T$ that is $L_T$-Lipschitz with respect to
the label-invariant Hamming distance, combined with the global stability inequality. -/
theorem downstream_functional_stability {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ δApprox : ℝ} {T : (ι → κ) → ℝ} {L_T : ℝ}
    (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    (hΔ : 0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ)
    (hLT : 0 ≤ L_T) (hT : |T cHat - T cStar| ≤ L_T * hammingDist cHat cStar) :
    |T cHat - T cStar| ≤
      L_T * ((optObj κ x g Θ /
          ((Fintype.card ι : ℝ) *
            uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
              (effRadius x cStar θStar))) * (δ + δApprox) +
        ((L_g : ℝ) * protoDisp θHat θStar) /
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
            (effRadius x cStar θStar)) :=
  hT.trans (mul_le_mul_of_nonneg_left
    (global_stability (cHat := cHat) hg hLip hη hΔ hθStar hδapprox_nonneg hgap happrox) hLT)

/-- Condition-number stability bound for any downstream partition functional $T$ satisfying
$|T(\hat{\mathcal{C}}) - T(\mathcal{C}^*)| \le L_T d_{\mathrm{Ham}}(\hat{\mathcal{C}},
\mathcal{C}^*)$. -/
theorem downstream_functional_condNumber_stability {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ δApprox C : ℝ} {T : (ι → κ) → ℝ} {L_T : ℝ}
    (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    (hΔ : 0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδ_nonneg : 0 ≤ δ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ)
    (hC : uniformIncrement g (geomMargin x cStar θStar) (effRadius x cStar θStar) /
      uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
        (effRadius x cStar θStar) ≤ C)
    (hLT : 0 ≤ L_T) (hT : |T cHat - T cStar| ≤ L_T * hammingDist cHat cStar) :
    |T cHat - T cStar| ≤
      L_T * (C * (condNumber g (geomMargin x cStar θStar) (effRadius x cStar θStar) *
          (δ + δApprox) +
        ((L_g : ℝ) * protoDisp θHat θStar) /
          uniformIncrement g (geomMargin x cStar θStar) (effRadius x cStar θStar))) :=
  hT.trans (mul_le_mul_of_nonneg_left
    (condNumber_stability (cHat := cHat) hg hLip hη hΔ hθStar hδ_nonneg hδapprox_nonneg
      hgap happrox hC) hLT)

end DownstreamGeneral

private lemma balanceCoeff_sub_le_hammingDist {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] (c₁ c₂ : ι → κ) :
    balanceCoeff c₂ - balanceCoeff c₁ ≤ hammingDist c₁ c₂ := by
  classical
  obtain ⟨π, hπ⟩ := exists_perm_hammingDist c₁ c₂
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : κ ↦ ((clusterFiber c₁ j).card : ℝ) / (Fintype.card ι : ℝ))
  have hc₁ : balanceCoeff c₁ = ((clusterFiber c₁ j₀).card : ℝ) / (Fintype.card ι : ℝ) := by
    rw [balanceCoeff_def, hj₀]
  have hc₂ := balanceCoeff_le c₂ (π.symm j₀)
  have hsub : clusterFiber c₂ (π.symm j₀) ⊆
      clusterFiber c₁ j₀ ∪ (Finset.univ.filter fun i : ι ↦ c₁ i ≠ (π ∘ c₂) i) := by
    intro i hi
    have hci : c₂ i = π.symm j₀ := (mem_clusterFiber_iff c₂ (π.symm j₀) i).mp hi
    rw [Finset.mem_union, mem_clusterFiber_iff, Finset.mem_filter]
    by_cases h : c₁ i = j₀
    · exact Or.inl h
    · exact Or.inr ⟨Finset.mem_univ i, by simpa only [Function.comp_apply, hci,
        Equiv.apply_symm_apply] using h⟩
  have hcard : ((clusterFiber c₂ (π.symm j₀)).card : ℝ) ≤
      ((clusterFiber c₁ j₀).card : ℝ) +
        ((Finset.univ.filter fun i : ι ↦ c₁ i ≠ (π ∘ c₂) i).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiv : ((clusterFiber c₂ (π.symm j₀)).card : ℝ) / (Fintype.card ι : ℝ) ≤
      ((clusterFiber c₁ j₀).card : ℝ) / (Fintype.card ι : ℝ) +
        ((Finset.univ.filter fun i : ι ↦ c₁ i ≠ (π ∘ c₂) i).card : ℝ) / (Fintype.card ι : ℝ) := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hcard (Nat.cast_nonneg _)
  have herr : hammingDist c₁ c₂ =
      ((Finset.univ.filter fun i : ι ↦ c₁ i ≠ (π ∘ c₂) i).card : ℝ) / (Fintype.card ι : ℝ) := by
    rw [hπ, classificationErrorRate_apply, Finset.card_univ]
  linarith

/-- The cluster balance coefficient $c_b$ is $1$-Lipschitz with respect to the label-invariant
Hamming distance: $|c_b(\hat{\mathcal{C}}) - c_b(\mathcal{C}^*)| \le
d_{\mathrm{Ham}}(\hat{\mathcal{C}}, \mathcal{C}^*)$. -/
theorem balanceCoeff_lipschitz_hammingDist {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    [DecidableEq κ] (cHat cStar : ι → κ) :
    |balanceCoeff cHat - balanceCoeff cStar| ≤ hammingDist cHat cStar := by
  rw [abs_sub_le_iff]
  refine ⟨?_, balanceCoeff_sub_le_hammingDist cHat cStar⟩
  simpa only [hammingDist_comm cStar cHat] using balanceCoeff_sub_le_hammingDist cStar cHat

/-- Stability of the cluster balance coefficient $c_b$ under the global stability hypotheses. -/
theorem balanceCoeff_stability {ι κ X : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nontrivial κ] [DecidableEq κ] [PseudoMetricSpace X]
    {x : ι → X} {g : ℝ → ℝ} {L_g : ℝ≥0} {Θ : Set X}
    {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ δApprox : ℝ}
    (hg : IsAdmissibleLoss g)
    (hLip : LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)))
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar)
    (hΔ : 0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
      (effRadius x cStar θStar))
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x g cHat θHat ≤ (1 + δ) * optObj κ x g Θ)
    (happrox : clusteringObj x g cStar θStar = (1 + δApprox) * optObj κ x g Θ) :
    |balanceCoeff cHat - balanceCoeff cStar| ≤
      (optObj κ x g Θ /
          ((Fintype.card ι : ℝ) *
            uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
              (effRadius x cStar θStar))) * (δ + δApprox) +
        ((L_g : ℝ) * protoDisp θHat θStar) /
          uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
            (effRadius x cStar θStar) := by
  simpa only [one_mul] using
    downstream_functional_stability (T := balanceCoeff) (L_T := 1)
      hg hLip hη hΔ hθStar hδapprox_nonneg hgap happrox zero_le_one
      (by simpa only [one_mul] using balanceCoeff_lipschitz_hammingDist cHat cStar)

end DownstreamStability

/-! ### Section 5: Non-Degenerate Intended-Domain Witness -/

section NonVacuity

private lemma dist_euclidean2 (a b c d : ℝ) :
    dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![c, d]) = Real.sqrt ((a - c) ^ 2 + (b - d) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Non-degenerate intended-domain consistency witness in $\mathbb{R}^2$ ($n = 4$, $k = 2$):
four distinct non-collinear points forming two separated clusters satisfy all hypotheses of
`global_stability` and `condNumber_stability` simultaneously with $D_{\mathrm{eff}} > 0$,
$\gamma > 0$, $0 < \eta < \gamma$, $\delta > 0$, positive misclassification rate, and a strictly
nontrivial condition-number bound $< 1$. -/
theorem exists_nondegenerate_global_stability :
    ∃ (x : Fin 4 → EuclideanSpace ℝ (Fin 2)) (cStar cHat : Fin 4 → Fin 2)
      (θStar θHat : Fin 2 → EuclideanSpace ℝ (Fin 2)) (g : ℝ → ℝ) (L_g : ℝ≥0)
      (Θ : Set (EuclideanSpace ℝ (Fin 2))) (δ δApprox C : ℝ),
      Function.Injective x ∧
      (∀ t : ℝ, x 2 - x 0 ≠ t • (x 1 - x 0)) ∧
      0 < effRadius x cStar θStar ∧
      0 < geomMargin x cStar θStar ∧
      0 < protoDisp θHat θStar ∧
      protoDisp θHat θStar < geomMargin x cStar θStar ∧
      0 < δ ∧ 0 ≤ δApprox ∧
      0 < hammingDist cHat cStar ∧
      IsAdmissibleLoss g ∧
      LipschitzOnWith L_g g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)) ∧
      0 < uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
        (effRadius x cStar θStar) ∧
      (∀ j : Fin 2, θStar j ∈ Θ) ∧
      clusteringObj x g cHat θHat ≤ (1 + δ) * optObj (Fin 2) x g Θ ∧
      clusteringObj x g cStar θStar = (1 + δApprox) * optObj (Fin 2) x g Θ ∧
      uniformIncrement g (geomMargin x cStar θStar) (effRadius x cStar θStar) /
        uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
          (effRadius x cStar θStar) ≤ C ∧
      C * (condNumber g (geomMargin x cStar θStar) (effRadius x cStar θStar) * (δ + δApprox) +
        ((L_g : ℝ) * protoDisp θHat θStar) /
          uniformIncrement g (geomMargin x cStar θStar) (effRadius x cStar θStar)) < 1 := by
  let p0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let p1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, -1]
  let p2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, 1]
  let p3 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![10, -1]
  let x : Fin 4 → EuclideanSpace ℝ (Fin 2) := ![p0, p1, p2, p3]
  let cStar : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let cHat : Fin 4 → Fin 2 := ![1, 0, 1, 1]
  let θStar : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![10, 0]]
  let θHat : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![0, 2], WithLp.toLp 2 ![10, 1]]
  let g : ℝ → ℝ := id
  refine ⟨x, cStar, cHat, θStar, θHat, g, 1, Set.univ, 11 / 4, 0, 4 / 3, ?_⟩
  have hg : IsAdmissibleLoss g :=
    (isAdmissibleLoss_iff g).mpr ⟨fun _ hr ↦ hr, rfl, monotoneOn_id, continuousOn_id⟩
  have hLip : LipschitzOnWith 1 g (Set.Icc 0 (effRadius x cStar θStar + protoSep θStar)) :=
    LipschitzWith.id.lipschitzOnWith
  have hinc_eq : ∀ γ D : ℝ, 0 ≤ γ → 0 ≤ D → uniformIncrement g γ D = γ := by
    intro γ D hγ hD
    refine le_antisymm ?_ (le_uniformIncrement hD fun r _ ↦ by simp [g])
    simpa [g] using uniformIncrement_le hg hγ le_rfl hD
  have hinj : Function.Injective x := by
    intro i j hij
    have hsq : (x i 0 - x j 0) ^ 2 + (x i 1 - x j 1) ^ 2 = 0 := by rw [hij]; ring
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num [x, p0, p1, p2, p3] at hsq
  have hnoncol : ∀ t : ℝ, x 2 - x 0 ≠ t • (x 1 - x 0) := by
    intro t ht
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) ht
    simp [x, p0, p1, p2] at h0
  have hd_star : ∀ i : Fin 4, dist (x i) (θStar (cStar i)) = 1 := by
    intro i
    fin_cases i <;> simp [x, cStar, θStar, p0, p1, p2, p3, dist_euclidean2]
  have hDeff : effRadius x cStar θStar = 1 :=
    le_antisymm ((effRadius_le_iff _ _ _ _).mpr fun i ↦ (hd_star i).le)
      (by simpa [hd_star 0] using dist_le_effRadius x cStar θStar 0)
  have hsep : protoSep θStar = 10 := by
    refine le_antisymm ?_ ((le_protoSep_iff _ _).mpr fun j l hne ↦ ?_)
    · have hle := protoSep_le θStar (show (0 : Fin 2) ≠ 1 by decide)
      have hd : dist (θStar 0) (θStar 1) = 10 := by simp [θStar, dist_euclidean2]
      linarith
    · fin_cases j <;> fin_cases l
      · exact absurd rfl hne
      · simp [θStar, dist_euclidean2]
      · simp [θStar, dist_euclidean2]
      · exact absurd rfl hne
  have hγ : geomMargin x cStar θStar = 8 := by rw [geomMargin_def, hsep, hDeff]; norm_num
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hη : protoDisp θHat θStar = 2 := by
    refine le_antisymm (protoDisp_le_of_perm θHat θStar 1 fun j ↦ by
      fin_cases j <;> simp [θHat, θStar, dist_euclidean2]) ?_
    obtain ⟨π, hπ⟩ := exists_perm_protoDisp θHat θStar
    have hd := hπ 0
    rcases hfin2 (π 0) with h0 | h0 <;> rw [h0] at hd
    · have heq : dist (θHat 0) (θStar 0) = 2 := by simp [θHat, θStar, dist_euclidean2]
      linarith
    · have hge : (10 : ℝ) ≤ dist (θHat 1) (θStar 0) := by
        simp only [θHat, θStar, Matrix.cons_val_one, Matrix.cons_val_zero, dist_euclidean2]
        exact Real.le_sqrt_of_sq_le (by norm_num)
      linarith
  have hobj_star : clusteringObj x g cStar θStar = 4 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_four]; simp only [g, id_eq, hd_star]; norm_num
  have hobj_hat : clusteringObj x g cHat θHat = 15 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_four]
    simp only [g, id_eq, x, cHat, θHat, p0, p1, p2, p3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, dist_euclidean2]
    norm_num
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, show (9 : ℝ) = 3 ^ 2 by norm_num,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
    norm_num
  have hopt : optObj (Fin 2) x g Set.univ = 4 := by
    refine le_antisymm ((optObj_le x hg cStar fun _ ↦ Set.mem_univ _).trans_eq hobj_star) ?_
    rw [optObj_def]
    refine le_csInf ⟨4, cStar, θStar, fun _ ↦ Set.mem_univ _, hobj_star.symm⟩ ?_
    rintro _ ⟨c, θ, _, rfl⟩
    rw [clusteringObj_eq_sum, Fin.sum_univ_four]
    simp only [g, id_eq]
    have htri : ∀ i j : Fin 4, c i = c j →
        dist (x i) (x j) ≤ dist (x i) (θ (c i)) + dist (x j) (θ (c j)) := fun i j hij ↦ by
      rw [← hij, dist_comm (x j) (θ (c i))]; exact dist_triangle _ _ _
    have hd01 : dist (x 0) (x 1) = 2 := by simp [x, p0, p1, dist_euclidean2]; norm_num
    have hd23 : dist (x 2) (x 3) = 2 := by simp [x, p2, p3, dist_euclidean2]; norm_num
    have hd02 : dist (x 0) (x 2) = 10 := by simp [x, p0, p2, dist_euclidean2]
    have hd12 : (10 : ℝ) ≤ dist (x 1) (x 2) := by
      simp only [x, p1, p2, Matrix.cons_val_one, Matrix.cons_val, dist_euclidean2]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hd03 : (10 : ℝ) ≤ dist (x 0) (x 3) := by
      simp only [x, p0, p3, Matrix.cons_val_zero, Matrix.cons_val, dist_euclidean2]
      exact Real.le_sqrt_of_sq_le (by norm_num)
    have hnn : ∀ i : Fin 4, 0 ≤ dist (x i) (θ (c i)) := fun _ ↦ dist_nonneg
    by_cases h01 : c 0 = c 1
    · by_cases h23 : c 2 = c 3
      · linarith [htri 0 1 h01, htri 2 3 h23]
      · have hor : c 0 = c 2 ∨ c 0 = c 3 := by
          rcases hfin2 (c 0) with h | h <;> rcases hfin2 (c 2) with h' | h' <;>
            rcases hfin2 (c 3) with h'' | h'' <;> simp_all
        rcases hor with heq | heq
        · linarith [htri 0 2 heq, hnn 1, hnn 3]
        · linarith [htri 0 3 heq, hnn 1, hnn 2]
    · have hor : c 0 = c 2 ∨ c 1 = c 2 := by
        rcases hfin2 (c 0) with h | h <;> rcases hfin2 (c 1) with h' | h' <;>
          rcases hfin2 (c 2) with h'' | h'' <;> simp_all
      rcases hor with heq | heq
      · linarith [htri 0 2 heq, hnn 1, hnn 3]
      · linarith [htri 1 2 heq, hnn 0, hnn 3]
  have hham_pos : 0 < hammingDist cHat cStar := by
    by_contra hle
    push Not at hle
    obtain ⟨π, hπ⟩ := (hammingDist_eq_zero_iff cHat cStar).mp
      (le_antisymm hle (hammingDist_nonneg cHat cStar))
    have h0eq : cHat 0 = π (cStar 0) := congrFun hπ 0
    have h1eq : cHat 1 = π (cStar 1) := congrFun hπ 1
    simp only [cHat, cStar, Matrix.cons_val_zero, Matrix.cons_val_one] at h0eq h1eq
    exact absurd (h0eq.trans h1eq.symm) (by decide)
  have hΔ_sub : uniformIncrement g (geomMargin x cStar θStar - protoDisp θHat θStar)
      (effRadius x cStar θStar) = 6 := by
    rw [hγ, hη, hDeff, hinc_eq (8 - 2) 1 (by norm_num) (by norm_num)]; norm_num
  have hΔ_full : uniformIncrement g (geomMargin x cStar θStar) (effRadius x cStar θStar) = 8 := by
    rw [hγ, hDeff]; exact hinc_eq 8 1 (by norm_num) (by norm_num)
  refine ⟨hinj, hnoncol, by linarith, by linarith, by linarith, by linarith,
    by norm_num, le_rfl, hham_pos, hg, hLip, by linarith, fun _ ↦ Set.mem_univ _,
    by rw [hobj_hat, hopt]; norm_num, by rw [hobj_star, hopt]; norm_num,
    by rw [hΔ_full, hΔ_sub]; norm_num, ?_⟩
  rw [condNumber_def, hΔ_full, hDeff, hη]
  simp only [g, id_eq, NNReal.coe_one]
  norm_num

end NonVacuity

end Papers.arxiv_2604_07744
