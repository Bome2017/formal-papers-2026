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

public import PaperLib.Statistics.Clustering.KMeans
public import Papers.arxiv_2604_07744.Defs
public import Papers.arxiv_2604_07744.MainStability
public import Papers.arxiv_2604_07744.RefinedStability

import Papers.arxiv_2604_07744.LossExamples

/-!
# Prototype Displacement Control for $k$-Means and $k$-Medoids

Formalization of Assumption 5.3, the empirical-mean remark (`B.tex:391-405`), and the repaired
Proposition 5.4 (`prop:eta_control`) from Li and Cao (`arXiv:2604.07744v1`, Section 5.3 and
Appendix B.4), together with explicit counterexamples showing why the unguarded statements in the
main text fail without the small-displacement locality guard ($k$-means) and permutation uniqueness
($k$-medoids), all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2604_07744.HasLocalQuadraticGrowth`: **Assumption 5.3** (`ass:local-qg`,
  `05-stability.tex:97-104`) on a neighborhood $\mathcal{U} \in \mathcal{N}(\theta^*)$.
- `Papers.arxiv_2604_07744.hasLocalQuadraticGrowth_shrink`: neighborhood shrinking to enforce
  small prototype displacement (`B.tex:304`).
- `Papers.arxiv_2604_07744.hasLocalQuadraticGrowth_of_empirical_means`: global quadratic growth
  ($c_{\mathrm{qg}} = 1$, $\mathcal{U} = \mathrm{Set.univ}$) when $\theta_j^*$ are cluster means
  (`B.tex:391-405`).
- `Papers.arxiv_2604_07744.kmeans_disp_control`,
  `Papers.arxiv_2604_07744.kmeans_disp_control_shrink`: repaired **Proposition 5.4(i)** for
  $k$-means under $\eta < \gamma / 2$ (and via neighborhood shrinking).
- `Papers.arxiv_2604_07744.counterexample_prop_eta_control_kmeans`: 15-point counterexample to
  the unguarded main-text statement of Proposition 5.4(i).
- `Papers.arxiv_2604_07744.profiledObj`, `Papers.arxiv_2604_07744.discreteGapMin`,
  `Papers.arxiv_2604_07744.discreteGapMin_pos_of_finite`,
  `Papers.arxiv_2604_07744.discreteGapMin_pos_of_unique_minimizer`: profiled objective $V(\theta)$
  and discrete landscape gap $\Delta_{\min}$ (`B.tex:410-428`).
- `Papers.arxiv_2604_07744.kmedoids_profiledObj_eq_of_lt_discreteGapMin`,
  `Papers.arxiv_2604_07744.kmedoids_disp_eq_zero`: unconditional profiled-value recovery and
  repaired **Proposition 5.4(ii)** under permutation uniqueness (`B.tex:448`).
- `Papers.arxiv_2604_07744.counterexample_prop_eta_control_kmedoids`: 4-point counterexample to
  the unguarded main-text statement of Proposition 5.4(ii).
- `Papers.arxiv_2604_07744.exists_nondegenerate_displacement_control`: non-degenerate 6-point
  Euclidean witness jointly satisfying both repaired parts of Proposition 5.4.

## Source correspondence (`arXiv:2604.07744v1`)

- `\label{ass:local-qg}`, `\label{eq:local-qg}` (`05-stability.tex:97-104`):
  `HasLocalQuadraticGrowth`.
- Empirical-mean Remark (`B.tex:391-405`): `hasLocalQuadraticGrowth_of_empirical_means`.
- `\label{prop:eta_control}` (i), `\label{eq:eta-kmeans}` (`05-stability.tex:106-114`,
  `B.tex:283-390`): `hasLocalQuadraticGrowth_shrink`, `kmeans_disp_control`,
  `kmeans_disp_control_shrink`, `counterexample_prop_eta_control_kmeans`.
- `\label{prop:eta_control}` (ii), `\label{eq:eta-medoids-gap}` (`05-stability.tex:116-123`,
  `B.tex:407-450`): `profiledObj`, `discreteGapMin`, `discreteGapMin_pos_of_finite`,
  `discreteGapMin_pos_of_unique_minimizer`, `kmedoids_profiledObj_eq_of_lt_discreteGapMin`,
  `kmedoids_disp_eq_zero`, `counterexample_prop_eta_control_kmedoids`.

## Formalization Notes
See `README.md#formalization-notes` for Case 1 repairs of Proposition 5.4(i) and (ii):
- `05-stability.tex:106-114`: unguarded main-text statement omits $\eta < \gamma / 2$ (supplied by
  shrinking $\mathcal{U}$ in `B.tex:304`), refuted by `counterexample_prop_eta_control_kmeans` and
  repaired in `kmeans_disp_control` / `kmeans_disp_control_shrink`.
- `05-stability.tex:116-123`: unguarded main-text statement omits uniqueness of the $V(\theta^*)$
  level set up to permutation (supplied in `B.tex:448`), refuted by
  `counterexample_prop_eta_control_kmedoids` and repaired in `kmedoids_disp_eq_zero`.
-/

public section

namespace Papers.arxiv_2604_07744

open ProbabilityTheory

/-! ### Section 1: Assumption 5.3 and Repaired Proposition 5.4(i) ($k$-Means) -/

section KMeansDisplacement

/-- **Assumption 5.3 (`ass:local-qg`, `05-stability.tex:97-104`)**: local quadratic growth for
$k$-means around $\theta^*$ on a neighborhood $\mathcal{U} \in \mathcal{N}(\theta^*)$ with growth
constant $c_{\mathrm{qg}} > 0$. -/
def HasLocalQuadraticGrowth {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] (x : ι → E) (cStar : ι → κ) (θStar : κ → E) (cQg : ℝ)
    (U : Set (κ → E)) : Prop :=
  0 < cQg ∧ U ∈ nhds θStar ∧
    ∀ θ ∈ U,
      clusteringObj x (fun r ↦ r ^ 2) cStar θ - clusteringObj x (fun r ↦ r ^ 2) cStar θStar ≥
        cQg * ∑ j : κ, ((clusterFiber cStar j).card : ℝ) * ‖θ j - θStar j‖ ^ 2

/-- Unfolding identity for `HasLocalQuadraticGrowth`. -/
lemma hasLocalQuadraticGrowth_def {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] (x : ι → E) (cStar : ι → κ) (θStar : κ → E) (cQg : ℝ)
    (U : Set (κ → E)) :
    HasLocalQuadraticGrowth x cStar θStar cQg U =
      (0 < cQg ∧ U ∈ nhds θStar ∧
        ∀ θ ∈ U,
          clusteringObj x (fun r ↦ r ^ 2) cStar θ -
              clusteringObj x (fun r ↦ r ^ 2) cStar θStar ≥
            cQg * ∑ j : κ, ((clusterFiber cStar j).card : ℝ) * ‖θ j - θStar j‖ ^ 2) := by
  rfl

/-- Characterization of `HasLocalQuadraticGrowth`. -/
@[simp, grind =]
lemma hasLocalQuadraticGrowth_iff {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] (x : ι → E) (cStar : ι → κ) (θStar : κ → E) (cQg : ℝ)
    (U : Set (κ → E)) :
    HasLocalQuadraticGrowth x cStar θStar cQg U ↔
      0 < cQg ∧ U ∈ nhds θStar ∧
        ∀ θ ∈ U,
          clusteringObj x (fun r ↦ r ^ 2) cStar θ -
              clusteringObj x (fun r ↦ r ^ 2) cStar θStar ≥
            cQg * ∑ j : κ, ((clusterFiber cStar j).card : ℝ) * ‖θ j - θStar j‖ ^ 2 := by
  rfl

/-- Neighborhood-shrinking lemma (`B.tex:304`): any neighborhood $\mathcal{U}$ satisfying local
quadratic growth around $\theta^*$ can be shrunk to a sub-neighborhood $\mathcal{U}' \subseteq
\mathcal{U}$ on which every tuple has componentwise displacement strictly less than $\gamma / 2$
(hence `protoDisp θHat θStar < γ / 2` whenever `θHat ∘ π ∈ U'`). -/
theorem hasLocalQuadraticGrowth_shrink {ι κ E : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    [NormedAddCommGroup E] {x : ι → E} {cStar : ι → κ} {θStar : κ → E} {cQg : ℝ}
    {U : Set (κ → E)} (hqg : HasLocalQuadraticGrowth x cStar θStar cQg U) {γ : ℝ} (hγ : 0 < γ) :
    ∃ U' ⊆ U, HasLocalQuadraticGrowth x cStar θStar cQg U' ∧
      ∀ θ ∈ U', ∀ j : κ, dist (θ j) (θStar j) < γ / 2 := by
  rcases (hasLocalQuadraticGrowth_iff _ _ _ _ _).mp hqg with ⟨hcQg, hU_nhds, hgrowth⟩
  let B : Set (κ → E) := ⋂ j : κ, (fun θ : κ → E ↦ θ j) ⁻¹' Metric.ball (θStar j) (γ / 2)
  have hB_open : IsOpen B :=
    isOpen_iInter_of_finite fun j ↦ Metric.isOpen_ball.preimage (continuous_apply j)
  have hθStar_B : θStar ∈ B :=
    Set.mem_iInter.mpr fun j ↦ Metric.mem_ball_self (half_pos hγ)
  refine ⟨U ∩ B, Set.inter_subset_left,
    ⟨hcQg, Filter.inter_mem hU_nhds (hB_open.mem_nhds hθStar_B),
      fun θ hθ ↦ hgrowth θ hθ.1⟩, ?_⟩
  intro θ hθ j
  exact Metric.mem_ball.mp (Set.mem_iInter.mp hθ.2 j)

/-- Empirical-mean remark (`B.tex:391-405`): on any real inner product space, if every benchmark
cluster is nonempty and each benchmark prototype equals its cluster empirical mean, then
`HasLocalQuadraticGrowth` holds globally with $c_{\mathrm{qg}} = 1$ and $\mathcal{U} =
\mathrm{Set.univ}$. -/
theorem hasLocalQuadraticGrowth_of_empirical_means {ι κ E : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ι → E} {cStar : ι → κ} {θStar : κ → E}
    (hne : ∀ j : κ, (clusterFiber cStar j).Nonempty)
    (hmean : ∀ j : κ, θStar j = (clusterFiber cStar j).centroid ℝ x) :
    HasLocalQuadraticGrowth x cStar θStar 1 Set.univ := by
  rw [hasLocalQuadraticGrowth_iff]
  refine ⟨zero_lt_one, Filter.univ_mem, fun θ _ ↦ ?_⟩
  rw [one_mul, clusteringObj_eq_sum_clusterFiber, clusteringObj_eq_sum_clusterFiber,
    ← Finset.sum_sub_distrib]
  refine le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_).symm
  have hdecomp := clusterWCSS_eq_centroid_add (hne j) x (θ j)
  rw [← hmean j, norm_sub_rev (θStar j) (θ j)] at hdecomp
  have h1 : ∑ i ∈ clusterFiber cStar j, (dist (x i) (θ j)) ^ 2 =
      clusterWCSS (clusterFiber cStar j) x (θ j) := by
    rw [clusterWCSS_apply]; simp only [dist_eq_norm]
  have h2 : ∑ i ∈ clusterFiber cStar j, (dist (x i) (θStar j)) ^ 2 =
      clusterWCSS (clusterFiber cStar j) x (θStar j) := by
    rw [clusterWCSS_apply]; simp only [dist_eq_norm]
  linarith

/-- Repaired **Proposition 5.4(i) (`prop:eta_control`, `eq:eta-kmeans`, `05-stability.tex:106-114`,
`B.tex:283-390`)**: sharp prototype displacement bound for $k$-means under local quadratic
growth and
the small-displacement locality guard $\eta < \gamma / 2$:
$\eta \le (D_{\mathrm{eff}} / \sqrt{c_{\mathrm{qg}} c_b}) \sqrt{\delta + \delta_{\mathrm{approx}}}$.
-/
theorem kmeans_disp_control {ι κ E : Type*} [Fintype ι] [Nonempty ι] [Fintype κ] [Nontrivial κ]
    [DecidableEq κ] [NormedAddCommGroup E]
    {x : ι → E} {cHat cStar : ι → κ} {θHat θStar : κ → E}
    {cQg δ δApprox : ℝ} {U : Set (κ → E)}
    (hqg : HasLocalQuadraticGrowth x cStar θStar cQg U)
    {π : Equiv.Perm κ}
    (hπ : ∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar)
    (hU : θHat ∘ π ∈ U)
    (hη : protoDisp θHat θStar < geomMargin x cStar θStar / 2)
    (hcb : 0 < balanceCoeff cStar)
    (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x (fun r ↦ r ^ 2) cHat θHat ≤
      (1 + δ) * optObj κ x (fun r ↦ r ^ 2) Set.univ)
    (happrox : clusteringObj x (fun r ↦ r ^ 2) cStar θStar =
      (1 + δApprox) * optObj κ x (fun r ↦ r ^ 2) Set.univ) :
    protoDisp θHat θStar ≤
      (effRadius x cStar θStar / Real.sqrt (cQg * balanceCoeff cStar)) *
        Real.sqrt (δ + δApprox) := by
  set η := protoDisp θHat θStar
  set D := effRadius x cStar θStar
  set opt := optObj κ x (fun r ↦ r ^ 2) Set.univ
  have hqg_pos : 0 < cQg := ((hasLocalQuadraticGrowth_iff _ _ _ _ _).mp hqg).1
  have hqg_ineq := ((hasLocalQuadraticGrowth_iff _ _ _ _ _).mp hqg).2.2 (θHat ∘ π) hU
  have hvor := (small_disp_voronoi_optimal isAdmissibleLoss_sq hπ hη).2 cHat
  have hperm_obj : clusteringObj x (fun r ↦ r ^ 2) cStar (θHat ∘ π) =
      clusteringObj x (fun r ↦ r ^ 2) (π ∘ cStar) θHat := by
    simp only [clusteringObj_eq_sum, Function.comp_apply]
  have hupper_le : clusteringObj x (fun r ↦ r ^ 2) cStar (θHat ∘ π) ≤ (1 + δ) * opt := by
    rw [hperm_obj]; exact hvor.trans hgap
  have hopt_nn : 0 ≤ opt :=
    optObj_nonneg x isAdmissibleLoss_sq cStar (θ := θStar) fun _ ↦ Set.mem_univ _
  have hdiff_upper : clusteringObj x (fun r ↦ r ^ 2) cStar (θHat ∘ π) -
      clusteringObj x (fun r ↦ r ^ 2) cStar θStar ≤ (δ + δApprox) * opt := by
    have hprod : 0 ≤ δApprox * opt := mul_nonneg hδapprox_nonneg hopt_nn
    linarith
  obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup'
    (Finset.univ_nonempty : (Finset.univ : Finset κ).Nonempty)
    (fun j : κ ↦ dist (θHat j) (θStar (π.symm j)))
  set j₀ := π.symm j₁
  have hη_le_norm : η ≤ ‖θHat (π j₀) - θStar j₀‖ := by
    have h1 := protoDisp_le_perm θHat θStar π.symm
    rw [hj₁] at h1
    simpa only [j₀, Equiv.apply_symm_apply, dist_eq_norm] using h1
  have hη_nn : 0 ≤ η := protoDisp_nonneg θHat θStar
  have hsq_le : η ^ 2 ≤ ‖θHat (π j₀) - θStar j₀‖ ^ 2 :=
    pow_le_pow_left₀ hη_nn hη_le_norm 2
  have hsum_lower : ((Fintype.card ι : ℝ) * balanceCoeff cStar) * η ^ 2 ≤
      ∑ j : κ, ((clusterFiber cStar j).card : ℝ) * ‖(θHat ∘ π) j - θStar j‖ ^ 2 := by
    have hsingle : ((clusterFiber cStar j₀).card : ℝ) * ‖θHat (π j₀) - θStar j₀‖ ^ 2 ≤
        ∑ j : κ, ((clusterFiber cStar j).card : ℝ) * ‖(θHat ∘ π) j - θStar j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : κ ↦ ((clusterFiber cStar j).card : ℝ) *
        ‖(θHat ∘ π) j - θStar j‖ ^ 2) (fun j _ ↦ by positivity) (Finset.mem_univ j₀)
    have hcard := card_mul_balanceCoeff_le cStar j₀
    have hmul : ((Fintype.card ι : ℝ) * balanceCoeff cStar) * η ^ 2 ≤
        ((clusterFiber cStar j₀).card : ℝ) * ‖θHat (π j₀) - θStar j₀‖ ^ 2 :=
      mul_le_mul hcard hsq_le (sq_nonneg η) (Nat.cast_nonneg _)
    exact hmul.trans hsingle
  have hmain : cQg * ((Fintype.card ι : ℝ) * balanceCoeff cStar) * η ^ 2 ≤
      (δ + δApprox) * opt := by
    have h1 : cQg * ((Fintype.card ι : ℝ) * balanceCoeff cStar) * η ^ 2 ≤
        cQg * ∑ j : κ, ((clusterFiber cStar j).card : ℝ) * ‖(θHat ∘ π) j - θStar j‖ ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_lower hqg_pos.le
    linarith
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rcases hopt_nn.eq_or_lt with hopt0 | hopt_pos
  · have hcoeff_pos : 0 < cQg * ((Fintype.card ι : ℝ) * balanceCoeff cStar) := by positivity
    have hη_sq_le : η ^ 2 ≤ 0 := by
      have : cQg * ((Fintype.card ι : ℝ) * balanceCoeff cStar) * η ^ 2 ≤ 0 := by
        simpa only [← hopt0, mul_zero] using hmain
      nlinarith
    have hη0 : η = 0 := by nlinarith [sq_nonneg η]
    rw [hη0]
    have hD_nn : 0 ≤ D := effRadius_nonneg x cStar θStar
    positivity
  · have hδsum_nn : 0 ≤ δ + δApprox := by
      have h0 : 0 ≤ (δ + δApprox) * opt := (by positivity : 0 ≤ cQg *
        ((Fintype.card ι : ℝ) * balanceCoeff cStar) * η ^ 2).trans hmain
      exact nonneg_of_mul_nonneg_left h0 hopt_pos
    have hopt_div : opt / (Fintype.card ι : ℝ) ≤ D ^ 2 :=
      optObj_div_card_le_effRadius x isAdmissibleLoss_sq cStar fun _ ↦ Set.mem_univ _
    have hη_sq : η ^ 2 ≤ ((δ + δApprox) / (cQg * balanceCoeff cStar)) * D ^ 2 := by
      have hden_pos : 0 < cQg * balanceCoeff cStar := mul_pos hqg_pos hcb
      have h1 : η ^ 2 ≤ ((δ + δApprox) / (cQg * balanceCoeff cStar)) *
          (opt / (Fintype.card ι : ℝ)) := by
        rw [div_mul_div_comm, le_div_iff₀ (mul_pos hden_pos hn)]; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left hopt_div (div_nonneg hδsum_nn hden_pos.le))
    have hD_nn : 0 ≤ D := effRadius_nonneg x cStar θStar
    have hrhs_nn : 0 ≤ (D / Real.sqrt (cQg * balanceCoeff cStar)) * Real.sqrt (δ + δApprox) := by
      positivity
    have hrhs_sq :
        ((D / Real.sqrt (cQg * balanceCoeff cStar)) * Real.sqrt (δ + δApprox)) ^ 2 =
          ((δ + δApprox) / (cQg * balanceCoeff cStar)) * D ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt (mul_pos hqg_pos hcb).le, Real.sq_sqrt hδsum_nn]
      ring
    nlinarith [sq_nonneg (η - (D / Real.sqrt (cQg * balanceCoeff cStar)) * Real.sqrt (δ + δApprox))]

/-- Shrunk-neighborhood version of **Proposition 5.4(i) (`B.tex:304`)**: in the separable regime
$\gamma > 0$, any neighborhood $\mathcal{U} \in \mathcal{N}(\theta^*)$ satisfying local quadratic
growth shrinks to a sub-neighborhood $\mathcal{U}' \subseteq \mathcal{U}$ on which matched
candidate prototypes automatically satisfy $\eta < \gamma / 2$ and the $k$-means displacement bound.
-/
theorem kmeans_disp_control_shrink {ι κ E : Type*} [Fintype ι] [Nonempty ι] [Fintype κ]
    [Nontrivial κ] [DecidableEq κ] [NormedAddCommGroup E]
    {x : ι → E} {cStar : ι → κ} {θStar : κ → E} {cQg δApprox : ℝ} {U : Set (κ → E)}
    (hqg : HasLocalQuadraticGrowth x cStar θStar cQg U)
    (hγ : 0 < geomMargin x cStar θStar)
    (hcb : 0 < balanceCoeff cStar)
    (hδapprox_nonneg : 0 ≤ δApprox)
    (happrox : clusteringObj x (fun r ↦ r ^ 2) cStar θStar =
      (1 + δApprox) * optObj κ x (fun r ↦ r ^ 2) Set.univ) :
    ∃ U' ⊆ U, HasLocalQuadraticGrowth x cStar θStar cQg U' ∧
      ∀ (cHat : ι → κ) (θHat : κ → E) (π : Equiv.Perm κ) (δ : ℝ),
        (∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar) →
        θHat ∘ π ∈ U' →
        clusteringObj x (fun r ↦ r ^ 2) cHat θHat ≤
          (1 + δ) * optObj κ x (fun r ↦ r ^ 2) Set.univ →
        protoDisp θHat θStar < geomMargin x cStar θStar / 2 ∧
        protoDisp θHat θStar ≤
          (effRadius x cStar θStar / Real.sqrt (cQg * balanceCoeff cStar)) *
            Real.sqrt (δ + δApprox) := by
  obtain ⟨U', hsub, hqg', hball⟩ := hasLocalQuadraticGrowth_shrink hqg hγ
  refine ⟨U', hsub, hqg', fun cHat θHat π δ hπ hU' hgap ↦ ?_⟩
  have hη : protoDisp θHat θStar < geomMargin x cStar θStar / 2 := by
    obtain ⟨j₁, _, hj₁⟩ := Finset.exists_mem_eq_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset κ).Nonempty)
      (fun j : κ ↦ dist (θHat j) (θStar (π.symm j)))
    have hle : protoDisp θHat θStar ≤ dist (θHat j₁) (θStar (π.symm j₁)) := by
      refine protoDisp_le_of_perm θHat θStar π.symm fun j ↦ ?_
      have hsup := Finset.le_sup'
        (fun l : κ ↦ dist (θHat l) (θStar (π.symm l))) (Finset.mem_univ j)
      exact hj₁ ▸ hsup
    have hlt := hball (θHat ∘ π) hU' (π.symm j₁)
    exact hle.trans_lt (by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hlt)
  exact ⟨hη, kmeans_disp_control hqg' hπ hU' hη hcb hδapprox_nonneg hgap happrox⟩

private lemma centroid_eq_inv_card_smul_sum {ι E : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset ι} (hs : s.Nonempty) (x : ι → E) :
    s.centroid ℝ x = (s.card : ℝ)⁻¹ • ∑ i ∈ s, x i := by
  simpa only [vsub_eq_sub, sub_zero] using s.centroid_vsub_eq_smul_sum_vsub ℝ (p := x) hs (0 : E)

private lemma counterexample_kmeans_nat_bound :
    ∀ a b : Fin 8, a.val + b.val < 14 →
      14 * (1 + a.val + b.val) * (14 - a.val - b.val) ≤
        (16 * a.val + 36 * b.val + 4 * a.val * b.val) * (14 - a.val - b.val) +
          4 * (7 - a.val) * (7 - b.val) * (1 + a.val + b.val) := by
  decide

/-- Counterexample showing that the unguarded $k$-means prototype displacement bound fails without
the small-displacement locality condition $\eta < \gamma / 2$: on a 15-point real dataset with
$k = 2$, $\gamma = 3 > 0$, $D_{\mathrm{eff}} = 1$, $c_b = 1 / 15$, and global quadratic growth
($c_{\mathrm{qg}} = 1$, $\mathcal{U} = \mathrm{Set.univ}$), there exist two globally optimal
solutions ($\delta = \delta_{\mathrm{approx}} = 0$, $\mathsf{OPT}_{15} = 14$) with prototype
displacement $\eta = 7 / 2 > 0$. -/
theorem counterexample_prop_eta_control_kmeans :
    ∃ (x : Fin 15 → ℝ) (cStar cHat : Fin 15 → Fin 2) (θStar θHat : Fin 2 → ℝ),
      effRadius x cStar θStar = 1 ∧
      protoSep θStar = 5 ∧
      geomMargin x cStar θStar = 3 ∧
      balanceCoeff cStar = 1 / 15 ∧
      HasLocalQuadraticGrowth x cStar θStar 1 Set.univ ∧
      optObj (Fin 2) x (fun r ↦ r ^ 2) Set.univ = 14 ∧
      clusteringObj x (fun r ↦ r ^ 2) cStar θStar = 14 ∧
      clusteringObj x (fun r ↦ r ^ 2) cHat θHat = 14 ∧
      protoDisp θHat θStar = 7 / 2 ∧
      ∀ C : ℝ, ¬ (protoDisp θHat θStar ≤
        C * effRadius x cStar θStar * Real.sqrt (0 + 0)) := by
  let x : Fin 15 → ℝ := fun i ↦ if i.val = 0 then 0 else if i.val ≤ 7 then 4 else 6
  let cStar : Fin 15 → Fin 2 := fun i ↦ if i.val = 0 then 0 else 1
  let cHat : Fin 15 → Fin 2 := fun i ↦ if i.val ≤ 7 then 0 else 1
  let θStar : Fin 2 → ℝ := ![0, 5]
  let θHat : Fin 2 → ℝ := ![7 / 2, 6]
  let S₄ : Finset (Fin 15) := Finset.univ.filter fun i ↦ 1 ≤ i.val ∧ i.val ≤ 7
  let S₆ : Finset (Fin 15) := Finset.univ.filter fun i ↦ 8 ≤ i.val
  have hS₄_card : S₄.card = 7 := by decide
  have hS₆_card : S₆.card = 7 := by decide
  have hsum_split : ∀ f : Fin 15 → ℝ,
      ∑ i : Fin 15, f i = f 0 + (∑ i ∈ S₄, f i) + (∑ i ∈ S₆, f i) := by
    intro f
    have hunion : (Finset.univ : Finset (Fin 15)) = ({0} ∪ S₄) ∪ S₆ := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
        S₄, S₆, true_and, true_iff]
      omega
    have hd1 : Disjoint ({0} : Finset (Fin 15)) S₄ := by decide
    have hd2 : Disjoint (({0} : Finset (Fin 15)) ∪ S₄) S₆ := by decide
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton]
  have hfin2 : ∀ j : Fin 2, j = 0 ∨ j = 1 := fun j ↦ by fin_cases j <;> simp
  have hrad : effRadius x cStar θStar = 1 := by
    refine le_antisymm ?_ ?_
    · rw [effRadius_le_iff]; intro i; dsimp only [x, cStar]
      split_ifs <;> simp [θStar, Real.dist_eq] <;> norm_num
    · have h1 := dist_le_effRadius x cStar θStar 1
      have hd1 : dist (x 1) (θStar (cStar 1)) = 1 := by
        simp [x, cStar, θStar, Real.dist_eq]; norm_num
      linarith
  have hsep : protoSep θStar = 5 := by
    refine le_antisymm ?_ ?_
    · have h1 := protoSep_le θStar (by decide : (0 : Fin 2) ≠ 1)
      have hd : dist (θStar 0) (θStar 1) = 5 := by simp [θStar]
      linarith
    · rw [le_protoSep_iff]; intro j l hne
      fin_cases j <;> fin_cases l
      · exact absurd rfl hne
      · simp [θStar]
      · simp [θStar]
      · exact absurd rfl hne
  have hmargin : geomMargin x cStar θStar = 3 := by rw [geomMargin_def, hsep, hrad]; norm_num
  have hfib0 : clusterFiber cStar 0 = {0} := by
    ext i; rw [mem_clusterFiber_iff, Finset.mem_singleton]; dsimp only [cStar]
    split_ifs with h
    · exact ⟨fun _ ↦ Fin.ext h, fun _ ↦ rfl⟩
    · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hi ↦ absurd (congrArg Fin.val hi) h⟩
  have hfib1 : clusterFiber cStar 1 = S₄ ∪ S₆ := by
    ext i; rw [mem_clusterFiber_iff, Finset.mem_union]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₄, S₆, cStar]
    split_ifs with h
    · exact ⟨fun h1 ↦ absurd h1 (by decide), fun h2 ↦ by omega⟩
    · exact ⟨fun _ ↦ by omega, fun _ ↦ rfl⟩
  have hd46 : Disjoint S₄ S₆ := by decide
  have hcard0 : (clusterFiber cStar 0).card = 1 := by rw [hfib0, Finset.card_singleton]
  have hcard1 : (clusterFiber cStar 1).card = 14 := by
    rw [hfib1, Finset.card_union_of_disjoint hd46, hS₄_card, hS₆_card]
  have hcb : balanceCoeff cStar = 1 / 15 := by
    refine le_antisymm ?_ ?_
    · have h0 := balanceCoeff_le cStar 0
      rw [hcard0, Fintype.card_fin] at h0; norm_num at h0 ⊢; exact h0
    · rw [balanceCoeff_def, Finset.le_inf'_iff]; intro j _
      rcases hfin2 j with rfl | rfl
      · rw [hcard0, Fintype.card_fin]; norm_num
      · rw [hcard1, Fintype.card_fin]; norm_num
  have hqg : HasLocalQuadraticGrowth x cStar θStar 1 Set.univ := by
    refine hasLocalQuadraticGrowth_of_empirical_means (fun j ↦ ?_) (fun j ↦ ?_)
    · rcases hfin2 j with rfl | rfl
      · rw [hfib0]; exact Finset.singleton_nonempty 0
      · rw [hfib1]; exact ⟨1, Finset.mem_union_left S₆ (by decide)⟩
    · rcases hfin2 j with rfl | rfl
      · rw [hfib0, Finset.centroid_singleton]; simp [x, θStar]
      · have hne1 : (clusterFiber cStar 1).Nonempty := by
          rw [hfib1]; exact ⟨1, Finset.mem_union_left S₆ (by decide)⟩
        rw [centroid_eq_inv_card_smul_sum hne1, hcard1, hfib1, Finset.sum_union hd46]
        have hs4 : ∑ i ∈ S₄, x i = 28 := by
          have hcongr : ∑ i ∈ S₄, x i = ∑ _i ∈ S₄, (4 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hi' := (Finset.mem_filter.mp hi).2
              simp [x, show i ≠ 0 from Fin.ne_of_val_ne (by omega), hi'.2]
          rw [hcongr, Finset.sum_const, hS₄_card, nsmul_eq_mul]; norm_num
        have hs6 : ∑ i ∈ S₆, x i = 42 := by
          have hcongr : ∑ i ∈ S₆, x i = ∑ _i ∈ S₆, (6 : ℝ) :=
            Finset.sum_congr rfl fun i hi ↦ by
              have hi' := (Finset.mem_filter.mp hi).2
              simp [x, show i ≠ 0 from Fin.ne_of_val_ne (by omega), show ¬ i.val ≤ 7 by omega]
          rw [hcongr, Finset.sum_const, hS₆_card, nsmul_eq_mul]; norm_num
        rw [hs4, hs6, smul_eq_mul]; simp [θStar]; norm_num
  have hobjStar : clusteringObj x (fun r ↦ r ^ 2) cStar θStar = 14 := by
    rw [clusteringObj_eq_sum, hsum_split]
    have h0 : (dist (x 0) (θStar (cStar 0))) ^ 2 = 0 := by simp [x, cStar, θStar]
    have hs4 : ∑ i ∈ S₄, (dist (x i) (θStar (cStar i))) ^ 2 = 7 := by
      have hcongr : ∑ i ∈ S₄, (dist (x i) (θStar (cStar i))) ^ 2 = ∑ _i ∈ S₄, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi' := (Finset.mem_filter.mp hi).2
          simp [x, cStar, θStar, Real.dist_eq, show i ≠ 0 from Fin.ne_of_val_ne (by omega), hi'.2]
          norm_num
      rw [hcongr, Finset.sum_const, hS₄_card, nsmul_eq_mul]; norm_num
    have hs6 : ∑ i ∈ S₆, (dist (x i) (θStar (cStar i))) ^ 2 = 7 := by
      have hcongr : ∑ i ∈ S₆, (dist (x i) (θStar (cStar i))) ^ 2 = ∑ _i ∈ S₆, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi' := (Finset.mem_filter.mp hi).2
          simp [x, cStar, θStar, Real.dist_eq, show i ≠ 0 from Fin.ne_of_val_ne (by omega),
            show ¬ i.val ≤ 7 by omega]
          norm_num
      rw [hcongr, Finset.sum_const, hS₆_card, nsmul_eq_mul]; norm_num
    linarith
  have hobjHat : clusteringObj x (fun r ↦ r ^ 2) cHat θHat = 14 := by
    rw [clusteringObj_eq_sum, hsum_split]
    have h0 : (dist (x 0) (θHat (cHat 0))) ^ 2 = 49 / 4 := by
      simp [x, cHat, θHat, Real.dist_eq]; norm_num
    have hs4 : ∑ i ∈ S₄, (dist (x i) (θHat (cHat i))) ^ 2 = 7 / 4 := by
      have hcongr : ∑ i ∈ S₄, (dist (x i) (θHat (cHat i))) ^ 2 = ∑ _i ∈ S₄, (1 / 4 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hi' := (Finset.mem_filter.mp hi).2
          simp [x, cHat, θHat, Real.dist_eq, show i ≠ 0 from Fin.ne_of_val_ne (by omega), hi'.2]
          norm_num
      rw [hcongr, Finset.sum_const, hS₄_card, nsmul_eq_mul]; norm_num
    have hs6 : ∑ i ∈ S₆, (dist (x i) (θHat (cHat i))) ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi' := (Finset.mem_filter.mp hi).2
      simp [x, cHat, θHat, show i ≠ 0 from Fin.ne_of_val_ne (by omega),
        show ¬ i.val ≤ 7 by omega]
    linarith
  have hopt : optObj (Fin 2) x (fun r ↦ r ^ 2) Set.univ = 14 := by
    refine le_antisymm ?_ ?_
    · exact (optObj_le x isAdmissibleLoss_sq cStar fun _ ↦ Set.mem_univ _).trans_eq hobjStar
    · rw [optObj_def]
      refine le_csInf ⟨clusteringObj x (fun r ↦ r ^ 2) cStar θStar,
        ⟨cStar, θStar, fun _ ↦ Set.mem_univ _, rfl⟩⟩ ?_
      rintro _ ⟨c, θ, _, rfl⟩
      set j₀ := c 0; set j₁ : Fin 2 := 1 - j₀
      have hne_j : ∀ j : Fin 2, j ≠ j₀ → j = j₁ := fun j hj ↦ by
        rcases hfin2 j₀ with h0 | h0 <;> rcases hfin2 j with h1 | h1 <;> simp_all [j₁]
      set μ₀ := θ j₀; set μ₁ := θ j₁
      set A := S₄.filter fun i ↦ c i = j₀; set A' := S₄.filter fun i ↦ ¬ c i = j₀
      set B := S₆.filter fun i ↦ c i = j₀; set B' := S₆.filter fun i ↦ ¬ c i = j₀
      have ha_le : A.card ≤ 7 := (Finset.card_filter_le S₄ _).trans_eq hS₄_card
      have hb_le : B.card ≤ 7 := (Finset.card_filter_le S₆ _).trans_eq hS₆_card
      have ha'_card : A'.card = 7 - A.card := by
        have hsum : A.card + A'.card = S₄.card := by
          simpa only [A, A', Finset.card_eq_sum_ones] using
            Finset.sum_filter_add_sum_filter_not S₄ (fun i ↦ c i = j₀) (fun _ ↦ 1)
        omega
      have hb'_card : B'.card = 7 - B.card := by
        have hsum : B.card + B'.card = S₆.card := by
          simpa only [B, B', Finset.card_eq_sum_ones] using
            Finset.sum_filter_add_sum_filter_not S₆ (fun i ↦ c i = j₀) (fun _ ↦ 1)
        omega
      have hsum4 : ∑ i ∈ S₄, (dist (x i) (θ (c i))) ^ 2 =
          (A.card : ℝ) * (4 - μ₀) ^ 2 + (A'.card : ℝ) * (4 - μ₁) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not S₄ (fun i ↦ c i = j₀)]; congr 1
        · calc ∑ i ∈ A, (dist (x i) (θ (c i))) ^ 2
              = ∑ _i ∈ A, (4 - μ₀) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
                  have h1 := (Finset.mem_filter.mp hi).1; have h2 := (Finset.mem_filter.mp hi).2
                  have hi' := (Finset.mem_filter.mp h1).2
                  simp [x, h2, μ₀, Real.dist_eq, sq_abs,
                    show i ≠ 0 from Fin.ne_of_val_ne (by omega), hi'.2]
            _ = (A.card : ℝ) * (4 - μ₀) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        · calc ∑ i ∈ A', (dist (x i) (θ (c i))) ^ 2
              = ∑ _i ∈ A', (4 - μ₁) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
                  have h1 := (Finset.mem_filter.mp hi).1
                  have h2 : c i = j₁ := hne_j (c i) (Finset.mem_filter.mp hi).2
                  have hi' := (Finset.mem_filter.mp h1).2
                  simp [x, h2, μ₁, Real.dist_eq, sq_abs,
                    show i ≠ 0 from Fin.ne_of_val_ne (by omega), hi'.2]
            _ = (A'.card : ℝ) * (4 - μ₁) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have hsum6 : ∑ i ∈ S₆, (dist (x i) (θ (c i))) ^ 2 =
          (B.card : ℝ) * (6 - μ₀) ^ 2 + (B'.card : ℝ) * (6 - μ₁) ^ 2 := by
        rw [← Finset.sum_filter_add_sum_filter_not S₆ (fun i ↦ c i = j₀)]; congr 1
        · calc ∑ i ∈ B, (dist (x i) (θ (c i))) ^ 2
              = ∑ _i ∈ B, (6 - μ₀) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
                  have h1 := (Finset.mem_filter.mp hi).1; have h2 := (Finset.mem_filter.mp hi).2
                  have hi' := (Finset.mem_filter.mp h1).2
                  simp [x, h2, μ₀, Real.dist_eq, sq_abs,
                    show i ≠ 0 from Fin.ne_of_val_ne (by omega), show ¬ i.val ≤ 7 by omega]
            _ = (B.card : ℝ) * (6 - μ₀) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
        · calc ∑ i ∈ B', (dist (x i) (θ (c i))) ^ 2
              = ∑ _i ∈ B', (6 - μ₁) ^ 2 := Finset.sum_congr rfl fun i hi ↦ by
                  have h1 := (Finset.mem_filter.mp hi).1
                  have h2 : c i = j₁ := hne_j (c i) (Finset.mem_filter.mp hi).2
                  have hi' := (Finset.mem_filter.mp h1).2
                  simp [x, h2, μ₁, Real.dist_eq, sq_abs,
                    show i ≠ 0 from Fin.ne_of_val_ne (by omega), show ¬ i.val ≤ 7 by omega]
            _ = (B'.card : ℝ) * (6 - μ₁) ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
      have h0 : (dist (x 0) (θ (c 0))) ^ 2 = μ₀ ^ 2 := by simp [x, μ₀, j₀, Real.dist_eq, sq_abs]
      rw [clusteringObj_eq_sum, hsum_split, h0, hsum4, hsum6]
      set a : ℝ := (A.card : ℝ); set b : ℝ := (B.card : ℝ)
      have hden0 : (0 : ℝ) < 1 + a + b := by positivity
      have hclust0 : (16 * a + 36 * b + 4 * a * b) / (1 + a + b) ≤
          μ₀ ^ 2 + a * (4 - μ₀) ^ 2 + b * (6 - μ₀) ^ 2 := by
        rw [div_le_iff₀ hden0]; nlinarith [sq_nonneg ((1 + a + b) * μ₀ - (4 * a + 6 * b))]
      by_cases hfull : A.card + B.card = 14
      · have ha7 : a = 7 := show (A.card : ℝ) = 7 from by exact_mod_cast (show A.card = 7 by omega)
        have hb7 : b = 7 := show (B.card : ℝ) = 7 from by exact_mod_cast (show B.card = 7 by omega)
        have hnn1 : 0 ≤ (A'.card : ℝ) * (4 - μ₁) ^ 2 + (B'.card : ℝ) * (6 - μ₁) ^ 2 := by
          positivity
        have hval : (16 * a + 36 * b + 4 * a * b) / (1 + a + b) = 112 / 3 := by
          rw [ha7, hb7]; norm_num
        linarith
      · have hlt14 : A.card + B.card < 14 := by omega
        have hA'_cast : (A'.card : ℝ) = 7 - a := by
          dsimp only [a]; rw [ha'_card, Nat.cast_sub ha_le]; norm_num
        have hB'_cast : (B'.card : ℝ) = 7 - b := by
          dsimp only [b]; rw [hb'_card, Nat.cast_sub hb_le]; norm_num
        have hden1 : (0 : ℝ) < 14 - a - b := by
          have : (A.card : ℝ) + (B.card : ℝ) < 14 := by exact_mod_cast hlt14
          dsimp only [a, b]; linarith
        have hclust1 : 4 * (7 - a) * (7 - b) / (14 - a - b) ≤
            (A'.card : ℝ) * (4 - μ₁) ^ 2 + (B'.card : ℝ) * (6 - μ₁) ^ 2 := by
          rw [hA'_cast, hB'_cast, div_le_iff₀ hden1]
          nlinarith [sq_nonneg ((7 - a) * (4 - μ₁) + (7 - b) * (6 - μ₁))]
        have hnat := counterexample_kmeans_nat_bound ⟨A.card, by omega⟩ ⟨B.card, by omega⟩ hlt14
        have hreal :
            14 * (1 + a + b) * (14 - a - b) ≤
              (16 * a + 36 * b + 4 * a * b) * (14 - a - b) +
                4 * (7 - a) * (7 - b) * (1 + a + b) := by
          have hsub1 : ((14 - A.card - B.card : ℕ) : ℝ) = 14 - a - b := by
            dsimp only [a, b]; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
          have hsubA : ((7 - A.card : ℕ) : ℝ) = 7 - a := by
            dsimp only [a]; rw [Nat.cast_sub ha_le]; norm_num
          have hsubB : ((7 - B.card : ℕ) : ℝ) = 7 - b := by
            dsimp only [b]; rw [Nat.cast_sub hb_le]; norm_num
          have hnatR : ((14 * (1 + A.card + B.card) * (14 - A.card - B.card) : ℕ) : ℝ) ≤
              (((16 * A.card + 36 * B.card + 4 * A.card * B.card) * (14 - A.card - B.card) +
                4 * (7 - A.card) * (7 - B.card) * (1 + A.card + B.card) : ℕ) : ℝ) := by
            exact_mod_cast hnat
          push_cast at hnatR; rw [hsub1, hsubA, hsubB] at hnatR; linarith
        have h14_le :
            14 ≤ (16 * a + 36 * b + 4 * a * b) / (1 + a + b) +
              4 * (7 - a) * (7 - b) / (14 - a - b) := by
          rw [div_add_div _ _ hden0.ne' hden1.ne', le_div_iff₀ (mul_pos hden0 hden1)]; linarith
        linarith
  have hdisp : protoDisp θHat θStar = 7 / 2 := by
    refine le_antisymm ?_ ?_
    · refine protoDisp_le_of_perm θHat θStar 1 fun j ↦ ?_
      fin_cases j <;> simp [θHat, θStar, Real.dist_eq]; norm_num
    · rw [protoDisp_def, Finset.le_inf'_iff]; intro π _
      have h0 : dist (θHat 0) (θStar (π 0)) ≤
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ dist (θHat j) (θStar (π j)) :=
        Finset.le_sup' (fun j : Fin 2 ↦ dist (θHat j) (θStar (π j))) (Finset.mem_univ 0)
      have h1 : dist (θHat 1) (θStar (π 1)) ≤
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ dist (θHat j) (θStar (π j)) :=
        Finset.le_sup' (fun j : Fin 2 ↦ dist (θHat j) (θStar (π j))) (Finset.mem_univ 1)
      rcases hfin2 (π 0) with hπ0 | hπ0
      · have hd : dist (θHat 0) (θStar (π 0)) = 7 / 2 := by
          rw [hπ0]; simp [θHat, θStar]
        linarith
      · have hπ1 : π 1 = 0 := by
          have hne : π 1 ≠ π 0 := fun h ↦ absurd (π.injective h) (by decide)
          rw [hπ0] at hne
          rcases hfin2 (π 1) with h' | h'
          · exact h'
          · exact absurd h' hne
        have hd : dist (θHat 1) (θStar (π 1)) = 6 := by
          rw [hπ1]; simp [θHat, θStar]
        linarith
  refine ⟨x, cStar, cHat, θStar, θHat, hrad, hsep, hmargin, hcb, hqg, hopt, hobjStar, hobjHat,
    hdisp, fun C hle ↦ ?_⟩
  rw [hdisp, hrad] at hle; norm_num at hle

end KMeansDisplacement

/-! ### Section 2: Repaired Proposition 5.4(ii) ($k$-Medoids) -/

section KMedoidsDisplacement

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [PseudoMetricSpace X]

/-- Profiled clustering objective $V(\theta) := \min_{\mathcal{C}} \mathcal{L}_n(\mathcal{C},
\theta)$ obtained by minimizing over all cluster assignments for a fixed prototype tuple $\theta$.
-/
noncomputable def profiledObj (x : ι → X) (g : ℝ → ℝ) (θ : κ → X) : ℝ :=
  sInf (Set.range fun c : ι → κ ↦ clusteringObj x g c θ)

/-- Unfolding identity for `profiledObj`. -/
lemma profiledObj_def (x : ι → X) (g : ℝ → ℝ) (θ : κ → X) :
    profiledObj x g θ = sInf (Set.range fun c : ι → κ ↦ clusteringObj x g c θ) := by
  rfl

/-- Every assignment upper-bounds `profiledObj`. -/
theorem profiledObj_le (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) (θ : κ → X) :
    profiledObj x g θ ≤ clusteringObj x g c θ := by
  rw [profiledObj_def]
  exact csInf_le (Set.finite_range _).bddBelow ⟨c, rfl⟩

/-- Existence of an optimal assignment attaining `profiledObj`. -/
theorem exists_assign_profiledObj [Nonempty κ] (x : ι → X) (g : ℝ → ℝ) (θ : κ → X) :
    ∃ c : ι → κ, profiledObj x g θ = clusteringObj x g c θ := by
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := Set.exists_min_image
    (Set.range fun c : ι → κ ↦ clusteringObj x g c θ) id (Set.finite_range _)
    (Set.range_nonempty _)
  rw [profiledObj_def]
  exact ⟨c, le_antisymm (csInf_le (Set.finite_range _).bddBelow ⟨c, rfl⟩)
    (le_csInf (Set.range_nonempty _) hc)⟩

/-- Lower-bound characterization of `profiledObj`. -/
theorem le_profiledObj_iff [Nonempty κ] (x : ι → X) (g : ℝ → ℝ) (θ : κ → X) (r : ℝ) :
    r ≤ profiledObj x g θ ↔ ∀ c : ι → κ, r ≤ clusteringObj x g c θ := by
  rw [profiledObj_def]
  constructor
  · intro h c
    exact h.trans (csInf_le (Set.finite_range _).bddBelow ⟨c, rfl⟩)
  · intro h
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨c, rfl⟩
    exact h c

/-- For an admissible loss and feasible prototypes $\theta \in \Theta^k$,
$\mathsf{OPT}_n \le V(\theta)$. -/
theorem optObj_le_profiledObj [Nonempty κ] (x : ι → X) {g : ℝ → ℝ} (hg : IsAdmissibleLoss g)
    {Θ : Set X} {θ : κ → X} (hθ : ∀ j : κ, θ j ∈ Θ) :
    optObj κ x g Θ ≤ profiledObj x g θ := by
  obtain ⟨c, hc⟩ := exists_assign_profiledObj x g θ
  rw [hc]; exact optObj_le x hg c hθ

/-- Minimal positive gap in the discrete profiled-objective landscape around $\theta^*$:
$\Delta_{\min} := \inf \{ |V(\theta) - V(\theta^*)| : \theta \in \Theta^k,\; V(\theta) \ne
V(\theta^*) \}$. -/
noncomputable def discreteGapMin (x : ι → X) (g : ℝ → ℝ) (Θ : Set X) (θStar : κ → X) : ℝ :=
  sInf {d : ℝ | ∃ θ : κ → X, (∀ j : κ, θ j ∈ Θ) ∧
    profiledObj x g θ ≠ profiledObj x g θStar ∧
    d = |profiledObj x g θ - profiledObj x g θStar|}

/-- Unfolding identity for `discreteGapMin`. -/
lemma discreteGapMin_def (x : ι → X) (g : ℝ → ℝ) (Θ : Set X) (θStar : κ → X) :
    discreteGapMin x g Θ θStar =
      sInf {d : ℝ | ∃ θ : κ → X, (∀ j : κ, θ j ∈ Θ) ∧
        profiledObj x g θ ≠ profiledObj x g θStar ∧
        d = |profiledObj x g θ - profiledObj x g θStar|} := by
  rfl

/-- The set of positive landscape gaps is bounded below by $0$. -/
lemma discreteGapMin_bddBelow (x : ι → X) (g : ℝ → ℝ) (Θ : Set X) (θStar : κ → X) :
    BddBelow {d : ℝ | ∃ θ : κ → X, (∀ j : κ, θ j ∈ Θ) ∧
      profiledObj x g θ ≠ profiledObj x g θStar ∧
      d = |profiledObj x g θ - profiledObj x g θStar|} := by
  refine ⟨0, ?_⟩; rintro _ ⟨_, _, _, rfl⟩; exact abs_nonneg _

/-- Every feasible tuple $\theta$ with $V(\theta) \ne V(\theta^*)$ upper-bounds
`discreteGapMin`. -/
theorem discreteGapMin_le (x : ι → X) (g : ℝ → ℝ) {Θ : Set X} {θ θStar : κ → X}
    (hθ : ∀ j : κ, θ j ∈ Θ) (hne : profiledObj x g θ ≠ profiledObj x g θStar) :
    discreteGapMin x g Θ θStar ≤ |profiledObj x g θ - profiledObj x g θStar| := by
  rw [discreteGapMin_def]
  exact csInf_le (discreteGapMin_bddBelow x g Θ θStar) ⟨θ, hθ, hne, rfl⟩

/-- Lower-bound characterization of `discreteGapMin` when at least one distinct profiled value
exists on $\Theta^k$. -/
theorem le_discreteGapMin (x : ι → X) (g : ℝ → ℝ) {Θ : Set X} {θStar : κ → X} {c : ℝ}
    (hne_ex : ∃ θ₀ : κ → X, (∀ j : κ, θ₀ j ∈ Θ) ∧ profiledObj x g θ₀ ≠ profiledObj x g θStar)
    (hc : ∀ θ : κ → X, (∀ j : κ, θ j ∈ Θ) → profiledObj x g θ ≠ profiledObj x g θStar →
      c ≤ |profiledObj x g θ - profiledObj x g θStar|) :
    c ≤ discreteGapMin x g Θ θStar := by
  rw [discreteGapMin_def]
  obtain ⟨θ₀, hθ₀, hne₀⟩ := hne_ex
  refine le_csInf ⟨|profiledObj x g θ₀ - profiledObj x g θStar|, ⟨θ₀, hθ₀, hne₀, rfl⟩⟩ ?_
  rintro _ ⟨θ, hθ, hne, rfl⟩
  exact hc θ hθ hne

/-- Positivity of `discreteGapMin` (`B.tex:428`): whenever $\Theta$ is finite and $\Theta^k$
contains at least one configuration with $V(\theta_0) \ne V(\theta^*)$, the landscape gap
$\Delta_{\min}$ is strictly positive. -/
theorem discreteGapMin_pos_of_finite (x : ι → X) (g : ℝ → ℝ) {Θ : Set X} {θStar : κ → X}
    (hΘ : Θ.Finite)
    (hne_ex : ∃ θ₀ : κ → X, (∀ j : κ, θ₀ j ∈ Θ) ∧ profiledObj x g θ₀ ≠ profiledObj x g θStar) :
    0 < discreteGapMin x g Θ θStar := by
  let S : Set (κ → X) := {θ : κ → X | ∀ j : κ, θ j ∈ Θ}
  have hS_fin : S.Finite := Set.Finite.pi' fun _ ↦ hΘ
  let D : Set ℝ := {d : ℝ | ∃ θ : κ → X, (∀ j : κ, θ j ∈ Θ) ∧
    profiledObj x g θ ≠ profiledObj x g θStar ∧
    d = |profiledObj x g θ - profiledObj x g θStar|}
  have hD_sub : D ⊆ (fun θ ↦ |profiledObj x g θ - profiledObj x g θStar|) '' S := by
    rintro d ⟨θ, hθ, _, rfl⟩
    exact ⟨θ, hθ, rfl⟩
  have hD_fin : D.Finite := (hS_fin.image _).subset hD_sub
  obtain ⟨θ₀, hθ₀, hne₀⟩ := hne_ex
  have hD_ne : D.Nonempty := ⟨|profiledObj x g θ₀ - profiledObj x g θStar|, ⟨θ₀, hθ₀, hne₀, rfl⟩⟩
  obtain ⟨dmin, hdmin, hmin⟩ := Set.exists_min_image D id hD_fin hD_ne
  rcases hdmin with ⟨θm, _, hnem, rfl⟩
  have hpos : 0 < |profiledObj x g θm - profiledObj x g θStar| := abs_sub_pos.mpr hnem
  exact hpos.trans_le (le_discreteGapMin x g ⟨θ₀, hθ₀, hne₀⟩ fun θ hθ hne ↦
    hmin _ ⟨θ, hθ, hne, rfl⟩)

/-- If $\Theta$ is finite, $V$ achieves $V(\theta^*)$ only on permutations of $\theta^*$, and
$\Theta^k$ contains at least one non-permutation tuple, then $\Delta_{\min} > 0$. -/
theorem discreteGapMin_pos_of_unique_minimizer (x : ι → X) (g : ℝ → ℝ) {Θ : Set X}
    {θStar : κ → X} (hΘ : Θ.Finite)
    (hne_perm : ∃ θ₀ : κ → X, (∀ j : κ, θ₀ j ∈ Θ) ∧ ∀ π : Equiv.Perm κ, θ₀ ≠ θStar ∘ π)
    (huniq : ∀ θ : κ → X, (∀ j : κ, θ j ∈ Θ) →
      profiledObj x g θ = profiledObj x g θStar → ∃ π : Equiv.Perm κ, θ = θStar ∘ π) :
    0 < discreteGapMin x g Θ θStar := by
  obtain ⟨θ₀, hθ₀, hnot⟩ := hne_perm
  refine discreteGapMin_pos_of_finite x g hΘ ⟨θ₀, hθ₀, fun heq ↦ ?_⟩
  obtain ⟨π, hπ⟩ := huniq θ₀ hθ₀ heq
  exact hnot π hπ

/-- Unconditional profiled-objective recovery for $k$-medoids: in the separable regime $\gamma > 0$,
whenever $(\delta + \delta_{\mathrm{approx}}) \mathsf{OPT}_n < \Delta_{\min}$, the candidate
prototype tuple $\hat{\theta}$ attains the exact same profiled objective value as $\theta^*$. -/
theorem kmedoids_profiledObj_eq_of_lt_discreteGapMin [Nonempty ι] [Nontrivial κ]
    {x : ι → X} {Θ : Set X} {cHat cStar : ι → κ} {θHat θStar : κ → X} {δ δApprox : ℝ}
    (hγ : 0 < geomMargin x cStar θStar)
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hθHat : ∀ j : κ, θHat j ∈ Θ)
    (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x id cHat θHat ≤ (1 + δ) * optObj κ x id Θ)
    (happrox : clusteringObj x id cStar θStar = (1 + δApprox) * optObj κ x id Θ)
    (hlt : (δ + δApprox) * optObj κ x id Θ < discreteGapMin x id Θ θStar) :
    profiledObj x id θHat = profiledObj x id θStar := by
  have hg : IsAdmissibleLoss id := isAdmissibleLoss_id
  have hopt_nn : 0 ≤ optObj κ x id Θ := optObj_nonneg x hg cStar hθStar
  have hopt_le_Vhat : optObj κ x id Θ ≤ profiledObj x id θHat :=
    optObj_le_profiledObj x hg hθHat
  have hVhat_le : profiledObj x id θHat ≤ (1 + δ) * optObj κ x id Θ :=
    (profiledObj_le x id cHat θHat).trans hgap
  have hVstar : profiledObj x id θStar = clusteringObj x id cStar θStar :=
    le_antisymm (profiledObj_le x id cStar θStar)
      ((le_profiledObj_iff x id θStar _).mpr (benchmark_voronoi_optimal hg hγ).2)
  have hVstar_sub : profiledObj x id θStar - optObj κ x id Θ = δApprox * optObj κ x id Θ := by
    rw [hVstar, happrox]; ring
  have hdiff_le : |profiledObj x id θHat - profiledObj x id θStar| ≤
      (δ + δApprox) * optObj κ x id Θ := by
    have h1 : 0 ≤ profiledObj x id θHat - optObj κ x id Θ := sub_nonneg.mpr hopt_le_Vhat
    have h2 : 0 ≤ profiledObj x id θStar - optObj κ x id Θ := by
      rw [hVstar_sub]; exact mul_nonneg hδapprox_nonneg hopt_nn
    have h3 : profiledObj x id θHat - optObj κ x id Θ ≤ δ * optObj κ x id Θ := by linarith
    have hsplit : profiledObj x id θHat - profiledObj x id θStar =
        (profiledObj x id θHat - optObj κ x id Θ) -
          (profiledObj x id θStar - optObj κ x id Θ) := by ring
    rw [hsplit]
    calc |(profiledObj x id θHat - optObj κ x id Θ) -
            (profiledObj x id θStar - optObj κ x id Θ)|
        ≤ |profiledObj x id θHat - optObj κ x id Θ| +
            |profiledObj x id θStar - optObj κ x id Θ| := abs_sub _ _
      _ = (profiledObj x id θHat - optObj κ x id Θ) +
            (profiledObj x id θStar - optObj κ x id Θ) := by
          rw [abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ (δ + δApprox) * optObj κ x id Θ := by linarith
  by_contra hne
  have hgap_le := discreteGapMin_le x id hθHat hne
  linarith

/-- Repaired **Proposition 5.4(ii) (`prop:eta_control`, `eq:eta-medoids-gap`,
`05-stability.tex:116-123`, `B.tex:407-450`)**: under permutation uniqueness of the $V(\theta^*)$
level set on $\Theta^k$, whenever $(\delta + \delta_{\mathrm{approx}}) \mathsf{OPT}_n <
\Delta_{\min}$, we obtain $\eta = 0$ and $\hat{\theta} = \theta^* \circ \pi$ for some permutation
$\pi \in \Pi_k$. -/
theorem kmedoids_disp_eq_zero {Y : Type*} [MetricSpace Y] [Nonempty ι] [Nontrivial κ]
    {x : ι → Y} {Θ : Set Y} {cHat cStar : ι → κ} {θHat θStar : κ → Y} {δ δApprox : ℝ}
    (hγ : 0 < geomMargin x cStar θStar)
    (hθStar : ∀ j : κ, θStar j ∈ Θ) (hθHat : ∀ j : κ, θHat j ∈ Θ)
    (hδapprox_nonneg : 0 ≤ δApprox)
    (hgap : clusteringObj x id cHat θHat ≤ (1 + δ) * optObj κ x id Θ)
    (happrox : clusteringObj x id cStar θStar = (1 + δApprox) * optObj κ x id Θ)
    (hlt : (δ + δApprox) * optObj κ x id Θ < discreteGapMin x id Θ θStar)
    (huniq : ∀ θ : κ → Y, (∀ j : κ, θ j ∈ Θ) →
      profiledObj x id θ = profiledObj x id θStar → ∃ π : Equiv.Perm κ, θ = θStar ∘ π) :
    protoDisp θHat θStar = 0 ∧ ∃ π : Equiv.Perm κ, θHat = θStar ∘ π := by
  have hV := kmedoids_profiledObj_eq_of_lt_discreteGapMin hγ hθStar hθHat hδapprox_nonneg
    hgap happrox hlt
  have hperm := huniq θHat hθHat hV
  exact ⟨(protoDisp_eq_zero_iff θHat θStar).mpr hperm, hperm⟩

private lemma profiledObj_fin2_eq_sum_min (x : ι → ℝ) (θ : Fin 2 → ℝ) :
    profiledObj x id θ = ∑ i : ι, min (dist (x i) (θ 0)) (dist (x i) (θ 1)) := by
  refine le_antisymm ?_ ?_
  · let c : ι → Fin 2 := fun i ↦ if dist (x i) (θ 0) ≤ dist (x i) (θ 1) then 0 else 1
    refine (profiledObj_le x id c θ).trans_eq ?_
    rw [clusteringObj_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [id, c]
    split_ifs with h
    · exact (min_eq_left h).symm
    · exact (min_eq_right (le_of_not_ge h)).symm
  · rw [le_profiledObj_iff]; intro c; rw [clusteringObj_eq_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    dsimp only [id]
    have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
    rcases hfin2 (c i) with hci | hci <;> rw [hci]
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Counterexample showing that the unguarded $k$-medoids exact prototype recovery claim fails
without uniqueness up to relabeling: on the 4-point real dataset $\{0, 1, 10, 11\}$ with
$\Theta = \{0, 1, 10, 11\}$ and $k = 2$, we have $\gamma = 8 > 0$, $\mathsf{OPT}_4 = 2$,
$\delta = \delta_{\mathrm{approx}} = 0$, and $\Delta_{\min} = 17 > 0$, yet the distinct optimal
medoid tuple $\hat{\theta} = (1, 11)$ has displacement $\eta = 1 \ne 0$. -/
theorem counterexample_prop_eta_control_kmedoids :
    ∃ (x : Fin 4 → ℝ) (Θ : Set ℝ) (cStar cHat : Fin 4 → Fin 2) (θStar θHat : Fin 2 → ℝ),
      Θ.Finite ∧
      (∀ j : Fin 2, θStar j ∈ Θ) ∧
      (∀ j : Fin 2, θHat j ∈ Θ) ∧
      effRadius x cStar θStar = 1 ∧
      protoSep θStar = 10 ∧
      geomMargin x cStar θStar = 8 ∧
      optObj (Fin 2) x id Θ = 2 ∧
      clusteringObj x id cStar θStar = 2 ∧
      clusteringObj x id cHat θHat = 2 ∧
      discreteGapMin x id Θ θStar = 17 ∧
      (0 + 0) * optObj (Fin 2) x id Θ < discreteGapMin x id Θ θStar ∧
      protoDisp θHat θStar = 1 := by
  let x : Fin 4 → ℝ := ![0, 1, 10, 11]
  let Θ : Set ℝ := {0, 1, 10, 11}
  let cStar : Fin 4 → Fin 2 := ![0, 0, 1, 1]
  let θStar : Fin 2 → ℝ := ![0, 10]
  let θHat : Fin 2 → ℝ := ![1, 11]
  have hfin : Θ.Finite := by
    simp only [Θ]; exact ((Set.finite_singleton _).insert _).insert _ |>.insert _
  have hθStar : ∀ j : Fin 2, θStar j ∈ Θ := fun j ↦ by fin_cases j <;> simp [θStar, Θ]
  have hθHat : ∀ j : Fin 2, θHat j ∈ Θ := fun j ↦ by fin_cases j <;> simp [θHat, Θ]
  have hfin2 : ∀ k : Fin 2, k = 0 ∨ k = 1 := fun k ↦ by fin_cases k <;> simp
  have hrad : effRadius x cStar θStar = 1 := by
    refine le_antisymm ?_ ?_
    · rw [effRadius_le_iff]; intro i; fin_cases i <;> simp [x, cStar, θStar, Real.dist_eq]
      norm_num
    · have h1 := dist_le_effRadius x cStar θStar 1
      have hd : dist (x 1) (θStar (cStar 1)) = 1 := by simp [x, cStar, θStar]
      linarith
  have hsep : protoSep θStar = 10 := by
    refine le_antisymm ?_ ?_
    · have h1 := protoSep_le θStar (by decide : (0 : Fin 2) ≠ 1)
      have hd : dist (θStar 0) (θStar 1) = 10 := by simp [θStar]
      linarith
    · rw [le_protoSep_iff]; intro j l hne; fin_cases j <;> fin_cases l
      · exact absurd rfl hne
      · simp [θStar]
      · simp [θStar]
      · exact absurd rfl hne
  have hmargin : geomMargin x cStar θStar = 8 := by rw [geomMargin_def, hsep, hrad]; norm_num
  have hobjStar : clusteringObj x id cStar θStar = 2 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_four]
    simp [x, cStar, θStar, Real.dist_eq]; norm_num
  have hobjHat : clusteringObj x id cStar θHat = 2 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_four]
    simp [x, cStar, θHat, Real.dist_eq]; norm_num
  have hprof_vals : ∀ θ : Fin 2 → ℝ, (∀ j : Fin 2, θ j ∈ Θ) →
      profiledObj x id θ = 2 ∨ profiledObj x id θ = 19 ∨
        profiledObj x id θ = 20 ∨ profiledObj x id θ = 22 := by
    intro θ hθ; rw [profiledObj_fin2_eq_sum_min, Fin.sum_univ_four]
    have h0 : θ 0 = 0 ∨ θ 0 = 1 ∨ θ 0 = 10 ∨ θ 0 = 11 := by simpa [Θ] using hθ 0
    have h1 : θ 1 = 0 ∨ θ 1 = 1 ∨ θ 1 = 10 ∨ θ 1 = 11 := by simpa [Θ] using hθ 1
    rcases h0 with h0 | h0 | h0 | h0 <;> rcases h1 with h1 | h1 | h1 | h1 <;>
      simp [x, h0, h1, Real.dist_eq] <;> norm_num
  have hVstar : profiledObj x id θStar = 2 := by
    rw [profiledObj_fin2_eq_sum_min, Fin.sum_univ_four]; simp [x, θStar, Real.dist_eq]; norm_num
  have hopt : optObj (Fin 2) x id Θ = 2 := by
    refine le_antisymm ?_ ?_
    · exact (optObj_le x isAdmissibleLoss_id cStar hθStar).trans_eq hobjStar
    · rw [optObj_def]
      refine le_csInf ⟨clusteringObj x id cStar θStar, ⟨cStar, θStar, hθStar, rfl⟩⟩ ?_
      rintro _ ⟨c, θ, hθ, rfl⟩
      have h1 := profiledObj_le x id c θ
      rcases hprof_vals θ hθ with h | h | h | h <;> linarith
  have hgapMin : discreteGapMin x id Θ θStar = 17 := by
    let θ₀ : Fin 2 → ℝ := ![0, 1]
    have hθ₀ : ∀ j : Fin 2, θ₀ j ∈ Θ := fun j ↦ by fin_cases j <;> simp [θ₀, Θ]
    have hV₀ : profiledObj x id θ₀ = 19 := by
      rw [profiledObj_fin2_eq_sum_min, Fin.sum_univ_four]; simp [x, θ₀, Real.dist_eq]; norm_num
    refine le_antisymm ?_ ?_
    · have hle := discreteGapMin_le x id (θ := θ₀) (θStar := θStar) hθ₀
        (by rw [hV₀, hVstar]; norm_num)
      rw [hV₀, hVstar] at hle; norm_num at hle; exact hle
    · refine le_discreteGapMin x id ⟨θ₀, hθ₀, by rw [hV₀, hVstar]; norm_num⟩ fun θ hθ hne ↦ ?_
      rw [hVstar] at hne ⊢
      rcases hprof_vals θ hθ with h | h | h | h
      · exact absurd h hne
      · rw [h]; norm_num
      · rw [h]; norm_num
      · rw [h]; norm_num
  have hdisp : protoDisp θHat θStar = 1 := by
    refine le_antisymm ?_ ?_
    · refine protoDisp_le_of_perm θHat θStar 1 fun j ↦ ?_
      fin_cases j <;> simp [θHat, θStar, Real.dist_eq]; norm_num
    · rw [protoDisp_def, Finset.le_inf'_iff]; intro π _
      have h0 : dist (θHat 0) (θStar (π 0)) ≤
          Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ dist (θHat j) (θStar (π j)) :=
        Finset.le_sup' (fun j : Fin 2 ↦ dist (θHat j) (θStar (π j))) (Finset.mem_univ 0)
      rcases hfin2 (π 0) with hπ0 | hπ0
      · have hd : dist (θHat 0) (θStar (π 0)) = 1 := by
          rw [hπ0]; simp [θHat, θStar]
        linarith
      · have hd : dist (θHat 0) (θStar (π 0)) = 9 := by
          rw [hπ0]; simp [θHat, θStar, Real.dist_eq]; norm_num
        linarith
  refine ⟨x, Θ, cStar, cStar, θStar, θHat, hfin, hθStar, hθHat, hrad, hsep, hmargin, hopt,
    hobjStar, hobjHat, hgapMin, ?_, hdisp⟩
  rw [hopt, hgapMin]; norm_num

end KMedoidsDisplacement

/-! ### Section 3: Non-Degenerate Intended-Domain Witness -/

section NonVacuity

private def dispWitnessX : Fin 6 → ℝ := ![-1, 0, 1, 19, 20, 21]
private def dispWitnessCStar : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]
private def dispWitnessCHatMed : Fin 6 → Fin 2 := ![1, 1, 1, 0, 0, 0]
private def dispWitnessThetaStar : Fin 2 → ℝ := ![0, 20]
private noncomputable def dispWitnessThetaHatKm : Fin 2 → ℝ := ![0, 20 + 1 / 2]
private def dispWitnessThetaHatMed : Fin 2 → ℝ := ![20, 0]
private def dispWitnessThetaSet : Set ℝ := Set.range dispWitnessX

private lemma dispWitness_fin2 (j : Fin 2) : j = 0 ∨ j = 1 := by fin_cases j <;> simp

private lemma dispWitness_mem_iff (r : ℝ) :
    r ∈ dispWitnessThetaSet ↔ r = -1 ∨ r = 0 ∨ r = 1 ∨ r = 19 ∨ r = 20 ∨ r = 21 := by
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [dispWitnessX]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
    · exact ⟨4, rfl⟩
    · exact ⟨5, rfl⟩

private lemma dispWitness_inj : Function.Injective dispWitnessX := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first | rfl | (dsimp only [dispWitnessX] at hij; norm_num [Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] at hij)

private lemma dispWitness_geom :
    effRadius dispWitnessX dispWitnessCStar dispWitnessThetaStar = 1 ∧
    protoSep dispWitnessThetaStar = 20 ∧
    geomMargin dispWitnessX dispWitnessCStar dispWitnessThetaStar = 18 ∧
    balanceCoeff dispWitnessCStar = 1 / 2 ∧
    HasLocalQuadraticGrowth dispWitnessX dispWitnessCStar dispWitnessThetaStar 1 Set.univ := by
  have hrad : effRadius dispWitnessX dispWitnessCStar dispWitnessThetaStar = 1 := by
    refine le_antisymm ((effRadius_le_iff _ _ _ _).mpr fun i ↦ ?_) ?_
    · fin_cases i <;> simp [dispWitnessX, dispWitnessCStar, dispWitnessThetaStar, Real.dist_eq] <;>
        norm_num
    · have h1 := dist_le_effRadius dispWitnessX dispWitnessCStar dispWitnessThetaStar 0
      have hd0 : dist (dispWitnessX 0) (dispWitnessThetaStar (dispWitnessCStar 0)) = 1 := by
        simp [dispWitnessX, dispWitnessCStar, dispWitnessThetaStar]
      linarith
  have hsep : protoSep dispWitnessThetaStar = 20 := by
    refine le_antisymm ((protoSep_le dispWitnessThetaStar
      (by decide : (0 : Fin 2) ≠ 1)).trans_eq (by simp [dispWitnessThetaStar]))
      ((le_protoSep_iff _ _).mpr fun j l hne ↦ ?_)
    fin_cases j <;> fin_cases l <;> first | exact absurd rfl hne | simp [dispWitnessThetaStar]
  have hγ : geomMargin dispWitnessX dispWitnessCStar dispWitnessThetaStar = 18 := by
    rw [geomMargin_def, hsep, hrad]; norm_num
  have hfib0 : clusterFiber dispWitnessCStar 0 = {0, 1, 2} := by
    ext i; fin_cases i <;> simp [dispWitnessCStar, mem_clusterFiber_iff]
  have hfib1 : clusterFiber dispWitnessCStar 1 = {3, 4, 5} := by
    ext i; fin_cases i <;> simp [dispWitnessCStar, mem_clusterFiber_iff]
  have hc0 : (clusterFiber dispWitnessCStar 0).card = 3 := by rw [hfib0]; decide
  have hc1 : (clusterFiber dispWitnessCStar 1).card = 3 := by rw [hfib1]; decide
  have hcb : balanceCoeff dispWitnessCStar = 1 / 2 := by
    refine le_antisymm
      ((balanceCoeff_le dispWitnessCStar 0).trans_eq (by rw [hc0, Fintype.card_fin]; norm_num))
      ?_
    rw [balanceCoeff_def, Finset.le_inf'_iff]; intro j _
    rcases dispWitness_fin2 j with rfl | rfl
    · rw [hc0, Fintype.card_fin]; norm_num
    · rw [hc1, Fintype.card_fin]; norm_num
  have hqg : HasLocalQuadraticGrowth dispWitnessX dispWitnessCStar
      dispWitnessThetaStar 1 Set.univ := by
    refine hasLocalQuadraticGrowth_of_empirical_means (fun j ↦ ?_) (fun j ↦ ?_)
    · rcases dispWitness_fin2 j with rfl | rfl
      · exact ⟨0, by rw [hfib0]; decide⟩
      · exact ⟨3, by rw [hfib1]; decide⟩
    · rcases dispWitness_fin2 j with rfl | rfl
      · rw [centroid_eq_inv_card_smul_sum ⟨0, by rw [hfib0]; decide⟩, hc0, hfib0]
        simp [dispWitnessX, dispWitnessThetaStar, smul_eq_mul]
      · rw [centroid_eq_inv_card_smul_sum ⟨3, by rw [hfib1]; decide⟩, hc1, hfib1]
        simp [dispWitnessX, dispWitnessThetaStar, smul_eq_mul]; norm_num
  exact ⟨hrad, hsep, hγ, hcb, hqg⟩

private lemma dispWitness_km :
    clusteringObj dispWitnessX (fun r ↦ r ^ 2) dispWitnessCStar dispWitnessThetaStar = 4 ∧
    clusteringObj dispWitnessX (fun r ↦ r ^ 2) dispWitnessCStar dispWitnessThetaHatKm = 19 / 4 ∧
    optObj (Fin 2) dispWitnessX (fun r ↦ r ^ 2) Set.univ = 4 ∧
    protoDisp dispWitnessThetaHatKm dispWitnessThetaStar = 1 / 2 := by
  have hkm_star :
      clusteringObj dispWitnessX (fun r ↦ r ^ 2) dispWitnessCStar dispWitnessThetaStar = 4 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_six]
    simp [dispWitnessX, dispWitnessCStar, dispWitnessThetaStar, Real.dist_eq]; norm_num
  have hkm_hat :
      clusteringObj dispWitnessX (fun r ↦ r ^ 2) dispWitnessCStar dispWitnessThetaHatKm =
        19 / 4 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_six]
    simp [dispWitnessX, dispWitnessCStar, dispWitnessThetaHatKm, Real.dist_eq]; norm_num
  have hkm_opt : optObj (Fin 2) dispWitnessX (fun r ↦ r ^ 2) Set.univ = 4 := by
    refine le_antisymm ((optObj_le dispWitnessX isAdmissibleLoss_sq dispWitnessCStar
      fun _ ↦ Set.mem_univ _).trans_eq hkm_star) ?_
    rw [optObj_def]
    refine le_csInf ⟨4, dispWitnessCStar, dispWitnessThetaStar, fun _ ↦ Set.mem_univ _,
      hkm_star.symm⟩ ?_
    rintro _ ⟨c, θ, _, rfl⟩
    rw [clusteringObj_eq_sum]
    by_cases hcross : ∃ a b : Fin 6, a.val < 3 ∧ 3 ≤ b.val ∧ c a = c b
    · obtain ⟨a, b, ha, hb, hab⟩ := hcross
      have hne : a ≠ b := Fin.ne_of_val_ne (by omega)
      have hsub : (dist (dispWitnessX a) (θ (c a))) ^ 2 +
          (dist (dispWitnessX b) (θ (c b))) ^ 2 ≤
          ∑ i : Fin 6, (dist (dispWitnessX i) (θ (c i))) ^ 2 := by
        have hle := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.subset_univ ({a, b} : Finset (Fin 6)))
          (fun i _ _ ↦ sq_nonneg (dist (dispWitnessX i) (θ (c i))))
        rwa [Finset.sum_pair hne] at hle
      have hgap_ab : (18 : ℝ) ≤ dist (dispWitnessX a) (dispWitnessX b) := by
        have hxa : dispWitnessX a ≤ 1 := by
          fin_cases a
          · change (-1 : ℝ) ≤ 1; norm_num
          · change (0 : ℝ) ≤ 1; norm_num
          · change (1 : ℝ) ≤ 1; norm_num
          all_goals exact absurd ha (by decide)
        have hxb : 19 ≤ dispWitnessX b := by
          fin_cases b
          · exact absurd hb (by decide)
          · exact absurd hb (by decide)
          · exact absurd hb (by decide)
          · change (19 : ℝ) ≤ 19; norm_num
          · change (19 : ℝ) ≤ 20; norm_num
          · change (19 : ℝ) ≤ 21; norm_num
        rw [Real.dist_eq, abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
      have htri : dist (dispWitnessX a) (dispWitnessX b) ≤
          dist (dispWitnessX a) (θ (c a)) + dist (dispWitnessX b) (θ (c b)) := by
        rw [← hab, dist_comm (dispWitnessX b) (θ (c a))]; exact dist_triangle _ _ _
      nlinarith [sq_nonneg (dist (dispWitnessX a) (θ (c a)) - dist (dispWitnessX b) (θ (c b)))]
    · push Not at hcross
      have h03 : c 0 ≠ c 3 := hcross 0 3 (by decide) (by decide)
      have hsame_lo : ∀ a : Fin 6, a.val < 3 → c a = c 0 := fun a ha ↦ by
        have ha3 := hcross a 3 ha (by decide)
        rcases dispWitness_fin2 (c a) with h1 | h1 <;>
          rcases dispWitness_fin2 (c 0) with h2 | h2 <;>
          rcases dispWitness_fin2 (c 3) with h3 | h3 <;> simp_all
      have hsame_hi : ∀ b : Fin 6, 3 ≤ b.val → c b = c 3 := fun b hb ↦ by
        have h0b := hcross 0 b (by decide) hb
        rcases dispWitness_fin2 (c b) with h1 | h1 <;>
          rcases dispWitness_fin2 (c 3) with h2 | h2 <;>
          rcases dispWitness_fin2 (c 0) with h0 | h0 <;> simp_all
      have hx0 : dispWitnessX 0 = -1 := rfl
      have hx1 : dispWitnessX 1 = 0 := rfl
      have hx2 : dispWitnessX 2 = 1 := rfl
      have hx3 : dispWitnessX 3 = 19 := rfl
      have hx4 : dispWitnessX 4 = 20 := rfl
      have hx5 : dispWitnessX 5 = 21 := rfl
      rw [Fin.sum_univ_six, hsame_lo 1 (by decide), hsame_lo 2 (by decide),
        hsame_hi 4 (by decide), hsame_hi 5 (by decide), hx0, hx1, hx2, hx3, hx4, hx5]
      simp only [Real.dist_eq, sq_abs]
      nlinarith [sq_nonneg (θ (c 0)), sq_nonneg (20 - θ (c 3))]
  have hη_km : protoDisp dispWitnessThetaHatKm dispWitnessThetaStar = 1 / 2 := by
    refine le_antisymm (protoDisp_le_of_perm dispWitnessThetaHatKm dispWitnessThetaStar 1
      fun j ↦ ?_) ?_
    · fin_cases j <;> simp [dispWitnessThetaHatKm, dispWitnessThetaStar]
    · rw [protoDisp_def, Finset.le_inf'_iff]; intro π _
      have h1 : dist (dispWitnessThetaHatKm 1) (dispWitnessThetaStar (π 1)) ≤
          Finset.univ.sup' Finset.univ_nonempty
            fun j : Fin 2 ↦ dist (dispWitnessThetaHatKm j) (dispWitnessThetaStar (π j)) :=
        Finset.le_sup'
          (fun j : Fin 2 ↦ dist (dispWitnessThetaHatKm j) (dispWitnessThetaStar (π j)))
          (Finset.mem_univ 1)
      rcases dispWitness_fin2 (π 1) with hπ1 | hπ1
      · have hd : dist (dispWitnessThetaHatKm 1) (dispWitnessThetaStar (π 1)) = 41 / 2 := by
          rw [hπ1]; simp [dispWitnessThetaHatKm, dispWitnessThetaStar]; norm_num
        linarith
      · have hd : dist (dispWitnessThetaHatKm 1) (dispWitnessThetaStar (π 1)) = 1 / 2 := by
          rw [hπ1]; simp [dispWitnessThetaHatKm, dispWitnessThetaStar]
        linarith
  exact ⟨hkm_star, hkm_hat, hkm_opt, hη_km⟩

private lemma dispWitness_med_profiled (θ : Fin 2 → ℝ)
    (hθ : ∀ j : Fin 2, θ j ∈ dispWitnessThetaSet) :
    (∃ π : Equiv.Perm (Fin 2), θ = dispWitnessThetaStar ∘ π) ∨
      5 ≤ profiledObj dispWitnessX id θ := by
  have hx0 : dispWitnessX 0 = -1 := rfl
  have hx1 : dispWitnessX 1 = 0 := rfl
  have hx2 : dispWitnessX 2 = 1 := rfl
  have hx3 : dispWitnessX 3 = 19 := rfl
  have hx4 : dispWitnessX 4 = 20 := rfl
  have hx5 : dispWitnessX 5 = 21 := rfl
  have hlow_or_high : ∀ r ∈ dispWitnessThetaSet,
      (r = -1 ∨ r = 0 ∨ r = 1) ∨ (r = 19 ∨ r = 20 ∨ r = 21) := by
    intro r hr; rcases (dispWitness_mem_iff r).mp hr with h | h | h | h | h | h <;> simp [h]
  have hcost_lo : ∀ r : ℝ, r = -1 ∨ r = 0 ∨ r = 1 →
      dist (dispWitnessX 0) r + dist (dispWitnessX 1) r + dist (dispWitnessX 2) r =
        if r = 0 then 2 else 3 := by
    intro r hr; rcases hr with rfl | rfl | rfl <;> simp [dispWitnessX, Real.dist_eq] <;> norm_num
  have hcost_hi : ∀ r : ℝ, r = 19 ∨ r = 20 ∨ r = 21 →
      dist (dispWitnessX 3) r + dist (dispWitnessX 4) r + dist (dispWitnessX 5) r =
        if r = 20 then 2 else 3 := by
    intro r hr; rcases hr with rfl | rfl | rfl <;> simp [dispWitnessX, Real.dist_eq] <;> norm_num
  have hmin_L : ∀ a b : ℝ, -1 ≤ a → a ≤ 1 → 19 ≤ b →
      min (dist (dispWitnessX 0) a) (dist (dispWitnessX 0) b) = dist (dispWitnessX 0) a ∧
      min (dist (dispWitnessX 1) a) (dist (dispWitnessX 1) b) = dist (dispWitnessX 1) a ∧
      min (dist (dispWitnessX 2) a) (dist (dispWitnessX 2) b) = dist (dispWitnessX 2) a := by
    intro a b ha1 ha2 hb1
    have hle : ∀ z : ℝ, -1 ≤ z → z ≤ 1 → dist z a ≤ dist z b := fun z hz1 hz2 ↦ by
      rw [Real.dist_eq, Real.dist_eq, abs_sub_comm z b]
      have h1 : |z - a| ≤ 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have h2 : 18 ≤ |b - z| := le_trans (by linarith) (le_abs_self _)
      linarith
    exact ⟨min_eq_left (hle _ (by linarith [hx0]) (by linarith [hx0])),
      min_eq_left (hle _ (by linarith [hx1]) (by linarith [hx1])),
      min_eq_left (hle _ (by linarith [hx2]) (by linarith [hx2]))⟩
  have hmin_H : ∀ a b : ℝ, a ≤ 1 → 19 ≤ b → b ≤ 21 →
      min (dist (dispWitnessX 3) a) (dist (dispWitnessX 3) b) = dist (dispWitnessX 3) b ∧
      min (dist (dispWitnessX 4) a) (dist (dispWitnessX 4) b) = dist (dispWitnessX 4) b ∧
      min (dist (dispWitnessX 5) a) (dist (dispWitnessX 5) b) = dist (dispWitnessX 5) b := by
    intro a b ha2 hb1 hb2
    have hle : ∀ z : ℝ, 19 ≤ z → z ≤ 21 → dist z b ≤ dist z a := fun z hz1 hz2 ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      have h1 : |z - b| ≤ 2 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
      have h2 : 18 ≤ |z - a| := le_trans (by linarith) (le_abs_self _)
      linarith
    exact ⟨min_eq_right (hle _ (by linarith [hx3]) (by linarith [hx3])),
      min_eq_right (hle _ (by linarith [hx4]) (by linarith [hx4])),
      min_eq_right (hle _ (by linarith [hx5]) (by linarith [hx5]))⟩
  rw [profiledObj_fin2_eq_sum_min, Fin.sum_univ_six]
  rcases hlow_or_high (θ 0) (hθ 0) with h0L | h0H <;>
    rcases hlow_or_high (θ 1) (hθ 1) with h1L | h1H
  · right
    have hbd : ∀ a b : ℝ, a ≤ 1 → b ≤ 1 → ∀ c : ℝ, 19 ≤ c →
        (18 : ℝ) ≤ min (dist c a) (dist c b) := fun a b ha hb c hc ↦
      le_min ((by rw [Real.dist_eq]; exact le_trans (by linarith) (le_abs_self _)))
        ((by rw [Real.dist_eq]; exact le_trans (by linarith) (le_abs_self _)))
    have ha0 : θ 0 ≤ 1 := by rcases h0L with h | h | h <;> linarith
    have ha1 : θ 1 ≤ 1 := by rcases h1L with h | h | h <;> linarith
    have h3 := hbd (θ 0) (θ 1) ha0 ha1 (dispWitnessX 3) (by linarith [hx3])
    have h4 := hbd (θ 0) (θ 1) ha0 ha1 (dispWitnessX 4) (by linarith [hx4])
    have h5 := hbd (θ 0) (θ 1) ha0 ha1 (dispWitnessX 5) (by linarith [hx5])
    linarith [le_min (dist_nonneg (x := dispWitnessX 0) (y := θ 0))
        (dist_nonneg (x := dispWitnessX 0) (y := θ 1)),
      le_min (dist_nonneg (x := dispWitnessX 1) (y := θ 0))
        (dist_nonneg (x := dispWitnessX 1) (y := θ 1)),
      le_min (dist_nonneg (x := dispWitnessX 2) (y := θ 0))
        (dist_nonneg (x := dispWitnessX 2) (y := θ 1))]
  · have h0_le : θ 0 ≤ 1 := by rcases h0L with h | h | h <;> linarith
    have h0_ge : -1 ≤ θ 0 := by rcases h0L with h | h | h <;> linarith
    have h1_ge : 19 ≤ θ 1 := by rcases h1H with h | h | h <;> linarith
    have h1_le : θ 1 ≤ 21 := by rcases h1H with h | h | h <;> linarith
    obtain ⟨hs0, hs1, hs2⟩ := hmin_L (θ 0) (θ 1) h0_ge h0_le h1_ge
    obtain ⟨hs3, hs4, hs5⟩ := hmin_H (θ 0) (θ 1) h0_le h1_ge h1_le
    have hcL := hcost_lo (θ 0) h0L; have hcH := hcost_hi (θ 1) h1H
    by_cases heq0 : θ 0 = 0 <;> by_cases heq1 : θ 1 = 20
    · exact Or.inl ⟨1, funext fun j ↦ by fin_cases j <;> simp [dispWitnessThetaStar, heq0, heq1]⟩
    · right; rw [hs0, hs1, hs2, hs3, hs4, hs5]
      simp only [heq0, heq1, ↓reduceIte] at hcL hcH ⊢; linarith
    · right; rw [hs0, hs1, hs2, hs3, hs4, hs5]
      simp only [heq0, heq1, ↓reduceIte] at hcL hcH ⊢; linarith
    · right; rw [hs0, hs1, hs2, hs3, hs4, hs5]
      simp only [heq0, heq1, ↓reduceIte] at hcL hcH ⊢; linarith
  · have h1_le : θ 1 ≤ 1 := by rcases h1L with h | h | h <;> linarith
    have h1_ge : -1 ≤ θ 1 := by rcases h1L with h | h | h <;> linarith
    have h0_ge : 19 ≤ θ 0 := by rcases h0H with h | h | h <;> linarith
    have h0_le : θ 0 ≤ 21 := by rcases h0H with h | h | h <;> linarith
    obtain ⟨hs0, hs1, hs2⟩ := hmin_L (θ 1) (θ 0) h1_ge h1_le h0_ge
    obtain ⟨hs3, hs4, hs5⟩ := hmin_H (θ 1) (θ 0) h1_le h0_ge h0_le
    have hcL := hcost_lo (θ 1) h1L; have hcH := hcost_hi (θ 0) h0H
    simp only [min_comm (dist _ (θ 0)) (dist _ (θ 1))]
    by_cases heq0 : θ 0 = 20 <;> by_cases heq1 : θ 1 = 0
    · exact Or.inl ⟨Equiv.swap 0 1,
        funext fun j ↦ by fin_cases j <;> simp [dispWitnessThetaStar, heq0, heq1]⟩
    · right; rw [hs0, hs1, hs2, hs3, hs4, hs5]
      simp only [heq0, heq1, ↓reduceIte] at hcL hcH ⊢; linarith
    · right; rw [hs0, hs1, hs2, hs3, hs4, hs5]
      simp only [heq0, heq1, ↓reduceIte] at hcL hcH ⊢; linarith
    · right; rw [hs0, hs1, hs2, hs3, hs4, hs5]
      simp only [heq0, heq1, ↓reduceIte] at hcL hcH ⊢; linarith
  · right
    have hbd : ∀ a b : ℝ, 19 ≤ a → 19 ≤ b → ∀ c : ℝ, c ≤ 1 →
        (18 : ℝ) ≤ min (dist c a) (dist c b) := fun a b ha hb c hc ↦
      le_min ((by rw [Real.dist_eq, abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)))
        ((by rw [Real.dist_eq, abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)))
    have ha0 : 19 ≤ θ 0 := by rcases h0H with h | h | h <;> linarith
    have ha1 : 19 ≤ θ 1 := by rcases h1H with h | h | h <;> linarith
    have h0' := hbd (θ 0) (θ 1) ha0 ha1 (dispWitnessX 0) (by linarith [hx0])
    have h1' := hbd (θ 0) (θ 1) ha0 ha1 (dispWitnessX 1) (by linarith [hx1])
    have h2' := hbd (θ 0) (θ 1) ha0 ha1 (dispWitnessX 2) (by linarith [hx2])
    linarith [le_min (dist_nonneg (x := dispWitnessX 3) (y := θ 0))
        (dist_nonneg (x := dispWitnessX 3) (y := θ 1)),
      le_min (dist_nonneg (x := dispWitnessX 4) (y := θ 0))
        (dist_nonneg (x := dispWitnessX 4) (y := θ 1)),
      le_min (dist_nonneg (x := dispWitnessX 5) (y := θ 0))
        (dist_nonneg (x := dispWitnessX 5) (y := θ 1))]

private lemma dispWitness_med :
    clusteringObj dispWitnessX id dispWitnessCStar dispWitnessThetaStar = 4 ∧
    clusteringObj dispWitnessX id dispWitnessCHatMed dispWitnessThetaHatMed = 4 ∧
    optObj (Fin 2) dispWitnessX id dispWitnessThetaSet = 4 ∧
    discreteGapMin dispWitnessX id dispWitnessThetaSet dispWitnessThetaStar = 1 ∧
    (∀ θ : Fin 2 → ℝ, (∀ j : Fin 2, θ j ∈ dispWitnessThetaSet) →
      profiledObj dispWitnessX id θ = profiledObj dispWitnessX id dispWitnessThetaStar →
        ∃ π : Equiv.Perm (Fin 2), θ = dispWitnessThetaStar ∘ π) := by
  have hθStar_Θ : ∀ j : Fin 2, dispWitnessThetaStar j ∈ dispWitnessThetaSet := fun j ↦ by
    fin_cases j <;> simp [dispWitnessThetaStar, dispWitness_mem_iff]
  have hmed_star : clusteringObj dispWitnessX id dispWitnessCStar dispWitnessThetaStar = 4 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_six]
    simp [dispWitnessX, dispWitnessCStar, dispWitnessThetaStar, Real.dist_eq]; norm_num
  have hmed_hat : clusteringObj dispWitnessX id dispWitnessCHatMed dispWitnessThetaHatMed = 4 := by
    rw [clusteringObj_eq_sum, Fin.sum_univ_six]
    simp [dispWitnessX, dispWitnessCHatMed, dispWitnessThetaHatMed, Real.dist_eq]; norm_num
  have hVstar_med : profiledObj dispWitnessX id dispWitnessThetaStar = 4 := by
    rw [profiledObj_fin2_eq_sum_min, Fin.sum_univ_six]
    simp [dispWitnessX, dispWitnessThetaStar, Real.dist_eq]; norm_num
  have hVperm : ∀ π : Equiv.Perm (Fin 2),
      profiledObj dispWitnessX id (dispWitnessThetaStar ∘ π) =
        profiledObj dispWitnessX id dispWitnessThetaStar := fun π ↦ by
    simp only [profiledObj_fin2_eq_sum_min]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases dispWitness_fin2 (π 0) with h0 | h0
    · have h1 : π 1 = 1 := by
        have hne := π.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        rcases dispWitness_fin2 (π 1) with h1' | h1'
        · exact absurd (h1'.trans h0.symm) hne
        · exact h1'
      simp [Function.comp_apply, h0, h1]
    · have h1 : π 1 = 0 := by
        have hne := π.injective.ne (by decide : (1 : Fin 2) ≠ 0)
        rcases dispWitness_fin2 (π 1) with h1' | h1'
        · exact h1'
        · exact absurd (h1'.trans h0.symm) hne
      simp [Function.comp_apply, h0, h1, min_comm]
  have hmed_opt : optObj (Fin 2) dispWitnessX id dispWitnessThetaSet = 4 := by
    refine le_antisymm ((optObj_le dispWitnessX isAdmissibleLoss_id dispWitnessCStar
      hθStar_Θ).trans_eq hmed_star) ?_
    rw [optObj_def]
    refine le_csInf ⟨4, dispWitnessCStar, dispWitnessThetaStar, hθStar_Θ, hmed_star.symm⟩ ?_
    rintro _ ⟨c, θ, hθ, rfl⟩
    have hle := profiledObj_le dispWitnessX id c θ
    rcases dispWitness_med_profiled θ hθ with ⟨π, rfl⟩ | hge
    · rw [hVperm π] at hle; linarith
    · linarith
  have huniq_med : ∀ θ : Fin 2 → ℝ, (∀ j : Fin 2, θ j ∈ dispWitnessThetaSet) →
      profiledObj dispWitnessX id θ = profiledObj dispWitnessX id dispWitnessThetaStar →
        ∃ π : Equiv.Perm (Fin 2), θ = dispWitnessThetaStar ∘ π := fun θ hθ heq ↦ by
    rcases dispWitness_med_profiled θ hθ with hperm | hge
    · exact hperm
    · linarith
  have hgapMin : discreteGapMin dispWitnessX id dispWitnessThetaSet dispWitnessThetaStar = 1 := by
    let θ₀ : Fin 2 → ℝ := ![1, 20]
    have hθ₀ : ∀ j : Fin 2, θ₀ j ∈ dispWitnessThetaSet := fun j ↦ by
      fin_cases j <;> simp [θ₀, dispWitness_mem_iff]
    have hV₀ : profiledObj dispWitnessX id θ₀ = 5 := by
      rw [profiledObj_fin2_eq_sum_min, Fin.sum_univ_six]
      simp [dispWitnessX, θ₀, Real.dist_eq]; norm_num
    refine le_antisymm ?_ ?_
    · have hle := discreteGapMin_le dispWitnessX id (θ := θ₀) (θStar := dispWitnessThetaStar)
        hθ₀ (by rw [hV₀, hVstar_med]; norm_num)
      rw [hV₀, hVstar_med] at hle; norm_num at hle; exact hle
    · refine le_discreteGapMin dispWitnessX id ⟨θ₀, hθ₀, by rw [hV₀, hVstar_med]; norm_num⟩
        fun θ hθ hne ↦ ?_
      rcases dispWitness_med_profiled θ hθ with ⟨π, rfl⟩ | hge
      · exact absurd (hVperm π) hne
      · rw [hVstar_med, abs_of_nonneg (by linarith)]; linarith
  exact ⟨hmed_star, hmed_hat, hmed_opt, hgapMin, huniq_med⟩

/-- Non-degenerate 6-point intended-domain witness in $\mathbb{R}$ ($n = 6$, $k = 2$,
$x = (-1, 0, 1, 19, 20, 21)$, $\Theta = S$, $D_{\mathrm{eff}} = 1$, $\gamma = 18$,
$c_b = 1 / 2$): jointly satisfies the empirical-mean growth condition, the repaired $k$-means
displacement bound `kmeans_disp_control` with $0 < \eta_{\mathrm{km}} < \gamma / 2$ and
$0 < \delta_{\mathrm{km}}$, and the repaired $k$-medoids recovery theorem `kmedoids_disp_eq_zero`
with $\Delta_{\min} = 1 > 0$, $0 < \delta_{\mathrm{med}}$, and $\eta_{\mathrm{med}} = 0$ even
for a label-swapped optimal solution. -/
theorem exists_nondegenerate_displacement_control :
    ∃ (x : Fin 6 → ℝ) (cStar cHatKm cHatMed : Fin 6 → Fin 2)
      (θStar θHatKm θHatMed : Fin 2 → ℝ) (Θ : Set ℝ) (δKm δMed : ℝ),
      Function.Injective x ∧
      Θ = Set.range x ∧ Θ.Finite ∧
      0 < effRadius x cStar θStar ∧
      0 < geomMargin x cStar θStar ∧
      0 < balanceCoeff cStar ∧
      HasLocalQuadraticGrowth x cStar θStar 1 Set.univ ∧
      0 < δKm ∧
      0 < protoDisp θHatKm θStar ∧
      protoDisp θHatKm θStar < geomMargin x cStar θStar / 2 ∧
      clusteringObj x (fun r ↦ r ^ 2) cHatKm θHatKm ≤
        (1 + δKm) * optObj (Fin 2) x (fun r ↦ r ^ 2) Set.univ ∧
      clusteringObj x (fun r ↦ r ^ 2) cStar θStar =
        (1 + 0) * optObj (Fin 2) x (fun r ↦ r ^ 2) Set.univ ∧
      protoDisp θHatKm θStar ≤
        (effRadius x cStar θStar / Real.sqrt (1 * balanceCoeff cStar)) * Real.sqrt (δKm + 0) ∧
      0 < δMed ∧
      0 < discreteGapMin x id Θ θStar ∧
      (∀ j : Fin 2, θStar j ∈ Θ) ∧
      (∀ j : Fin 2, θHatMed j ∈ Θ) ∧
      clusteringObj x id cHatMed θHatMed ≤ (1 + δMed) * optObj (Fin 2) x id Θ ∧
      clusteringObj x id cStar θStar = (1 + 0) * optObj (Fin 2) x id Θ ∧
      (δMed + 0) * optObj (Fin 2) x id Θ < discreteGapMin x id Θ θStar ∧
      (∀ θ : Fin 2 → ℝ, (∀ j : Fin 2, θ j ∈ Θ) →
        profiledObj x id θ = profiledObj x id θStar → ∃ π : Equiv.Perm (Fin 2), θ = θStar ∘ π) ∧
      θHatMed ≠ θStar ∧
      protoDisp θHatMed θStar = 0 := by
  obtain ⟨hrad, _, hγ, hcb, hqg⟩ := dispWitness_geom
  obtain ⟨hkm_star, hkm_hat, hkm_opt, hη_km⟩ := dispWitness_km
  obtain ⟨hmed_star, hmed_hat, hmed_opt, hgapMin, huniq_med⟩ := dispWitness_med
  have hΘ_fin : dispWitnessThetaSet.Finite := Set.finite_range dispWitnessX
  have hθStar_Θ : ∀ j : Fin 2, dispWitnessThetaStar j ∈ dispWitnessThetaSet := fun j ↦ by
    fin_cases j <;> simp [dispWitnessThetaStar, dispWitness_mem_iff]
  have hθHatMed_Θ : ∀ j : Fin 2, dispWitnessThetaHatMed j ∈ dispWitnessThetaSet := fun j ↦ by
    fin_cases j <;> simp [dispWitnessThetaHatMed, dispWitness_mem_iff]
  have hη_km_lt : protoDisp dispWitnessThetaHatKm dispWitnessThetaStar <
      geomMargin dispWitnessX dispWitnessCStar dispWitnessThetaStar / 2 := by
    rw [hη_km, hγ]; norm_num
  have hkm_disp_bound := kmeans_disp_control hqg
    (π := 1) (δ := 3 / 16) (fun j ↦ by
      rw [hη_km]; rcases dispWitness_fin2 j with rfl | rfl <;>
        simp [dispWitnessThetaHatKm, dispWitnessThetaStar])
    (Set.mem_univ _) hη_km_lt (by rw [hcb]; norm_num) le_rfl
    (by rw [hkm_hat, hkm_opt]; norm_num) (by rw [hkm_star, hkm_opt]; norm_num)
  have hmed_ne : dispWitnessThetaHatMed ≠ dispWitnessThetaStar := fun h ↦ by
    have := congrFun h 0; simp [dispWitnessThetaHatMed, dispWitnessThetaStar] at this
  have hmed_disp := (kmedoids_disp_eq_zero (cHat := dispWitnessCHatMed) (cStar := dispWitnessCStar)
    (θHat := dispWitnessThetaHatMed) (θStar := dispWitnessThetaStar) (δ := 1 / 8) (δApprox := 0)
    (by rw [hγ]; norm_num) hθStar_Θ hθHatMed_Θ le_rfl
    (by rw [hmed_hat, hmed_opt]; norm_num) (by rw [hmed_star, hmed_opt]; norm_num)
    (by rw [hmed_opt, hgapMin]; norm_num) huniq_med).1
  refine ⟨dispWitnessX, dispWitnessCStar, dispWitnessCStar, dispWitnessCHatMed,
    dispWitnessThetaStar, dispWitnessThetaHatKm, dispWitnessThetaHatMed,
    dispWitnessThetaSet, 3 / 16, 1 / 8, dispWitness_inj, rfl, hΘ_fin,
    by rw [hrad]; norm_num, by rw [hγ]; norm_num, by rw [hcb]; norm_num, hqg,
    by norm_num, by rw [hη_km]; norm_num, hη_km_lt,
    by rw [hkm_hat, hkm_opt]; norm_num, by rw [hkm_star, hkm_opt]; norm_num, hkm_disp_bound,
    by norm_num, by rw [hgapMin]; norm_num, hθStar_Θ, hθHatMed_Θ,
    by rw [hmed_hat, hmed_opt]; norm_num, by rw [hmed_star, hmed_opt]; norm_num,
    by rw [hmed_opt, hgapMin]; norm_num, huniq_med, hmed_ne, hmed_disp⟩

end NonVacuity

end Papers.arxiv_2604_07744
