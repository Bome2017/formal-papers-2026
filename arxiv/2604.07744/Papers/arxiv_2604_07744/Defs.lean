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

public import PaperLib.Statistics.Clustering.GeneralizedVoronoi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Core Definitions: Prototype Clustering Geometry, Hamming Distance, and Condition Number

Core definitions and API lemmas for the deterministic prototype-clustering framework of
Li and Cao (`arXiv:2604.07744v1`, Sections 2, 3.1, and Appendix B.1–B.2), built directly on
`ProbabilityTheory.indexedGenCVTEnergy`, `ProbabilityTheory.clusterFiber`, and
`ProbabilityTheory.classificationErrorRate` from `PaperLib.Statistics.Clustering`.

## Main declarations

- `Papers.arxiv_2604_07744.IsAdmissibleLoss`: nonnegativity on $[0, \infty)$, $g(0) = 0$,
  monotonicity, and continuity on $[0, \infty)$.
- `Papers.arxiv_2604_07744.uniformIncrement`: uniform loss increment $\Delta_g(\gamma; D)$.
- `Papers.arxiv_2604_07744.clusteringObj`, `Papers.arxiv_2604_07744.optObj`: cumulative
  prototype-clustering objective $\mathcal{L}_n$ and optimal value $\mathsf{OPT}_n$.
- `Papers.arxiv_2604_07744.effRadius`, `Papers.arxiv_2604_07744.protoSep`,
  `Papers.arxiv_2604_07744.geomMargin`, `Papers.arxiv_2604_07744.balanceCoeff`: benchmark
  geometric parameters $(D_{\mathrm{eff}}, \Delta_0, \gamma, c_b)$ and benchmark margin bounds.
- `Papers.arxiv_2604_07744.hammingDist`, `Papers.arxiv_2604_07744.hammingDist_triangle`:
  label-invariant Hamming distance / misclassification rate, overlap equivalences, and triangle
  inequality.
- `Papers.arxiv_2604_07744.protoDisp`, `Papers.arxiv_2604_07744.protoDisp_triangle`:
  permutation-aligned prototype displacement $\eta$.
- `Papers.arxiv_2604_07744.condNumber`, `Papers.arxiv_2604_07744.condNumber_scale_invariant`:
  clustering condition number $\kappa(g, \gamma, D_{\mathrm{eff}})$ and scale invariance.

## Source correspondence (`arXiv:2604.07744v1`)

- `\label{def:admissible_loss}` (`02-setup.tex:23-29`): `IsAdmissibleLoss`.
- `\label{def:increment}`, `\label{eq:uniform-increment}` (`02-setup.tex:41-46`):
  `uniformIncrement`.
- `\label{eq:Deff}`, `\label{eq:gamma-def}` (`02-setup.tex:73-90`):
  `effRadius`, `protoSep`, `geomMargin`, `balanceCoeff`.
- `\label{eq:benchmark-margin-ineq}`, `\label{eq:benchmark-margin-diff}` (`02-setup.tex:96-102`):
  `effRadius_add_geomMargin_le_dist`, `dist_add_geomMargin_le_dist`.
- `\label{def:misclassification}`,
  `\label{eq:ham_label_def}` (`02-setup.tex:164-178`, `05-stability.tex:135-138`, `B.tex:18-26`):
  `hammingDist`, `hammingDist_eq_one_sub_sup_overlap`, `hammingDist_eq_inf_sdiff`.
- `\label{def:condition_number}`, `\label{eq:kappa-def}` (`03-mainresult.tex:17-22`):
  `condNumber`.
- `\label{rem:scale-invariance}` (`03-mainresult.tex:37-40`): `condNumber_scale_invariant`.
- `\label{eq:eta-def}` (`03-mainresult.tex:55-57`): `protoDisp`.
- `\label{lem:ham_triangle}` (`B.tex:44-88`): `hammingDist_triangle`.

## Formalization Notes
None in the definitions and metric properties formalized in this module.
-/

public section

namespace Papers.arxiv_2604_07744

open scoped NNReal
open ProbabilityTheory

/-! ### Section 1: Admissible Losses and Uniform Loss Increment -/

section AdmissibleLoss

/-- An admissible clustering loss function $g : [0, \infty) \to [0, \infty)$ satisfies
$g(r) \ge 0$ for $r \ge 0$, $g(0) = 0$, and is non-decreasing and continuous on $[0, \infty)$. -/
def IsAdmissibleLoss (g : ℝ → ℝ) : Prop :=
  (∀ r, 0 ≤ r → 0 ≤ g r) ∧ g 0 = 0 ∧ MonotoneOn g (Set.Ici 0) ∧ ContinuousOn g (Set.Ici 0)

/-- Unfolding identity for `IsAdmissibleLoss`. -/
lemma isAdmissibleLoss_def (g : ℝ → ℝ) :
    IsAdmissibleLoss g =
      ((∀ r, 0 ≤ r → 0 ≤ g r) ∧ g 0 = 0 ∧ MonotoneOn g (Set.Ici 0) ∧
        ContinuousOn g (Set.Ici 0)) := by
  rfl

/-- Characterization of `IsAdmissibleLoss`. -/
@[simp, grind =]
lemma isAdmissibleLoss_iff (g : ℝ → ℝ) :
    IsAdmissibleLoss g ↔
      (∀ r, 0 ≤ r → 0 ≤ g r) ∧ g 0 = 0 ∧ MonotoneOn g (Set.Ici 0) ∧
        ContinuousOn g (Set.Ici 0) := by
  rfl

/-- An admissible loss is nonnegative on $[0, \infty)$. -/
lemma IsAdmissibleLoss.nonneg {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ g r :=
  hg.1 r hr

/-- An admissible loss vanishes at $0$. -/
lemma IsAdmissibleLoss.map_zero {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) : g 0 = 0 :=
  hg.2.1

/-- An admissible loss is non-decreasing on $[0, \infty)$. -/
lemma IsAdmissibleLoss.monotoneOn {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) :
    MonotoneOn g (Set.Ici 0) :=
  hg.2.2.1

/-- An admissible loss is continuous on $[0, \infty)$. -/
lemma IsAdmissibleLoss.continuousOn {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) :
    ContinuousOn g (Set.Ici 0) :=
  hg.2.2.2

/-- Monotonicity evaluation of an admissible loss on $[0, \infty)$. -/
lemma IsAdmissibleLoss.mono {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁)
    (hle : r₁ ≤ r₂) : g r₁ ≤ g r₂ :=
  hg.monotoneOn hr₁ (hr₁.trans hle) hle

/-- Uniform loss increment $\Delta_g(\gamma; D) := \inf_{0 \le r \le D} \{g(r + \gamma) - g(r)\}$.
-/
noncomputable def uniformIncrement (g : ℝ → ℝ) (γ D : ℝ) : ℝ :=
  sInf ((fun r ↦ g (r + γ) - g r) '' Set.Icc 0 D)

/-- Unfolding identity for `uniformIncrement`. -/
lemma uniformIncrement_def (g : ℝ → ℝ) (γ D : ℝ) :
    uniformIncrement g γ D = sInf ((fun r ↦ g (r + γ) - g r) '' Set.Icc 0 D) := by
  rfl

/-- For an admissible loss with $\gamma \ge 0$, the increment values on $[0, D]$ are bounded below
by $0$. -/
lemma uniformIncrement_bddBelow {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ D : ℝ} (hγ : 0 ≤ γ) :
    BddBelow ((fun r ↦ g (r + γ) - g r) '' Set.Icc 0 D) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  exact sub_nonneg.mpr (hg.mono hr.1 (by linarith))

/-- For an admissible loss and $0 \le r \le D$, $\Delta_g(\gamma; D) \le g(r + \gamma) - g(r)$. -/
theorem uniformIncrement_le {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ D r : ℝ} (hγ : 0 ≤ γ)
    (hr0 : 0 ≤ r) (hrD : r ≤ D) :
    uniformIncrement g γ D ≤ g (r + γ) - g r := by
  rw [uniformIncrement_def]
  exact csInf_le (uniformIncrement_bddBelow hg hγ) ⟨r, ⟨hr0, hrD⟩, rfl⟩

/-- Lower-bound characterization of `uniformIncrement` when $D \ge 0$. -/
theorem le_uniformIncrement {g : ℝ → ℝ} {γ D c : ℝ} (hD : 0 ≤ D)
    (hc : ∀ r ∈ Set.Icc 0 D, c ≤ g (r + γ) - g r) :
    c ≤ uniformIncrement g γ D := by
  rw [uniformIncrement_def]
  refine le_csInf ⟨g (0 + γ) - g 0, ⟨0, ⟨le_rfl, hD⟩, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  exact hc r hr

/-- Nonnegativity of `uniformIncrement` for an admissible loss with $\gamma \ge 0$ and $D \ge 0$. -/
theorem uniformIncrement_nonneg {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ D : ℝ} (hγ : 0 ≤ γ)
    (hD : 0 ≤ D) : 0 ≤ uniformIncrement g γ D :=
  le_uniformIncrement hD fun r hr ↦ sub_nonneg.mpr (hg.mono hr.1 (by linarith))

/-- For an admissible loss and $D \ge 0$, $\Delta_g(0; D) = 0$. -/
theorem uniformIncrement_zero {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {D : ℝ} (hD : 0 ≤ D) :
    uniformIncrement g 0 D = 0 := by
  refine le_antisymm ?_ (uniformIncrement_nonneg hg le_rfl hD)
  simpa using uniformIncrement_le hg le_rfl le_rfl hD

/-- Monotonicity of `uniformIncrement` in the margin argument $\gamma$. -/
theorem uniformIncrement_mono_left {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ₁ γ₂ D : ℝ}
    (hγ₁ : 0 ≤ γ₁) (hle : γ₁ ≤ γ₂) (hD : 0 ≤ D) :
    uniformIncrement g γ₁ D ≤ uniformIncrement g γ₂ D := by
  refine le_uniformIncrement hD fun r hr ↦ ?_
  have h1 : uniformIncrement g γ₁ D ≤ g (r + γ₁) - g r :=
    uniformIncrement_le hg hγ₁ hr.1 hr.2
  have h2 : g (r + γ₁) ≤ g (r + γ₂) := hg.mono (by linarith [hr.1]) (by linarith)
  linarith

/-- Antitonicity of `uniformIncrement` in the radius argument $D$. -/
theorem uniformIncrement_anti_right {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ D₁ D₂ : ℝ}
    (hγ : 0 ≤ γ) (hD₁ : 0 ≤ D₁) (hle : D₁ ≤ D₂) :
    uniformIncrement g γ D₂ ≤ uniformIncrement g γ D₁ :=
  le_uniformIncrement hD₁ fun _ hr ↦ uniformIncrement_le hg hγ hr.1 (hr.2.trans hle)

/-- Lipschitz comparison between increments at margins $\gamma$ and $\gamma - \eta$:
if $g$ is $L_g$-Lipschitz on $[0, D + \gamma]$, then
$\Delta_g(\gamma; D) \le \Delta_g(\gamma - \eta; D) + L_g \eta$. -/
theorem uniformIncrement_le_add_lipschitz {g : ℝ → ℝ} {L_g : ℝ≥0} {γ η D : ℝ}
    (hg : IsAdmissibleLoss g) (hLip : LipschitzOnWith L_g g (Set.Icc 0 (D + γ)))
    (hη0 : 0 ≤ η) (hη : η ≤ γ) (hD : 0 ≤ D) :
    uniformIncrement g γ D ≤ uniformIncrement g (γ - η) D + (L_g : ℝ) * η := by
  have hle : uniformIncrement g γ D - (L_g : ℝ) * η ≤ uniformIncrement g (γ - η) D := by
    refine le_uniformIncrement hD fun r hr ↦ ?_
    have hstep1 : uniformIncrement g γ D ≤ g (r + γ) - g r :=
      uniformIncrement_le hg (hη0.trans hη) hr.1 hr.2
    have hmem1 : r + γ ∈ Set.Icc 0 (D + γ) :=
      ⟨by linarith [hr.1, hη0.trans hη], by linarith [hr.2]⟩
    have hmem2 : r + (γ - η) ∈ Set.Icc 0 (D + γ) :=
      ⟨by linarith [hr.1, hη], by linarith [hr.2, hη0]⟩
    have hdist := hLip.dist_le_mul (r + γ) hmem1 (r + (γ - η)) hmem2
    rw [Real.dist_eq, Real.dist_eq,
      show r + γ - (r + (γ - η)) = η by ring, abs_of_nonneg hη0] at hdist
    have hdiff : g (r + γ) - g (r + (γ - η)) ≤ (L_g : ℝ) * η :=
      (le_abs_self _).trans hdist
    linarith
  linarith

/-- On $[0, D]$ with $D \ge 0$, $\Delta_g(\gamma; D) \le g(\gamma)$ for an admissible loss. -/
theorem uniformIncrement_le_apply {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ D : ℝ} (hγ : 0 ≤ γ)
    (hD : 0 ≤ D) : uniformIncrement g γ D ≤ g γ := by
  simpa [hg.map_zero] using uniformIncrement_le hg hγ le_rfl hD

end AdmissibleLoss

/-! ### Section 2: Prototype Clustering Objective and Optimal Value -/

section Objective

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [PseudoMetricSpace X]

/-- Cumulative prototype-clustering objective
$\mathcal{L}_n(\mathcal{C}, \theta) = \sum_{j=1}^k \sum_{i \in C_j} g(d(x_i, \theta_j))$,
defined directly via `ProbabilityTheory.indexedGenCVTEnergy`. -/
noncomputable def clusteringObj (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) (θ : κ → X) : ℝ :=
  indexedGenCVTEnergy (fun a b ↦ g (dist a b)) x c θ

/-- Unfolding identity for `clusteringObj`. -/
lemma clusteringObj_def (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) (θ : κ → X) :
    clusteringObj x g c θ = indexedGenCVTEnergy (fun a b ↦ g (dist a b)) x c θ := by
  rfl

/-- Evaluation of `clusteringObj` as a sum over all observations. -/
@[simp, grind =]
theorem clusteringObj_eq_sum (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) (θ : κ → X) :
    clusteringObj x g c θ = ∑ i : ι, g (dist (x i) (θ (c i))) := by
  rw [clusteringObj_def, indexedGenCVTEnergy_eq_sum_assign]

/-- Cluster-fiber form of `clusteringObj`:
$\mathcal{L}_n(\mathcal{C}, \theta) = \sum_j \sum_{i \in C_j} g(d(x_i, \theta_j))$. -/
theorem clusteringObj_eq_sum_clusterFiber (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) (θ : κ → X) :
    clusteringObj x g c θ = ∑ j : κ, ∑ i ∈ clusterFiber c j, g (dist (x i) (θ j)) := by
  rw [clusteringObj_def, indexedGenCVTEnergy_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [indexedGenClusterLoss_apply]

/-- Nonnegativity of `clusteringObj` for an admissible loss. -/
theorem clusteringObj_nonneg (x : ι → X) {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) (c : ι → κ)
    (θ : κ → X) : 0 ≤ clusteringObj x g c θ := by
  rw [clusteringObj_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦ hg.nonneg dist_nonneg

/-- Relabeling invariance of `clusteringObj`: permuting labels and prototypes together preserves
the objective value. -/
theorem clusteringObj_perm (x : ι → X) (g : ℝ → ℝ) (c : ι → κ) (θ : κ → X)
    (π : Equiv.Perm κ) :
    clusteringObj x g (π ∘ c) (θ ∘ π.symm) = clusteringObj x g c θ := by
  simp only [clusteringObj_eq_sum, Function.comp_apply, Equiv.symm_apply_apply]

end Objective

section OptObj

variable {ι X : Type*} [Fintype ι] [PseudoMetricSpace X]

/-- Optimal clustering objective value
$\mathsf{OPT}_n := \inf_{\mathcal{C}, \theta \in \Theta^k} \mathcal{L}_n(\mathcal{C}, \theta)$. -/
noncomputable def optObj (κ : Type*) [Fintype κ] [DecidableEq κ] (x : ι → X) (g : ℝ → ℝ)
    (Θ : Set X) : ℝ :=
  sInf {v : ℝ | ∃ (c : ι → κ) (θ : κ → X), (∀ j, θ j ∈ Θ) ∧ v = clusteringObj x g c θ}

/-- Unfolding identity for `optObj`. -/
lemma optObj_def (κ : Type*) [Fintype κ] [DecidableEq κ] (x : ι → X) (g : ℝ → ℝ) (Θ : Set X) :
    optObj κ x g Θ =
      sInf {v : ℝ | ∃ (c : ι → κ) (θ : κ → X), (∀ j, θ j ∈ Θ) ∧ v = clusteringObj x g c θ} := by
  rfl

/-- For an admissible loss, the set of feasible objective values is bounded below by $0$. -/
lemma optObj_bddBelow (κ : Type*) [Fintype κ] [DecidableEq κ] (x : ι → X) {g : ℝ → ℝ}
    (hg : IsAdmissibleLoss g) (Θ : Set X) :
    BddBelow
      {v : ℝ | ∃ (c : ι → κ) (θ : κ → X), (∀ j, θ j ∈ Θ) ∧ v = clusteringObj x g c θ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨c, θ, _, rfl⟩
  exact clusteringObj_nonneg x hg c θ

/-- Any feasible pair $(c, \theta)$ upper-bounds `optObj`. -/
theorem optObj_le {κ : Type*} [Fintype κ] [DecidableEq κ] (x : ι → X) {g : ℝ → ℝ}
    (hg : IsAdmissibleLoss g) {Θ : Set X} (c : ι → κ) {θ : κ → X} (hθ : ∀ j, θ j ∈ Θ) :
    optObj κ x g Θ ≤ clusteringObj x g c θ := by
  rw [optObj_def]
  exact csInf_le (optObj_bddBelow κ x hg Θ) ⟨c, θ, hθ, rfl⟩

/-- Nonnegativity of `optObj` for an admissible loss when at least one feasible clustering exists.
-/
theorem optObj_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ] (x : ι → X) {g : ℝ → ℝ}
    (hg : IsAdmissibleLoss g) {Θ : Set X} (c : ι → κ) {θ : κ → X} (hθ : ∀ j, θ j ∈ Θ) :
    0 ≤ optObj κ x g Θ := by
  rw [optObj_def]
  refine le_csInf ⟨clusteringObj x g c θ, ⟨c, θ, hθ, rfl⟩⟩ ?_
  rintro _ ⟨c', θ', _, rfl⟩
  exact clusteringObj_nonneg x hg c' θ'

end OptObj

/-! ### Section 3: Benchmark Geometry -/

section EffectiveRadius

variable {ι κ X : Type*} [Fintype ι] [Nonempty ι] [PseudoMetricSpace X]

/-- Effective benchmark cluster radius
$D_{\mathrm{eff}} := \max_{i \in [n]} d(x_i, \theta^*_{c^*(i)})$. -/
noncomputable def effRadius (x : ι → X) (cStar : ι → κ) (θStar : κ → X) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ dist (x i) (θStar (cStar i))

/-- Unfolding identity for `effRadius`. -/
lemma effRadius_def (x : ι → X) (cStar : ι → κ) (θStar : κ → X) :
    effRadius x cStar θStar =
      Finset.univ.sup' Finset.univ_nonempty fun i : ι ↦ dist (x i) (θStar (cStar i)) := by
  rfl

/-- Every point lies within distance `effRadius` of its benchmark prototype. -/
theorem dist_le_effRadius (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (i : ι) :
    dist (x i) (θStar (cStar i)) ≤ effRadius x cStar θStar := by
  rw [effRadius_def]
  exact Finset.le_sup' (fun i : ι ↦ dist (x i) (θStar (cStar i))) (Finset.mem_univ i)

/-- Nonnegativity of `effRadius`. -/
theorem effRadius_nonneg (x : ι → X) (cStar : ι → κ) (θStar : κ → X) :
    0 ≤ effRadius x cStar θStar := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact dist_nonneg.trans (dist_le_effRadius x cStar θStar i)

/-- Upper-bound characterization of `effRadius`. -/
theorem effRadius_le_iff (x : ι → X) (cStar : ι → κ) (θStar : κ → X) (R : ℝ) :
    effRadius x cStar θStar ≤ R ↔ ∀ i : ι, dist (x i) (θStar (cStar i)) ≤ R := by
  rw [effRadius_def, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_true_left]

/-- Equivalence with the nested cluster maximum
$\max_{j \in [k]} \max_{i \in C_j^*} d(x_i, \theta_j^*)$ when every benchmark cluster is nonempty.
-/
theorem effRadius_eq_sup_clusterFiber [Fintype κ] [Nonempty κ] [DecidableEq κ] (x : ι → X)
    (cStar : ι → κ) (θStar : κ → X) (hne : ∀ j : κ, (clusterFiber cStar j).Nonempty) :
    effRadius x cStar θStar =
      Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦
        (clusterFiber cStar j).sup' (hne j) fun i ↦ dist (x i) (θStar j) := by
  refine le_antisymm ?_ ?_
  · rw [effRadius_le_iff]
    intro i
    have hi : i ∈ clusterFiber cStar (cStar i) := (mem_clusterFiber_iff cStar (cStar i) i).mpr rfl
    exact (Finset.le_sup' (fun i' ↦ dist (x i') (θStar (cStar i))) hi).trans
      (Finset.le_sup' (fun j : κ ↦ (clusterFiber cStar j).sup' (hne j) fun i' ↦
        dist (x i') (θStar j)) (Finset.mem_univ (cStar i)))
  · rw [Finset.sup'_le_iff]
    intro j _
    rw [Finset.sup'_le_iff]
    intro i hi
    have hci : cStar i = j := (mem_clusterFiber_iff cStar j i).mp hi
    rw [← hci]
    exact dist_le_effRadius x cStar θStar i

/-- Benchmark objective upper bound
$\mathcal{L}_n(\mathcal{C}^*, \theta^*) \le n g(D_{\mathrm{eff}})$. -/
theorem clusteringObj_le_card_mul_effRadius [Fintype κ] [DecidableEq κ] (x : ι → X) {g : ℝ → ℝ}
    (hg : IsAdmissibleLoss g) (cStar : ι → κ) (θStar : κ → X) :
    clusteringObj x g cStar θStar ≤
      (Fintype.card ι : ℝ) * g (effRadius x cStar θStar) := by
  rw [clusteringObj_eq_sum]
  calc
    ∑ i : ι, g (dist (x i) (θStar (cStar i)))
        ≤ ∑ _i : ι, g (effRadius x cStar θStar) :=
          Finset.sum_le_sum fun i _ ↦ hg.mono dist_nonneg (dist_le_effRadius x cStar θStar i)
    _ = (Fintype.card ι : ℝ) * g (effRadius x cStar θStar) := by
          simp [Finset.sum_const, nsmul_eq_mul]

/-- Average optimal objective upper bound $\mathsf{OPT}_n / n \le g(D_{\mathrm{eff}})$ whenever
$\theta^*$ is feasible in $\Theta$. -/
theorem optObj_div_card_le_effRadius [Fintype κ] [DecidableEq κ] (x : ι → X) {g : ℝ → ℝ}
    (hg : IsAdmissibleLoss g) {Θ : Set X} (cStar : ι → κ) {θStar : κ → X}
    (hθ : ∀ j, θStar j ∈ Θ) :
    optObj κ x g Θ / (Fintype.card ι : ℝ) ≤ g (effRadius x cStar θStar) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hn, mul_comm]
  exact (optObj_le x hg cStar hθ).trans (clusteringObj_le_card_mul_effRadius x hg cStar θStar)

end EffectiveRadius

section PrototypeSeparation

variable {κ X : Type*} [Fintype κ] [Nontrivial κ] [PseudoMetricSpace X]

/-- Nonemptiness of the off-diagonal set of cluster label pairs when $k \ge 2$. -/
lemma offDiag_univ_nonempty : ((Finset.univ : Finset κ).offDiag).Nonempty := by
  obtain ⟨j₁, j₂, hne⟩ := exists_pair_ne κ
  exact ⟨(j₁, j₂), Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩⟩

/-- Minimum pairwise separation between distinct benchmark prototypes
$\Delta_0 := \min_{j \ne l} d(\theta_j^*, \theta_l^*)$. -/
noncomputable def protoSep (θStar : κ → X) : ℝ :=
  ((Finset.univ : Finset κ).offDiag).inf' offDiag_univ_nonempty
    fun p ↦ dist (θStar p.1) (θStar p.2)

/-- Unfolding identity for `protoSep`. -/
lemma protoSep_def (θStar : κ → X) :
    protoSep θStar =
      ((Finset.univ : Finset κ).offDiag).inf' offDiag_univ_nonempty
        fun p ↦ dist (θStar p.1) (θStar p.2) := by
  rfl

/-- Distinct benchmark prototypes are separated by at least `protoSep`. -/
theorem protoSep_le (θStar : κ → X) {j l : κ} (hne : j ≠ l) :
    protoSep θStar ≤ dist (θStar j) (θStar l) := by
  rw [protoSep_def]
  have hmem : (j, l) ∈ (Finset.univ : Finset κ).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ l, hne⟩
  exact Finset.inf'_le (fun p : κ × κ ↦ dist (θStar p.1) (θStar p.2)) hmem

/-- Nonnegativity of `protoSep`. -/
theorem protoSep_nonneg (θStar : κ → X) : 0 ≤ protoSep θStar := by
  rw [protoSep_def, Finset.le_inf'_iff]
  intro _ _
  exact dist_nonneg

/-- Lower-bound characterization of `protoSep`. -/
theorem le_protoSep_iff (θStar : κ → X) (r : ℝ) :
    r ≤ protoSep θStar ↔ ∀ j l : κ, j ≠ l → r ≤ dist (θStar j) (θStar l) := by
  rw [protoSep_def, Finset.le_inf'_iff]
  constructor
  · intro h j l hne
    have hmem : (j, l) ∈ (Finset.univ : Finset κ).offDiag :=
      Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ l, hne⟩
    exact h (j, l) hmem
  · rintro h ⟨j, l⟩ hp
    exact h j l (Finset.mem_offDiag.mp hp).2.2

/-- Geometric margin $\gamma := \Delta_0 - 2 D_{\mathrm{eff}}$. -/
noncomputable def geomMargin {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → X) (cStar : ι → κ)
    (θStar : κ → X) : ℝ :=
  protoSep θStar - 2 * effRadius x cStar θStar

/-- Unfolding identity for `geomMargin`. -/
lemma geomMargin_def {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → X) (cStar : ι → κ)
    (θStar : κ → X) :
    geomMargin x cStar θStar = protoSep θStar - 2 * effRadius x cStar θStar := by
  rfl

/-- Benchmark separation lower bound (`eq:benchmark-margin-ineq`): for $i \in C_j^*$ and $l \ne j$,
$d(x_i, \theta_l^*) \ge D_{\mathrm{eff}} + \gamma$. -/
theorem effRadius_add_geomMargin_le_dist {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → X)
    (cStar : ι → κ) (θStar : κ → X) {i : ι} {l : κ} (hne : l ≠ cStar i) :
    effRadius x cStar θStar + geomMargin x cStar θStar ≤ dist (x i) (θStar l) := by
  have hsep : protoSep θStar ≤ dist (θStar (cStar i)) (θStar l) :=
    protoSep_le θStar hne.symm
  have htri : dist (θStar (cStar i)) (θStar l) ≤
      dist (x i) (θStar (cStar i)) + dist (x i) (θStar l) := by
    rw [dist_comm (x i) (θStar (cStar i))]
    exact dist_triangle (θStar (cStar i)) (x i) (θStar l)
  have hrad : dist (x i) (θStar (cStar i)) ≤ effRadius x cStar θStar :=
    dist_le_effRadius x cStar θStar i
  rw [geomMargin_def]
  linarith

/-- Benchmark distance margin (`eq:benchmark-margin-diff`): for $i \in C_j^*$ and $l \ne j$,
$d(x_i, \theta_l^*) \ge d(x_i, \theta_j^*) + \gamma$. -/
theorem dist_add_geomMargin_le_dist {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → X)
    (cStar : ι → κ) (θStar : κ → X) {i : ι} {l : κ} (hne : l ≠ cStar i) :
    dist (x i) (θStar (cStar i)) + geomMargin x cStar θStar ≤ dist (x i) (θStar l) := by
  have h1 := effRadius_add_geomMargin_le_dist x cStar θStar hne
  have h2 := dist_le_effRadius x cStar θStar i
  linarith

end PrototypeSeparation

section BalanceCoefficient

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq κ]

/-- Balance coefficient $c_b := \min_{j \in [k]} |C_j^*| / n$. -/
noncomputable def balanceCoeff (cStar : ι → κ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦
    ((clusterFiber cStar j).card : ℝ) / (Fintype.card ι : ℝ)

/-- Unfolding identity for `balanceCoeff`. -/
lemma balanceCoeff_def (cStar : ι → κ) :
    balanceCoeff cStar =
      Finset.univ.inf' Finset.univ_nonempty fun j : κ ↦
        ((clusterFiber cStar j).card : ℝ) / (Fintype.card ι : ℝ) := by
  rfl

/-- Every benchmark cluster has proportion at least `balanceCoeff`. -/
theorem balanceCoeff_le (cStar : ι → κ) (j : κ) :
    balanceCoeff cStar ≤ ((clusterFiber cStar j).card : ℝ) / (Fintype.card ι : ℝ) := by
  rw [balanceCoeff_def]
  exact Finset.inf'_le
    (fun l : κ ↦ ((clusterFiber cStar l).card : ℝ) / (Fintype.card ι : ℝ)) (Finset.mem_univ j)

/-- Every benchmark cluster has cardinality at least $n \cdot c_b$. -/
theorem card_mul_balanceCoeff_le [Nonempty ι] (cStar : ι → κ) (j : κ) :
    (Fintype.card ι : ℝ) * balanceCoeff cStar ≤ ((clusterFiber cStar j).card : ℝ) := by
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have h := balanceCoeff_le cStar j
  rwa [le_div_iff₀ hn, mul_comm] at h

/-- Nonnegativity of `balanceCoeff`. -/
theorem balanceCoeff_nonneg (cStar : ι → κ) : 0 ≤ balanceCoeff cStar := by
  rw [balanceCoeff_def, Finset.le_inf'_iff]
  intro j _
  positivity

/-- Upper bound $c_b \le 1 / k$. -/
theorem balanceCoeff_le_inv_card [Nonempty ι] (cStar : ι → κ) :
    balanceCoeff cStar ≤ 1 / (Fintype.card κ : ℝ) := by
  have hk : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : (Fintype.card κ : ℝ) * balanceCoeff cStar ≤ 1 := by
    calc
      (Fintype.card κ : ℝ) * balanceCoeff cStar
          = ∑ _j : κ, balanceCoeff cStar := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j : κ, ((clusterFiber cStar j).card : ℝ) / (Fintype.card ι : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ balanceCoeff_le cStar j
      _ = (∑ j : κ, ((clusterFiber cStar j).card : ℝ)) / (Fintype.card ι : ℝ) := by
            rw [Finset.sum_div]
      _ = ((∑ j : κ, (clusterFiber cStar j).card : ℕ) : ℝ) / (Fintype.card ι : ℝ) := by
            rw [Nat.cast_sum]
      _ = 1 := by rw [sum_card_clusterFiber, div_self hn.ne']
  rwa [le_div_iff₀ hk, mul_comm]

end BalanceCoefficient

/-! ### Section 4: Label-Invariant Hamming Distance and Misclassification Rate -/

section HammingDistance

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Label-invariant Hamming distance / misclassification rate between two partitions
$d_{\mathrm{Ham}}(\mathcal{C}, \mathcal{C}') :=
\min_{\pi \in \Pi_k} \frac{1}{n} \sum_{i=1}^n \mathbf{1}\{c(i) \ne \pi(c'(i))\}$,
built on `ProbabilityTheory.classificationErrorRate`. -/
noncomputable def hammingDist (c₁ c₂ : ι → κ) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm κ)).inf' Finset.univ_nonempty fun π ↦
    classificationErrorRate Finset.univ c₁ (π ∘ c₂)

/-- Unfolding identity for `hammingDist`. -/
lemma hammingDist_def (c₁ c₂ : ι → κ) :
    hammingDist c₁ c₂ =
      (Finset.univ : Finset (Equiv.Perm κ)).inf' Finset.univ_nonempty fun π ↦
        classificationErrorRate Finset.univ c₁ (π ∘ c₂) := by
  rfl

/-- Every label permutation upper-bounds `hammingDist`. -/
theorem hammingDist_le_perm (c₁ c₂ : ι → κ) (π : Equiv.Perm κ) :
    hammingDist c₁ c₂ ≤ classificationErrorRate Finset.univ c₁ (π ∘ c₂) := by
  rw [hammingDist_def]
  exact Finset.inf'_le (fun σ : Equiv.Perm κ ↦ classificationErrorRate Finset.univ c₁ (σ ∘ c₂))
    (Finset.mem_univ π)

/-- Existence of a permutation attaining `hammingDist`. -/
theorem exists_perm_hammingDist (c₁ c₂ : ι → κ) :
    ∃ π : Equiv.Perm κ, hammingDist c₁ c₂ = classificationErrorRate Finset.univ c₁ (π ∘ c₂) := by
  rw [hammingDist_def]
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty :
    (Finset.univ : Finset (Equiv.Perm κ)).Nonempty)
    (fun σ : Equiv.Perm κ ↦ classificationErrorRate Finset.univ c₁ (σ ∘ c₂))
  exact ⟨π, hπ⟩

/-- Nonnegativity of `hammingDist`. -/
theorem hammingDist_nonneg (c₁ c₂ : ι → κ) : 0 ≤ hammingDist c₁ c₂ := by
  rw [hammingDist_def, Finset.le_inf'_iff]
  intro π _
  exact classificationErrorRate_nonneg Finset.univ c₁ (π ∘ c₂)

/-- Upper bound `hammingDist c₁ c₂ ≤ 1`. -/
theorem hammingDist_le_one (c₁ c₂ : ι → κ) : hammingDist c₁ c₂ ≤ 1 :=
  (hammingDist_le_perm c₁ c₂ 1).trans (classificationErrorRate_le_one Finset.univ c₁ _)

/-- Reflexivity: `hammingDist c c = 0`. -/
@[simp]
theorem hammingDist_self (c : ι → κ) : hammingDist c c = 0 := by
  refine le_antisymm ?_ (hammingDist_nonneg c c)
  have h1 := hammingDist_le_perm c c (1 : Equiv.Perm κ)
  have h0 : classificationErrorRate Finset.univ c ((1 : Equiv.Perm κ) ∘ c) = 0 := by
    simp [classificationErrorRate_apply]
  linarith

omit [Fintype κ] in
private lemma classificationErrorRate_perm_comm (c₁ c₂ : ι → κ) (π : Equiv.Perm κ) :
    classificationErrorRate Finset.univ c₁ (π ∘ c₂) =
      classificationErrorRate Finset.univ c₂ (π.symm ∘ c₁) := by
  simp only [classificationErrorRate_apply]
  have hset : (Finset.univ.filter fun i : ι ↦ c₁ i ≠ (π ∘ c₂) i) =
      (Finset.univ.filter fun i : ι ↦ c₂ i ≠ (π.symm ∘ c₁) i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, ne_eq]
    constructor <;> intro h heq
    · exact h (by rw [heq, Equiv.apply_symm_apply])
    · exact h (by rw [heq, Equiv.symm_apply_apply])
  rw [hset]

/-- Symmetry of `hammingDist`. -/
theorem hammingDist_comm (c₁ c₂ : ι → κ) : hammingDist c₁ c₂ = hammingDist c₂ c₁ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π, hπ⟩ := exists_perm_hammingDist c₂ c₁
    rw [hπ, classificationErrorRate_perm_comm]
    exact hammingDist_le_perm c₁ c₂ π.symm
  · obtain ⟨π, hπ⟩ := exists_perm_hammingDist c₁ c₂
    rw [hπ, classificationErrorRate_perm_comm]
    exact hammingDist_le_perm c₂ c₁ π.symm

/-- On a nonempty sample, `hammingDist c₁ c₂ = 0` iff the two labelings coincide up to a
permutation of labels. -/
theorem hammingDist_eq_zero_iff [Nonempty ι] (c₁ c₂ : ι → κ) :
    hammingDist c₁ c₂ = 0 ↔ ∃ π : Equiv.Perm κ, c₁ = π ∘ c₂ := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := exists_perm_hammingDist c₁ c₂
    rw [h] at hπ
    refine ⟨π, funext fun i ↦ ?_⟩
    exact (classificationErrorRate_eq_zero_iff Finset.univ_nonempty c₁ (π ∘ c₂)).mp
      hπ.symm i (Finset.mem_univ i)
  · rintro ⟨π, rfl⟩
    refine le_antisymm ?_ (hammingDist_nonneg _ _)
    have h0 : classificationErrorRate Finset.univ (π ∘ c₂) (π ∘ c₂) = 0 := by
      simp [classificationErrorRate_apply]
    exact (hammingDist_le_perm (π ∘ c₂) c₂ π).trans_eq h0

/-- **Lemma B.1 (`lem:ham_triangle`)**: triangle inequality for the label-invariant Hamming
distance. -/
theorem hammingDist_triangle (c₁ c₂ c₃ : ι → κ) :
    hammingDist c₁ c₃ ≤ hammingDist c₁ c₂ + hammingDist c₂ c₃ := by
  classical
  obtain ⟨π₁₂, h₁₂⟩ := exists_perm_hammingDist c₁ c₂
  obtain ⟨π₂₃, h₂₃⟩ := exists_perm_hammingDist c₂ c₃
  have hcomp := hammingDist_le_perm c₁ c₃ (π₁₂ * π₂₃)
  refine hcomp.trans ?_
  rw [h₁₂, h₂₃]
  simp only [classificationErrorRate_apply, Finset.card_univ, ← add_div]
  gcongr
  rw [← Nat.cast_add]
  norm_cast
  have hsub :
      (Finset.univ.filter fun i : ι ↦ c₁ i ≠ (π₁₂ * π₂₃) (c₃ i)) ⊆
        (Finset.univ.filter fun i : ι ↦ c₁ i ≠ π₁₂ (c₂ i)) ∪
          (Finset.univ.filter fun i : ι ↦ c₂ i ≠ π₂₃ (c₃ i)) := by
    intro i hi
    have hne : c₁ i ≠ π₁₂ (π₂₃ (c₃ i)) := (Finset.mem_filter.mp hi).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_contra h
    push Not at h
    exact hne ((h.1 (Finset.mem_univ i)).trans (congrArg π₁₂ (h.2 (Finset.mem_univ i))))
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

/-- Exact overlap equivalence (`def:misclassification`, `eq:ham-def`, `B.tex:24-26`):
$d_{\mathrm{Ham}}(\mathcal{C}, \mathcal{C}') =
1 - \max_{\pi \in \Pi_k} \frac{1}{n} \sum_{j=1}^k |C_j \cap C'_{\pi(j)}|$. -/
theorem hammingDist_eq_one_sub_sup_overlap [DecidableEq ι] [Nonempty ι] (c₁ c₂ : ι → κ) :
    hammingDist c₁ c₂ =
      1 - (Finset.univ : Finset (Equiv.Perm κ)).sup' Finset.univ_nonempty fun π ↦
        (∑ j : κ, ((clusterFiber c₁ j ∩ clusterFiber c₂ (π j)).card : ℝ)) /
          (Fintype.card ι : ℝ) := by
  have hoverlap : ∀ π : Equiv.Perm κ,
      classificationErrorRate Finset.univ c₁ (π.symm ∘ c₂) =
        1 - (∑ j : κ, ((clusterFiber c₁ j ∩ clusterFiber c₂ (π j)).card : ℝ)) /
          (Fintype.card ι : ℝ) := by
    intro π
    have hsum := classificationAccuracy_add_classificationErrorRate Finset.univ_nonempty c₁
      (π.symm ∘ c₂)
    have hcard :
        (Finset.univ.filter fun i : ι ↦ c₁ i = (π.symm ∘ c₂) i).card =
          ∑ j : κ, (clusterFiber c₁ j ∩ clusterFiber c₂ (π j)).card := by
      have hbi :
          (Finset.univ.filter fun i : ι ↦ c₁ i = (π.symm ∘ c₂) i) =
            Finset.univ.biUnion fun j : κ ↦ clusterFiber c₁ j ∩ clusterFiber c₂ (π j) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
          Finset.mem_biUnion, Finset.mem_inter, mem_clusterFiber_iff]
        constructor
        · intro h
          refine ⟨c₁ i, rfl, ?_⟩
          rw [h, Equiv.apply_symm_apply]
        · rintro ⟨j, rfl, hj⟩
          rw [hj, Equiv.symm_apply_apply]
      rw [hbi, Finset.card_biUnion]
      intro j₁ _ j₂ _ hne
      exact (disjoint_clusterFiber c₁ hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hacc :
        classificationAccuracy Finset.univ c₁ (π.symm ∘ c₂) =
          (∑ j : κ, ((clusterFiber c₁ j ∩ clusterFiber c₂ (π j)).card : ℝ)) /
            (Fintype.card ι : ℝ) := by
      rw [classificationAccuracy_apply, hcard, Nat.cast_sum, Finset.card_univ]
    linarith
  refine le_antisymm ?_ ?_
  · obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty :
      (Finset.univ : Finset (Equiv.Perm κ)).Nonempty)
      (fun σ : Equiv.Perm κ ↦
        (∑ j : κ, ((clusterFiber c₁ j ∩ clusterFiber c₂ (σ j)).card : ℝ)) /
          (Fintype.card ι : ℝ))
    rw [hπ, ← hoverlap π]
    exact hammingDist_le_perm c₁ c₂ π.symm
  · obtain ⟨π, hπ⟩ := exists_perm_hammingDist c₁ c₂
    rw [hπ, show π = π.symm.symm from (Equiv.symm_symm π).symm, hoverlap π.symm]
    have hle := Finset.le_sup'
      (fun σ : Equiv.Perm κ ↦
        (∑ j : κ, ((clusterFiber c₁ j ∩ clusterFiber c₂ (σ j)).card : ℝ)) /
          (Fintype.card ι : ℝ)) (Finset.mem_univ π.symm)
    linarith

/-- Set-difference equivalence (`eq:misclass-rate-equiv`):
$d_{\mathrm{Ham}}(\hat{\mathcal{C}}, \mathcal{C}^*) =
\min_{\pi \in \Pi_k} \frac{1}{n} \sum_{j=1}^k |C_j^* \setminus \hat{C}_{\pi(j)}|$. -/
theorem hammingDist_eq_inf_sdiff [DecidableEq ι] (cHat cStar : ι → κ) :
    hammingDist cHat cStar =
      (Finset.univ : Finset (Equiv.Perm κ)).inf' Finset.univ_nonempty fun π ↦
        (∑ j : κ, ((clusterFiber cStar j \ clusterFiber cHat (π j)).card : ℝ)) /
          (Fintype.card ι : ℝ) := by
  have hsdiff : ∀ π : Equiv.Perm κ,
      classificationErrorRate Finset.univ cHat (π ∘ cStar) =
        (∑ j : κ, ((clusterFiber cStar j \ clusterFiber cHat (π j)).card : ℝ)) /
          (Fintype.card ι : ℝ) := by
    intro π
    rw [classificationErrorRate_apply, Finset.card_univ, ← Nat.cast_sum]
    congr 2
    have hbi :
        (Finset.univ.filter fun i : ι ↦ cHat i ≠ (π ∘ cStar) i) =
          Finset.univ.biUnion fun j : κ ↦ clusterFiber cStar j \ clusterFiber cHat (π j) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        Finset.mem_biUnion, Finset.mem_sdiff, mem_clusterFiber_iff]
      constructor
      · intro h
        exact ⟨cStar i, rfl, h⟩
      · rintro ⟨j, rfl, hj⟩
        exact hj
    rw [hbi, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    exact (disjoint_clusterFiber cStar hne).mono Finset.sdiff_subset Finset.sdiff_subset
  rw [hammingDist_def]
  congr 1
  ext π
  exact hsdiff π

end HammingDistance

/-! ### Section 5: Prototype Displacement -/

section PrototypeDisplacement

variable {κ X : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ] [PseudoMetricSpace X]

/-- Permutation-aligned prototype displacement
$\eta(\hat\theta, \theta^*) :=
\min_{\pi \in \Pi_k} \max_{j \in [k]} d(\hat\theta_j, \theta^*_{\pi(j)})$. -/
noncomputable def protoDisp (θHat θStar : κ → X) : ℝ :=
  (Finset.univ : Finset (Equiv.Perm κ)).inf' Finset.univ_nonempty fun π ↦
    Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ dist (θHat j) (θStar (π j))

/-- Unfolding identity for `protoDisp`. -/
lemma protoDisp_def (θHat θStar : κ → X) :
    protoDisp θHat θStar =
      (Finset.univ : Finset (Equiv.Perm κ)).inf' Finset.univ_nonempty fun π ↦
        Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ dist (θHat j) (θStar (π j)) := by
  rfl

/-- Every permutation gives an upper bound on `protoDisp`. -/
theorem protoDisp_le_perm (θHat θStar : κ → X) (π : Equiv.Perm κ) :
    protoDisp θHat θStar ≤
      Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ dist (θHat j) (θStar (π j)) := by
  rw [protoDisp_def]
  exact Finset.inf'_le
    (fun σ : Equiv.Perm κ ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ dist (θHat j) (θStar (σ j)))
    (Finset.mem_univ π)

/-- If $\forall j, d(\hat\theta_j, \theta^*_{\pi(j)}) \le r$, then `protoDisp θHat θStar ≤ r`. -/
theorem protoDisp_le_of_perm (θHat θStar : κ → X) (π : Equiv.Perm κ) {r : ℝ}
    (hr : ∀ j : κ, dist (θHat j) (θStar (π j)) ≤ r) :
    protoDisp θHat θStar ≤ r :=
  (protoDisp_le_perm θHat θStar π).trans (Finset.sup'_le _ _ fun j _ ↦ hr j)

/-- Existence of a permutation $\pi \in \Pi_k$ attaining `protoDisp` in the form
$\forall j, d(\hat\theta_{\pi(j)}, \theta^*_j) \le \eta$. -/
theorem exists_perm_protoDisp (θHat θStar : κ → X) :
    ∃ π : Equiv.Perm κ, ∀ j : κ, dist (θHat (π j)) (θStar j) ≤ protoDisp θHat θStar := by
  rw [protoDisp_def]
  obtain ⟨σ, _, hσ⟩ := Finset.exists_mem_eq_inf'
    (Finset.univ_nonempty : (Finset.univ : Finset (Equiv.Perm κ)).Nonempty)
    (fun π : Equiv.Perm κ ↦
      Finset.univ.sup' Finset.univ_nonempty fun j : κ ↦ dist (θHat j) (θStar (π j)))
  refine ⟨σ.symm, fun j ↦ ?_⟩
  rw [hσ]
  have h := Finset.le_sup' (fun l : κ ↦ dist (θHat l) (θStar (σ l))) (Finset.mem_univ (σ.symm j))
  simpa only [Equiv.apply_symm_apply] using h

/-- Nonnegativity of `protoDisp`. -/
theorem protoDisp_nonneg (θHat θStar : κ → X) : 0 ≤ protoDisp θHat θStar := by
  obtain ⟨π, hπ⟩ := exists_perm_protoDisp θHat θStar
  obtain ⟨j⟩ := ‹Nonempty κ›
  exact dist_nonneg.trans (hπ j)

/-- Reflexivity of `protoDisp`. -/
@[simp]
theorem protoDisp_self (θ : κ → X) : protoDisp θ θ = 0 :=
  le_antisymm (protoDisp_le_of_perm θ θ 1 fun j ↦ by simp) (protoDisp_nonneg θ θ)

/-- Symmetry of `protoDisp`. -/
theorem protoDisp_comm (θ₁ θ₂ : κ → X) : protoDisp θ₁ θ₂ = protoDisp θ₂ θ₁ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨π, hπ⟩ := exists_perm_protoDisp θ₂ θ₁
    exact protoDisp_le_of_perm θ₁ θ₂ π fun j ↦ by
      rw [dist_comm]
      exact hπ j
  · obtain ⟨π, hπ⟩ := exists_perm_protoDisp θ₁ θ₂
    exact protoDisp_le_of_perm θ₂ θ₁ π fun j ↦ by
      rw [dist_comm]
      exact hπ j

/-- Triangle inequality for `protoDisp`. -/
theorem protoDisp_triangle (θ₁ θ₂ θ₃ : κ → X) :
    protoDisp θ₁ θ₃ ≤ protoDisp θ₁ θ₂ + protoDisp θ₂ θ₃ := by
  obtain ⟨π₁₂, h₁₂⟩ := exists_perm_protoDisp θ₁ θ₂
  obtain ⟨π₂₃, h₂₃⟩ := exists_perm_protoDisp θ₂ θ₃
  refine protoDisp_le_of_perm θ₁ θ₃ (π₁₂ * π₂₃).symm fun j ↦ ?_
  have h1 := h₁₂ (π₁₂.symm j)
  rw [Equiv.apply_symm_apply] at h1
  have h2 := h₂₃ (π₂₃.symm (π₁₂.symm j))
  rw [Equiv.apply_symm_apply] at h2
  calc
    dist (θ₁ j) (θ₃ ((π₁₂ * π₂₃).symm j))
        = dist (θ₁ j) (θ₃ (π₂₃.symm (π₁₂.symm j))) := rfl
    _ ≤ dist (θ₁ j) (θ₂ (π₁₂.symm j)) + dist (θ₂ (π₁₂.symm j)) (θ₃ (π₂₃.symm (π₁₂.symm j))) :=
          dist_triangle _ _ _
    _ ≤ protoDisp θ₁ θ₂ + protoDisp θ₂ θ₃ := add_le_add h1 h2

/-- In a metric space, `protoDisp θHat θStar = 0` iff `θHat` and `θStar` coincide up to a
permutation of indices. -/
theorem protoDisp_eq_zero_iff {Y : Type*} [MetricSpace Y] (θHat θStar : κ → Y) :
    protoDisp θHat θStar = 0 ↔ ∃ π : Equiv.Perm κ, θHat = θStar ∘ π := by
  constructor
  · intro h
    obtain ⟨π, hπ⟩ := exists_perm_protoDisp θHat θStar
    rw [h] at hπ
    refine ⟨π.symm, funext fun j ↦ ?_⟩
    have hd : dist (θHat j) (θStar (π.symm j)) ≤ 0 := by
      simpa only [Equiv.apply_symm_apply] using hπ (π.symm j)
    exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  · rintro ⟨π, rfl⟩
    exact le_antisymm (protoDisp_le_of_perm (θStar ∘ π) θStar π fun j ↦ by simp)
      (protoDisp_nonneg _ _)

end PrototypeDisplacement

/-! ### Section 6: Clustering Condition Number and Scale Invariance -/

section ConditionNumber

/-- Clustering condition number
$\kappa(g, \gamma, D_{\mathrm{eff}}) := g(D_{\mathrm{eff}}) / \Delta_g(\gamma; D_{\mathrm{eff}})$.
-/
noncomputable def condNumber (g : ℝ → ℝ) (γ D : ℝ) : ℝ :=
  g D / uniformIncrement g γ D

/-- Unfolding identity for `condNumber`. -/
lemma condNumber_def (g : ℝ → ℝ) (γ D : ℝ) :
    condNumber g γ D = g D / uniformIncrement g γ D := by
  rfl

/-- Nonnegativity of `condNumber` for an admissible loss with $\gamma \ge 0$ and $D \ge 0$. -/
theorem condNumber_nonneg {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {γ D : ℝ} (hγ : 0 ≤ γ)
    (hD : 0 ≤ D) : 0 ≤ condNumber g γ D :=
  div_nonneg (hg.nonneg hD) (uniformIncrement_nonneg hg hγ hD)

/-- **Remark 3.1 (`rem:scale-invariance`)**: for a positively homogeneous admissible loss
$g(c r) = c^p g(r)$ ($c > 0$), the uniform increment scales as $c^p \Delta_g(\gamma; D)$ and
the clustering condition number is scale-invariant:
$\kappa(g, c \gamma, c D) = \kappa(g, \gamma, D)$. -/
theorem uniformIncrement_scale_homogeneous {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {p c γ D : ℝ}
    (hc : 0 < c) (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    (hhom : ∀ r, 0 ≤ r → g (c * r) = c ^ p * g r) :
    uniformIncrement g (c * γ) (c * D) = c ^ p * uniformIncrement g γ D := by
  have hcp : 0 < c ^ p := Real.rpow_pos_of_pos hc p
  refine le_antisymm ?_ ?_
  · rw [← div_le_iff₀' hcp]
    refine le_uniformIncrement hD fun r hr ↦ ?_
    rw [div_le_iff₀' hcp]
    have hcr0 : 0 ≤ c * r := mul_nonneg hc.le hr.1
    have hcrD : c * r ≤ c * D := mul_le_mul_of_nonneg_left hr.2 hc.le
    have hle := uniformIncrement_le hg (mul_nonneg hc.le hγ) hcr0 hcrD
    rw [show c * r + c * γ = c * (r + γ) by ring, hhom (r + γ) (by linarith [hr.1]),
      hhom r hr.1, ← mul_sub] at hle
    exact hle
  · refine le_uniformIncrement (mul_nonneg hc.le hD) fun u hu ↦ ?_
    have hr0 : 0 ≤ u / c := div_nonneg hu.1 hc.le
    have hrD : u / c ≤ D := (div_le_iff₀ hc).mpr (by linarith [hu.2])
    have hle := uniformIncrement_le hg hγ hr0 hrD
    have hu_eq : u = c * (u / c) := (mul_div_cancel₀ u hc.ne').symm
    have h1 : g (u + c * γ) - g u = c ^ p * (g (u / c + γ) - g (u / c)) := by
      conv_lhs => rw [hu_eq]
      rw [show c * (u / c) + c * γ = c * (u / c + γ) by ring,
        hhom (u / c + γ) (by linarith), hhom (u / c) hr0, ← mul_sub]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hle hcp.le

/-- Scale invariance of the clustering condition number for positively homogeneous losses
(`rem:scale-invariance`). -/
theorem condNumber_scale_invariant {g : ℝ → ℝ} (hg : IsAdmissibleLoss g) {p c γ D : ℝ}
    (hc : 0 < c) (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    (hhom : ∀ r, 0 ≤ r → g (c * r) = c ^ p * g r) :
    condNumber g (c * γ) (c * D) = condNumber g γ D := by
  have hcp : (c ^ p : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hc p).ne'
  rw [condNumber_def, condNumber_def, hhom D hD,
    uniformIncrement_scale_homogeneous hg hc hγ hD hhom, mul_div_mul_left _ _ hcp]

end ConditionNumber

end Papers.arxiv_2604_07744
