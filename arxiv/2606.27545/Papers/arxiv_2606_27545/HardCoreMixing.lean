module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Göbel, Matthew Jenssen, Marcus
   Michelen, Marcus Pappik, Will Perkins, Leon Schiller, "A simple proof of rapid mixing on
   random regular graphs beyond uniqueness", arXiv:2606.27545, https://arxiv.org/abs/2606.27545v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.FractionalColoring.Basic
public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import Papers.arxiv_2606_27545.DiscreteComparison

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Hard-Core Model Glauber Dynamics: Eigenvalue Interlacing and Mixing-Time Bounds

Application of the downward-closed Bochner local curvature criterion and Dirichlet comparison to
Glauber dynamics for the hard-core model $\mu_{G,\lambda}$ on independent sets of a finite simple
graph $G$.

## Main declarations

* **Hard-core partition function and Gibbs measure**: `hardCoreZ`, `hardCoreZ_def`,
  `one_le_hardCoreZ`, `hardCoreZ_pos`, `hardCoreZ_le_one_add_pow`, `hardCoreMeasure`,
  `hardCoreMeasure_def`, `hardCoreMeasure_apply`, `isDownwardClosed_indepSets`,
  `isFullSupportOn_hardCoreMeasure`, `birthRate_hardCoreMeasure`, `birthRate_hardCoreMeasure_le`,
  `min_hardCoreMeasure_ge`.
* **Minimum adjacency eigenvalue and interlacing**: `minAdjEigenvalue`, `minAdjEigenvalue_def`,
  `posSemidef_adjMatrix_sub_smul_iff`, `posSemidef_induce_adjMatrix_sub_minAdjEigenvalue`,
  `minAdjEigenvalue_le_induce`.
* **Residual graph and curvature matrix**: `activeVertices`, `activeVertices_def`,
  `mem_activeVertices_iff`, `mem_activeVertices_iff_not_adj`,
  `quadratic_curvatureMatrix_hardCoreMeasure`, `posSemidef_curvatureMatrix_hardCoreMeasure`,
  `posSemidef_curvatureMatrix_hardCoreMeasure_of_le`.
* **Hard-core mixing-time bounds**: `nontrivial_indepSets_of_nonempty`,
  `strictMixingTime_hardCore_le_log_mu_min`, `mixingTime_hardCore_le_log_mu_min`,
  `strictMixingTime_hardCore_le_uniform`, `mixingTime_hardCore_le_uniform`,
  `strictMixingTime_hardCore_le_uniform_of_le`, `mixingTime_hardCore_le_uniform_of_le`,
  `strictMixingTime_hardCore_le_of_le_one`, `mixingTime_hardCore_le_of_le_one`,
  `strictMixingTime_hardCore_le_of_le_bound`, `mixingTime_hardCore_le_of_le_bound`,
  `exists_const_strictMixingTime_hardCore_le`, `exists_const_mixingTime_hardCore_le`,
  `exists_const_strictMixingTime_hardCore_le_of_le`, `exists_const_mixingTime_hardCore_le_of_le`.
* **Non-vacuity and boundary counterexamples**: `minAdjEigenvalue_pathGraph_three`,
  `minAdjEigenvalue_pathGraph_three_lt_neg_one`, `pathGraph_three_hardCore_nonvacuity`,
  `quarter_lt_maxTvDist_zero`, `one_le_strictMixingTime_of_nontrivial`,
  `one_le_mixingTime_of_nontrivial`, `hardCore_erratum_counterexample_at_one`,
  `hardCore_erratum_counterexample_gt_one`, `hardCore_erratum_counterexample_lt_one`.

## Source correspondence

`main.tex` (`arXiv:2606.27545v1`):
* Hard-core model setup (Introduction): `hardCoreZ`, `hardCoreMeasure`,
  `isDownwardClosed_indepSets`, `isFullSupportOn_hardCoreMeasure`.
* `thm:hard-core-model` and the proof display in Proof of Theorem 1.1: `activeVertices`,
  `minAdjEigenvalue`, `minAdjEigenvalue_le_induce`, `quadratic_curvatureMatrix_hardCoreMeasure`,
  `posSemidef_curvatureMatrix_hardCoreMeasure_of_le`, `strictMixingTime_hardCore_le_log_mu_min`,
  `strictMixingTime_hardCore_le_uniform_of_le`, `exists_const_strictMixingTime_hardCore_le_of_le`.

## Formalization Notes

Statement discrepancy in `thm:hard-core-model` (`arXiv:2606.27545v1`): the paper states
$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le O(\frac{n^2}{\delta}\log\frac{1}{\lambda})$ under the
hypothesis $\lambda \le (1 - \delta)/(-\lambda_{\min}(A_G) - 1)$ without imposing an upper bound
$\lambda \le c < 1$. On $P_3$ with $\delta = 1/4$ (where $-\lambda_{\min}(A_{P_3}) - 1 =
\sqrt{2} - 1$), the hypothesis allows $\lambda = 1$ (where $\log(1/\lambda) = 0$), $\lambda = 3/2$
(where $\log(1/\lambda) < 0$), and $\lambda \to 1^-$ (where $\log(1/\lambda) \to 0^+$), while
$T_{\mathrm{mix}} \ge 1$ on every nontrivial state space (`hardCore_erratum_counterexample_at_one`,
`hardCore_erratum_counterexample_gt_one`, `hardCore_erratum_counterexample_lt_one`). The repaired
global bound `strictMixingTime_hardCore_le_uniform_of_le` uses $\log(2 + \lambda + 1/\lambda)$
(with factor $(1 + \lambda)$), and `exists_const_strictMixingTime_hardCore_le_of_le` recovers
$C(c)\frac{n^2}{\delta}\log\frac{1}{\lambda}$ for every bounded activity $\lambda \le c < 1$.
-/

@[expose] public section

open scoped BigOperators Matrix
open Finset Matrix ProbabilityTheory SimpleGraph

namespace Papers.arxiv_2606_27545

/-! ### 1. Hard-core partition function and Gibbs measure -/

section HardCoreMeasure

/-- Hard-core partition function $Z_G(\lambda) = \sum_{I \in \mathcal{I}(G)} \lambda^{|I|}$
for a finite simple graph `G` at activity `lam`. -/
noncomputable def hardCoreZ {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) : ℝ :=
  ∑ I ∈ G.indepSets, lam ^ I.card

/-- Definitional expansion of `hardCoreZ`. -/
lemma hardCoreZ_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) :
    hardCoreZ G lam = ∑ I ∈ G.indepSets, lam ^ I.card := rfl

/-- For nonnegative activity $\lambda \ge 0$, the hard-core partition function satisfies
$Z_G(\lambda) \ge 1$ via the empty independent set. -/
theorem one_le_hardCoreZ {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    1 ≤ hardCoreZ G lam := by
  rw [hardCoreZ_def]
  have h0 : (1 : ℝ) = lam ^ (∅ : Finset V).card := by simp
  rw [h0]
  exact Finset.single_le_sum (fun I _ ↦ pow_nonneg hlam I.card) G.empty_mem_indepSets

/-- For nonnegative activity $\lambda \ge 0$, the hard-core partition function is strictly
positive. -/
theorem hardCoreZ_pos {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < hardCoreZ G lam :=
  lt_of_lt_of_le zero_lt_one (one_le_hardCoreZ G hlam)

/-- Upper bound $Z_G(\lambda) \le (1 + \lambda)^{|V|}$ for nonnegative activity $\lambda \ge 0$.
-/
theorem hardCoreZ_le_one_add_pow {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 ≤ lam) : hardCoreZ G lam ≤ (1 + lam) ^ Fintype.card V := by
  classical
  calc hardCoreZ G lam
      = ∑ I ∈ G.indepSets, lam ^ I.card := hardCoreZ_def G lam
    _ ≤ ∑ I ∈ (Finset.univ : Finset (Finset V)), lam ^ I.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ G.indepSets)
          fun I _ _ ↦ pow_nonneg hlam I.card
    _ = ∑ I ∈ (Finset.univ : Finset V).powerset, ∏ _v ∈ I, lam := by
        rw [Finset.powerset_univ]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        simp
    _ = ∏ _v : V, (1 + lam) := (Finset.prod_one_add (Finset.univ : Finset V)).symm
    _ = (1 + lam) ^ Fintype.card V := by simp

/-- Hard-core Gibbs probability measure $\mu_{G,\lambda}(I) = \lambda^{|I|} / Z_G(\lambda)$ on
independent sets `I ∈ G.indepSets` and `0` elsewhere. -/
noncomputable def hardCoreMeasure {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ)
    (I : Finset V) : ℝ := by
  classical
  exact if I ∈ G.indepSets then lam ^ I.card / hardCoreZ G lam else 0

/-- Definitional expansion of `hardCoreMeasure`. -/
lemma hardCoreMeasure_def {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) (I : Finset V)
    [Decidable (I ∈ G.indepSets)] :
    hardCoreMeasure G lam I =
      if I ∈ G.indepSets then lam ^ I.card / hardCoreZ G lam else 0 := by
  classical
  dsimp only [hardCoreMeasure]
  split_ifs <;> rfl

/-- Evaluation formula for `hardCoreMeasure`. -/
@[simp, grind =]
lemma hardCoreMeasure_apply {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : ℝ) (I : Finset V)
    [Decidable (I ∈ G.indepSets)] :
    hardCoreMeasure G lam I =
      if I ∈ G.indepSets then lam ^ I.card / hardCoreZ G lam else 0 :=
  hardCoreMeasure_def G lam I

/-- The family `G.indepSets` of independent sets of a finite simple graph is downward closed. -/
theorem isDownwardClosed_indepSets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsDownwardClosed G.indepSets :=
  fun _ _ hsub hmem ↦ SimpleGraph.mem_indepSets_of_subset hsub hmem

/-- For positive activity $\lambda > 0$, `hardCoreMeasure G lam` is fully supported on
`G.indepSets`. -/
theorem isFullSupportOn_hardCoreMeasure {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 < lam) : IsFullSupportOn G.indepSets (hardCoreMeasure G lam) := by
  classical
  have hZ : 0 < hardCoreZ G lam := hardCoreZ_pos G hlam.le
  refine ⟨fun σ hσ ↦ ?_, fun σ hσ ↦ ?_, ?_⟩
  · simp only [hardCoreMeasure_apply, hσ, ↓reduceIte]
    exact div_pos (pow_pos hlam σ.card) hZ
  · simp only [hardCoreMeasure_apply, hσ, ↓reduceIte]
  · calc ∑ σ ∈ G.indepSets, hardCoreMeasure G lam σ
        = ∑ σ ∈ G.indepSets, lam ^ σ.card / hardCoreZ G lam :=
          Finset.sum_congr rfl fun σ hσ ↦ by simp only [hardCoreMeasure_apply, hσ, ↓reduceIte]
      _ = (∑ σ ∈ G.indepSets, lam ^ σ.card) / hardCoreZ G lam := (Finset.sum_div ..).symm
      _ = hardCoreZ G lam / hardCoreZ G lam := by rw [← hardCoreZ_def]
      _ = 1 := div_self hZ.ne'

/-- Explicit birth rate for the hard-core model at activity $\lambda > 0$:
$r_v(\sigma) = \lambda$ when $v \notin \sigma$ and $\sigma \cup \{v\} \in \mathcal{I}(G)$,
and $0$ otherwise. -/
theorem birthRate_hardCoreMeasure {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) (v : V) (σ : Finset V) :
    birthRate G.indepSets (hardCoreMeasure G lam) v σ =
      if v ∉ σ ∧ insert v σ ∈ G.indepSets then lam else 0 := by
  rw [birthRate_def]
  have hZ : 0 < hardCoreZ G lam := hardCoreZ_pos G hlam.le
  split_ifs with hv
  · have hσ : σ ∈ G.indepSets := SimpleGraph.mem_indepSets_of_subset (Finset.subset_insert v σ) hv.2
    simp only [hardCoreMeasure_apply, hv.2, hσ, ↓reduceIte, Finset.card_insert_of_notMem hv.1]
    have hpow_ne : lam ^ σ.card ≠ 0 := (pow_pos hlam σ.card).ne'
    rw [pow_succ]
    field_simp [hZ.ne', hpow_ne]
  · rfl

/-- Universal birth-rate upper bound $r_v(\sigma) \le \lambda$ for the hard-core model with
$\lambda > 0$. -/
theorem birthRate_hardCoreMeasure_le {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {lam : ℝ} (hlam : 0 < lam) (v : V) (σ : Finset V) :
    birthRate G.indepSets (hardCoreMeasure G lam) v σ ≤ lam := by
  rw [birthRate_hardCoreMeasure G hlam]
  split_ifs
  · exact le_rfl
  · exact hlam.le

/-- Lower bound on the minimum probability of the hard-core measure:
$\min_{I \in \mathcal{I}(G)} \mu_{G,\lambda}(I) \ge (\min(1, \lambda) / (1 + \lambda))^{|V|}$. -/
theorem min_hardCoreMeasure_ge {V : Type*} [Fintype V] (G : SimpleGraph V) {lam : ℝ}
    (hlam : 0 < lam) :
    (min 1 lam / (1 + lam)) ^ Fintype.card V ≤
      Finset.univ.inf' (@Finset.univ_nonempty ↥G.indepSets _ ⟨⟨∅, G.empty_mem_indepSets⟩⟩)
        (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) := by
  classical
  refine Finset.le_inf' _ _ fun σ _ ↦ ?_
  have hZ_pos : 0 < hardCoreZ G lam := hardCoreZ_pos G hlam.le
  have hZ_le : hardCoreZ G lam ≤ (1 + lam) ^ Fintype.card V :=
    hardCoreZ_le_one_add_pow G hlam.le
  have hmin_pos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hkn : σ.1.card ≤ Fintype.card V := Finset.card_le_univ σ.1
  have hnum : (min 1 lam) ^ Fintype.card V ≤ lam ^ σ.1.card := by
    calc (min 1 lam) ^ Fintype.card V
        = (min 1 lam) ^ (σ.1.card + (Fintype.card V - σ.1.card)) := by
            rw [Nat.add_sub_cancel' hkn]
      _ = (min 1 lam) ^ σ.1.card * (min 1 lam) ^ (Fintype.card V - σ.1.card) := pow_add _ _ _
      _ ≤ lam ^ σ.1.card * (1 : ℝ) ^ (Fintype.card V - σ.1.card) :=
          mul_le_mul (pow_le_pow_left₀ hmin_pos.le (min_le_right 1 lam) _)
            (pow_le_pow_left₀ hmin_pos.le (min_le_left 1 lam) _)
            (pow_nonneg hmin_pos.le _) (pow_nonneg hlam.le _)
      _ = lam ^ σ.1.card := by simp
  calc (min 1 lam / (1 + lam)) ^ Fintype.card V
      = (min 1 lam) ^ Fintype.card V / (1 + lam) ^ Fintype.card V := div_pow _ _ _
    _ ≤ lam ^ σ.1.card / (1 + lam) ^ Fintype.card V :=
        div_le_div_of_nonneg_right hnum (pow_nonneg h1lam_pos.le _)
    _ ≤ lam ^ σ.1.card / hardCoreZ G lam :=
        div_le_div_of_nonneg_left (pow_nonneg hlam.le _) hZ_pos hZ_le
    _ = hardCoreMeasure G lam σ.1 := by simp [hardCoreMeasure_apply, σ.2]

end HardCoreMeasure

/-! ### 2. Minimum adjacency eigenvalue and Cauchy interlacing -/

section MinEigenvalue

/-- Minimum real eigenvalue $\lambda_{\min}(A_G)$ of the adjacency matrix of a nonempty finite
simple graph `G`. -/
noncomputable def minAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩

/-- Definitional expansion of `minAdjEigenvalue`. -/
lemma minAdjEigenvalue_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    minAdjEigenvalue G =
      G.adjEigenvalues ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ := rfl

/-- Spectral lower-bound characterization: $c \le \lambda_{\min}(A_G)$ if and only if
$A_G - c I$ is positive semidefinite. -/
theorem posSemidef_adjMatrix_sub_smul_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : ℝ) :
    c ≤ minAdjEigenvalue G ↔ (G.adjMatrix ℝ - c • (1 : Matrix V V ℝ)).PosSemidef := by
  let hA := G.isHermitian_adjMatrix_real
  let e : V ≃ Fin (Fintype.card V) := (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  have heig_le : c ≤ minAdjEigenvalue G ↔ ∀ v : V, 0 ≤ hA.eigenvalues v - c := by
    rw [minAdjEigenvalue_def, SimpleGraph.adjEigenvalues_def]
    constructor
    · intro hc v
      have hle : e v ≤ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :=
        Fin.mk_le_mk.mpr (Nat.le_sub_one_of_lt (e v).isLt)
      exact sub_nonneg.mpr (hc.trans (hA.eigenvalues₀_antitone hle))
    · intro hv
      have h0 := hv (e.symm ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩)
      change 0 ≤ hA.eigenvalues₀ (e (e.symm _)) - c at h0
      rw [e.apply_symm_apply] at h0
      exact sub_nonneg.mp h0
  have hconj : G.adjMatrix ℝ - c • (1 : Matrix V V ℝ) =
      Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
        (Matrix.diagonal (fun v ↦ hA.eigenvalues v - c)) := by
    have hspec : G.adjMatrix ℝ =
        Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
          (Matrix.diagonal hA.eigenvalues) := hA.spectral_theorem
    have hdiag : Matrix.diagonal hA.eigenvalues - c • (1 : Matrix V V ℝ) =
        Matrix.diagonal (fun v ↦ hA.eigenvalues v - c) := by
      ext u v
      by_cases huv : u = v <;> simp [huv]
    calc G.adjMatrix ℝ - c • (1 : Matrix V V ℝ)
        = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
            (Matrix.diagonal hA.eigenvalues) -
          c • Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary 1 := by
            rw [← hspec, map_one]
      _ = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
            (Matrix.diagonal hA.eigenvalues - c • (1 : Matrix V V ℝ)) := by
            rw [← map_smul, ← map_sub]
      _ = Unitary.conjStarAlgAut ℝ (Matrix V V ℝ) hA.eigenvectorUnitary
            (Matrix.diagonal (fun v ↦ hA.eigenvalues v - c)) := by rw [hdiag]
  rw [heig_le, hconj, Unitary.conjStarAlgAut_apply,
    Unitary.isUnit_coe.posSemidef_star_right_conjugate_iff, Matrix.posSemidef_diagonal_iff]

/-- For every subset `S : Set V` of vertices, the induced matrix
$A_{G[S]} - \lambda_{\min}(A_G) I$ is positive semidefinite. -/
theorem posSemidef_induce_adjMatrix_sub_minAdjEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [DecidableEq S] :
    ((G.induce S).adjMatrix ℝ - minAdjEigenvalue G • (1 : Matrix S S ℝ)).PosSemidef := by
  have hsub :
      (G.induce S).adjMatrix ℝ - minAdjEigenvalue G • (1 : Matrix S S ℝ) =
        (G.adjMatrix ℝ - minAdjEigenvalue G • (1 : Matrix V V ℝ)).submatrix
          Subtype.val Subtype.val := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · have hne : u.1 ≠ v.1 := fun h ↦ huv (Subtype.ext h)
      simp [huv, hne]
  rw [hsub]
  exact ((posSemidef_adjMatrix_sub_smul_iff G (minAdjEigenvalue G)).mp le_rfl).submatrix
    Subtype.val

/-- Cauchy interlacing for the minimum adjacency eigenvalue: for any nonempty induced subgraph
$G[S]$, $\lambda_{\min}(A_G) \le \lambda_{\min}(A_{G[S]})$. -/
theorem minAdjEigenvalue_le_induce {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) [Fintype S] [DecidableEq S]
    [Nonempty S] : minAdjEigenvalue G ≤ minAdjEigenvalue (G.induce S) :=
  (posSemidef_adjMatrix_sub_smul_iff (G.induce S) (minAdjEigenvalue G)).mpr
    (posSemidef_induce_adjMatrix_sub_minAdjEigenvalue G S)

end MinEigenvalue

/-! ### 3. Residual graph and local curvature matrix -/

section CurvatureMatrix

/-- Active vertices of the residual graph $G^\sigma$: unoccupied vertices $v \notin \sigma$ whose
insertion into $\sigma$ remains an independent set of $G$. -/
noncomputable def activeVertices {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (σ : Finset V) : Finset V :=
  Finset.univ.filter (fun v ↦ v ∉ σ ∧ insert v σ ∈ G.indepSets)

/-- Definitional expansion of `activeVertices`. -/
lemma activeVertices_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (σ : Finset V) :
    activeVertices G σ = Finset.univ.filter (fun v ↦ v ∉ σ ∧ insert v σ ∈ G.indepSets) := rfl

/-- Membership characterization for `activeVertices`. -/
@[simp, grind =]
lemma mem_activeVertices_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (σ : Finset V) (v : V) :
    v ∈ activeVertices G σ ↔ v ∉ σ ∧ insert v σ ∈ G.indepSets := by
  simp [activeVertices_def]

/-- For an independent set $\sigma \in \mathcal{I}(G)$, $v$ lies in `activeVertices G σ` iff
$v \notin \sigma$ and $v$ has no neighbor in $\sigma$. -/
theorem mem_activeVertices_iff_not_adj {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {σ : Finset V} (hσ : σ ∈ G.indepSets) (v : V) :
    v ∈ activeVertices G σ ↔ v ∉ σ ∧ ∀ w ∈ σ, ¬ G.Adj v w := by
  rw [mem_activeVertices_iff]
  refine ⟨fun ⟨hv, hins⟩ ↦ ⟨hv, fun w hw hadj ↦ ?_⟩, fun ⟨hv, hadj⟩ ↦ ⟨hv, ?_⟩⟩
  · have hvw : v ≠ w := fun h ↦ hv (h ▸ hw)
    exact (SimpleGraph.mem_indepSets_iff.mp hins)
      (Finset.mem_insert_self v σ) (Finset.mem_insert_of_mem hw) hvw hadj
  · rw [SimpleGraph.mem_indepSets_iff]
    intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact absurd rfl hxy
    · exact hadj y hy
    · exact fun h ↦ hadj x hx h.symm
    · exact (SimpleGraph.mem_indepSets_iff.mp hσ) hx hy hxy

private lemma curvatureMatrix_hardCoreMeasure_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam) (δ : ℝ) {σ : Finset V}
    (hσ : σ ∈ G.indepSets) (u v : V) :
    curvatureMatrix G.indepSets (hardCoreMeasure G lam) δ σ u v =
      if u ∈ activeVertices G σ ∧ v ∈ activeVertices G σ then
        lam * ((1 - δ + lam) * (if u = v then 1 else 0) +
          lam * (if G.Adj u v then 1 else 0))
      else 0 := by
  rw [curvatureMatrix_apply, diffPlus_apply, birthRate_hardCoreMeasure G hlam,
    birthRate_hardCoreMeasure G hlam, birthRate_hardCoreMeasure G hlam]
  simp only [← mem_activeVertices_iff]
  by_cases hv : v ∈ activeVertices G σ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hv h]
    by_cases hu : u ∈ activeVertices G σ
    · have huv_act : u ∈ activeVertices G σ ∧ v ∈ activeVertices G σ := ⟨hu, hv⟩
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hu h, ite_eq_left_iff.mpr fun h ↦ absurd huv_act h]
      by_cases huv : u = v
      · subst huv
        have hmem : u ∉ activeVertices G (insert u σ) := fun h ↦
          ((mem_activeVertices_iff G (insert u σ) u).mp h).1 (Finset.mem_insert_self u σ)
        have hnadj : ¬ G.Adj u u := G.loopless.irrefl u
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hmem,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnadj]
        ring
      · have hu' : u ∉ σ ∧ insert u σ ∈ G.indepSets := (mem_activeVertices_iff G σ u).mp hu
        have hv' : v ∉ σ ∧ insert v σ ∈ G.indepSets := (mem_activeVertices_iff G σ v).mp hv
        have hu_nadj := ((mem_activeVertices_iff_not_adj G hσ u).mp hu).2
        have hins_iff : u ∈ activeVertices G (insert v σ) ↔ ¬ G.Adj u v := by
          rw [mem_activeVertices_iff_not_adj G hv'.2 u]
          have hnot_mem : u ∉ insert v σ := by simp [hu'.1, huv]
          refine ⟨fun h ↦ h.2 v (Finset.mem_insert_self v σ), fun hnadj ↦ ⟨hnot_mem, fun w hw ↦ ?_⟩⟩
          rcases Finset.mem_insert.mp hw with rfl | hwσ
          · exact hnadj
          · exact hu_nadj w hwσ
        by_cases hadj : G.Adj u v
        · have hnot_ins : u ∉ activeVertices G (insert v σ) := fun hmem ↦ hins_iff.mp hmem hadj
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv,
            ite_eq_right_iff.mpr fun h ↦ absurd h hnot_ins,
            ite_eq_left_iff.mpr fun h ↦ absurd hadj h]
          ring
        · have hyes_ins : u ∈ activeVertices G (insert v σ) := hins_iff.mpr hadj
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv,
            ite_eq_left_iff.mpr fun h ↦ absurd hyes_ins h,
            ite_eq_right_iff.mpr fun h ↦ absurd h hadj]
          ring
    · have huv : u ≠ v := fun h ↦ hu (h ▸ hv)
      have hnot_act : ¬(u ∈ activeVertices G σ ∧ v ∈ activeVertices G σ) := fun h ↦ hu h.1
      have hnot_ins : u ∉ activeVertices G (insert v σ) := by
        rw [mem_activeVertices_iff]
        rintro ⟨hu1, hu2⟩
        exact hu ((mem_activeVertices_iff G σ u).mpr
          ⟨fun hmem ↦ hu1 (Finset.mem_insert_of_mem hmem),
            SimpleGraph.mem_indepSets_of_subset
              (Finset.insert_subset_insert u (Finset.subset_insert v σ)) hu2⟩)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv,
        ite_eq_right_iff.mpr fun h ↦ absurd h hu,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_ins,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot_act]
      ring
  · have hnot_act : ¬(u ∈ activeVertices G σ ∧ v ∈ activeVertices G σ) := fun h ↦ hv h.2
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hv,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot_act]
    ring

/-- Exact quadratic-form reduction of the hard-core local curvature matrix $M_\sigma(\delta)$ to
the residual induced graph $G^\sigma$: $x^\top M_\sigma(\delta) x =
\lambda\, x|_{G^\sigma}^\top ((1 - \delta + \lambda) I + \lambda A_{G^\sigma}) x|_{G^\sigma}$.
-/
theorem quadratic_curvatureMatrix_hardCoreMeasure {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : ℝ} (hlam : 0 < lam) (δ : ℝ) {σ : Finset V}
    (hσ : σ ∈ G.indepSets) (x : V → ℝ) :
    star x ⬝ᵥ (curvatureMatrix G.indepSets (hardCoreMeasure G lam) δ σ *ᵥ x) =
      lam * (star (fun v : activeVertices G σ ↦ x v.1) ⬝ᵥ
        (((1 - δ + lam) • (1 : Matrix (activeVertices G σ : Set V) (activeVertices G σ : Set V) ℝ) +
          lam • (G.induce (activeVertices G σ : Set V)).adjMatrix ℝ) *ᵥ
            (fun v : activeVertices G σ ↦ x v.1))) := by
  let S : Finset V := activeVertices G σ
  have hL :
      star x ⬝ᵥ (curvatureMatrix G.indepSets (hardCoreMeasure G lam) δ σ *ᵥ x) =
        ∑ u ∈ S, ∑ v ∈ S, x u *
          (lam * ((1 - δ + lam) * (if u = v then 1 else 0) +
            lam * (if G.Adj u v then 1 else 0))) * x v := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply, Finset.mul_sum]
    rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ S)]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [← Finset.sum_subset (s₁ := S) (Finset.subset_univ S)]
      · refine Finset.sum_congr rfl fun v hv ↦ ?_
        rw [curvatureMatrix_hardCoreMeasure_apply G hlam δ hσ u v,
          ite_eq_left_iff.mpr fun h ↦ absurd ⟨hu, hv⟩ h]
        ring
      · intro v _ hv
        have hnot : ¬(u ∈ activeVertices G σ ∧ v ∈ activeVertices G σ) := fun h ↦ hv h.2
        rw [curvatureMatrix_hardCoreMeasure_apply G hlam δ hσ u v,
          ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
        ring
    · intro u _ hu
      refine Finset.sum_eq_zero fun v _ ↦ ?_
      have hnot : ¬(u ∈ activeVertices G σ ∧ v ∈ activeVertices G σ) := fun h ↦ hu h.1
      rw [curvatureMatrix_hardCoreMeasure_apply G hlam δ hσ u v,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
      ring
  have hR :
      lam * (star (fun v : S ↦ x v.1) ⬝ᵥ
        (((1 - δ + lam) • (1 : Matrix (S : Set V) (S : Set V) ℝ) +
          lam • (G.induce (S : Set V)).adjMatrix ℝ) *ᵥ (fun v : S ↦ x v.1))) =
        ∑ u ∈ S, ∑ v ∈ S, x u *
          (lam * ((1 - δ + lam) * (if u = v then 1 else 0) +
            lam * (if G.Adj u v then 1 else 0))) * x v := by
    simp only [dotProduct, Matrix.mulVec, star_trivial, Pi.star_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, SimpleGraph.adjMatrix_apply, SimpleGraph.induce_adj,
      smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.mul_sum, Subtype.ext_iff]
    change ∑ u : S, ∑ v : S,
        lam * (x u.1 * (((if u.1 = v.1 then 1 - δ + lam else 0) +
          if G.Adj u.1 v.1 then lam else 0) * x v.1)) = _
    have hinner (u : V) :
        (∑ v : S, lam * (x u * (((if u = v.1 then 1 - δ + lam else 0) +
          if G.Adj u v.1 then lam else 0) * x v.1))) =
          ∑ v ∈ S, lam * (x u * (((if u = v then 1 - δ + lam else 0) +
            if G.Adj u v then lam else 0) * x v)) :=
      Finset.sum_coe_sort S fun v ↦
        lam * (x u * (((if u = v then 1 - δ + lam else 0) +
          if G.Adj u v then lam else 0) * x v))
    simp_rw [hinner]
    rw [Finset.sum_coe_sort S fun u ↦
      ∑ v ∈ S, lam * (x u * (((if u = v then 1 - δ + lam else 0) +
        if G.Adj u v then lam else 0) * x v))]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : u = v
    · subst huv; simp; ring
    · by_cases hadj : G.Adj u v
      · simp [huv, hadj]; ring
      · simp [huv, hadj]
  exact hL.trans hR.symm

/-- Sufficient spectral condition for positive semidefiniteness of every hard-core curvature
matrix $M_\sigma(\delta)$: $0 \le (1 - \delta) + \lambda (1 + \lambda_{\min}(A_G))$. -/
theorem posSemidef_curvatureMatrix_hardCoreMeasure {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hlam : 0 < lam)
    (hcond : 0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G)) {σ : Finset V}
    (hσ : σ ∈ G.indepSets) :
    (curvatureMatrix G.indepSets (hardCoreMeasure G lam) δ σ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_curvatureMatrix (isDownwardClosed_indepSets G)
      (isFullSupportOn_hardCoreMeasure G hlam) δ σ) fun x ↦ ?_
  rw [quadratic_curvatureMatrix_hardCoreMeasure G hlam δ hσ x]
  refine mul_nonneg hlam.le ?_
  let S : Set V := (activeVertices G σ : Set V)
  let A : Matrix S S ℝ :=
    ((1 - δ) + lam * (1 + minAdjEigenvalue G)) • (1 : Matrix S S ℝ) +
      lam • ((G.induce S).adjMatrix ℝ - minAdjEigenvalue G • (1 : Matrix S S ℝ))
  have hA_eq :
      (1 - δ + lam) • (1 : Matrix S S ℝ) + lam • (G.induce S).adjMatrix ℝ = A := by
    ext u v
    by_cases huv : u = v
    · simp [A, huv]; ring
    · simp [A, huv]
  have hA_psd : A.PosSemidef :=
    (Matrix.PosSemidef.one.smul hcond).add
      ((posSemidef_induce_adjMatrix_sub_minAdjEigenvalue G S).smul hlam.le)
  rw [hA_eq]
  exact hA_psd.dotProduct_mulVec_nonneg (fun v : activeVertices G σ ↦ x v.1)

private lemma cond_of_le {μ₀ lam δ : ℝ} (hmin : μ₀ < -1)
    (hlam_le : lam ≤ (1 - δ) / (-μ₀ - 1)) : 0 ≤ (1 - δ) + lam * (1 + μ₀) := by
  have hden : 0 < -μ₀ - 1 := by linarith
  have hmul : lam * (-μ₀ - 1) ≤ 1 - δ := (le_div_iff₀ hden).mp hlam_le
  linarith

/-- Positive semidefiniteness of every hard-core curvature matrix $M_\sigma(\delta)$ when
$\lambda_{\min}(A_G) < -1$ and $\lambda \le (1 - \delta) / (-\lambda_{\min}(A_G) - 1)$. -/
theorem posSemidef_curvatureMatrix_hardCoreMeasure_of_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hlam : 0 < lam)
    (hmin : minAdjEigenvalue G < -1) (hlam_le : lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1))
    {σ : Finset V} (hσ : σ ∈ G.indepSets) :
    (curvatureMatrix G.indepSets (hardCoreMeasure G lam) δ σ).PosSemidef :=
  posSemidef_curvatureMatrix_hardCoreMeasure G hlam (cond_of_le hmin hlam_le) hσ

end CurvatureMatrix

/-! ### 4. Mixing-time bounds for the hard-core model -/

section HardCoreMixingBounds

/-- On any nonempty finite vertex type, `↥G.indepSets` is nontrivial (containing `∅` and a
singleton). -/
theorem nontrivial_indepSets_of_nonempty {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) : Nontrivial ↥G.indepSets := by
  obtain ⟨v⟩ := ‹Nonempty V›
  exact ⟨⟨⟨∅, G.empty_mem_indepSets⟩, ⟨{v}, G.singleton_mem_indepSets v⟩,
    fun h ↦ Finset.singleton_ne_empty v (congrArg Subtype.val h).symm⟩⟩

/-- Hard-core strict mixing-time bound in terms of the minimum stationary probability $\mu_{\min}$.
-/
theorem strictMixingTime_hardCore_le_log_mu_min {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (hcond : 0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G)) :
    (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      (((1 + lam) * (Fintype.card V : ℝ)) / δ) *
        Real.log (4 / Finset.univ.inf'
          (@Finset.univ_nonempty ↥G.indepSets _ ⟨⟨∅, G.empty_mem_indepSets⟩⟩)
          (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1)) := by
  have hnt : Nontrivial ↥G.indepSets := nontrivial_indepSets_of_nonempty G
  exact strictMixingTime_quarter_glauberDiscrete_le_of_posSemidef hδ
    (isDownwardClosed_indepSets G) (isFullSupportOn_hardCoreMeasure G hlam)
    (fun _ hσ ↦ posSemidef_curvatureMatrix_hardCoreMeasure G hlam hcond hσ)
    hlam.le (fun _ _ v ↦ birthRate_hardCoreMeasure_le G hlam v _)

/-- Hard-core mixing-time bound in terms of the minimum stationary probability $\mu_{\min}$. -/
theorem mixingTime_hardCore_le_log_mu_min {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hcond : 0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G)) :
    ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      (((1 + lam) * (Fintype.card V : ℝ)) / δ) *
        Real.log (4 / Finset.univ.inf'
          (@Finset.univ_nonempty ↥G.indepSets _ ⟨⟨∅, G.empty_mem_indepSets⟩⟩)
          (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1)) := by
  have hnt : Nontrivial ↥G.indepSets := nontrivial_indepSets_of_nonempty G
  exact mixingTime_quarter_glauberDiscrete_le_of_posSemidef hδ
    (isDownwardClosed_indepSets G) (isFullSupportOn_hardCoreMeasure G hlam)
    (fun _ hσ ↦ posSemidef_curvatureMatrix_hardCoreMeasure G hlam hcond hσ)
    hlam.le (fun _ _ v ↦ birthRate_hardCoreMeasure_le G hlam v _)

private lemma log_four_div_min_le_uniform {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    Real.log (4 / Finset.univ.inf'
      (@Finset.univ_nonempty ↥G.indepSets _ ⟨⟨∅, G.empty_mem_indepSets⟩⟩)
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1)) ≤
      2 * (Fintype.card V : ℝ) * Real.log (2 + lam + 1 / lam) := by
  let m : ℝ := Finset.univ.inf'
    (@Finset.univ_nonempty ↥G.indepSets _ ⟨⟨∅, G.empty_mem_indepSets⟩⟩)
    (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1)
  have hm_ge := min_hardCoreMeasure_ge G hlam
  have hmin_pos : 0 < min 1 lam := lt_min zero_lt_one hlam
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hm_lb_pos : 0 < (min 1 lam / (1 + lam)) ^ Fintype.card V :=
    pow_pos (div_pos hmin_pos h1lam_pos) _
  have hm_pos : 0 < m := lt_of_lt_of_le hm_lb_pos hm_ge
  have h4_le : (4 : ℝ) ≤ 2 + lam + 1 / lam := by
    have hlam_inv : 2 ≤ lam + 1 / lam := by
      have hsq : 0 ≤ (lam - 1) ^ 2 := sq_nonneg _
      have hmul := mul_div_cancel₀ (1 : ℝ) hlam.ne'
      nlinarith [div_pos zero_lt_one hlam]
    linarith
  have hratio_le : (1 + lam) / min 1 lam ≤ 2 + lam + 1 / lam := by
    have hinv_pos : 0 < 1 / min 1 lam := div_pos zero_lt_one hmin_pos
    rcases le_total lam 1 with hle1 | hge1
    · rw [min_eq_right hle1]
      have hid : (1 + lam) / lam = 1 / lam + 1 := by field_simp [hlam.ne']
      rw [hid]; linarith
    · rw [min_eq_left hge1, div_one]
      have hinv_nn : 0 ≤ 1 / lam := div_nonneg zero_le_one hlam.le
      linarith
  have hbase_pos : 0 < 2 + lam + 1 / lam := by linarith
  have h1_le_base : 1 ≤ 2 + lam + 1 / lam := by linarith
  have h4m_le : 4 / m ≤ (2 + lam + 1 / lam) ^ (2 * Fintype.card V) := by
    have h1 : 4 / m ≤ 4 / (min 1 lam / (1 + lam)) ^ Fintype.card V :=
      div_le_div_of_nonneg_left (by norm_num) hm_lb_pos hm_ge
    have h2 : 4 / (min 1 lam / (1 + lam)) ^ Fintype.card V =
        4 * ((1 + lam) / min 1 lam) ^ Fintype.card V := by
      rw [div_pow, div_div_eq_mul_div, div_pow, mul_div_assoc']
    have h3 : 4 * ((1 + lam) / min 1 lam) ^ Fintype.card V ≤
        (2 + lam + 1 / lam) * (2 + lam + 1 / lam) ^ Fintype.card V :=
      mul_le_mul h4_le
        (pow_le_pow_left₀ (div_nonneg h1lam_pos.le hmin_pos.le) hratio_le _)
        (pow_nonneg (div_nonneg h1lam_pos.le hmin_pos.le) _) hbase_pos.le
    have hpow_le : (2 + lam + 1 / lam) ^ (Fintype.card V + 1) ≤
        (2 + lam + 1 / lam) ^ (2 * Fintype.card V) :=
      pow_le_pow_right₀ h1_le_base (by have := Fintype.card_pos (α := V); omega)
    calc 4 / m ≤ 4 * ((1 + lam) / min 1 lam) ^ Fintype.card V := h1.trans_eq h2
      _ ≤ (2 + lam + 1 / lam) * (2 + lam + 1 / lam) ^ Fintype.card V := h3
      _ = (2 + lam + 1 / lam) ^ (Fintype.card V + 1) := by rw [pow_succ']
      _ ≤ (2 + lam + 1 / lam) ^ (2 * Fintype.card V) := hpow_le
  calc Real.log (4 / m)
      ≤ Real.log ((2 + lam + 1 / lam) ^ (2 * Fintype.card V)) :=
        Real.log_le_log (div_pos (by norm_num) hm_pos) h4m_le
    _ = ((2 * Fintype.card V : ℕ) : ℝ) * Real.log (2 + lam + 1 / lam) := Real.log_pow _ _
    _ = 2 * (Fintype.card V : ℝ) * Real.log (2 + lam + 1 / lam) := by push_cast; ring

/-- Repaired global strict mixing-time bound for the hard-core model valid for all $\lambda > 0$:
$T_{\mathrm{mix}}^{\mathrm{strict}}(P_{\mathrm{GD}}) \le
2 (1 + \lambda) \frac{|V|^2}{\delta} \log(2 + \lambda + 1/\lambda)$. -/
theorem strictMixingTime_hardCore_le_uniform {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hcond : 0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G)) :
    (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      2 * ((1 + lam) * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + lam + 1 / lam)) := by
  have hlog := log_four_div_min_le_uniform G hlam
  have hcoeff : 0 ≤ ((1 + lam) * (Fintype.card V : ℝ)) / δ := by positivity
  calc (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
        (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ)
      ≤ (((1 + lam) * (Fintype.card V : ℝ)) / δ) *
          Real.log (4 / Finset.univ.inf'
            (@Finset.univ_nonempty ↥G.indepSets _ ⟨⟨∅, G.empty_mem_indepSets⟩⟩)
            (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1)) :=
        strictMixingTime_hardCore_le_log_mu_min G hδ hlam hcond
    _ ≤ (((1 + lam) * (Fintype.card V : ℝ)) / δ) *
          (2 * (Fintype.card V : ℝ) * Real.log (2 + lam + 1 / lam)) :=
        mul_le_mul_of_nonneg_left hlog hcoeff
    _ = 2 * ((1 + lam) * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + lam + 1 / lam)) := by
        ring

/-- Repaired global mixing-time bound for the hard-core model valid for all $\lambda > 0$:
$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le
2 (1 + \lambda) \frac{|V|^2}{\delta} \log(2 + \lambda + 1/\lambda)$. -/
theorem mixingTime_hardCore_le_uniform {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hcond : 0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G)) :
    ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      2 * ((1 + lam) * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + lam + 1 / lam)) := by
  have hlog := log_four_div_min_le_uniform G hlam
  have hcoeff : 0 ≤ ((1 + lam) * (Fintype.card V : ℝ)) / δ := by positivity
  calc ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
        (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ)
      ≤ (((1 + lam) * (Fintype.card V : ℝ)) / δ) *
          Real.log (4 / Finset.univ.inf'
            (@Finset.univ_nonempty ↥G.indepSets _ ⟨⟨∅, G.empty_mem_indepSets⟩⟩)
            (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1)) :=
        mixingTime_hardCore_le_log_mu_min G hδ hlam hcond
    _ ≤ (((1 + lam) * (Fintype.card V : ℝ)) / δ) *
          (2 * (Fintype.card V : ℝ) * Real.log (2 + lam + 1 / lam)) :=
        mul_le_mul_of_nonneg_left hlog hcoeff
    _ = 2 * ((1 + lam) * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + lam + 1 / lam)) := by
        ring

/-- Repaired global strict mixing-time bound under the eigenvalue threshold
$\lambda \le (1 - \delta) / (-\lambda_{\min}(A_G) - 1)$. -/
theorem strictMixingTime_hardCore_le_uniform_of_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (hmin : minAdjEigenvalue G < -1)
    (hlam_le : lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1)) :
    (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      2 * ((1 + lam) * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + lam + 1 / lam)) :=
  strictMixingTime_hardCore_le_uniform G hδ hlam (cond_of_le hmin hlam_le)

/-- Repaired global mixing-time bound under the eigenvalue threshold
$\lambda \le (1 - \delta) / (-\lambda_{\min}(A_G) - 1)$. -/
theorem mixingTime_hardCore_le_uniform_of_le {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hmin : minAdjEigenvalue G < -1) (hlam_le : lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1)) :
    ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      2 * ((1 + lam) * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + lam + 1 / lam)) :=
  mixingTime_hardCore_le_uniform G hδ hlam (cond_of_le hmin hlam_le)

private lemma uniform_le_six_log_two_add_inv {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    2 * (1 + lam) * Real.log (2 + lam + 1 / lam) ≤ 6 * Real.log (2 + 1 / lam) := by
  have hx1 : 1 ≤ 1 / lam := (one_le_div hlam).mpr hlam1
  have hbase_pos : 0 < 2 + lam + 1 / lam := by positivity
  have h2x_pos : 0 < 2 + 1 / lam := by positivity
  have hlog_nn : 0 ≤ Real.log (2 + 1 / lam) := Real.log_nonneg (by linarith)
  have hpow : (2 + lam + 1 / lam) ^ 2 ≤ (2 + 1 / lam) ^ 3 := by
    have hle : 2 + lam + 1 / lam ≤ 3 + 1 / lam := by linarith
    have hsq : (2 + lam + 1 / lam) ^ 2 ≤ (3 + 1 / lam) ^ 2 :=
      pow_le_pow_left₀ hbase_pos.le hle 2
    have hpoly : (3 + 1 / lam) ^ 2 ≤ (2 + 1 / lam) ^ 3 := by
      nlinarith [sq_nonneg (1 / lam - 1)]
    exact hsq.trans hpoly
  have hlog_le : 2 * Real.log (2 + lam + 1 / lam) ≤ 3 * Real.log (2 + 1 / lam) := by
    have h1 := Real.log_le_log (pow_pos hbase_pos 2) hpow
    rwa [Real.log_pow, Real.log_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h1
  calc 2 * (1 + lam) * Real.log (2 + lam + 1 / lam)
      = (1 + lam) * (2 * Real.log (2 + lam + 1 / lam)) := by ring
    _ ≤ 2 * (3 * Real.log (2 + 1 / lam)) :=
        mul_le_mul (by linarith) hlog_le
          (mul_nonneg zero_le_two (Real.log_nonneg (by linarith))) zero_le_two
    _ = 6 * Real.log (2 + 1 / lam) := by ring

/-- Strict mixing-time bound for activity $\lambda \in (0, 1]$:
$T_{\mathrm{mix}}^{\mathrm{strict}}(P_{\mathrm{GD}}) \le
6 \frac{|V|^2}{\delta} \log(2 + 1/\lambda)$. -/
theorem strictMixingTime_hardCore_le_of_le_one {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hcond : 0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G)) :
    (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      6 * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + 1 / lam) := by
  have h1 := strictMixingTime_hardCore_le_uniform G hδ hlam hcond
  have h2 := uniform_le_six_log_two_add_inv hlam hlam1
  have hc : 0 ≤ (Fintype.card V : ℝ) ^ 2 / δ := by positivity
  calc (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
        (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ)
      ≤ (2 * (1 + lam) * Real.log (2 + lam + 1 / lam)) * ((Fintype.card V : ℝ) ^ 2 / δ) := by
        linarith
    _ ≤ (6 * Real.log (2 + 1 / lam)) * ((Fintype.card V : ℝ) ^ 2 / δ) :=
        mul_le_mul_of_nonneg_right h2 hc
    _ = 6 * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + 1 / lam) := by ring

/-- Mixing-time bound for activity $\lambda \in (0, 1]$:
$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le 6 \frac{|V|^2}{\delta} \log(2 + 1/\lambda)$. -/
theorem mixingTime_hardCore_le_of_le_one {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) (hcond : 0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G)) :
    ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      6 * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + 1 / lam) := by
  have h1 := mixingTime_hardCore_le_uniform G hδ hlam hcond
  have h2 := uniform_le_six_log_two_add_inv hlam hlam1
  have hc : 0 ≤ (Fintype.card V : ℝ) ^ 2 / δ := by positivity
  calc ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
        (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ)
      ≤ (2 * (1 + lam) * Real.log (2 + lam + 1 / lam)) * ((Fintype.card V : ℝ) ^ 2 / δ) := by
        linarith
    _ ≤ (6 * Real.log (2 + 1 / lam)) * ((Fintype.card V : ℝ) ^ 2 / δ) :=
        mul_le_mul_of_nonneg_right h2 hc
    _ = 6 * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + 1 / lam) := by ring

/-- Strict mixing-time bound for activity $\lambda \in (0, 1]$ under the eigenvalue threshold. -/
theorem strictMixingTime_hardCore_le_of_le_one_of_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hmin : minAdjEigenvalue G < -1)
    (hlam_le : lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1)) :
    (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      6 * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + 1 / lam) :=
  strictMixingTime_hardCore_le_of_le_one G hδ hlam hlam1 (cond_of_le hmin hlam_le)

/-- Mixing-time bound for activity $\lambda \in (0, 1]$ under the eigenvalue threshold. -/
theorem mixingTime_hardCore_le_of_le_one_of_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hmin : minAdjEigenvalue G < -1)
    (hlam_le : lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1)) :
    ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      6 * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 + 1 / lam) :=
  mixingTime_hardCore_le_of_le_one G hδ hlam hlam1 (cond_of_le hmin hlam_le)

private lemma mul_log_four_div_min_le_bound {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {lam δ c : ℝ} (hδ : 0 < δ) (hlam : 0 < lam) (hc₁ : c < 1)
    (hlam_c : lam ≤ c) :
    (((1 + lam) * (Fintype.card V : ℝ)) / δ) *
        Real.log (4 / Finset.univ.inf'
          (@Finset.univ_nonempty ↥G.indepSets _ ⟨⟨∅, G.empty_mem_indepSets⟩⟩)
          (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1)) ≤
      6 * (1 + Real.log 2 / Real.log (1 / c)) *
        (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) := by
  let m : ℝ := Finset.univ.inf'
    (@Finset.univ_nonempty ↥G.indepSets _ ⟨⟨∅, G.empty_mem_indepSets⟩⟩)
    (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1)
  have hlam1 : lam ≤ 1 := hlam_c.trans hc₁.le
  have hc₀ : 0 < c := hlam.trans_le hlam_c
  have hm_ge := min_hardCoreMeasure_ge G hlam
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hm_lb_pos : 0 < (min 1 lam / (1 + lam)) ^ Fintype.card V :=
    pow_pos (div_pos (lt_min zero_lt_one hlam) h1lam_pos) _
  have hm_pos : 0 < m := lt_of_lt_of_le hm_lb_pos hm_ge
  have h2lam_pos : 0 < 2 / lam := div_pos zero_lt_two hlam
  have h2lam_ge_two : 2 ≤ 2 / lam := (le_div_iff₀ hlam).mpr (by linarith)
  have h4_le : (4 : ℝ) ≤ (2 / lam) ^ 2 := by nlinarith
  have hratio_le : (1 + lam) / min 1 lam ≤ 2 / lam := by
    rw [min_eq_right hlam1]
    have hid : (1 + lam) / lam = 1 / lam + 1 := by field_simp [hlam.ne']
    have hone_le : 1 ≤ 1 / lam := (one_le_div hlam).mpr hlam1
    rw [hid, show (2 : ℝ) / lam = 1 / lam + 1 / lam by ring]
    linarith
  have h4m_le : 4 / m ≤ (2 / lam) ^ (3 * Fintype.card V) := by
    have h1 : 4 / m ≤ 4 / (min 1 lam / (1 + lam)) ^ Fintype.card V :=
      div_le_div_of_nonneg_left (by norm_num) hm_lb_pos hm_ge
    have h2 : 4 / (min 1 lam / (1 + lam)) ^ Fintype.card V =
        4 * ((1 + lam) / min 1 lam) ^ Fintype.card V := by
      rw [div_pow, div_div_eq_mul_div, div_pow, mul_div_assoc']
    have h3 : 4 * ((1 + lam) / min 1 lam) ^ Fintype.card V ≤
        (2 / lam) ^ 2 * (2 / lam) ^ Fintype.card V :=
      mul_le_mul h4_le
        (pow_le_pow_left₀ (div_nonneg h1lam_pos.le (lt_min zero_lt_one hlam).le) hratio_le _)
        (pow_nonneg (div_nonneg h1lam_pos.le (lt_min zero_lt_one hlam).le) _)
        (pow_nonneg h2lam_pos.le _)
    have hpow_le : (2 / lam) ^ (Fintype.card V + 2) ≤ (2 / lam) ^ (3 * Fintype.card V) :=
      pow_le_pow_right₀ (by linarith) (by have := Fintype.card_pos (α := V); omega)
    calc 4 / m ≤ 4 * ((1 + lam) / min 1 lam) ^ Fintype.card V := h1.trans_eq h2
      _ ≤ (2 / lam) ^ 2 * (2 / lam) ^ Fintype.card V := h3
      _ = (2 / lam) ^ (Fintype.card V + 2) := by rw [← pow_add, add_comm]
      _ ≤ (2 / lam) ^ (3 * Fintype.card V) := hpow_le
  have hlog_4m : Real.log (4 / m) ≤ 3 * (Fintype.card V : ℝ) * Real.log (2 / lam) := by
    calc Real.log (4 / m)
        ≤ Real.log ((2 / lam) ^ (3 * Fintype.card V)) :=
          Real.log_le_log (div_pos (by norm_num) hm_pos) h4m_le
      _ = ((3 * Fintype.card V : ℕ) : ℝ) * Real.log (2 / lam) := Real.log_pow _ _
      _ = 3 * (Fintype.card V : ℝ) * Real.log (2 / lam) := by push_cast; ring
  have hlogc_pos : 0 < Real.log (1 / c) := Real.log_pos ((one_lt_div hc₀).mpr hc₁)
  have hlogc_le : Real.log (1 / c) ≤ Real.log (1 / lam) :=
    Real.log_le_log (div_pos zero_lt_one hc₀) (div_le_div_of_nonneg_left zero_le_one hlam hlam_c)
  have hlog2_le : Real.log 2 ≤ (Real.log 2 / Real.log (1 / c)) * Real.log (1 / lam) := by
    have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc Real.log 2 = (Real.log 2 / Real.log (1 / c)) * Real.log (1 / c) := by
          field_simp [hlogc_pos.ne']
      _ ≤ (Real.log 2 / Real.log (1 / c)) * Real.log (1 / lam) :=
          mul_le_mul_of_nonneg_left hlogc_le (div_nonneg hlog2_nn hlogc_pos.le)
  have hlog_2lam : Real.log (2 / lam) ≤
      (1 + Real.log 2 / Real.log (1 / c)) * Real.log (1 / lam) := by
    have hmul : 2 / lam = 2 * (1 / lam) := by ring
    rw [hmul, Real.log_mul (by norm_num) (div_pos zero_lt_one hlam).ne']
    linarith
  have hlog_2lam_nn : 0 ≤ Real.log (2 / lam) := Real.log_nonneg (by linarith)
  have hcoeff1 : (((1 + lam) * (Fintype.card V : ℝ)) / δ) ≤
      (2 * (Fintype.card V : ℝ)) / δ := by
    gcongr; linarith
  calc (((1 + lam) * (Fintype.card V : ℝ)) / δ) * Real.log (4 / m)
      ≤ (((1 + lam) * (Fintype.card V : ℝ)) / δ) *
          (3 * (Fintype.card V : ℝ) * Real.log (2 / lam)) :=
        mul_le_mul_of_nonneg_left hlog_4m (by positivity)
    _ ≤ ((2 * (Fintype.card V : ℝ)) / δ) * (3 * (Fintype.card V : ℝ) * Real.log (2 / lam)) :=
        mul_le_mul_of_nonneg_right hcoeff1 (by positivity)
    _ = 6 * ((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (2 / lam) := by ring
    _ ≤ 6 * ((Fintype.card V : ℝ) ^ 2 / δ) *
          ((1 + Real.log 2 / Real.log (1 / c)) * Real.log (1 / lam)) :=
        mul_le_mul_of_nonneg_left hlog_2lam (by positivity)
    _ = 6 * (1 + Real.log 2 / Real.log (1 / c)) *
          (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) := by ring

/-- Bounded-activity strict mixing-time bound for $\lambda \le c < 1$:
$T_{\mathrm{mix}}^{\mathrm{strict}}(P_{\mathrm{GD}}) \le
6 (1 + \frac{\log 2}{\log(1/c)}) \frac{|V|^2}{\delta} \log \frac{1}{\lambda}$. -/
theorem strictMixingTime_hardCore_le_of_le_bound {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ c : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (hc₁ : c < 1) (hlam_c : lam ≤ c)
    (hcond : 0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G)) :
    (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      6 * (1 + Real.log 2 / Real.log (1 / c)) *
        (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) :=
  (strictMixingTime_hardCore_le_log_mu_min G hδ hlam hcond).trans
    (mul_log_four_div_min_le_bound G hδ hlam hc₁ hlam_c)

/-- Bounded-activity mixing-time bound for $\lambda \le c < 1$:
$T_{\mathrm{mix}}(P_{\mathrm{GD}}) \le
6 (1 + \frac{\log 2}{\log(1/c)}) \frac{|V|^2}{\delta} \log \frac{1}{\lambda}$. -/
theorem mixingTime_hardCore_le_of_le_bound {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ c : ℝ} (hδ : 0 < δ) (hlam : 0 < lam)
    (hc₁ : c < 1) (hlam_c : lam ≤ c) (hcond : 0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G)) :
    ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      6 * (1 + Real.log 2 / Real.log (1 / c)) *
        (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) :=
  (mixingTime_hardCore_le_log_mu_min G hδ hlam hcond).trans
    (mul_log_four_div_min_le_bound G hδ hlam hc₁ hlam_c)

/-- Bounded-activity strict mixing-time bound under the eigenvalue threshold
$\lambda \le (1 - \delta) / (-\lambda_{\min}(A_G) - 1)$ and $\lambda \le c < 1$. -/
theorem strictMixingTime_hardCore_le_of_le_bound_of_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ c : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (hc₁ : c < 1) (hlam_c : lam ≤ c) (hmin : minAdjEigenvalue G < -1)
    (hlam_le : lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1)) :
    (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      6 * (1 + Real.log 2 / Real.log (1 / c)) *
        (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) :=
  strictMixingTime_hardCore_le_of_le_bound G hδ hlam hc₁ hlam_c (cond_of_le hmin hlam_le)

/-- Bounded-activity mixing-time bound under the eigenvalue threshold
$\lambda \le (1 - \delta) / (-\lambda_{\min}(A_G) - 1)$ and $\lambda \le c < 1$. -/
theorem mixingTime_hardCore_le_of_le_bound_of_le {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ c : ℝ} (hδ : 0 < δ)
    (hlam : 0 < lam) (hc₁ : c < 1) (hlam_c : lam ≤ c) (hmin : minAdjEigenvalue G < -1)
    (hlam_le : lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1)) :
    ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
      6 * (1 + Real.log 2 / Real.log (1 / c)) *
        (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) :=
  mixingTime_hardCore_le_of_le_bound G hδ hlam hc₁ hlam_c (cond_of_le hmin hlam_le)

private lemma explicit_const_pos {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) :
    0 < 6 * (1 + Real.log 2 / Real.log (1 / c)) := by
  have hlogc_pos : 0 < Real.log (1 / c) := Real.log_pos ((one_lt_div hc.1).mpr hc.2)
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hdiv_nn : 0 ≤ Real.log 2 / Real.log (1 / c) := div_nonneg hlog2_nn hlogc_pos.le
  linarith

universe u

/-- Universal bounded-activity $O((n^2 / \delta) \log(1/\lambda))$ strict mixing-time bound:
for every $c \in (0, 1)$, there exists $C > 0$ valid across all graphs and all $\lambda \in (0, c]$
satisfying $0 \le (1 - \delta) + \lambda(1 + \lambda_{\min}(A_G))$. -/
theorem exists_const_strictMixingTime_hardCore_le :
    ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ},
        0 < δ → 0 < lam → lam ≤ c →
        0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G) →
        (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
          (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
          C * (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) := by
  intro c hc
  refine ⟨6 * (1 + Real.log 2 / Real.log (1 / c)), explicit_const_pos hc, ?_⟩
  intro V _ _ _ G _ lam δ hδ hlam hlam_c hcond
  exact strictMixingTime_hardCore_le_of_le_bound G hδ hlam hc.2 hlam_c hcond

/-- Universal bounded-activity $O((n^2 / \delta) \log(1/\lambda))$ mixing-time bound:
for every $c \in (0, 1)$, there exists $C > 0$ valid across all graphs and all $\lambda \in (0, c]$
satisfying $0 \le (1 - \delta) + \lambda(1 + \lambda_{\min}(A_G))$. -/
theorem exists_const_mixingTime_hardCore_le :
    ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ},
        0 < δ → 0 < lam → lam ≤ c →
        0 ≤ (1 - δ) + lam * (1 + minAdjEigenvalue G) →
        ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
          (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
          C * (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) := by
  intro c hc
  refine ⟨6 * (1 + Real.log 2 / Real.log (1 / c)), explicit_const_pos hc, ?_⟩
  intro V _ _ _ G _ lam δ hδ hlam hlam_c hcond
  exact mixingTime_hardCore_le_of_le_bound G hδ hlam hc.2 hlam_c hcond

/-- Universal bounded-activity $O((n^2 / \delta) \log(1/\lambda))$ strict mixing-time bound under
the eigenvalue threshold $\lambda \le (1 - \delta) / (-\lambda_{\min}(A_G) - 1)$. -/
theorem exists_const_strictMixingTime_hardCore_le_of_le :
    ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ},
        0 < δ → 0 < lam → lam ≤ c → minAdjEigenvalue G < -1 →
        lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1) →
        (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
          (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
          C * (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) := by
  intro c hc
  refine ⟨6 * (1 + Real.log 2 / Real.log (1 / c)), explicit_const_pos hc, ?_⟩
  intro V _ _ _ G _ lam δ hδ hlam hlam_c hmin hlam_le
  exact strictMixingTime_hardCore_le_of_le_bound_of_le G hδ hlam hc.2 hlam_c hmin hlam_le

/-- Universal bounded-activity $O((n^2 / \delta) \log(1/\lambda))$ mixing-time bound under the
eigenvalue threshold $\lambda \le (1 - \delta) / (-\lambda_{\min}(A_G) - 1)$. -/
theorem exists_const_mixingTime_hardCore_le_of_le :
    ∀ c ∈ Set.Ioo (0 : ℝ) 1, ∃ C > 0,
      ∀ {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] {lam δ : ℝ},
        0 < δ → 0 < lam → lam ≤ c → minAdjEigenvalue G < -1 →
        lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1) →
        ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
          (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
          C * (((Fintype.card V : ℝ) ^ 2 / δ) * Real.log (1 / lam)) := by
  intro c hc
  refine ⟨6 * (1 + Real.log 2 / Real.log (1 / c)), explicit_const_pos hc, ?_⟩
  intro V _ _ _ G _ lam δ hδ hlam hlam_c hmin hlam_le
  exact mixingTime_hardCore_le_of_le_bound_of_le G hδ hlam hc.2 hlam_c hmin hlam_le

end HardCoreMixingBounds

/-! ### 5. Non-vacuity and counterexamples on the 3-vertex path graph -/

section PathThreeWitnesses

/-- Minimum adjacency eigenvalue of the 3-vertex path graph $P_3$ equals $-\sqrt{2}$. -/
theorem minAdjEigenvalue_pathGraph_three :
    minAdjEigenvalue (SimpleGraph.pathGraph 3) = -√2 := by
  rw [minAdjEigenvalue_def]
  have heig := SimpleGraph.adjEigenvalues_pathGraph_eq_pathAdjEigenvalue 3 ⟨2, by decide⟩
  have hid :
      (⟨Fintype.card (Fin 3) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ :
          Fin (Fintype.card (Fin 3))) =
        Fin.cast (Fintype.card_fin 3).symm ⟨2, by decide⟩ := Fin.ext rfl
  rw [hid, heig, SimpleGraph.pathAdjEigenvalue_apply]
  simp only [Nat.cast_ofNat]
  have harg : ((2 : ℝ) + 1) * Real.pi / ((3 : ℝ) + 1) = Real.pi - Real.pi / 4 := by ring
  rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]
  ring

/-- The minimum adjacency eigenvalue of $P_3$ is strictly less than $-1$. -/
theorem minAdjEigenvalue_pathGraph_three_lt_neg_one :
    minAdjEigenvalue (SimpleGraph.pathGraph 3) < -1 := by
  rw [minAdjEigenvalue_pathGraph_three]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

private lemma pathGraph_three_le_threshold {lam : ℝ} (hlam : lam ≤ 3 / 2) :
    lam ≤ (1 - (1 / 4 : ℝ)) / (-minAdjEigenvalue (SimpleGraph.pathGraph 3) - 1) := by
  rw [minAdjEigenvalue_pathGraph_three]
  have hsqrt_pos : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hsqrt_sq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_gt : 1 < √2 := by nlinarith
  have hsqrt_lt : √2 < 3 / 2 := by nlinarith
  have hden_pos : 0 < -(-√2) - 1 := by linarith
  refine (le_div_iff₀ hden_pos).mpr ?_
  nlinarith

/-- Non-vacuity witness on $P_3$ (`SimpleGraph.pathGraph 3`) with $\delta = 1/4$ and
$\lambda = 1/2$: all hypotheses of the hard-core spectral-gap and mixing-time theorems hold
simultaneously. -/
theorem pathGraph_three_hardCore_nonvacuity :
    0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧ (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 / 2 ∧
      minAdjEigenvalue (SimpleGraph.pathGraph 3) < -1 ∧
      (1 / 2 : ℝ) ≤ (1 - (1 / 4 : ℝ)) / (-minAdjEigenvalue (SimpleGraph.pathGraph 3) - 1) ∧
      (∀ σ ∈ (SimpleGraph.pathGraph 3).indepSets,
        (curvatureMatrix (SimpleGraph.pathGraph 3).indepSets
          (hardCoreMeasure (SimpleGraph.pathGraph 3) (1 / 2)) (1 / 4) σ).PosSemidef) ∧
      (1 / 4 : ℝ) ≤
        glauberSpectralGap (SimpleGraph.pathGraph 3).indepSets
          (hardCoreMeasure (SimpleGraph.pathGraph 3) (1 / 2)) ∧
      (strictMixingTime
        (glauberDiscrete (SimpleGraph.pathGraph 3).indepSets
          (hardCoreMeasure (SimpleGraph.pathGraph 3) (1 / 2)))
        (fun σ : ↥(SimpleGraph.pathGraph 3).indepSets ↦
          hardCoreMeasure (SimpleGraph.pathGraph 3) (1 / 2) σ.1) (1 / 4 : ℝ) : ℝ) ≤
        12 * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / (1 / 2 : ℝ))) := by
  let G := SimpleGraph.pathGraph 3
  let δ : ℝ := (1 / 4 : ℝ)
  let lam : ℝ := (1 / 2 : ℝ)
  have hnt : Nontrivial ↥G.indepSets := nontrivial_indepSets_of_nonempty G
  have hmin : minAdjEigenvalue G < -1 := minAdjEigenvalue_pathGraph_three_lt_neg_one
  have hthr : lam ≤ (1 - δ) / (-minAdjEigenvalue G - 1) :=
    pathGraph_three_le_threshold (by norm_num)
  have hpsd :
      ∀ σ ∈ G.indepSets, (curvatureMatrix G.indepSets (hardCoreMeasure G lam) δ σ).PosSemidef :=
    fun _ hσ ↦ posSemidef_curvatureMatrix_hardCoreMeasure_of_le G (by norm_num) hmin hthr hσ
  have hgap : δ ≤ glauberSpectralGap G.indepSets (hardCoreMeasure G lam) :=
    le_glauberSpectralGap_of_posSemidef (isDownwardClosed_indepSets G)
      (isFullSupportOn_hardCoreMeasure G (by norm_num)) hpsd
  have hmix := strictMixingTime_hardCore_le_of_le_bound_of_le G (by norm_num) (by norm_num)
    (c := (1 / 2 : ℝ)) (by norm_num) le_rfl hmin hthr
  have hdiv : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by norm_num
  rw [hdiv, div_self (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'] at hmix
  have hmix' :
      (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
        (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ≤
        12 * (((Fintype.card (Fin 3) : ℝ) ^ 2 / δ) * Real.log (1 / lam)) := by
    linarith
  exact ⟨by norm_num, by norm_num, by norm_num, le_rfl, hmin, hthr, hpsd, hgap, hmix'⟩

/-- On any nontrivial finite state space, the worst-case TV distance at time `0` exceeds `1 / 4`
for every probability distribution $\pi$. -/
theorem quarter_lt_maxTvDist_zero {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    (P : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π) :
    (1 / 4 : ℝ) < P.maxTvDist π 0 := by
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty π
  have hhalf : π x₀ ≤ 1 / 2 := hx₀.symm ▸ hπ.inf'_le_half
  have hsum_erase : ∑ y ∈ Finset.univ.erase x₀, π y = 1 - π x₀ := by
    have hadd := Finset.add_sum_erase Finset.univ π (Finset.mem_univ x₀)
    rw [hπ.sum_eq_one] at hadd
    linarith
  have htv : tvDistVec ((P ^ 0) x₀) π = 1 - π x₀ := by
    rw [tvDistVec_apply, pow_zero, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₀)]
    have h0 : |((1 : Matrix S S ℝ) x₀ x₀) - π x₀| = 1 - π x₀ := by
      rw [Matrix.one_apply_eq, abs_of_nonneg (sub_nonneg.mpr (hπ.le_one x₀))]
    have h1 : ∑ y ∈ Finset.univ.erase x₀, |((1 : Matrix S S ℝ) x₀ y) - π y| = 1 - π x₀ := by
      have hcongr :
          ∑ y ∈ Finset.univ.erase x₀, |((1 : Matrix S S ℝ) x₀ y) - π y| =
            ∑ y ∈ Finset.univ.erase x₀, π y :=
        Finset.sum_congr rfl fun y hy ↦ by
          rw [Matrix.one_apply_ne (Finset.ne_of_mem_erase hy).symm, zero_sub, abs_neg,
            abs_of_nonneg (hπ.nonneg y)]
      rw [hcongr, hsum_erase]
    rw [h0, h1]
    ring
  have hle : tvDistVec ((P ^ 0) x₀) π ≤ P.maxTvDist π 0 := by
    rw [Matrix.maxTvDist_eq_sup']
    exact Finset.le_sup' (fun x : S ↦ tvDistVec ((P ^ 0) x) π) (Finset.mem_univ x₀)
  linarith

/-- On a nontrivial finite state space, whenever the strict mixing time is finite it is at least
`1`. -/
theorem one_le_strictMixingTime_of_nontrivial {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] (P : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π)
    (hex : ∃ t : ℕ, P.maxTvDist π t < 1 / 4) :
    1 ≤ strictMixingTime P π (1 / 4 : ℝ) := by
  by_contra hlt
  have h0 : strictMixingTime P π (1 / 4 : ℝ) = 0 := by omega
  have hmem : P.maxTvDist π (strictMixingTime P π (1 / 4 : ℝ)) < 1 / 4 := by
    rw [strictMixingTime_def] at h0 ⊢
    exact Nat.sInf_mem (s := {t : ℕ | P.maxTvDist π t < 1 / 4}) hex
  rw [h0] at hmem
  exact absurd (quarter_lt_maxTvDist_zero P hπ) (not_lt.mpr hmem.le)

/-- On a nontrivial finite state space, whenever the mixing time is finite it is at least `1`. -/
theorem one_le_mixingTime_of_nontrivial {S : Type*} [Fintype S] [DecidableEq S] [Nontrivial S]
    (P : Matrix S S ℝ) {π : S → ℝ} (hπ : IsProbDist π)
    (hex : ∃ t : ℕ, P.maxTvDist π t ≤ 1 / 4) :
    1 ≤ P.mixingTime π (1 / 4 : ℝ) := by
  by_contra hlt
  have h0 : P.mixingTime π (1 / 4 : ℝ) = 0 := by omega
  have hmem := Matrix.maxTvDist_mixingTime_le hex
  rw [h0] at hmem
  exact absurd (quarter_lt_maxTvDist_zero P hπ) (not_lt.mpr hmem)

private lemma hardCore_exists_maxTvDist_lt_quarter {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    ∃ t : ℕ, (glauberDiscrete G.indepSets (hardCoreMeasure G lam)).maxTvDist
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) t < 1 / 4 := by
  have hX := isDownwardClosed_indepSets G
  have hμ := isFullSupportOn_hardCoreMeasure G hlam
  have hP := isStochasticMatrix_glauberDiscrete hX hμ
  have hrev := isReversibleMeasure_glauberDiscrete hμ
  have hPrim := isPrimitive_glauberDiscrete hX hμ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (hPrim.tendsto_maxTvDist hP (hrev.isStationaryMeasure hP) hμ.isProbDist_subtype)
    (1 / 4 : ℝ) (by norm_num)
  have hNt := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.maxTvDist_nonneg _ _ N)] at hNt
  exact ⟨N, hNt⟩

private lemma one_le_hardCore_mixingTimes {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) {lam : ℝ} (hlam : 0 < lam) :
    (1 : ℝ) ≤ (strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
        (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) ∧
      (1 : ℝ) ≤ ((glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
        (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) : ℝ) := by
  have hnt : Nontrivial ↥G.indepSets := nontrivial_indepSets_of_nonempty G
  have hμ := isFullSupportOn_hardCoreMeasure G hlam
  obtain ⟨t, ht⟩ := hardCore_exists_maxTvDist_lt_quarter G hlam
  have h1 : 1 ≤ strictMixingTime (glauberDiscrete G.indepSets (hardCoreMeasure G lam))
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) :=
    one_le_strictMixingTime_of_nontrivial _ hμ.isProbDist_subtype ⟨t, ht⟩
  have h2 : 1 ≤ (glauberDiscrete G.indepSets (hardCoreMeasure G lam)).mixingTime
      (fun σ : ↥G.indepSets ↦ hardCoreMeasure G lam σ.1) (1 / 4 : ℝ) :=
    one_le_mixingTime_of_nontrivial _ hμ.isProbDist_subtype ⟨t, ht.le⟩
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private lemma hardCore_pathGraph_three_counterexample_aux {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ 3 / 2)
    (hbound : ∀ C : ℝ, 0 < C →
      C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / lam)) < 1) :
    0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧
      minAdjEigenvalue (SimpleGraph.pathGraph 3) < -1 ∧ 0 < lam ∧
      lam ≤ (1 - (1 / 4 : ℝ)) / (-minAdjEigenvalue (SimpleGraph.pathGraph 3) - 1) ∧
      ∀ C : ℝ, 0 < C →
        C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / lam)) <
          (strictMixingTime
            (glauberDiscrete (SimpleGraph.pathGraph 3).indepSets
              (hardCoreMeasure (SimpleGraph.pathGraph 3) lam))
            (fun σ : ↥(SimpleGraph.pathGraph 3).indepSets ↦
              hardCoreMeasure (SimpleGraph.pathGraph 3) lam σ.1) (1 / 4 : ℝ) : ℝ) ∧
        C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / lam)) <
          ((glauberDiscrete (SimpleGraph.pathGraph 3).indepSets
            (hardCoreMeasure (SimpleGraph.pathGraph 3) lam)).mixingTime
            (fun σ : ↥(SimpleGraph.pathGraph 3).indepSets ↦
              hardCoreMeasure (SimpleGraph.pathGraph 3) lam σ.1) (1 / 4 : ℝ) : ℝ) := by
  have hmin : minAdjEigenvalue (SimpleGraph.pathGraph 3) < -1 :=
    minAdjEigenvalue_pathGraph_three_lt_neg_one
  have hthr := pathGraph_three_le_threshold hlam_le
  obtain ⟨hm1, hm2⟩ := one_le_hardCore_mixingTimes (SimpleGraph.pathGraph 3) hlam_pos
  refine ⟨by norm_num, by norm_num, hmin, hlam_pos, hthr, fun C hC ↦ ?_⟩
  have hlt := hbound C hC
  exact ⟨lt_of_lt_of_le hlt hm1, lt_of_lt_of_le hlt hm2⟩

/-- Boundary counterexample at $\lambda = 1$ on $P_3$ with $\delta = 1/4$: all stated hypotheses
of the main hard-core mixing statement hold, yet $C (n^2 / \delta) \log(1/\lambda) = 0 < 1 \le
T_{\mathrm{mix}}$ for every $C > 0$. -/
theorem hardCore_erratum_counterexample_at_one :
    0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧
      minAdjEigenvalue (SimpleGraph.pathGraph 3) < -1 ∧ (0 : ℝ) < 1 ∧
      (1 : ℝ) ≤ (1 - (1 / 4 : ℝ)) / (-minAdjEigenvalue (SimpleGraph.pathGraph 3) - 1) ∧
      ∀ C : ℝ, 0 < C →
        C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / (1 : ℝ))) <
          (strictMixingTime
            (glauberDiscrete (SimpleGraph.pathGraph 3).indepSets
              (hardCoreMeasure (SimpleGraph.pathGraph 3) 1))
            (fun σ : ↥(SimpleGraph.pathGraph 3).indepSets ↦
              hardCoreMeasure (SimpleGraph.pathGraph 3) 1 σ.1) (1 / 4 : ℝ) : ℝ) ∧
        C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / (1 : ℝ))) <
          ((glauberDiscrete (SimpleGraph.pathGraph 3).indepSets
            (hardCoreMeasure (SimpleGraph.pathGraph 3) 1)).mixingTime
            (fun σ : ↥(SimpleGraph.pathGraph 3).indepSets ↦
              hardCoreMeasure (SimpleGraph.pathGraph 3) 1 σ.1) (1 / 4 : ℝ) : ℝ) :=
  hardCore_pathGraph_three_counterexample_aux (by norm_num) (by norm_num) fun C _ ↦ by
    simp

/-- Supercritical counterexample at $\lambda = 3/2$ on $P_3$ with $\delta = 1/4$: all stated
hypotheses hold, yet $C (n^2 / \delta) \log(1/\lambda) < 0 < 1 \le T_{\mathrm{mix}}$ for every
$C > 0$. -/
theorem hardCore_erratum_counterexample_gt_one :
    0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧
      minAdjEigenvalue (SimpleGraph.pathGraph 3) < -1 ∧ (0 : ℝ) < 3 / 2 ∧
      (3 / 2 : ℝ) ≤ (1 - (1 / 4 : ℝ)) / (-minAdjEigenvalue (SimpleGraph.pathGraph 3) - 1) ∧
      ∀ C : ℝ, 0 < C →
        C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / (3 / 2 : ℝ))) <
          (strictMixingTime
            (glauberDiscrete (SimpleGraph.pathGraph 3).indepSets
              (hardCoreMeasure (SimpleGraph.pathGraph 3) (3 / 2)))
            (fun σ : ↥(SimpleGraph.pathGraph 3).indepSets ↦
              hardCoreMeasure (SimpleGraph.pathGraph 3) (3 / 2) σ.1) (1 / 4 : ℝ) : ℝ) ∧
        C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / (3 / 2 : ℝ))) <
          ((glauberDiscrete (SimpleGraph.pathGraph 3).indepSets
            (hardCoreMeasure (SimpleGraph.pathGraph 3) (3 / 2))).mixingTime
            (fun σ : ↥(SimpleGraph.pathGraph 3).indepSets ↦
              hardCoreMeasure (SimpleGraph.pathGraph 3) (3 / 2) σ.1) (1 / 4 : ℝ) : ℝ) :=
  hardCore_pathGraph_three_counterexample_aux (by norm_num) (by norm_num) fun C hC ↦ by
    have hlog : Real.log (1 / (3 / 2 : ℝ)) < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hneg :
        C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / (3 / 2 : ℝ))) < 0 :=
      mul_neg_of_pos_of_neg hC (mul_neg_of_pos_of_neg (by norm_num) hlog)
    linarith

/-- Subcritical near-$1$ counterexample on $P_3$ with $\delta = 1/4$: no universal constant
$C > 0$ makes $T_{\mathrm{mix}} \le C (n^2 / \delta) \log(1/\lambda)$ hold uniformly over all
$\lambda \in (0, 1)$. -/
theorem hardCore_erratum_counterexample_lt_one :
    0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < 1 ∧
      minAdjEigenvalue (SimpleGraph.pathGraph 3) < -1 ∧
      ∀ C : ℝ, 0 < C →
        ∃ lam ∈ Set.Ioo (0 : ℝ) 1,
          lam ≤ (1 - (1 / 4 : ℝ)) / (-minAdjEigenvalue (SimpleGraph.pathGraph 3) - 1) ∧
          C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / lam)) <
            (strictMixingTime
              (glauberDiscrete (SimpleGraph.pathGraph 3).indepSets
                (hardCoreMeasure (SimpleGraph.pathGraph 3) lam))
              (fun σ : ↥(SimpleGraph.pathGraph 3).indepSets ↦
                hardCoreMeasure (SimpleGraph.pathGraph 3) lam σ.1) (1 / 4 : ℝ) : ℝ) ∧
          C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / lam)) <
            ((glauberDiscrete (SimpleGraph.pathGraph 3).indepSets
              (hardCoreMeasure (SimpleGraph.pathGraph 3) lam)).mixingTime
              (fun σ : ↥(SimpleGraph.pathGraph 3).indepSets ↦
                hardCoreMeasure (SimpleGraph.pathGraph 3) lam σ.1) (1 / 4 : ℝ) : ℝ) := by
  refine ⟨by norm_num, by norm_num, minAdjEigenvalue_pathGraph_three_lt_neg_one, fun C hC ↦ ?_⟩
  let a : ℝ := min (1 / 2 : ℝ) (1 / (72 * C))
  let lam : ℝ := Real.exp (-a)
  have ha_pos : 0 < a := lt_min (by norm_num) (by positivity)
  have ha_le : a ≤ 1 / (72 * C) := min_le_right _ _
  have hlam_pos : 0 < lam := Real.exp_pos (-a)
  have hlam_lt1 : lam < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha_pos)
  have hlog : Real.log (1 / lam) = a := by
    rw [one_div, show lam = Real.exp (-a) from rfl, ← Real.exp_neg, neg_neg, Real.log_exp]
  have hcard_div : (Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ) = 36 := by norm_num
  have hbound :
      C * (((Fintype.card (Fin 3) : ℝ) ^ 2 / (1 / 4 : ℝ)) * Real.log (1 / lam)) ≤ 1 / 2 := by
    rw [hcard_div, hlog]
    calc C * (36 * a) ≤ C * (36 * (1 / (72 * C))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le (by norm_num)) hC.le
      _ = 1 / 2 := by field_simp [hC.ne']; norm_num
  have hthr := pathGraph_three_le_threshold (hlam_lt1.le.trans (by norm_num))
  obtain ⟨hm1, hm2⟩ := one_le_hardCore_mixingTimes (SimpleGraph.pathGraph 3) hlam_pos
  exact ⟨lam, ⟨hlam_pos, hlam_lt1⟩, hthr, by linarith, by linarith⟩

end PathThreeWitnesses

end Papers.arxiv_2606_27545
