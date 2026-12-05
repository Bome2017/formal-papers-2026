module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinghua Deng, Jianfeng Hou, "Fixed-density
   profiles for the semi-induced 4-vertex star", arXiv:2606.23351,
   https://arxiv.org/abs/2606.23351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_23351.LowerDichotomyCauchy
public import Papers.arxiv_2606_23351.LowerStaircaseLarge

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Filter.IsBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Lower Fixed-Density Profile Theorem and Refutation of the Endpoint Conjecture

Completion of the lower fixed-density semi-inducibility profile for the 4-vertex red-blue star
$S_{2,1}$ in `arXiv:2606.23351` (*Fixed-density profiles for the semi-induced 4-vertex star* by
Jinghua Deng and Jianfeng Hou), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2606_23351.threshold_s21Density_ge_mBeta_sub_err`,
  `threshold_lower_liminf_ge_of_eventually`, `threshold_lower_liminf_ge`,
  `threshold_lower_limit_ge`, `threshold_lower_liminf_ge_of_edgeDensityNormalized`,
  `threshold_lower_limit_ge_of_edgeDensityNormalized`: quantitative finite-$n$ and asymptotic
  $M(\beta)$ lower bounds for threshold graph sequences.
* `Papers.arxiv_2606_23351.mBeta_le_liminf_s21Density`, `mBeta_le_lowerProfile`: global lower
  bound $M(\beta) \le i(S_{2,1}, \beta)$ combining the structural dichotomy, Cauchy branch, and
  threshold branch.
* `Papers.arxiv_2606_23351.threeClassGraph`, `degree_threeClassGraph_of_lt_a`,
  `degree_threeClassGraph_of_le_a_lt_m`, `degree_threeClassGraph_of_le_m`,
  `two_mul_card_edgeFinset_threeClassGraph`, `s21Count_threeClassGraph`, `lowerProfile_le_mBeta`,
  `lower_profile_theorem`: the three-class complement-split extremal construction achieving
  $C_\beta(z)$ and the exact lower-profile theorem $i(S_{2,1}, \beta) = M(\beta)$ for all
  $\beta \in [0, 1]$.
* `Papers.arxiv_2606_23351.blmpvLowerCrossingEq`, `blmpvLowerCrossingPoly`,
  `blmpvLowerCrossingEq_iff`, `blmpvLowerCrossingPoly_strictMono`,
  `existsUnique_blmpvLowerCrossing`, `blmpvLowerConjecture`, `lowerProfile_nine_tenths_lt_min`,
  `blmpvLowerConjecture_false`: unique crossing point of the quasi-star and quasi-clique profiles,
  statement of the endpoint lower-profile conjecture, and its refutation at $\beta = 9/10$ via
  $z = 47/50$, $h = 41/300$.

## Source correspondence

* `main.tex`:
  * Section 1:
    * Conjecture 1.5 (`\label{conj:lower-profile}`, lines 319--329): `blmpvLowerCrossingEq`,
      `blmpvLowerCrossingPoly`, `blmpvLowerCrossingEq_iff`, `existsUnique_blmpvLowerCrossing`,
      `blmpvLowerConjecture`.
    * Three-class construction and refutation of Conjecture 1.5 (lines 330--350):
      `threeClassGraph`, `lowerProfile_nine_tenths_lt_min`, `blmpvLowerConjecture_false`.
    * Theorem 1.6 (`\label{thm:lower}`, lines 365--370): `lower_profile_theorem`.
  * Section 4:
    * Lemma 4.3 (`\label{prop:threshold-lower}`, lines 1779--1786, 2993--3047):
      `threshold_s21Density_ge_mBeta_sub_err`, `threshold_lower_liminf_ge`,
      `threshold_lower_limit_ge`, `threshold_lower_liminf_ge_of_edgeDensityNormalized`,
      `threshold_lower_limit_ge_of_edgeDensityNormalized`.
    * Subsection 4.2 (`\label{subsec:lower-completion}`, lines 1792--1851):
      `mBeta_le_liminf_s21Density`, `mBeta_le_lowerProfile`, `lowerProfile_le_mBeta`,
      `lower_profile_theorem`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23351

open Filter Topology

/-! ### 1. Threshold Branch Lower Bound -/

/-- Quantitative finite-$n$ lower bound for any nonempty finite threshold graph $G$:
$M(\beta_r(\mathbf{x}^{(n)})) - 6 / |V| \le p(S_{2,1}, G)$. -/
theorem threshold_s21Density_ge_mBeta_sub_err {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsThresholdGraph) (hn : 0 < Fintype.card V) :
    mBeta (staircaseBeta G.numActiveClasses (thresholdEndpoint G)) -
        6 / (Fintype.card V : ℝ) ≤ s21Density G := by
  have hm : mBeta (staircaseBeta G.numActiveClasses (thresholdEndpoint G)) ≤
      staircaseF G.numActiveClasses (thresholdEndpoint G) :=
    mBeta_le_staircaseF (isWeakStaircase_thresholdEndpoint G)
  have herr := abs_s21Density_sub_staircaseF_le hG hn
  linarith [(abs_le.mp herr).1]

private lemma edge_ratio_mem_Icc_fin {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    2 * (G.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h2m_nat : 2 * G.edgeFinset.card ≤ n * n := by
      rw [← G.sum_degrees_eq_twice_card_edges]
      calc
        ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, n :=
          Finset.sum_le_sum fun v _ ↦ by
            have hlt := G.degree_lt_card_verts v
            rw [Fintype.card_fin] at hlt
            exact hlt.le
        _ = n * n := by simp
    have h2m_real : 2 * (G.edgeFinset.card : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hcast : ((2 * G.edgeFinset.card : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by
        exact_mod_cast h2m_nat
      simpa [sq] using hcast
    have hn_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    exact ⟨by positivity, (div_le_one hn_pos).mpr h2m_real⟩

/-- Eventual-hypothesis form of the asymptotic threshold-branch lower bound: if
$2 e(G_n) / n^2 \to \beta$ and eventually $G_n$ is a threshold graph, then
$M(\beta) \le \liminf_{n \to \infty} p(S_{2,1}, G_n)$. -/
theorem threshold_lower_liminf_ge_of_eventually {β : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hT : ∀ᶠ n : ℕ in atTop, (G n).IsThresholdGraph) :
    mBeta β ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop := by
  let βn : ℕ → ℝ := fun n ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  let βs : ℕ → ℝ := fun n ↦ staircaseBeta (G n).numActiveClasses (thresholdEndpoint (G n))
  have hβs_mem : ∀ n : ℕ, βs n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    staircaseBeta_mem_Icc (isWeakStaircase_thresholdEndpoint (G n))
  have hinv_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hβs_lim : Tendsto βs atTop (𝓝 β) := by
    have hlo : Tendsto (fun n : ℕ ↦ βn n - 1 / (n : ℝ)) atTop (𝓝 β) := by
      simpa only [sub_zero] using hβ.sub hinv_lim
    have hhi : Tendsto (fun n : ℕ ↦ βn n + 1 / (n : ℝ)) atTop (𝓝 β) := by
      simpa only [add_zero] using hβ.add hinv_lim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1, hT] with n hn hTn
      have hn_pos : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
      have hdiff := abs_two_edges_div_sq_sub_staircaseBeta_le hTn hn_pos
      rw [Fintype.card_fin] at hdiff
      linarith [(abs_le.mp hdiff).2]
    · filter_upwards [eventually_ge_atTop 1, hT] with n hn hTn
      have hn_pos : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
      have hdiff := abs_two_edges_div_sq_sub_staircaseBeta_le hTn hn_pos
      rw [Fintype.card_fin] at hdiff
      linarith [(abs_le.mp hdiff).1]
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hβs_lim (Filter.Eventually.of_forall hβs_mem)
  have hm_lim : Tendsto (fun n : ℕ ↦ mBeta (βs n)) atTop (𝓝 (mBeta β)) :=
    (continuousOn_mBeta β hβ_mem).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within βs hβs_lim
        (Filter.Eventually.of_forall hβs_mem))
  let lhs : ℕ → ℝ := fun n ↦ mBeta (βs n) - 6 / (n : ℝ)
  have hlhs_lim : Tendsto lhs atTop (𝓝 (mBeta β)) := by
    simpa only [sub_zero, lhs] using
      hm_lim.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hev : lhs ≤ᶠ[atTop] fun n : ℕ ↦ s21Density (G n) := by
    filter_upwards [eventually_ge_atTop 1, hT] with n hn hTn
    have hn_pos : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    have hbd := threshold_s21Density_ge_mBeta_sub_err hTn hn_pos
    simpa only [Fintype.card_fin, βs, lhs] using hbd
  have hcobu : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ s21Density (G n)) :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := 1) (Filter.Eventually.of_forall
      fun n ↦ by rw [s21Density_def]; exact SimpleGraph.semiInducedDensity_le_one s21Star (G n))
  exact hlhs_lim.liminf_eq.symm.le.trans
    (Filter.liminf_le_liminf hev hlhs_lim.isBoundedUnder_ge hcobu)

/-- Asymptotic threshold-branch lower bound: if $(G_n)$ is a sequence of threshold graphs with
$2 e(G_n) / n^2 \to \beta$, then $M(\beta) \le \liminf_{n \to \infty} p(S_{2,1}, G_n)$. -/
theorem threshold_lower_liminf_ge {β : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hT : ∀ n : ℕ, (G n).IsThresholdGraph) :
    mBeta β ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop :=
  threshold_lower_liminf_ge_of_eventually G hβ (Filter.Eventually.of_forall hT)

/-- Convergent-limit corollary of `threshold_lower_liminf_ge`: if $(G_n)$ are threshold graphs
with $2 e(G_n) / n^2 \to \beta$ and $p(S_{2,1}, G_n) \to L$, then $M(\beta) \le L$. -/
theorem threshold_lower_limit_ge {β L : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β))
    (hT : ∀ n : ℕ, (G n).IsThresholdGraph)
    (hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    mBeta β ≤ L :=
  hlim.liminf_eq ▸ threshold_lower_liminf_ge G hβ hT

/-- Normalized edge-density form of `threshold_lower_liminf_ge` when
`SimpleGraph.edgeDensityNormalized (G n)` converges to $\beta$. -/
theorem threshold_lower_liminf_ge_of_edgeDensityNormalized {β : ℝ}
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 β))
    (hT : ∀ n : ℕ, (G n).IsThresholdGraph) :
    mBeta β ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop := by
  have hcard : Tendsto (fun n : ℕ ↦ Fintype.card (Fin n)) atTop atTop :=
    (funext Fintype.card_fin : (fun n : ℕ ↦ Fintype.card (Fin n)) = id) ▸ tendsto_id
  have hβ' := (SimpleGraph.tendsto_edgeDensityNormalized_iff_two_mul_div_sq G hcard).mp hβ
  refine threshold_lower_liminf_ge G ?_ hT
  simpa only [Fintype.card_fin] using hβ'

/-- Normalized edge-density form of `threshold_lower_limit_ge` when
`SimpleGraph.edgeDensityNormalized (G n)` converges to $\beta$ and $p(S_{2,1}, G_n) \to L$. -/
theorem threshold_lower_limit_ge_of_edgeDensityNormalized {β L : ℝ}
    (G : ∀ n : ℕ, SimpleGraph (Fin n)) [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 β))
    (hT : ∀ n : ℕ, (G n).IsThresholdGraph)
    (hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L)) :
    mBeta β ≤ L :=
  hlim.liminf_eq ▸ threshold_lower_liminf_ge_of_edgeDensityNormalized G hβ hT

/-! ### 2. Global Lower Bound $M(\beta) \le i(S_{2,1}, \beta)$ -/

/-- Global asymptotic lower bound for arbitrary graph sequences: if $2 e(G_n) / n^2 \to \beta$,
then $M(\beta) \le \liminf_{n \to \infty} p(S_{2,1}, G_n)$. -/
theorem mBeta_le_liminf_s21Density {β : ℝ} (G : ∀ n : ℕ, SimpleGraph (Fin n))
    [∀ n, DecidableRel (G n).Adj]
    (hβ : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β)) :
    mBeta β ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop := by
  let βn : ℕ → ℝ := fun n ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2
  have hβn_mem : ∀ n : ℕ, βn n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ edge_ratio_mem_Icc_fin (G n)
  have hβ_mem : β ∈ Set.Icc (0 : ℝ) 1 :=
    isClosed_Icc.mem_of_tendsto hβ (Filter.Eventually.of_forall hβn_mem)
  have hcobu : IsCoboundedUnder (· ≥ ·) atTop (fun n : ℕ ↦ s21Density (G n)) :=
    Filter.isCoboundedUnder_ge_of_eventually_le atTop (x := 1) (Filter.Eventually.of_forall
      fun n ↦ by rw [s21Density_def]; exact SimpleGraph.semiInducedDensity_le_one s21Star (G n))
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hsub : mBeta β - ε ≤ Filter.liminf (fun n : ℕ ↦ s21Density (G n)) atTop := by
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousWithinAt_iff.mp
      (continuousOn_mBeta β hβ_mem) (ε / 2) (half_pos hε)
    have hev_β : ∀ᶠ n : ℕ in atTop, dist (βn n) β < δ / 2 :=
      (Metric.tendsto_atTop.mp hβ (δ / 2) (half_pos hδ)).elim fun N hN ↦
        eventually_atTop.mpr ⟨N, hN⟩
    have hinv_lim : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hev_inv : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / (n : ℝ) < δ / 2 :=
      hinv_lim.eventually (gt_mem_nhds (half_pos hδ))
    have hev_err : ∀ᶠ n : ℕ in atTop, (6 : ℝ) / (n : ℝ) < ε / 2 :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).eventually
        (gt_mem_nhds (half_pos hε))
    refine Filter.le_liminf_of_le hcobu ?_
    filter_upwards [eventually_ge_atTop 1, hev_β, hev_inv, hev_err] with n hn hβ_close hinv herr
    have hn_pos : 0 < Fintype.card (Fin n) := by rw [Fintype.card_fin]; omega
    obtain ⟨Gstar, inst, hcard_eq, hcnt_le, hchosen⟩ := exists_isChosenLowerExtremal (G n)
    let _ : DecidableRel Gstar.Adj := inst
    have hdens_le : s21Density Gstar ≤ s21Density (G n) := by
      rw [s21Density_eq_div, s21Density_eq_div]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hcnt_le) (by positivity)
    have hβstar_eq : 2 * (Gstar.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 = βn n := by
      dsimp only [βn]
      rw [hcard_eq]
    rcases lower_dichotomy Gstar hchosen with hL | hT
    · have hbd := mBeta_sub_three_div_le_s21Density Gstar hn_pos hL
      dsimp only at hbd
      rw [Fintype.card_fin, hβstar_eq] at hbd
      have hm_close : dist (mBeta (βn n)) (mBeta β) < ε / 2 :=
        hcont (hβn_mem n) (lt_trans hβ_close (half_lt_self hδ))
      rw [Real.dist_eq] at hm_close
      have h3_le_6 : (3 : ℝ) / (n : ℝ) ≤ 6 / (n : ℝ) :=
        div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg n)
      linarith [(abs_lt.mp hm_close).1]
    · have hbd := threshold_s21Density_ge_mBeta_sub_err hT hn_pos
      rw [Fintype.card_fin] at hbd
      set βs : ℝ := staircaseBeta Gstar.numActiveClasses (thresholdEndpoint Gstar)
      have hβs_mem : βs ∈ Set.Icc (0 : ℝ) 1 :=
        staircaseBeta_mem_Icc (isWeakStaircase_thresholdEndpoint Gstar)
      have hdiff := abs_two_edges_div_sq_sub_staircaseBeta_le hT hn_pos
      rw [Fintype.card_fin, hβstar_eq] at hdiff
      have hdist_s : dist βs β < δ := by
        calc
          dist βs β ≤ dist βs (βn n) + dist (βn n) β := dist_triangle _ _ _
          _ = |βn n - βs| + dist (βn n) β := by rw [dist_comm, Real.dist_eq]
          _ < δ / 2 + δ / 2 := add_lt_add (lt_of_le_of_lt hdiff hinv) hβ_close
          _ = δ := add_halves δ
      have hm_close : dist (mBeta βs) (mBeta β) < ε / 2 := hcont hβs_mem hdist_s
      rw [Real.dist_eq] at hm_close
      linarith [(abs_lt.mp hm_close).1]
  linarith

/-- Global lower bound on the lower fixed-density profile: for every $\beta \in [0, 1]$,
$M(\beta) \le i(S_{2,1}, \beta)$. -/
theorem mBeta_le_lowerProfile {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    mBeta β ≤ lowerProfile β := by
  rw [lowerProfile_def]
  refine SimpleGraph.le_lowerSemiInducibility_of_forall s21Star hβ fun G _ hGβ L hGL ↦ ?_
  have hcard : Tendsto (fun n : ℕ ↦ Fintype.card (Fin n)) atTop atTop :=
    (funext Fintype.card_fin : (fun n : ℕ ↦ Fintype.card (Fin n)) = id) ▸ tendsto_id
  have hβ' := (SimpleGraph.tendsto_edgeDensityNormalized_iff_two_mul_div_sq G hcard).mp hGβ
  have hβ'' : Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β) := by
    simpa only [Fintype.card_fin] using hβ'
  have hlim : Tendsto (fun n : ℕ ↦ s21Density (G n)) atTop (𝓝 L) := by
    simpa only [s21Density_def] using hGL
  exact hlim.liminf_eq ▸ mBeta_le_liminf_s21Density G hβ''

/-! ### 3. Three-Class Complement-Split Construction and Lower-Profile Theorem -/

/-- Three-class complement-split graph on `Fin n` with universal clique $A = \{i : i < a\}$,
secondary clique $B = \{i : a \le i < m\}$ complete to $A$ and anti-complete to $C$, and
independent set $C = \{i : m \le i\}$. -/
def threeClassGraph (a m n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.1 < a ∨ j.1 < a ∨ (i.1 < m ∧ j.1 < m))
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by tauto⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

theorem threeClassGraph_adj_def (a m n : ℕ) (i j : Fin n) :
    (threeClassGraph a m n).Adj i j =
      (i ≠ j ∧ (i.1 < a ∨ j.1 < a ∨ (i.1 < m ∧ j.1 < m))) := by rfl

@[simp, grind =]
theorem threeClassGraph_adj (a m n : ℕ) {i j : Fin n} :
    (threeClassGraph a m n).Adj i j ↔
      i ≠ j ∧ (i.1 < a ∨ j.1 < a ∨ (i.1 < m ∧ j.1 < m)) := Iff.rfl

/-- Decidability of adjacency in `threeClassGraph a m n`. -/
instance instDecidableRelThreeClassGraphAdj (a m n : ℕ) :
    DecidableRel (threeClassGraph a m n).Adj := fun _ _ ↦
  decidable_of_iff' _ (threeClassGraph_adj a m n)

private lemma card_fin_filter_lt {k n : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card = k := by
  calc
    (Finset.univ.filter fun i : Fin n ↦ i.1 < k).card
      = (Finset.range k).card := by
        refine Finset.card_bij (fun (i : Fin n) _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h) fun x hx ↦ ?_
        have hx_lt : x < k := Finset.mem_range.mp hx
        exact ⟨⟨x, lt_of_lt_of_le hx_lt hk⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_lt⟩, rfl⟩
    _ = k := Finset.card_range k

private lemma card_fin_filter_interval {a m n : ℕ} (ham : a ≤ m) (hmn : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < m).card = m - a := by
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < a
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < m
  let M : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1 := (Finset.mem_filter.mp hiA).2
    have h2 := (Finset.mem_filter.mp hiB).2
    omega
  have hunion : A ∪ B = M := by
    ext i
    simp only [A, B, M, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, card_fin_filter_lt hmn, card_fin_filter_lt (ham.trans hmn)] at hcard
  change m = a + (Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < m).card at hcard
  omega

private lemma card_fin_filter_ge {m n : ℕ} (hmn : m ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ m ≤ i.1).card = n - m := by
  let M : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m
  let C : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m ≤ i.1
  have hdisj : Disjoint M C := by
    rw [Finset.disjoint_left]
    intro i hiM hiC
    have h1 := (Finset.mem_filter.mp hiM).2
    have h2 := (Finset.mem_filter.mp hiC).2
    omega
  have hunion : M ∪ C = Finset.univ := by
    ext i
    simp only [M, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, card_fin_filter_lt hmn] at hcard
  change n = m + (Finset.univ.filter fun i : Fin n ↦ m ≤ i.1).card at hcard
  omega

/-- Every vertex $i$ in the universal clique $A = \{i < a\}$ has degree $n - 1$ in
`threeClassGraph a m n`. -/
theorem degree_threeClassGraph_of_lt_a {a m n : ℕ} {i : Fin n} (hi : i.1 < a) :
    (threeClassGraph a m n).degree i = n - 1 := by
  have hnf : (threeClassGraph a m n).neighborFinset i = Finset.univ.erase i := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, threeClassGraph_adj, Finset.mem_erase,
      Finset.mem_univ, and_true, hi, true_or]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Fintype.card_fin]

/-- Every vertex $i$ in the secondary clique $B = \{a \le i < m\}$ has degree $m - 1$ in
`threeClassGraph a m n` when $a \le m \le n$. -/
theorem degree_threeClassGraph_of_le_a_lt_m {a m n : ℕ} (ham : a ≤ m) (hmn : m ≤ n)
    {i : Fin n} (hia : a ≤ i.1) (him : i.1 < m) :
    (threeClassGraph a m n).degree i = m - 1 := by
  let M : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < m
  have hnf : (threeClassGraph a m n).neighborFinset i = M.erase i := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, threeClassGraph_adj, M, Finset.mem_erase,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hja | hjb | ⟨_, hjm⟩⟩
      · omega
      · exact ⟨hne.symm, lt_of_lt_of_le hjb ham⟩
      · exact ⟨hne.symm, hjm⟩
    · rintro ⟨hne, hjm⟩
      exact ⟨hne.symm, Or.inr (Or.inr ⟨him, hjm⟩)⟩
  rw [SimpleGraph.degree, hnf,
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ i, him⟩),
    card_fin_filter_lt hmn]

/-- Every vertex $i$ in the independent class $C = \{m \le i\}$ has degree $a$ in
`threeClassGraph a m n` when $a \le m \le n$. -/
theorem degree_threeClassGraph_of_le_m {a m n : ℕ} (ham : a ≤ m) (hmn : m ≤ n)
    {i : Fin n} (him : m ≤ i.1) :
    (threeClassGraph a m n).degree i = a := by
  let A : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ j.1 < a
  have hnf : (threeClassGraph a m n).neighborFinset i = A := by
    ext j
    simp only [SimpleGraph.mem_neighborFinset, threeClassGraph_adj, A, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hia | hja | ⟨him', _⟩⟩
      · omega
      · exact hja
      · omega
    · intro hja
      refine ⟨fun heq ↦ ?_, Or.inr (Or.inl hja)⟩
      subst heq
      omega
  rw [SimpleGraph.degree, hnf, card_fin_filter_lt (ham.trans hmn)]

private lemma sum_fin_threeClass {a m n : ℕ} (ham : a ≤ m) (hmn : m ≤ n)
    (f : Fin n → ℕ) (cA cB cC : ℕ)
    (hA : ∀ i : Fin n, i.1 < a → f i = cA)
    (hB : ∀ i : Fin n, a ≤ i.1 → i.1 < m → f i = cB)
    (hC : ∀ i : Fin n, m ≤ i.1 → f i = cC) :
    ∑ i : Fin n, f i = a * cA + (m - a) * cB + (n - m) * cC := by
  let A : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < a
  let B : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ a ≤ i.1 ∧ i.1 < m
  let C : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ m ≤ i.1
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    have h1 := (Finset.mem_filter.mp hiA).2
    have h2 := (Finset.mem_filter.mp hiB).2
    omega
  have hABC : Disjoint (A ∪ B) C := by
    rw [Finset.disjoint_left]
    intro i hiAB hiC
    have hC' := (Finset.mem_filter.mp hiC).2
    rcases Finset.mem_union.mp hiAB with hiA | hiB
    · have hA' := (Finset.mem_filter.mp hiA).2; omega
    · have hB' := (Finset.mem_filter.mp hiB).2; omega
  have hunion : (A ∪ B) ∪ C = Finset.univ := by
    ext i
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [← hunion, Finset.sum_union hABC, Finset.sum_union hAB]
  have hsA : ∑ i ∈ A, f i = a * cA := by
    rw [Finset.sum_congr rfl fun i hi ↦ hA i (Finset.mem_filter.mp hi).2, Finset.sum_const,
      card_fin_filter_lt (ham.trans hmn), smul_eq_mul]
  have hsB : ∑ i ∈ B, f i = (m - a) * cB := by
    rw [Finset.sum_congr rfl fun i hi ↦
        hB i (Finset.mem_filter.mp hi).2.1 (Finset.mem_filter.mp hi).2.2,
      Finset.sum_const, card_fin_filter_interval ham hmn, smul_eq_mul]
  have hsC : ∑ i ∈ C, f i = (n - m) * cC := by
    rw [Finset.sum_congr rfl fun i hi ↦ hC i (Finset.mem_filter.mp hi).2, Finset.sum_const,
      card_fin_filter_ge hmn, smul_eq_mul]
  rw [hsA, hsB, hsC]

/-- Exact twice-edge count of `threeClassGraph a m n` for $a \le m \le n$. -/
theorem two_mul_card_edgeFinset_threeClassGraph {a m n : ℕ} (ham : a ≤ m) (hmn : m ≤ n) :
    2 * (threeClassGraph a m n).edgeFinset.card =
      a * (n - 1) + (m - a) * (m - 1) + (n - m) * a := by
  rw [← (threeClassGraph a m n).sum_degrees_eq_twice_card_edges]
  exact sum_fin_threeClass ham hmn (fun i ↦ (threeClassGraph a m n).degree i) (n - 1) (m - 1) a
    (fun _ hi ↦ degree_threeClassGraph_of_lt_a hi)
    (fun _ hia him ↦ degree_threeClassGraph_of_le_a_lt_m ham hmn hia him)
    (fun _ him ↦ degree_threeClassGraph_of_le_m ham hmn him)

/-- Exact semi-induced $S_{2,1}$-copy count of `threeClassGraph a m n` for $a \le m \le n$. -/
theorem s21Count_threeClassGraph {a m n : ℕ} (ham : a ≤ m) (hmn : m ≤ n) :
    s21Count (threeClassGraph a m n) =
      (m - a) * phiNat n (m - 1) + (n - m) * phiNat n a := by
  rw [s21Count_eq_sum_phiNat, Fintype.card_fin]
  have hsum := sum_fin_threeClass ham hmn
    (fun i ↦ phiNat n ((threeClassGraph a m n).degree i))
    0 (phiNat n (m - 1)) (phiNat n a)
    (fun _ hi ↦ by rw [degree_threeClassGraph_of_lt_a hi, phiNat_apply]; simp)
    (fun _ hia him ↦ by rw [degree_threeClassGraph_of_le_a_lt_m ham hmn hia him])
    (fun _ him ↦ by rw [degree_threeClassGraph_of_le_m ham hmn him])
  simpa using hsum

private lemma tendsto_floor_mul_div {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun n : ℕ ↦ ((Nat.floor (q * (n : ℝ)) : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 q) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ q - (1 : ℝ) / (n : ℝ)) atTop (𝓝 q) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hfl := Nat.lt_floor_add_one (q * (n : ℝ))
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_iff₀ hn_pos]
    exact Nat.floor_le (mul_nonneg hq (Nat.cast_nonneg n))

private lemma tendsto_pred_div {k : ℕ → ℕ} {q : ℝ}
    (hk : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ ↦ ((k n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 q) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ) - 1 / (n : ℝ)) atTop (𝓝 q) := by
    simpa only [sub_zero] using hk.sub hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hk ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    rcases Nat.eq_zero_or_pos (k n) with h0 | hpos
    · simp [h0]
    · rw [Nat.cast_sub hpos, Nat.cast_one]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hn_pos.le

private lemma tendsto_sub_one_sub_div {d : ℕ → ℕ} {q : ℝ}
    (hd_le : ∀ n : ℕ, d n ≤ n)
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ ↦ ((n - 1 - d n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - q)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlo : Tendsto (fun n : ℕ ↦ 1 - (d n : ℝ) / (n : ℝ) - 1 / (n : ℝ)) atTop (𝓝 (1 - q)) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hd).sub hinv
  have hhi : Tendsto (fun n : ℕ ↦ 1 - (d n : ℝ) / (n : ℝ)) atTop (𝓝 (1 - q)) :=
    tendsto_const_nhds.sub hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hrew : 1 - (d n : ℝ) / (n : ℝ) - 1 / (n : ℝ) = ((n : ℝ) - 1 - (d n : ℝ)) / (n : ℝ) := by
      field_simp
      ring
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    rcases le_or_gt (d n) (n - 1) with hle | hgt
    · rw [Nat.cast_sub hle, Nat.cast_sub hn, Nat.cast_one]
    · have hdn : d n = n := by have := hd_le n; omega
      have hsub0 : n - 1 - d n = 0 := by omega
      rw [hsub0, hdn]
      simp
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hrew : 1 - (d n : ℝ) / (n : ℝ) = ((n : ℝ) - (d n : ℝ)) / (n : ℝ) := by field_simp
    rw [hrew]
    refine div_le_div_of_nonneg_right ?_ hn_pos.le
    have hle : n - 1 - d n ≤ n - d n := by omega
    have hcast : ((n - 1 - d n : ℕ) : ℝ) ≤ ((n - d n : ℕ) : ℝ) := Nat.cast_le.mpr hle
    rwa [Nat.cast_sub (hd_le n)] at hcast

private lemma tendsto_phiNat_div_cube {d : ℕ → ℕ} {q : ℝ}
    (hd_le : ∀ n : ℕ, d n ≤ n)
    (hd : Tendsto (fun n : ℕ ↦ (d n : ℝ) / (n : ℝ)) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ ↦ (phiNat n (d n) : ℝ) / (n : ℝ) ^ 3) atTop (𝓝 (q ^ 2 * (1 - q))) := by
  have hprod : Tendsto
      (fun n : ℕ ↦ ((d n : ℝ) / (n : ℝ)) * (((d n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (((n - 1 - d n : ℕ) : ℝ) / (n : ℝ)))
      atTop (𝓝 (q * q * (1 - q))) :=
    (hd.mul (tendsto_pred_div hd)).mul (tendsto_sub_one_sub_div hd_le hd)
  rw [← sq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  rw [phiNat_apply, Nat.cast_mul, Nat.cast_mul]
  field_simp

/-- Upper bound on the lower fixed-density profile via the three-class complement-split
construction: for every $\beta \in [0, 1]$, $i(S_{2,1}, \beta) \le M(\beta)$. -/
theorem lowerProfile_le_mBeta {β : ℝ} (hβ : β ∈ Set.Icc (0 : ℝ) 1) :
    lowerProfile β ≤ mBeta β := by
  rw [lowerProfile_def]
  rcases eq_or_lt_of_le hβ.2 with rfl | hβ1
  · rw [mBeta_one]
    let G : ∀ n : ℕ, SimpleGraph (Fin n) := fun n ↦ threeClassGraph n n n
    have hGβ : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have h1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
        linarith
      have h2m : 2 * ((G n).edgeFinset.card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        have hnat := two_mul_card_edgeFinset_threeClassGraph (le_refl n) (le_refl n)
        have hcast : ((2 * (G n).edgeFinset.card : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by
          simpa [G] using congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
        rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
          at hcast
        exact hcast
      rw [SimpleGraph.edgeDensityNormalized_def, Fintype.card_fin, h2m]
      field_simp [hn_pos.ne', hn1_pos.ne']
    have hGL : Tendsto (fun n : ℕ ↦ SimpleGraph.semiInducedDensity s21Star (G n)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr fun n ↦ ?_
      have hcnt : s21Count (G n) = 0 := by
        simpa [G] using s21Count_threeClassGraph (le_refl n) (le_refl n)
      rw [← s21Density_def, s21Density_eq_div, hcnt]
      simp
    exact SimpleGraph.lowerSemiInducibility_le_of_tendsto s21Star G hGβ hGL
  · obtain ⟨z₀, hz₀_mem, hz₀_eq⟩ := exists_mem_jBeta_eq_mBeta hβ
    set h₀ : ℝ := hBeta β z₀
    obtain ⟨hh0, hhz, hz1, hquad⟩ := hBeta_bounds_of_mem_jBeta hβ.1 hβ1 hz₀_mem
    have hz0 : 0 ≤ z₀ := hh0.trans hhz
    let m : ℕ → ℕ := fun n ↦ Nat.floor (z₀ * (n : ℝ))
    let a : ℕ → ℕ := fun n ↦ Nat.floor (h₀ * (n : ℝ))
    have ham : ∀ n : ℕ, a n ≤ m n := fun n ↦
      Nat.floor_mono (mul_le_mul_of_nonneg_right hhz (Nat.cast_nonneg n))
    have hmn : ∀ n : ℕ, m n ≤ n := fun n ↦
      Nat.floor_le_of_le ((mul_le_mul_of_nonneg_right hz1.le (Nat.cast_nonneg n)).trans_eq
        (one_mul _))
    have hm_lim : Tendsto (fun n : ℕ ↦ (m n : ℝ) / (n : ℝ)) atTop (𝓝 z₀) :=
      tendsto_floor_mul_div hz0
    have ha_lim : Tendsto (fun n : ℕ ↦ (a n : ℝ) / (n : ℝ)) atTop (𝓝 h₀) :=
      tendsto_floor_mul_div hh0
    have hma_lim : Tendsto (fun n : ℕ ↦ ((m n - a n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (z₀ - h₀)) := by
      refine (hm_lim.sub ha_lim).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n _
      rw [Nat.cast_sub (ham n), sub_div]
    have hnm_lim : Tendsto (fun n : ℕ ↦ ((n - m n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 (1 - z₀)) := by
      refine (tendsto_const_nhds.sub hm_lim).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
      rw [Nat.cast_sub (hmn n)]
      field_simp
    let G : ∀ n : ℕ, SimpleGraph (Fin n) := fun n ↦ threeClassGraph (a n) (m n) n
    have hGβ_sq :
        Tendsto (fun n : ℕ ↦ 2 * ((G n).edgeFinset.card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 β) := by
      have hn_self : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        exact (div_self (Nat.cast_pos.mpr (by omega : 0 < n)).ne').symm
      have hterm1 := ha_lim.mul (tendsto_pred_div hn_self)
      have hterm2 := hma_lim.mul (tendsto_pred_div hm_lim)
      have hterm3 := hnm_lim.mul ha_lim
      have hsum := (hterm1.add hterm2).add hterm3
      have hval : h₀ * 1 + (z₀ - h₀) * z₀ + (1 - z₀) * h₀ = β := by linarith
      rw [hval] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
      have h2m : 2 * ((G n).edgeFinset.card : ℝ) =
          (a n : ℝ) * ((n - 1 : ℕ) : ℝ) + ((m n - a n : ℕ) : ℝ) * ((m n - 1 : ℕ) : ℝ) +
            ((n - m n : ℕ) : ℝ) * (a n : ℝ) := by
        have hnat := two_mul_card_edgeFinset_threeClassGraph (ham n) (hmn n)
        have hcast := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
        simpa [G, Nat.cast_add, Nat.cast_mul] using hcast
      rw [h2m]
      field_simp
    have hGβ : Tendsto (fun n : ℕ ↦ SimpleGraph.edgeDensityNormalized (G n)) atTop (𝓝 β) := by
      have hcard : Tendsto (fun n : ℕ ↦ Fintype.card (Fin n)) atTop atTop :=
        (funext Fintype.card_fin : (fun n : ℕ ↦ Fintype.card (Fin n)) = id) ▸ tendsto_id
      rw [SimpleGraph.tendsto_edgeDensityNormalized_iff_two_mul_div_sq G hcard]
      simpa only [Fintype.card_fin] using hGβ_sq
    have hGL : Tendsto (fun n : ℕ ↦ SimpleGraph.semiInducedDensity s21Star (G n))
        atTop (𝓝 (mBeta β)) := by
      have hphi_m := tendsto_phiNat_div_cube (fun n ↦ (Nat.sub_le _ _).trans (hmn n))
        (tendsto_pred_div hm_lim)
      have hphi_a := tendsto_phiNat_div_cube (fun n ↦ (ham n).trans (hmn n)) ha_lim
      have hsum := (hma_lim.mul hphi_m).add (hnm_lim.mul hphi_a)
      have hval : (z₀ - h₀) * (z₀ ^ 2 * (1 - z₀)) + (1 - z₀) * (h₀ ^ 2 * (1 - h₀)) = mBeta β := by
        rw [← hz₀_eq, cBeta_of_ne_one hz1.ne]
        dsimp only [h₀]
        ring
      rw [hval] at hsum
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
      rw [← s21Density_def, s21Density_eq_div, Fintype.card_fin]
      have hcnt : (s21Count (G n) : ℝ) =
          ((m n - a n : ℕ) : ℝ) * (phiNat n (m n - 1) : ℝ) +
            ((n - m n : ℕ) : ℝ) * (phiNat n (a n) : ℝ) := by
        have hnat := s21Count_threeClassGraph (ham n) (hmn n)
        have hcast := congrArg (fun k : ℕ ↦ (k : ℝ)) hnat
        simpa [G, Nat.cast_add, Nat.cast_mul] using hcast
      rw [hcnt]
      field_simp
    exact SimpleGraph.lowerSemiInducibility_le_of_tendsto s21Star G hGβ hGL

/-- Exact lower fixed-density profile for $S_{2,1}$: for every $\beta \in [0, 1]$,
$i(S_{2,1}, \beta) = M(\beta) = \min_{z \in J_\beta} C_\beta(z)$. -/
theorem lower_profile_theorem :
    ∀ β ∈ Set.Icc (0 : ℝ) 1, lowerProfile β = mBeta β :=
  fun _ hβ ↦ le_antisymm (lowerProfile_le_mBeta hβ) (mBeta_le_lowerProfile hβ)

/-! ### 4. Endpoint Crossing Equation, Conjecture, and Refutation -/

/-- Crossing equation $\mathrm{cc}(x) = c(x)$ between the quasi-star and quasi-clique profiles. -/
def blmpvLowerCrossingEq (x : ℝ) : Prop :=
  quasiStarProfile x = quasiCliqueProfile x

theorem blmpvLowerCrossingEq_def (x : ℝ) :
    blmpvLowerCrossingEq x = (quasiStarProfile x = quasiCliqueProfile x) := by rfl

/-- Cubic crossing polynomial $16 x^3 - 40 x^2 + 41 x - 16$ governing the intersection of
$\mathrm{cc}(x)$ and $c(x)$ on $(0, 1)$. -/
def blmpvLowerCrossingPoly (x : ℝ) : ℝ :=
  16 * x ^ 3 - 40 * x ^ 2 + 41 * x - 16

theorem blmpvLowerCrossingPoly_def (x : ℝ) :
    blmpvLowerCrossingPoly x = 16 * x ^ 3 - 40 * x ^ 2 + 41 * x - 16 := by rfl

@[simp, grind =]
theorem blmpvLowerCrossingPoly_apply (x : ℝ) :
    blmpvLowerCrossingPoly x = 16 * x ^ 3 - 40 * x ^ 2 + 41 * x - 16 := by rfl

/-- Equivalence on $(0, 1)$ between the profile crossing equation $\mathrm{cc}(x) = c(x)$ and the
cubic equation $16 x^3 - 40 x^2 + 41 x - 16 = 0$. -/
theorem blmpvLowerCrossingEq_iff {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    blmpvLowerCrossingEq x ↔ blmpvLowerCrossingPoly x = 0 := by
  obtain ⟨hx0, hx1⟩ := hx
  set s : ℝ := √x
  set t : ℝ := √(1 - x)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx0
  have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = x := Real.sq_sqrt hx0.le
  have ht_sq : t ^ 2 = 1 - x := Real.sq_sqrt (by linarith)
  have hL_pos : 0 < 2 - 3 * x + 2 * x ^ 2 := by nlinarith [sq_nonneg (x - 3 / 4)]
  have hR_pos : 0 < 2 * (1 - x) * t + x * s := by positivity
  have hA_pos : 0 < x * (5 - 4 * x) := mul_pos hx0 (by linarith)
  have hB_pos : 0 < 4 * s * t := by positivity
  have hx1x_pos : 0 < x * (1 - x) := mul_pos hx0 (by linarith)
  have hstep1 : blmpvLowerCrossingEq x ↔ 2 - 3 * x + 2 * x ^ 2 = 2 * (1 - x) * t + x * s := by
    rw [blmpvLowerCrossingEq_def, quasiStarProfile_apply, quasiCliqueProfile_apply]
    change (1 - x) * (1 - t) ^ 2 = s ^ 3 * (1 - s) ↔ _
    have hlhs : (1 - x) * (1 - t) ^ 2 = (1 - x) * (2 - x) - 2 * (1 - x) * t := by
      have : (1 - t) ^ 2 = 2 - x - 2 * t := by nlinarith [ht_sq]
      rw [this]
      ring
    have hrhs : s ^ 3 * (1 - s) = x * s - x ^ 2 := by
      have hs3 : s ^ 3 = x * s := by rw [pow_succ, hs_sq]
      have hs4 : s ^ 4 = x ^ 2 := by
        calc
          s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = x ^ 2 := by rw [hs_sq]
      rw [show s ^ 3 * (1 - s) = s ^ 3 - s ^ 4 by ring, hs3, hs4]
    rw [hlhs, hrhs]
    constructor <;> intro h <;> linarith
  have hstep2 : 2 - 3 * x + 2 * x ^ 2 = 2 * (1 - x) * t + x * s ↔
      x * (5 - 4 * x) = 4 * s * t := by
    constructor
    · intro heq
      have hsq : (2 - 3 * x + 2 * x ^ 2) ^ 2 = (2 * (1 - x) * t + x * s) ^ 2 :=
        congrArg (fun u : ℝ ↦ u ^ 2) heq
      have hexp : (2 - 3 * x + 2 * x ^ 2) ^ 2 - (2 * (1 - x) * t + x * s) ^ 2 =
          x * (1 - x) * (x * (5 - 4 * x) - 4 * s * t) := by
        linear_combination -4 * (1 - x) ^ 2 * ht_sq - x ^ 2 * hs_sq
      have hzero : x * (1 - x) * (x * (5 - 4 * x) - 4 * s * t) = 0 := by linarith
      rcases mul_eq_zero.mp hzero with h1 | h2
      · linarith
      · linarith
    · intro heq
      have hexp : (2 - 3 * x + 2 * x ^ 2) ^ 2 - (2 * (1 - x) * t + x * s) ^ 2 =
          x * (1 - x) * (x * (5 - 4 * x) - 4 * s * t) := by
        linear_combination -4 * (1 - x) ^ 2 * ht_sq - x ^ 2 * hs_sq
      have hsq : (2 - 3 * x + 2 * x ^ 2) ^ 2 = (2 * (1 - x) * t + x * s) ^ 2 := by
        rw [heq, sub_self, mul_zero] at hexp
        linarith
      nlinarith
  have hstep3 : x * (5 - 4 * x) = 4 * s * t ↔ blmpvLowerCrossingPoly x = 0 := by
    rw [blmpvLowerCrossingPoly_apply]
    have h4st : (4 * s * t) ^ 2 = 16 * x * (1 - x) := by
      calc
        (4 * s * t) ^ 2 = 16 * s ^ 2 * t ^ 2 := by ring
        _ = 16 * x * (1 - x) := by rw [hs_sq, ht_sq]
    have hfac : (x * (5 - 4 * x)) ^ 2 - (4 * s * t) ^ 2 =
        x * (16 * x ^ 3 - 40 * x ^ 2 + 41 * x - 16) := by
      rw [h4st]
      ring
    constructor
    · intro heq
      have hzero : x * (16 * x ^ 3 - 40 * x ^ 2 + 41 * x - 16) = 0 := by
        rw [← hfac, heq, sub_self]
      rcases mul_eq_zero.mp hzero with h1 | h2
      · linarith
      · exact h2
    · intro hpoly
      have hsq : (x * (5 - 4 * x)) ^ 2 = (4 * s * t) ^ 2 := by
        rw [hpoly, mul_zero] at hfac
        linarith
      nlinarith
  exact hstep1.trans (hstep2.trans hstep3)

/-- The crossing polynomial $16 x^3 - 40 x^2 + 41 x - 16$ is strictly increasing on $\mathbb{R}$. -/
theorem blmpvLowerCrossingPoly_strictMono : StrictMono blmpvLowerCrossingPoly := by
  refine strictMono_of_deriv_pos fun x ↦ ?_
  have hd : HasDerivAt blmpvLowerCrossingPoly (48 * x ^ 2 - 80 * x + 41) x := by
    have hfun : blmpvLowerCrossingPoly = fun u : ℝ ↦ 16 * u ^ 3 - 40 * u ^ 2 + 41 * u - 16 := by
      funext u
      exact blmpvLowerCrossingPoly_apply u
    rw [hfun]
    have h3 : HasDerivAt (fun u : ℝ ↦ 16 * u ^ 3) (16 * (3 * x ^ 2)) x :=
      (hasDerivAt_pow 3 x).const_mul 16
    have h2 : HasDerivAt (fun u : ℝ ↦ 40 * u ^ 2) (40 * (2 * x ^ 1)) x :=
      (hasDerivAt_pow 2 x).const_mul 40
    have h1 : HasDerivAt (fun u : ℝ ↦ 41 * u) (41 * 1) x :=
      (hasDerivAt_id x).const_mul 41
    exact (((h3.sub h2).add h1).sub (hasDerivAt_const x 16)).congr_deriv (by ring)
  rw [hd.deriv]
  nlinarith [sq_nonneg (x - 5 / 6)]

/-- There is a unique crossing point $x \in (0, 1)$ where $\mathrm{cc}(x) = c(x)$. -/
theorem existsUnique_blmpvLowerCrossing :
    ∃! x : ℝ, x ∈ Set.Ioo (0 : ℝ) 1 ∧ blmpvLowerCrossingEq x := by
  have hcont : ContinuousOn blmpvLowerCrossingPoly (Set.Icc (0 : ℝ) 1) := by
    have hfun : blmpvLowerCrossingPoly = fun u : ℝ ↦ 16 * u ^ 3 - 40 * u ^ 2 + 41 * u - 16 := by
      funext u
      exact blmpvLowerCrossingPoly_apply u
    rw [hfun]
    fun_prop
  have h0 : blmpvLowerCrossingPoly 0 = -16 := by simp [blmpvLowerCrossingPoly_apply]
  have h1 : blmpvLowerCrossingPoly 1 = 1 := by
    rw [blmpvLowerCrossingPoly_apply]
    norm_num
  have hivt : (0 : ℝ) ∈ blmpvLowerCrossingPoly '' Set.Icc (0 : ℝ) 1 :=
    intermediate_value_Icc zero_le_one hcont ⟨by linarith, by linarith⟩
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := hivt
  have hx₀_ne0 : x₀ ≠ 0 := fun h ↦ by subst h; linarith
  have hx₀_ne1 : x₀ ≠ 1 := fun h ↦ by subst h; linarith
  have hx₀_ioo : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀_mem.1 hx₀_ne0.symm, lt_of_le_of_ne hx₀_mem.2 hx₀_ne1⟩
  refine ⟨x₀, ⟨hx₀_ioo, (blmpvLowerCrossingEq_iff hx₀_ioo).mpr hx₀_eq⟩, ?_⟩
  rintro x ⟨hx_ioo, hx_eq⟩
  exact blmpvLowerCrossingPoly_strictMono.injective
    (((blmpvLowerCrossingEq_iff hx_ioo).mp hx_eq).trans hx₀_eq.symm)

/-- The endpoint lower-profile conjecture asserting that $i(S_{2,1}, \beta)$ coincides with
$\mathrm{cc}(\beta)$ up to the crossing point $x \in (0, 1)$ and with $c(\beta)$ beyond $x$. -/
def blmpvLowerConjecture : Prop :=
  ∃ x ∈ Set.Ioo (0 : ℝ) 1,
    blmpvLowerCrossingEq x ∧
    ∀ β ∈ Set.Icc (0 : ℝ) 1,
      lowerProfile β = if β ≤ x then quasiStarProfile β else quasiCliqueProfile β

theorem blmpvLowerConjecture_def :
    blmpvLowerConjecture =
      (∃ x ∈ Set.Ioo (0 : ℝ) 1,
        blmpvLowerCrossingEq x ∧
        ∀ β ∈ Set.Icc (0 : ℝ) 1,
          lowerProfile β = if β ≤ x then quasiStarProfile β else quasiCliqueProfile β) := by
  rfl

/-- Strict counterexample at $\beta = 9/10$: the three-class parameter $z = 47/50$ yields
$i(S_{2,1}, 9/10) \le \frac{19600663}{450000000} < \min\{\mathrm{cc}(9/10), c(9/10)\}$. -/
theorem lowerProfile_nine_tenths_lt_min :
    lowerProfile (9 / 10) < min (quasiStarProfile (9 / 10)) (quasiCliqueProfile (9 / 10)) := by
  have hβ : (9 / 10 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hz_mem : (47 / 50 : ℝ) ∈ jBeta (9 / 10) := by
    rw [mem_jBeta_iff]
    have hlo : (3 / 50 : ℝ) ≤ √(1 - 9 / 10) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    have hhi : (47 / 50 : ℝ) ≤ √(9 / 10) :=
      Real.le_sqrt_of_sq_le (by norm_num)
    exact ⟨by linarith, hhi⟩
  have hh_val : hBeta (9 / 10) (47 / 50) = 41 / 300 := by
    rw [hBeta_of_ne_one (by norm_num)]
    norm_num
  have hc_val : cBeta (9 / 10) (47 / 50) = 19600663 / 450000000 := by
    rw [cBeta_of_ne_one (by norm_num), hh_val]
    norm_num
  have hprof_le : lowerProfile (9 / 10) ≤ 19600663 / 450000000 := by
    rw [lower_profile_theorem (9 / 10) hβ]
    exact hc_val ▸ mBeta_le_of_mem_jBeta hβ hz_mem
  have hqs_gt : (19600663 / 450000000 : ℝ) < quasiStarProfile (9 / 10) := by
    rw [quasiStarProfile_apply]
    have hsqrt_le : √(1 - 9 / 10) ≤ 317 / 1000 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have h1_ge : (683 / 1000 : ℝ) ≤ 1 - √(1 - 9 / 10) := by linarith
    have hsq_ge : (683 / 1000 : ℝ) ^ 2 ≤ (1 - √(1 - 9 / 10)) ^ 2 := by nlinarith
    nlinarith
  have hqc_gt : (19600663 / 450000000 : ℝ) < quasiCliqueProfile (9 / 10) := by
    rw [quasiCliqueProfile_apply]
    set s : ℝ := √(9 / 10)
    have hs_sq : s ^ 2 = 9 / 10 := Real.sq_sqrt (by norm_num)
    have hs_ge : (9486 / 10000 : ℝ) ≤ s := Real.le_sqrt_of_sq_le (by norm_num)
    have hrew : s ^ 3 * (1 - s) = (9 / 10) * (s - 9 / 10) := by
      have hs3 : s ^ 3 = (9 / 10) * s := by rw [pow_succ, hs_sq]
      have hs4 : s ^ 4 = (9 / 10) ^ 2 := by
        calc
          s ^ 4 = (s ^ 2) ^ 2 := by ring
          _ = (9 / 10) ^ 2 := by rw [hs_sq]
      rw [show s ^ 3 * (1 - s) = s ^ 3 - s ^ 4 by ring, hs3, hs4]; ring
    rw [hrew]
    linarith
  exact lt_min (lt_of_le_of_lt hprof_le hqs_gt) (lt_of_le_of_lt hprof_le hqc_gt)

/-- Disproof of the endpoint lower-profile conjecture. -/
theorem blmpvLowerConjecture_false : ¬ blmpvLowerConjecture := by
  rintro ⟨x, _, _, hconj⟩
  have hlt := lowerProfile_nine_tenths_lt_min
  have heq := hconj (9 / 10) (by norm_num)
  split_ifs at heq with hle
  · linarith [lt_min_iff.mp hlt]
  · linarith [lt_min_iff.mp hlt]

end Papers.arxiv_2606_23351

end
