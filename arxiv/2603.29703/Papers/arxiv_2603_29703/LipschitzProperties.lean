module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amos Uderzo, "On Lipschitzian properties of
   multifunctions defined implicitly by "split" feasibility problems", arXiv:2603.29703,
   https://arxiv.org/abs/2603.29703. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_29703.DualRegularity
public import Papers.arxiv_2603_29703.Preliminaries

import Mathlib.Analysis.Normed.Operator.Banach
import TauCeti.Topology.MetricSpace.Thickening

/-!
# Lipschitzian Properties of Parametric Split Feasibility Solution Maps

Formalization of Sections 3.2–3.4 of Amos Uderzo, "On Lipschitzian properties of multifunctions
defined implicitly by 'split' feasibility problems" (`arXiv:2603.29703`), in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Lipschitz lower semicontinuity and linear convergence** (Section 3.2):
   `solMap_isLipLscAt_of_drc`, `solMap_isLipLscAt_of_isDualRegularAt`, and
   `exists_tendsto_linear_solMap_tail_of_drc`.
2. **Calmness and isolated calmness** (Section 3.3): `solMap_isCalmMultiAt_of_drc`,
   `solMap_isCalmMultiAt_of_isDualRegularAt`, and `solMap_isIsolatedCalmAt_of_drc`.
3. **Aubin property, linear convergence, counterexamples, and local Hausdorff-Lipschitzness**
   (Section 3.4): `solMap_hasAubinAround_of_drc`, `solMap_hasAubinAround_of_isDualRegularAt`,
   `solMap_eq_singleton_of_isIsolatedCalm`, `solMap_linear_convergence_of_aubin`,
   `ex34_aubin_without_drc`, `exists_counterexample_corollary_3_4_2`, and the self-contained
   repaired theorem `solMap_locallyHausdorffLipschitz_of_drc`.

## Main declarations

- `solMap_isLipLscAt_of_drc`, `solMap_isLipLscAt_of_isDualRegularAt`,
  `exists_tendsto_linear_solMap_tail_of_drc`.
- `solMap_isCalmMultiAt_of_drc`, `solMap_isCalmMultiAt_of_isDualRegularAt`,
  `solMap_isIsolatedCalmAt_of_drc`.
- `solMap_hasAubinAround_of_drc`, `solMap_hasAubinAround_of_isDualRegularAt`,
  `solMap_eq_singleton_of_isIsolatedCalm`, `solMap_linear_convergence_of_aubin`.
- `ex34_aubin_without_drc`, `exists_counterexample_corollary_3_4_2`,
  `solMap_locallyHausdorffLipschitz_of_drc`.

## Source correspondence

Anchored to `Reich80b.tex` (Sections 3.2–3.4, lines 1355–1899):

- Theorem 3.2 (`\label{thm:SolvLiplsc}`, `\eqref{in:LiplscSolvest}`):
  `solMap_isLipLscAt_of_drc`, `solMap_isLipLscAt_of_isDualRegularAt`.
- Remark 3.2 (lines 1453–1461): `exists_tendsto_linear_solMap_tail_of_drc`.
- Theorem 3.3 (`\label{thm:Solvcalm}`, `\eqref{in:calmSolvest}`):
  `solMap_isCalmMultiAt_of_drc`, `solMap_isCalmMultiAt_of_isDualRegularAt`.
- Corollary 3.3.1: `solMap_isIsolatedCalmAt_of_drc`.
- Theorem 3.4 (`\label{thm:SolvAubin}`, `\eqref{in:AubinSolvest}`):
  `solMap_hasAubinAround_of_drc`, `solMap_hasAubinAround_of_isDualRegularAt`.
- Corollary 3.4.1 (lines 1762–1789): `solMap_eq_singleton_of_isIsolatedCalm`,
  `solMap_linear_convergence_of_aubin`.
- Example 3.4 (lines 1794–1833): `ex34_aubin_without_drc`.
- Corollary 3.4.2 (lines 1842–1899): `exists_counterexample_corollary_3_4_2`,
  `solMap_locallyHausdorffLipschitz_of_drc`.

## Formalization Notes

- **Corollary 3.4.2** (`Reich80b.tex`, lines 1842–1899, `arXiv:2603.29703`): the statement assumes
  the Aubin property, joint Lipschitzness, and dual regularity only at a single graph point
  `(\bar p, \bar x)`, and describes `Q` as locally compact around `A(\bar p, \bar x)` rather than
  around `\bar p`. As witnessed by `exists_counterexample_corollary_3_4_2` (`P = \X = \Y = \R`,
  `C(p) = [0, 1]`, `A(p, x) = x`, `Q(0) = [-1, 1]`, `Q(p) = [-1, 1/2]` for `p \neq 0`,
  `\bar p = \bar x = 0`), local compactness and all local hypotheses at `(0, 0)` can hold while
  `\Sigma(0) = [0, 1]` and `\Sigma(p) = [0, 1/2]` for `p \neq 0`, so `\Sigma` fails local
  Hausdorff-Lipschitzness around `0`. Requiring the Aubin and dual-regularity hypotheses at
  `(\bar p, x)` for every `x \in \Sigma(\bar p)` (along with local compactness of `Q` around
  `\bar p`) yields the repaired theorem `solMap_locallyHausdorffLipschitz_of_drc`.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_29703

private lemma exists_gt_add_three_div_lt {a b c d : ℝ≥0∞}
    (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hd0 : 0 < d) (hd : d ≠ ⊤) {g : ℝ}
    (h : (a + b + c) / d < ENNReal.ofReal g) :
    ∃ a' b' c' : ℝ,
      a < ENNReal.ofReal a' ∧ b < ENNReal.ofReal b' ∧ c < ENNReal.ofReal c' ∧
      (a' + b' + c') / d.toReal < g := by
  have hg : 0 < g := ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
  set τ : ℝ := d.toReal
  have hτ_pos : 0 < τ := ENNReal.toReal_pos hd0.ne' hd
  have ha' : a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal ha).symm
  have hb' : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb).symm
  have hc' : c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc).symm
  have hd' : d = ENNReal.ofReal τ := (ENNReal.ofReal_toReal hd).symm
  have hdiv_eq : (a + b + c) / d = ENNReal.ofReal ((a.toReal + b.toReal + c.toReal) / τ) := by
    conv_lhs => rw [ha', hb', hc', hd']
    rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_add (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        ENNReal.toReal_nonneg,
      ← ENNReal.ofReal_div_of_pos hτ_pos]
  rw [hdiv_eq, ENNReal.ofReal_lt_ofReal_iff hg] at h
  have hmul : a.toReal + b.toReal + c.toReal < τ * g := by
    linarith [(div_lt_iff₀ hτ_pos).mp h]
  set ε : ℝ := (τ * g - (a.toReal + b.toReal + c.toReal)) / 4
  have hε_pos : 0 < ε := by dsimp only [ε]; linarith
  refine ⟨a.toReal + ε, b.toReal + ε, c.toReal + ε, ?_, ?_, ?_, ?_⟩
  · conv_lhs => rw [ha']
    exact (ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε_pos)).mpr (lt_add_of_pos_right _ hε_pos)
  · conv_lhs => rw [hb']
    exact (ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε_pos)).mpr (lt_add_of_pos_right _ hε_pos)
  · conv_lhs => rw [hc']
    exact (ENNReal.ofReal_lt_ofReal_iff
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg hε_pos)).mpr (lt_add_of_pos_right _ hε_pos)
  · rw [div_lt_iff₀ hτ_pos]
    dsimp only [ε]
    linarith

private lemma solMap_infDist_errorBound_real_inv {P X Y : Type*} [MetricSpace P]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_lsc : IsLscMultiAt C p₀ x₀) (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀))
    (hA_cont : ContinuousAt (fun p ↦ A p x₀) p₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ) :
    ∃ η > 0, ∃ ζ > 0,
      (∀ p ∈ Metric.closedBall p₀ ζ, (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty) ∧
      ∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ η,
        Metric.infDist x (solMap C Q A p) ≤
          (drcModulus C Q A p₀ x₀ δ).toReal⁻¹ * meritFun C Q A p x := by
  obtain ⟨η, hη, ζ, hζ, hne, hbound⟩ :=
    solMap_infDist_errorBound_of_drc hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
  refine ⟨η, hη, ζ, hζ, hne, fun p hp x hx ↦ ?_⟩
  simpa [ENNReal.toReal_inv] using hbound p hp x hx

private lemma infDist_Ici_real (a x : ℝ) : Metric.infDist x (Set.Ici a) = max (a - x) 0 := by
  rcases le_or_gt a x with hax | hxa
  · rw [Metric.infDist_zero_of_mem hax, max_eq_right (sub_nonpos.mpr hax)]
  · rw [max_eq_left (sub_nonneg.mpr hxa.le)]
    refine le_antisymm ((Metric.infDist_le_dist_of_mem (le_rfl : a ∈ Set.Ici a)).trans_eq ?_)
      ((Metric.le_infDist ⟨a, le_rfl⟩).mpr fun y hy ↦ ?_)
    · rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hxa), neg_sub]
    · have hay : a ≤ y := hy
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hxa.trans_le hay)), neg_sub]
      linarith

private lemma cthickening_Ici_of_nonneg {a r : ℝ} (hr : 0 ≤ r) :
    Metric.cthickening r (Set.Ici a) = Set.Ici (a - r) := by
  ext y
  rw [TauCeti.mem_cthickening_iff_infDist_le ⟨a, le_rfl⟩ hr, infDist_Ici_real]
  simp only [Set.mem_Ici, max_le_iff, sub_le_iff_le_add]
  exact ⟨fun ⟨h, _⟩ ↦ by linarith, fun h ↦ ⟨by linarith, hr⟩⟩

private lemma neg_id_mem_dualNormalCone_Ici_sphere (a : ℝ) :
    (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∈
      VariationalAnalysis.dualNormalCone (Set.Ici a) a ∩ Metric.sphere 0 1 := by
  refine ⟨⟨le_rfl, fun y hy ↦ ?_⟩, ?_⟩
  · simp only [neg_apply, ContinuousLinearMap.id_apply]; linarith [show a ≤ y from hy]
  · rw [Metric.mem_sphere, dist_zero_right, norm_neg, ContinuousLinearMap.norm_id]

/-! ### Lipschitz lower semicontinuity and linear convergence -/

section LipLscSection

variable {P X Y : Type*} [MetricSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma solMap_isLipLscAtWith_of_bounds
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    {η ζ τ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hζ : 0 < ζ)
    (hne : ∀ p ∈ Metric.closedBall p₀ ζ, (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty)
    (hbound : ∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ η,
      Metric.infDist x (solMap C Q A p) ≤ τ⁻¹ * meritFun C Q A p x)
    {ℓC γA ℓQ ℓ : ℝ} (hC_with : IsLipLscAtWith C p₀ x₀ ℓC)
    (hQ_with : IsLipLscAtWith Q p₀ (A p₀ x₀) ℓQ)
    (hA_with : IsMapCalmAtMetricWith (fun p ↦ A p x₀) p₀ γA)
    (hlt : (ℓC + γA + ℓQ) / τ < ℓ) :
    IsLipLscAtWith (solMap C Q A) p₀ x₀ ℓ := by
  rcases hC_with with ⟨_, hℓC, rC, hrC, hC_sub⟩
  rcases hQ_with with ⟨_, hℓQ, rQ, hrQ, hQ_sub⟩
  rcases hA_with with ⟨hγA, rA, hrA, hA_calm⟩
  have hℓ_pos : 0 < ℓ := lt_trans (div_pos (by linarith) hτ) hlt
  set rS : ℝ := min ζ (min rC (min rQ rA))
  have hrS_pos : 0 < rS := lt_min hζ (lt_min hrC (lt_min hrQ hrA))
  refine ⟨hsol, hℓ_pos, rS, hrS_pos, fun p hp ↦ ?_⟩
  rcases eq_or_ne p p₀ with rfl | hp_ne
  · exact ⟨x₀, SetValuedMap.mem_graph_iff.mp hsol, Metric.mem_closedBall_self (by positivity)⟩
  · have hpζ : p ∈ Metric.closedBall p₀ ζ :=
      Metric.closedBall_subset_closedBall (min_le_left _ _) hp
    have hprC : p ∈ Metric.closedBall p₀ rC :=
      Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hp
    have hprQ : p ∈ Metric.closedBall p₀ rQ := Metric.closedBall_subset_closedBall
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hp
    have hprA : p ∈ Metric.closedBall p₀ rA := Metric.closedBall_subset_closedBall
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hp
    obtain ⟨c, hcC, hc_ball⟩ := hC_sub p hprC
    have hdC : Metric.infDist x₀ (C p) ≤ ℓC * dist p p₀ :=
      (Metric.infDist_le_dist_of_mem hcC).trans
        (by rw [dist_comm]; exact Metric.mem_closedBall.mp hc_ball)
    obtain ⟨q, hqQ, hq_ball⟩ := hQ_sub p hprQ
    have hdQ₀ : Metric.infDist (A p₀ x₀) (Q p) ≤ ℓQ * dist p p₀ :=
      (Metric.infDist_le_dist_of_mem hqQ).trans
        (by rw [dist_comm]; exact Metric.mem_closedBall.mp hq_ball)
    have hdA : dist (A p x₀) (A p₀ x₀) ≤ γA * dist p p₀ := hA_calm p hprA
    have hdQ : Metric.infDist (A p x₀) (Q p) ≤ (γA + ℓQ) * dist p p₀ := by
      have htri := Metric.infDist_le_infDist_add_dist (x := A p x₀) (y := A p₀ x₀) (s := Q p)
      linarith
    have hmerit : meritFun C Q A p x₀ ≤ (ℓC + γA + ℓQ) * dist p p₀ := by
      rw [meritFun_def]; linarith
    have hinf_le : Metric.infDist x₀ (solMap C Q A p) ≤ ((ℓC + γA + ℓQ) / τ) * dist p p₀ := by
      calc Metric.infDist x₀ (solMap C Q A p)
          ≤ τ⁻¹ * meritFun C Q A p x₀ := hbound p hpζ x₀ (Metric.mem_closedBall_self hη.le)
        _ ≤ τ⁻¹ * ((ℓC + γA + ℓQ) * dist p p₀) :=
            mul_le_mul_of_nonneg_left hmerit (inv_nonneg.mpr hτ.le)
        _ = ((ℓC + γA + ℓQ) / τ) * dist p p₀ := by ring
    have hinf_lt : Metric.infDist x₀ (solMap C Q A p) < ℓ * dist p p₀ :=
      hinf_le.trans_lt (mul_lt_mul_of_pos_right hlt (dist_pos.mpr hp_ne))
    obtain ⟨x, hx_sol, hx_dist⟩ :=
      (Metric.infDist_lt_iff ((hne p hpζ).mono Set.inter_subset_left)).mp hinf_lt
    exact ⟨x, hx_sol, Metric.mem_closedBall.mpr (by rw [dist_comm]; exact hx_dist.le)⟩

/-- Under standing convexity, closedness, and nonemptiness assumptions, Lipschitz lower
semicontinuity of `C` and `Q`, single-valued calmness of `p ↦ A p x₀`, and positive dual
regularity modulus imply Lipschitz lower semicontinuity of `solMap C Q A` at `(p₀, x₀)` together
with the quantitative exact modulus bound. -/
theorem solMap_isLipLscAt_of_drc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_liplsc : IsLipLscAt C p₀ x₀) (hQ_liplsc : IsLipLscAt Q p₀ (A p₀ x₀))
    (hA_calm : IsMapCalmAtMetric (fun p ↦ A p x₀) p₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ) :
    IsLipLscAt (solMap C Q A) p₀ x₀ ∧
      exactLipLscBound (solMap C Q A) p₀ x₀ ≤
        (exactLipLscBound C p₀ x₀ + exactMapCalmBound (fun p ↦ A p x₀) p₀ +
          exactLipLscBound Q p₀ (A p₀ x₀)) / drcModulus C Q A p₀ x₀ δ := by
  have hC_lsc : IsLscMultiAt C p₀ x₀ := hC_liplsc.isLscMultiAt
  have hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀) := hQ_liplsc.isLscMultiAt
  have hA_cont : ContinuousAt (fun p ↦ A p x₀) p₀ := hA_calm.continuousAt
  by_cases htop : drcModulus C Q A p₀ x₀ δ = ⊤
  · obtain ⟨η, hη, ζ, hζ, _, hbound⟩ :=
      solMap_errorBound_of_drc hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
    have hwith : ∀ ℓ : ℝ, 0 < ℓ → IsLipLscAtWith (solMap C Q A) p₀ x₀ ℓ := fun ℓ hℓ ↦ by
      refine ⟨hsol, hℓ, ζ, hζ, fun p hp ↦ ?_⟩
      have h0 := hbound p hp x₀ (Metric.mem_closedBall_self hη.le)
      rw [htop, ENNReal.inv_top, zero_mul, nonpos_iff_eq_zero] at h0
      exact ⟨x₀, (Metric.mem_iff_infEDist_zero_of_closed
        (isClosed_solMap (hC p).2.1 (hQ p).2.1)).mpr h0,
        Metric.mem_closedBall_self (mul_nonneg hℓ.le dist_nonneg)⟩
    refine ⟨⟨1, hwith 1 zero_lt_one⟩, ?_⟩
    rw [htop, ENNReal.div_top]
    exact exactLipLscBound_le_of_forall_gt fun γ hγ ↦ hwith γ (ENNReal.ofReal_pos.mp hγ)
  · have hτ_pos : 0 < (drcModulus C Q A p₀ x₀ δ).toReal := ENNReal.toReal_pos hτ.ne' htop
    obtain ⟨η, hη, ζ, hζ, hne, hbound⟩ :=
      solMap_infDist_errorBound_real_inv hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
    rcases hC_liplsc with ⟨ℓC, hC_with⟩
    rcases hQ_liplsc with ⟨ℓQ, hQ_with⟩
    rcases hA_calm with ⟨γA, hA_with⟩
    refine ⟨⟨(ℓC + γA + ℓQ) / (drcModulus C Q A p₀ x₀ δ).toReal + 1,
        solMap_isLipLscAtWith_of_bounds hsol hτ_pos hη hζ hne hbound hC_with hQ_with hA_with
          (lt_add_one _)⟩, ?_⟩
    have hC_nt : exactLipLscBound C p₀ x₀ ≠ ⊤ :=
      isLipLscAt_iff_exactLipLscBound_ne_top.mp ⟨ℓC, hC_with⟩
    have hQ_nt : exactLipLscBound Q p₀ (A p₀ x₀) ≠ ⊤ :=
      isLipLscAt_iff_exactLipLscBound_ne_top.mp ⟨ℓQ, hQ_with⟩
    have hA_nt : exactMapCalmBound (fun p ↦ A p x₀) p₀ ≠ ⊤ :=
      isMapCalmAtMetric_iff_exactMapCalmBound_ne_top.mp ⟨γA, hA_with⟩
    refine exactLipLscBound_le_of_forall_gt fun γ hγ ↦ ?_
    obtain ⟨a', b', c', ha', hb', hc', hlt⟩ :=
      exists_gt_add_three_div_lt hC_nt hA_nt hQ_nt hτ htop hγ
    exact solMap_isLipLscAtWith_of_bounds hsol hτ_pos hη hζ hne hbound
      (isLipLscAtWith_of_exactLipLscBound_lt ha')
      (isLipLscAtWith_of_exactLipLscBound_lt hc')
      (isMapCalmAtMetricWith_of_exactMapCalmBound_lt hb') hlt

/-- Existential dual-regularity formulation of Lipschitz lower semicontinuity of `solMap C Q A`
at `(p₀, x₀)`. -/
theorem solMap_isLipLscAt_of_isDualRegularAt [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hC_liplsc : IsLipLscAt C p₀ x₀) (hQ_liplsc : IsLipLscAt Q p₀ (A p₀ x₀))
    (hA_calm : IsMapCalmAtMetric (fun p ↦ A p x₀) p₀)
    (hdrc : IsDualRegularAt C Q A p₀ x₀) :
    IsLipLscAt (solMap C Q A) p₀ x₀ ∧
      ∃ δ > 0, 0 < drcModulus C Q A p₀ x₀ δ ∧
        exactLipLscBound (solMap C Q A) p₀ x₀ ≤
          (exactLipLscBound C p₀ x₀ + exactMapCalmBound (fun p ↦ A p x₀) p₀ +
            exactLipLscBound Q p₀ (A p₀ x₀)) / drcModulus C Q A p₀ x₀ δ := by
  rcases hdrc with ⟨δ, hsol, hδ, hτ⟩
  have hres := solMap_isLipLscAt_of_drc hC hQ hsol hC_liplsc hQ_liplsc hA_calm hδ hτ
  exact ⟨hres.1, δ, hδ, hτ, hres.2⟩

/-- Linear convergence of approximated solutions along any tail of a convergent parameter sequence
`pseq n → p₀`, at any rate `ℓ` strictly exceeding the Lipschitz lower semicontinuity bound. -/
theorem exists_tendsto_linear_solMap_tail_of_drc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ ℓ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_liplsc : IsLipLscAt C p₀ x₀) (hQ_liplsc : IsLipLscAt Q p₀ (A p₀ x₀))
    (hA_calm : IsMapCalmAtMetric (fun p ↦ A p x₀) p₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ)
    {pseq : ℕ → P} (hp : Tendsto pseq atTop (𝓝 p₀))
    (hℓ : (exactLipLscBound C p₀ x₀ + exactMapCalmBound (fun p ↦ A p x₀) p₀ +
        exactLipLscBound Q p₀ (A p₀ x₀)) / drcModulus C Q A p₀ x₀ δ < ENNReal.ofReal ℓ) :
    ∃ N : ℕ, ∃ xseq : ℕ → X,
      (∀ n ≥ N, xseq n ∈ solMap C Q A (pseq n) ∧ dist (xseq n) x₀ ≤ ℓ * dist (pseq n) p₀) ∧
      Tendsto xseq atTop (𝓝 x₀) := by
  classical
  have hres := solMap_isLipLscAt_of_drc hC hQ hsol hC_liplsc hQ_liplsc hA_calm hδ hτ
  rcases isLipLscAtWith_of_exactLipLscBound_lt (hres.2.trans_lt hℓ) with ⟨_, _, r, hr, hball⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hp (Metric.closedBall_mem_nhds p₀ hr))
  have hchoice : ∀ n : ℕ, ∃ x : X,
      (n ≥ N → x ∈ solMap C Q A (pseq n) ∧ dist x x₀ ≤ ℓ * dist (pseq n) p₀) := fun n ↦ by
    by_cases hn : n ≥ N
    · obtain ⟨x, hx_sol, hx_ball⟩ := hball (pseq n) (hN n hn)
      exact ⟨x, fun _ ↦ ⟨hx_sol, Metric.mem_closedBall.mp hx_ball⟩⟩
    · exact ⟨x₀, fun h ↦ absurd h hn⟩
  choose xseq hxseq using hchoice
  refine ⟨N, xseq, hxseq, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hdist0 : Tendsto (fun n ↦ ℓ * dist (pseq n) p₀) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hp)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdist0
    (Eventually.of_forall fun _ ↦ dist_nonneg)
    (eventually_atTop.mpr ⟨N, fun n hn ↦ (hxseq n hn).2⟩)

end LipLscSection

/-! ### Calmness and isolated calmness -/

section CalmnessSection

variable {P X Y : Type*} [MetricSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma solMap_isCalmMultiAtWith_of_bounds
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    {η ζ τ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hζ : 0 < ζ)
    (hbound : ∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ η,
      Metric.infDist x (solMap C Q A p) ≤ τ⁻¹ * meritFun C Q A p x)
    {γC ℓA γQ : ℝ} (hC_with : IsCalmMultiAtWith C p₀ x₀ γC)
    (hQ_with : IsCalmMultiAtWith Q p₀ (A p₀ x₀) γQ)
    (hA_with : IsJointLipAroundWith (fun p x ↦ A p x) p₀ x₀ ℓA) :
    IsCalmMultiAtWith (solMap C Q A) p₀ x₀ ((γC + ℓA + γQ) / τ) := by
  rcases hC_with with ⟨hgphC, hγC, rC, hrC, ηC, hηC, hC_calm⟩
  rcases hQ_with with ⟨hgphQ, hγQ, rQ, hrQ, ηQ, hηQ, hQ_calm⟩
  rcases hA_with with ⟨hℓA, rA, hrA, hA_lip⟩
  have hsol₀ : x₀ ∈ solMap C Q A p₀ := SetValuedMap.mem_graph_iff.mp hsol
  have hC₀_ne : (C p₀).Nonempty := ⟨x₀, SetValuedMap.mem_graph_iff.mp hgphC⟩
  have hQ₀_ne : (Q p₀).Nonempty := ⟨A p₀ x₀, SetValuedMap.mem_graph_iff.mp hgphQ⟩
  have hL_pos : 0 < (γC + ℓA + γQ) / τ := div_pos (by linarith) hτ
  set ηS : ℝ := min η (min ηC (min ηQ (min rA (ηQ / (2 * ℓA)))))
  set rS : ℝ := min ζ (min rC (min rQ (min rA (ηQ / (2 * ℓA)))))
  have hηS_pos : 0 < ηS :=
    lt_min hη (lt_min hηC (lt_min hηQ (lt_min hrA (div_pos hηQ (by positivity)))))
  have hrS_pos : 0 < rS :=
    lt_min hζ (lt_min hrC (lt_min hrQ (lt_min hrA (div_pos hηQ (by positivity)))))
  refine ⟨hsol, hL_pos, rS, hrS_pos, ηS, hηS_pos, fun p hp x hx ↦ ?_⟩
  have hx_sol := mem_solMap_iff.mp hx.1
  have hxη : x ∈ Metric.closedBall x₀ η :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hx.2
  have hxηC : x ∈ Metric.closedBall x₀ ηC :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hx.2
  have hxrA : x ∈ Metric.closedBall x₀ rA := Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))) hx.2
  have hxηQ_half : dist x x₀ ≤ ηQ / (2 * ℓA) := (Metric.mem_closedBall.mp hx.2).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  have hprC : p ∈ Metric.closedBall p₀ rC :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hp
  have hprQ : p ∈ Metric.closedBall p₀ rQ := Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hp
  have hprA : p ∈ Metric.closedBall p₀ rA := Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))) hp
  have hpηQ_half : dist p p₀ ≤ ηQ / (2 * ℓA) := (Metric.mem_closedBall.mp hp).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  have hdC : Metric.infDist x (C p₀) ≤ γC * dist p p₀ :=
    (TauCeti.mem_cthickening_iff_infDist_le hC₀_ne (mul_nonneg hγC.le dist_nonneg)).mp
      (hC_calm p hprC ⟨hx_sol.1, hxηC⟩)
  have hA_px_p0x0 : dist (A p x) (A p₀ x₀) ≤ ηQ := by
    calc dist (A p x) (A p₀ x₀)
        ≤ ℓA * (dist p p₀ + dist x x₀) :=
          hA_lip p hprA p₀ (Metric.mem_closedBall_self hrA.le) x hxrA x₀
            (Metric.mem_closedBall_self hrA.le)
      _ ≤ ℓA * (ηQ / (2 * ℓA) + ηQ / (2 * ℓA)) := by gcongr
      _ = ηQ := by field_simp [hℓA.ne']; ring
  have hdQ_px : Metric.infDist (A p x) (Q p₀) ≤ γQ * dist p p₀ :=
    (TauCeti.mem_cthickening_iff_infDist_le hQ₀_ne (mul_nonneg hγQ.le dist_nonneg)).mp
      (hQ_calm p hprQ ⟨hx_sol.2, Metric.mem_closedBall.mpr hA_px_p0x0⟩)
  have hdA_p0_p : dist (A p₀ x) (A p x) ≤ ℓA * dist p p₀ := by
    simpa [dist_self, add_zero, dist_comm p₀ p] using
      hA_lip p₀ (Metric.mem_closedBall_self hrA.le) p hprA x hxrA x hxrA
  have hdQ : Metric.infDist (A p₀ x) (Q p₀) ≤ (ℓA + γQ) * dist p p₀ := by
    have htri := Metric.infDist_le_infDist_add_dist (x := A p₀ x) (y := A p x) (s := Q p₀)
    linarith
  have hmerit : meritFun C Q A p₀ x ≤ (γC + ℓA + γQ) * dist p p₀ := by
    rw [meritFun_def]; linarith
  have hinf : Metric.infDist x (solMap C Q A p₀) ≤ ((γC + ℓA + γQ) / τ) * dist p p₀ := by
    calc Metric.infDist x (solMap C Q A p₀)
        ≤ τ⁻¹ * meritFun C Q A p₀ x := hbound p₀ (Metric.mem_closedBall_self hζ.le) x hxη
      _ ≤ τ⁻¹ * ((γC + ℓA + γQ) * dist p p₀) :=
          mul_le_mul_of_nonneg_left hmerit (inv_nonneg.mpr hτ.le)
      _ = ((γC + ℓA + γQ) / τ) * dist p p₀ := by ring
  exact (TauCeti.mem_cthickening_iff_infDist_le ⟨x₀, hsol₀⟩
    (mul_nonneg hL_pos.le dist_nonneg)).mpr hinf

/-- Under standing convexity, closedness, and nonemptiness assumptions, lower semicontinuity and
calmness of `C` and `Q`, joint local Lipschitzness of `A`, and positive dual regularity modulus
imply calmness of `solMap C Q A` at `(p₀, x₀)` together with the quantitative exact bound. -/
theorem solMap_isCalmMultiAt_of_drc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_lsc : IsLscMultiAt C p₀ x₀) (hC_calm : IsCalmMultiAt C p₀ x₀)
    (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀)) (hQ_calm : IsCalmMultiAt Q p₀ (A p₀ x₀))
    (hA_lip : IsJointLipAround (fun p x ↦ A p x) p₀ x₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ) :
    IsCalmMultiAt (solMap C Q A) p₀ x₀ ∧
      exactCalmMultiBound (solMap C Q A) p₀ x₀ ≤
        (exactCalmMultiBound C p₀ x₀ + exactJointLipBound (fun p x ↦ A p x) p₀ x₀ +
          exactCalmMultiBound Q p₀ (A p₀ x₀)) / drcModulus C Q A p₀ x₀ δ := by
  have hA_cont : ContinuousAt (fun p ↦ A p x₀) p₀ := hA_lip.continuousAt_left
  by_cases htop : drcModulus C Q A p₀ x₀ δ = ⊤
  · obtain ⟨η, hη, ζ, hζ, _, hbound⟩ :=
      solMap_errorBound_of_drc hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
    have hsub : Metric.closedBall x₀ η ⊆ solMap C Q A p₀ := fun x hx ↦ by
      have h0 := hbound p₀ (Metric.mem_closedBall_self hζ.le) x hx
      rw [htop, ENNReal.inv_top, zero_mul, nonpos_iff_eq_zero] at h0
      exact (Metric.mem_iff_infEDist_zero_of_closed
        (isClosed_solMap (hC p₀).2.1 (hQ p₀).2.1)).mpr h0
    have hwith : ∀ ℓ : ℝ, 0 < ℓ → IsCalmMultiAtWith (solMap C Q A) p₀ x₀ ℓ := fun ℓ hℓ ↦
      ⟨hsol, hℓ, 1, zero_lt_one, η, hη, fun p _ x hx ↦
        Metric.self_subset_cthickening _ (hsub hx.2)⟩
    refine ⟨⟨1, hwith 1 zero_lt_one⟩, ?_⟩
    rw [htop, ENNReal.div_top]
    exact exactCalmMultiBound_le_of_forall_gt fun γ hγ ↦ hwith γ (ENNReal.ofReal_pos.mp hγ)
  · have hτ_pos : 0 < (drcModulus C Q A p₀ x₀ δ).toReal := ENNReal.toReal_pos hτ.ne' htop
    obtain ⟨η, hη, ζ, hζ, _, hbound⟩ :=
      solMap_infDist_errorBound_real_inv hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
    rcases hC_calm with ⟨γC, hC_with⟩
    rcases hQ_calm with ⟨γQ, hQ_with⟩
    rcases hA_lip with ⟨ℓA, hA_with⟩
    refine ⟨⟨(γC + ℓA + γQ) / (drcModulus C Q A p₀ x₀ δ).toReal,
        solMap_isCalmMultiAtWith_of_bounds hsol hτ_pos hη hζ hbound
          hC_with hQ_with hA_with⟩, ?_⟩
    have hC_nt : exactCalmMultiBound C p₀ x₀ ≠ ⊤ :=
      isCalmMultiAt_iff_exactCalmMultiBound_ne_top.mp ⟨γC, hC_with⟩
    have hQ_nt : exactCalmMultiBound Q p₀ (A p₀ x₀) ≠ ⊤ :=
      isCalmMultiAt_iff_exactCalmMultiBound_ne_top.mp ⟨γQ, hQ_with⟩
    have hA_nt : exactJointLipBound (fun p x ↦ A p x) p₀ x₀ ≠ ⊤ :=
      isJointLipAround_iff_exactJointLipBound_ne_top.mp ⟨ℓA, hA_with⟩
    refine exactCalmMultiBound_le_of_forall_gt fun γ hγ ↦ ?_
    obtain ⟨a', b', c', ha', hb', hc', hlt⟩ :=
      exists_gt_add_three_div_lt hC_nt hA_nt hQ_nt hτ htop hγ
    exact (solMap_isCalmMultiAtWith_of_bounds hsol hτ_pos hη hζ hbound
      (isCalmMultiAtWith_of_exactCalmMultiBound_lt ha')
      (isCalmMultiAtWith_of_exactCalmMultiBound_lt hc')
      (isJointLipAroundWith_of_exactJointLipBound_lt hb')).mono hlt.le

/-- Existential dual-regularity formulation of calmness of `solMap C Q A` at `(p₀, x₀)`. -/
theorem solMap_isCalmMultiAt_of_isDualRegularAt [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hC_lsc : IsLscMultiAt C p₀ x₀) (hC_calm : IsCalmMultiAt C p₀ x₀)
    (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀)) (hQ_calm : IsCalmMultiAt Q p₀ (A p₀ x₀))
    (hA_lip : IsJointLipAround (fun p x ↦ A p x) p₀ x₀)
    (hdrc : IsDualRegularAt C Q A p₀ x₀) :
    IsCalmMultiAt (solMap C Q A) p₀ x₀ ∧
      ∃ δ > 0, 0 < drcModulus C Q A p₀ x₀ δ ∧
        exactCalmMultiBound (solMap C Q A) p₀ x₀ ≤
          (exactCalmMultiBound C p₀ x₀ + exactJointLipBound (fun p x ↦ A p x) p₀ x₀ +
            exactCalmMultiBound Q p₀ (A p₀ x₀)) / drcModulus C Q A p₀ x₀ δ := by
  rcases hdrc with ⟨δ, hsol, hδ, hτ⟩
  have hres := solMap_isCalmMultiAt_of_drc hC hQ hsol hC_lsc hC_calm hQ_lsc hQ_calm hA_lip hδ hτ
  exact ⟨hres.1, δ, hδ, hτ, hres.2⟩

/-- Isolated calmness of `solMap C Q A` at `(p₀, x₀)` when either `C` has isolated calmness at
`(p₀, x₀)`, or `Q` has isolated calmness at `(p₀, A p₀ x₀)` and `A p₀` is injective. -/
theorem solMap_isIsolatedCalmAt_of_drc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_lsc : IsLscMultiAt C p₀ x₀) (hC_calm : IsCalmMultiAt C p₀ x₀)
    (hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀)) (hQ_calm : IsCalmMultiAt Q p₀ (A p₀ x₀))
    (hA_lip : IsJointLipAround (fun p x ↦ A p x) p₀ x₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ)
    (hv : IsIsolatedCalmAt C p₀ x₀ ∨
      (IsIsolatedCalmAt Q p₀ (A p₀ x₀) ∧ Function.Injective (A p₀))) :
    IsIsolatedCalmAt (solMap C Q A) p₀ x₀ := by
  have hcalm :=
    (solMap_isCalmMultiAt_of_drc hC hQ hsol hC_lsc hC_calm hQ_lsc hQ_calm hA_lip hδ hτ).1
  refine isIsolatedCalmAt_iff.mpr ⟨hcalm, ?_⟩
  have hx₀_sol : x₀ ∈ solMap C Q A p₀ := SetValuedMap.mem_graph_iff.mp hsol
  rcases hv with ⟨_, η₀, hη₀, hC_iso⟩ | ⟨⟨_, ηQ, hηQ, hQ_iso⟩, hA_inj⟩
  · refine ⟨η₀, hη₀, Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr ⟨hx₀_sol, Metric.mem_closedBall_self hη₀.le⟩)⟩
    intro v ⟨hv_sol, hv_ball⟩
    rw [mem_solMap_iff] at hv_sol
    have hvC : v ∈ C p₀ ∩ Metric.closedBall x₀ η₀ := ⟨hv_sol.1, hv_ball⟩
    rwa [hC_iso] at hvC
  · refine ⟨ηQ / (‖A p₀‖ + 1), by positivity, Set.Subset.antisymm ?_
      (Set.singleton_subset_iff.mpr ⟨hx₀_sol, Metric.mem_closedBall_self (by positivity)⟩)⟩
    intro v ⟨hv_sol, hv_ball⟩
    rw [mem_solMap_iff] at hv_sol
    have hnorm_pos : 0 < ‖A p₀‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
    have hdist : dist (A p₀ v) (A p₀ x₀) ≤ ηQ := by
      rw [dist_eq_norm, ← map_sub]
      calc ‖A p₀ (v - x₀)‖
          ≤ ‖A p₀‖ * ‖v - x₀‖ := (A p₀).le_opNorm (v - x₀)
        _ ≤ ‖A p₀‖ * (ηQ / (‖A p₀‖ + 1)) := by
            gcongr; simpa [Metric.mem_closedBall, dist_eq_norm] using hv_ball
        _ ≤ (‖A p₀‖ + 1) * (ηQ / (‖A p₀‖ + 1)) := by gcongr; linarith [norm_nonneg (A p₀)]
        _ = ηQ := mul_div_cancel₀ _ hnorm_pos.ne'
    have hAv : A p₀ v ∈ Q p₀ ∩ Metric.closedBall (A p₀ x₀) ηQ :=
      ⟨hv_sol.2, Metric.mem_closedBall.mpr hdist⟩
    rw [hQ_iso, Set.mem_singleton_iff] at hAv
    exact Set.mem_singleton_iff.mpr (hA_inj hAv)

end CalmnessSection

/-! ### Aubin property, linear convergence, Example 3.4, and Hausdorff-Lipschitzness -/

section AubinSection

variable {P X Y : Type*} [MetricSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private lemma solMap_hasAubinAroundWith_of_bounds
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    {η ζ τ : ℝ} (hτ : 0 < τ) (hη : 0 < η) (hζ : 0 < ζ)
    (hne : ∀ p ∈ Metric.closedBall p₀ ζ, (solMap C Q A p ∩ Metric.closedBall x₀ η).Nonempty)
    (hbound : ∀ p ∈ Metric.closedBall p₀ ζ, ∀ x ∈ Metric.closedBall x₀ η,
      Metric.infDist x (solMap C Q A p) ≤ τ⁻¹ * meritFun C Q A p x)
    {ℓC ℓA ℓQ : ℝ} (hC_with : HasAubinAroundWith C p₀ x₀ ℓC)
    (hQ_with : HasAubinAroundWith Q p₀ (A p₀ x₀) ℓQ)
    (hA_with : IsJointLipAroundWith (fun p x ↦ A p x) p₀ x₀ ℓA) :
    HasAubinAroundWith (solMap C Q A) p₀ x₀ ((ℓC + ℓA + ℓQ) / τ) := by
  rcases hC_with with ⟨_, hℓC, δC, hδC, ηC, hηC, hC_aub⟩
  rcases hQ_with with ⟨_, hℓQ, δQ, hδQ, ηQ, hηQ, hQ_aub⟩
  rcases hA_with with ⟨hℓA, δA, hδA, hA_lip⟩
  have hL_pos : 0 < (ℓC + ℓA + ℓQ) / τ := div_pos (by linarith) hτ
  set ηS : ℝ := min η (min ηC (min δA (ηQ / (2 * ℓA))))
  set δS : ℝ := min ζ (min δC (min δQ (min δA (ηQ / (2 * ℓA)))))
  have hηS_pos : 0 < ηS :=
    lt_min hη (lt_min hηC (lt_min hδA (div_pos hηQ (by positivity))))
  have hδS_pos : 0 < δS :=
    lt_min hζ (lt_min hδC (lt_min hδQ (lt_min hδA (div_pos hηQ (by positivity)))))
  refine ⟨hsol, hL_pos, δS, hδS_pos, ηS, hηS_pos, fun p₁ hp₁ p₂ hp₂ x hx ↦ ?_⟩
  have hx_sol := mem_solMap_iff.mp hx.1
  have hp₁ζ : p₁ ∈ Metric.closedBall p₀ ζ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hp₁
  have hp₂ζ : p₂ ∈ Metric.closedBall p₀ ζ :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hp₂
  have hp₁δC : p₁ ∈ Metric.closedBall p₀ δC :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hp₁
  have hp₂δC : p₂ ∈ Metric.closedBall p₀ δC :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hp₂
  have hp₁δQ : p₁ ∈ Metric.closedBall p₀ δQ := Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hp₁
  have hp₂δQ : p₂ ∈ Metric.closedBall p₀ δQ := Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hp₂
  have hp₁δA : p₁ ∈ Metric.closedBall p₀ δA := Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))) hp₁
  have hp₂δA : p₂ ∈ Metric.closedBall p₀ δA := Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))) hp₂
  have hp₁ηQ : dist p₁ p₀ ≤ ηQ / (2 * ℓA) := (Metric.mem_closedBall.mp hp₁).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))))
  have hxη : x ∈ Metric.closedBall x₀ η :=
    Metric.closedBall_subset_closedBall (min_le_left _ _) hx.2
  have hxηC : x ∈ Metric.closedBall x₀ ηC :=
    Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_left _ _)) hx.2
  have hxδA : x ∈ Metric.closedBall x₀ δA := Metric.closedBall_subset_closedBall
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hx.2
  have hxηQ : dist x x₀ ≤ ηQ / (2 * ℓA) := (Metric.mem_closedBall.mp hx.2).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hdC : Metric.infDist x (C p₂) ≤ ℓC * dist p₁ p₂ :=
    (TauCeti.mem_cthickening_iff_infDist_le (hC p₂).1 (mul_nonneg hℓC.le dist_nonneg)).mp
      (hC_aub p₁ hp₁δC p₂ hp₂δC ⟨hx_sol.1, hxηC⟩)
  have hdA₁₂ : dist (A p₁ x) (A p₂ x) ≤ ℓA * dist p₁ p₂ := by
    simpa [dist_self, add_zero] using hA_lip p₁ hp₁δA p₂ hp₂δA x hxδA x hxδA
  have hA_p1_p0 : dist (A p₁ x) (A p₀ x₀) ≤ ηQ := by
    calc dist (A p₁ x) (A p₀ x₀)
        ≤ ℓA * (dist p₁ p₀ + dist x x₀) :=
          hA_lip p₁ hp₁δA p₀ (Metric.mem_closedBall_self hδA.le) x hxδA x₀
            (Metric.mem_closedBall_self hδA.le)
      _ ≤ ℓA * (ηQ / (2 * ℓA) + ηQ / (2 * ℓA)) := by gcongr
      _ = ηQ := by field_simp [hℓA.ne']; ring
  have hdQ₁₂ : Metric.infDist (A p₁ x) (Q p₂) ≤ ℓQ * dist p₁ p₂ :=
    (TauCeti.mem_cthickening_iff_infDist_le (hQ p₂).1 (mul_nonneg hℓQ.le dist_nonneg)).mp
      (hQ_aub p₁ hp₁δQ p₂ hp₂δQ ⟨hx_sol.2, Metric.mem_closedBall.mpr hA_p1_p0⟩)
  have hdQ₂ : Metric.infDist (A p₂ x) (Q p₂) ≤ (ℓA + ℓQ) * dist p₁ p₂ := by
    have htri := Metric.infDist_le_infDist_add_dist (x := A p₂ x) (y := A p₁ x) (s := Q p₂)
    rw [dist_comm (A p₂ x) (A p₁ x)] at htri
    linarith
  have hmerit : meritFun C Q A p₂ x ≤ (ℓC + ℓA + ℓQ) * dist p₁ p₂ := by
    rw [meritFun_def]; linarith
  have hinf : Metric.infDist x (solMap C Q A p₂) ≤ ((ℓC + ℓA + ℓQ) / τ) * dist p₁ p₂ := by
    calc Metric.infDist x (solMap C Q A p₂)
        ≤ τ⁻¹ * meritFun C Q A p₂ x := hbound p₂ hp₂ζ x hxη
      _ ≤ τ⁻¹ * ((ℓC + ℓA + ℓQ) * dist p₁ p₂) :=
          mul_le_mul_of_nonneg_left hmerit (inv_nonneg.mpr hτ.le)
      _ = ((ℓC + ℓA + ℓQ) / τ) * dist p₁ p₂ := by ring
  exact (TauCeti.mem_cthickening_iff_infDist_le ((hne p₂ hp₂ζ).mono Set.inter_subset_left)
    (mul_nonneg hL_pos.le dist_nonneg)).mpr hinf

/-- Under standing convexity, closedness, and nonemptiness assumptions, the Aubin property of `C`
and `Q`, joint local Lipschitzness of `A`, and positive dual regularity modulus imply the Aubin
property of `solMap C Q A` around `(p₀, x₀)` together with the quantitative exact bound. -/
theorem solMap_hasAubinAround_of_drc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_aub : HasAubinAround C p₀ x₀) (hQ_aub : HasAubinAround Q p₀ (A p₀ x₀))
    (hA_lip : IsJointLipAround (fun p x ↦ A p x) p₀ x₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ) :
    HasAubinAround (solMap C Q A) p₀ x₀ ∧
      exactAubinBound (solMap C Q A) p₀ x₀ ≤
        (exactAubinBound C p₀ x₀ + exactJointLipBound (fun p x ↦ A p x) p₀ x₀ +
          exactAubinBound Q p₀ (A p₀ x₀)) / drcModulus C Q A p₀ x₀ δ := by
  have hC_lsc : IsLscMultiAt C p₀ x₀ := hC_aub.isLipLscAt.isLscMultiAt
  have hQ_lsc : IsLscMultiAt Q p₀ (A p₀ x₀) := hQ_aub.isLipLscAt.isLscMultiAt
  have hA_cont : ContinuousAt (fun p ↦ A p x₀) p₀ := hA_lip.continuousAt_left
  by_cases htop : drcModulus C Q A p₀ x₀ δ = ⊤
  · obtain ⟨η, hη, ζ, hζ, _, hbound⟩ :=
      solMap_errorBound_of_drc hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
    have hsub : ∀ p ∈ Metric.closedBall p₀ ζ, Metric.closedBall x₀ η ⊆ solMap C Q A p :=
      fun p hp x hx ↦ by
        have h0 := hbound p hp x hx
        rw [htop, ENNReal.inv_top, zero_mul, nonpos_iff_eq_zero] at h0
        exact (Metric.mem_iff_infEDist_zero_of_closed
          (isClosed_solMap (hC p).2.1 (hQ p).2.1)).mpr h0
    have hwith : ∀ ℓ : ℝ, 0 < ℓ → HasAubinAroundWith (solMap C Q A) p₀ x₀ ℓ := fun ℓ hℓ ↦
      ⟨hsol, hℓ, ζ, hζ, η, hη, fun _ _ p₂ hp₂ x hx ↦
        Metric.self_subset_cthickening _ (hsub p₂ hp₂ hx.2)⟩
    refine ⟨⟨1, hwith 1 zero_lt_one⟩, ?_⟩
    rw [htop, ENNReal.div_top]
    exact exactAubinBound_le_of_forall_gt fun γ hγ ↦ hwith γ (ENNReal.ofReal_pos.mp hγ)
  · have hτ_pos : 0 < (drcModulus C Q A p₀ x₀ δ).toReal := ENNReal.toReal_pos hτ.ne' htop
    obtain ⟨η, hη, ζ, hζ, hne, hbound⟩ :=
      solMap_infDist_errorBound_real_inv hC hQ hsol hC_lsc hQ_lsc hA_cont hδ hτ
    rcases hC_aub with ⟨ℓC, hC_with⟩
    rcases hQ_aub with ⟨ℓQ, hQ_with⟩
    rcases hA_lip with ⟨ℓA, hA_with⟩
    refine ⟨⟨(ℓC + ℓA + ℓQ) / (drcModulus C Q A p₀ x₀ δ).toReal,
        solMap_hasAubinAroundWith_of_bounds hC hQ hsol hτ_pos hη hζ hne hbound
          hC_with hQ_with hA_with⟩, ?_⟩
    have hC_nt : exactAubinBound C p₀ x₀ ≠ ⊤ :=
      hasAubinAround_iff_exactAubinBound_ne_top.mp ⟨ℓC, hC_with⟩
    have hQ_nt : exactAubinBound Q p₀ (A p₀ x₀) ≠ ⊤ :=
      hasAubinAround_iff_exactAubinBound_ne_top.mp ⟨ℓQ, hQ_with⟩
    have hA_nt : exactJointLipBound (fun p x ↦ A p x) p₀ x₀ ≠ ⊤ :=
      isJointLipAround_iff_exactJointLipBound_ne_top.mp ⟨ℓA, hA_with⟩
    refine exactAubinBound_le_of_forall_gt fun γ hγ ↦ ?_
    obtain ⟨a', b', c', ha', hb', hc', hlt⟩ :=
      exists_gt_add_three_div_lt hC_nt hA_nt hQ_nt hτ htop hγ
    exact (solMap_hasAubinAroundWith_of_bounds hC hQ hsol hτ_pos hη hζ hne hbound
      (hasAubinAroundWith_of_exactAubinBound_lt ha')
      (hasAubinAroundWith_of_exactAubinBound_lt hc')
      (isJointLipAroundWith_of_exactJointLipBound_lt hb')).mono hlt.le

/-- Existential dual-regularity formulation of the Aubin property of `solMap C Q A` around
`(p₀, x₀)`. -/
theorem solMap_hasAubinAround_of_isDualRegularAt [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hC_aub : HasAubinAround C p₀ x₀) (hQ_aub : HasAubinAround Q p₀ (A p₀ x₀))
    (hA_lip : IsJointLipAround (fun p x ↦ A p x) p₀ x₀)
    (hdrc : IsDualRegularAt C Q A p₀ x₀) :
    HasAubinAround (solMap C Q A) p₀ x₀ ∧
      ∃ δ > 0, 0 < drcModulus C Q A p₀ x₀ δ ∧
        exactAubinBound (solMap C Q A) p₀ x₀ ≤
          (exactAubinBound C p₀ x₀ + exactJointLipBound (fun p x ↦ A p x) p₀ x₀ +
            exactAubinBound Q p₀ (A p₀ x₀)) / drcModulus C Q A p₀ x₀ δ := by
  rcases hdrc with ⟨δ, hsol, hδ, hτ⟩
  have hres := solMap_hasAubinAround_of_drc hC hQ hsol hC_aub hQ_aub hA_lip hδ hτ
  exact ⟨hres.1, δ, hδ, hτ, hres.2⟩

/-- Under convexity of `C p₀` and `Q p₀`, isolated calmness of `solMap C Q A` at `(p₀, x₀)` forces
the reference fiber `solMap C Q A p₀` to be the singleton `{x₀}`. -/
theorem solMap_eq_singleton_of_isIsolatedCalm
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC_conv : Convex ℝ (C p₀)) (hQ_conv : Convex ℝ (Q p₀))
    (hiso : IsIsolatedCalmAt (solMap C Q A) p₀ x₀) :
    solMap C Q A p₀ = {x₀} := by
  rcases hiso with ⟨hcalm, η₀, hη₀, heq⟩
  have hconv : Convex ℝ (solMap C Q A p₀) := convex_solMap hC_conv hQ_conv
  have hx₀ : x₀ ∈ solMap C Q A p₀ := SetValuedMap.mem_graph_iff.mp hcalm.mem_graph
  refine Set.Subset.antisymm (fun y hy ↦ ?_) (Set.singleton_subset_iff.mpr hx₀)
  by_contra hne
  have hnorm_pos : 0 < ‖y - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  set t : ℝ := min 1 (η₀ / ‖y - x₀‖)
  have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hη₀ hnorm_pos)
  let z : X := (1 - t) • x₀ + t • y
  have hz_sol : z ∈ solMap C Q A p₀ :=
    hconv hx₀ hy (sub_nonneg.mpr (min_le_left _ _)) ht_pos.le (by ring)
  have hz_diff : z - x₀ = t • (y - x₀) := by dsimp only [z]; module
  have hz_ball : z ∈ Metric.closedBall x₀ η₀ := by
    rw [Metric.mem_closedBall, dist_eq_norm, hz_diff, norm_smul, Real.norm_of_nonneg ht_pos.le]
    calc t * ‖y - x₀‖
        ≤ (η₀ / ‖y - x₀‖) * ‖y - x₀‖ := mul_le_mul_of_nonneg_right (min_le_right _ _)
            (norm_nonneg _)
      _ = η₀ := div_mul_cancel₀ η₀ hnorm_pos.ne'
  have hz_sing : z ∈ ({x₀} : Set X) := heq ▸ ⟨hz_sol, hz_ball⟩
  rw [Set.mem_singleton_iff, ← sub_eq_zero, hz_diff, smul_eq_zero] at hz_sing
  exact hne (sub_eq_zero.mp (hz_sing.resolve_left ht_pos.ne'))

/-- Linear convergence of all localized solution sequences `xseq n ∈ solMap (pseq n) ∩ B[x₀; η]`
when `solMap C Q A` satisfies both the Aubin property and isolated calmness at `(p₀, x₀)`. -/
theorem solMap_linear_convergence_of_aubin [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X} {δ : ℝ}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_aub : HasAubinAround C p₀ x₀) (hQ_aub : HasAubinAround Q p₀ (A p₀ x₀))
    (hA_lip : IsJointLipAround (fun p x ↦ A p x) p₀ x₀)
    (hδ : 0 < δ) (hτ : 0 < drcModulus C Q A p₀ x₀ δ)
    (hv : IsIsolatedCalmAt C p₀ x₀ ∨
      (IsIsolatedCalmAt Q p₀ (A p₀ x₀) ∧ Function.Injective (A p₀))) :
    ∃ η > 0, ∀ {pseq : ℕ → P} {xseq : ℕ → X},
      Tendsto pseq atTop (𝓝 p₀) →
      (∀ n, xseq n ∈ solMap C Q A (pseq n) ∩ Metric.closedBall x₀ η) →
      Tendsto xseq atTop (𝓝 x₀) ∧
        ∀ ℓ : ℝ, (exactAubinBound C p₀ x₀ + exactJointLipBound (fun p x ↦ A p x) p₀ x₀ +
            exactAubinBound Q p₀ (A p₀ x₀)) / drcModulus C Q A p₀ x₀ δ < ENNReal.ofReal ℓ →
          ∀ᶠ n in atTop, dist (xseq n) x₀ ≤ ℓ * dist (pseq n) p₀ := by
  have haub := solMap_hasAubinAround_of_drc hC hQ hsol hC_aub hQ_aub hA_lip hδ hτ
  have hiso : IsIsolatedCalmAt (solMap C Q A) p₀ x₀ :=
    solMap_isIsolatedCalmAt_of_drc hC hQ hsol
      hC_aub.isLipLscAt.isLscMultiAt hC_aub.isCalmMultiAt
      hQ_aub.isLipLscAt.isLscMultiAt hQ_aub.isCalmMultiAt
      hA_lip hδ hτ hv
  have hsing : solMap C Q A p₀ = {x₀} :=
    solMap_eq_singleton_of_isIsolatedCalm (hC p₀).2.2 (hQ p₀).2.2 hiso
  rcases haub.1 with ⟨ℓ₀, _, hℓ₀, δ₀, hδ₀, η, hη, haub₀⟩
  refine ⟨η, hη, fun {pseq xseq} hp hx ↦ ?_⟩
  have hx_tend : Tendsto xseq atTop (𝓝 x₀) := by
    have hev_dist : ∀ᶠ n in atTop, dist (xseq n) x₀ ≤ ℓ₀ * dist (pseq n) p₀ := by
      filter_upwards [hp (Metric.closedBall_mem_nhds p₀ hδ₀)] with n hn
      have hct := haub₀ (pseq n) hn p₀ (Metric.mem_closedBall_self hδ₀.le) (hx n)
      rwa [hsing, Metric.cthickening_singleton _ (mul_nonneg hℓ₀.le dist_nonneg),
        Metric.mem_closedBall] at hct
    have h0 : Tendsto (fun n ↦ ℓ₀ * dist (pseq n) p₀) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hp)
    exact tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ ↦ dist_nonneg) hev_dist)
  refine ⟨hx_tend, fun ℓ hℓ ↦ ?_⟩
  rcases hasAubinAroundWith_of_exactAubinBound_lt (haub.2.trans_lt hℓ) with
    ⟨_, hℓ_pos, δ_ℓ, hδ_ℓ, η_ℓ, hη_ℓ, haub_ℓ⟩
  filter_upwards [hp (Metric.closedBall_mem_nhds p₀ hδ_ℓ),
    hx_tend (Metric.closedBall_mem_nhds x₀ hη_ℓ)] with n hpn hxn
  have hct := haub_ℓ (pseq n) hpn p₀ (Metric.mem_closedBall_self hδ_ℓ.le) ⟨(hx n).1, hxn⟩
  rwa [hsing, Metric.cthickening_singleton _ (mul_nonneg hℓ_pos.le dist_nonneg),
    Metric.mem_closedBall] at hct

/-- One-dimensional example showing that the Aubin property of `solMap C Q A` (as well as of `C`,
`Q`, and joint Lipschitzness of `A`) can hold even when `tauAQ` and `drcModulus` vanish identically
for every radius `δ > 0`. -/
theorem ex34_aubin_without_drc :
    let C : ℝ → Set ℝ := fun p ↦ Set.Ici (-|p|)
    let Q : ℝ → Set ℝ := fun p ↦ Set.Ici (|p| * p ^ 2)
    let A : ℝ → ℝ →L[ℝ] ℝ := fun p ↦ (p ^ 2) • ContinuousLinearMap.id ℝ ℝ
    (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
    (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
    ((0 : ℝ), (0 : ℝ)) ∈ SetValuedMap.graph (solMap C Q A) ∧
    (∀ p, solMap C Q A p = Set.Ici |p|) ∧
    HasAubinAround C 0 0 ∧
    HasAubinAround Q 0 (A 0 0) ∧
    IsJointLipAround (fun p x ↦ A p x) 0 0 ∧
    HasAubinAround (solMap C Q A) 0 0 ∧
    (∀ δ > 0, tauAQ C Q A 0 0 δ = 0 ∧ drcModulus C Q A 0 0 δ = 0) := by
  intro C Q A
  have hsol_eq : ∀ p, solMap C Q A p = Set.Ici |p| := fun p ↦ by
    ext x
    simp only [mem_solMap_iff, C, Q, A, Set.mem_Ici, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul]
    rcases eq_or_ne p 0 with rfl | hp
    · simp
    · have hp2 : 0 < p ^ 2 := sq_pos_of_ne_zero hp
      exact ⟨fun ⟨_, hQx⟩ ↦ le_of_mul_le_mul_left (by nlinarith) hp2,
        fun hpx ↦ ⟨by linarith [abs_nonneg p], by
          rw [mul_comm |p| (p ^ 2)]; exact mul_le_mul_of_nonneg_left hpx hp2.le⟩⟩
  refine ⟨fun p ↦ ⟨⟨-|p|, le_rfl⟩, isClosed_Ici, convex_Ici _⟩,
    fun p ↦ ⟨⟨|p| * p ^ 2, le_rfl⟩, isClosed_Ici, convex_Ici _⟩,
    by simp [C, Q, A], hsol_eq, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, by simp [C], zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun p₁ _ p₂ _ x hx ↦ ?_⟩
    rw [show C p₂ = Set.Ici (-|p₂|) from rfl,
      cthickening_Ici_of_nonneg (mul_nonneg zero_le_one dist_nonneg), Set.mem_Ici]
    have hxC : -|p₁| ≤ x := hx.1
    have hdiff : |p₁| - |p₂| ≤ dist p₁ p₂ := by
      rw [Real.dist_eq]; exact (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub p₁ p₂)
    linarith
  · refine ⟨3, by simp [Q, A], by norm_num, 1, zero_lt_one, 1, zero_lt_one,
      fun p₁ hp₁ p₂ hp₂ y hy ↦ ?_⟩
    rw [show Q p₂ = Set.Ici (|p₂| * p₂ ^ 2) from rfl,
      cthickening_Ici_of_nonneg (mul_nonneg (by norm_num) dist_nonneg), Set.mem_Ici]
    have hp₁1 : |p₁| ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp₁
    have hp₂1 : |p₂| ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp₂
    have hyQ : |p₁| * p₁ ^ 2 ≤ y := hy.1
    have hpow : ∀ r : ℝ, |r| * r ^ 2 = |r| ^ 3 := fun r ↦ by rw [← sq_abs r]; ring
    have hfac : |p₂| * p₂ ^ 2 - |p₁| * p₁ ^ 2 =
        (|p₂| - |p₁|) * (|p₂| ^ 2 + |p₂| * |p₁| + |p₁| ^ 2) := by
      rw [hpow p₁, hpow p₂]; ring
    have hpoly_nn : 0 ≤ |p₂| ^ 2 + |p₂| * |p₁| + |p₁| ^ 2 := by positivity
    have hpoly_le : |p₂| ^ 2 + |p₂| * |p₁| + |p₁| ^ 2 ≤ 3 :=
      by nlinarith [abs_nonneg p₁, abs_nonneg p₂]
    have hcube : |p₂| * p₂ ^ 2 - |p₁| * p₁ ^ 2 ≤ 3 * dist p₁ p₂ := by
      calc |p₂| * p₂ ^ 2 - |p₁| * p₁ ^ 2
          ≤ |(|p₂| - |p₁|)| * (|p₂| ^ 2 + |p₂| * |p₁| + |p₁| ^ 2) := by
            rw [hfac]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hpoly_nn
        _ ≤ dist p₁ p₂ * 3 := by
            rw [Real.dist_eq, abs_sub_comm p₁ p₂]
            exact mul_le_mul (abs_abs_sub_abs_le_abs_sub p₂ p₁) hpoly_le hpoly_nn
              (abs_nonneg (p₂ - p₁))
        _ = 3 * dist p₁ p₂ := mul_comm _ _
    linarith
  · refine ⟨2, by norm_num, 1, zero_lt_one, fun p₁ hp₁ p₂ hp₂ x₁ hx₁ x₂ _ ↦ ?_⟩
    have hp₁1 : |p₁| ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp₁
    have hp₂1 : |p₂| ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hp₂
    have hx₁1 : |x₁| ≤ 1 := by
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hx₁
    have hsplit : p₁ ^ 2 * x₁ - p₂ ^ 2 * x₂ =
        (p₁ - p₂) * (p₁ + p₂) * x₁ + p₂ ^ 2 * (x₁ - x₂) := by ring
    have hp12 : |p₁ + p₂| ≤ 2 := (abs_add_le p₁ p₂).trans (by linarith)
    have hp2sq : |p₂ ^ 2| ≤ 1 := by rw [abs_pow]; nlinarith [abs_nonneg p₂]
    simp only [A, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.dist_eq]
    rw [hsplit]
    calc |(p₁ - p₂) * (p₁ + p₂) * x₁ + p₂ ^ 2 * (x₁ - x₂)|
        ≤ |(p₁ - p₂) * (p₁ + p₂) * x₁| + |p₂ ^ 2 * (x₁ - x₂)| := abs_add_le _ _
      _ = |p₁ - p₂| * |p₁ + p₂| * |x₁| + |p₂ ^ 2| * |x₁ - x₂| := by rw [abs_mul, abs_mul, abs_mul]
      _ ≤ |p₁ - p₂| * 2 * 1 + 1 * |x₁ - x₂| := by
          have h12 : |p₁ - p₂| * |p₁ + p₂| * |x₁| ≤ |p₁ - p₂| * 2 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hp12 (abs_nonneg _)) hx₁1 (abs_nonneg _)
              (by positivity)
          have h3 : |p₂ ^ 2| * |x₁ - x₂| ≤ 1 * |x₁ - x₂| :=
            mul_le_mul_of_nonneg_right hp2sq (abs_nonneg _)
          linarith
      _ ≤ 2 * (|p₁ - p₂| + |x₁ - x₂|) := by linarith [abs_nonneg (x₁ - x₂)]
  · refine ⟨1, by simp [hsol_eq], zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun p₁ _ p₂ _ x hx ↦ ?_⟩
    rw [hsol_eq p₂, cthickening_Ici_of_nonneg (mul_nonneg zero_le_one dist_nonneg), Set.mem_Ici]
    have hx_sol : |p₁| ≤ x := by simpa [hsol_eq p₁] using hx.1
    have hdiff : |p₂| - |p₁| ≤ dist p₁ p₂ := by
      rw [Real.dist_eq, abs_sub_comm p₁ p₂]
      exact (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub p₂ p₁)
    linarith
  · intro δ hδ
    have htauAQ0 : tauAQ C Q A 0 0 δ = 0 := by
      refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) bot_le
      rw [zero_add]
      set p : ℝ := min (δ / 2) (min 1 (ε : ℝ))
      have hp_pos : 0 < p := lt_min (half_pos hδ) (lt_min zero_lt_one (NNReal.coe_pos.mpr hε))
      have hp_le1 : p ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hp_le_eps : p ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
      have hp_ball : p ∈ Metric.ball (0 : ℝ) δ := by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hδ)
      have hAQ_eq : meritAQ Q A p 0 = |p| * p ^ 2 := by
        rw [meritAQ_def, show A p 0 = 0 by simp [A], show Q p = Set.Ici (|p| * p ^ 2) from rfl,
          infDist_Ici_real, sub_zero, max_eq_left (by positivity)]
      have hAQ_pos : 0 < meritAQ Q A p 0 := by rw [hAQ_eq, abs_of_pos hp_pos]; positivity
      have hyStar : (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) ∈
          VariationalAnalysis.dualNormalCone
            (Metric.cthickening (meritAQ Q A p 0) (Q p)) (A p 0) ∩ Metric.sphere 0 1 := by
        rw [hAQ_eq, show Q p = Set.Ici (|p| * p ^ 2) from rfl,
          cthickening_Ici_of_nonneg (by positivity), sub_self, show A p 0 = 0 by simp [A]]
        exact neg_id_mem_dualNormalCone_Ici_sphere 0
      have hC_eq : meritC C p 0 = 0 := by
        rw [meritC_def, Metric.infDist_zero_of_mem]
        simp only [C, Set.mem_Ici, Left.neg_nonpos_iff, abs_nonneg]
      have hzStar : (0 : StrongDual ℝ ℝ) ∈
          VariationalAnalysis.dualNormalCone
            (Metric.cthickening (meritC C p 0) (C p)) 0 ∩ Metric.closedBall 0 1 := by
        refine ⟨VariationalAnalysis.zero_mem_dualNormalCone_iff.mpr ?_,
          Metric.mem_closedBall_self zero_le_one⟩
        rw [hC_eq, show C p = Set.Ici (-|p|) from rfl, cthickening_Ici_of_nonneg le_rfl, sub_zero]
        simp [abs_nonneg p]
      refine (tauAQ_le_of_mem hp_ball (Metric.mem_ball_self hδ) hAQ_pos hyStar hzStar).trans ?_
      have hpre : ContinuousLinearMap.precomp ℝ (A p)
          (-ContinuousLinearMap.id ℝ ℝ : StrongDual ℝ ℝ) + 0 =
          (-p ^ 2) • ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext fun v ↦ by simp [A]
      rw [hpre, ← ofReal_norm, norm_smul, ContinuousLinearMap.norm_id, mul_one,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg (sq_nonneg p), ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by nlinarith)
    refine ⟨htauAQ0, ?_⟩
    rw [drcModulus_def, htauAQ0, min_eq_left zero_le]

/-- Counterexample showing that assuming the Aubin property, joint Lipschitzness, and dual
regularity at a single graph point `(p₀, x₀)`, together with local compactness of `C` and `Q` and
bijectivity of `A p`, is insufficient for local Hausdorff-Lipschitzness of `solMap C Q A` around
`p₀`. -/
theorem exists_counterexample_corollary_3_4_2 :
    ∃ (C : ℝ → Set ℝ) (Q : ℝ → Set ℝ) (A : ℝ → ℝ →L[ℝ] ℝ) (p₀ x₀ δ : ℝ),
      (∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p)) ∧
      (∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p)) ∧
      (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A) ∧
      HasAubinAround C p₀ x₀ ∧
      HasAubinAround Q p₀ (A p₀ x₀) ∧
      IsJointLipAround (fun p x ↦ A p x) p₀ x₀ ∧
      0 < δ ∧
      tauAQ C Q A p₀ x₀ δ = ⊤ ∧
      1 ≤ tauC C Q A p₀ x₀ δ ∧
      0 < drcModulus C Q A p₀ x₀ δ ∧
      IsLocallyCompactAround C p₀ ∧
      IsLocallyCompactAround Q p₀ ∧
      (∀ p, Function.Bijective (A p)) ∧
      ¬ ∃ ℓ > 0, ∃ r > 0,
        ∀ p₁ ∈ Metric.closedBall p₀ r, ∀ p₂ ∈ Metric.closedBall p₀ r,
          Metric.hausdorffDist (solMap C Q A p₁) (solMap C Q A p₂) ≤ ℓ * dist p₁ p₂ := by
  let C : ℝ → Set ℝ := fun _ ↦ Set.Icc 0 1
  let Q : ℝ → Set ℝ := fun p ↦ if p = 0 then Set.Icc (-1) 1 else Set.Icc (-1) (1 / 2)
  let A : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
  have htauAQ_top : tauAQ C Q A 0 0 (1 / 4) = ⊤ := by
    have hmemQ : ∀ p : ℝ, ∀ x ∈ Metric.ball (0 : ℝ) (1 / 4), A p x ∈ Q p := fun p x hx ↦ by
      have hx_abs : |x| < 1 / 4 := by
        simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
      rcases abs_lt.mp hx_abs with ⟨hx_lo, hx_hi⟩
      by_cases hp : p = 0 <;>
        simp only [Q, A, ContinuousLinearMap.id_apply, hp, ↓reduceIte, Set.mem_Icc] <;>
        exact ⟨by linarith, by linarith⟩
    rw [tauAQ_def, show {s : ℝ≥0∞ | ∃ p ∈ Metric.ball (0 : ℝ) (1 / 4),
        ∃ x ∈ Metric.ball (0 : ℝ) (1 / 4), 0 < meritAQ Q A p x ∧
        ∃ yStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (meritAQ Q A p x) (Q p)) (A p x) ∩ Metric.sphere 0 1,
        ∃ zStar ∈ VariationalAnalysis.dualNormalCone
          (Metric.cthickening (meritC C p x) (C p)) x ∩ Metric.closedBall 0 1,
        s = ‖ContinuousLinearMap.precomp ℝ (A p) yStar + zStar‖ₑ} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ ⟨p, _, x, hx, hAQ, _⟩ ↦ by
        rw [meritAQ_def, Metric.infDist_zero_of_mem (hmemQ p x hx)] at hAQ
        exact lt_irrefl 0 hAQ, sInf_empty]
  have htauC_ge : 1 ≤ tauC C Q A 0 0 (1 / 4) := by
    rw [le_tauC_iff]
    intro p _ x hx _ _ yStar hyStar zStar hzStar
    have hx_abs : |x| < 1 / 4 := by
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
    rcases abs_lt.mp hx_abs with ⟨hx_lo, hx_hi⟩
    have hx_int : A p x ∈ interior (Q p) := by
      by_cases hp : p = 0 <;>
        simp only [Q, A, ContinuousLinearMap.id_apply, hp, ↓reduceIte,
          interior_Icc, Set.mem_Ioo] <;>
        exact ⟨by linarith, by linarith⟩
    have hy0 : yStar = 0 := by
      have hy_sing := dualNormalCone_eq_singleton_zero_of_mem_interior hx_int
      have hy1 : yStar ∈ VariationalAnalysis.dualNormalCone (Q p) (A p x) := hyStar.1
      rwa [hy_sing, Set.mem_singleton_iff] at hy1
    have hz_norm : ‖zStar‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hzStar.2
    rw [hy0, map_zero, zero_add, ← ofReal_norm, hz_norm, ENNReal.ofReal_one]
  refine ⟨C, Q, A, 0, 0, 1 / 4, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, htauAQ_top, htauC_ge,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨⟨0, le_rfl, zero_le_one⟩, isClosed_Icc, convex_Icc 0 1⟩
  · intro p
    by_cases hp : p = 0 <;> simp only [Q, hp, ↓reduceIte]
    · exact ⟨⟨0, by norm_num, by norm_num⟩, isClosed_Icc, convex_Icc (-1) 1⟩
    · exact ⟨⟨0, by norm_num, by norm_num⟩, isClosed_Icc, convex_Icc (-1) (1 / 2)⟩
  · simp [C, Q, A]
  · refine ⟨1, by simp [C], zero_lt_one, 1, zero_lt_one, 1, zero_lt_one,
      fun p₁ _ p₂ _ x hx ↦ Metric.self_subset_cthickening _ hx.1⟩
  · refine ⟨1, by simp [Q, A], zero_lt_one, 1, zero_lt_one, 1 / 4, by norm_num,
      fun p₁ _ p₂ _ y hy ↦ ?_⟩
    have hy_abs : |y| ≤ 1 / 4 := by
      simpa [A, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hy.2
    rcases abs_le.mp hy_abs with ⟨hy_lo, hy_hi⟩
    refine Metric.self_subset_cthickening _ ?_
    by_cases hp₂ : p₂ = 0 <;> simp only [Q, hp₂, ↓reduceIte, Set.mem_Icc] <;>
      exact ⟨by linarith, by linarith⟩
  · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun p₁ _ p₂ _ x₁ _ x₂ _ ↦ ?_⟩
    simp only [A, ContinuousLinearMap.id_apply, one_mul]
    exact le_add_of_nonneg_left dist_nonneg
  · rw [drcModulus_def, htauAQ_top, min_top_left]
    exact lt_of_lt_of_le zero_lt_one htauC_ge
  · exact ⟨1, zero_lt_one, Set.Icc 0 1, isCompact_Icc, fun _ _ ↦ le_rfl⟩
  · refine ⟨1, zero_lt_one, Set.Icc (-1) 1, isCompact_Icc, fun p _ ↦ ?_⟩
    by_cases hp : p = 0 <;> simp only [Q, hp, ↓reduceIte]
    · exact le_rfl
    · exact Set.Icc_subset_Icc_right (by norm_num)
  · intro _; exact Function.bijective_id
  · rintro ⟨ℓ, hℓ, r, hr, hhaus⟩
    set p : ℝ := min (r / 2) (1 / (4 * ℓ))
    have hp_pos : 0 < p := lt_min (half_pos hr) (by positivity)
    have hp_ball : p ∈ Metric.closedBall (0 : ℝ) r := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos hp_pos]
      exact (min_le_left _ _).trans (half_lt_self hr).le
    have hsol0 : solMap C Q A 0 = Set.Icc 0 1 := by
      ext x
      simp only [mem_solMap_iff, C, Q, A, ContinuousLinearMap.id_apply, ↓reduceIte, Set.mem_Icc]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith, h.2⟩⟩
    have hsolp : solMap C Q A p = Set.Icc 0 (1 / 2) := by
      ext x
      simp only [mem_solMap_iff, C, Q, A, ContinuousLinearMap.id_apply, hp_pos.ne', ↓reduceIte,
        Set.mem_Icc]
      exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, by linarith⟩, by linarith, h.2⟩⟩
    have hinf_ge : 1 / 2 ≤ Metric.infDist (1 : ℝ) (solMap C Q A p) := by
      refine (Metric.le_infDist ⟨0, by rw [hsolp]; norm_num⟩).mpr fun y hy ↦ ?_
      rw [hsolp, Set.mem_Icc] at hy
      rw [Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hhaus_ge : 1 / 2 ≤ Metric.hausdorffDist (solMap C Q A 0) (solMap C Q A p) :=
      hinf_ge.trans (Metric.infDist_le_hausdorffDist_of_mem (by rw [hsol0]; norm_num)
        (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
          ⟨0, by rw [hsol0]; norm_num⟩ ⟨0, by rw [hsolp]; norm_num⟩
          (by rw [hsol0]; exact isCompact_Icc.isBounded)
          (by rw [hsolp]; exact isCompact_Icc.isBounded)))
    have hhaus_le := hhaus 0 (Metric.mem_closedBall_self hr.le) p hp_ball
    rw [dist_zero_left, Real.norm_eq_abs, abs_of_pos hp_pos] at hhaus_le
    have hℓp : ℓ * p ≤ 1 / 4 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) hℓ.le).trans_eq (by field_simp [hℓ.ne'])
    linarith

/-- Joint local Lipschitz continuity of `(p, x) ↦ A p x` around `(p₀, x₀)` implies local
Lipschitz continuity of `p ↦ A p` in operator norm around `p₀`. -/
theorem isMapLipAround_of_isJointLipAround_linear
    {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hA : IsJointLipAround (fun p x ↦ A p x) p₀ x₀) :
    IsMapLipAround A p₀ := by
  rcases hA with ⟨ℓ, hℓ, δ, hδ, hlip⟩
  refine ⟨2 * ℓ / δ, by positivity, δ, hδ, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  rw [dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · simp [hv]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let w : X := x₀ + (δ / ‖v‖) • v
    have hw_ball : w ∈ Metric.closedBall x₀ δ := by
      rw [Metric.mem_closedBall, dist_eq_norm, show w - x₀ = (δ / ‖v‖) • v by dsimp [w]; abel,
        norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hv_pos.le),
        div_mul_cancel₀ _ hv_pos.ne']
    have hx₀_ball : x₀ ∈ Metric.closedBall x₀ δ := Metric.mem_closedBall_self hδ.le
    have h1 : ‖A p₁ w - A p₂ w‖ ≤ ℓ * dist p₁ p₂ := by
      simpa [dist_eq_norm, dist_self, add_zero] using hlip p₁ hp₁ p₂ hp₂ w hw_ball w hw_ball
    have h2 : ‖A p₁ x₀ - A p₂ x₀‖ ≤ ℓ * dist p₁ p₂ := by
      simpa [dist_eq_norm, dist_self, add_zero] using hlip p₁ hp₁ p₂ hp₂ x₀ hx₀_ball x₀ hx₀_ball
    have hid : (A p₁ - A p₂) ((δ / ‖v‖) • v) = (A p₁ w - A p₂ w) - (A p₁ x₀ - A p₂ x₀) := by
      simp only [w, sub_apply, map_add, map_smul]; module
    have hscaled : (δ / ‖v‖) * ‖(A p₁ - A p₂) v‖ ≤ 2 * ℓ * dist p₁ p₂ := by
      calc (δ / ‖v‖) * ‖(A p₁ - A p₂) v‖
          = ‖(δ / ‖v‖) • (A p₁ - A p₂) v‖ := by
            rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hv_pos.le)]
        _ = ‖(A p₁ - A p₂) ((δ / ‖v‖) • v)‖ := by rw [map_smul]
        _ ≤ ‖A p₁ w - A p₂ w‖ + ‖A p₁ x₀ - A p₂ x₀‖ := by rw [hid]; exact norm_sub_le _ _
        _ ≤ ℓ * dist p₁ p₂ + ℓ * dist p₁ p₂ := add_le_add h1 h2
        _ = 2 * ℓ * dist p₁ p₂ := by ring
    calc ‖(A p₁ - A p₂) v‖
        = (‖v‖ / δ) * ((δ / ‖v‖) * ‖(A p₁ - A p₂) v‖) := by field_simp [hδ.ne', hv_pos.ne']
      _ ≤ (‖v‖ / δ) * (2 * ℓ * dist p₁ p₂) :=
          mul_le_mul_of_nonneg_left hscaled (div_nonneg hv_pos.le hδ.le)
      _ = 2 * ℓ / δ * dist p₁ p₂ * ‖v‖ := by ring

/-- Joint local Lipschitz continuity of `(p, x) ↦ A p x` around `(p₀, x₀)` implies operator-norm
continuity of `A` at `p₀`. -/
theorem continuousAt_of_isJointLipAround_linear
    {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hA : IsJointLipAround (fun p x ↦ A p x) p₀ x₀) :
    ContinuousAt A p₀ :=
  (isMapLipAround_of_isJointLipAround_linear hA).continuousAt

/-- Joint local Lipschitz continuity of `(p, x) ↦ A p x` around `(p₀, x₀)` propagates to joint
local Lipschitz continuity around `(p₀, x)` for every `x : X`. -/
theorem isJointLipAround_of_isJointLipAround_linear
    {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hA : IsJointLipAround (fun p x ↦ A p x) p₀ x₀) (x : X) :
    IsJointLipAround (fun p z ↦ A p z) p₀ x := by
  obtain ⟨L, hL, δ, hδ, hlip⟩ := isMapLipAround_of_isJointLipAround_linear hA
  set M : ℝ := max (L * (‖x‖ + δ)) (‖A p₀‖ + L * δ) + 1
  refine ⟨M, by positivity, δ, hδ, fun p₁ hp₁ p₂ hp₂ z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hA₁₂ : ‖A p₁ - A p₂‖ ≤ L * dist p₁ p₂ := by
    simpa [dist_eq_norm] using hlip p₁ hp₁ p₂ hp₂
  have hAp₂ : ‖A p₂‖ ≤ ‖A p₀‖ + L * δ := by
    have h20 : ‖A p₂ - A p₀‖ ≤ L * dist p₂ p₀ := by
      simpa [dist_eq_norm] using hlip p₂ hp₂ p₀ (Metric.mem_closedBall_self hδ.le)
    have hp₂δ : dist p₂ p₀ ≤ δ := Metric.mem_closedBall.mp hp₂
    calc ‖A p₂‖ ≤ ‖A p₀‖ + ‖A p₂ - A p₀‖ := norm_le_insert' (A p₂) (A p₀)
      _ ≤ ‖A p₀‖ + L * δ := by linarith [mul_le_mul_of_nonneg_left hp₂δ hL.le]
  have hz₁_norm : ‖z₁‖ ≤ ‖x‖ + δ := by
    have hz₁x : ‖z₁ - x‖ ≤ δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz₁
    linarith [norm_le_insert' z₁ x]
  have hsplit : A p₁ z₁ - A p₂ z₂ = (A p₁ - A p₂) z₁ + A p₂ (z₁ - z₂) := by
    simp only [sub_apply, map_sub]; abel
  have h1 : ‖(A p₁ - A p₂) z₁‖ ≤ M * dist p₁ p₂ := by
    have hle1 : ‖(A p₁ - A p₂) z₁‖ ≤ L * dist p₁ p₂ * (‖x‖ + δ) :=
      ((A p₁ - A p₂).le_opNorm z₁).trans
        (mul_le_mul hA₁₂ hz₁_norm (norm_nonneg _) (mul_nonneg hL.le dist_nonneg))
    calc ‖(A p₁ - A p₂) z₁‖ ≤ (L * (‖x‖ + δ)) * dist p₁ p₂ := by linarith
      _ ≤ M * dist p₁ p₂ := mul_le_mul_of_nonneg_right
          ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg
  have h2 : ‖A p₂ (z₁ - z₂)‖ ≤ M * dist z₁ z₂ := by
    calc ‖A p₂ (z₁ - z₂)‖ ≤ ‖A p₂‖ * ‖z₁ - z₂‖ := (A p₂).le_opNorm (z₁ - z₂)
      _ ≤ (‖A p₀‖ + L * δ) * dist z₁ z₂ := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right hAp₂ (norm_nonneg _)
      _ ≤ M * dist z₁ z₂ := mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) dist_nonneg
  rw [dist_eq_norm, hsplit, mul_add]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

private lemma solMap_compact_and_subseq [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hA_lip : IsJointLipAround (fun p x ↦ A p x) p₀ x₀)
    (hv : IsLocallyCompactAround C p₀ ∨
      (CompleteSpace Y ∧ IsLocallyCompactAround Q p₀ ∧
        ∃ r > 0, ∀ p ∈ Metric.closedBall p₀ r, Function.Bijective (A p))) :
    IsCompact (solMap C Q A p₀) ∧
      ∀ {pseq : ℕ → P} {yseq : ℕ → X},
        Tendsto pseq atTop (𝓝 p₀) → (∀ n, yseq n ∈ solMap C Q A (pseq n)) →
        ∃ a : X, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (yseq ∘ φ) atTop (𝓝 a) := by
  classical
  rcases hv with ⟨rC, hrC, KC, hKC_comp, hKC_sub⟩ |
    ⟨hY_comp, ⟨rQ, hrQ, KQ, hKQ_comp, hKQ_sub⟩, rBij, hrBij, hAbij⟩
  · have hcomp0 : IsCompact (solMap C Q A p₀) :=
      hKC_comp.of_isClosed_subset (isClosed_solMap (hC p₀).2.1 (hQ p₀).2.1)
        fun x hx ↦ hKC_sub p₀ (Metric.mem_closedBall_self hrC.le) hx.1
    refine ⟨hcomp0, fun {pseq yseq} hp hy ↦ ?_⟩
    have hev : ∀ᶠ n in atTop, yseq n ∈ KC := by
      filter_upwards [hp (Metric.closedBall_mem_nhds p₀ hrC)] with n hn
      exact hKC_sub (pseq n) hn (hy n).1
    obtain ⟨a, _, φ, hφ, hlim⟩ := hKC_comp.tendsto_subseq' hev.frequently
    exact ⟨a, φ, hφ, hlim⟩
  · have hp0_bij : Function.Bijective (A p₀) := hAbij p₀ (Metric.mem_closedBall_self hrBij.le)
    let E₀ : X ≃L[ℝ] Y := ContinuousLinearEquiv.ofBijective (A p₀)
      (LinearMap.ker_eq_bot.mpr hp0_bij.1) (LinearMap.range_eq_top.mpr hp0_bij.2)
    have hcomp0 : IsCompact (solMap C Q A p₀) := by
      refine (hKQ_comp.image E₀.symm.continuous).of_isClosed_subset
        (isClosed_solMap (hC p₀).2.1 (hQ p₀).2.1) fun x hx ↦ ?_
      exact ⟨A p₀ x, hKQ_sub p₀ (Metric.mem_closedBall_self hrQ.le) hx.2,
        ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ x⟩
    refine ⟨hcomp0, fun {pseq yseq} hp hy ↦ ?_⟩
    have hA_cont : ContinuousAt A p₀ := continuousAt_of_isJointLipAround_linear hA_lip
    let M : ℝ := ‖(E₀.symm : Y →L[ℝ] X)‖
    have hM_nn : 0 ≤ M := norm_nonneg _
    obtain ⟨B₀, hB₀⟩ := hKQ_comp.isBounded.subset_closedBall (0 : Y)
    set B : ℝ := max B₀ 0
    have hB_nn : 0 ≤ B := le_max_right _ _
    have hKQ_bdd : ∀ q ∈ KQ, ‖q‖ ≤ B := fun q hq ↦ by
      have hq0 : ‖q‖ ≤ B₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hB₀ hq
      exact hq0.trans (le_max_left _ _)
    have hnorm_tend : Tendsto (fun n ↦ ‖A (pseq n) - A p₀‖) atTop (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hA_cont.tendsto.comp hp)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (Eventually.and
      (hp (Metric.closedBall_mem_nhds p₀ hrQ))
      (hnorm_tend (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * (M + 1))))))
    have hyn_bdd : ∀ n ≥ N, ‖yseq n‖ ≤ 2 * M * B := fun n hn ↦ by
      have hAy_le : ‖A (pseq n) (yseq n)‖ ≤ B :=
        hKQ_bdd _ (hKQ_sub (pseq n) (hN n hn).1 (hy n).2)
      have hy_eq : yseq n = E₀.symm (A p₀ (yseq n)) :=
        (ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ (yseq n)).symm
      have hy_le_M : ‖yseq n‖ ≤ M * ‖A p₀ (yseq n)‖ :=
        (congrArg norm hy_eq).le.trans ((E₀.symm : Y →L[ℝ] X).le_opNorm _)
      have hAp0 : ‖A p₀ (yseq n)‖ ≤ B + ‖A (pseq n) - A p₀‖ * ‖yseq n‖ := by
        have hsplit : A p₀ (yseq n) = A (pseq n) (yseq n) - (A (pseq n) - A p₀) (yseq n) := by
          simp only [sub_apply]; abel
        calc ‖A p₀ (yseq n)‖
            ≤ ‖A (pseq n) (yseq n)‖ + ‖(A (pseq n) - A p₀) (yseq n)‖ := by
              rw [hsplit]; exact norm_sub_le _ _
          _ ≤ B + ‖A (pseq n) - A p₀‖ * ‖yseq n‖ :=
              add_le_add hAy_le ((A (pseq n) - A p₀).le_opNorm _)
      have hMop : M * ‖A (pseq n) - A p₀‖ ≤ 1 / 2 := by
        have hop_lt : ‖A (pseq n) - A p₀‖ < 1 / (2 * (M + 1)) := (hN n hn).2
        calc M * ‖A (pseq n) - A p₀‖
            ≤ M * (1 / (2 * (M + 1))) := mul_le_mul_of_nonneg_left hop_lt.le hM_nn
          _ ≤ (M + 1) * (1 / (2 * (M + 1))) := by gcongr; linarith
          _ = 1 / 2 := by field_simp [(by linarith : (0 : ℝ) < M + 1).ne']
      have hmul : ‖yseq n‖ ≤ M * B + (1 / 2) * ‖yseq n‖ := by
        calc ‖yseq n‖ ≤ M * (B + ‖A (pseq n) - A p₀‖ * ‖yseq n‖) :=
              hy_le_M.trans (mul_le_mul_of_nonneg_left hAp0 hM_nn)
          _ = M * B + (M * ‖A (pseq n) - A p₀‖) * ‖yseq n‖ := by ring
          _ ≤ M * B + (1 / 2) * ‖yseq n‖ := by gcongr
      linarith
    obtain ⟨q₀, _, ψ, hψ, hψ_lim⟩ := hKQ_comp.tendsto_subseq
      (fun k ↦ hKQ_sub (pseq (k + N)) (hN (k + N) (Nat.le_add_left _ _)).1 (hy (k + N)).2)
    let φ : ℕ → ℕ := fun k ↦ ψ k + N
    have hφ : StrictMono φ := fun a b hab ↦ Nat.add_lt_add_right (hψ hab) N
    have hφ_norm : Tendsto (fun k ↦ ‖A p₀ - A (pseq (φ k))‖) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ‖A (pseq (φ k)) - A p₀‖) atTop (𝓝 0) :=
        hnorm_tend.comp hφ.tendsto_atTop
      simpa only [norm_sub_rev] using h1
    have hdiff_tend : Tendsto (fun k ↦ ‖A p₀ (yseq (φ k)) - q₀‖) atTop (𝓝 0) := by
      have hq_norm : Tendsto (fun k ↦ ‖A (pseq (φ k)) (yseq (φ k)) - q₀‖) atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp hψ_lim
      have h_ub : Tendsto (fun k ↦ ‖A p₀ - A (pseq (φ k))‖ * (2 * M * B) +
          ‖A (pseq (φ k)) (yseq (φ k)) - q₀‖) atTop (𝓝 0) := by
        simpa only [zero_mul, add_zero] using (hφ_norm.mul tendsto_const_nhds).add hq_norm
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_ub
        (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      have hsplit : A p₀ (yseq (φ k)) - q₀ =
          (A p₀ - A (pseq (φ k))) (yseq (φ k)) + (A (pseq (φ k)) (yseq (φ k)) - q₀) := by
        simp only [sub_apply]; abel
      have hyn := hyn_bdd (φ k) (Nat.le_add_left N (ψ k))
      have hop := (A p₀ - A (pseq (φ k))).le_opNorm (yseq (φ k))
      calc ‖A p₀ (yseq (φ k)) - q₀‖
          ≤ ‖(A p₀ - A (pseq (φ k))) (yseq (φ k))‖ + ‖A (pseq (φ k)) (yseq (φ k)) - q₀‖ := by
            rw [hsplit]; exact norm_add_le _ _
        _ ≤ ‖A p₀ - A (pseq (φ k))‖ * (2 * M * B) + ‖A (pseq (φ k)) (yseq (φ k)) - q₀‖ := by
            gcongr; exact hop.trans (by gcongr)
    have hAp0_tend : Tendsto (fun k ↦ A p₀ (yseq (φ k))) atTop (𝓝 q₀) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr hdiff_tend
    have hy_tend : Tendsto (fun k ↦ yseq (φ k)) atTop (𝓝 (E₀.symm q₀)) :=
      ((E₀.symm.continuous.tendsto q₀).comp hAp0_tend).congr fun k ↦
        ContinuousLinearEquiv.ofBijective_symm_apply_apply _ _ _ (yseq (φ k))
    exact ⟨E₀.symm q₀, φ, hφ, hy_tend⟩

private lemma solMap_mem_of_tendsto_of_aubin
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (h_aub : ∀ x ∈ solMap C Q A p₀, HasAubinAround (solMap C Q A) p₀ x)
    {pseq : ℕ → P} {yseq : ℕ → X} {y₀ : X}
    (hp : Tendsto pseq atTop (𝓝 p₀)) (hy_mem : ∀ n, yseq n ∈ solMap C Q A (pseq n))
    (hy_lim : Tendsto yseq atTop (𝓝 y₀)) :
    y₀ ∈ solMap C Q A p₀ := by
  classical
  have hx₀ : x₀ ∈ solMap C Q A p₀ := SetValuedMap.mem_graph_iff.mp hsol
  let γ : ℝ → X := fun t ↦ (1 - t) • x₀ + t • y₀
  let T : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ γ ⁻¹' solMap C Q A p₀
  have hT_ne : T.Nonempty := ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ, hx₀]⟩
  have hT_bdd : BddAbove T := ⟨1, fun t ht ↦ ht.1.2⟩
  have hT_closed : IsClosed T :=
    isClosed_Icc.inter ((isClosed_solMap (hC p₀).2.1 (hQ p₀).2.1).preimage (by fun_prop))
  set tStar : ℝ := sSup T
  have htStar_mem : tStar ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
  have hxStar_mem : γ tStar ∈ solMap C Q A p₀ := htStar_mem.2
  by_contra hy₀_not
  have htStar_ne1 : tStar ≠ 1 := fun h1 ↦ hy₀_not (by simpa [γ, h1] using hxStar_mem)
  have htStar_lt1 : tStar < 1 := lt_of_le_of_ne htStar_mem.1.2 htStar_ne1
  have hliplscStar : IsLipLscAt (solMap C Q A) p₀ (γ tStar) :=
    (h_aub (γ tStar) hxStar_mem).isLipLscAt
  rcases h_aub (γ tStar) hxStar_mem with ⟨ℓStar, _, hℓStar, δStar, hδStar, ηStar, hηStar, hsubStar⟩
  rcases hliplscStar with ⟨ℓL, _, hℓL, δL, hδL, hballL⟩
  have hu_ex : ∀ n : ℕ, ∃ u : X,
      (pseq n ∈ Metric.closedBall p₀ δL →
        u ∈ solMap C Q A (pseq n) ∧ dist u (γ tStar) ≤ ℓL * dist (pseq n) p₀) := fun n ↦ by
    by_cases hn : pseq n ∈ Metric.closedBall p₀ δL
    · obtain ⟨u, hu_sol, hu_ball⟩ := hballL (pseq n) hn
      exact ⟨u, fun _ ↦ ⟨hu_sol, Metric.mem_closedBall.mp hu_ball⟩⟩
    · exact ⟨x₀, fun h ↦ absurd h hn⟩
  choose u hu_spec using hu_ex
  have hu_tend : Tendsto u atTop (𝓝 (γ tStar)) := by
    have hev_d : ∀ᶠ n in atTop, dist (u n) (γ tStar) ≤ ℓL * dist (pseq n) p₀ := by
      filter_upwards [hp (Metric.closedBall_mem_nhds p₀ hδL)] with n hn; exact (hu_spec n hn).2
    have h0 : Tendsto (fun n ↦ ℓL * dist (pseq n) p₀) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hp)
    exact tendsto_iff_dist_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ ↦ dist_nonneg) hev_d)
  set s : ℝ := min (1 / 2) (ηStar / (4 * (‖y₀ - γ tStar‖ + 1)))
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hηStar (by positivity))
  have hs_le1 : s ≤ 1 := (min_le_left _ _).trans (by norm_num)
  let w : ℕ → X := fun n ↦ (1 - s) • u n + s • yseq n
  let wStar : X := (1 - s) • γ tStar + s • y₀
  have hw_tend : Tendsto w atTop (𝓝 wStar) :=
    (tendsto_const_nhds.smul hu_tend).add (tendsto_const_nhds.smul hy_lim)
  have hw_ball : dist wStar (γ tStar) < ηStar := by
    have hdiff : wStar - γ tStar = s • (y₀ - γ tStar) := by dsimp only [wStar]; module
    rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hs_pos.le]
    calc s * ‖y₀ - γ tStar‖
        ≤ (ηStar / (4 * (‖y₀ - γ tStar‖ + 1))) * ‖y₀ - γ tStar‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      _ < ηStar / 4 := by
          rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [norm_nonneg (y₀ - γ tStar)]
      _ < ηStar := by linarith
  have hev_w : ∀ᶠ n in atTop, w n ∈ Metric.closedBall (γ tStar) ηStar := by
    filter_upwards [hw_tend (Metric.ball_mem_nhds wStar (sub_pos.mpr hw_ball))] with n hn
    rw [Metric.mem_closedBall]
    exact ((dist_triangle (w n) wStar (γ tStar)).trans_lt (by linarith [Metric.mem_ball.mp hn])).le
  have hev_inf : ∀ᶠ n in atTop,
      Metric.infDist (w n) (solMap C Q A p₀) ≤ ℓStar * dist (pseq n) p₀ := by
    filter_upwards [hp (Metric.closedBall_mem_nhds p₀ hδL),
      hp (Metric.closedBall_mem_nhds p₀ hδStar), hev_w] with n hnL hnA hnw
    have hw_sol : w n ∈ solMap C Q A (pseq n) :=
      convex_solMap (hC (pseq n)).2.2 (hQ (pseq n)).2.2
        (hu_spec n hnL).1 (hy_mem n) (sub_nonneg.mpr hs_le1) hs_pos.le (by ring)
    have hct := hsubStar (pseq n) hnA p₀ (Metric.mem_closedBall_self hδStar.le) ⟨hw_sol, hnw⟩
    exact (TauCeti.mem_cthickening_iff_infDist_le ⟨x₀, hx₀⟩
      (mul_nonneg hℓStar.le dist_nonneg)).mp hct
  have hinf_tend : Tendsto (fun n ↦ Metric.infDist (w n) (solMap C Q A p₀)) atTop
      (𝓝 (Metric.infDist wStar (solMap C Q A p₀))) :=
    (Metric.continuous_infDist_pt (solMap C Q A p₀)).continuousAt.tendsto.comp hw_tend
  have hrhs_tend : Tendsto (fun n ↦ ℓStar * dist (pseq n) p₀) atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul (tendsto_iff_dist_tendsto_zero.mp hp)
  have hwStar_inf0 : Metric.infDist wStar (solMap C Q A p₀) = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto hinf_tend hrhs_tend hev_inf) Metric.infDist_nonneg
  have hwStar_sol : wStar ∈ solMap C Q A p₀ :=
    ((isClosed_solMap (hC p₀).2.1 (hQ p₀).2.1).mem_iff_infDist_zero ⟨x₀, hx₀⟩).mpr hwStar_inf0
  set t' : ℝ := tStar + s * (1 - tStar)
  have ht'_gt : tStar < t' := by dsimp only [t']; nlinarith
  have ht'_le1 : t' ≤ 1 := by dsimp only [t']; nlinarith [htStar_lt1.le]
  have hwStar_eq : wStar = γ t' := by dsimp only [wStar, γ, t']; module
  have ht'_mem : t' ∈ T :=
    ⟨⟨by linarith [htStar_mem.1.1, ht'_gt], ht'_le1⟩,
      show γ t' ∈ solMap C Q A p₀ from hwStar_eq ▸ hwStar_sol⟩
  exact ht'_gt.not_ge (le_csSup hT_bdd ht'_mem)

/-- Repaired Hausdorff-Lipschitz stability theorem: under standing convexity, closedness, and
nonemptiness assumptions, if `(p₀, x₀) ∈ graph (solMap C Q A)`, the Aubin and dual-regularity
hypotheses hold at `(p₀, x)` for every `x ∈ solMap C Q A p₀`, `A` is jointly locally Lipschitz
around `(p₀, x₀)`, and either `C` is locally compact around `p₀` or `Y` is Banach, `Q` is locally
compact around `p₀`, and `A p` is bijective near `p₀`, then `solMap C Q A p₀` is compact and
`solMap C Q A` is locally Hausdorff-Lipschitz around `p₀` with nonempty values near `p₀`. -/
theorem solMap_locallyHausdorffLipschitz_of_drc [CompleteSpace X]
    {C : P → Set X} {Q : P → Set Y} {A : P → X →L[ℝ] Y} {p₀ : P} {x₀ : X}
    (hC : ∀ p, (C p).Nonempty ∧ IsClosed (C p) ∧ Convex ℝ (C p))
    (hQ : ∀ p, (Q p).Nonempty ∧ IsClosed (Q p) ∧ Convex ℝ (Q p))
    (hsol : (p₀, x₀) ∈ SetValuedMap.graph (solMap C Q A))
    (hC_aub : ∀ x ∈ solMap C Q A p₀, HasAubinAround C p₀ x)
    (hQ_aub : ∀ x ∈ solMap C Q A p₀, HasAubinAround Q p₀ (A p₀ x))
    (hA_lip : IsJointLipAround (fun p x ↦ A p x) p₀ x₀)
    (hdrc : ∀ x ∈ solMap C Q A p₀, IsDualRegularAt C Q A p₀ x)
    (hv : IsLocallyCompactAround C p₀ ∨
      (CompleteSpace Y ∧ IsLocallyCompactAround Q p₀ ∧
        ∃ r > 0, ∀ p ∈ Metric.closedBall p₀ r, Function.Bijective (A p))) :
    IsCompact (solMap C Q A p₀) ∧
      ∃ ℓ > 0, ∃ δ > 0,
        (∀ p ∈ Metric.closedBall p₀ δ, (solMap C Q A p).Nonempty) ∧
        ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
          Metric.hausdorffDist (solMap C Q A p₁) (solMap C Q A p₂) ≤ ℓ * dist p₁ p₂ := by
  classical
  have h_aub : ∀ x ∈ solMap C Q A p₀, HasAubinAround (solMap C Q A) p₀ x := fun x hx ↦ by
    obtain ⟨δx, _, hδx, hτx⟩ := hdrc x hx
    exact (solMap_hasAubinAround_of_drc hC hQ hx (hC_aub x hx) (hQ_aub x hx)
      (isJointLipAround_of_isJointLipAround_linear hA_lip x) hδx hτx).1
  obtain ⟨hcomp₀, hsubseq⟩ := solMap_compact_and_subseq hC hQ hA_lip hv
  refine ⟨hcomp₀, ?_⟩
  let K₀ := solMap C Q A p₀
  have hx₀ : x₀ ∈ K₀ := SetValuedMap.mem_graph_iff.mp hsol
  have h_spec : ∀ x : K₀, ∃ ℓ > 0, ∃ δ > 0, ∃ η > 0,
      ∀ p₁ ∈ Metric.closedBall p₀ δ, ∀ p₂ ∈ Metric.closedBall p₀ δ,
        solMap C Q A p₁ ∩ Metric.closedBall x.1 η ⊆
          Metric.cthickening (ℓ * dist p₁ p₂) (solMap C Q A p₂) := fun x ↦ by
    obtain ⟨ℓ, _, hℓ, δ, hδ, η, hη, hsub⟩ := h_aub x.1 x.2
    exact ⟨ℓ, hℓ, δ, hδ, η, hη, hsub⟩
  choose ℓ hℓ δ hδ η hη haub using h_spec
  obtain ⟨F, hF_cov⟩ := hcomp₀.elim_finite_subcover (fun x : K₀ ↦ Metric.ball x.1 (η x))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hη ⟨x, hx⟩)⟩)
  let U : Set X := ⋃ x ∈ F, Metric.ball x.1 (η x)
  have hU_open : IsOpen U := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hF_ne : F.Nonempty := by
    have hx₀U : x₀ ∈ U := hF_cov hx₀
    simp only [U, Set.mem_iUnion, exists_prop] at hx₀U
    obtain ⟨x, hxF, _⟩ := hx₀U
    exact ⟨x, hxF⟩
  set L : ℝ := F.sup' hF_ne ℓ
  have hL_pos : 0 < L := by
    obtain ⟨x, hxF⟩ := hF_ne
    exact (hℓ x).trans_le (Finset.le_sup' ℓ hxF)
  set r₁ : ℝ := F.inf' hF_ne δ
  have hr₁_pos : 0 < r₁ := by
    rw [show r₁ = F.inf' hF_ne δ from rfl, Finset.lt_inf'_iff]
    exact fun x _ ↦ hδ x
  set δ₀ : ℝ := δ ⟨x₀, hx₀⟩
  have hδ₀_pos : 0 < δ₀ := hδ ⟨x₀, hx₀⟩
  have hne₀ : ∀ p ∈ Metric.closedBall p₀ δ₀, (solMap C Q A p).Nonempty := fun p hp ↦ by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have hct := haub ⟨x₀, hx₀⟩ p₀ (Metric.mem_closedBall_self hδ₀_pos.le) p hp
      ⟨hx₀, Metric.mem_closedBall_self (hη ⟨x₀, hx₀⟩).le⟩
    rw [hem, Metric.cthickening_empty] at hct
    exact hct
  have hr₂ : ∃ r₂ > 0, ∀ p ∈ Metric.closedBall p₀ r₂, solMap C Q A p ⊆ U := by
    by_contra hno
    push Not at hno
    let pseq : ℕ → P := fun n ↦ (hno (1 / ((n : ℝ) + 1)) (by positivity)).choose
    have hpseq_ball : ∀ n : ℕ, pseq n ∈ Metric.closedBall p₀ (1 / ((n : ℝ) + 1)) :=
      fun n ↦ (hno (1 / ((n : ℝ) + 1)) (by positivity)).choose_spec.1
    have hyseq_ex : ∀ n : ℕ, ∃ y ∈ solMap C Q A (pseq n), y ∉ U := fun n ↦
      Set.not_subset.mp (hno (1 / ((n : ℝ) + 1)) (by positivity)).choose_spec.2
    choose yseq hyseq_sol hyseq_notU using hyseq_ex
    have hp_tend : Tendsto pseq atTop (𝓝 p₀) := by
      refine tendsto_iff_dist_tendsto_zero.mpr
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          tendsto_one_div_add_atTop_nhds_zero_nat (fun _ ↦ dist_nonneg) fun n ↦ ?_)
      simpa [Metric.mem_closedBall] using hpseq_ball n
    obtain ⟨a, φ, hφ, ha_lim⟩ := hsubseq hp_tend hyseq_sol
    have ha_mem : a ∈ K₀ :=
      solMap_mem_of_tendsto_of_aubin hC hQ hsol h_aub (hp_tend.comp hφ.tendsto_atTop)
        (fun k ↦ hyseq_sol (φ k)) ha_lim
    have hev_U : ∀ᶠ k in atTop, yseq (φ k) ∈ U := ha_lim (hU_open.mem_nhds (hF_cov ha_mem))
    obtain ⟨k, hk⟩ := hev_U.exists
    exact hyseq_notU (φ k) hk
  obtain ⟨r₂, hr₂_pos, hr₂_sub⟩ := hr₂
  set rF : ℝ := min r₁ (min r₂ δ₀)
  refine ⟨L, hL_pos, rF, by positivity, ?_, fun p₁ hp₁ p₂ hp₂ ↦ ?_⟩
  · intro p hp
    exact hne₀ p (Metric.closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _))
      hp)
  · have hside : ∀ q₁ q₂ : P,
        q₁ ∈ Metric.closedBall p₀ rF → q₂ ∈ Metric.closedBall p₀ rF →
        ∀ y ∈ solMap C Q A q₁, Metric.infDist y (solMap C Q A q₂) ≤ L * dist q₁ q₂ := by
      intro q₁ q₂ hq₁ hq₂ y hy
      have hq₁U : y ∈ U :=
        hr₂_sub q₁ (Metric.closedBall_subset_closedBall
          ((min_le_right _ _).trans (min_le_left _ _)) hq₁) hy
      simp only [U, Set.mem_iUnion, exists_prop] at hq₁U
      obtain ⟨x, hxF, hy_ball⟩ := hq₁U
      have hq₁δ : q₁ ∈ Metric.closedBall p₀ (δ x) :=
        Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (Finset.inf'_le δ hxF)) hq₁
      have hq₂δ : q₂ ∈ Metric.closedBall p₀ (δ x) :=
        Metric.closedBall_subset_closedBall ((min_le_left _ _).trans (Finset.inf'_le δ hxF)) hq₂
      have hct := haub x q₁ hq₁δ q₂ hq₂δ ⟨hy, Metric.ball_subset_closedBall hy_ball⟩
      have hq₂_ne : (solMap C Q A q₂).Nonempty :=
        hne₀ q₂ (Metric.closedBall_subset_closedBall
          ((min_le_right _ _).trans (min_le_right _ _)) hq₂)
      have hinf := (TauCeti.mem_cthickening_iff_infDist_le hq₂_ne
        (mul_nonneg (hℓ x).le dist_nonneg)).mp hct
      exact hinf.trans (mul_le_mul_of_nonneg_right (Finset.le_sup' ℓ hxF) dist_nonneg)
    refine Metric.hausdorffDist_le_of_infDist (mul_nonneg hL_pos.le dist_nonneg)
      (hside p₁ p₂ hp₁ hp₂) (fun y hy ↦ ?_)
    rw [dist_comm p₁ p₂]
    exact hside p₂ p₁ hp₂ hp₁ y hy

end AubinSection

end Papers.arxiv_2603_29703
end
