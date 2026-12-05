module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Will Asness, Brendan Keith, Boyan Lazarov,
   Anton Malandii, Stan Uryasev, "Exponential Adaptive Smoothing and Importance Sampling for
   Optimization of the Conditional Value-at-Risk", arXiv:2606.11515,
   https://arxiv.org/abs/2606.11515. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2606_11515.Defs
public import Papers.arxiv_2606_11515.FermiDiracEpiCVaR

import PaperLib.Optimization.Minimax.SionMinimax
import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2606_11515.BregmanProximal

/-!
# Full and Block Bregman Proximal Steps for CVaR Optimization

This module formalizes Section 2.4 and Algorithm `alg:block_prox_update` (`ProxUpdate`) from
Will Asness, Brendan Keith, Boyan Lazarov, Anton Malandii, and Stan Uryasev, *"Exponential
Adaptive Smoothing and Importance Sampling for Optimization of the Conditional Value-at-Risk"*
(`arXiv:2606.11515`), using only standard Lean axioms:

- Convexity and real-infimum representation of the dual objective `dualObjective`
  (`eq:phi_for_sub`);
- Saddle-point characterization (`bregmanStep_cvar_minimax_saddle`), full Bregman proximal step
  (`lem_prox_cvar`), and compactness attainment (`exists_isMinOn_bregmanCVaR_of_compact`) via
  Sion's minimax theorem (`lem:Prox`, `eq:Prox_Formula`, `eq:Prox_RegularizedSubproblem`);
- Block Bregman residual identity (`blockSubproblemObj_sub_obj_eq_div`), unique normalization
  (`existsUnique_sum_qBlockUpdateMap_eq_one`), block optimality (`blockBregmanCVaR_optimality`,
  `blockBregmanCVaR_eq_sSup`), block Bregman step (`cor_blockBregmanStep`), and logit equivalence
  for `ProxUpdate` (`proxUpdate_logit_equiv`, `alg:block_prox_update`).
-/

public section

namespace Papers.arxiv_2606_11515

open Filter Metric Set Topology
open scoped InnerProductSpace

/-! ### Section 1: Convexity and Properties of `dualObjective` (`eq:phi_for_sub`) -/

/-- Evaluation of `dualObjective` on the unit-sum hyperplane `{q | ∑ i, q i = 1}`. -/
@[simp] theorem dualObjective_of_sum_eq_one {n d : ℕ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : ∑ i, q i = 1) :
    dualObjective X_set F q =
      -(sInf ((fun x ↦ (discreteExpectation q (F x) : EReal)) '' X_set)) := by
  rw [dualObjective_def, ite_eq_left_iff.mpr fun h ↦ absurd hq h]

/-- Evaluation of `dualObjective` outside the unit-sum hyperplane `{q | ∑ i, q i = 1}`. -/
@[simp] theorem dualObjective_of_sum_ne_one {n d : ℕ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : ∑ i, q i ≠ 1) :
    dualObjective X_set F q = ⊤ := by
  rw [dualObjective_def, ite_eq_right_iff.mpr fun h ↦ absurd h hq]

/-- Supremum characterization of `dualObjective` on the unit-sum hyperplane. -/
theorem dualObjective_eq_iSup_neg {n d : ℕ}
    {X_set : Set (EuclideanSpace ℝ (Fin d))} {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : ∑ i, q i = 1) :
    dualObjective X_set F q =
      ⨆ x ∈ X_set, ((-discreteExpectation q (F x) : ℝ) : EReal) := by
  rw [dualObjective_of_sum_eq_one hq]
  refine le_antisymm ?_ ?_
  · rw [← neg_neg (⨆ x ∈ X_set, ((-discreteExpectation q (F x) : ℝ) : EReal)),
      EReal.neg_le_neg_iff, le_sInf_iff]
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [← neg_neg (discreteExpectation q (F x) : EReal), EReal.neg_le_neg_iff,
      ← EReal.coe_neg]
    exact le_iSup₂_of_le x hx le_rfl
  · refine iSup₂_le fun x hx ↦ ?_
    rw [EReal.coe_neg, EReal.neg_le_neg_iff]
    exact sInf_le ⟨x, hx, rfl⟩

/-- When `X_set` is nonempty, `dualObjective X_set F` never takes the value `⊥`. -/
theorem dualObjective_ne_bot {n d : ℕ} {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X_set.Nonempty) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) :
    dualObjective X_set F q ≠ ⊥ := by
  by_cases hq : ∑ i, q i = 1
  · rw [dualObjective_eq_iSup_neg hq]
    obtain ⟨x₀, hx₀⟩ := hX
    exact ne_bot_of_gt
      ((EReal.bot_lt_coe (-discreteExpectation q (F x₀))).trans_le (le_iSup₂_of_le x₀ hx₀ le_rfl))
  · rw [dualObjective_of_sum_ne_one hq]
    exact top_ne_bot

/-- The epigraph of `dualObjective X_set F` is convex (`eq:phi_for_sub`). -/
theorem convex_epigraph_dualObjective {n d : ℕ} (X_set : Set (EuclideanSpace ℝ (Fin d)))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin n) × ℝ | dualObjective X_set F z.1 ≤ (z.2 : EReal)} := by
  intro z₁ hz₁ z₂ hz₂ a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  have h1 : ∑ i, z₁.1 i = 1 := by
    by_contra hne
    rw [dualObjective_of_sum_ne_one hne] at hz₁
    exact EReal.coe_ne_top z₁.2 (top_le_iff.mp hz₁)
  have h2 : ∑ i, z₂.1 i = 1 := by
    by_contra hne
    rw [dualObjective_of_sum_ne_one hne] at hz₂
    exact EReal.coe_ne_top z₂.2 (top_le_iff.mp hz₂)
  have hcomb : ∑ i, (a • z₁.1 + b • z₂.1) i = 1 := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, h1, h2, mul_one, hab]
  rw [dualObjective_eq_iSup_neg h1] at hz₁
  rw [dualObjective_eq_iSup_neg h2] at hz₂
  change dualObjective X_set F (a • z₁.1 + b • z₂.1) ≤ ((a * z₁.2 + b * z₂.2 : ℝ) : EReal)
  rw [dualObjective_eq_iSup_neg hcomb]
  refine iSup₂_le fun x hx ↦ ?_
  have hx₁ : -discreteExpectation z₁.1 (F x) ≤ z₁.2 :=
    EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans hz₁)
  have hx₂ : -discreteExpectation z₂.1 (F x) ≤ z₂.2 :=
    EReal.coe_le_coe_iff.mp ((le_iSup₂_of_le x hx le_rfl).trans hz₂)
  rw [EReal.coe_le_coe_iff]
  have hlin : discreteExpectation (a • z₁.1 + b • z₂.1) (F x) =
      a * discreteExpectation z₁.1 (F x) + b * discreteExpectation z₂.1 (F x) := by
    simp only [discreteExpectation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hlin]
  nlinarith

/-- On `{q | ∑ i, q i = 1}`, whenever `x ↦ discreteExpectation q (F x)` is bounded below on a
nonempty set `X_set`, `dualObjective X_set F q` equals the coerced negative real infimum. -/
theorem dualObjective_eq_neg_sInf {n d : ℕ} {X_set : Set (EuclideanSpace ℝ (Fin d))}
    (hX : X_set.Nonempty) {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    {q : EuclideanSpace ℝ (Fin n)} (hq : ∑ i, q i = 1)
    (hbdd : BddBelow ((fun x ↦ discreteExpectation q (F x)) '' X_set)) :
    dualObjective X_set F q =
      ((-(sInf ((fun x ↦ discreteExpectation q (F x)) '' X_set)) : ℝ) : EReal) := by
  rw [dualObjective_of_sum_eq_one hq, EReal.coe_neg]
  congr 1
  refine le_antisymm ?_ ?_
  · cases hinf : sInf ((fun x ↦ (discreteExpectation q (F x) : EReal)) '' X_set) with
    | bot => exact bot_le
    | top =>
      obtain ⟨x₀, hx₀⟩ := hX
      have hle : sInf ((fun x ↦ (discreteExpectation q (F x) : EReal)) '' X_set) ≤
          (discreteExpectation q (F x₀) : EReal) := sInf_le ⟨x₀, hx₀, rfl⟩
      rw [hinf, top_le_iff] at hle
      exact absurd hle (EReal.coe_ne_top _)
    | coe c =>
      rw [EReal.coe_le_coe_iff]
      refine le_csInf (hX.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hle : (c : EReal) ≤ (discreteExpectation q (F x) : EReal) := by
        rw [← hinf]; exact sInf_le ⟨x, hx, rfl⟩
      exact EReal.coe_le_coe_iff.mp hle
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (csInf_le hbdd ⟨x, hx, rfl⟩)

/-! ### Section 2: Full Bregman Step for CVaR (`lem:Prox`, `eq:Prox_Formula`) -/

private lemma qUpdateMap_eq_fermiDiracSigmoid {n d : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qUpdateMap p α γ r F x t =
      fermiDiracSigmoid p α
        (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ F x i - t)) := by
  ext i
  simp [qUpdateMap_apply, fermiDiracSigmoid_apply]

private lemma continuousOn_fermiDiracDiv_left {n : ℕ} {p : Fin n → ℝ} {α : ℝ}
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) :
    ContinuousOn (fun q ↦ fermiDiracDiv p α q r) (cvarBox p α) := by
  have hcont : Continuous (fun q ↦ fermiDiracEntropy p α q - fermiDiracEntropy p α r -
      ⟪fermiDiracGrad p α r, q - r⟫_ℝ) :=
    ((continuous_fermiDiracEntropy p α).sub continuous_const).sub
      (continuous_const.inner (continuous_id.sub continuous_const))
  exact hcont.continuousOn.congr fun q hq ↦ fermiDiracDiv_eq_tangent hq hr

private lemma concaveOn_cvarLagrangian_right {n : ℕ} {p : Fin n → ℝ} {α γ : ℝ} (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (X : Fin n → ℝ)
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_sub : S ⊆ cvarBox p α) (hS_conv : Convex ℝ S) :
    ConcaveOn ℝ S (fun q ↦ discreteExpectation q X - γ⁻¹ * fermiDiracDiv p α q r) := by
  refine ⟨hS_conv, fun q₁ hq₁ q₂ hq₂ a b ha hb hab ↦ ?_⟩
  have hcomb_box : a • q₁ + b • q₂ ∈ cvarBox p α :=
    hS_sub (hS_conv hq₁ hq₂ ha hb hab)
  have hlin : discreteExpectation (a • q₁ + b • q₂) X =
      a * discreteExpectation q₁ X + b * discreteExpectation q₂ X := by
    simp only [discreteExpectation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hconv_div : fermiDiracDiv p α (a • q₁ + b • q₂) r ≤
      a * fermiDiracDiv p α q₁ r + b * fermiDiracDiv p α q₂ r := by
    rw [fermiDiracDiv_eq_tangent hcomb_box hr, fermiDiracDiv_eq_tangent (hS_sub hq₁) hr,
      fermiDiracDiv_eq_tangent (hS_sub hq₂) hr]
    have hpsi := (convexOn_fermiDiracEntropy p α).2 (hS_sub hq₁) (hS_sub hq₂) ha hb hab
    simp only [smul_eq_mul] at hpsi
    have hsub : a • q₁ + b • q₂ - r = a • (q₁ - r) + b • (q₂ - r) := by
      rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, hab, one_smul]
    rw [hsub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    linear_combination hpsi + fermiDiracEntropy p α r * hab
  simp only [smul_eq_mul]
  rw [hlin]
  nlinarith [inv_nonneg.mpr hγ.le]

private lemma continuousOn_cvarLagrangian_left {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    {r : EuclideanSpace ℝ (Fin n)} {X_set : Set (EuclideanSpace ℝ (Fin d))}
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_cont : ∀ i, ContinuousOn (fun x ↦ F x i) X_set) (q : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun x ↦ discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r) X_set := by
  have hsum_s : ∀ s : Finset (Fin n), ContinuousOn (fun x ↦ ∑ i ∈ s, q i * F x i) X_set := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuousOn_const
    | @insert a s ha ih =>
      have : (fun x ↦ ∑ i ∈ insert a s, q i * F x i) =
          fun x ↦ q a * F x a + ∑ i ∈ s, q i * F x i :=
        funext fun x ↦ Finset.sum_insert ha
      rw [this]
      exact (continuousOn_const.mul (hF_cont a)).add ih
  have hsub : ContinuousOn (fun x ↦ (∑ i : Fin n, q i * F x i) - γ⁻¹ * fermiDiracDiv p α q r)
      X_set := (hsum_s Finset.univ).sub continuousOn_const
  simpa only [discreteExpectation_def] using hsub

/-- Shared Sion minimax saddle-point engine over any nonempty compact convex slice
`S ⊆ cvarEnvelope p α`, requiring only convexity of `X_set` and each scenario loss `F · i`
(via the convex epigraph image in `ℝ^n`, with no continuity assumption on `F`). -/
private lemma cvar_minimax_saddle_on_slice {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ} (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α))
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_conv : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i))
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S)
    (hS_comp : IsCompact S) (hS_sub : S ⊆ cvarEnvelope p α)
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ X_set)
    {qBar : EuclideanSpace ℝ (Fin n)} (hqBar : qBar ∈ S)
    (hforall : ∀ x ∈ X_set, ∃ q ∈ S,
      discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r ≤
        discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r)
    (hmax : ∀ q ∈ S,
      discreteExpectation q (F xBar) - γ⁻¹ * fermiDiracDiv p α q r ≤
        discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r)
    (huniq : ∀ q ∈ S,
      discreteExpectation q (F xBar) - γ⁻¹ * fermiDiracDiv p α q r =
        discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r → q = qBar) :
    (∀ x ∈ X_set, discreteExpectation qBar (F xBar) ≤ discreteExpectation qBar (F x)) ∧
    IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q + (fermiDiracDiv p α q r : EReal))
      S qBar ∧
    IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r) S qBar ∧
    (∀ q ∈ S,
      IsMinOn (fun z ↦ (γ : EReal) * dualObjective X_set F z + (fermiDiracDiv p α z r : EReal))
        S q → q = qBar) ∧
    (∀ q ∈ S,
      IsMinOn (fun z ↦ (γ : EReal) * dualObjective X_set F z +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) z r) S q → q = qBar) := by
  let L : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x q ↦ discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r
  have hS_box : S ⊆ cvarBox p α := hS_sub.trans (cvarEnvelope_subset_cvarBox p α)
  let Y : Set (EuclideanSpace ℝ (Fin n)) := {y | ∃ x ∈ X_set, ∀ i, F x i ≤ y i}
  have hY_conv : Convex ℝ Y := by
    rintro y₁ ⟨x₁, hx₁, hy₁⟩ y₂ ⟨x₂, hx₂, hy₂⟩ a b ha hb hab
    refine ⟨a • x₁ + b • x₂, hX_conv hx₁ hx₂ ha hb hab, fun i ↦ ?_⟩
    have hcv := (hF_conv i).2 hx₁ hx₂ ha hb hab
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hcv ⊢
    nlinarith [hy₁ i, hy₂ i]
  let Ly : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y q ↦ discreteExpectation q (fun i ↦ y i) - γ⁻¹ * fermiDiracDiv p α q r
  have hcont_y : ∀ q ∈ S, ContinuousOn (fun y ↦ Ly y q) Y := fun q _ ↦ by
    have hlin : Continuous (fun y : EuclideanSpace ℝ (Fin n) ↦
        discreteExpectation q (fun i ↦ y i)) := by
      rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ discreteExpectation q (fun i ↦ y i)) =
          fun y ↦ ∑ i : Fin n, q i * y i from
        funext fun y ↦ discreteExpectation_def q (fun i ↦ y i)]
      fun_prop
    exact (hlin.sub continuous_const).continuousOn
  have hconv_y : ∀ q ∈ S, ConvexOn ℝ Y (fun y ↦ Ly y q) := fun q _ ↦ by
    refine ⟨hY_conv, fun y₁ _ y₂ _ a b _ _ hab ↦ ?_⟩
    dsimp only [Ly]
    have hlin : discreteExpectation q (fun i ↦ (a • y₁ + b • y₂) i) =
        a * discreteExpectation q (fun i ↦ y₁ i) + b * discreteExpectation q (fun i ↦ y₂ i) := by
      simp only [discreteExpectation_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    simp only [smul_eq_mul]
    linear_combination hlin + (γ⁻¹ * fermiDiracDiv p α q r) * hab
  have hcont_qy : ∀ y ∈ Y, ContinuousOn (fun q ↦ Ly y q) S := fun y _ ↦ by
    have hlin : Continuous (fun q : EuclideanSpace ℝ (Fin n) ↦
        discreteExpectation q (fun i ↦ y i)) := by
      rw [show (fun q ↦ discreteExpectation q (fun i ↦ y i)) = fun q ↦ ∑ i : Fin n, q i * y i from
        funext fun q ↦ discreteExpectation_def q (fun i ↦ y i)]
      fun_prop
    exact hlin.continuousOn.sub
      (continuousOn_const.mul ((continuousOn_fermiDiracDiv_left hr).mono hS_box))
  have hforall_y : ∀ y ∈ Y, ∃ q ∈ S, L xBar qBar ≤ Ly y q := by
    rintro y ⟨x, hx, hxy⟩
    obtain ⟨q, hqS, hqle⟩ := hforall x hx
    refine ⟨q, hqS, hqle.trans ?_⟩
    have hq0 : ∀ i, 0 ≤ q i := fun i ↦ (mem_cvarBox_iff.mp (hS_box hqS) i).1
    have hmono : discreteExpectation q (F x) ≤ discreteExpectation q (fun i ↦ y i) := by
      simp only [discreteExpectation_apply]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hxy i) (hq0 i)
    dsimp only [Ly]
    linarith
  obtain ⟨qStar, hqStar_S, hqStar_le_y⟩ :=
    (Optimization.forall_exists_le_iff_exists_forall_le_of_convexOn_concaveOn
      hS_ne hS_conv hS_comp hcont_y hconv_y hcont_qy
      (fun y _ ↦ concaveOn_cvarLagrangian_right hγ hr (fun i ↦ y i) hS_box hS_conv)).mp hforall_y
  have hqStar_le : ∀ x ∈ X_set, L xBar qBar ≤ L x qStar := fun x hx ↦
    hqStar_le_y (WithLp.toLp 2 (F x)) ⟨x, hx, fun _ ↦ le_rfl⟩
  have hqStar_eq : qStar = qBar :=
    huniq qStar hqStar_S (le_antisymm (hmax qStar hqStar_S) (hqStar_le xBar hxBar))
  have hxBar_min : ∀ x ∈ X_set, discreteExpectation qBar (F xBar) ≤
      discreteExpectation qBar (F x) := fun x hx ↦ by
    have hle := hqStar_eq ▸ hqStar_le x hx
    linarith
  have hphi_qBar : dualObjective X_set F qBar = (-(discreteExpectation qBar (F xBar)) : EReal) := by
    have hsum1 : ∑ i, qBar i = 1 := (mem_cvarEnvelope_iff.mp (hS_sub hqBar)).2
    rw [dualObjective_eq_iSup_neg hsum1]
    refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (by linarith [hxBar_min x hx]))
      (le_iSup₂_of_le xBar hxBar le_rfl)
  have hval_qBar : (γ : EReal) * dualObjective X_set F qBar + (fermiDiracDiv p α qBar r : EReal) =
      ((-(γ * L xBar qBar) : ℝ) : EReal) := by
    rw [hphi_qBar, ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    dsimp only [L]
    field_simp [hγ.ne']
    ring
  have hlb : ∀ q ∈ S,
      ((-(γ * L xBar q) : ℝ) : EReal) ≤
        (γ : EReal) * dualObjective X_set F q + (fermiDiracDiv p α q r : EReal) := by
    intro q hq
    have hsum1 : ∑ i, q i = 1 := (mem_cvarEnvelope_iff.mp (hS_sub hq)).2
    have hphi_ge : ((-(discreteExpectation q (F xBar)) : ℝ) : EReal) ≤ dualObjective X_set F q := by
      rw [dualObjective_eq_iSup_neg hsum1]
      exact le_iSup₂_of_le xBar hxBar le_rfl
    have hmul := (EReal.coe_mul_le_coe_mul_iff hγ _ _).mpr hphi_ge
    have hadd := add_le_add hmul (le_rfl : (fermiDiracDiv p α q r : EReal) ≤ _)
    have hcalc : (γ : EReal) * ((-(discreteExpectation q (F xBar)) : ℝ) : EReal) +
        (fermiDiracDiv p α q r : EReal) = ((-(γ * L xBar q) : ℝ) : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      dsimp only [L]
      field_simp [hγ.ne']
      ring
    exact hcalc ▸ hadd
  have hmin_div : IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q +
      (fermiDiracDiv p α q r : EReal)) S qBar := by
    intro q hq
    dsimp only [Set.mem_ofPred_eq]
    rw [hval_qBar]
    exact (EReal.coe_le_coe_iff.mpr (by nlinarith [hmax q hq])).trans (hlb q hq)
  have hcongr : ∀ q ∈ S,
      (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r =
      (γ : EReal) * dualObjective X_set F q + (fermiDiracDiv p α q r : EReal) := fun q hq ↦ by
    rw [bregmanDivEReal_fermiDirac_eq (hS_box hq) hr]
  have hmin_ereal : IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q +
      bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r) S qBar := fun q hq ↦ by
    change (γ : EReal) * dualObjective X_set F qBar +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) qBar r ≤
      (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r
    rw [hcongr qBar hqBar, hcongr q hq]
    exact hmin_div hq
  have huniq_div : ∀ q ∈ S, IsMinOn (fun z ↦ (γ : EReal) * dualObjective X_set F z +
      (fermiDiracDiv p α z r : EReal)) S q → q = qBar := by
    intro q hq hmin_q
    have hle1 : ((-(γ * L xBar q) : ℝ) : EReal) ≤ ((-(γ * L xBar qBar) : ℝ) : EReal) :=
      (hlb q hq).trans (hval_qBar ▸ hmin_q hqBar)
    have hle2 : L xBar qBar ≤ L xBar q := by
      have hreal := EReal.coe_le_coe_iff.mp hle1
      nlinarith
    exact huniq q hq (le_antisymm (hmax q hq) hle2)
  have huniq_ereal : ∀ q ∈ S, IsMinOn (fun z ↦ (γ : EReal) * dualObjective X_set F z +
      bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) z r) S q → q = qBar := by
    intro q hq hmin_q
    refine huniq_div q hq fun z hz ↦ ?_
    have := hmin_q hz
    change (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r ≤
      (γ : EReal) * dualObjective X_set F z +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) z r at this
    rwa [hcongr q hq, hcongr z hz] at this
  exact ⟨hxBar_min, hmin_div, hmin_ereal, huniq_div, huniq_ereal⟩

/-- Saddle-point characterization of the full Bregman CVaR step (`lem:Prox`,
`eq:Prox_StrongDuality`): if `xBar ∈ X_set` minimizes `x ↦ bregmanCVaR p α γ r (F x)` on `X_set`
and `tBar` satisfies `∑ i, qUpdateMap p α γ r F xBar tBar i = 1`, then `(xBar, qBar)` is a saddle
point of `L(x, q) = E_q[F(x)] - γ⁻¹ D_ψ(q, r)` on `X_set × cvarEnvelope p α`. -/
theorem bregmanStep_cvar_minimax_saddle {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_conv : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i))
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ X_set)
    (hxBar_min : IsMinOn (fun x ↦ bregmanCVaR p α γ r (F x)) X_set xBar)
    {tBar : ℝ} (htBar : ∑ i, qUpdateMap p α γ r F xBar tBar i = 1) :
    let qBar := qUpdateMap p α γ r F xBar tBar
    qBar ∈ cvarEnvelopeInt p α ∧
    (∀ x ∈ X_set, discreteExpectation qBar (F xBar) ≤ discreteExpectation qBar (F x)) ∧
    (∀ x ∈ X_set,
      discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r ≤
        discreteExpectation qBar (F x) - γ⁻¹ * fermiDiracDiv p α qBar r) ∧
    (∀ q ∈ cvarEnvelope p α,
      discreteExpectation q (F xBar) - γ⁻¹ * fermiDiracDiv p α q r ≤
        discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r) := by
  intro qBar
  have hr_int := cvarEnvelopeInt_subset_interior_cvarBox p α hr
  obtain ⟨tStar, ⟨_, _, hsum_star, hqStar_int, hgreat, huniq_q⟩, ht_uniq⟩ :=
    bregmanCVaR_optimality hp hα hγ hr_int (F xBar)
  have ht_eq : tBar = tStar := by
    have h1 := htBar
    rw [qUpdateMap_eq_fermiDiracSigmoid] at h1
    obtain ⟨_, _, huniq_t⟩ := existsUnique_sum_fermiDiracSigmoid_eq_one hp hα hγ r (F xBar)
    exact (huniq_t tBar h1).trans (huniq_t tStar hsum_star).symm
  have hqBar_eq : qBar = fermiDiracSigmoid p α
      (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ F xBar i - tStar)) := by
    dsimp only [qBar]
    rw [ht_eq, qUpdateMap_eq_fermiDiracSigmoid]
  have hqBar_int : qBar ∈ cvarEnvelopeInt p α := hqBar_eq ▸ hqStar_int
  have hqBar_env : qBar ∈ cvarEnvelope p α := cvarEnvelopeInt_subset_cvarEnvelope p α hqBar_int
  have hval_qBar : discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r =
      bregmanCVaR p α γ r (F xBar) := by
    obtain ⟨q₀, hq₀_env, hq₀_eq⟩ := hgreat.1
    dsimp only at hq₀_eq
    rw [huniq_q q₀ hq₀_env hq₀_eq] at hq₀_eq
    exact hqBar_eq.symm ▸ hq₀_eq
  have hmax : ∀ q ∈ cvarEnvelope p α,
      discreteExpectation q (F xBar) - γ⁻¹ * fermiDiracDiv p α q r ≤
        discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r := fun q hq ↦ by
    rw [hval_qBar]
    exact hgreat.2 ⟨q, hq, rfl⟩
  have huniq : ∀ q ∈ cvarEnvelope p α,
      discreteExpectation q (F xBar) - γ⁻¹ * fermiDiracDiv p α q r =
        discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r → q = qBar :=
    fun q hq heq ↦ by
      rw [hval_qBar] at heq
      exact (huniq_q q hq heq).trans hqBar_eq.symm
  have hforall : ∀ x ∈ X_set, ∃ q ∈ cvarEnvelope p α,
      discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r ≤
        discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r := by
    intro x hx
    obtain ⟨_, ⟨_, _, _, _, hgx, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr_int (F x)
    obtain ⟨q, hq_env, hq_val⟩ := hgx.1
    dsimp only at hq_val
    exact ⟨q, hq_env, by rw [hval_qBar, hq_val]; exact hxBar_min hx⟩
  have hsaddle := cvar_minimax_saddle_on_slice hγ hr_int hX_conv hF_conv
    ⟨qBar, hqBar_env⟩ (convex_cvarEnvelope p α) (isCompact_cvarEnvelope p α) subset_rfl
    hxBar hqBar_env hforall hmax huniq
  refine ⟨hqBar_int, hsaddle.1, fun x hx ↦ ?_, hmax⟩
  linarith [hsaddle.1 x hx]

/-- Full Bregman proximal step for CVaR (`lem:Prox`, `eq:Prox_Formula`,
`eq:Prox_RegularizedSubproblem`): `qBar := qUpdateMap p α γ r F xBar tBar` lies in
`cvarEnvelopeInt p α` and uniquely minimizes `(γ : EReal) * dualObjective X_set F q +
(fermiDiracDiv p α q r : EReal)` on `cvarEnvelope p α`, as well as `(γ : EReal) *
dualObjective X_set F q + bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r` on
`Set.univ`. -/
theorem lem_prox_cvar {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_conv : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i))
    {xBar : EuclideanSpace ℝ (Fin d)} (hxBar : xBar ∈ X_set)
    (hxBar_min : IsMinOn (fun x ↦ bregmanCVaR p α γ r (F x)) X_set xBar)
    {tBar : ℝ} (htBar : ∑ i, qUpdateMap p α γ r F xBar tBar i = 1) :
    let qBar := qUpdateMap p α γ r F xBar tBar
    qBar ∈ cvarEnvelopeInt p α ∧
    IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q + (fermiDiracDiv p α q r : EReal))
      (cvarEnvelope p α) qBar ∧
    (∀ q ∈ cvarEnvelope p α,
      IsMinOn (fun z ↦ (γ : EReal) * dualObjective X_set F z + (fermiDiracDiv p α z r : EReal))
        (cvarEnvelope p α) q → q = qBar) ∧
    IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r) Set.univ qBar ∧
    (∀ q, IsMinOn (fun z ↦ (γ : EReal) * dualObjective X_set F z +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) z r) Set.univ q → q = qBar) := by
  intro qBar
  have hr_int := cvarEnvelopeInt_subset_interior_cvarBox p α hr
  obtain ⟨tStar, ⟨_, _, hsum_star, hqStar_int, hgreat, huniq_q⟩, _⟩ :=
    bregmanCVaR_optimality hp hα hγ hr_int (F xBar)
  have ht_eq : tBar = tStar := by
    have h1 := htBar
    rw [qUpdateMap_eq_fermiDiracSigmoid] at h1
    obtain ⟨_, _, huniq_t⟩ := existsUnique_sum_fermiDiracSigmoid_eq_one hp hα hγ r (F xBar)
    exact (huniq_t tBar h1).trans (huniq_t tStar hsum_star).symm
  have hqBar_eq : qBar = fermiDiracSigmoid p α
      (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ F xBar i - tStar)) := by
    dsimp only [qBar]
    rw [ht_eq, qUpdateMap_eq_fermiDiracSigmoid]
  have hqBar_int : qBar ∈ cvarEnvelopeInt p α := hqBar_eq ▸ hqStar_int
  have hqBar_env : qBar ∈ cvarEnvelope p α := cvarEnvelopeInt_subset_cvarEnvelope p α hqBar_int
  have hval_qBar : discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r =
      bregmanCVaR p α γ r (F xBar) := by
    obtain ⟨q₀, hq₀_env, hq₀_eq⟩ := hgreat.1
    dsimp only at hq₀_eq
    rw [huniq_q q₀ hq₀_env hq₀_eq] at hq₀_eq
    exact hqBar_eq.symm ▸ hq₀_eq
  have hmax : ∀ q ∈ cvarEnvelope p α,
      discreteExpectation q (F xBar) - γ⁻¹ * fermiDiracDiv p α q r ≤
        discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r := fun q hq ↦ by
    rw [hval_qBar]; exact hgreat.2 ⟨q, hq, rfl⟩
  have huniq : ∀ q ∈ cvarEnvelope p α,
      discreteExpectation q (F xBar) - γ⁻¹ * fermiDiracDiv p α q r =
        discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r → q = qBar :=
    fun q hq heq ↦ by rw [hval_qBar] at heq; exact (huniq_q q hq heq).trans hqBar_eq.symm
  have hforall : ∀ x ∈ X_set, ∃ q ∈ cvarEnvelope p α,
      discreteExpectation qBar (F xBar) - γ⁻¹ * fermiDiracDiv p α qBar r ≤
        discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r := by
    intro x hx
    obtain ⟨_, ⟨_, _, _, _, hgx, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr_int (F x)
    obtain ⟨q, hq_env, hq_val⟩ := hgx.1
    dsimp only at hq_val
    exact ⟨q, hq_env, by rw [hval_qBar, hq_val]; exact hxBar_min hx⟩
  obtain ⟨hxBar_min_q, hmin_div, hmin_ereal_env, huniq_div, huniq_ereal_env⟩ :=
    cvar_minimax_saddle_on_slice hγ hr_int hX_conv hF_conv
      ⟨qBar, hqBar_env⟩ (convex_cvarEnvelope p α) (isCompact_cvarEnvelope p α) subset_rfl
      hxBar hqBar_env hforall hmax huniq
  have htop_out : ∀ q, q ∉ cvarEnvelope p α →
      (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r = ⊤ := by
    intro q hq
    rw [mem_cvarEnvelope_iff, not_and_or] at hq
    rcases hq with hnotbox | hsumne
    · have hnot : ¬ (q ∈ cvarBox p α ∧ r ∈ interior (cvarBox p α)) :=
        fun h ↦ hnotbox (mem_cvarBox_iff.mp h.1)
      rw [bregmanDivEReal_of_notMem hnot]
      have hnbot : (γ : EReal) * dualObjective X_set F q ≠ ⊥ := by
        cases hφ : dualObjective X_set F q with
        | bot => exact absurd hφ (dualObjective_ne_bot ⟨xBar, hxBar⟩ F q)
        | top => rw [EReal.coe_mul_top_of_pos hγ]; exact top_ne_bot
        | coe c => rw [← EReal.coe_mul]; exact EReal.coe_ne_bot _
      exact EReal.add_top_of_ne_bot hnbot
    · rw [dualObjective_of_sum_ne_one hsumne, EReal.coe_mul_top_of_pos hγ]
      have hnbot : bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r ≠ ⊥ :=
        ne_bot_of_gt ((EReal.bot_lt_coe 0).trans_le
          (bregmanDivEReal_nonneg (isPaperLegendre_fermiDiracEReal hp hα) q r))
      exact EReal.top_add_of_ne_bot hnbot
  have hfin_qBar : (γ : EReal) * dualObjective X_set F qBar +
      bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) qBar r ≠ ⊤ := by
    have hphi_qBar : dualObjective X_set F qBar =
        (-(discreteExpectation qBar (F xBar)) : EReal) := by
      rw [dualObjective_eq_iSup_neg (mem_cvarEnvelope_iff.mp hqBar_env).2]
      exact le_antisymm
        (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.mpr (by linarith [hxBar_min_q x hx]))
        (le_iSup₂_of_le xBar hxBar le_rfl)
    rw [hphi_qBar, bregmanDivEReal_fermiDirac_eq (cvarEnvelope_subset_cvarBox p α hqBar_env) hr_int,
      ← EReal.coe_neg, ← EReal.coe_mul, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  have hmin_univ : IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q +
      bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r) Set.univ qBar := by
    intro q _
    by_cases hq : q ∈ cvarEnvelope p α
    · exact hmin_ereal_env hq
    · change _ ≤ (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r
      rw [htop_out q hq]
      exact le_top
  refine ⟨hqBar_int, hmin_div, huniq_div, hmin_univ, fun q hmin_q ↦ ?_⟩
  have hq_env : q ∈ cvarEnvelope p α := by
    by_contra hnot
    have hle := hmin_q (Set.mem_univ qBar)
    change (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r ≤ _ at hle
    rw [htop_out q hnot, top_le_iff] at hle
    exact hfin_qBar hle
  exact huniq_ereal_env q hq_env fun z hz ↦ hmin_q (Set.mem_univ z)

/-- Existence of an optimal primal pair `(xBar, tBar)` when `X_set` is nonempty and compact. -/
theorem exists_isMinOn_bregmanCVaR_of_compact {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_ne : X_set.Nonempty) (hX_comp : IsCompact X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_cont : ∀ i, ContinuousOn (fun x ↦ F x i) X_set) :
    ∃ xBar ∈ X_set, ∃ tBar : ℝ,
      IsMinOn (fun x ↦ bregmanCVaR p α γ r (F x)) X_set xBar ∧
      IsMinOn (bregmanCVaRObj p α γ r (F xBar)) Set.univ tBar ∧
      ∑ i, qUpdateMap p α γ r F xBar tBar i = 1 := by
  have hr_int := cvarEnvelopeInt_subset_interior_cvarBox p α hr
  have hlsc : LowerSemicontinuousOn (fun x ↦ bregmanCVaR p α γ r (F x)) X_set := by
    intro x₀ hx₀ c hc
    obtain ⟨_, ⟨_, _, _, _, hgx₀, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr_int (F x₀)
    obtain ⟨q₀, hq₀_env, hq₀_val⟩ := hgx₀.1
    dsimp only at hq₀_val
    have hc' : c < discreteExpectation q₀ (F x₀) - γ⁻¹ * fermiDiracDiv p α q₀ r := by
      rwa [hq₀_val]
    have hcont := continuousOn_cvarLagrangian_left (r := r) (γ := γ) (p := p) (α := α) hF_cont q₀
      x₀ hx₀
    filter_upwards [hcont.eventually (Ioi_mem_nhds hc'), self_mem_nhdsWithin] with x hx_lt hx_X
    obtain ⟨_, ⟨_, _, _, _, hgx, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr_int (F x)
    exact hx_lt.trans_le (hgx.2 ⟨q₀, hq₀_env, rfl⟩)
  obtain ⟨xBar, hxBar, hxBar_min⟩ := hlsc.exists_isMinOn hX_ne hX_comp
  obtain ⟨tBar, ⟨htBar_min, _, htBar_sum, _, _, _⟩, _⟩ :=
    bregmanCVaR_optimality hp hα hγ hr_int (F xBar)
  refine ⟨xBar, hxBar, tBar, hxBar_min, htBar_min, ?_⟩
  rw [qUpdateMap_eq_fermiDiracSigmoid]
  exact htBar_sum

/-! ### Section 3: Block Bregman Step (`cor:BlockBregmanStep`) and `ProxUpdate` -/

/-- Additive constant associated with the active block `B` in the block Bregman CVaR identity. -/
noncomputable def blockBregmanConst {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n)) : ℝ :=
  (1 / (γ * (1 - α))) *
    ∑ i ∈ B, p i * Real.log ((p i / (1 - α) - r i) / (p i / (1 - α)))

/-- Definitional unfolding of `blockBregmanConst`. -/
theorem blockBregmanConst_def {n : ℕ} (p : Fin n → ℝ) (α γ : ℝ)
    (r : EuclideanSpace ℝ (Fin n)) (B : Finset (Fin n)) :
    blockBregmanConst p α γ r B =
      (1 / (γ * (1 - α))) *
        ∑ i ∈ B, p i * Real.log ((p i / (1 - α) - r i) / (p i / (1 - α))) := by rfl

private lemma block_coord_residual {u r₀ q₀ γ z : ℝ} (hu : 0 < u) (hr : r₀ ∈ Set.Ioo 0 u)
    (hq : q₀ ∈ Set.Icc 0 u) (hγ : 0 < γ) :
    let a := Real.log (r₀ / (u - r₀))
    let qStar := u * (Real.exp (a + γ * z) / (1 + Real.exp (a + γ * z)))
    ((1 / γ) * u * Real.log (1 + Real.exp (a + γ * z)) +
        (1 / γ) * u * Real.log ((u - r₀) / u)) -
      (q₀ * z - γ⁻¹ * fermiDiracDivComp u q₀ r₀) =
      γ⁻¹ * fermiDiracDivComp u q₀ qStar := by
  intro a qStar
  have hur : 0 < u - r₀ := sub_pos.mpr hr.2
  set w := a + γ * z
  set e := Real.exp w
  have he : 0 < e := Real.exp_pos _
  have h1e : 0 < 1 + e := by positivity
  have hqStar_int : qStar ∈ Set.Ioo 0 u := by
    refine ⟨mul_pos hu (div_pos he h1e), ?_⟩
    have : e / (1 + e) < 1 := (div_lt_one h1e).mpr (by linarith)
    nlinarith
  have hqStar_sub : u - qStar = u / (1 + e) := by
    dsimp only [qStar]; field_simp [h1e.ne']; ring
  have hqStar_log : Real.log (qStar / (u - qStar)) = w := by
    have hquot : qStar / (u - qStar) = e := by
      rw [hqStar_sub]; dsimp only [qStar, e, w]; field_simp [hu.ne', h1e.ne']
    rw [hquot, Real.log_exp]
  set K := u / ((u - r₀) * (1 + e))
  have hK : 0 < K := div_pos hu (mul_pos hur h1e)
  have hqStar_div_r : qStar / r₀ = K * Real.exp (γ * z) := by
    have ha_exp : Real.exp a = r₀ / (u - r₀) := Real.exp_log (div_pos hr.1 hur)
    dsimp only [qStar, K]; rw [show e = Real.exp (a + γ * z) from rfl, Real.exp_add, ha_exp]
    field_simp [hr.1.ne', hur.ne', h1e.ne']
  have hsub_div : (u - qStar) / (u - r₀) = K := by
    rw [hqStar_sub]; dsimp only [K]; field_simp [hur.ne', h1e.ne']
  have hlogK : Real.log K = -Real.log ((u - r₀) / u) - Real.log (1 + e) := by
    dsimp only [K]
    rw [Real.log_div hu.ne' (mul_pos hur h1e).ne', Real.log_mul hur.ne' h1e.ne',
      Real.log_div hur.ne' hu.ne']; ring
  have hval : qStar * z - γ⁻¹ * fermiDiracDivComp u qStar r₀ =
      (1 / γ) * u * Real.log (1 + e) + (1 / γ) * u * Real.log ((u - r₀) / u) := by
    rw [fermiDiracDivComp_def, hqStar_div_r, hsub_div,
      Real.log_mul hK.ne' (Real.exp_pos _).ne', Real.log_exp, hlogK]
    field_simp [hγ.ne']; ring
  have h3 : fermiDiracDivComp u q₀ r₀ =
      fermiDiracDivComp u q₀ qStar + fermiDiracDivComp u qStar r₀ +
        (Real.log (qStar / (u - qStar)) - a) * (q₀ - qStar) := by
    rw [fermiDiracDivComp_eq_tangent hq hr, fermiDiracDivComp_eq_tangent hq hqStar_int,
      fermiDiracDivComp_eq_tangent ⟨hqStar_int.1.le, hqStar_int.2.le⟩ hr]
    dsimp only [a]; ring
  rw [hqStar_log] at h3
  have hwa : w - a = γ * z := by dsimp only [w]; ring
  rw [hwa] at h3
  rw [← hval, h3]
  field_simp [hγ.ne']
  ring

private lemma qBlockUpdateMap_mem_interior_cvarBox {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) {r : EuclideanSpace ℝ (Fin n)}
    (hr : r ∈ interior (cvarBox p α)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    qBlockUpdateMap p α γ r B F x t ∈ interior (cvarBox p α) := by
  rw [interior_cvarBox] at hr ⊢
  intro i
  rw [qBlockUpdateMap_apply]
  split_ifs with hi
  · rw [qUpdateMap_eq_fermiDiracSigmoid]
    have hsig := fermiDiracSigmoid_mem_interior_cvarBox hp hα
      (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun j ↦ F x j - t))
    rw [interior_cvarBox] at hsig
    exact hsig i
  · exact hr i

/-- Exact block Bregman residual identity on `cvarBlockSlice p α r B`: the gap between
`blockSubproblemObj p α γ r B F x t + blockBregmanConst p α γ r B` and the dual regularized
objective at any `q ∈ cvarBlockSlice p α r B` equals `γ⁻¹ * fermiDiracDiv p α q qHat`. -/
theorem blockSubproblemObj_sub_obj_eq_div {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ interior (cvarBox p α)) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ)
    {q : EuclideanSpace ℝ (Fin n)} (hq : q ∈ cvarBlockSlice p α r B) :
    (blockSubproblemObj p α γ r B F x t + blockBregmanConst p α γ r B) -
      (discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r) =
      γ⁻¹ * fermiDiracDiv p α q (qBlockUpdateMap p α γ r B F x t) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hrb := interior_cvarBox p α ▸ hr
  have hr_ne : ∀ i, r i ≠ 0 := fun i ↦ (hrb i).1.ne'
  have hq_env := (mem_cvarBlockSlice_iff.mp hq).1
  have hq_out := (mem_cvarBlockSlice_iff.mp hq).2
  have hq_box := (mem_cvarEnvelope_iff.mp hq_env).1
  have hq_sum := (mem_cvarEnvelope_iff.mp hq_env).2
  have hshift : discreteExpectation q (F x) = t + ∑ i : Fin n, q i * (F x i - t) := by
    simp only [discreteExpectation_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hq_sum, one_mul]; ring
  rw [blockSubproblemObj_eq_sum hr_ne B F x t, blockBregmanConst_def, hshift, fermiDiracDiv_def,
    fermiDiracDiv_def]
  have hscale : ∀ f : Fin n → ℝ,
      (1 / (γ * (1 - α))) * ∑ i ∈ B, p i * f i =
        ∑ i ∈ B, (1 / γ) * (p i / (1 - α)) * f i := fun f ↦ by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by field_simp [hγ.ne', h1α.ne']
  rw [hscale, hscale]
  have hsplit_q : ∑ i : Fin n, q i * (F x i - t) =
      (∑ i ∈ B, q i * (F x i - t)) + ∑ i ∈ Bᶜ, q i * (F x i - t) :=
    (Finset.sum_add_sum_compl B _).symm
  have hsplit_dr : ∑ i : Fin n, fermiDiracDivComp (p i / (1 - α)) (q i) (r i) =
      (∑ i ∈ B, fermiDiracDivComp (p i / (1 - α)) (q i) (r i)) +
        ∑ i ∈ Bᶜ, fermiDiracDivComp (p i / (1 - α)) (q i) (r i) :=
    (Finset.sum_add_sum_compl B _).symm
  have hsplit_dq : ∑ i : Fin n,
      fermiDiracDivComp (p i / (1 - α)) (q i) (qBlockUpdateMap p α γ r B F x t i) =
      (∑ i ∈ B, fermiDiracDivComp (p i / (1 - α)) (q i) (qBlockUpdateMap p α γ r B F x t i)) +
        ∑ i ∈ Bᶜ, fermiDiracDivComp (p i / (1 - α)) (q i) (qBlockUpdateMap p α γ r B F x t i) :=
    (Finset.sum_add_sum_compl B _).symm
  have hBc_q : ∑ i ∈ Bᶜ, q i * (F x i - t) = ∑ i ∈ Bᶜ, r i * (F x i - t) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hq_out i (Finset.mem_compl.mp hi)]
  have hBc_dr : ∑ i ∈ Bᶜ, fermiDiracDivComp (p i / (1 - α)) (q i) (r i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [hq_out i (Finset.mem_compl.mp hi)]
      exact (fermiDiracDivComp_eq_zero_iff (hq_out i (Finset.mem_compl.mp hi) ▸ hq_box i)
        (hrb i)).mpr rfl
  have hBc_dq : ∑ i ∈ Bᶜ,
      fermiDiracDivComp (p i / (1 - α)) (q i) (qBlockUpdateMap p α γ r B F x t i) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hni := Finset.mem_compl.mp hi
      rw [hq_out i hni, qBlockUpdateMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hni]
      exact (fermiDiracDivComp_eq_zero_iff (hq_out i hni ▸ hq_box i) (hrb i)).mpr rfl
  rw [hsplit_q, hsplit_dr, hsplit_dq, hBc_q, hBc_dr, hBc_dq, add_zero, add_zero]
  have hB_sum :
      ∑ i ∈ B, (1 / γ) * (p i / (1 - α)) * logexpComp p α γ r F x t i +
        ∑ i ∈ B, (1 / γ) * (p i / (1 - α)) *
          Real.log ((p i / (1 - α) - r i) / (p i / (1 - α))) -
        (∑ i ∈ B, q i * (F x i - t) -
          γ⁻¹ * ∑ i ∈ B, fermiDiracDivComp (p i / (1 - α)) (q i) (r i)) =
      γ⁻¹ * ∑ i ∈ B,
        fermiDiracDivComp (p i / (1 - α)) (q i) (qBlockUpdateMap p α γ r B F x t i) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hci := block_coord_residual (div_pos (hp i) h1α) (hrb i) (hq_box i) hγ (z := F x i - t)
    dsimp only at hci
    rw [logexpComp_def, fermiDiracGrad_apply, qBlockUpdateMap_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hi h, qUpdateMap_apply, fermiDiracGrad_apply]
    exact hci
  linarith

/-- Existence and uniqueness of the block normalizing multiplier `tHat : ℝ` for any nonempty
block `B` and `r ∈ cvarEnvelopeInt p α`. -/
theorem existsUnique_sum_qBlockUpdateMap_eq_one {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {B : Finset (Fin n)} (hB : B.Nonempty)
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃! tHat : ℝ, ∑ i : Fin n, qBlockUpdateMap p α γ r B F x tHat i = 1 := by
  have hp' := isPositiveProbVec_iff.mp hp
  have hr' := mem_cvarEnvelopeInt_iff.mp hr
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  let S : ℝ → ℝ := fun t ↦ ∑ i ∈ B, qUpdateMap p α γ r F x t i
  have hsum_iff : ∀ t : ℝ,
      (∑ i : Fin n, qBlockUpdateMap p α γ r B F x t i = 1) ↔ S t = ∑ i ∈ B, r i := fun t ↦ by
    have h1 : ∑ i : Fin n, qBlockUpdateMap p α γ r B F x t i = S t + ∑ i ∈ Bᶜ, r i := by
      rw [← Finset.sum_add_sum_compl B]
      congr 1
      · exact Finset.sum_congr rfl fun i hi ↦ by
          rw [qBlockUpdateMap_apply, ite_eq_left_iff.mpr fun h ↦ absurd hi h]
      · exact Finset.sum_congr rfl fun i hi ↦ by
          rw [qBlockUpdateMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_compl.mp hi)]
    have h2 : ∑ i ∈ B, r i + ∑ i ∈ Bᶜ, r i = 1 := by
      rw [Finset.sum_add_sum_compl, hr'.2]
    rw [h1]; constructor <;> intro h <;> linarith
  have hS_eq : ∀ t, S t = ∑ i ∈ B, (p i / (1 - α)) *
      (1 - (1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)))⁻¹) := fun t ↦
    Finset.sum_congr rfl fun i _ ↦ by
      rw [qUpdateMap_apply]
      have h1e : 0 < 1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)) := by positivity
      field_simp [h1e.ne']; ring
  have hS_anti : StrictAnti S := fun t₁ t₂ ht ↦ by
    rw [hS_eq t₁, hS_eq t₂]
    refine Finset.sum_lt_sum_of_nonempty hB fun i _ ↦ ?_
    have harg : fermiDiracGrad p α r i + γ * (F x i - t₂) <
        fermiDiracGrad p α r i + γ * (F x i - t₁) := by nlinarith
    have hinv := inv_strictAnti₀ (by positivity)
      (by linarith [Real.exp_lt_exp.mpr harg] :
        1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t₂)) <
        1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t₁)))
    exact mul_lt_mul_of_pos_left (by linarith) (div_pos (hp'.1 i) h1α)
  have hS_cont : Continuous S := by
    rw [show S = fun t ↦ ∑ i ∈ B, (p i / (1 - α)) *
        (1 - (1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)))⁻¹) from funext hS_eq]
    exact continuous_finsetSum B fun i _ ↦ continuous_const.mul
      (continuous_const.sub (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity))
  have hlin : ∀ i : Fin n, (fun t : ℝ ↦ fermiDiracGrad p α r i + γ * (F x i - t)) =
      fun t ↦ (fermiDiracGrad p α r i + γ * F x i) + (-γ) * t := fun i ↦ funext fun _ ↦ by ring
  have hS_top : Tendsto S atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i ∈ B, 0 by simp]
    refine tendsto_finsetSum B fun i _ ↦ ?_
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)))
        atTop (𝓝 0) := Real.tendsto_exp_atBot.comp (hlin i ▸ tendsto_const_nhds.add_atBot
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ)))
    have hfrac : Tendsto (fun t : ℝ ↦
        Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)) /
          (1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)))) atTop (𝓝 0) :=
      zero_div (1 + 0 : ℝ) ▸ hlim.div ((tendsto_const_nhds (x := (1 : ℝ))).add hlim) (by norm_num)
    simpa only [qUpdateMap_apply, mul_zero] using
      (tendsto_const_nhds (x := p i / (1 - α))).mul hfrac
  have hS_bot : Tendsto S atBot (𝓝 (∑ i ∈ B, p i / (1 - α))) := by
    rw [show S = fun t ↦ ∑ i ∈ B, (p i / (1 - α)) *
        (1 - (1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)))⁻¹) from funext hS_eq]
    refine tendsto_finsetSum B fun i _ ↦ ?_
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)))
        atBot atTop := Real.tendsto_exp_atTop.comp (hlin i ▸ tendsto_const_nhds.add_atTop
      (tendsto_id.const_mul_atBot_of_neg (neg_lt_zero.mpr hγ)))
    have hinv : Tendsto (fun t : ℝ ↦
        (1 + Real.exp (fermiDiracGrad p α r i + γ * (F x i - t)))⁻¹) atBot (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_const_nhds.add_atTop hlim)
    simpa only [sub_zero, mul_one] using
      (tendsto_const_nhds (x := p i / (1 - α))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hinv)
  have hmass_pos : 0 < ∑ i ∈ B, r i := Finset.sum_pos (fun i _ ↦ (hr'.1 i).1) hB
  have hmass_lt : ∑ i ∈ B, r i < ∑ i ∈ B, p i / (1 - α) :=
    Finset.sum_lt_sum_of_nonempty hB fun i _ ↦ (hr'.1 i).2
  obtain ⟨A, hA⟩ := (hS_bot.eventually (Ioi_mem_nhds hmass_lt)).exists_forall_of_atBot
  obtain ⟨C, hC⟩ := (hS_top.eventually (Iio_mem_nhds hmass_pos)).exists_forall_of_atTop
  let a := min A C - 1; let b := max A C + 1
  obtain ⟨tHat, _, htHat⟩ := intermediate_value_Icc'
    (by dsimp only [a, b]; linarith [min_le_left A C, le_max_left A C] : a ≤ b)
    hS_cont.continuousOn
    ⟨(hC b (by dsimp only [b]; linarith [le_max_right A C])).le,
      (hA a (by dsimp only [a]; linarith [min_le_left A C])).le⟩
  exact ⟨tHat, (hsum_iff tHat).mpr htHat,
    fun t ht ↦ hS_anti.injective (((hsum_iff t).mp ht).trans htHat.symm)⟩

/-- Optimality and dual characterization of the block-Bregman epi-smoothed CVaR
`blockBregmanCVaR` (`eq:block_epi_cvar`). -/
theorem blockBregmanCVaR_optimality {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {B : Finset (Fin n)} (hB : B.Nonempty)
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∃! tHat : ℝ,
      IsMinOn (blockSubproblemObj p α γ r B F x) Set.univ tHat ∧
      blockBregmanCVaR p α γ r B F x = blockSubproblemObj p α γ r B F x tHat ∧
      (∑ i : Fin n, qBlockUpdateMap p α γ r B F x tHat i = 1) ∧
      qBlockUpdateMap p α γ r B F x tHat ∈ cvarEnvelopeInt p α ∧
      qBlockUpdateMap p α γ r B F x tHat ∈ cvarBlockSlice p α r B ∧
      IsGreatest ((fun q ↦ discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r) ''
        cvarBlockSlice p α r B) (blockBregmanCVaR p α γ r B F x + blockBregmanConst p α γ r B) ∧
      (∀ q ∈ cvarBlockSlice p α r B,
        discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r =
          blockBregmanCVaR p α γ r B F x + blockBregmanConst p α γ r B →
            q = qBlockUpdateMap p α γ r B F x tHat) := by
  have hp' := isPositiveProbVec_iff.mp hp
  have hr_int := cvarEnvelopeInt_subset_interior_cvarBox p α hr
  obtain ⟨tHat, htHat_sum, htHat_uniq⟩ :=
    existsUnique_sum_qBlockUpdateMap_eq_one hp hα hγ hr hB F x
  let qHat := qBlockUpdateMap p α γ r B F x tHat
  have hqHat_int : qHat ∈ interior (cvarBox p α) :=
    qBlockUpdateMap_mem_interior_cvarBox hp'.1 hα hr_int B F x tHat
  have hqHat_envInt : qHat ∈ cvarEnvelopeInt p α :=
    mem_cvarEnvelopeInt_iff_interior.mpr ⟨hqHat_int, htHat_sum⟩
  have hqHat_slice : qHat ∈ cvarBlockSlice p α r B :=
    mem_cvarBlockSlice_iff.mpr ⟨cvarEnvelopeInt_subset_cvarEnvelope p α hqHat_envInt, fun i hi ↦ by
      rw [qBlockUpdateMap_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hi]⟩
  have hval_qHat : blockSubproblemObj p α γ r B F x tHat + blockBregmanConst p α γ r B =
      discreteExpectation qHat (F x) - γ⁻¹ * fermiDiracDiv p α qHat r := by
    have hdiff := blockSubproblemObj_sub_obj_eq_div hp'.1 hα hγ hr_int B F x tHat hqHat_slice
    rw [(fermiDiracDiv_eq_zero_iff (interior_subset hqHat_int) hqHat_int).mpr rfl,
      mul_zero] at hdiff
    linarith
  have hmin_le : ∀ t : ℝ,
      blockSubproblemObj p α γ r B F x tHat ≤ blockSubproblemObj p α γ r B F x t := fun t ↦ by
    have hdiff := blockSubproblemObj_sub_obj_eq_div hp'.1 hα hγ hr_int B F x t hqHat_slice
    have hnn := mul_nonneg (inv_nonneg.mpr hγ.le)
      (fermiDiracDiv_nonneg (interior_subset hqHat_int)
        (qBlockUpdateMap_mem_interior_cvarBox (γ := γ) hp'.1 hα hr_int B F x t))
    linarith
  have hcvar_eq : blockBregmanCVaR p α γ r B F x = blockSubproblemObj p α γ r B F x tHat :=
    blockBregmanCVaR_def p α γ r B F x ▸
      IsLeast.csInf_eq ⟨⟨tHat, rfl⟩, by rintro _ ⟨t, rfl⟩; exact hmin_le t⟩
  have hgreat : IsGreatest
      ((fun q ↦ discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r) ''
        cvarBlockSlice p α r B)
      (blockBregmanCVaR p α γ r B F x + blockBregmanConst p α γ r B) :=
    ⟨⟨qHat, hqHat_slice, by rw [hcvar_eq, hval_qHat]⟩, by
      rintro _ ⟨q, hq, rfl⟩
      have hdiff := blockSubproblemObj_sub_obj_eq_div hp'.1 hα hγ hr_int B F x tHat hq
      have hnn := mul_nonneg (inv_nonneg.mpr hγ.le)
        (fermiDiracDiv_nonneg (cvarEnvelope_subset_cvarBox p α (mem_cvarBlockSlice_iff.mp hq).1)
          hqHat_int)
      linarith⟩
  have huniq_q : ∀ q ∈ cvarBlockSlice p α r B,
      discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r =
        blockBregmanCVaR p α γ r B F x + blockBregmanConst p α γ r B → q = qHat :=
    fun q hq heq ↦ by
      have hdiff := blockSubproblemObj_sub_obj_eq_div hp'.1 hα hγ hr_int B F x tHat hq
      rw [← hcvar_eq, heq, sub_self, zero_eq_mul] at hdiff
      exact (fermiDiracDiv_eq_zero_iff
        (cvarEnvelope_subset_cvarBox p α (mem_cvarBlockSlice_iff.mp hq).1) hqHat_int).mp
        (hdiff.resolve_left (inv_ne_zero hγ.ne'))
  exact ⟨tHat, ⟨fun t _ ↦ hmin_le t, hcvar_eq, htHat_sum, hqHat_envInt, hqHat_slice, hgreat,
    huniq_q⟩, fun t ⟨_, _, htsum, _, _, _, _⟩ ↦ htHat_uniq t htsum⟩

/-- Equivalence characterizing `IsMinOn (blockSubproblemObj p α γ r B F x) Set.univ t` via the
unit-sum condition. -/
theorem isMinOn_blockSubproblemObj_iff {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {B : Finset (Fin n)} (hB : B.Nonempty)
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    IsMinOn (blockSubproblemObj p α γ r B F x) Set.univ t ↔
      ∑ i : Fin n, qBlockUpdateMap p α γ r B F x t i = 1 := by
  have hp' := isPositiveProbVec_iff.mp hp
  have hr_int := cvarEnvelopeInt_subset_interior_cvarBox p α hr
  obtain ⟨tHat, ⟨hmin, _, hsum, _, hslice, _, _⟩, _⟩ :=
    blockBregmanCVaR_optimality hp hα hγ hr hB F x
  refine ⟨fun ht_min ↦ ?_, fun htsum ↦ ?_⟩
  · have heq : blockSubproblemObj p α γ r B F x t = blockSubproblemObj p α γ r B F x tHat :=
      le_antisymm (ht_min (Set.mem_univ tHat)) (hmin (Set.mem_univ t))
    have hdiff_t := blockSubproblemObj_sub_obj_eq_div hp'.1 hα hγ hr_int B F x t hslice
    have hdiff_h := blockSubproblemObj_sub_obj_eq_div hp'.1 hα hγ hr_int B F x tHat hslice
    have hqHat_int : qBlockUpdateMap p α γ r B F x tHat ∈ interior (cvarBox p α) :=
      qBlockUpdateMap_mem_interior_cvarBox hp'.1 hα hr_int B F x tHat
    rw [(fermiDiracDiv_eq_zero_iff (interior_subset hqHat_int) hqHat_int).mpr rfl,
      mul_zero] at hdiff_h
    have hmul : γ⁻¹ * fermiDiracDiv p α (qBlockUpdateMap p α γ r B F x tHat)
        (qBlockUpdateMap p α γ r B F x t) = 0 := by linarith
    have hq_eq := (fermiDiracDiv_eq_zero_iff (interior_subset hqHat_int)
      (qBlockUpdateMap_mem_interior_cvarBox hp'.1 hα hr_int B F x t)).mp
      ((mul_eq_zero.mp hmul).resolve_left (inv_ne_zero hγ.ne'))
    simpa only [← hq_eq] using hsum
  · obtain ⟨_, _, ht'_uniq⟩ := existsUnique_sum_qBlockUpdateMap_eq_one hp hα hγ hr hB F x
    rw [(ht'_uniq t htsum).trans (ht'_uniq tHat hsum).symm]
    exact hmin

/-- Dual representation of `blockBregmanCVaR` over the block feasible slice
`cvarBlockSlice p α r B` (`eq:block_epi_cvar`). -/
theorem blockBregmanCVaR_eq_sSup {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {B : Finset (Fin n)} (hB : B.Nonempty)
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    blockBregmanCVaR p α γ r B F x + blockBregmanConst p α γ r B =
      sSup ((fun q ↦ discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r) ''
        cvarBlockSlice p α r B) :=
  let ⟨_, ⟨_, _, _, _, _, hgreat, _⟩, _⟩ := blockBregmanCVaR_optimality hp hα hγ hr hB F x
  hgreat.csSup_eq.symm

/-- Block Bregman step for CVaR (`cor:BlockBregmanStep`, `eq:Prox_Formula_block`,
`eq:Prox_RegularizedSubproblem_block`): if `(xHat, tHat)` minimizes `blockSubproblemObj` on
`X_set × ℝ`, then `qHat := qBlockUpdateMap p α γ r B F xHat tHat` lies in
`cvarEnvelopeInt p α ∩ cvarBlockSlice p α r B`, preserves the block mass
`∑ i ∈ B, qHat i = ∑ i ∈ B, r i`, and uniquely minimizes `(γ : EReal) * dualObjective X_set F q +
bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r` over `cvarBlockSlice p α r B`. -/
theorem cor_blockBregmanStep {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : IsPositiveProbVec p) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    {B : Finset (Fin n)} (hB : B.Nonempty)
    {X_set : Set (EuclideanSpace ℝ (Fin d))} (hX_conv : Convex ℝ X_set)
    {F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ}
    (hF_conv : ∀ i, ConvexOn ℝ X_set (fun x ↦ F x i))
    {xHat : EuclideanSpace ℝ (Fin d)} (hxHat : xHat ∈ X_set) {tHat : ℝ}
    (hmin_xt : ∀ x ∈ X_set, ∀ t : ℝ,
      blockSubproblemObj p α γ r B F xHat tHat ≤ blockSubproblemObj p α γ r B F x t) :
    let qHat := qBlockUpdateMap p α γ r B F xHat tHat
    qHat ∈ cvarEnvelopeInt p α ∩ cvarBlockSlice p α r B ∧
    ∑ i ∈ B, qHat i = ∑ i ∈ B, r i ∧
    (∀ x ∈ X_set, discreteExpectation qHat (F xHat) ≤ discreteExpectation qHat (F x)) ∧
    IsMinOn (fun q ↦ (γ : EReal) * dualObjective X_set F q +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) q r)
      (cvarBlockSlice p α r B) qHat ∧
    (∀ q ∈ cvarBlockSlice p α r B,
      IsMinOn (fun z ↦ (γ : EReal) * dualObjective X_set F z +
        bregmanDivEReal (cvarBox p α) (fermiDiracEReal p α) z r)
        (cvarBlockSlice p α r B) q → q = qHat) := by
  intro qHat
  have hr_int := cvarEnvelopeInt_subset_interior_cvarBox p α hr
  have htHat_min : IsMinOn (blockSubproblemObj p α γ r B F xHat) Set.univ tHat :=
    fun t _ ↦ hmin_xt xHat hxHat t
  have htHat_sum : ∑ i : Fin n, qHat i = 1 :=
    (isMinOn_blockSubproblemObj_iff hp hα hγ hr hB F xHat tHat).mp htHat_min
  obtain ⟨tStar, ⟨_, hcvar_eq, hsum_star, hqStar_envInt, hqStar_slice, hgreat, huniq_q⟩, _⟩ :=
    blockBregmanCVaR_optimality hp hα hγ hr hB F xHat
  obtain ⟨_, _, ht_uniq⟩ := existsUnique_sum_qBlockUpdateMap_eq_one hp hα hγ hr hB F xHat
  have ht_eq : tHat = tStar := (ht_uniq tHat htHat_sum).trans (ht_uniq tStar hsum_star).symm
  have hqHat_eq : qHat = qBlockUpdateMap p α γ r B F xHat tStar := by
    dsimp only [qHat]; rw [ht_eq]
  have hqHat_envInt : qHat ∈ cvarEnvelopeInt p α := hqHat_eq ▸ hqStar_envInt
  have hqHat_slice : qHat ∈ cvarBlockSlice p α r B := hqHat_eq ▸ hqStar_slice
  have hmass : ∑ i ∈ B, qHat i = ∑ i ∈ B, r i := by
    have h1 : ∑ i ∈ B, qHat i + ∑ i ∈ Bᶜ, qHat i = 1 := by
      rw [Finset.sum_add_sum_compl, htHat_sum]
    have h2 : ∑ i ∈ B, r i + ∑ i ∈ Bᶜ, r i = 1 := by
      rw [Finset.sum_add_sum_compl, (mem_cvarEnvelopeInt_iff.mp hr).2]
    have h3 : ∑ i ∈ Bᶜ, qHat i = ∑ i ∈ Bᶜ, r i := Finset.sum_congr rfl fun i hi ↦
      (mem_cvarBlockSlice_iff.mp hqHat_slice).2 i (Finset.mem_compl.mp hi)
    linarith
  have hval_qHat : discreteExpectation qHat (F xHat) - γ⁻¹ * fermiDiracDiv p α qHat r =
      blockBregmanCVaR p α γ r B F xHat + blockBregmanConst p α γ r B := by
    obtain ⟨q₀, hq₀_slice, hq₀_eq⟩ := hgreat.1
    dsimp only at hq₀_eq
    rw [huniq_q q₀ hq₀_slice hq₀_eq] at hq₀_eq
    exact hqHat_eq.symm ▸ hq₀_eq
  have hmax : ∀ q ∈ cvarBlockSlice p α r B,
      discreteExpectation q (F xHat) - γ⁻¹ * fermiDiracDiv p α q r ≤
        discreteExpectation qHat (F xHat) - γ⁻¹ * fermiDiracDiv p α qHat r := fun q hq ↦ by
    rw [hval_qHat]; exact hgreat.2 ⟨q, hq, rfl⟩
  have huniq : ∀ q ∈ cvarBlockSlice p α r B,
      discreteExpectation q (F xHat) - γ⁻¹ * fermiDiracDiv p α q r =
        discreteExpectation qHat (F xHat) - γ⁻¹ * fermiDiracDiv p α qHat r → q = qHat :=
    fun q hq heq ↦ by rw [hval_qHat] at heq; exact (huniq_q q hq heq).trans hqHat_eq.symm
  have hxHat_min_cvar : ∀ x ∈ X_set,
      blockBregmanCVaR p α γ r B F xHat ≤ blockBregmanCVaR p α γ r B F x := by
    intro x hx
    obtain ⟨tx, ⟨_, hcvar_x, _, _, _, _, _⟩, _⟩ := blockBregmanCVaR_optimality hp hα hγ hr hB F x
    rw [hcvar_eq, ← ht_eq, hcvar_x]
    exact hmin_xt x hx tx
  have hforall : ∀ x ∈ X_set, ∃ q ∈ cvarBlockSlice p α r B,
      discreteExpectation qHat (F xHat) - γ⁻¹ * fermiDiracDiv p α qHat r ≤
        discreteExpectation q (F x) - γ⁻¹ * fermiDiracDiv p α q r := by
    intro x hx
    obtain ⟨_, ⟨_, _, _, _, _, hgx, _⟩, _⟩ := blockBregmanCVaR_optimality hp hα hγ hr hB F x
    obtain ⟨q, hq_slice, hq_val⟩ := hgx.1
    dsimp only at hq_val
    exact ⟨q, hq_slice, by rw [hval_qHat, hq_val]; linarith [hxHat_min_cvar x hx]⟩
  obtain ⟨hxHat_min_q, _, hmin_ereal, _, huniq_ereal⟩ :=
    cvar_minimax_saddle_on_slice hγ hr_int hX_conv hF_conv
      ⟨qHat, hqHat_slice⟩ (convex_cvarBlockSlice p α r B) (isCompact_cvarBlockSlice p α r B)
      (fun _ hq ↦ (mem_cvarBlockSlice_iff.mp hq).1) hxHat hqHat_slice hforall hmax huniq
  exact ⟨⟨hqHat_envInt, hqHat_slice⟩, hmass, hxHat_min_q, hmin_ereal, huniq_ereal⟩

/-- Equivalence of the logit-space block update `ProxUpdate` (`alg:block_prox_update`) with
`qBlockUpdateMap`: shifting active logits by `γ * F_i(x) + t'` so that the block sigmoid sum
matches `∑ i ∈ B, r i` produces `qBlockUpdateMap p α γ r B F x (-t' / γ)` while preserving the
logit invariant `qNew = fermiDiracSigmoid p α sNew`. -/
theorem proxUpdate_logit_equiv {n d : ℕ} {p : Fin n → ℝ} {α γ : ℝ}
    (hp : ∀ i, 0 < p i) (hα : α ∈ Set.Ioo 0 1) (hγ : 0 < γ)
    {s r : EuclideanSpace ℝ (Fin n)} (hr : r ∈ cvarEnvelopeInt p α)
    (hsr : r = fermiDiracSigmoid p α s) (B : Finset (Fin n))
    (F : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (x : EuclideanSpace ℝ (Fin d)) {t' : ℝ}
    (ht' : ∑ i ∈ B,
      fermiDiracSigmoid p α (WithLp.toLp 2 (fun j ↦ s j + γ * F x j + t')) i =
      ∑ i ∈ B, r i) :
    let sNew : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ if i ∈ B then s i + γ * F x i + t' else s i)
    let qNew : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun i ↦ if i ∈ B then fermiDiracSigmoid p α sNew i else r i)
    qNew = qBlockUpdateMap p α γ r B F x (-t' / γ) ∧
    qNew = fermiDiracSigmoid p α sNew ∧
    ∑ i : Fin n, qNew i = 1 ∧
    qNew ∈ cvarEnvelopeInt p α ∩ cvarBlockSlice p α r B := by
  intro sNew qNew
  have hs_grad : s = fermiDiracGrad p α r := by
    rw [hsr, fermiDiracGrad_comp_sigmoid hp hα]
  have hqNew_eq : qNew = qBlockUpdateMap p α γ r B F x (-t' / γ) := by
    ext i
    simp only [qNew, qBlockUpdateMap_apply]
    split_ifs with hi
    · simp only [sNew, fermiDiracSigmoid_apply, qUpdateMap_apply, ite_eq_left_iff.mpr
        fun h ↦ absurd hi h, ← hs_grad]
      have harg : s i + γ * F x i + t' = s i + γ * (F x i - -t' / γ) := by
        field_simp [hγ.ne']; ring
      rw [harg]
    · rfl
  have hqNew_sig : qNew = fermiDiracSigmoid p α sNew := by
    ext i
    simp only [qNew, sNew, fermiDiracSigmoid_apply]
    split_ifs with hi
    · rfl
    · rw [hsr, fermiDiracSigmoid_apply]
  have hqNew_sum : ∑ i : Fin n, qNew i = 1 := by
    rw [← Finset.sum_add_sum_compl B]
    have hB : ∑ i ∈ B, qNew i = ∑ i ∈ B, r i := by
      rw [← ht']
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp [qNew, sNew, fermiDiracSigmoid_apply, hi]
    have hBc : ∑ i ∈ Bᶜ, qNew i = ∑ i ∈ Bᶜ, r i :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [qNew, Finset.mem_compl.mp hi]
    rw [hB, hBc, Finset.sum_add_sum_compl, (mem_cvarEnvelopeInt_iff.mp hr).2]
  have hqNew_int : qNew ∈ interior (cvarBox p α) := by
    rw [hqNew_sig]
    exact fermiDiracSigmoid_mem_interior_cvarBox hp hα sNew
  have hqNew_envInt : qNew ∈ cvarEnvelopeInt p α :=
    mem_cvarEnvelopeInt_iff_interior.mpr ⟨hqNew_int, hqNew_sum⟩
  have hqNew_slice : qNew ∈ cvarBlockSlice p α r B :=
    mem_cvarBlockSlice_iff.mpr ⟨cvarEnvelopeInt_subset_cvarEnvelope p α hqNew_envInt, fun i hi ↦ by
      simp [qNew, hi]⟩
  exact ⟨hqNew_eq, hqNew_sig, hqNew_sum, ⟨hqNew_envInt, hqNew_slice⟩⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `lem_prox_cvar`,
`bregmanStep_cvar_minimax_saddle`, and `cor_blockBregmanStep` on `n = 2`, `d = 1`, non-singleton
domain `X_set = [0, 1]`, non-constant affine loss `F x = ![x 0, 0]`, `p = r = (1/2, 1/2)`,
`α = 1/2`, `γ = 1`, `xBar = 0`, `tBar = 0`, and `B = Finset.univ`. -/
theorem lem_prox_cvar_nonvacuous :
    ∃ (p : Fin 2 → ℝ) (α γ : ℝ) (r : EuclideanSpace ℝ (Fin 2))
      (B : Finset (Fin 2)) (X_set : Set (EuclideanSpace ℝ (Fin 1)))
      (F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 1)) (tBar : ℝ),
      IsPositiveProbVec p ∧ α ∈ Set.Ioo 0 1 ∧ 0 < γ ∧ r ∈ cvarEnvelopeInt p α ∧
      B.Nonempty ∧ Convex ℝ X_set ∧ (∃ x ∈ X_set, x ≠ xBar) ∧
      (∀ i, ConvexOn ℝ X_set (fun x ↦ F x i)) ∧ xBar ∈ X_set ∧
      IsMinOn (fun x ↦ bregmanCVaR p α γ r (F x)) X_set xBar ∧
      ∑ i : Fin 2, qUpdateMap p α γ r F xBar tBar i = 1 ∧
      (∀ x ∈ X_set, ∀ t : ℝ,
        blockSubproblemObj p α γ r B F xBar tBar ≤ blockSubproblemObj p α γ r B F x t) := by
  let p : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let α : ℝ := 1 / 2
  let γ : ℝ := 1
  let r : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun _ ↦ 1 / 2)
  let B : Finset (Fin 2) := Finset.univ
  let X_set : Set (EuclideanSpace ℝ (Fin 1)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
  let F : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun x ↦ ![x 0, 0]
  let xBar : EuclideanSpace ℝ (Fin 1) := 0
  let tBar : ℝ := 0
  have hp : IsPositiveProbVec p :=
    isPositiveProbVec_iff.mpr ⟨fun _ ↦ by norm_num, by norm_num [p]⟩
  have hα : α ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hγ : 0 < γ := by norm_num
  have hr : r ∈ cvarEnvelopeInt p α := probVec_mem_cvarEnvelopeInt hp hα
  have hX_conv : Convex ℝ X_set := fun x hx y hy a b ha hb hab ↦ by
    simp only [X_set, Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    exact ⟨by nlinarith, by nlinarith⟩
  have hX_nontriv : ∃ x ∈ X_set, x ≠ xBar := by
    refine ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), by simp [X_set], fun h ↦ ?_⟩
    have h0 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) h
    norm_num [xBar] at h0
  have hF_conv : ∀ i : Fin 2, ConvexOn ℝ X_set (fun x ↦ F x i) := fun i ↦ by
    fin_cases i
    · refine ⟨hX_conv, fun x _ y _ a b _ _ _ ↦ ?_⟩
      simp [F]
    · exact convexOn_const 0 hX_conv
  have hxBar : xBar ∈ X_set := by simp [X_set, xBar]
  have hgrad0 : ∀ i : Fin 2, fermiDiracGrad p α r i = 0 := fun i ↦ by
    rw [fermiDiracGrad_apply]
    norm_num [p, α, r]
  have htBar_sum : ∑ i : Fin 2, qUpdateMap p α γ r F xBar tBar i = 1 := by
    rw [Fin.sum_univ_two]
    simp only [qUpdateMap_apply, hgrad0]
    norm_num [p, α, γ, F, xBar, tBar]
  have hF_mono : ∀ x ∈ X_set, ∀ i : Fin 2, F xBar i ≤ F x i := fun x hx i ↦ by
    fin_cases i
    · simpa [F, xBar] using hx.1
    · simp [F]
  have hr_int := cvarEnvelopeInt_subset_interior_cvarBox p α hr
  have hxBar_min : IsMinOn (fun x ↦ bregmanCVaR p α γ r (F x)) X_set xBar := by
    intro x hx
    dsimp only [Set.mem_ofPred_eq]
    obtain ⟨_, ⟨_, _, _, _, hgx0, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr_int (F xBar)
    obtain ⟨_, ⟨_, _, _, _, hgx, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr_int (F x)
    obtain ⟨q₀, hq₀_env, hq₀_eq⟩ := hgx0.1
    dsimp only at hq₀_eq
    have hq₀_nn : ∀ i : Fin 2, 0 ≤ q₀ i := fun i ↦ ((mem_cvarEnvelope_iff.mp hq₀_env).1 i).1
    have hexp_le : discreteExpectation q₀ (F xBar) ≤ discreteExpectation q₀ (F x) := by
      simp only [discreteExpectation_apply]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hF_mono x hx i) (hq₀_nn i)
    have hle := hgx.2 ⟨q₀, hq₀_env, rfl⟩
    dsimp only at hle
    linarith
  have hmin_xt : ∀ x ∈ X_set, ∀ t : ℝ,
      blockSubproblemObj p α γ r B F xBar tBar ≤ blockSubproblemObj p α γ r B F x t := by
    have hobj_eq : ∀ y t, blockSubproblemObj p α γ r B F y t =
        bregmanCVaRObj p α γ r (F y) t - bregmanConst p α γ r := fun y t ↦
      blockSubproblemObj_univ_eq (fun _ ↦ by norm_num [r]) F y t
    intro x hx t
    rw [hobj_eq xBar tBar, hobj_eq x t]
    have htBar_min : IsMinOn (bregmanCVaRObj p α γ r (F xBar)) Set.univ tBar := by
      rw [isMinOn_bregmanCVaRObj_iff hp hα hγ hr_int (F xBar) tBar]
      have hqeq : qUpdateMap p α γ r F xBar tBar =
          fermiDiracSigmoid p α
            (fermiDiracGrad p α r + γ • WithLp.toLp 2 (fun i ↦ F xBar i - tBar)) := by
        ext i; simp [qUpdateMap_apply, fermiDiracSigmoid_apply]
      rw [← hqeq]
      exact htBar_sum
    obtain ⟨tStar, ⟨_, hcvar0, _, _, _, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr_int (F xBar)
    obtain ⟨tx, ⟨htx_min, hcvarx, _, _, _, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr_int (F x)
    have h0_eq : bregmanCVaRObj p α γ r (F xBar) tBar = bregmanCVaR p α γ r (F xBar) := by
      rw [hcvar0]
      exact le_antisymm (htBar_min (Set.mem_univ tStar))
        (by
          obtain ⟨_, ⟨hmin0, _, _, _, _, _⟩, _⟩ := bregmanCVaR_optimality hp hα hγ hr_int (F xBar)
          have := htBar_min (Set.mem_univ tStar)
          have hleast : bregmanCVaR p α γ r (F xBar) ≤ bregmanCVaRObj p α γ r (F xBar) tBar :=
            bregmanCVaR_def p α γ r (F xBar) ▸
              csInf_le (by
                refine ⟨bregmanCVaRObj p α γ r (F xBar) tBar, ?_⟩
                rintro _ ⟨s, rfl⟩
                exact htBar_min (Set.mem_univ s)) ⟨tBar, rfl⟩
          linarith)
    have hx_le : bregmanCVaR p α γ r (F x) ≤ bregmanCVaRObj p α γ r (F x) t := by
      rw [hcvarx]
      exact htx_min (Set.mem_univ t)
    have hbx := hxBar_min hx
    dsimp only [Set.mem_ofPred_eq] at hbx
    linarith
  exact ⟨p, α, γ, r, B, X_set, F, xBar, tBar, hp, hα, hγ, hr, Finset.univ_nonempty, hX_conv,
    hX_nontriv, hF_conv, hxBar, hxBar_min, htBar_sum, hmin_xt⟩

end Papers.arxiv_2606_11515

end
