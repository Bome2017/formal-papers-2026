module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qiang Wu, "Approximate Counting for Mixed
   $p$-Spin Glasses in Weak External Fields via Cluster Expansion", arXiv:2610.37630,
   https://arxiv.org/abs/2610.37630v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37630.ClusterExpansion
public import PaperLib.Probability.Combinatorics.ConfigurationModel.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sherrington–Kirkpatrick Branching-Vertices Truncation

Formalization under standard Lean axioms of Section 4.1 (`\label{subsec:sk-support}`,
L680–859) of Qiang Wu, *"Approximate Counting for Mixed $p$-Spin Glasses in Weak External Fields
via Cluster Expansion"* (`arXiv:2610.37630v1`):

- **Truncated SK cluster sum and branching-mass constants**: `skRetainedSum`
  ($T^{\mathrm{SK}}_{N, D, L}$, `\eqref{eq:sk-retained-sum}`), `skBranchingMass`
  ($M^{\mathrm{SK}}_{N, b}$), `skMassConst` ($C_{\mathrm{SK}}$), `skBaseConst` ($A_{\mathrm{SK}}$),
  `skScaleConst` ($C_\star$), and `skSupportScale` ($\Phi_N(t)$, `\eqref{eq:sk-mass-constants}`).
- **Simple-graph realization and prescribed-degree counting**: `toSimpleGraph` mapping pair-edge
  clusters $\Gamma \subseteq \mathcal E_{N, 2}$ injectively into `SimpleGraph (Fin N)` with exact
  degree preservation, and `card_filter_hyperDegree_mul_prod_factorial_le` bounding the number of
  SK clusters with prescribed degree sequence $d$ ($\sum_i d_i = 2m$) by $(2m - 1)!! / \prod_i d_i!$
  via configuration-model simple pairing fibers (`SimpleGraph.simplePairingFiber`).
- **Standard Gaussian moments, quadratic tilt, and branching-mass decay (Lemma 4.1)**:
  `integral_pow_two_mul_gaussianReal` ($\mathbb E_z[z^{2m}] = (2m - 1)!!$),
  `integral_add_pow_four_mul_exp_gaussianReal` (Gaussian quadratic-tilt rescaling), and
  `skBranchingMass_le` (`\label{lem:sk-branching-mass}`, `\eqref{eq:sk-branching-mass}`).
- **SK mean-square truncation error bound (Proposition 4.2)**: `sk_truncation_error`
  (`\label{prop:sk-truncation}`, `\eqref{eq:sk-truncation}`).

## Main declarations

- `Papers.arxiv_2610_37630.skRetainedSum`, `Papers.arxiv_2610_37630.skBranchingMass`,
  `Papers.arxiv_2610_37630.skMassConst`, `Papers.arxiv_2610_37630.skBaseConst`,
  `Papers.arxiv_2610_37630.skScaleConst`, `Papers.arxiv_2610_37630.skSupportScale`.
- `Papers.arxiv_2610_37630.toSimpleGraph`, `Papers.arxiv_2610_37630.degree_toSimpleGraph`,
  `Papers.arxiv_2610_37630.toSimpleGraph_injective`,
  `Papers.arxiv_2610_37630.card_filter_hyperDegree_mul_prod_factorial_le`.
- `Papers.arxiv_2610_37630.integral_pow_two_mul_gaussianReal`,
  `Papers.arxiv_2610_37630.integral_abs_pow_two_mul_gaussianReal`,
  `Papers.arxiv_2610_37630.integral_add_pow_four_mul_exp_gaussianReal`,
  `Papers.arxiv_2610_37630.skBranchingMass_le`.
- `Papers.arxiv_2610_37630.sk_truncation_error`,
  `Papers.arxiv_2610_37630.exists_sk_truncation_regime`.

## Source correspondence

- `main.tex` (`arXiv:2610.37630v1`), Section 4.1
  (`\label{subsec:sk-support}`, L680–859):
  - `\eqref{eq:sk-retained-sum}` (L686–689): `skRetainedSum`.
  - Unnumbered display (L691–695): `skBranchingMass`,
    `skBranchingMass_eq_sum_integral_clusterWeight_sq`.
  - `\eqref{eq:sk-mass-constants}` and $\Phi_N$ display (L709–719): `skMassConst`, `skBaseConst`,
    `skScaleConst`, `skSupportScale`.
  - Prescribed-degree graph count (L741–744): `toSimpleGraph`,
    `card_filter_hyperDegree_mul_prod_factorial_le`.
  - Lemma 4.1 (`\label{lem:sk-branching-mass}`, `\eqref{eq:sk-branching-mass}`, L723–822):
    `skBranchingMass_le`.
  - Proposition 4.2 (`\label{prop:sk-truncation}`, `\eqref{eq:sk-truncation}`, L826–858):
    `sk_truncation_error`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_37630

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat Real Topology

/-! ### 1. SK Retained Cluster Sum and Branching-Mass Constants -/

section DefinitionsAndConstants

/-- Truncated SK cluster sum $T^{\mathrm{SK}}_{N, D, L}$ retaining clusters $\Gamma$ with at most
$D$ branching vertices and at most $L$ edges (`\eqref{eq:sk-retained-sum}`). -/
noncomputable def skRetainedSum {M : MixedSpinOrders} (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) (D L : ℕ) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
      (fun Γ ↦ (branchingVertices Γ).card ≤ D ∧ Γ.card ≤ L),
    clusterWeight h ω Γ

/-- Definitional expansion of `skRetainedSum`. -/
lemma skRetainedSum_def {M : MixedSpinOrders} (N : ℕ) (h : ℝ)
    (ω : Interaction M N → ℝ) (D L : ℕ) :
    skRetainedSum N h ω D L =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ (branchingVertices Γ).card ≤ D ∧ Γ.card ≤ L),
        clusterWeight h ω Γ := by
  unfold skRetainedSum; rfl

/-- Total expected squared cluster weight $M^{\mathrm{SK}}_{N, b}$ over clusters with exactly $b$
branching vertices (Section 4.1, L691–695):
$$M^{\mathrm{SK}}_{N, b} =
  \sum_{\substack{\Gamma \subseteq \mathcal E_N \\ |\mathrm{Br}(\Gamma)| = b}}
    (\tanh h)^{2 |\partial \Gamma|} r_{N, 2}^{|\Gamma|}.$$ -/
noncomputable def skBranchingMass {M : MixedSpinOrders} (μ : Measure ℝ) (N : ℕ)
    (β h : ℝ) (b : ℕ) : ℝ :=
  ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
      (fun Γ ↦ (branchingVertices Γ).card = b),
    Real.tanh h ^ (2 * (oddVertices Γ).card) * (edgeSecondMoment M μ N β 2) ^ Γ.card

/-- Definitional expansion of `skBranchingMass`. -/
lemma skBranchingMass_def {M : MixedSpinOrders} (μ : Measure ℝ) (N : ℕ)
    (β h : ℝ) (b : ℕ) :
    skBranchingMass (M := M) μ N β h b =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ (branchingVertices Γ).card = b),
        Real.tanh h ^ (2 * (oddVertices Γ).card) * (edgeSecondMoment M μ N β 2) ^ Γ.card := by
  unfold skBranchingMass; rfl

/-- Nonnegativity of `skBranchingMass`. -/
lemma skBranchingMass_nonneg {M : MixedSpinOrders} (μ : Measure ℝ) (N : ℕ)
    (β h : ℝ) (b : ℕ) : 0 ≤ skBranchingMass (M := M) μ N β h b := by
  rw [skBranchingMass_def]
  refine Finset.sum_nonneg fun Γ _ ↦
    mul_nonneg ?_ (pow_nonneg (edgeSecondMoment_nonneg M μ N β 2) _)
  rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _

/-- Every interaction edge in an SK model ($\mathcal P = \{2\}$) has cardinality $2$. -/
lemma Interaction.card_eq_two_of_isSK {M : MixedSpinOrders} {N : ℕ}
    (hM : M.IsSK) (e : Interaction M N) : e.1.card = 2 := by
  let c : ℕ := e.1.card
  have he : c ∈ M.orders := e.2
  rw [((MixedSpinOrders.isSK_iff M).mp hM).1, Finset.mem_singleton] at he
  exact he

/-- In an SK model, the product of order-dependent edge second moments over any cluster $\Gamma$
simplifies to $r_{N, 2}^{|\Gamma|}$. -/
lemma prod_edgeSecondMoment_eq_pow_of_isSK {M : MixedSpinOrders} (hM : M.IsSK)
    (μ : Measure ℝ) (N : ℕ) (β : ℝ) (Γ : Finset (Interaction M N)) :
    ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card =
      (edgeSecondMoment M μ N β 2) ^ Γ.card := by
  rw [Finset.prod_congr rfl fun e _ ↦ by rw [Interaction.card_eq_two_of_isSK hM e],
    Finset.prod_const]

/-- Exact disorder second-moment identity $M^{\mathrm{SK}}_{N, b} =
\sum_{|\mathrm{Br}(\Gamma)| = b} \mathbb E[W_h(\Gamma)^2]$ for SK models (L691–695). -/
lemma skBranchingMass_eq_sum_integral_clusterWeight_sq {M : MixedSpinOrders} (hM : M.IsSK)
    (N : ℕ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ}
    {J : Ω → Interaction M N → ℝ} (hJ : IsIIDDisorder M N P μ J) (β h : ℝ) (b : ℕ) :
    skBranchingMass (M := M) μ N β h b =
      ∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ (branchingVertices Γ).card = b),
        ∫ ω, (clusterWeight h (edgeWeight M N β (J ω)) Γ) ^ 2 ∂P := by
  rw [skBranchingMass_def]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  have hsq : ∀ ω, (clusterWeight h (edgeWeight M N β (J ω)) Γ) ^ 2 =
      Real.tanh h ^ (2 * (oddVertices Γ).card) *
        (clusterEdgeProd (edgeWeight M N β (J ω)) Γ *
          clusterEdgeProd (edgeWeight M N β (J ω)) Γ) := fun ω ↦ by rw [clusterWeight_def]; ring
  simp_rw [hsq]
  rw [integral_const_mul, integral_clusterEdgeProd_mul M N hJ β Γ Γ]
  simp [prod_edgeSecondMoment_eq_pow_of_isSK hM]

/-- Leading SK branching-mass prefactor (`\eqref{eq:sk-mass-constants}`):
$$C_{\mathrm{SK}} = \sqrt{\frac{2}{1 - \beta_0^2}}
  \exp\!\left(\frac{\rho_0^4 \beta_0^2}{1 - \beta_0^2}\right).$$ -/
noncomputable def skMassConst (β₀ ρ₀ : ℝ) : ℝ :=
  Real.sqrt (2 / (1 - β₀ ^ 2)) * Real.exp (ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2))

/-- Definitional expansion of `skMassConst`. -/
lemma skMassConst_def (β₀ ρ₀ : ℝ) :
    skMassConst β₀ ρ₀ =
      Real.sqrt (2 / (1 - β₀ ^ 2)) * Real.exp (ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2)) := by
  unfold skMassConst; rfl

/-- Positivity of $C_{\mathrm{SK}}$ when $\beta_0^2 < 1$. -/
lemma skMassConst_pos {β₀ ρ₀ : ℝ} (hβ₀ : β₀ ^ 2 < 1) : 0 < skMassConst β₀ ρ₀ := by
  rw [skMassConst_def]
  have h1 : 0 < 1 - β₀ ^ 2 := sub_pos.mpr hβ₀
  positivity

/-- Per-branching-vertex base constant (`\eqref{eq:sk-mass-constants}`):
$$A_{\mathrm{SK}} = \frac{128 e}{(1 - \beta_0^2)^2}
  \left(\frac{\rho_0^2 \beta_0^3}{6} + \frac{\beta_0^4}{24}\right).$$ -/
noncomputable def skBaseConst (β₀ ρ₀ : ℝ) : ℝ :=
  (128 * Real.exp 1 / (1 - β₀ ^ 2) ^ 2) * (ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24)

/-- Definitional expansion of `skBaseConst`. -/
lemma skBaseConst_def (β₀ ρ₀ : ℝ) :
    skBaseConst β₀ ρ₀ =
      (128 * Real.exp 1 / (1 - β₀ ^ 2) ^ 2) * (ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) := by
  unfold skBaseConst; rfl

/-- Positivity of $A_{\mathrm{SK}}$ when $0 < \beta_0$, $\beta_0^2 < 1$, and $0 \le \rho_0$. -/
lemma skBaseConst_pos {β₀ ρ₀ : ℝ} (hβ0 : 0 < β₀) (hβ1 : β₀ ^ 2 < 1) (hρ : 0 ≤ ρ₀) :
    0 < skBaseConst β₀ ρ₀ := by
  rw [skBaseConst_def]
  have h1 : 0 < 1 - β₀ ^ 2 := sub_pos.mpr hβ1
  have hρ2 : 0 ≤ ρ₀ ^ 2 := pow_nonneg hρ 2
  have h2 : 0 < ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24 :=
    add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg hρ2 (pow_nonneg hβ0.le 3)) (by norm_num))
      (by positivity)
  positivity

/-- Clamped SK scale constant $C_\star = \max\{1, A_{\mathrm{SK}}\}$
(`\eqref{eq:sk-mass-constants}`). -/
noncomputable def skScaleConst (β₀ ρ₀ : ℝ) : ℝ :=
  max 1 (skBaseConst β₀ ρ₀)

/-- Definitional expansion of `skScaleConst`. -/
lemma skScaleConst_def (β₀ ρ₀ : ℝ) :
    skScaleConst β₀ ρ₀ = max 1 (skBaseConst β₀ ρ₀) := by
  unfold skScaleConst; rfl

/-- Lower bound $1 \le C_\star$. -/
lemma one_le_skScaleConst (β₀ ρ₀ : ℝ) : 1 ≤ skScaleConst β₀ ρ₀ := by
  rw [skScaleConst_def]; exact le_max_left 1 _

/-- Positivity $0 < C_\star$. -/
lemma skScaleConst_pos (β₀ ρ₀ : ℝ) : 0 < skScaleConst β₀ ρ₀ :=
  zero_lt_one.trans_le (one_le_skScaleConst β₀ ρ₀)

/-- Upper comparison $A_{\mathrm{SK}} \le C_\star$. -/
lemma skBaseConst_le_skScaleConst (β₀ ρ₀ : ℝ) :
    skBaseConst β₀ ρ₀ ≤ skScaleConst β₀ ρ₀ := by
  rw [skScaleConst_def]; exact le_max_right 1 _

/-- SK support-decay exponent $\Phi_N(t) = t \log \frac{N}{C_\star t}$ for $t > 0$ and
$\Phi_N(0) = 0$ (Section 4.1, L717–718). -/
noncomputable def skSupportScale (β₀ ρ₀ : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  if 0 < t then t * Real.log ((N : ℝ) / (skScaleConst β₀ ρ₀ * t)) else 0

/-- Definitional expansion of `skSupportScale`. -/
lemma skSupportScale_def (β₀ ρ₀ : ℝ) (N : ℕ) (t : ℝ) :
    skSupportScale β₀ ρ₀ N t =
      if 0 < t then t * Real.log ((N : ℝ) / (skScaleConst β₀ ρ₀ * t)) else 0 := by
  unfold skSupportScale; rfl

/-- Value of `skSupportScale` at $t = 0$. -/
@[simp]
lemma skSupportScale_zero (β₀ ρ₀ : ℝ) (N : ℕ) : skSupportScale β₀ ρ₀ N 0 = 0 := by
  rw [skSupportScale_def]; simp

/-- Formula for `skSupportScale` when $t > 0$. -/
lemma skSupportScale_of_pos (β₀ ρ₀ : ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    skSupportScale β₀ ρ₀ N t = t * Real.log ((N : ℝ) / (skScaleConst β₀ ρ₀ * t)) := by
  rw [skSupportScale_def]; simp [ht]

end DefinitionsAndConstants

/-! ### 2. Simple-Graph Realization and Prescribed-Degree Counting Bound -/

section SimpleGraphCounting

/-- Simple graph on `Fin N` associated with an interaction cluster $\Gamma$, with an edge between
distinct vertices $u \ne v$ whenever $\{u, v\}$ occurs as the underlying vertex set of some
interaction in $\Gamma$. -/
def toSimpleGraph {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) : SimpleGraph (Fin N) where
  Adj u v := u ≠ v ∧ ∃ e ∈ Γ, e.1 = {u, v}
  symm := ⟨fun _ _ ⟨hne, e, he, hpair⟩ ↦ ⟨hne.symm, e, he, by rwa [Finset.pair_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `toSimpleGraph`. -/
@[simp]
lemma toSimpleGraph_adj {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) (u v : Fin N) :
    (toSimpleGraph Γ).Adj u v ↔ u ≠ v ∧ ∃ e ∈ Γ, e.1 = {u, v} := by
  unfold toSimpleGraph; rfl

/-- Decidability of adjacency in `toSimpleGraph Γ`. -/
instance instDecidableRelToSimpleGraph {M : MixedSpinOrders} {N : ℕ}
    (Γ : Finset (Interaction M N)) : DecidableRel (toSimpleGraph Γ).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ∃ e ∈ Γ, e.1 = {u, v}))

/-- In an SK model, `toSimpleGraph` is injective on clusters `Finset (Interaction M N)`. -/
theorem toSimpleGraph_injective {M : MixedSpinOrders} {N : ℕ} (hM : M.IsSK) :
    Function.Injective (toSimpleGraph (M := M) (N := N)) := by
  intro Γ₁ Γ₂ hG
  ext e
  obtain ⟨u, v, huv, he⟩ := Finset.card_eq_two.mp (Interaction.card_eq_two_of_isSK hM e)
  have hadj : ∀ Γ : Finset (Interaction M N), (toSimpleGraph Γ).Adj u v ↔ e ∈ Γ := fun Γ ↦ by
    rw [toSimpleGraph_adj]
    refine ⟨fun ⟨_, e', he', he'uv⟩ ↦ Subtype.ext (he'uv.trans he.symm) ▸ he',
      fun heΓ ↦ ⟨huv, e, heΓ, he⟩⟩
  rw [← hadj Γ₁, ← hadj Γ₂, hG]

/-- In an SK model, the simple-graph degree of every vertex $i$ in `toSimpleGraph Γ` equals its
cluster hyperdegree `hyperDegree Γ i`. -/
theorem degree_toSimpleGraph {M : MixedSpinOrders} {N : ℕ} (hM : M.IsSK)
    (Γ : Finset (Interaction M N)) (i : Fin N) :
    (toSimpleGraph Γ).degree i = hyperDegree Γ i := by
  rw [SimpleGraph.degree, hyperDegree_def]
  have h2mem : (2 : ℕ) ∈ M.orders := by
    rw [((MixedSpinOrders.isSK_iff M).mp hM).1]; exact Finset.mem_singleton_self 2
  refine Finset.card_bij
    (fun j hj ↦ ⟨{i, j}, by
      have hij : i ≠ j := ((SimpleGraph.mem_neighborFinset _ _ _).mp hj).1
      rwa [Finset.card_pair hij]⟩)
    (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ _ heq ↦ ?_) (fun e he ↦ ?_)
  · obtain ⟨hij, e, heΓ, heij⟩ := (SimpleGraph.mem_neighborFinset _ _ _).mp hj
    have hsub : (⟨{i, j}, by rwa [Finset.card_pair hij]⟩ : Interaction M N) = e :=
      Subtype.ext heij.symm
    exact Finset.mem_filter.mpr ⟨hsub.symm ▸ heΓ, Finset.mem_insert_self i {j}⟩
  · have hij₁ : i ≠ j₁ := ((SimpleGraph.mem_neighborFinset _ _ _).mp hj₁).1
    have hset : ({i, j₁} : Finset (Fin N)) = {i, j₂} := congrArg Subtype.val heq
    have hj₁mem : j₁ ∈ ({i, j₂} : Finset (Fin N)) := hset ▸ Finset.mem_insert_of_mem (by simp)
    rcases Finset.mem_insert.mp hj₁mem with rfl | hj₁eq
    · exact (hij₁ rfl).elim
    · exact Finset.mem_singleton.mp hj₁eq
  · obtain ⟨heΓ, hi⟩ := Finset.mem_filter.mp he
    obtain ⟨u, v, huv, heuv⟩ := Finset.card_eq_two.mp (Interaction.card_eq_two_of_isSK hM e)
    rw [heuv] at hi
    rcases Finset.mem_insert.mp hi with rfl | hiv
    · exact ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨huv, e, heΓ, heuv⟩,
        Subtype.ext heuv.symm⟩
    · rw [Finset.mem_singleton.mp hiv]
      have hvu : ({u, v} : Finset (Fin N)) = {v, u} := Finset.pair_comm u v
      exact ⟨u, (SimpleGraph.mem_neighborFinset _ _ _).mpr ⟨huv.symm, e, heΓ, heuv.trans hvu⟩,
        Subtype.ext (hvu.symm.trans heuv.symm)⟩

/-- Handshaking identity in SK models: $\sum_{i=1}^N \deg_\Gamma(i) = 2 |\Gamma|$. -/
lemma sum_hyperDegree_eq_two_mul_card {M : MixedSpinOrders} {N : ℕ} (hM : M.IsSK)
    (Γ : Finset (Interaction M N)) :
    ∑ i : Fin N, hyperDegree Γ i = 2 * Γ.card := by
  simp_rw [hyperDegree_def, Finset.card_filter]
  rw [Finset.sum_comm]
  have hcard : ∀ e ∈ Γ, (∑ i : Fin N, if i ∈ e.1 then 1 else 0) = 2 := fun e _ ↦ by
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Interaction.card_eq_two_of_isSK hM e
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]

/-- In an SK model, every vertex has cluster degree at most $N$. -/
lemma hyperDegree_le_of_isSK {M : MixedSpinOrders} {N : ℕ} (hM : M.IsSK)
    (Γ : Finset (Interaction M N)) (i : Fin N) :
    hyperDegree Γ i ≤ N := by
  rw [← degree_toSimpleGraph hM Γ i, SimpleGraph.degree]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

/-- Prescribed-degree simple-graph counting bound (`\cite{FK24}*{Lemma 11.1}`, L741–744): for any
degree sequence $d : \mathrm{Fin}\,N \to \mathbb N$ with $\sum_{i=1}^N d_i = 2m$, the number of SK
clusters $\Gamma$ having degree sequence $d$ satisfies
$$\bigl|\{\Gamma \subseteq \mathcal E_N : \forall i,\ \deg_\Gamma(i) = d_i\}\bigr|
  \prod_{i=1}^N d_i! \le (2m - 1)!!.$$ -/
theorem card_filter_hyperDegree_mul_prod_factorial_le {M : MixedSpinOrders} {N : ℕ}
    (hM : M.IsSK) (d : Fin N → ℕ) {m : ℕ} (hm : ∑ i : Fin N, d i = 2 * m) :
    ((Finset.univ : Finset (Finset (Interaction M N))).filter
        (fun Γ ↦ ∀ i, hyperDegree Γ i = d i)).card *
      ∏ i : Fin N, (d i).factorial ≤ (2 * m - 1)‼ := by
  let S := (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ ∀ i, hyperDegree Γ i = d i)
  have hpres : ∀ Γ ∈ S, toSimpleGraph Γ ∈ SimpleGraph.prescribedDegreeSet d := fun Γ hΓ ↦ by
    rw [SimpleGraph.mem_prescribedDegreeSet_iff_degree]
    intro i; rw [degree_toSimpleGraph hM Γ i, (Finset.mem_filter.mp hΓ).2 i]
  have hfib_card : ∀ Γ ∈ S,
      (SimpleGraph.simplePairingFiber d (toSimpleGraph Γ)).card = ∏ i : Fin N, (d i).factorial :=
    fun Γ hΓ ↦ SimpleGraph.card_simplePairingFiber (hpres Γ hΓ)
  have hdisj : (S : Set (Finset (Interaction M N))).PairwiseDisjoint
      (fun Γ ↦ SimpleGraph.simplePairingFiber d (toSimpleGraph Γ)) := by
    intro Γ₁ _ Γ₂ _ hne
    refine Finset.disjoint_left.mpr fun σ hσ₁ hσ₂ ↦ hne (toSimpleGraph_injective hM ?_)
    exact (SimpleGraph.mem_simplePairingFiber.mp hσ₁).2.symm.trans
      (SimpleGraph.mem_simplePairingFiber.mp hσ₂).2
  have hsub : S.biUnion (fun Γ ↦ SimpleGraph.simplePairingFiber d (toSimpleGraph Γ)) ⊆
      SimpleGraph.pairingFinset (SimpleGraph.HalfEdge d) := by
    intro σ hσ
    obtain ⟨Γ, _, hσΓ⟩ := Finset.mem_biUnion.mp hσ
    exact SimpleGraph.mem_pairingFinset.mpr
      (SimpleGraph.mem_simplePairingFiber.mp hσΓ).1.isPairing
  have hhalf : Fintype.card (SimpleGraph.HalfEdge d) = 2 * m := by
    rw [SimpleGraph.card_halfEdge, hm]
  calc S.card * ∏ i : Fin N, (d i).factorial
      = ∑ Γ ∈ S, (SimpleGraph.simplePairingFiber d (toSimpleGraph Γ)).card := by
        rw [Finset.sum_congr rfl hfib_card, Finset.sum_const, smul_eq_mul]
    _ = (S.biUnion (fun Γ ↦ SimpleGraph.simplePairingFiber d (toSimpleGraph Γ))).card :=
        (Finset.card_biUnion hdisj).symm
    _ ≤ (SimpleGraph.pairingFinset (SimpleGraph.HalfEdge d)).card := Finset.card_le_card hsub
    _ = (2 * m - 1)‼ := SimpleGraph.card_pairingFinset hhalf

end SimpleGraphCounting

/-! ### 3. Gaussian Moments, Quadratic Tilt, and Branching-Mass Bound (Lemma 4.1) -/

section GaussianAndBranchingMass

private lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] {s₁ s₂ : Finset α} {f : α → ℝ}
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s₁ ∪ s₂, f a ≤ (∑ a ∈ s₁, f a) + ∑ a ∈ s₂, f a := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ a ∈ s₁ ∩ s₂, f a := Finset.sum_nonneg fun a _ ↦ hf a
  linarith

private lemma integrable_pow_mul_exp_neg_half_sq (n : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (-1 : ℝ) < (n : ℝ))

private lemma tendsto_pow_mul_exp_neg_half_sq (n : ℕ) :
    Filter.Tendsto (fun x : ℝ ↦ x ^ n * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
      Filter.atTop (nhds 0) := by
  have ho := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) (n : ℝ)
  have ht : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (by norm_num : (-(1 / 2 : ℝ)) < 0) Filter.tendsto_id)
  simpa only [Real.rpow_natCast] using ho.tendsto_zero_of_tendsto ht

private lemma integral_Ioi_pow_two_mul_exp_neg_half_sq (m : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) =
      ((2 * m - 1)‼ : ℝ) * Real.sqrt (2 * Real.pi) / 2 := by
  induction m with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, Nat.zero_sub]
    rw [show ((0‼ : ℕ) : ℝ) = 1 by norm_num, one_mul, integral_gaussian_Ioi (1 / 2 : ℝ),
      show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring]
  | succ m ih =>
    let F : ℝ → ℝ := fun x ↦ -(x ^ (2 * m + 1) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
    let F' : ℝ → ℝ := fun x ↦
      x ^ (2 * (m + 1)) * Real.exp (-(1 / 2 : ℝ) * x ^ 2) -
        (2 * (m : ℝ) + 1) * (x ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * x ^ 2))
    have hderiv : ∀ x ∈ Set.Ici (0 : ℝ), HasDerivAt F (F' x) x := fun x _ ↦ by
      have hd1 := hasDerivAt_pow (2 * m + 1) x
      have hd2 := ((hasDerivAt_pow 2 x).const_mul (-(1 / 2 : ℝ))).exp
      refine (hd1.mul hd2).neg.congr_deriv ?_
      dsimp [F']; push_cast; ring
    have hf'_int : IntegrableOn F' (Set.Ioi (0 : ℝ)) :=
      ((integrable_pow_mul_exp_neg_half_sq (2 * (m + 1))).sub
        ((integrable_pow_mul_exp_neg_half_sq (2 * m)).const_mul _)).integrableOn
    have hftend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      simpa [F] using (tendsto_pow_mul_exp_neg_half_sq (2 * m + 1)).neg
    have hibp := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hf'_int hftend
    have hF0 : F 0 = 0 := by simp [F]
    rw [hF0, sub_zero] at hibp
    dsimp only [F'] at hibp
    rw [integral_sub (integrable_pow_mul_exp_neg_half_sq (2 * (m + 1))).integrableOn
      ((integrable_pow_mul_exp_neg_half_sq (2 * m)).const_mul (2 * (m : ℝ) + 1)).integrableOn,
      integral_const_mul, ih, sub_eq_zero] at hibp
    have hdf : (2 * (m + 1) - 1)‼ = (2 * m + 1) * (2 * m - 1)‼ := by
      cases m with
      | zero => simp
      | succ k =>
        rw [show 2 * (k + 2) - 1 = (2 * k + 1) + 2 by omega,
          show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
        ring
    rw [hibp, hdf]; push_cast; ring

/-- Standard Gaussian even-moment formula:
$$\int_{\mathbb R} z^{2m}\,d\mathcal N(0, 1)(z) = (2m - 1)!!.$$ -/
theorem integral_pow_two_mul_gaussianReal (m : ℕ) :
    ∫ z : ℝ, z ^ (2 * m) ∂(ProbabilityTheory.gaussianReal 0 1) = ((2 * m - 1)‼ : ℝ) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  let f : ℝ → ℝ := fun z ↦ z ^ (2 * m) * Real.exp (-(1 / 2 : ℝ) * z ^ 2)
  have hpdf : ∀ z : ℝ, gaussianPDFReal 0 1 z • z ^ (2 * m) =
      (Real.sqrt (2 * Real.pi))⁻¹ * f z := fun z ↦ by
    rw [smul_eq_mul, gaussianPDFReal_def]
    dsimp [f]
    simp only [sub_zero, mul_one]
    rw [show -z ^ 2 / 2 = -(1 / 2 : ℝ) * z ^ 2 by ring]
    ring
  simp_rw [hpdf, integral_const_mul]
  have hf_int : Integrable f := integrable_pow_mul_exp_neg_half_sq (2 * m)
  have heven : ∫ z in Set.Iic (0 : ℝ), f z = ∫ z in Set.Ioi (0 : ℝ), f z := by
    calc ∫ z in Set.Iic (0 : ℝ), f z
        = ∫ z in Set.Ioi (0 : ℝ), f (-z) := by
          simpa [f] using (integral_comp_neg_Ioi 0 f).symm
      _ = ∫ z in Set.Ioi (0 : ℝ), f z :=
          setIntegral_congr_fun measurableSet_Ioi fun z _ ↦ by
            dsimp [f]; rw [pow_mul, pow_mul, neg_sq]
  rw [← integral_add_compl measurableSet_Ioi hf_int, Set.compl_Ioi, heven, ← two_mul,
    integral_Ioi_pow_two_mul_exp_neg_half_sq m]
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos zero_lt_two Real.pi_pos)).ne'
  field_simp [hsqrt]

/-- Absolute even-moment formula for a standard Gaussian:
$$\int_{\mathbb R} |z|^{2m}\,d\mathcal N(0, 1)(z) = (2m - 1)!!.$$ -/
theorem integral_abs_pow_two_mul_gaussianReal (m : ℕ) :
    ∫ z : ℝ, |z| ^ (2 * m) ∂(ProbabilityTheory.gaussianReal 0 1) = ((2 * m - 1)‼ : ℝ) := by
  have heq : ∀ z : ℝ, |z| ^ (2 * m) = z ^ (2 * m) := fun z ↦ by rw [pow_mul, pow_mul, sq_abs]
  simp_rw [heq]; exact integral_pow_two_mul_gaussianReal m

/-- Gaussian quadratic-tilt rescaling identity (Section 4.1, L793–794): for every $\eta > 0$ and
$b \in \mathbb N$,
$$\mathbb E_z\bigl[(1 + z^4)^b e^{(1 - \eta) z^2 / 2}\bigr]
  = \eta^{-1/2}\,\mathbb E_u\bigl[(1 + \eta^{-2} u^4)^b\bigr].$$ -/
theorem integral_add_pow_four_mul_exp_gaussianReal {η : ℝ} (hη : 0 < η) (b : ℕ) :
    ∫ z : ℝ, (1 + z ^ 4) ^ b * Real.exp ((1 - η) * z ^ 2 / 2)
        ∂(ProbabilityTheory.gaussianReal 0 1) =
      η ^ (-(1 / 2 : ℝ)) *
        ∫ u : ℝ, (1 + η ^ (-2 : ℤ) * u ^ 4) ^ b ∂(ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero,
    ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
  let a : ℝ := Real.sqrt η
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hη
  have ha_sq : a ^ 2 = η := Real.sq_sqrt hη.le
  let g : ℝ → ℝ := fun u ↦ gaussianPDFReal 0 1 u • (1 + η ^ (-2 : ℤ) * u ^ 4) ^ b
  have hlhs : ∀ z : ℝ,
      gaussianPDFReal 0 1 z • ((1 + z ^ 4) ^ b * Real.exp ((1 - η) * z ^ 2 / 2)) =
        g (a * z) := fun z ↦ by
    dsimp [g]
    rw [gaussianPDFReal_def]
    dsimp only
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp : Real.exp (-z ^ 2 / 2) * Real.exp ((1 - η) * z ^ 2 / 2) =
        Real.exp (-(a * z) ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1
      calc -z ^ 2 / 2 + (1 - η) * z ^ 2 / 2 = -η * z ^ 2 / 2 := by ring
        _ = -(a * z) ^ 2 / 2 := by rw [← ha_sq]; ring
    have hpow : η ^ (-2 : ℤ) * (a * z) ^ 4 = z ^ 4 := by
      rw [zpow_neg, zpow_two, mul_pow, show a ^ 4 = (a ^ 2) ^ 2 by ring, ha_sq]
      field_simp [hη.ne']
    rw [hpow]
    calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) *
          ((1 + z ^ 4) ^ b * Real.exp ((1 - η) * z ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ *
            (Real.exp (-z ^ 2 / 2) * Real.exp ((1 - η) * z ^ 2 / 2)) * (1 + z ^ 4) ^ b := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            Real.exp (-(a * z) ^ 2 / 2) * (1 + z ^ 4) ^ b := by rw [hexp]
  simp_rw [hlhs]
  rw [Measure.integral_comp_mul_left g a, smul_eq_mul]
  congr 1
  rw [abs_of_pos (inv_pos.mpr ha_pos), show a = η ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow η,
    ← Real.rpow_neg hη.le]

private lemma integrable_abs_pow_gaussianReal (k : ℕ) :
    Integrable (fun z : ℝ ↦ |z| ^ k) (ProbabilityTheory.gaussianReal 0 1) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have h := (ProbabilityTheory.memLp_id_gaussianReal' (μ := 0) (v := 1) k
      (ENNReal.natCast_ne_top k)).integrable_norm_pow hk
    simpa using h

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun z : ℝ ↦ z ^ k) (ProbabilityTheory.gaussianReal 0 1) :=
  (integrable_abs_pow_gaussianReal k).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun z ↦ by simp)

private lemma integrable_add_pow_four_mul_exp_gaussianReal {η : ℝ} (hη : 0 < η) (b : ℕ) :
    Integrable (fun z : ℝ ↦ (1 + z ^ 4) ^ b * Real.exp ((1 - η) * z ^ 2 / 2))
      (ProbabilityTheory.gaussianReal 0 1) := by
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have hrew : (fun x : ℝ ↦ ((1 + x ^ 4) ^ b * Real.exp ((1 - η) * x ^ 2 / 2)) *
      (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (b + 1),
        ((Real.sqrt (2 * Real.pi))⁻¹ * (b.choose k : ℝ)) *
          (x ^ (4 * k) * Real.exp (-(η / 2) * x ^ 2)) := by
    ext x
    rw [toReal_gaussianPDF, gaussianPDFReal_def]
    dsimp only
    simp only [sub_zero, NNReal.coe_one, mul_one]
    have hexp : Real.exp ((1 - η) * x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) =
        Real.exp (-(η / 2) * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hbinom : (1 + x ^ 4) ^ b =
        ∑ k ∈ Finset.range (b + 1), (b.choose k : ℝ) * x ^ (4 * k) := by
      rw [add_comm, add_pow]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [one_pow, mul_one, ← pow_mul, mul_comm]
    calc (1 + x ^ 4) ^ b * Real.exp ((1 - η) * x ^ 2 / 2) *
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2))
        = (Real.sqrt (2 * Real.pi))⁻¹ * (1 + x ^ 4) ^ b *
            (Real.exp ((1 - η) * x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) := by ring
      _ = (Real.sqrt (2 * Real.pi))⁻¹ *
            (∑ k ∈ Finset.range (b + 1), (b.choose k : ℝ) * x ^ (4 * k)) *
            Real.exp (-(η / 2) * x ^ 2) := by rw [hexp, hbinom]
      _ = _ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hrew]
  refine integrable_finsetSum _ fun k _ ↦ Integrable.const_mul ?_ _
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq (by linarith : 0 < η / 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) (4 * k)] : (-1 : ℝ) < ((4 * k : ℕ) : ℝ))

private lemma factorial_odd_lower (j : ℕ) :
    6 * 2 ^ j * j.factorial ≤ (2 * j + 3).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hstep : 2 * (j + 1) + 3 = (2 * j + 3) + 2 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    have h1 : 2 * (j + 1) ≤ (2 * j + 5) * (2 * j + 4) := by nlinarith
    calc 6 * (2 ^ j * 2) * ((j + 1) * j.factorial)
        = (2 * (j + 1)) * (6 * 2 ^ j * j.factorial) := by ring
      _ ≤ ((2 * j + 5) * (2 * j + 4)) * (2 * j + 3).factorial := Nat.mul_le_mul h1 ih
      _ = (2 * j + 3 + 1 + 1) * ((2 * j + 3 + 1) * (2 * j + 3).factorial) := by ring

private lemma factorial_even_lower (j : ℕ) :
    24 * 2 ^ j * j.factorial ≤ (2 * j + 4).factorial := by
  induction j with
  | zero => decide
  | succ j ih =>
    have hstep : 2 * (j + 1) + 4 = (2 * j + 4) + 2 := by omega
    rw [hstep, Nat.factorial_succ, Nat.factorial_succ, pow_succ, Nat.factorial_succ]
    have h1 : 2 * (j + 1) ≤ (2 * j + 6) * (2 * j + 5) := by nlinarith
    calc 24 * (2 ^ j * 2) * ((j + 1) * j.factorial)
        = (2 * (j + 1)) * (24 * 2 ^ j * j.factorial) := by ring
      _ ≤ ((2 * j + 6) * (2 * j + 5)) * (2 * j + 4).factorial := Nat.mul_le_mul h1 ih
      _ = (2 * j + 4 + 1 + 1) * ((2 * j + 4 + 1) * (2 * j + 4).factorial) := by ring

private lemma vertex_sum_outside_le {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    (∑ k ∈ Finset.range 3, u ^ (k % 2) * x ^ k / (k.factorial : ℝ)) ≤
      Real.exp (u * x + x ^ 2 / 2) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num
  have hnn : 0 ≤ u * x + x ^ 2 / 2 := by positivity
  linarith [Real.add_one_le_exp (u * x + x ^ 2 / 2), hnn]

private lemma vertex_sum_branching_le (N : ℕ) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    (∑ k ∈ Finset.Icc 3 N, u ^ (k % 2) * x ^ k / (k.factorial : ℝ)) ≤
      (u * x ^ 3 / 6 + x ^ 4 / 24) * Real.exp (x ^ 2 / 2) := by
  let f : ℕ → ℝ := fun k ↦ u ^ (k % 2) * x ^ k / (k.factorial : ℝ)
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by dsimp [f]; positivity
  let S_odd := (Finset.range (N + 1)).image (fun j ↦ 2 * j + 3)
  let S_even := (Finset.range (N + 1)).image (fun j ↦ 2 * j + 4)
  have hsub : Finset.Icc 3 N ⊆ S_odd ∪ S_even := fun k hk ↦ by
    obtain ⟨hk3, hkN⟩ := Finset.mem_Icc.mp hk
    rcases Nat.mod_two_eq_zero_or_one k with hmod | hmod
    · exact Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨(k - 4) / 2, Finset.mem_range.mpr (by omega), by omega⟩)
    · exact Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(k - 3) / 2, Finset.mem_range.mpr (by omega), by omega⟩)
  have hinj_odd : Function.Injective (fun j : ℕ ↦ 2 * j + 3) := fun _ _ h ↦ by dsimp at h; omega
  have hinj_even : Function.Injective (fun j : ℕ ↦ 2 * j + 4) := fun _ _ h ↦ by dsimp at h; omega
  have hodd_le : ∑ j ∈ Finset.range (N + 1), f (2 * j + 3) ≤
      (u * x ^ 3 / 6) * Real.exp (x ^ 2 / 2) := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) (N + 1))
        (by positivity)))
    dsimp [f]
    rw [show (2 * j + 3) % 2 = 1 by omega, pow_one]
    have hfac : (6 * 2 ^ j * j.factorial : ℝ) ≤ ((2 * j + 3).factorial : ℝ) :=
      by exact_mod_cast factorial_odd_lower j
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac).trans_eq
      (by rw [div_pow]; ring)
  have heven_le : ∑ j ∈ Finset.range (N + 1), f (2 * j + 4) ≤
      (x ^ 4 / 24) * Real.exp (x ^ 2 / 2) := by
    refine (Finset.sum_le_sum fun j _ ↦ ?_).trans ((Finset.mul_sum _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (by positivity) (N + 1))
        (by positivity)))
    dsimp [f]
    rw [show (2 * j + 4) % 2 = 0 by omega, pow_zero, one_mul]
    have hfac : (24 * 2 ^ j * j.factorial : ℝ) ≤ ((2 * j + 4).factorial : ℝ) :=
      by exact_mod_cast factorial_even_lower j
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hfac).trans_eq
      (by rw [div_pow]; ring)
  calc ∑ k ∈ Finset.Icc 3 N, f k
      ≤ ∑ k ∈ S_odd ∪ S_even, f k := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf_nn _
    _ ≤ (∑ k ∈ S_odd, f k) + ∑ k ∈ S_even, f k := sum_union_le_of_nonneg hf_nn
    _ = (∑ j ∈ Finset.range (N + 1), f (2 * j + 3)) +
          ∑ j ∈ Finset.range (N + 1), f (2 * j + 4) := by
        rw [Finset.sum_image fun _ _ _ _ h ↦ hinj_odd h,
          Finset.sum_image fun _ _ _ _ h ↦ hinj_even h]
    _ ≤ (u * x ^ 3 / 6 + x ^ 4 / 24) * Real.exp (x ^ 2 / 2) := by linarith

private lemma one_add_pow_le_two_pow_mul {b : ℕ} (hb : 1 ≤ b) {t : ℝ} (ht : 0 ≤ t) :
    (1 + t) ^ b ≤ (2 : ℝ) ^ (b - 1) * (1 + t ^ b) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hb
  clear hb
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    have hprod : 0 ≤ (t - 1) * (t ^ (m + 1) - 1) := by
      rcases le_total t 1 with ht1 | ht1
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht1)
          (sub_nonpos.mpr (pow_le_one₀ ht ht1))
      · exact mul_nonneg (sub_nonneg.mpr ht1) (sub_nonneg.mpr (one_le_pow₀ ht1))
    have hcross : t + t ^ (m + 1) ≤ 1 + t ^ (m + 2) := by
      linarith [show (t - 1) * (t ^ (m + 1) - 1) = 1 + t ^ (m + 2) - (t + t ^ (m + 1)) by ring]
    calc (1 + t) ^ (m + 1 + 1)
        = (1 + t) * (1 + t) ^ (m + 1) := by ring
      _ ≤ (1 + t) * ((2 : ℝ) ^ m * (1 + t ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (2 : ℝ) ^ m * (1 + (t + t ^ (m + 1)) + t ^ (m + 2)) := by ring
      _ ≤ (2 : ℝ) ^ m * (1 + (1 + t ^ (m + 2)) + t ^ (m + 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (2 : ℝ) ^ (m + 1) * (1 + t ^ (m + 1 + 1)) := by ring

private lemma doubleFactorial_two_mul_sub_one_le : ∀ k : ℕ, (2 * k - 1)‼ ≤ (2 * k) ^ k
  | 0 => by simp
  | 1 => by decide
  | n + 2 => by
    rw [show 2 * (n + 2) - 1 = (2 * (n + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two]
    calc (2 * (n + 2) - 1) * (2 * (n + 1) - 1)‼
        ≤ (2 * (n + 2)) * (2 * (n + 1)) ^ (n + 1) :=
          Nat.mul_le_mul (by omega) (doubleFactorial_two_mul_sub_one_le (n + 1))
      _ ≤ (2 * (n + 2)) * (2 * (n + 2)) ^ (n + 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ = (2 * (n + 2)) ^ (n + 2) := by ring

private lemma choose_le_exp_mul_div_pow (N : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (Nat.choose N b : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (b : ℝ)) ^ b := by
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (b.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos b)
  have hmem : b ∈ Finset.range (b + 1) := Finset.mem_range.mpr (Nat.lt_succ_self b)
  have hsingle : (b : ℝ) ^ b / (b.factorial : ℝ) ≤ Real.exp b :=
    (Finset.single_le_sum (fun _ _ ↦ by positivity) hmem).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg b) (b + 1))
  have hexpb : Real.exp b = (Real.exp 1) ^ b := by simp
  rw [hexpb, div_le_iff₀ hfac_pos] at hsingle
  have hinv : 1 / (b.factorial : ℝ) ≤ (Real.exp 1 / (b : ℝ)) ^ b := by
    rw [div_pow, div_le_div_iff₀ hfac_pos (pow_pos hb_pos b), one_mul]
    exact hsingle
  calc (Nat.choose N b : ℝ)
      ≤ (N : ℝ) ^ b / (b.factorial : ℝ) := Nat.choose_le_pow_div b N
    _ = (N : ℝ) ^ b * (1 / (b.factorial : ℝ)) := by ring
    _ ≤ (N : ℝ) ^ b * (Real.exp 1 / (b : ℝ)) ^ b := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = ((N : ℝ) * (Real.exp 1 / (b : ℝ))) ^ b := (mul_pow _ _ _).symm
    _ = (Real.exp 1 * (N : ℝ) / (b : ℝ)) ^ b := by congr 1; ring

private lemma abs_pow_three_le_one_add_pow_four (z : ℝ) : |z| ^ 3 ≤ 1 + z ^ 4 := by
  have hz4 : |z| ^ 4 = z ^ 4 := by
    calc |z| ^ 4 = (|z| ^ 2) ^ 2 := by ring
      _ = z ^ 4 := by rw [sq_abs]; ring
  rcases le_total |z| 1 with hz | hz
  · linarith [pow_le_one₀ (n := 3) (abs_nonneg z) hz,
      show 0 ≤ z ^ 4 by rw [← hz4]; positivity]
  · linarith [pow_le_pow_right₀ hz (by omega : 3 ≤ 4)]

private lemma branching_set_mass_le_tilted_gaussian {M : MixedSpinOrders} (hM : M.IsSK)
    {μ : Measure ℝ} (hμ : IsSymmetricUnitVariance μ) {β₀ ρ₀ : ℝ} {N : ℕ} {β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : 2 ≤ N)
    {b : ℕ} (hbN : b ≤ N) {A : Finset (Fin N)} (hA : A.card = b) :
    (∑ Γ ∈ (Finset.univ : Finset (Finset (Interaction M N))).filter
        (fun Γ ↦ branchingVertices Γ = A),
      Real.tanh h ^ (2 * (oddVertices Γ).card) * (edgeSecondMoment M μ N β 2) ^ Γ.card) ≤
      ((ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) / (N : ℝ) ^ 2) ^ b *
        Real.exp (ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2)) *
        ∫ z : ℝ, (1 + z ^ 4) ^ b * Real.exp ((1 - (1 - β₀ ^ 2) / 2) * z ^ 2 / 2)
          ∂(ProbabilityTheory.gaussianReal 0 1) := by
  have hN1 : 1 ≤ N := Nat.one_le_of_lt hN
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  let sN := Real.sqrt (N : ℝ)
  have hsN_sq : sN ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
  have hβ0_pos : 0 < β₀ := hr.beta0_pos
  have hρ0_pos : 0 < ρ₀ := hr.rho0_pos
  have hβ0_sq : β₀ ^ 2 < 1 := by
    simpa [secondMomentThresholdSq_eq_one_of_isSK hM] using hr.beta0_sq_lt
  let η : ℝ := (1 - β₀ ^ 2) / 2
  have hη_pos : 0 < η := by dsimp [η]; linarith
  let r := edgeSecondMoment M μ N β 2
  have hr_nn : 0 ≤ r := edgeSecondMoment_nonneg M μ N β 2
  have hr_le : r ≤ β₀ ^ 2 / (N : ℝ) := by
    have h := edgeSecondMoment_le_sq M hμ hN1 hr.beta_nonneg hr.beta_le (by norm_num : 2 ≤ 2)
    simpa [((MixedSpinOrders.isSK_iff M).mp hM).2] using h
  let sr := Real.sqrt r
  have hsr_nn : 0 ≤ sr := Real.sqrt_nonneg r
  have hsr_sq : sr ^ 2 = r := Real.sq_sqrt hr_nn
  have hsr_le : sr ≤ β₀ / sN := (Real.sqrt_le_sqrt hr_le).trans_eq
    (by rw [Real.sqrt_div (sq_nonneg β₀), Real.sqrt_sq hβ0_pos.le])
  let u := Real.tanh h ^ 2
  have hu_nn : 0 ≤ u := sq_nonneg _
  have hu_le : u ≤ ρ₀ ^ 2 / sN := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _)
      ((abs_tanh_le_abs_and_lt_one h).1.trans hr.abs_h_le) 2
    rw [sq_abs, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hN_pos.le] at hsq
    norm_num at hsq
    rwa [Real.rpow_neg hN_pos.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv] at hsq
  let t : Fin N → Finset ℕ := fun i ↦ if i ∈ A then Finset.Icc 3 N else Finset.range 3
  let SA := (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ branchingVertices Γ = A)
  have hmaps : Set.MapsTo (fun Γ : Finset (Interaction M N) ↦ hyperDegree Γ)
      (SA : Set (Finset (Interaction M N))) (Fintype.piFinset t : Set (Fin N → ℕ)) := by
    intro Γ hΓ
    have hbr : branchingVertices Γ = A := (Finset.mem_filter.mp hΓ).2
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i; dsimp [t]; split_ifs with hi
    · rw [← hbr, mem_branchingVertices_iff] at hi
      exact Finset.mem_Icc.mpr ⟨hi, hyperDegree_le_of_isSK hM Γ i⟩
    · rw [← hbr, mem_branchingVertices_iff] at hi
      exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  let g : ℝ → Fin N → ℕ → ℝ := fun z i k ↦ u ^ (k % 2) * (sr * |z|) ^ k / (k.factorial : ℝ)
  have hfiber : ∀ d ∈ Fintype.piFinset t,
      (∑ Γ ∈ SA.filter (fun Γ ↦ hyperDegree Γ = d), u ^ (oddVertices Γ).card * r ^ Γ.card) ≤
        ∫ z : ℝ, (∏ i : Fin N, g z i (d i)) ∂(ProbabilityTheory.gaussianReal 0 1) := by
    intro d _
    rcases (SA.filter (fun Γ ↦ hyperDegree Γ = d)).eq_empty_or_nonempty with hemp | ⟨Γ₀, hΓ₀⟩
    · rw [hemp, Finset.sum_empty]
      exact integral_nonneg fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by dsimp [g]; positivity
    · have hd₀ : hyperDegree Γ₀ = d := (Finset.mem_filter.mp hΓ₀).2
      let m := Γ₀.card
      have hsum_d : ∑ i : Fin N, d i = 2 * m := hd₀ ▸ sum_hyperDegree_eq_two_mul_card hM Γ₀
      have hterm_eq : ∀ Γ ∈ SA.filter (fun Γ ↦ hyperDegree Γ = d),
          u ^ (oddVertices Γ).card * r ^ Γ.card =
            (∏ i : Fin N, u ^ (d i % 2)) * (∏ i : Fin N, sr ^ (d i)) := by
        intro Γ hΓ
        have hdΓ : hyperDegree Γ = d := (Finset.mem_filter.mp hΓ).2
        have hmΓ : Γ.card = m := by
          have h2 := sum_hyperDegree_eq_two_mul_card hM Γ
          rw [hdΓ, hsum_d] at h2; omega
        have hodd : (oddVertices Γ).card = ∑ i : Fin N, d i % 2 := by
          have hmod : ∀ i : Fin N, d i % 2 = if i ∈ oddVertices Γ then 1 else 0 := fun i ↦ by
            by_cases hi : i ∈ oddVertices Γ
            · simp only [hi, ↓reduceIte]
              have hod := (mem_oddVertices_iff Γ i).mp hi
              rwa [hdΓ, Nat.odd_iff] at hod
            · simp only [hi, ↓reduceIte]
              have hod := mt (mem_oddVertices_iff Γ i).mpr hi
              rw [hdΓ, Nat.odd_iff] at hod; omega
          simp_rw [hmod]
          rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hu_eq : u ^ (oddVertices Γ).card = ∏ i : Fin N, u ^ (d i % 2) := by
          rw [hodd, Finset.prod_pow_eq_pow_sum]
        have hr_eq : r ^ Γ.card = ∏ i : Fin N, sr ^ (d i) := by
          rw [hmΓ, ← hsr_sq, ← pow_mul sr 2 m, ← hsum_d, Finset.prod_pow_eq_pow_sum]
        rw [hu_eq, hr_eq]
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
      have hsub_deg : SA.filter (fun Γ ↦ hyperDegree Γ = d) ⊆
          (Finset.univ : Finset (Finset (Interaction M N))).filter
            (fun Γ ↦ ∀ i, hyperDegree Γ i = d i) :=
        fun Γ hΓ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          congrFun (Finset.mem_filter.mp hΓ).2⟩
      have hfac_pos : (0 : ℝ) < ∏ i : Fin N, ((d i).factorial : ℝ) :=
        Finset.prod_pos fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
      have hcard_le : ((SA.filter (fun Γ ↦ hyperDegree Γ = d)).card : ℝ) ≤
          ((2 * m - 1)‼ : ℝ) / ∏ i : Fin N, ((d i).factorial : ℝ) := by
        rw [le_div_iff₀ hfac_pos]
        exact_mod_cast (Nat.mul_le_mul_right _ (Finset.card_le_card hsub_deg)).trans
          (card_filter_hyperDegree_mul_prod_factorial_le hM d hsum_d)
      let C_d : ℝ := ∏ i : Fin N, u ^ (d i % 2) * sr ^ (d i) / ((d i).factorial : ℝ)
      have hprod_rw : ∀ z : ℝ, (∏ i : Fin N, g z i (d i)) = C_d * |z| ^ (2 * m) := fun z ↦ by
        calc ∏ i : Fin N, g z i (d i)
            = ∏ i : Fin N, (u ^ (d i % 2) * sr ^ (d i) / ((d i).factorial : ℝ)) * |z| ^ (d i) :=
              Finset.prod_congr rfl fun i _ ↦ by dsimp [g]; rw [mul_pow]; ring
          _ = C_d * ∏ i : Fin N, |z| ^ (d i) := Finset.prod_mul_distrib
          _ = C_d * |z| ^ (2 * m) := by rw [Finset.prod_pow_eq_pow_sum, hsum_d]
      calc ((SA.filter (fun Γ ↦ hyperDegree Γ = d)).card : ℝ) *
            ((∏ i : Fin N, u ^ (d i % 2)) * (∏ i : Fin N, sr ^ (d i)))
          ≤ (((2 * m - 1)‼ : ℝ) / ∏ i : Fin N, ((d i).factorial : ℝ)) *
              ((∏ i : Fin N, u ^ (d i % 2)) * (∏ i : Fin N, sr ^ (d i))) :=
            mul_le_mul_of_nonneg_right hcard_le (by positivity)
        _ = C_d * ((2 * m - 1)‼ : ℝ) := by
            dsimp [C_d]; rw [Finset.prod_div_distrib, Finset.prod_mul_distrib]; ring
        _ = ∫ z : ℝ, C_d * |z| ^ (2 * m) ∂(ProbabilityTheory.gaussianReal 0 1) := by
            rw [← integral_abs_pow_two_mul_gaussianReal m, integral_const_mul]
        _ = ∫ z : ℝ, (∏ i : Fin N, g z i (d i)) ∂(ProbabilityTheory.gaussianReal 0 1) := by
            simp_rw [hprod_rw]
  have hu_pow : ∀ Γ : Finset (Interaction M N),
      Real.tanh h ^ (2 * (oddVertices Γ).card) = u ^ (oddVertices Γ).card :=
    fun _ ↦ pow_mul _ _ _
  simp_rw [hu_pow]
  have hint_d : ∀ d ∈ Fintype.piFinset t,
      Integrable (fun z : ℝ ↦ ∏ i : Fin N, g z i (d i)) (ProbabilityTheory.gaussianReal 0 1) := by
    intro d _
    let C_d : ℝ := ∏ i : Fin N, u ^ (d i % 2) * sr ^ (d i) / ((d i).factorial : ℝ)
    have heq : (fun z : ℝ ↦ ∏ i : Fin N, g z i (d i)) =
        fun z : ℝ ↦ C_d * |z| ^ (∑ i : Fin N, d i) := by
      ext z
      calc ∏ i : Fin N, g z i (d i)
          = ∏ i : Fin N, (u ^ (d i % 2) * sr ^ (d i) / ((d i).factorial : ℝ)) * |z| ^ (d i) :=
            Finset.prod_congr rfl fun i _ ↦ by dsimp [g]; rw [mul_pow]; ring
        _ = C_d * |z| ^ (∑ i : Fin N, d i) := by
            rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [heq]; exact (integrable_abs_pow_gaussianReal _).const_mul C_d
  refine (Finset.sum_le_sum hfiber).trans ?_
  rw [← integral_finsetSum _ hint_d]
  let K : ℝ := ((ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) / (N : ℝ) ^ 2) ^ b *
    Real.exp (ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2))
  have hpoint : ∀ z : ℝ,
      (∑ d ∈ Fintype.piFinset t, ∏ i : Fin N, g z i (d i)) ≤
        K * ((1 + z ^ 4) ^ b * Real.exp ((1 - η) * z ^ 2 / 2)) := fun z ↦ by
    rw [← Finset.prod_univ_sum]
    let x := sr * |z|
    have hx_nn : 0 ≤ x := by positivity
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ A),
      show Finset.univ.filter (· ∈ A) = A by ext; simp,
      show Finset.univ.filter (fun i : Fin N ↦ i ∉ A) = Finset.univ \ A by ext; simp]
    have hprodA : (∏ i ∈ A, ∑ k ∈ t i, g z i k) ≤
        ((u * x ^ 3 / 6 + x ^ 4 / 24) * Real.exp (x ^ 2 / 2)) ^ b := by
      rw [← hA, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [g]; positivity)
        fun i hi ↦ ?_
      dsimp [t]; simp only [hi, ↓reduceIte]
      exact vertex_sum_branching_le N hu_nn hx_nn
    have hcardAc : (Finset.univ \ A).card = N - b := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin,
        hA]
    have hprodAc : (∏ i ∈ Finset.univ \ A, ∑ k ∈ t i, g z i k) ≤
        Real.exp (u * x + x ^ 2 / 2) ^ (N - b) := by
      rw [← hcardAc, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [g]; positivity)
        fun i hi ↦ ?_
      have hiA : i ∉ A := (Finset.mem_sdiff.mp hi).2
      dsimp [t]; simp only [hiA, ↓reduceIte]
      exact vertex_sum_outside_le hu_nn hx_nn
    have hexp_step1 : (b : ℝ) * (x ^ 2 / 2) + ((N - b : ℕ) : ℝ) * (u * x + x ^ 2 / 2) ≤
        (N : ℝ) * u * x + (N : ℝ) * x ^ 2 / 2 := by
      rw [Nat.cast_sub hbN]
      nlinarith [mul_nonneg hu_nn hx_nn, Nat.cast_nonneg (α := ℝ) b]
    have hus3 : u * sr ^ 3 ≤ ρ₀ ^ 2 * β₀ ^ 3 / (N : ℝ) ^ 2 := by
      calc u * sr ^ 3 ≤ (ρ₀ ^ 2 / sN) * (β₀ / sN) ^ 3 :=
            mul_le_mul hu_le (pow_le_pow_left₀ hsr_nn hsr_le 3) (by positivity) (by positivity)
        _ = ρ₀ ^ 2 * β₀ ^ 3 / (sN ^ 2) ^ 2 := by ring
        _ = ρ₀ ^ 2 * β₀ ^ 3 / (N : ℝ) ^ 2 := by rw [hsN_sq]
    have hsr4 : sr ^ 4 ≤ β₀ ^ 4 / (N : ℝ) ^ 2 := by
      calc sr ^ 4 = r ^ 2 := by rw [← hsr_sq]; ring
        _ ≤ (β₀ ^ 2 / (N : ℝ)) ^ 2 := pow_le_pow_left₀ hr_nn hr_le 2
        _ = β₀ ^ 4 / (N : ℝ) ^ 2 := by ring
    have hbase_le : u * x ^ 3 / 6 + x ^ 4 / 24 ≤
        ((ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) / (N : ℝ) ^ 2) * (1 + z ^ 4) := by
      have hx3 : x ^ 3 = sr ^ 3 * |z| ^ 3 := by dsimp [x]; ring
      have hx4 : x ^ 4 = sr ^ 4 * z ^ 4 := by
        dsimp [x]; calc (sr * |z|) ^ 4 = sr ^ 4 * (|z| ^ 2) ^ 2 := by ring
          _ = sr ^ 4 * z ^ 4 := by rw [sq_abs]; ring
      rw [hx3, hx4]
      have hz3 := abs_pow_three_le_one_add_pow_four z
      have hz4_nn : 0 ≤ z ^ 4 := by rw [show z ^ 4 = (z ^ 2) ^ 2 by ring]; positivity
      calc u * (sr ^ 3 * |z| ^ 3) / 6 + sr ^ 4 * z ^ 4 / 24
          = (u * sr ^ 3 / 6) * |z| ^ 3 + (sr ^ 4 / 24) * z ^ 4 := by ring
        _ ≤ ((ρ₀ ^ 2 * β₀ ^ 3 / (N : ℝ) ^ 2) / 6) * (1 + z ^ 4) +
              ((β₀ ^ 4 / (N : ℝ) ^ 2) / 24) * (1 + z ^ 4) :=
            add_le_add (mul_le_mul (by linarith) hz3 (by positivity) (by positivity))
              (mul_le_mul (by linarith) (by linarith) hz4_nn (by positivity))
        _ = ((ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) / (N : ℝ) ^ 2) * (1 + z ^ 4) := by ring
    have hexp_step2 : (N : ℝ) * u * x + (N : ℝ) * x ^ 2 / 2 ≤
        ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2) + (1 - η) * z ^ 2 / 2 := by
      have hNusr : (N : ℝ) * u * sr ≤ ρ₀ ^ 2 * β₀ := by
        calc (N : ℝ) * u * sr = (N : ℝ) * (u * sr) := by ring
          _ ≤ (N : ℝ) * ((ρ₀ ^ 2 / sN) * (β₀ / sN)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hu_le hsr_le hsr_nn (by positivity)) hN_pos.le
          _ = (N : ℝ) * (ρ₀ ^ 2 * β₀) / sN ^ 2 := by ring
          _ = ρ₀ ^ 2 * β₀ := by rw [hsN_sq]; field_simp [hN_pos.ne']
      have hNr : (N : ℝ) * r ≤ β₀ ^ 2 :=
        (mul_le_mul_of_nonneg_left hr_le hN_pos.le).trans_eq (mul_div_cancel₀ _ hN_pos.ne')
      have hx2 : x ^ 2 = r * z ^ 2 := by dsimp [x]; rw [mul_pow, sq_abs, hsr_sq]
      have hlin : (N : ℝ) * u * x + (N : ℝ) * x ^ 2 / 2 ≤
          ρ₀ ^ 2 * β₀ * |z| + β₀ ^ 2 * z ^ 2 / 2 := by
        rw [hx2]
        have h1 : (N : ℝ) * u * (sr * |z|) ≤ ρ₀ ^ 2 * β₀ * |z| := by
          simpa [mul_assoc] using mul_le_mul_of_nonneg_right hNusr (abs_nonneg z)
        have h2 : (N : ℝ) * (r * z ^ 2) / 2 ≤ β₀ ^ 2 * z ^ 2 / 2 := by
          linarith [mul_le_mul_of_nonneg_right hNr (sq_nonneg z)]
        exact add_le_add h1 h2
      have h1m : 0 < 1 - β₀ ^ 2 := sub_pos.mpr hβ0_sq
      have hsq_comp : ρ₀ ^ 2 * β₀ * |z| + β₀ ^ 2 * z ^ 2 / 2 ≤
          ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2) + (1 - η) * z ^ 2 / 2 := by
        rw [← sub_nonneg, show ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2) + (1 - η) * z ^ 2 / 2 -
            (ρ₀ ^ 2 * β₀ * |z| + β₀ ^ 2 * z ^ 2 / 2) =
            (ρ₀ ^ 2 * β₀ - ((1 - β₀ ^ 2) / 2) * |z|) ^ 2 / (1 - β₀ ^ 2) by
          dsimp [η]; rw [← sq_abs z]; field_simp [h1m.ne']; ring]
        positivity
      exact hlin.trans hsq_comp
    calc (∏ i ∈ A, ∑ k ∈ t i, g z i k) * (∏ i ∈ Finset.univ \ A, ∑ k ∈ t i, g z i k)
        ≤ ((u * x ^ 3 / 6 + x ^ 4 / 24) * Real.exp (x ^ 2 / 2)) ^ b *
            Real.exp (u * x + x ^ 2 / 2) ^ (N - b) :=
          mul_le_mul hprodA hprodAc
            (Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp [g]; positivity)
            (by positivity)
      _ = (u * x ^ 3 / 6 + x ^ 4 / 24) ^ b *
            Real.exp ((b : ℝ) * (x ^ 2 / 2) + ((N - b : ℕ) : ℝ) * (u * x + x ^ 2 / 2)) := by
          rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
      _ ≤ (((ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) / (N : ℝ) ^ 2) * (1 + z ^ 4)) ^ b *
            Real.exp (ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2) + (1 - η) * z ^ 2 / 2) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hbase_le b)
            (Real.exp_le_exp.mpr (hexp_step1.trans hexp_step2)) (by positivity) (by positivity)
      _ = K * ((1 + z ^ 4) ^ b * Real.exp ((1 - η) * z ^ 2 / 2)) := by
          dsimp [K]; rw [mul_pow, Real.exp_add]; ring
  exact (integral_mono (integrable_finsetSum _ hint_d)
    ((integrable_add_pow_four_mul_exp_gaussianReal hη_pos b).const_mul K) hpoint).trans_eq
    (integral_const_mul K _)

/-- **Lemma 4.1 (`\label{lem:sk-branching-mass}`, `\eqref{eq:sk-branching-mass}`)**: in the
subcritical weak-field regime for the SK model, for every integer $1 \le b \le N$,
$$M^{\mathrm{SK}}_{N, b} \le C_{\mathrm{SK}} \left(\frac{A_{\mathrm{SK}} b}{N}\right)^b
  \le C_{\mathrm{SK}} e^{-\Phi_N(b)}.$$ -/
theorem skBranchingMass_le {M : MixedSpinOrders} (hM : M.IsSK) {μ : Measure ℝ}
    (hμ : IsSymmetricUnitVariance μ) {β₀ ρ₀ : ℝ} {N : ℕ} {β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : 2 ≤ N)
    {b : ℕ} (hb1 : 1 ≤ b) (hbN : b ≤ N) :
    skBranchingMass (M := M) μ N β h b ≤
      skMassConst β₀ ρ₀ * (skBaseConst β₀ ρ₀ * (b : ℝ) / (N : ℝ)) ^ b ∧
    skMassConst β₀ ρ₀ * (skBaseConst β₀ ρ₀ * (b : ℝ) / (N : ℝ)) ^ b ≤
      skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N b) := by
  have hβ0_pos : 0 < β₀ := hr.beta0_pos
  have hρ0_pos : 0 < ρ₀ := hr.rho0_pos
  have hβ0_sq : β₀ ^ 2 < 1 := by
    simpa [secondMomentThresholdSq_eq_one_of_isSK hM] using hr.beta0_sq_lt
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hN)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  refine ⟨?_, ?_⟩
  · rw [skBranchingMass_def]
    let P_b := (Finset.univ : Finset (Fin N)).powersetCard b
    have hmaps : Set.MapsTo (fun Γ : Finset (Interaction M N) ↦ branchingVertices Γ)
        (((Finset.univ : Finset (Finset (Interaction M N))).filter
          (fun Γ ↦ (branchingVertices Γ).card = b)) : Set _)
        (P_b : Set (Finset (Fin N))) := fun _ hΓ ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hΓ).2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    let η : ℝ := (1 - β₀ ^ 2) / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    have hη_le_one : η ≤ 1 := by dsimp [η]; nlinarith [sq_nonneg β₀]
    have hA_bound : ∀ A ∈ P_b,
        (∑ Γ ∈ ((Finset.univ : Finset (Finset (Interaction M N))).filter
              (fun Γ ↦ (branchingVertices Γ).card = b)).filter (fun Γ ↦ branchingVertices Γ = A),
            Real.tanh h ^ (2 * (oddVertices Γ).card) * (edgeSecondMoment M μ N β 2) ^ Γ.card) ≤
          ((ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) / (N : ℝ) ^ 2) ^ b *
            Real.exp (ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2)) *
            ∫ z : ℝ, (1 + z ^ 4) ^ b * Real.exp ((1 - η) * z ^ 2 / 2)
              ∂(ProbabilityTheory.gaussianReal 0 1) := by
      intro A hA
      have hAc : A.card = b := (Finset.mem_powersetCard.mp hA).2
      have hfib_eq : ((Finset.univ : Finset (Finset (Interaction M N))).filter
            (fun Γ ↦ (branchingVertices Γ).card = b)).filter (fun Γ ↦ branchingVertices Γ = A) =
          (Finset.univ : Finset (Finset (Interaction M N))).filter
            (fun Γ ↦ branchingVertices Γ = A) := by
        ext Γ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hEq; rw [hEq, hAc]
      rw [hfib_eq]
      exact branching_set_mass_le_tilted_gaussian hM hμ hr hN hbN hAc
    have hsumA := (Finset.sum_le_sum hA_bound).trans_eq
      (by rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul])
    have htilt_le : ∫ z : ℝ, (1 + z ^ 4) ^ b * Real.exp ((1 - η) * z ^ 2 / 2)
          ∂(ProbabilityTheory.gaussianReal 0 1) ≤
        η ^ (-(1 / 2 : ℝ)) * (32 * (b : ℝ) ^ 2 / η ^ 2) ^ b := by
      rw [integral_add_pow_four_mul_exp_gaussianReal hη_pos b]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hη_pos.le _)
      have hp_int : Integrable (fun u : ℝ ↦ (1 + η ^ (-2 : ℤ) * u ^ 4) ^ b)
          (ProbabilityTheory.gaussianReal 0 1) := by
        have hbinom : (fun u : ℝ ↦ (1 + η ^ (-2 : ℤ) * u ^ 4) ^ b) =
            fun u : ℝ ↦ ∑ k ∈ Finset.range (b + 1),
              ((b.choose k : ℝ) * (η ^ (-2 : ℤ)) ^ k) * u ^ (4 * k) := by
          ext u; rw [add_comm, add_pow]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [one_pow, mul_one, mul_pow, ← pow_mul]; ring
        rw [hbinom]
        exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_gaussianReal _).const_mul _
      have hrhs_int : Integrable
          (fun u : ℝ ↦ (2 : ℝ) ^ (b - 1) * (1 + (η ^ (-2 : ℤ)) ^ b * u ^ (4 * b)))
          (ProbabilityTheory.gaussianReal 0 1) :=
        ((integrable_const (1 : ℝ)).add
          ((integrable_pow_gaussianReal (4 * b)).const_mul _)).const_mul _
      have hconv : ∀ u : ℝ, (1 + η ^ (-2 : ℤ) * u ^ 4) ^ b ≤
          (2 : ℝ) ^ (b - 1) * (1 + (η ^ (-2 : ℤ)) ^ b * u ^ (4 * b)) := fun u ↦ by
        have ht_nn : 0 ≤ η ^ (-2 : ℤ) * u ^ 4 := by
          rw [zpow_neg, zpow_two, show u ^ 4 = (u ^ 2) ^ 2 by ring]; positivity
        exact (one_add_pow_le_two_pow_mul hb1 ht_nn).trans_eq (by rw [mul_pow, ← pow_mul])
      have hint_le := integral_mono hp_int hrhs_int hconv
      rw [integral_const_mul, integral_add (integrable_const 1)
        ((integrable_pow_gaussianReal (4 * b)).const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        show 4 * b = 2 * (2 * b) by ring, integral_pow_two_mul_gaussianReal (2 * b)] at hint_le
      have hdf_le : ((2 * (2 * b) - 1)‼ : ℝ) ≤ (16 * (b : ℝ) ^ 2) ^ b := by
        have h1 : ((2 * (2 * b) - 1)‼ : ℝ) ≤ ((2 * (2 * b)) ^ (2 * b) : ℝ) :=
          by exact_mod_cast doubleFactorial_two_mul_sub_one_le (2 * b)
        exact h1.trans_eq (by rw [pow_mul]; congr 1; ring)
      have hη_zpow : (η ^ (-2 : ℤ)) ^ b = (1 / η ^ 2) ^ b := by
        congr 1; rw [zpow_neg, zpow_two]; ring
      have h1_le_ratio : 1 ≤ (16 * (b : ℝ) ^ 2 / η ^ 2) ^ b := by
        refine one_le_pow₀ ((le_div_iff₀ (pow_pos hη_pos 2)).mpr ?_)
        have hb2 : (1 : ℝ) ≤ b := Nat.one_le_cast.mpr hb1
        nlinarith [pow_le_one₀ (n := 2) hη_pos.le hη_le_one]
      calc ∫ u : ℝ, (1 + η ^ (-2 : ℤ) * u ^ 4) ^ b ∂(ProbabilityTheory.gaussianReal 0 1)
          ≤ (2 : ℝ) ^ (b - 1) * (1 + (η ^ (-2 : ℤ)) ^ b * ((2 * (2 * b) - 1)‼ : ℝ)) := hint_le
        _ ≤ (2 : ℝ) ^ (b - 1) * (1 + (1 / η ^ 2) ^ b * (16 * (b : ℝ) ^ 2) ^ b) := by
            rw [hη_zpow]
            exact mul_le_mul_of_nonneg_left
              (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdf_le (by positivity)))
              (by positivity)
        _ = (2 : ℝ) ^ (b - 1) * (1 + (16 * (b : ℝ) ^ 2 / η ^ 2) ^ b) := by
            rw [← mul_pow]; congr 3; ring
        _ ≤ (2 : ℝ) ^ (b - 1) * (2 * (16 * (b : ℝ) ^ 2 / η ^ 2) ^ b) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (32 * (b : ℝ) ^ 2 / η ^ 2) ^ b := by
            rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hb1, ← mul_pow]; congr 1; ring
    have h1m : 0 < 1 - β₀ ^ 2 := sub_pos.mpr hβ0_sq
    have hη_rpow : η ^ (-(1 / 2 : ℝ)) = Real.sqrt (2 / (1 - β₀ ^ 2)) := by
      rw [Real.rpow_neg hη_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_inv]
      congr 1; dsimp [η]; field_simp [h1m.ne']
    refine hsumA.trans ?_
    calc (Nat.choose N b : ℝ) *
            (((ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) / (N : ℝ) ^ 2) ^ b *
              Real.exp (ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2)) *
              ∫ z : ℝ, (1 + z ^ 4) ^ b * Real.exp ((1 - η) * z ^ 2 / 2)
                ∂(ProbabilityTheory.gaussianReal 0 1))
        ≤ (Real.exp 1 * (N : ℝ) / (b : ℝ)) ^ b *
            (((ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) / (N : ℝ) ^ 2) ^ b *
              Real.exp (ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2)) *
              (η ^ (-(1 / 2 : ℝ)) * (32 * (b : ℝ) ^ 2 / η ^ 2) ^ b)) :=
          mul_le_mul (choose_le_exp_mul_div_pow N hb1)
            (mul_le_mul_of_nonneg_left htilt_le (by positivity))
            (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)) (by positivity)
      _ = (η ^ (-(1 / 2 : ℝ)) * Real.exp (ρ₀ ^ 4 * β₀ ^ 2 / (1 - β₀ ^ 2))) *
            ((Real.exp 1 * (N : ℝ) / (b : ℝ)) *
              ((ρ₀ ^ 2 * β₀ ^ 3 / 6 + β₀ ^ 4 / 24) / (N : ℝ) ^ 2) *
              (32 * (b : ℝ) ^ 2 / η ^ 2)) ^ b := by rw [mul_pow, mul_pow]; ring
      _ = skMassConst β₀ ρ₀ * (skBaseConst β₀ ρ₀ * (b : ℝ) / (N : ℝ)) ^ b := by
          rw [hη_rpow, skMassConst_def, skBaseConst_def]
          congr 2; dsimp [η]; field_simp [hN_pos.ne', hb_pos.ne', h1m.ne']; ring
  · have hC_pos : 0 < skMassConst β₀ ρ₀ := skMassConst_pos hβ0_sq
    have hA_pos : 0 < skBaseConst β₀ ρ₀ := skBaseConst_pos hβ0_pos hβ0_sq hρ0_pos.le
    have hCstar_pos : 0 < skScaleConst β₀ ρ₀ := skScaleConst_pos β₀ ρ₀
    refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
    refine (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (skBaseConst_le_skScaleConst β₀ ρ₀) hb_pos.le) hN_pos.le)
      b).trans_eq ?_
    rw [skSupportScale_of_pos β₀ ρ₀ N hb_pos]
    have hratio_pos : 0 < skScaleConst β₀ ρ₀ * (b : ℝ) / (N : ℝ) := by positivity
    have hlog_inv : -((b : ℝ) * Real.log ((N : ℝ) / (skScaleConst β₀ ρ₀ * (b : ℝ)))) =
        Real.log (skScaleConst β₀ ρ₀ * (b : ℝ) / (N : ℝ)) * (b : ℝ) := by
      rw [← inv_div ((N : ℝ)) (skScaleConst β₀ ρ₀ * (b : ℝ)), Real.log_inv]; ring
    rw [hlog_inv, ← Real.rpow_def_of_pos hratio_pos, Real.rpow_natCast]

end GaussianAndBranchingMass

/-! ### 4. SK Truncation Mean-Square Error Bound (Proposition 4.2) -/

section TruncationError

private lemma skSupportScale_sub_ge_two_mul {β₀ ρ₀ : ℝ} {N : ℕ} (hN : 1 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_deriv : 2 ≤ Real.log (1 / (skScaleConst β₀ ρ₀ * γ)) - 1)
    {a c : ℝ} (ha : 0 < a) (hac : a ≤ c) (hc : c ≤ γ * (N : ℝ)) :
    2 * (c - a) ≤ skSupportScale β₀ ρ₀ N c - skSupportScale β₀ ρ₀ N a := by
  let C := skScaleConst β₀ ρ₀
  have hC_pos : 0 < C := skScaleConst_pos β₀ ρ₀
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let K := Real.log ((N : ℝ) / C)
  let g : ℝ → ℝ := fun t ↦ K * t - t * Real.log t - 2 * t
  have hsub_ne : Set.Icc a c ⊆ ({0} : Set ℝ)ᶜ :=
    fun _ ht ↦ Set.mem_compl_singleton_iff.mpr (ha.trans_le ht.1).ne'
  have hcont : ContinuousOn g (Set.Icc a c) :=
    ((continuousOn_const.mul continuousOn_id).sub
      (continuousOn_id.mul (Real.continuousOn_log.mono hsub_ne))).sub
      (continuousOn_const.mul continuousOn_id)
  have hmono : MonotoneOn g (Set.Icc a c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a c) hcont (fun t ht ↦ ?_) fun t ht ↦ ?_
    · rw [interior_Icc] at ht
      have ht_pos : 0 < t := ha.trans ht.1
      exact ((((hasDerivAt_id t).const_mul K).sub
        ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne'))).sub
        ((hasDerivAt_id t).const_mul 2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at ht
      have ht_pos : 0 < t := ha.trans ht.1
      have ht_le : t ≤ γ * (N : ℝ) := ht.2.le.trans hc
      have hd : HasDerivAt g (K * 1 - (1 * Real.log t + t * t⁻¹) - 2 * 1) t :=
        (((hasDerivAt_id t).const_mul K).sub
          ((hasDerivAt_id t).mul (Real.hasDerivAt_log ht_pos.ne'))).sub
          ((hasDerivAt_id t).const_mul 2)
      rw [hd.deriv, mul_inv_cancel₀ ht_pos.ne']
      have hlog_t : K - Real.log t = Real.log ((N : ℝ) / (C * t)) := by
        dsimp [K]; rw [← Real.log_div (div_pos hN_pos hC_pos).ne' ht_pos.ne', div_div]
      have hlog_mono : Real.log (1 / (C * γ)) ≤ Real.log ((N : ℝ) / (C * t)) := by
        rw [show 1 / (C * γ) = (N : ℝ) / (C * (γ * (N : ℝ))) by
          field_simp [hN_pos.ne', hC_pos.ne', hγ0.ne']]
        exact Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left hN_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left ht_le hC_pos.le))
      linarith
  have hga_le : g a ≤ g c := hmono ⟨le_rfl, hac⟩ ⟨hac, le_rfl⟩ hac
  have hphi_eq : ∀ t : ℝ, 0 < t → skSupportScale β₀ ρ₀ N t = K * t - t * Real.log t := fun t ht ↦ by
    rw [skSupportScale_of_pos β₀ ρ₀ N ht]; dsimp [K, C]
    rw [← div_div, Real.log_div (div_pos hN_pos hC_pos).ne' ht.ne']; ring
  rw [hphi_eq c (ha.trans_le hac), hphi_eq a ha]
  dsimp [g] at hga_le; linarith

private lemma sum_exp_neg_two_mul_le_two (K : ℕ) :
    ∑ j ∈ Finset.range K, (Real.exp (-2 : ℝ)) ^ j ≤ 2 := by
  let r : ℝ := Real.exp (-2 : ℝ)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_le_half : r ≤ 1 / 2 := by
    have hinv : (Real.exp 2)⁻¹ ≤ (3 : ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (2 : ℝ)])
    rw [show r = (Real.exp 2)⁻¹ from Real.exp_neg 2]; linarith
  have hgeom : (r - 1) * ∑ j ∈ Finset.range K, r ^ j = r ^ K - 1 :=
    mul_comm (∑ j ∈ Finset.range K, r ^ j) (r - 1) ▸ geom_sum_mul r K
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range K, r ^ j :=
    Finset.sum_nonneg fun _ _ ↦ pow_nonneg hr_pos.le _
  have hhalf : (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, r ^ j ≤
      (1 - r) * ∑ j ∈ Finset.range K, r ^ j :=
    mul_le_mul_of_nonneg_right (by linarith) hsum_nn
  linarith [pow_nonneg hr_pos.le K]

/-- **Proposition 4.2 (`\label{prop:sk-truncation}`, `\eqref{eq:sk-truncation}`)**: mean-square
error of the branching-and-edge truncated SK cluster sum $T^{\mathrm{SK}}_{N, D, L}$ for
$0 \le D < \lfloor \gamma N \rfloor$ and $L \ge 1$:
$$\mathbb E\bigl|\widehat Z_N - T^{\mathrm{SK}}_{N, D, L}\bigr|^2
  \le C_+ \theta^{2(L + 1)} + 2 C_{\mathrm{SK}} e^{-\Phi_N(D + 1)} + C_+ \theta^{3 \gamma N}.$$ -/
theorem sk_truncation_error {M : MixedSpinOrders} (hM : M.IsSK) {N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {μ : Measure ℝ} {J : Ω → Interaction M N → ℝ}
    (hJ : IsIIDDisorder M N P μ J) {β₀ ρ₀ β h : ℝ}
    (hr : InWeakFieldRegime M β₀ ρ₀ N β h) (hN : 2 ≤ N)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 4)
    (hγ_deriv : 2 ≤ Real.log (1 / (skScaleConst β₀ ρ₀ * γ)) - 1)
    {D L : ℕ} (hD : D < ⌊γ * (N : ℝ)⌋₊) (hL : 1 ≤ L) :
    ∫ ω, (normPartitionFn M N β h (J ω) -
        skRetainedSum N h (edgeWeight M N β (J ω)) D L) ^ 2 ∂P ≤
      massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * (L + 1)) +
        2 * skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)) +
        massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (3 * γ * (N : ℝ)) := by
  let R := (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ (branchingVertices Γ).card ≤ D ∧ Γ.card ≤ L)
  simp_rw [skRetainedSum_def]
  rw [truncation_isometry M N hJ β h R]
  let B : ℕ := ⌊γ * (N : ℝ)⌋₊
  let w : Finset (Interaction M N) → ℝ := fun Γ ↦
    Real.tanh h ^ (2 * (oddVertices Γ).card) * ∏ e ∈ Γ, edgeSecondMoment M μ N β e.1.card
  have hw_nn : ∀ Γ, 0 ≤ w Γ := fun Γ ↦ mul_nonneg
    (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    (Finset.prod_nonneg fun e _ ↦ edgeSecondMoment_nonneg M μ N β e.1.card)
  let S₁ := (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ (L : ℝ) < (Γ.card : ℝ))
  let S₂ := (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ D + 1 ≤ (branchingVertices Γ).card ∧ (branchingVertices Γ).card ≤ B)
  let S₃ := (Finset.univ : Finset (Finset (Interaction M N))).filter
    (fun Γ ↦ B < (branchingVertices Γ).card)
  have hcover : Finset.univ \ R ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro Γ hΓ
    have hnot : ¬ ((branchingVertices Γ).card ≤ D ∧ Γ.card ≤ L) := by simpa [R] using hΓ
    by_cases hcard : L < Γ.card
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.cast_lt.mpr hcard⟩))
    · by_cases hbr_le : (branchingVertices Γ).card ≤ B
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hbr_le⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
  have hsplit : (∑ Γ ∈ Finset.univ \ R, w Γ) ≤
      (∑ Γ ∈ S₁, w Γ) + (∑ Γ ∈ S₂, w Γ) + (∑ Γ ∈ S₃, w Γ) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ hw_nn _).trans
      ((sum_union_le_of_nonneg hw_nn).trans (add_le_add (sum_union_le_of_nonneg hw_nn) le_rfl))
  have hmax : M.maxOrder ≤ N := (MixedSpinOrders.maxOrder_eq_two_of_isSK hM).symm ▸ hN
  have hL0 : 0 ≤ (L : ℝ) := zero_le_one.trans (Nat.one_le_cast.mpr hL)
  have hsum1 : ∑ Γ ∈ S₁, w Γ ≤ massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (2 * (L + 1)) := by
    simpa [S₁, w, Nat.floor_natCast] using
      (sum_edgeSecondMoment_card_gt_le M hJ.law_symm_unit hmax hr hL0).1
  have hsum2 : ∑ Γ ∈ S₂, w Γ ≤
      2 * skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)) := by
    have hmaps2 : Set.MapsTo (fun Γ : Finset (Interaction M N) ↦ (branchingVertices Γ).card)
        (S₂ : Set _) (Finset.Icc (D + 1) B : Set ℕ) :=
      fun _ hΓ ↦ Finset.mem_Icc.mpr (Finset.mem_filter.mp hΓ).2
    have hfib2 : ∑ Γ ∈ S₂, w Γ =
        ∑ b ∈ Finset.Icc (D + 1) B, skBranchingMass (M := M) μ N β h b := by
      rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [skBranchingMass_def]
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      have hset : S₂.filter (fun Γ ↦ (branchingVertices Γ).card = b) =
          (Finset.univ : Finset (Finset (Interaction M N))).filter
            (fun Γ ↦ (branchingVertices Γ).card = b) := by
        ext Γ; simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h ▸ hb1, h ▸ hb2⟩, h⟩⟩
      rw [hset]
      exact Finset.sum_congr rfl fun Γ _ ↦ by
        dsimp [w]; rw [prod_edgeSecondMoment_eq_pow_of_isSK hM]
    rw [hfib2]
    have hB_le_γN : (B : ℝ) ≤ γ * (N : ℝ) := Nat.floor_le (by positivity)
    have hB_le_N : B ≤ N := Nat.floor_le_of_le (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
    have hβ0_sq : β₀ ^ 2 < 1 := by
      simpa [secondMomentThresholdSq_eq_one_of_isSK hM] using hr.beta0_sq_lt
    have hC_pos : 0 < skMassConst β₀ ρ₀ := skMassConst_pos hβ0_sq
    have hb_term : ∀ b ∈ Finset.Icc (D + 1) B,
        skBranchingMass (M := M) μ N β h b ≤
          skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)) *
            (Real.exp (-2 : ℝ)) ^ (b - (D + 1)) := by
      intro b hb
      obtain ⟨hbD, hbB⟩ := Finset.mem_Icc.mp hb
      have hmass := (skBranchingMass_le hM hJ.law_symm_unit hr hN (by omega)
        (hbB.trans hB_le_N)).1.trans
        (skBranchingMass_le hM hJ.law_symm_unit hr hN (by omega) (hbB.trans hB_le_N)).2
      have hmvt := skSupportScale_sub_ge_two_mul (Nat.one_le_of_lt hN) hγ0 hγ_deriv
        (by positivity : (0 : ℝ) < (D : ℝ) + 1) (by exact_mod_cast hbD : (D : ℝ) + 1 ≤ (b : ℝ))
        ((Nat.cast_le.mpr hbB).trans hB_le_γN)
      have hexp_le : Real.exp (-skSupportScale β₀ ρ₀ N b) ≤
          Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)) * (Real.exp (-2 : ℝ)) ^ (b - (D + 1)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        rw [Nat.cast_sub hbD, Nat.cast_add, Nat.cast_one]
        linarith
      exact hmass.trans ((mul_le_mul_of_nonneg_left hexp_le hC_pos.le).trans_eq (by ring))
    have hreindex : ∑ b ∈ Finset.Icc (D + 1) B, (Real.exp (-2 : ℝ)) ^ (b - (D + 1)) =
        ∑ j ∈ Finset.range (B - D - 1 + 1), (Real.exp (-2 : ℝ)) ^ j := by
      have hDB : D < B := hD
      refine Finset.sum_bij (fun b _ ↦ b - (D + 1))
        (fun b hb ↦ by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hb; exact Finset.mem_range.mpr (by omega))
        (fun _ hb₁ _ hb₂ _ ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hb₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hb₂; omega)
        (fun j hj ↦ ⟨D + 1 + j,
          Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩, by omega⟩)
        (fun _ _ ↦ rfl)
    calc ∑ b ∈ Finset.Icc (D + 1) B, skBranchingMass (M := M) μ N β h b
        ≤ skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)) *
            ∑ j ∈ Finset.range (B - D - 1 + 1), (Real.exp (-2 : ℝ)) ^ j := by
          refine (Finset.sum_le_sum hb_term).trans_eq ?_
          rw [← Finset.mul_sum, hreindex]
      _ ≤ 2 * skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)) := by
          have := mul_le_mul_of_nonneg_left (sum_exp_neg_two_mul_le_two (B - D - 1 + 1))
            (by positivity : 0 ≤ skMassConst β₀ ρ₀ * Real.exp (-skSupportScale β₀ ρ₀ N (D + 1)))
          linarith
  have hsum3 : ∑ Γ ∈ S₃, w Γ ≤
      massBoundConst M β₀ ρ₀ * (tempRatio M β₀) ^ (3 * γ * (N : ℝ)) := by
    let S₃' := (Finset.univ : Finset (Finset (Interaction M N))).filter
      (fun Γ ↦ 3 * γ * (N : ℝ) / 2 < (Γ.card : ℝ))
    have hsub3 : S₃ ⊆ S₃' := by
      intro Γ hΓ
      have hγN_lt : γ * (N : ℝ) < ((branchingVertices Γ).card : ℝ) :=
        Nat.lt_of_floor_lt (Finset.mem_filter.mp hΓ).2
      have hdeg_ge : 3 * (branchingVertices Γ).card ≤ 2 * Γ.card := by
        calc 3 * (branchingVertices Γ).card
            = ∑ _i ∈ branchingVertices Γ, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ i ∈ branchingVertices Γ, hyperDegree Γ i :=
              Finset.sum_le_sum fun i hi ↦ (mem_branchingVertices_iff Γ i).mp hi
          _ ≤ ∑ i : Fin N, hyperDegree Γ i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
          _ = 2 * Γ.card := sum_hyperDegree_eq_two_mul_card hM Γ
      have hdeg_real : (3 : ℝ) * ((branchingVertices Γ).card : ℝ) ≤ 2 * (Γ.card : ℝ) :=
        by exact_mod_cast hdeg_ge
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
    have htail := sum_edgeSecondMoment_card_gt_le_rpow M hJ.law_symm_unit hmax hr
      (by positivity : 0 ≤ 3 * γ * (N : ℝ) / 2)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun _ _ _ ↦ hw_nn _).trans
      (by simpa [S₃', w, show 2 * (3 * γ * (N : ℝ) / 2) = 3 * γ * (N : ℝ) by ring] using htail)
  exact hsplit.trans (add_le_add (add_le_add hsum1 hsum2) hsum3)

/-- Concrete intended-domain non-vacuity check: the canonical SK model `skOrders` admits concrete
non-degenerate parameters $(\beta_0, \rho_0, \gamma, N, \beta, h, D, L)$ jointly satisfying all
hypotheses of `skBranchingMass_le` and `sk_truncation_error`. -/
theorem exists_sk_truncation_regime :
    ∃ (β₀ ρ₀ γ : ℝ) (N : ℕ) (β h : ℝ) (D L : ℕ),
      skOrders.IsSK ∧
      InWeakFieldRegime skOrders β₀ ρ₀ N β h ∧
      2 ≤ N ∧ 0 < γ ∧ γ < 1 / 4 ∧
      2 ≤ Real.log (1 / (skScaleConst β₀ ρ₀ * γ)) - 1 ∧
      1 ≤ D ∧ D < ⌊γ * (N : ℝ)⌋₊ ∧ 1 ≤ L := by
  let β₀ : ℝ := 1 / 2
  let ρ₀ : ℝ := 1
  let C : ℝ := skScaleConst β₀ ρ₀
  have h1C : 1 ≤ C := one_le_skScaleConst β₀ ρ₀
  have hC_pos : 0 < C := zero_lt_one.trans_le h1C
  let γ : ℝ := 1 / (C * Real.exp 4)
  have hexp4_gt : (4 : ℝ) < Real.exp 4 := by linarith [Real.add_one_le_exp (4 : ℝ)]
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ < 1 / 4 := by
    dsimp [γ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]; nlinarith
  have hγ_deriv : 2 ≤ Real.log (1 / (C * γ)) - 1 := by
    rw [show 1 / (C * γ) = Real.exp 4 by dsimp [γ]; field_simp [hC_pos.ne', (Real.exp_pos 4).ne'],
      Real.log_exp]
    norm_num
  let N : ℕ := ⌈2 / γ⌉₊ + 2
  have hN2 : 2 ≤ N := by dsimp [N]; omega
  have hfloor : 2 ≤ ⌊γ * (N : ℝ)⌋₊ := by
    refine Nat.le_floor ?_
    have hceil : 2 / γ ≤ (⌈2 / γ⌉₊ : ℝ) := Nat.le_ceil (2 / γ)
    have hN_ge : 2 / γ ≤ (N : ℝ) := by dsimp [N]; push_cast; linarith
    have hmul := mul_le_mul_of_nonneg_left hN_ge hγ0.le
    rw [mul_div_cancel₀ _ hγ0.ne'] at hmul
    exact_mod_cast hmul
  refine ⟨β₀, ρ₀, γ, N, 1 / 4, 0, 1, 1, skOrders_isSK, ?_, hN2, hγ0, hγ1, hγ_deriv,
    le_rfl, by omega, le_rfl⟩
  rw [inWeakFieldRegime_iff, skOrders_secondMomentThresholdSq]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  simp only [abs_zero]; positivity

end TruncationError

end Papers.arxiv_2610_37630
