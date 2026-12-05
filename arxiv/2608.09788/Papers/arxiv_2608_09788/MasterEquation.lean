module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason LaRuez, Brendan Rooney, "Preferential
   Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs", arXiv:2608.09788,
   https://arxiv.org/abs/2608.09788. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Probability.StrongLaw
public import TauCeti.Probability.StrongLaw

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Strong Law of Large Numbers and Mean-Field Approximate Master Equation

This module formalizes the dynamical derivation of the stationary hyperdegree distribution in
LaRuez and Rooney, *Preferential Attachment as a Simpliciality-Enforcing Mechanism in Hypergraphs*
(arXiv:2608.09788, Section 3.2 and Appendix A):

1. **Strong Law of Large Numbers (`cumVerts`, `cumDegree`)**:
   Almost sure convergence of `|V_t| / t`, `D_t / t`, and `|V_t| / D_t` for pairwise independent
   identically distributed step counts `(X_t)` and hyperedge sizes `(Y_t)`, together with the
   canonical i.i.d. product-measure specialization on `Measure.infinitePi`.
2. **Exact Node-Averaging Identities (`ameNodeRHS`, `ameAvgStep`)**:
   Exact algebraic equivalence between averaging the single-node approximate master equation (AME)
   over existing nodes (plus newly added degree-`1` nodes) and the time-dependent recursion,
   exact discrete difference rearrangement, and the stationary limit recursion.
3. **Unconditional Discrete-Time Mean-Field Convergence (`meanFieldAME`)**:
   General contractive affine sequence convergence lemma (`tendsto_of_affine_contraction`),
   induction-on-degree convergence `meanFieldAME x y V D P₀ t d → P_star d` for all `d`, and
   exact finite-support mass conservation and nonnegativity.

## Main declarations

* `Papers.arxiv_2608_09788.cumVerts`, `cumDegree` — cumulative vertex count and total hyperdegree.
* `Papers.arxiv_2608_09788.tendsto_cumVerts_div_nat_ae`, `tendsto_cumDegree_div_nat_ae`,
  `tendsto_cumVerts_div_cumDegree_ae`, `tendsto_cumVerts_div_cumDegree_infinitePi_ae` —
  almost sure SLLN convergence of normalized cumulative counts and their ratio.
* `Papers.arxiv_2608_09788.ameNodeRHS`, `ameAvgStep` — single-node AME and node-averaged step.
* `Papers.arxiv_2608_09788.ameAvgStep_eq_node_average` — exact node-averaging identity.
* `Papers.arxiv_2608_09788.ameAvgStep_rearrangement` — discrete difference identity.
* `Papers.arxiv_2608_09788.ame_stationary_recursion` — stationary limit recursion.
* `Papers.arxiv_2608_09788.meanFieldAME` — discrete-time mean-field AME trajectory.
* `Papers.arxiv_2608_09788.tendsto_of_affine_contraction` — general affine contraction limit.
* `Papers.arxiv_2608_09788.meanFieldAME_tendsto` — unconditional convergence to the stationary
  hyperdegree recursion.
* `Papers.arxiv_2608_09788.sum_meanFieldAME_eq_one`, `meanFieldAME_nonneg` — mass conservation
  and nonnegativity.

## Source correspondence

* Section 3.2 & Appendix A (Setup and SLLN): `cumVerts`, `cumDegree`,
  `tendsto_cumVerts_div_nat_ae`, `tendsto_cumDegree_div_nat_ae`,
  `tendsto_cumVerts_div_cumDegree_ae`, `tendsto_cumVerts_div_cumDegree_infinitePi_ae`.
* Appendix A (AME and node averaging): `ameNodeRHS`, `ameAvgStep`, `ameAvgStep_eq_node_average`,
  `ameAvgStep_rearrangement`.
* Appendix A (Stationary limit): `ame_stationary_recursion`, plus the unconditional discrete-time
  justification `meanFieldAME_tendsto` under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology

namespace Papers.arxiv_2608_09788

/-! ### Part 1: Strong Law of Large Numbers for Vertex Count and Total Hyperdegree -/

section SLLN

/-- Cumulative number of added vertices up to time `t` from per-step vertex counts `X`. -/
def cumVerts {Ω : Type*} (X : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range t, X i ω

/-- Cumulative total hyperdegree up to time `t` from per-step hyperedge sizes `Y`. -/
def cumDegree {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) : ℕ :=
  ∑ i ∈ Finset.range t, Y i ω

lemma cumVerts_def {Ω : Type*} (X : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    cumVerts X t ω = ∑ i ∈ Finset.range t, X i ω := rfl

lemma cumDegree_def {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    cumDegree Y t ω = ∑ i ∈ Finset.range t, Y i ω := rfl

@[simp]
lemma cumVerts_zero {Ω : Type*} (X : ℕ → Ω → ℕ) (ω : Ω) : cumVerts X 0 ω = 0 := by
  simp [cumVerts]

@[simp]
lemma cumVerts_succ {Ω : Type*} (X : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    cumVerts X (t + 1) ω = cumVerts X t ω + X t ω := by
  simp [cumVerts, Finset.sum_range_succ]

@[simp]
lemma cumDegree_zero {Ω : Type*} (Y : ℕ → Ω → ℕ) (ω : Ω) : cumDegree Y 0 ω = 0 := by
  simp [cumDegree]

@[simp]
lemma cumDegree_succ {Ω : Type*} (Y : ℕ → Ω → ℕ) (t : ℕ) (ω : Ω) :
    cumDegree Y (t + 1) ω = cumDegree Y t ω + Y t ω := by
  simp [cumDegree, Finset.sum_range_succ]

private lemma tendsto_div_of_div_nat {u v : ℕ → ℝ} {a b : ℝ}
    (hu : Tendsto (fun t : ℕ ↦ u t / t) atTop (𝓝 a))
    (hv : Tendsto (fun t : ℕ ↦ v t / t) atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun t : ℕ ↦ u t / v t) atTop (𝓝 (a / b)) := by
  refine (hu.div hv hb).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 ht) (u t) (v t)

/-- Strong law of large numbers for the cumulative vertex count `|V_t| = ∑_{i < t} X_i`:
`|V_t| / t → E[X_0]` almost surely. -/
theorem tendsto_cumVerts_div_nat_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℕ)
    (hXint : Integrable (fun ω ↦ (X 0 ω : ℝ)) μ)
    (hXind : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ (cumVerts X t ω : ℝ) / t) atTop
      (𝓝 (∫ ω', (X 0 ω' : ℝ) ∂μ)) := by
  let Xr : ℕ → Ω → ℝ := fun i ω ↦ (X i ω : ℝ)
  have hmeas : Measurable (Nat.cast : ℕ → ℝ) := measurable_from_top
  have hsl := ProbabilityTheory.strong_law_ae Xr hXint
    (fun _ _ hij ↦ (hXind hij).comp hmeas hmeas)
    (fun i ↦ (hXid i).comp hmeas)
  filter_upwards [hsl] with ω hω
  refine hω.congr fun t ↦ ?_
  simp only [Xr, smul_eq_mul, inv_mul_eq_div, cumVerts, Nat.cast_sum]

/-- Strong law of large numbers for the cumulative total hyperdegree `D_t = ∑_{i < t} Y_i`:
`D_t / t → E[Y_0]` almost surely. -/
theorem tendsto_cumDegree_div_nat_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : ℕ → Ω → ℕ)
    (hYint : Integrable (fun ω ↦ (Y 0 ω : ℝ)) μ)
    (hYind : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) μ))
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ (cumDegree Y t ω : ℝ) / t) atTop
      (𝓝 (∫ ω', (Y 0 ω' : ℝ) ∂μ)) :=
  tendsto_cumVerts_div_nat_ae μ Y hYint hYind hYid

/-- Strong law of large numbers for the ratio `|V_t| / D_t → E[X_0] / E[Y_0]` almost surely. -/
theorem tendsto_cumVerts_div_cumDegree_ae {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X Y : ℕ → Ω → ℕ)
    (hXint : Integrable (fun ω ↦ (X 0 ω : ℝ)) μ)
    (hXind : Pairwise (fun i j ↦ IndepFun (X i) (X j) μ))
    (hXid : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    (hYint : Integrable (fun ω ↦ (Y 0 ω : ℝ)) μ)
    (hYind : Pairwise (fun i j ↦ IndepFun (Y i) (Y j) μ))
    (hYid : ∀ i, IdentDistrib (Y i) (Y 0) μ μ)
    (hYpos : 0 < ∫ ω', (Y 0 ω' : ℝ) ∂μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℕ ↦ (cumVerts X t ω : ℝ) / (cumDegree Y t ω : ℝ)) atTop
      (𝓝 ((∫ ω', (X 0 ω' : ℝ) ∂μ) / (∫ ω', (Y 0 ω' : ℝ) ∂μ))) := by
  have hX := tendsto_cumVerts_div_nat_ae μ X hXint hXind hXid
  have hY := tendsto_cumDegree_div_nat_ae μ Y hYint hYind hYid
  filter_upwards [hX, hY] with ω hωX hωY
  exact tendsto_div_of_div_nat hωX hωY hYpos.ne'

/-- Specialization of the vertex-count SLLN to the canonical i.i.d. product law
`Measure.infinitePi (fun _ : ℕ ↦ Q)` for a step distribution `Q` on `ℕ × ℕ`. -/
theorem tendsto_cumVerts_div_nat_infinitePi_ae (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q]
    (hXint : Integrable (fun xy : ℕ × ℕ ↦ (xy.1 : ℝ)) Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun t : ℕ ↦ (cumVerts (fun i x ↦ (x i).1) t ω : ℝ) / t) atTop
        (𝓝 (∫ xy, (xy.1 : ℝ) ∂Q)) := by
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi Q hXint
  filter_upwards [hsl] with ω hω
  refine hω.congr fun t ↦ ?_
  simp only [smul_eq_mul, inv_mul_eq_div, cumVerts, Nat.cast_sum]

/-- Specialization of the total-hyperdegree SLLN to the canonical i.i.d. product law
`Measure.infinitePi (fun _ : ℕ ↦ Q)` for a step distribution `Q` on `ℕ × ℕ`. -/
theorem tendsto_cumDegree_div_nat_infinitePi_ae (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q]
    (hYint : Integrable (fun xy : ℕ × ℕ ↦ (xy.2 : ℝ)) Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun t : ℕ ↦ (cumDegree (fun i x ↦ (x i).2) t ω : ℝ) / t) atTop
        (𝓝 (∫ xy, (xy.2 : ℝ) ∂Q)) := by
  have hsl := TauCeti.Probability.strong_law_ae_infinitePi Q hYint
  filter_upwards [hsl] with ω hω
  refine hω.congr fun t ↦ ?_
  simp only [smul_eq_mul, inv_mul_eq_div, cumDegree, Nat.cast_sum]

/-- Almost sure convergence of `|V_t| / D_t → E_Q[X] / E_Q[Y]` on the canonical i.i.d. product
space `Measure.infinitePi (fun _ : ℕ ↦ Q)` for any integrable joint step law `Q` on `ℕ × ℕ`
with positive expected hyperedge size. -/
theorem tendsto_cumVerts_div_cumDegree_infinitePi_ae (Q : Measure (ℕ × ℕ)) [IsProbabilityMeasure Q]
    (hXint : Integrable (fun xy : ℕ × ℕ ↦ (xy.1 : ℝ)) Q)
    (hYint : Integrable (fun xy : ℕ × ℕ ↦ (xy.2 : ℝ)) Q)
    (hYpos : 0 < ∫ xy : ℕ × ℕ, (xy.2 : ℝ) ∂Q) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ Q),
      Tendsto (fun t : ℕ ↦
        (cumVerts (fun i x ↦ (x i).1) t ω : ℝ) /
          (cumDegree (fun i x ↦ (x i).2) t ω : ℝ)) atTop
        (𝓝 ((∫ xy, (xy.1 : ℝ) ∂Q) / (∫ xy, (xy.2 : ℝ) ∂Q))) := by
  have hX := tendsto_cumVerts_div_nat_infinitePi_ae Q hXint
  have hY := tendsto_cumDegree_div_nat_infinitePi_ae Q hYint
  filter_upwards [hX, hY] with ω hωX hωY
  exact tendsto_div_of_div_nat hωX hωY hYpos.ne'

end SLLN

/-! ### Part 2: Exact Algebraic Identities of the Node-Averaged AME -/

section AMEAlgebra

/-- Single-node approximate master equation (AME) update at hyperdegree `d`. -/
def ameNodeRHS (d : ℕ) (YminusX D P_prev_d_sub_one P_prev_d : ℝ) : ℝ :=
  ((d - 1 : ℝ) * YminusX / D) * P_prev_d_sub_one + (1 - (d : ℝ) * YminusX / D) * P_prev_d

lemma ameNodeRHS_def (d : ℕ) (YminusX D P_prev_d_sub_one P_prev_d : ℝ) :
    ameNodeRHS d YminusX D P_prev_d_sub_one P_prev_d =
      ((d - 1 : ℝ) * YminusX / D) * P_prev_d_sub_one +
        (1 - (d : ℝ) * YminusX / D) * P_prev_d := rfl

@[simp]
lemma ameNodeRHS_one (YminusX D P_prev_zero P_prev_one : ℝ) :
    ameNodeRHS 1 YminusX D P_prev_zero P_prev_one = (1 - YminusX / D) * P_prev_one := by
  simp [ameNodeRHS]

/-- One discrete step of the node-averaged AME for the hyperdegree distribution `P_prev`.
By convention `ameAvgStep ... P_prev 0 = 0`, and for `d ≥ 1` it equals the average over all
`V_t + X_next` nodes after adding `X_next` degree-`1` nodes and updating the `V_t` existing nodes
via `ameNodeRHS`. -/
def ameAvgStep (X_next Y_t X_t V_t D_t : ℝ) (P_prev : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d = 0 then 0
  else ((d - 1 : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev (d - 1) +
      (1 - (d : ℝ) * (Y_t - X_t) / D_t) * V_t * P_prev d +
      (if d = 1 then X_next else 0)) / (V_t + X_next)

lemma ameAvgStep_def (X_next Y_t X_t V_t D_t : ℝ) (P_prev : ℕ → ℝ) (d : ℕ) :
    ameAvgStep X_next Y_t X_t V_t D_t P_prev d =
      if d = 0 then 0
      else ((d - 1 : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev (d - 1) +
          (1 - (d : ℝ) * (Y_t - X_t) / D_t) * V_t * P_prev d +
          (if d = 1 then X_next else 0)) / (V_t + X_next) := rfl

@[simp]
lemma ameAvgStep_zero (X_next Y_t X_t V_t D_t : ℝ) (P_prev : ℕ → ℝ) :
    ameAvgStep X_next Y_t X_t V_t D_t P_prev 0 = 0 := by
  simp [ameAvgStep]

lemma ameAvgStep_of_pos (X_next Y_t X_t V_t D_t : ℝ) (P_prev : ℕ → ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ameAvgStep X_next Y_t X_t V_t D_t P_prev d =
      ((d - 1 : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev (d - 1) +
        (1 - (d : ℝ) * (Y_t - X_t) / D_t) * V_t * P_prev d +
        (if d = 1 then X_next else 0)) / (V_t + X_next) := by
  simp [ameAvgStep, Nat.ne_of_gt hd]

/-- Exact finite-population node-averaging identity: averaging `ameNodeRHS` over a finite set `S`
of existing nodes of cardinality `V_t = (S.card : ℝ)` and adding `S_new` newly created degree-`1`
nodes of cardinality `X_next = (S_new.card : ℝ)` yields `ameAvgStep` applied to the empirical
average `P_prev`. -/
theorem ameAvgStep_eq_node_average {ι : Type*} (S S_new : Finset ι)
    (P_node : ℕ → ι → ℝ) (Y_t X_t D_t : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    let V_t : ℝ := (S.card : ℝ)
    let X_next : ℝ := (S_new.card : ℝ)
    let P_prev : ℕ → ℝ := fun k ↦ (∑ v ∈ S, P_node k v) / V_t
    ((∑ v ∈ S, ameNodeRHS d (Y_t - X_t) D_t (P_node (d - 1) v) (P_node d v)) +
      (∑ _v ∈ S_new, if d = 1 then (1 : ℝ) else 0)) / (V_t + X_next) =
      ameAvgStep X_next Y_t X_t V_t D_t P_prev d := by
  intro V_t X_next P_prev
  rw [ameAvgStep_of_pos _ _ _ _ _ _ hd]
  rcases eq_or_ne S.card 0 with hS | hS
  · have hS_empty : S = ∅ := Finset.card_eq_zero.1 hS
    subst hS_empty
    simp [V_t, X_next, P_prev, ameNodeRHS]
  · have hV : V_t ≠ 0 := Nat.cast_ne_zero.2 hS
    have hsum1 : ∑ v ∈ S, ((d - 1 : ℝ) * (Y_t - X_t) / D_t) * P_node (d - 1) v =
        (d - 1 : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev (d - 1) := by
      rw [← Finset.mul_sum]
      dsimp [P_prev]
      field_simp
    have hsum2 : ∑ v ∈ S, (1 - (d : ℝ) * (Y_t - X_t) / D_t) * P_node d v =
        (1 - (d : ℝ) * (Y_t - X_t) / D_t) * V_t * P_prev d := by
      rw [← Finset.mul_sum]
      dsimp [P_prev]
      field_simp
    have hsum_new : (∑ _v ∈ S_new, if d = 1 then (1 : ℝ) else 0) =
        if d = 1 then X_next else 0 := by
      split_ifs <;> simp [X_next]
    simp only [ameNodeRHS, Finset.sum_add_distrib, hsum1, hsum2, hsum_new]

/-- Exact discrete difference rearrangement of `ameAvgStep` for `1 ≤ d` and `V_t + X_next ≠ 0`. -/
theorem ameAvgStep_rearrangement (X_next Y_t X_t V_t D_t : ℝ) (P_prev : ℕ → ℝ) {d : ℕ}
    (hd : 1 ≤ d) (hVX : V_t + X_next ≠ 0) :
    X_next * ameAvgStep X_next Y_t X_t V_t D_t P_prev d +
        V_t * (ameAvgStep X_next Y_t X_t V_t D_t P_prev d - P_prev d) =
      (d - 1 : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev (d - 1) -
        (d : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev d +
        (if d = 1 then X_next else 0) := by
  rw [ameAvgStep_of_pos _ _ _ _ _ _ hd]
  field_simp [hVX]
  ring

/-- Stationary limit recursion: if the discrete AME update holds eventually, `X_t → Xbar`,
`Y_t - X_t → Ybar - Xbar`, `V_t / D_t → Xbar / Ybar`, `P_t t d → P_star d`, and the finite-time
drift `V_t * (P_t (t + 1) d - P_t t d) → 0`, then `P_star` satisfies the stationary recursion for
every `d ≥ 1`. -/
theorem ame_stationary_recursion (P_t : ℕ → ℕ → ℝ) (X Y V D : ℕ → ℝ) (P_star : ℕ → ℝ)
    (Xbar Ybar : ℝ) (hXpos : 0 < Xbar) (hXY : Xbar < Ybar)
    (hX : Tendsto X atTop (𝓝 Xbar))
    (hYX : Tendsto (fun t ↦ Y t - X t) atTop (𝓝 (Ybar - Xbar)))
    (hVD : Tendsto (fun t ↦ V t / D t) atTop (𝓝 (Xbar / Ybar)))
    (hP : ∀ d, Tendsto (fun t ↦ P_t t d) atTop (𝓝 (P_star d)))
    (hdrift : ∀ d, Tendsto (fun t ↦ V t * (P_t (t + 1) d - P_t t d)) atTop (𝓝 0))
    (hVX : ∀ᶠ t in atTop, V t + X (t + 1) ≠ 0)
    (hAME : ∀ d, ∀ᶠ t in atTop,
      P_t (t + 1) d = ameAvgStep (X (t + 1)) (Y t) (X t) (V t) (D t) (P_t t) d) :
    ∀ d, 1 ≤ d →
      P_star d = ((d - 1 : ℝ) * (1 - Xbar / Ybar) * P_star (d - 1) +
        if d = 1 then 1 else 0) / (1 + (d : ℝ) * (1 - Xbar / Ybar)) := by
  intro d hd
  have hYpos : 0 < Ybar := hXpos.trans hXY
  let p : ℝ := Xbar / Ybar
  have hp_lt_one : p < 1 := (div_lt_one hYpos).2 hXY
  have hden_pos : 0 < 1 + (d : ℝ) * (1 - p) := by
    have hp1 : 0 < 1 - p := sub_pos.2 hp_lt_one
    positivity
  have hXnext : Tendsto (fun t ↦ X (t + 1)) atTop (𝓝 Xbar) :=
    (tendsto_add_atTop_iff_nat 1).2 hX
  have hPnext : Tendsto (fun t ↦ P_t (t + 1) d) atTop (𝓝 (P_star d)) :=
    (tendsto_add_atTop_iff_nat 1).2 (hP d)
  have hLHS : Tendsto (fun t ↦
      X (t + 1) * ameAvgStep (X (t + 1)) (Y t) (X t) (V t) (D t) (P_t t) d +
        V t * (ameAvgStep (X (t + 1)) (Y t) (X t) (V t) (D t) (P_t t) d - P_t t d))
      atTop (𝓝 (Xbar * P_star d + 0)) := by
    refine ((hXnext.mul hPnext).add (hdrift d)).congr' ?_
    filter_upwards [hAME d] with t ht
    rw [← ht]
  have hRHS_lim :
      (d - 1 : ℝ) * (Ybar - Xbar) * p * P_star (d - 1) -
        (d : ℝ) * (Ybar - Xbar) * p * P_star d +
        (if d = 1 then Xbar else 0) =
      Xbar * ((d - 1 : ℝ) * (1 - p) * P_star (d - 1) -
        (d : ℝ) * (1 - p) * P_star d +
        (if d = 1 then 1 else 0)) := by
    have hYX_id : (Ybar - Xbar) * p = Xbar * (1 - p) := by
      dsimp [p]
      field_simp [hYpos.ne']
    split_ifs <;> linear_combination ((d - 1 : ℝ) * P_star (d - 1) - (d : ℝ) * P_star d) * hYX_id
  have hRHS : Tendsto (fun t ↦
      (d - 1 : ℝ) * (Y t - X t) * (V t / D t) * P_t t (d - 1) -
        (d : ℝ) * (Y t - X t) * (V t / D t) * P_t t d +
        (if d = 1 then X (t + 1) else 0))
      atTop (𝓝 ((d - 1 : ℝ) * (Ybar - Xbar) * p * P_star (d - 1) -
        (d : ℝ) * (Ybar - Xbar) * p * P_star d +
        (if d = 1 then Xbar else 0))) := by
    have h1 := (((tendsto_const_nhds (x := (d - 1 : ℝ))).mul hYX).mul hVD).mul (hP (d - 1))
    have h2 := (((tendsto_const_nhds (x := (d : ℝ))).mul hYX).mul hVD).mul (hP d)
    have h3 : Tendsto (fun t ↦ if d = 1 then X (t + 1) else 0) atTop
        (𝓝 (if d = 1 then Xbar else 0)) := by
      by_cases hd1 : d = 1
      · simp [hd1, hXnext]
      · simp [hd1]
    exact (h1.sub h2).add h3
  have hRHS' : Tendsto (fun t ↦
      X (t + 1) * ameAvgStep (X (t + 1)) (Y t) (X t) (V t) (D t) (P_t t) d +
        V t * (ameAvgStep (X (t + 1)) (Y t) (X t) (V t) (D t) (P_t t) d - P_t t d))
      atTop (𝓝 ((d - 1 : ℝ) * (Ybar - Xbar) * p * P_star (d - 1) -
        (d : ℝ) * (Ybar - Xbar) * p * P_star d +
        (if d = 1 then Xbar else 0))) := by
    refine hRHS.congr' ?_
    filter_upwards [hVX] with t ht
    exact (ameAvgStep_rearrangement (X (t + 1)) (Y t) (X t) (V t) (D t) (P_t t) hd ht).symm
  have heq : Xbar * P_star d =
      Xbar * ((d - 1 : ℝ) * (1 - p) * P_star (d - 1) -
        (d : ℝ) * (1 - p) * P_star d +
        (if d = 1 then 1 else 0)) := by
    simpa only [add_zero, hRHS_lim] using tendsto_nhds_unique hLHS hRHS'
  have hcancel : P_star d = (d - 1 : ℝ) * (1 - p) * P_star (d - 1) -
      (d : ℝ) * (1 - p) * P_star d + (if d = 1 then 1 else 0) :=
    mul_left_cancel₀ hXpos.ne' heq
  rw [eq_div_iff hden_pos.ne']
  linarith

end AMEAlgebra

/-! ### Part 3: Unconditional Discrete-Time Mean-Field Convergence -/

section DiscreteConvergence

/-- Discrete-time mean-field trajectory generated by `ameAvgStep` starting from initial degree
distribution `P₀` (with the degree-`0` entry normalized to `0`). -/
def meanFieldAME (x y V D : ℕ → ℝ) (P₀ : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 0 else P₀ d
  | t + 1, d => ameAvgStep (x (t + 1)) (y t) (x t) (V t) (D t) (meanFieldAME x y V D P₀ t) d

@[simp]
lemma meanFieldAME_zero_time (x y V D : ℕ → ℝ) (P₀ : ℕ → ℝ) (d : ℕ) :
    meanFieldAME x y V D P₀ 0 d = if d = 0 then 0 else P₀ d := rfl

@[simp]
lemma meanFieldAME_succ_time (x y V D : ℕ → ℝ) (P₀ : ℕ → ℝ) (t d : ℕ) :
    meanFieldAME x y V D P₀ (t + 1) d =
      ameAvgStep (x (t + 1)) (y t) (x t) (V t) (D t) (meanFieldAME x y V D P₀ t) d := rfl

@[simp]
lemma meanFieldAME_zero_deg (x y V D : ℕ → ℝ) (P₀ : ℕ → ℝ) :
    ∀ t : ℕ, meanFieldAME x y V D P₀ t 0 = 0
  | 0 => by simp
  | _ + 1 => by simp

/-- General contractive affine sequence lemma: if `u (t + 1) = (1 - a t) * u t + a t * b t`
eventually, `0 ≤ a t ≤ 1` eventually, `∑_{t=0}^{n-1} a t → ∞`, and `b t → L`, then `u t → L`. -/
theorem tendsto_of_affine_contraction (u a b : ℕ → ℝ) (L : ℝ)
    (hrec : ∀ᶠ t in atTop, u (t + 1) = (1 - a t) * u t + a t * b t)
    (ha0 : ∀ᶠ t in atTop, 0 ≤ a t)
    (ha1 : ∀ᶠ t in atTop, a t ≤ 1)
    (hsum : Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n, a t) atTop atTop)
    (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Trec, hTrec⟩ := eventually_atTop.1 hrec
  obtain ⟨Ta0, hTa0⟩ := eventually_atTop.1 ha0
  obtain ⟨Ta1, hTa1⟩ := eventually_atTop.1 ha1
  obtain ⟨Tb, hTb⟩ := Metric.tendsto_atTop.1 hb (ε / 2) (by linarith)
  let T₁ : ℕ := max (max Trec Ta0) (max Ta1 Tb)
  have hrec₁ : ∀ t ≥ T₁, u (t + 1) = (1 - a t) * u t + a t * b t :=
    fun t ht ↦ hTrec t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht)
  have ha0₁ : ∀ t ≥ T₁, 0 ≤ a t :=
    fun t ht ↦ hTa0 t (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht)
  have ha1₁ : ∀ t ≥ T₁, a t ≤ 1 :=
    fun t ht ↦ hTa1 t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
  have hb₁ : ∀ t ≥ T₁, |b t - L| < ε / 2 :=
    fun t ht ↦ by
      simpa only [Real.dist_eq] using
        hTb t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
  let P : ℕ → ℝ := fun k ↦ ∏ i ∈ Finset.Ico T₁ (T₁ + k), (1 - a i)
  have hP_nonneg : ∀ k, 0 ≤ P k := by
    intro k
    refine Finset.prod_nonneg fun i hi ↦ ?_
    exact sub_nonneg.2 (ha1₁ i (Finset.mem_Ico.1 hi).1)
  have hstep : ∀ k, |u (T₁ + k) - L| ≤ P k * |u T₁ - L| + (1 - P k) * (ε / 2) := by
    intro k
    induction k with
    | zero =>
      simp [P]
    | succ k ih =>
      have hk : T₁ ≤ T₁ + k := Nat.le_add_right T₁ k
      have h1ma_nonneg : 0 ≤ 1 - a (T₁ + k) := sub_nonneg.2 (ha1₁ _ hk)
      have ha_nonneg : 0 ≤ a (T₁ + k) := ha0₁ _ hk
      have hb_le : |b (T₁ + k) - L| ≤ ε / 2 := (hb₁ _ hk).le
      have hP_succ : P (k + 1) = (1 - a (T₁ + k)) * P k := by
        dsimp [P]
        rw [← Nat.add_assoc, Finset.prod_Ico_succ_top (Nat.le_add_right T₁ k), mul_comm]
      have hid : u (T₁ + (k + 1)) - L =
          (1 - a (T₁ + k)) * (u (T₁ + k) - L) + a (T₁ + k) * (b (T₁ + k) - L) := by
        rw [← Nat.add_assoc, hrec₁ _ hk]
        ring
      calc |u (T₁ + (k + 1)) - L|
          ≤ |(1 - a (T₁ + k)) * (u (T₁ + k) - L)| + |a (T₁ + k) * (b (T₁ + k) - L)| := by
            rw [hid]
            exact abs_add_le _ _
        _ = (1 - a (T₁ + k)) * |u (T₁ + k) - L| + a (T₁ + k) * |b (T₁ + k) - L| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1ma_nonneg, abs_of_nonneg ha_nonneg]
        _ ≤ (1 - a (T₁ + k)) * (P k * |u T₁ - L| + (1 - P k) * (ε / 2)) +
              a (T₁ + k) * (ε / 2) := by
            gcongr
        _ = P (k + 1) * |u T₁ - L| + (1 - P (k + 1)) * (ε / 2) := by
            rw [hP_succ]
            ring
  have hP_exp : ∀ k, P k ≤ Real.exp (-∑ i ∈ Finset.Ico T₁ (T₁ + k), a i) := by
    intro k
    have hprod_le :
        P k ≤ ∏ i ∈ Finset.Ico T₁ (T₁ + k), Real.exp (-a i) := by
      dsimp [P]
      refine Finset.prod_le_prod₀ ?_ ?_
      · intro i hi
        exact sub_nonneg.2 (ha1₁ i (Finset.mem_Ico.1 hi).1)
      · intro i _
        simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a i)
    refine hprod_le.trans_eq ?_
    rw [← Real.exp_sum, Finset.sum_neg_distrib]
  have hIco_atTop : Tendsto (fun k : ℕ ↦ ∑ i ∈ Finset.Ico T₁ (T₁ + k), a i) atTop atTop := by
    have hadd_atTop : Tendsto (fun k : ℕ ↦ T₁ + k) atTop atTop :=
      tendsto_atTop_mono (fun k ↦ Nat.le_add_left k T₁) tendsto_id
    have hsum_shift : Tendsto (fun k : ℕ ↦ ∑ t ∈ Finset.range (T₁ + k), a t) atTop atTop :=
      hsum.comp hadd_atTop
    have hsplit : ∀ k : ℕ, ∑ i ∈ Finset.Ico T₁ (T₁ + k), a i =
        (∑ t ∈ Finset.range (T₁ + k), a t) - ∑ t ∈ Finset.range T₁, a t := by
      intro k
      rw [← Finset.sum_range_add_sum_Ico a (Nat.le_add_right T₁ k)]
      ring
    simp_rw [hsplit, sub_eq_add_neg]
    exact tendsto_atTop_add_const_right atTop (-∑ t ∈ Finset.range T₁, a t) hsum_shift
  have hP_tendsto : Tendsto P atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hP_nonneg hP_exp
    exact Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hIco_atTop)
  have hmul_tendsto : Tendsto (fun k ↦ P k * |u T₁ - L|) atTop (𝓝 0) := by
    simpa using hP_tendsto.mul_const |u T₁ - L|
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hmul_tendsto.eventually (gt_mem_nhds (by linarith : 0 < ε / 2)))
  refine ⟨T₁ + K, fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right T₁ K) ht)
  have hkK : K ≤ k := by omega
  have h1 : P k * |u T₁ - L| < ε / 2 := hK k hkK
  have h2 : (1 - P k) * (ε / 2) ≤ ε / 2 := by
    have hPk : 0 ≤ P k := hP_nonneg k
    nlinarith
  rw [Real.dist_eq]
  linarith [hstep k]

/-- Harmonic lower bound specialization of `tendsto_of_affine_contraction`: if `a t ≥ c / (t + 1)`
and `a t ≤ 1` eventually for some `c > 0`, then `∑_{t < n} a t → ∞` and hence `u t → L`. -/
theorem tendsto_of_affine_contraction_harmonic (u a b : ℕ → ℝ) (L : ℝ)
    (hrec : ∀ᶠ t in atTop, u (t + 1) = (1 - a t) * u t + a t * b t)
    (hc : ∃ c > 0, ∀ᶠ t : ℕ in atTop, c / ((t : ℝ) + 1) ≤ a t)
    (ha1 : ∀ᶠ t in atTop, a t ≤ 1)
    (hb : Tendsto b atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  obtain ⟨c, hcpos, hca⟩ := hc
  have ha0 : ∀ᶠ t in atTop, 0 ≤ a t := by
    filter_upwards [hca] with t ht
    have hpos : (0 : ℝ) ≤ c / ((t : ℝ) + 1) := by positivity
    exact hpos.trans ht
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 hca
  have hsum : Tendsto (fun n : ℕ ↦ ∑ t ∈ Finset.range n, a t) atTop atTop := by
    have hcmul : Tendsto (fun n : ℕ ↦ c * ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)))
        atTop atTop :=
      Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop hcpos
    have hharm : Tendsto (fun n : ℕ ↦ c * (∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1))) +
        -(c * (∑ t ∈ Finset.range T₀, (1 / ((t : ℝ) + 1))) - ∑ t ∈ Finset.range T₀, a t))
        atTop atTop :=
      tendsto_atTop_add_const_right atTop _ hcmul
    refine tendsto_atTop_mono' atTop ?_ hharm
    filter_upwards [eventually_ge_atTop T₀] with n hn
    have hIco : c * (∑ t ∈ Finset.Ico T₀ n, (1 / ((t : ℝ) + 1))) ≤
        ∑ t ∈ Finset.Ico T₀ n, a t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      simpa only [mul_one_div] using hT₀ t (Finset.mem_Ico.1 ht).1
    have hsplit_a : ∑ t ∈ Finset.range n, a t =
        (∑ t ∈ Finset.range T₀, a t) + ∑ t ∈ Finset.Ico T₀ n, a t :=
      (Finset.sum_range_add_sum_Ico a hn).symm
    have hsplit_h : ∑ t ∈ Finset.range n, (1 / ((t : ℝ) + 1)) =
        (∑ t ∈ Finset.range T₀, (1 / ((t : ℝ) + 1))) +
          ∑ t ∈ Finset.Ico T₀ n, (1 / ((t : ℝ) + 1)) :=
      (Finset.sum_range_add_sum_Ico (fun t : ℕ ↦ (1 / ((t : ℝ) + 1))) hn).symm
    rw [hsplit_a, hsplit_h]
    linarith
  exact tendsto_of_affine_contraction u a b L hrec ha0 ha1 hsum hb

private lemma tendsto_add_one_div_add_one {f : ℕ → ℝ} {L : ℝ}
    (hf : Tendsto (fun t : ℕ ↦ f t / (t : ℝ)) atTop (𝓝 L)) :
    Tendsto (fun t : ℕ ↦ f t / ((t : ℝ) + 1)) atTop (𝓝 L) := by
  have hmul : Tendsto (fun t : ℕ ↦ (f t / (t : ℝ)) * ((t : ℝ) / ((t : ℝ) + 1))) atTop
      (𝓝 (L * 1)) :=
    hf.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
  rw [mul_one] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with t ht
  field_simp [Nat.cast_ne_zero.2 ht]

/-- **Unconditional discrete-time mean-field AME convergence**:
Given step limits `x t → Xbar`, `y t → Ybar` (`0 < Xbar < Ybar`) and cumulative limits
`V t / t → Xbar`, `D t / t → Ybar`, the discrete-time mean-field trajectory `meanFieldAME`
converges pointwise at every hyperdegree `d : ℕ` to the stationary recursion `P_star d`. -/
theorem meanFieldAME_tendsto (x y V D : ℕ → ℝ) (P₀ P_star : ℕ → ℝ) (Xbar Ybar : ℝ)
    (hXpos : 0 < Xbar) (hXY : Xbar < Ybar)
    (hx : Tendsto x atTop (𝓝 Xbar))
    (hy : Tendsto y atTop (𝓝 Ybar))
    (hV : Tendsto (fun t : ℕ ↦ V t / (t : ℝ)) atTop (𝓝 Xbar))
    (hD : Tendsto (fun t : ℕ ↦ D t / (t : ℝ)) atTop (𝓝 Ybar))
    (hP0 : P_star 0 = 0)
    (hPrec : ∀ d, 1 ≤ d →
      P_star d = ((d - 1 : ℝ) * (1 - Xbar / Ybar) * P_star (d - 1) +
        if d = 1 then 1 else 0) / (1 + (d : ℝ) * (1 - Xbar / Ybar))) :
    ∀ d : ℕ, Tendsto (fun t ↦ meanFieldAME x y V D P₀ t d) atTop (𝓝 (P_star d)) := by
  have hYpos : 0 < Ybar := hXpos.trans hXY
  let p : ℝ := Xbar / Ybar
  have hp_pos : 0 < p := div_pos hXpos hYpos
  have hp_lt_one : p < 1 := (div_lt_one hYpos).2 hXY
  have h1mp_pos : 0 < 1 - p := sub_pos.2 hp_lt_one
  have hV_ev_pos : ∀ᶠ t in atTop, 0 < V t := by
    have hV_half : ∀ᶠ t in atTop, Xbar / 2 < V t / (t : ℝ) :=
      hV.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hV_half, eventually_ne_atTop 0] with t ht ht0
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (Nat.pos_of_ne_zero ht0)
    exact div_pos_iff_of_pos_right ht_pos |>.1 (lt_trans (by positivity) ht)
  have hxnext_ev_pos : ∀ᶠ t in atTop, 0 < x (t + 1) :=
    ((tendsto_add_atTop_iff_nat 1).2 hx).eventually (lt_mem_nhds hXpos)
  have hD_ev_pos : ∀ᶠ t in atTop, 0 < D t := by
    have hD_half : ∀ᶠ t in atTop, Ybar / 2 < D t / (t : ℝ) :=
      hD.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hD_half, eventually_ne_atTop 0] with t ht ht0
    have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (Nat.pos_of_ne_zero ht0)
    exact div_pos_iff_of_pos_right ht_pos |>.1 (lt_trans (by positivity) ht)
  have hxnext : Tendsto (fun t : ℕ ↦ x (t + 1)) atTop (𝓝 Xbar) :=
    (tendsto_add_atTop_iff_nat 1).2 hx
  have hV_add_x : Tendsto (fun t : ℕ ↦ (V t + x (t + 1)) / ((t : ℝ) + 1)) atTop (𝓝 Xbar) := by
    have h1 := tendsto_add_one_div_add_one hV
    have h2 : Tendsto (fun t : ℕ ↦ x (t + 1) / ((t : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [mul_zero, mul_one_div] using
        hxnext.mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [add_div, add_zero] using h1.add h2
  have hVD : Tendsto (fun t : ℕ ↦ V t / D t) atTop (𝓝 p) := by
    refine (hV.div hD hYpos.ne').congr' ?_
    filter_upwards [eventually_ne_atTop 0] with t ht
    exact div_div_div_cancel_right₀ (Nat.cast_ne_zero.2 ht) (V t) (D t)
  have hyx : Tendsto (fun t : ℕ ↦ y t - x t) atTop (𝓝 (Ybar - Xbar)) := hy.sub hx
  intro d
  induction d with
  | zero =>
    simp [hP0]
  | succ k ih =>
    let d : ℕ := k + 1
    have hd : 1 ≤ d := Nat.succ_le_succ (Nat.zero_le k)
    let u : ℕ → ℝ := fun t ↦ meanFieldAME x y V D P₀ t d
    let a : ℕ → ℝ := fun t ↦
      (x (t + 1) + (d : ℝ) * (y t - x t) * (V t / D t)) / (V t + x (t + 1))
    let b : ℕ → ℝ := fun t ↦
      ((d - 1 : ℝ) * (y t - x t) * (V t / D t) * meanFieldAME x y V D P₀ t (d - 1) +
        (if d = 1 then x (t + 1) else 0)) /
        (x (t + 1) + (d : ℝ) * (y t - x t) * (V t / D t))
    let numLim : ℝ := Xbar * (1 + (d : ℝ) * (1 - p))
    have hnumLim_pos : 0 < numLim := by positivity
    have hYX_id : (Ybar - Xbar) * p = Xbar * (1 - p) := by
      dsimp [p]
      field_simp [hYpos.ne']
    have ha_num : Tendsto (fun t : ℕ ↦ x (t + 1) + (d : ℝ) * (y t - x t) * (V t / D t))
        atTop (𝓝 numLim) := by
      have hlim : Xbar + (d : ℝ) * (Ybar - Xbar) * p = numLim := by
        dsimp [numLim]
        linear_combination (d : ℝ) * hYX_id
      rw [← hlim]
      exact hxnext.add (((tendsto_const_nhds (x := (d : ℝ))).mul hyx).mul hVD)
    have ha_num_pos : ∀ᶠ t in atTop, 0 < x (t + 1) + (d : ℝ) * (y t - x t) * (V t / D t) :=
      ha_num.eventually (lt_mem_nhds hnumLim_pos)
    have hrec : ∀ᶠ t in atTop, u (t + 1) = (1 - a t) * u t + a t * b t := by
      filter_upwards [hV_ev_pos, hxnext_ev_pos, ha_num_pos] with t hVt hxt hnt
      have hVxt : V t + x (t + 1) ≠ 0 := by linarith
      rw [mul_comm (a t) (b t)]
      dsimp [u, a, b]
      rw [ameAvgStep_of_pos _ _ _ _ _ _ hd, div_mul_div_cancel₀ hnt.ne', one_sub_div hVxt,
        div_mul_eq_mul_div, ← add_div]
      congr 1
      ring
    have ha_scaled : Tendsto (fun t : ℕ ↦ ((t : ℝ) + 1) * a t) atTop
        (𝓝 (1 + (d : ℝ) * (1 - p))) := by
      have hdiv : Tendsto (fun t : ℕ ↦
          (x (t + 1) + (d : ℝ) * (y t - x t) * (V t / D t)) /
            ((V t + x (t + 1)) / ((t : ℝ) + 1))) atTop (𝓝 (numLim / Xbar)) :=
        ha_num.div hV_add_x hXpos.ne'
      have hval : numLim / Xbar = 1 + (d : ℝ) * (1 - p) := by
        dsimp [numLim]
        field_simp [hXpos.ne']
      rw [hval] at hdiv
      refine hdiv.congr' ?_
      filter_upwards with t
      have ht1 : (t : ℝ) + 1 ≠ 0 := by positivity
      dsimp [a]
      field_simp [ht1]
    have hc : ∃ c > 0, ∀ᶠ t : ℕ in atTop, c / ((t : ℝ) + 1) ≤ a t := by
      have hdp : 0 < (d : ℝ) * (1 - p) := by positivity
      refine ⟨(1 + (d : ℝ) * (1 - p)) / 2, by positivity, ?_⟩
      filter_upwards [ha_scaled.eventually (lt_mem_nhds (by linarith :
        (1 + (d : ℝ) * (1 - p)) / 2 < 1 + (d : ℝ) * (1 - p)))] with t ht
      have ht1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      exact (div_le_iff₀' ht1).2 ht.le
    have ha1 : ∀ᶠ t in atTop, a t ≤ 1 := by
      have hdiff_lim : Tendsto (fun t : ℕ ↦
          (V t - (d : ℝ) * (y t - x t) * (V t / D t)) / (t : ℝ)) atTop (𝓝 Xbar) := by
        have h2 : Tendsto (fun t : ℕ ↦
            ((d : ℝ) * (y t - x t) * (V t / D t)) / (t : ℝ)) atTop (𝓝 0) := by
          have hnum := ((tendsto_const_nhds (x := (d : ℝ))).mul hyx).mul hVD
          simpa only [mul_zero, div_eq_mul_inv] using
            hnum.mul (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
        simpa only [sub_div, sub_zero] using hV.sub h2
      have hdiff_pos : ∀ᶠ t in atTop, 0 ≤ V t - (d : ℝ) * (y t - x t) * (V t / D t) := by
        filter_upwards [hdiff_lim.eventually (lt_mem_nhds (by linarith : 0 < Xbar)),
          eventually_ne_atTop 0] with t ht ht0
        have ht_pos : (0 : ℝ) < t := Nat.cast_pos.2 (Nat.pos_of_ne_zero ht0)
        exact (div_pos_iff_of_pos_right ht_pos |>.1 ht).le
      filter_upwards [hV_ev_pos, hxnext_ev_pos, hdiff_pos] with t hVt hxt hdiff
      dsimp [a]
      rw [div_le_one (by linarith)]
      linarith
    have hb_lim : Tendsto b atTop (𝓝 (P_star d)) := by
      have hif_lim : Tendsto (fun t : ℕ ↦ if d = 1 then x (t + 1) else 0) atTop
          (𝓝 (if d = 1 then Xbar else 0)) := by
        by_cases hd1 : d = 1
        · simp [hd1, hxnext]
        · simp [hd1]
      have hnum_b : Tendsto (fun t : ℕ ↦
          (d - 1 : ℝ) * (y t - x t) * (V t / D t) * meanFieldAME x y V D P₀ t (d - 1) +
            (if d = 1 then x (t + 1) else 0)) atTop
          (𝓝 ((d - 1 : ℝ) * (Ybar - Xbar) * p * P_star (d - 1) +
            (if d = 1 then Xbar else 0))) :=
        ((((tendsto_const_nhds (x := (d - 1 : ℝ))).mul hyx).mul hVD).mul ih).add hif_lim
      have hdiv_b := hnum_b.div ha_num hnumLim_pos.ne'
      have hb_val : ((d - 1 : ℝ) * (Ybar - Xbar) * p * P_star (d - 1) +
            (if d = 1 then Xbar else 0)) / numLim = P_star d := by
        rw [hPrec d hd]
        dsimp [numLim, p]
        field_simp [hXpos.ne', hYpos.ne']
        split_ifs <;> ring
      rw [hb_val] at hdiv_b
      exact hdiv_b
    exact tendsto_of_affine_contraction_harmonic u a b (P_star d) hrec hc ha1 hb_lim

/-- Support propagation: if `P₀` vanishes above `M`, then `meanFieldAME x y V D P₀ t` vanishes
above `M + t`. -/
theorem meanFieldAME_eq_zero_of_gt (x y V D : ℕ → ℝ) (P₀ : ℕ → ℝ) (M : ℕ)
    (hsupp : ∀ d, M < d → P₀ d = 0) :
    ∀ t d : ℕ, M + t < d → meanFieldAME x y V D P₀ t d = 0 := by
  intro t
  induction t with
  | zero =>
    intro d hd
    simp only [meanFieldAME_zero_time]
    split_ifs with hd0
    · rfl
    · exact hsupp d (by omega)
  | succ t ih =>
    intro d hd
    rw [meanFieldAME_succ_time, ameAvgStep_of_pos _ _ _ _ _ _ (by omega)]
    have h1 : meanFieldAME x y V D P₀ t (d - 1) = 0 := ih (d - 1) (by omega)
    have h2 : meanFieldAME x y V D P₀ t d = 0 := ih d (by omega)
    have hne1 : d ≠ 1 := by omega
    simp [h1, h2, hne1]

/-- Exact one-step mass-sum identity for `ameAvgStep`: if `P_prev 0 = 0` and `P_prev d = 0` for
all `d > N`, then summing `ameAvgStep ... P_prev d` over `1 ≤ d ≤ N + 1` gives
`(V_t * ∑_{d=1}^N P_prev d + X_next) / (V_t + X_next)`. -/
theorem ameAvgStep_sum_eq (X_next Y_t X_t V_t D_t : ℝ) (P_prev : ℕ → ℝ) (N : ℕ)
    (hP0 : P_prev 0 = 0) (hP_supp : ∀ d, N < d → P_prev d = 0) :
    (∑ d ∈ Finset.Icc 1 (N + 1), ameAvgStep X_next Y_t X_t V_t D_t P_prev d) =
      (V_t * (∑ d ∈ Finset.Icc 1 N, P_prev d) + X_next) / (V_t + X_next) := by
  have hstep : ∀ d ∈ Finset.Icc 1 (N + 1),
      ameAvgStep X_next Y_t X_t V_t D_t P_prev d =
        (((d - 1 : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev (d - 1) -
            (d : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev d) +
          V_t * P_prev d + (if d = 1 then X_next else 0)) / (V_t + X_next) := by
    intro d hd
    rw [ameAvgStep_of_pos _ _ _ _ _ _ (Finset.mem_Icc.1 hd).1]
    ring
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_div, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  have htele : ∑ d ∈ Finset.Icc 1 (N + 1),
      ((d - 1 : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev (d - 1) -
        (d : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev d) = 0 := by
    let g : ℕ → ℝ := fun d ↦ (d : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev d
    have hg : ∀ d ∈ Finset.Icc 1 (N + 1),
        (d - 1 : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev (d - 1) -
          (d : ℝ) * (Y_t - X_t) * (V_t / D_t) * P_prev d = g (d - 1) - g d := by
      intro d hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.1 hd).1
      have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := Nat.cast_pred hd1
      dsimp [g]
      rw [hcast]
    rw [Finset.sum_congr rfl hg]
    have hIcc_image : Finset.Icc 1 (N + 1) = (Finset.range (N + 1)).map
        ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext d
      simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨hd1, hd2⟩
        refine ⟨d - 1, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [hIcc_image, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Nat.succ_sub_one]
    rw [Finset.sum_range_sub' g (N + 1)]
    have hg0 : g 0 = 0 := by simp [g, hP0]
    have hgN : g (N + 1) = 0 := by simp [g, hP_supp (N + 1) (Nat.lt_succ_self N)]
    rw [hg0, hgN, sub_zero]
  have hmass : ∑ d ∈ Finset.Icc 1 (N + 1), V_t * P_prev d =
      V_t * ∑ d ∈ Finset.Icc 1 N, P_prev d := by
    rw [← Finset.mul_sum]
    congr 1
    have hIco : Finset.Icc 1 (N + 1) = Finset.Ico 1 (N + 2) := rfl
    have hIco' : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
    rw [hIco, hIco', Finset.sum_Ico_succ_top (by omega)]
    simp [hP_supp (N + 1) (Nat.lt_succ_self N)]
  have hnew : (∑ d ∈ Finset.Icc 1 (N + 1), if d = 1 then X_next else 0) = X_next := by
    have hmem : 1 ∈ Finset.Icc 1 (N + 1) := Finset.mem_Icc.2 ⟨le_rfl, by omega⟩
    simp [Finset.sum_ite_eq', hmem]
  rw [htele, zero_add, hmass, hnew]

/-- Conservation of total probability mass: if `P₀` is supported on `1..M` with total mass `1`
and `V t + x (t + 1) ≠ 0` for all `t`, then at every time `t` the finite sum over `1..M + t`
equals `1`. -/
theorem sum_meanFieldAME_eq_one (x y V D : ℕ → ℝ) (P₀ : ℕ → ℝ) (M : ℕ)
    (hsupp : ∀ d, M < d → P₀ d = 0)
    (hsum0 : (∑ d ∈ Finset.Icc 1 M, P₀ d) = 1)
    (hVX : ∀ t, V t + x (t + 1) ≠ 0) :
    ∀ t : ℕ, (∑ d ∈ Finset.Icc 1 (M + t), meanFieldAME x y V D P₀ t d) = 1 := by
  intro t
  induction t with
  | zero =>
    have hcongr : (∑ d ∈ Finset.Icc 1 (M + 0), meanFieldAME x y V D P₀ 0 d) =
        ∑ d ∈ Finset.Icc 1 M, P₀ d := by
      refine Finset.sum_congr (by simp) fun d hd ↦ ?_
      rw [meanFieldAME_zero_time, ite_eq_right_iff]
      intro hd0
      subst hd0
      simp at hd
    rw [hcongr, hsum0]
  | succ t ih =>
    have hsupp_t : ∀ d, M + t < d → meanFieldAME x y V D P₀ t d = 0 :=
      meanFieldAME_eq_zero_of_gt x y V D P₀ M hsupp t
    rw [← Nat.add_assoc]
    have hsum_t : (∑ d ∈ Finset.Icc 1 (M + t + 1),
        meanFieldAME x y V D P₀ (t + 1) d) =
        (V t * (∑ d ∈ Finset.Icc 1 (M + t), meanFieldAME x y V D P₀ t d) + x (t + 1)) /
          (V t + x (t + 1)) := by
      simp_rw [meanFieldAME_succ_time]
      exact ameAvgStep_sum_eq (x (t + 1)) (y t) (x t) (V t) (D t)
        (meanFieldAME x y V D P₀ t) (M + t) (meanFieldAME_zero_deg x y V D P₀ t) hsupp_t
    rw [hsum_t, ih, mul_one, div_self (hVX t)]

/-- Pointwise nonnegativity of `meanFieldAME` along any trajectory whose attachment rates stay
bounded by `1` on the active hyperdegree support `(1..M + t)`. -/
theorem meanFieldAME_nonneg (x y V D : ℕ → ℝ) (P₀ : ℕ → ℝ) (M : ℕ)
    (hP₀_nonneg : ∀ d, 0 ≤ P₀ d)
    (hsupp : ∀ d, M < d → P₀ d = 0)
    (hx_nonneg : ∀ t, 0 ≤ x (t + 1))
    (hyx_nonneg : ∀ t, x t ≤ y t)
    (hV_nonneg : ∀ t, 0 ≤ V t)
    (hD_pos : ∀ t, 0 < D t)
    (hrate : ∀ t d, 1 ≤ d → d ≤ M + t → (d : ℝ) * (y t - x t) ≤ D t) :
    ∀ t d : ℕ, 0 ≤ meanFieldAME x y V D P₀ t d := by
  intro t
  induction t with
  | zero =>
    intro d
    simp only [meanFieldAME_zero_time]
    split_ifs
    · exact le_rfl
    · exact hP₀_nonneg d
  | succ t ih =>
    intro d
    rcases eq_or_ne d 0 with rfl | hd0
    · simp
    · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
      rw [meanFieldAME_succ_time, ameAvgStep_of_pos _ _ _ _ _ _ hd1]
      have h1_nonneg : 0 ≤ (d - 1 : ℝ) := sub_nonneg.2 (Nat.one_le_cast.2 hd1)
      have hyx : 0 ≤ y t - x t := sub_nonneg.2 (hyx_nonneg t)
      have hVt : 0 ≤ V t := hV_nonneg t
      have hDt : 0 < D t := hD_pos t
      have hxt : 0 ≤ x (t + 1) := hx_nonneg t
      have hterm1 : 0 ≤ (d - 1 : ℝ) * (y t - x t) * (V t / D t) *
          meanFieldAME x y V D P₀ t (d - 1) :=
        mul_nonneg (mul_nonneg (mul_nonneg h1_nonneg hyx) (div_nonneg hVt hDt.le)) (ih (d - 1))
      have hterm2 : 0 ≤ (1 - (d : ℝ) * (y t - x t) / D t) * V t *
          meanFieldAME x y V D P₀ t d := by
        by_cases hgt : M + t < d
        · rw [meanFieldAME_eq_zero_of_gt x y V D P₀ M hsupp t d hgt, mul_zero]
        · have hrate_d : 0 ≤ 1 - (d : ℝ) * (y t - x t) / D t := by
            rw [sub_nonneg, div_le_one hDt]
            exact hrate t d hd1 (Nat.le_of_not_lt hgt)
          exact mul_nonneg (mul_nonneg hrate_d hVt) (ih d)
      have hterm3 : 0 ≤ if d = 1 then x (t + 1) else 0 := by
        split_ifs
        · exact hxt
        · exact le_rfl
      have hden : 0 ≤ V t + x (t + 1) := add_nonneg hVt hxt
      exact div_nonneg (add_nonneg (add_nonneg hterm1 hterm2) hterm3) hden

end DiscreteConvergence

end Papers.arxiv_2608_09788
