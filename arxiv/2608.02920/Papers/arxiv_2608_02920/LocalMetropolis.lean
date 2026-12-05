module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Nir, David Peleg, "Diameter-Free
   Distributed Frequency Control for Graph Coloring in the CONGEST Model", arXiv:2608.02920,
   https://arxiv.org/abs/2608.02920. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02920.Defs
public import Cslib.Probability.PMF
public import CslibFrontier.Probability.MarkovChain.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lazy Local Metropolis Chain, CONGEST Round, and Reversibility (Section 3.1)

This module defines the Lazy Local Metropolis Markov chain of Feng, Hayes, and Yin (2018) as
presented in Section 3.1 of `arXiv:2608.02920`, implements one step as a synchronous `CONGEST`
round with `≤ 2 * Nat.clog 2 χ + 1` bits per edge, and proves properness closure, detailed
balance (reversibility), and stationarity of the uniform proper `χ`-coloring distribution `π_χ`.

The rapid-mixing proof (Fact 3.1, `fact:distributed-coloring-sampler`) lives in
`Papers.arxiv_2608_02920.LocalMetropolisMixing`.

## Main definitions

* `Papers.arxiv_2608_02920.pDelta`: activation probability `p_δ = min (δ / 3) (1 / 2)`.
* `Papers.arxiv_2608_02920.etaDelta`, `Papers.arxiv_2608_02920.samplerConst`: explicit
  contraction gap `η_δ > 0` and mixing constant `C_δ = (p_δ * η_δ)⁻¹ > 0`.
* `Papers.arxiv_2608_02920.activeEdgePasses`,
  `Papers.arxiv_2608_02920.boundaryEdgePasses`: edge pass conditions (Eqs. 5 and 6).
* `Papers.arxiv_2608_02920.vertexAccepts`,
  `Papers.arxiv_2608_02920.lazyLocalMetropolisNext`,
  `Papers.arxiv_2608_02920.lazyLocalMetropolisChain`: Lazy Local Metropolis transition kernel.
* `Papers.arxiv_2608_02920.uniformProperColoring`: uniform distribution `π_χ` over proper
  `χ`-colorings of `G`.
* `Papers.arxiv_2608_02920.llmCongestRound`: faithful 1-round `CONGEST` implementation.

## Main results

* `Papers.arxiv_2608_02920.llmCongestRound_hasMsgBitsLe`,
  `Papers.arxiv_2608_02920.llmCongestRound_step_eq`: exact bit complexity and transition
  equivalence of the `CONGEST` round.
* `Papers.arxiv_2608_02920.isProperColoring_lazyLocalMetropolisNext`: closure of proper
  colorings.
* `Papers.arxiv_2608_02920.isReversible_lazyLocalMetropolis`,
  `Papers.arxiv_2608_02920.isStationary_lazyLocalMetropolis`: reversibility and stationarity
  of `π_χ`.
-/

public section

namespace Papers.arxiv_2608_02920

open scoped ENNReal
open Cslib.Probability Cslib.Probability.PMF Cslib.Probability.MarkovChain

/-! ### Sampler Parameters -/

/-- Activation probability `p_δ = min {δ / 3, 1 / 2}` for the Lazy Local Metropolis chain
(Section 3.1). -/
noncomputable def pDelta (δ : ℝ) : ℝ :=
  min (δ / 3) (1 / 2)

/-- Unfolding lemma for `pDelta`. -/
theorem pDelta_eq (δ : ℝ) : pDelta δ = min (δ / 3) (1 / 2) := by
  rw [pDelta]

/-- Positivity of `pDelta δ` for `δ > 0`. -/
theorem pDelta_pos {δ : ℝ} (hδ : 0 < δ) : 0 < pDelta δ :=
  lt_min (by linarith) (by norm_num)

/-- Nonnegativity of `pDelta δ` for `δ > 0`. -/
theorem pDelta_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ pDelta δ :=
  (pDelta_pos hδ).le

/-- Upper bound `pDelta δ ≤ 1 / 2`. -/
theorem pDelta_le_half (δ : ℝ) : pDelta δ ≤ 1 / 2 :=
  min_le_right _ _

/-- Upper bound `pDelta δ ≤ 1`. -/
theorem pDelta_le_one (δ : ℝ) : pDelta δ ≤ 1 :=
  (pDelta_le_half δ).trans (by norm_num)

/-- Explicit per-activation contraction margin `η_δ = min {δ² / (3 (2 + δ)²), 3 / 49}` for
Hamming path coupling of the Lazy Local Metropolis chain. -/
noncomputable def etaDelta (δ : ℝ) : ℝ :=
  min (δ ^ 2 / (3 * (2 + δ) ^ 2)) (3 / 49)

/-- Unfolding lemma for `etaDelta`. -/
theorem etaDelta_eq (δ : ℝ) : etaDelta δ = min (δ ^ 2 / (3 * (2 + δ) ^ 2)) (3 / 49) := by
  rw [etaDelta]

/-- Positivity of `etaDelta δ` for `δ > 0`. -/
theorem etaDelta_pos {δ : ℝ} (hδ : 0 < δ) : 0 < etaDelta δ :=
  lt_min (by positivity) (by norm_num)

/-- Explicit mixing constant `C_δ = (p_δ * η_δ)⁻¹` appearing in Fact 3.1. -/
noncomputable def samplerConst (δ : ℝ) : ℝ :=
  (pDelta δ * etaDelta δ)⁻¹

/-- Unfolding lemma for `samplerConst`. -/
theorem samplerConst_eq (δ : ℝ) : samplerConst δ = (pDelta δ * etaDelta δ)⁻¹ := by
  rw [samplerConst]

/-- Positivity of `samplerConst δ` for `δ > 0`. -/
theorem samplerConst_pos {δ : ℝ} (hδ : 0 < δ) : 0 < samplerConst δ :=
  inv_pos.mpr (mul_pos (pDelta_pos hδ) (etaDelta_pos hδ))

/-! ### Lazy Local Metropolis Chain Definition (Section 3.1) -/

/-- Active-active edge pass condition (Eq. `eq:active-edge-passes`):
`c(u) ≠ c(v)`, `c(u) ≠ x(v)`, and `x(u) ≠ c(v)`. -/
def activeEdgePasses {V : Type*} {χ : ℕ} (x c : V → Fin χ) (u v : V) : Prop :=
  c u ≠ c v ∧ c u ≠ x v ∧ x u ≠ c v

/-- Semantic characterization of `activeEdgePasses`. -/
theorem activeEdgePasses_iff {V : Type*} {χ : ℕ} {x c : V → Fin χ} {u v : V} :
    activeEdgePasses x c u v ↔ c u ≠ c v ∧ c u ≠ x v ∧ x u ≠ c v :=
  Iff.rfl

/-- Symmetry of `activeEdgePasses` in `u` and `v`. -/
theorem activeEdgePasses_symm {V : Type*} {χ : ℕ} {x c : V → Fin χ} {u v : V} :
    activeEdgePasses x c u v ↔ activeEdgePasses x c v u := by
  simp only [activeEdgePasses]
  tauto

/-- Active-inactive boundary edge pass condition (Eq. `eq:boundary-edge-passes`):
active endpoint `v` with proposal `c(v)` and inactive endpoint `u` with current color `x(u)`
passes iff `c(v) ≠ x(u)`. -/
def boundaryEdgePasses {V : Type*} {χ : ℕ} (x c : V → Fin χ) (v u : V) : Prop :=
  c v ≠ x u

/-- Semantic characterization of `boundaryEdgePasses`. -/
theorem boundaryEdgePasses_iff {V : Type*} {χ : ℕ} {x c : V → Fin χ} {v u : V} :
    boundaryEdgePasses x c v u ↔ c v ≠ x u :=
  Iff.rfl

/-- Vertex acceptance predicate: vertex `v` is active and every incident edge passes under
Eqs. `eq:active-edge-passes` and `eq:boundary-edge-passes`. -/
def vertexAccepts {V : Type*} {χ : ℕ} (G : SimpleGraph V) (x : V → Fin χ)
    (a : V → Bool) (c : V → Fin χ) (v : V) : Prop :=
  a v = true ∧ ∀ u : V, G.Adj v u →
    if a u = true then activeEdgePasses x c u v else boundaryEdgePasses x c v u

/-- Semantic characterization of `vertexAccepts`. -/
theorem vertexAccepts_iff {V : Type*} {χ : ℕ} {G : SimpleGraph V} {x : V → Fin χ}
    {a : V → Bool} {c : V → Fin χ} {v : V} :
    vertexAccepts G x a c v ↔
      a v = true ∧ ∀ u : V, G.Adj v u →
        if a u = true then activeEdgePasses x c u v else boundaryEdgePasses x c v u :=
  Iff.rfl

/-- Deterministic next coloring produced from current coloring `x` and per-vertex independent
randomness `r : V → Bool × Fin χ` (activation bit + uniform proposal). -/
noncomputable def lazyLocalMetropolisNext {V : Type*} {χ : ℕ} (G : SimpleGraph V)
    (x : V → Fin χ) (r : V → Bool × Fin χ) (v : V) : Fin χ :=
  @ite (Fin χ) (vertexAccepts G x (fun u => (r u).1) (fun u => (r u).2) v)
    (Classical.propDecidable _) (r v).2 (x v)

/-- Value of `lazyLocalMetropolisNext` when vertex `v` accepts. -/
theorem lazyLocalMetropolisNext_of_accept {V : Type*} {χ : ℕ} {G : SimpleGraph V}
    {x : V → Fin χ} {r : V → Bool × Fin χ} {v : V}
    (h : vertexAccepts G x (fun u => (r u).1) (fun u => (r u).2) v) :
    lazyLocalMetropolisNext G x r v = (r v).2 := by
  classical
  rw [lazyLocalMetropolisNext, ite_eq_left h]

/-- Value of `lazyLocalMetropolisNext` when vertex `v` does not accept. -/
theorem lazyLocalMetropolisNext_of_not_accept {V : Type*} {χ : ℕ} {G : SimpleGraph V}
    {x : V → Fin χ} {r : V → Bool × Fin χ} {v : V}
    (h : ¬ vertexAccepts G x (fun u => (r u).1) (fun u => (r u).2) v) :
    lazyLocalMetropolisNext G x r v = x v := by
  classical
  rw [lazyLocalMetropolisNext, ite_eq_right h]

/-- Single-vertex random draw `(a_v, c_v)` with `a_v ~ Bern(p)` and independent
`c_v ~ Unif(Fin χ)`. -/
noncomputable def llmVertexRand (χ : ℕ) (hχ : 0 < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PMF (Bool × Fin χ) :=
  PMF.ofFintype
    (fun z => (if z.1 then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) * (χ : ℝ≥0∞)⁻¹)
    (by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hχne : (χ : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hχ.ne'
      have hχtop : (χ : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top χ
      rw [← mul_add, ← add_mul, ← ENNReal.ofReal_add hp0 (by linarith), add_sub_cancel,
        ENNReal.ofReal_one, one_mul, ENNReal.mul_inv_cancel hχne hχtop])

/-- Pointwise mass formula for `llmVertexRand`. -/
theorem llmVertexRand_apply (χ : ℕ) (hχ : 0 < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (a : Bool) (c : Fin χ) :
    llmVertexRand χ hχ p hp0 hp1 (a, c) =
      (if a then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) * (χ : ℝ≥0∞)⁻¹ := by
  rw [llmVertexRand]
  rfl

/-- Real-valued mass of `llmVertexRand` at `(true, c)` is `p / χ`. -/
theorem llmVertexRand_toReal_true (χ : ℕ) (hχ : 0 < χ) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (c : Fin χ) :
    (llmVertexRand χ hχ p hp0 hp1 (true, c)).toReal = p / (χ : ℝ) := by
  rw [llmVertexRand_apply, ite_eq_left rfl, ENNReal.toReal_mul, ENNReal.toReal_ofReal hp0,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]

/-- `llmVertexRand` assigns equal mass to `(a, c)` and `(a, c')`. -/
theorem llmVertexRand_apply_snd_irrel (χ : ℕ) (hχ : 0 < χ) (p : ℝ) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (a : Bool) (c c' : Fin χ) :
    llmVertexRand χ hχ p hp0 hp1 (a, c) = llmVertexRand χ hχ p hp0 hp1 (a, c') := by
  rw [llmVertexRand_apply, llmVertexRand_apply]

/-- Product distribution of independent per-vertex draws across `V`. -/
noncomputable def llmRandLaw (V : Type*) [Fintype V] (χ : ℕ) (hχ : 0 < χ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF (V → Bool × Fin χ) :=
  Cslib.Probability.PMF.pi fun _ : V => llmVertexRand χ hχ p hp0 hp1

/-- Unfolding lemma for `llmRandLaw`. -/
theorem llmRandLaw_eq (V : Type*) [Fintype V] (χ : ℕ) (hχ : 0 < χ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    llmRandLaw V χ hχ p hp0 hp1 =
      Cslib.Probability.PMF.pi (fun _ : V => llmVertexRand χ hχ p hp0 hp1) := by
  rw [llmRandLaw]

/-- The Lazy Local Metropolis Markov chain on `Ω_χ = V → Fin χ` with activation probability `p`. -/
noncomputable def lazyLocalMetropolisChain {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : ℕ) (hχ : 0 < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : MarkovChain (V → Fin χ) where
  step x := (llmRandLaw V χ hχ p hp0 hp1).map (lazyLocalMetropolisNext G x)

/-- Step formula for `lazyLocalMetropolisChain`. -/
theorem lazyLocalMetropolisChain_step_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : ℕ) (hχ : 0 < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : V → Fin χ) :
    (lazyLocalMetropolisChain G χ hχ p hp0 hp1).step x =
      (llmRandLaw V χ hχ p hp0 hp1).map (lazyLocalMetropolisNext G x) := by
  rw [lazyLocalMetropolisChain]

/-- The uniform distribution `π_χ` over proper `χ`-colorings of `G`, viewed as a `PMF` on
`Ω_χ = V → Fin χ`. -/
noncomputable def uniformProperColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ) : PMF (V → Fin χ) :=
  uniformOfFinset (G.properColorings χ) (G.properColorings_nonempty hχ)

/-- Unfolding lemma for `uniformProperColoring`. -/
theorem uniformProperColoring_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ) :
    uniformProperColoring G χ hχ =
      uniformOfFinset (G.properColorings χ) (G.properColorings_nonempty hχ) := by
  rw [uniformProperColoring]

/-- Support characterization of `uniformProperColoring`. -/
theorem mem_support_uniformProperColoring {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {χ : ℕ} (hχ : G.maxDegree < χ) (x : V → Fin χ) :
    x ∈ (uniformProperColoring G χ hχ).support ↔ G.IsProperColoring x := by
  simp [uniformProperColoring, SimpleGraph.mem_properColorings]

/-! ### Faithful CONGEST Round Implementation -/

/-- Bit-string encoding of a Lazy Local Metropolis message `(currentColor, optionalProposal)`
using `encodeFin` and `encodeOptionFin`. -/
def encodeLLMMsg {χ : ℕ} (m : Fin χ × Option (Fin χ)) : List Bool :=
  encodeFin m.1 ++ encodeOptionFin m.2

/-- `encodeLLMMsg` is injective. -/
theorem encodeLLMMsg_injective (χ : ℕ) : Function.Injective (@encodeLLMMsg χ) := by
  intro a b h
  have hlen : (encodeFin a.1).length = (encodeFin b.1).length := by
    simp [length_encodeFin]
  obtain ⟨h1, h2⟩ := List.append_inj h hlen
  exact Prod.ext (encodeFin_injective χ h1) (encodeOptionFin_injective χ h2)

/-- Bit-length bound for `encodeLLMMsg`: at most `2 * Nat.clog 2 χ + 1` bits. -/
theorem length_encodeLLMMsg_le {χ : ℕ} (m : Fin χ × Option (Fin χ)) :
    (encodeLLMMsg m).length ≤ 2 * Nat.clog 2 χ + 1 := by
  simp only [encodeLLMMsg, List.length_append, length_encodeFin]
  have h := length_encodeOptionFin_le m.2
  omega

/-- One synchronous `CONGEST` round implementing the Lazy Local Metropolis step: each vertex
holds only its current color `Fin χ` as persistent local state, draws `(a_v, c_v)`, sends
`(x_v, if a_v then some c_v else none)` in at most `2 * Nat.clog 2 χ + 1` bits, and locally checks
Eqs. `eq:active-edge-passes` and `eq:boundary-edge-passes` on received neighbor messages. -/
noncomputable def llmCongestRound {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : ℕ) (hχ : 0 < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    CongestRound G (Fin χ) (Bool × Fin χ) (Fin χ × Option (Fin χ)) where
  randDist _ := llmVertexRand χ hχ p hp0 hp1
  send x r := (x, if r.1 then some r.2 else none)
  encode := encodeLLMMsg
  encode_injective := encodeLLMMsg_injective χ
  update v xv rv recv :=
    @ite (Fin χ)
      (rv.1 = true ∧ ∀ u : V, G.Adj v u →
        match (recv u).2 with
        | some cu => cu ≠ rv.2 ∧ cu ≠ xv ∧ (recv u).1 ≠ rv.2
        | none => rv.2 ≠ (recv u).1)
      (Classical.propDecidable _) rv.2 xv
  update_local v xv rv m₁ m₂ hloc := by
    classical
    have hiff :
        (∀ u : V, G.Adj v u →
          match (m₁ u).2 with
          | some cu => cu ≠ rv.2 ∧ cu ≠ xv ∧ (m₁ u).1 ≠ rv.2
          | none => rv.2 ≠ (m₁ u).1) ↔
        (∀ u : V, G.Adj v u →
          match (m₂ u).2 with
          | some cu => cu ≠ rv.2 ∧ cu ≠ xv ∧ (m₂ u).1 ≠ rv.2
          | none => rv.2 ≠ (m₂ u).1) := by
      refine forall_congr' fun u => imp_congr_right fun hu => ?_
      rw [hloc u hu]
    by_cases hp : rv.1 = true ∧ ∀ u : V, G.Adj v u →
        match (m₁ u).2 with
        | some cu => cu ≠ rv.2 ∧ cu ≠ xv ∧ (m₁ u).1 ≠ rv.2
        | none => rv.2 ≠ (m₁ u).1
    · rw [ite_eq_left hp, ite_eq_left ⟨hp.1, hiff.mp hp.2⟩]
    · rw [ite_eq_right hp, ite_eq_right fun h => hp ⟨h.1, hiff.mpr h.2⟩]

/-- Every message in `llmCongestRound` uses at most `2 * Nat.clog 2 χ + 1` bits. -/
theorem llmCongestRound_hasMsgBitsLe {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : ℕ) (hχ : 0 < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (llmCongestRound G χ hχ p hp0 hp1).HasMsgBitsLe (2 * Nat.clog 2 χ + 1) := by
  rw [CongestRound.hasMsgBitsLe_iff]
  intro _ _
  exact length_encodeLLMMsg_le _

/-- Executing `llmCongestRound` matches one step of `lazyLocalMetropolisChain` identically. -/
theorem llmCongestRound_step_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (χ : ℕ) (hχ : 0 < χ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : V → Fin χ) :
    (llmCongestRound G χ hχ p hp0 hp1).step x =
      (lazyLocalMetropolisChain G χ hχ p hp0 hp1).step x := by
  classical
  rw [CongestRound.step_eq, lazyLocalMetropolisChain_step_eq, llmRandLaw_eq]
  congr 1
  funext r v
  have hiff :
      ((r v).1 = true ∧ ∀ u : V, G.Adj v u →
        match (if (r u).1 = true then some (r u).2 else none) with
        | some cu => cu ≠ (r v).2 ∧ cu ≠ x v ∧ x u ≠ (r v).2
        | none => (r v).2 ≠ x u) ↔
      vertexAccepts G x (fun u => (r u).1) (fun u => (r u).2) v := by
    rw [vertexAccepts_iff]
    refine and_congr Iff.rfl (forall_congr' fun u => imp_congr_right fun _ => ?_)
    cases (r u).1 <;> simp [activeEdgePasses_iff, boundaryEdgePasses_iff]
  dsimp only [llmCongestRound]
  by_cases hacc : vertexAccepts G x (fun u => (r u).1) (fun u => (r u).2) v
  · rw [lazyLocalMetropolisNext_of_accept hacc, ite_eq_left (hiff.mpr hacc)]
  · rw [lazyLocalMetropolisNext_of_not_accept hacc, ite_eq_right (mt hiff.mp hacc)]

/-! ### Closure of Proper Colorings and Reversibility of `π_χ` -/

/-- One step of the Lazy Local Metropolis chain preserves properness. -/
theorem isProperColoring_lazyLocalMetropolisNext {V : Type*} {χ : ℕ} {G : SimpleGraph V}
    {x : V → Fin χ} (hx : G.IsProperColoring x) (r : V → Bool × Fin χ) :
    G.IsProperColoring (lazyLocalMetropolisNext G x r) := by
  classical
  rw [SimpleGraph.isProperColoring_iff] at hx ⊢
  intro u v huv
  by_cases hu : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u
  · by_cases hv : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) v
    · rw [lazyLocalMetropolisNext_of_accept hu, lazyLocalMetropolisNext_of_accept hv]
      have hpass := hu.2 v huv
      rw [ite_eq_left hv.1] at hpass
      exact hpass.1.symm
    · rw [lazyLocalMetropolisNext_of_accept hu, lazyLocalMetropolisNext_of_not_accept hv]
      have hpass := hu.2 v huv
      by_cases hav : (r v).1 = true
      · rw [ite_eq_left hav] at hpass
        exact hpass.2.2.symm
      · rw [ite_eq_right hav] at hpass
        exact hpass
  · by_cases hv : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) v
    · rw [lazyLocalMetropolisNext_of_not_accept hu, lazyLocalMetropolisNext_of_accept hv]
      have hpass := hv.2 u huv.symm
      by_cases hau : (r u).1 = true
      · rw [ite_eq_left hau] at hpass
        exact hpass.2.2
      · rw [ite_eq_right hau] at hpass
        exact hpass.symm
    · rw [lazyLocalMetropolisNext_of_not_accept hu, lazyLocalMetropolisNext_of_not_accept hv]
      exact hx u v huv

/-- Time-reversal involution on randomness witnessing detailed balance between proper colorings
`x` and `y`: flips proposals on differing vertices `x v ≠ y v` to `x v`. -/
private def reverseProposal {V : Type*} {χ : ℕ}
    (x y : V → Fin χ) (r : V → Bool × Fin χ) : V → Bool × Fin χ :=
  fun v => if x v ≠ y v then ((r v).1, x v) else r v

/-- `reverseProposal` preserves the probability mass under `llmRandLaw`. -/
private theorem llmRandLaw_reverseProposal {V : Type*} [Fintype V]
    {χ : ℕ} (hχ : 0 < χ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x y : V → Fin χ) (r : V → Bool × Fin χ) :
    llmRandLaw V χ hχ p hp0 hp1 (reverseProposal x y r) =
      llmRandLaw V χ hχ p hp0 hp1 r := by
  classical
  simp only [llmRandLaw, pi_apply]
  refine Finset.prod_congr rfl fun v _ => ?_
  dsimp only [reverseProposal]
  split_ifs
  · exact llmVertexRand_apply_snd_irrel χ hχ p hp0 hp1 (r v).1 (x v) (r v).2
  · rfl

/-- If `x` is proper and `lazyLocalMetropolisNext G x r = y`, then `reverseProposal x y r` maps
`y` back to `x`. -/
private theorem lazyLocalMetropolisNext_reverseProposal {V : Type*} {χ : ℕ}
    {G : SimpleGraph V} {x y : V → Fin χ} (hx : G.IsProperColoring x)
    {r : V → Bool × Fin χ} (hxy : lazyLocalMetropolisNext G x r = y) :
    lazyLocalMetropolisNext G y (reverseProposal x y r) = x := by
  classical
  rw [SimpleGraph.isProperColoring_iff] at hx
  have hD : ∀ u : V, x u ≠ y u →
      vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u ∧ (r u).2 = y u := by
    intro u hne
    have hval : lazyLocalMetropolisNext G x r u = y u := congrFun hxy u
    by_cases hacc : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) u
    · rw [lazyLocalMetropolisNext_of_accept hacc] at hval
      exact ⟨hacc, hval⟩
    · rw [lazyLocalMetropolisNext_of_not_accept hacc] at hval
      exact absurd hval hne
  have ha_eq : (fun w => (reverseProposal x y r w).1) = (fun w => (r w).1) := by
    ext w
    dsimp only [reverseProposal]
    split_ifs <;> rfl
  ext v
  by_cases hv : x v ≠ y v
  · obtain ⟨hacc_v, hrv_eq⟩ := hD v hv
    have hacc' : vertexAccepts G y (fun w => (reverseProposal x y r w).1)
        (fun w => (reverseProposal x y r w).2) v := by
      rw [ha_eq]
      refine ⟨hacc_v.1, fun u huv => ?_⟩
      by_cases hu : x u ≠ y u
      · obtain ⟨hacc_u, hru_eq⟩ := hD u hu
        rw [ite_eq_left hacc_u.1]
        have hpass_uv := hacc_v.2 u huv
        rw [ite_eq_left hacc_u.1] at hpass_uv
        simp only [activeEdgePasses, reverseProposal, ite_eq_left hu, ite_eq_left hv]
        refine ⟨hx u v huv.symm, ?_, ?_⟩
        · rw [← hrv_eq]; exact hpass_uv.2.2
        · rw [← hru_eq]; exact hpass_uv.2.1
      · push Not at hu
        by_cases hau : (r u).1 = true
        · rw [ite_eq_left hau]
          have hpass_uv := hacc_v.2 u huv
          rw [ite_eq_left hau] at hpass_uv
          simp only [activeEdgePasses, reverseProposal, ite_eq_right (not_not.mpr hu),
            ite_eq_left hv]
          refine ⟨hpass_uv.2.1, ?_, ?_⟩
          · rw [← hrv_eq]; exact hpass_uv.1
          · rw [← hu]; exact hx u v huv.symm
        · rw [ite_eq_right hau]
          simp only [boundaryEdgePasses, reverseProposal, ite_eq_left hv, ← hu]
          exact hx v u huv
    rw [lazyLocalMetropolisNext_of_accept hacc']
    simp [reverseProposal, hv]
  · push Not at hv
    by_cases hrv : (r v).2 = x v
    · by_cases hacc' : vertexAccepts G y (fun w => (reverseProposal x y r w).1)
          (fun w => (reverseProposal x y r w).2) v
      · rw [lazyLocalMetropolisNext_of_accept hacc']
        simp [reverseProposal, hv, hrv]
      · rw [lazyLocalMetropolisNext_of_not_accept hacc', hv]
    · have hnotacc_v : ¬ vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) v := by
        intro hacc
        have hval : lazyLocalMetropolisNext G x r v = y v := congrFun hxy v
        rw [lazyLocalMetropolisNext_of_accept hacc, ← hv] at hval
        exact hrv hval
      have hnotacc' : ¬ vertexAccepts G y (fun w => (reverseProposal x y r w).1)
          (fun w => (reverseProposal x y r w).2) v := by
        rw [ha_eq]
        intro hacc'
        apply hnotacc_v
        refine ⟨hacc'.1, fun u huv => ?_⟩
        by_cases hu : x u ≠ y u
        · obtain ⟨hacc_u, -⟩ := hD u hu
          rw [ite_eq_left hacc_u.1]
          have hpass_vu := hacc_u.2 v huv.symm
          rw [ite_eq_left hacc'.1] at hpass_vu
          exact activeEdgePasses_symm.mp hpass_vu
        · push Not at hu
          have hpass' := hacc'.2 u huv
          by_cases hau : (r u).1 = true
          · rw [ite_eq_left hau] at hpass' ⊢
            simpa [activeEdgePasses, reverseProposal, hu, hv] using hpass'
          · rw [ite_eq_right hau] at hpass' ⊢
            simpa [boundaryEdgePasses, reverseProposal, hv, hu] using hpass'
      rw [lazyLocalMetropolisNext_of_not_accept hnotacc', hv]

/-- `reverseProposal y x` is a left inverse to `reverseProposal x y` on `{r | next x r = y}`. -/
private theorem reverseProposal_invol {V : Type*} {χ : ℕ}
    {G : SimpleGraph V} {x y : V → Fin χ} {r : V → Bool × Fin χ}
    (hxy : lazyLocalMetropolisNext G x r = y) :
    reverseProposal y x (reverseProposal x y r) = r := by
  classical
  funext v
  apply Prod.ext
  · dsimp only [reverseProposal]
    split_ifs <;> rfl
  · dsimp only [reverseProposal]
    by_cases hv : x v ≠ y v
    · rw [ite_eq_left hv.symm, ite_eq_left hv]
      have hval : lazyLocalMetropolisNext G x r v = y v := congrFun hxy v
      by_cases hacc : vertexAccepts G x (fun w => (r w).1) (fun w => (r w).2) v
      · rw [lazyLocalMetropolisNext_of_accept hacc] at hval
        exact hval.symm
      · rw [lazyLocalMetropolisNext_of_not_accept hacc] at hval
        exact absurd hval hv
    · push Not at hv
      rw [ite_eq_right (not_not.mpr hv.symm), ite_eq_right (not_not.mpr hv)]

/-- **Detailed balance**: `π_χ` is reversible for the Lazy Local Metropolis chain. -/
theorem isReversible_lazyLocalMetropolis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (lazyLocalMetropolisChain G χ (Nat.zero_lt_of_lt hχ) p hp0 hp1).IsReversible
      (uniformProperColoring G χ hχ) := by
  classical
  have hχ0 : 0 < χ := Nat.zero_lt_of_lt hχ
  intro x y
  by_cases hx : G.IsProperColoring x
  · by_cases hy : G.IsProperColoring y
    · have hπeq : uniformProperColoring G χ hχ x = uniformProperColoring G χ hχ y := by
        simp [uniformProperColoring, uniformOfFinset_apply, SimpleGraph.mem_properColorings,
          hx, hy]
      rw [hπeq]
      congr 1
      simp only [lazyLocalMetropolisChain, PMF.map_apply, tsum_fintype]
      have hL : (∑ a : V → Bool × Fin χ,
            @ite _ (y = lazyLocalMetropolisNext G x a) (Classical.propDecidable _)
              (llmRandLaw V χ hχ0 p hp0 hp1 a) 0) =
          ∑ r ∈ Finset.univ.filter (fun r => y = lazyLocalMetropolisNext G x r),
            llmRandLaw V χ hχ0 p hp0 hp1 r := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun r _ => by
          by_cases h : y = lazyLocalMetropolisNext G x r <;> simp [h]
      have hR : (∑ a : V → Bool × Fin χ,
            @ite _ (x = lazyLocalMetropolisNext G y a) (Classical.propDecidable _)
              (llmRandLaw V χ hχ0 p hp0 hp1 a) 0) =
          ∑ r ∈ Finset.univ.filter (fun r => x = lazyLocalMetropolisNext G y r),
            llmRandLaw V χ hχ0 p hp0 hp1 r := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun r _ => by
          by_cases h : x = lazyLocalMetropolisNext G y r <;> simp [h]
      rw [hL, hR]
      refine Finset.sum_bij (fun r _ => reverseProposal x y r) ?_ ?_ ?_ ?_
      · intro r hr
        have hxy : lazyLocalMetropolisNext G x r = y := (Finset.mem_filter.mp hr).2.symm
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, (lazyLocalMetropolisNext_reverseProposal hx hxy).symm⟩
      · intro r₁ hr₁ r₂ hr₂ hEq
        have h1 : lazyLocalMetropolisNext G x r₁ = y := (Finset.mem_filter.mp hr₁).2.symm
        have h2 : lazyLocalMetropolisNext G x r₂ = y := (Finset.mem_filter.mp hr₂).2.symm
        calc r₁ = reverseProposal y x (reverseProposal x y r₁) :=
              (reverseProposal_invol h1).symm
          _ = reverseProposal y x (reverseProposal x y r₂) := by rw [hEq]
          _ = r₂ := reverseProposal_invol h2
      · intro r' hr'
        have hyx : lazyLocalMetropolisNext G y r' = x := (Finset.mem_filter.mp hr').2.symm
        refine ⟨reverseProposal y x r',
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (lazyLocalMetropolisNext_reverseProposal hy hyx).symm⟩,
          reverseProposal_invol hyx⟩
      · intro r _
        exact (llmRandLaw_reverseProposal hχ0 hp0 hp1 x y r).symm
    · have hπy : uniformProperColoring G χ hχ y = 0 := by
        simp [uniformProperColoring, uniformOfFinset_apply, SimpleGraph.mem_properColorings,
          hy]
      have hstep : (lazyLocalMetropolisChain G χ hχ0 p hp0 hp1).step x y = 0 := by
        simp only [lazyLocalMetropolisChain, PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [ite_eq_right]
        intro heq
        exact absurd (heq ▸ isProperColoring_lazyLocalMetropolisNext hx r) hy
      rw [hπy, hstep, mul_zero, zero_mul]
  · by_cases hy : G.IsProperColoring y
    · have hπx : uniformProperColoring G χ hχ x = 0 := by
        simp [uniformProperColoring, uniformOfFinset_apply, SimpleGraph.mem_properColorings,
          hx]
      have hstep : (lazyLocalMetropolisChain G χ hχ0 p hp0 hp1).step y x = 0 := by
        simp only [lazyLocalMetropolisChain, PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun r _ => ?_
        rw [ite_eq_right]
        intro heq
        exact absurd (heq ▸ isProperColoring_lazyLocalMetropolisNext hy r) hx
      rw [hπx, hstep, mul_zero, zero_mul]
    · have hπx : uniformProperColoring G χ hχ x = 0 := by
        simp [uniformProperColoring, uniformOfFinset_apply, SimpleGraph.mem_properColorings,
          hx]
      have hπy : uniformProperColoring G χ hχ y = 0 := by
        simp [uniformProperColoring, uniformOfFinset_apply, SimpleGraph.mem_properColorings,
          hy]
      rw [hπx, hπy, zero_mul, zero_mul]

/-- `π_χ` is stationary for the Lazy Local Metropolis chain. -/
theorem isStationary_lazyLocalMetropolis {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (χ : ℕ) (hχ : G.maxDegree < χ)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (lazyLocalMetropolisChain G χ (Nat.zero_lt_of_lt hχ) p hp0 hp1).IsStationary
      (uniformProperColoring G χ hχ) :=
  (isReversible_lazyLocalMetropolis G χ hχ p hp0 hp1).isStationary

end Papers.arxiv_2608_02920
