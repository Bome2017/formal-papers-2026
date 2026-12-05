module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Raymond Jiang,
   Krishna Kalathur, "Multi-tier Flexible Graph Connectivity", arXiv:2608.28313,
   https://arxiv.org/abs/2608.28313. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_28313.LPSolver
public import CslibFrontier.Probability.Chernoff

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent Randomized Rounding and Theorem 1.1

Formalizes Section 2.2 and Theorem 1.1 of *Multi-tier Flexible Graph Connectivity*
(`arXiv:2608.28313`, `main.tex`, L116-118, L377-485):

* **Algorithm 2** (`alg:edge_selection`, `main.tex`, L381-402): `heavyEdges`, `lightEdges`,
  `roundingOutcomePMF` (via `Cslib.Probability.PMF.pi`), and `roundingPMF`.
* **Lemma 2.9** (`lem:deficient`, `main.tex`, L410-429): every nontrivial cut `R` is deficient
  with probability at most `|V|^{-20k}` (`prob_deficient_le`), proved via
  `Cslib.Probability.PMF.pi_sum_le_one_sub_mul`.
* **Lemma 2.10** (`lem:deficient_big`, `main.tex`, L432-446): every cut `R` with capacity
  `u_x(δ(R)) ≥ ℓ ∏ q_i` (`ℓ ≥ 2k`) is deficient with probability at most `|V|^{-10ℓ}`
  (`prob_deficient_big_le`), valid for any relaxed LP solution `x ∈ [0, 1 + 1/20]^E`.
* **Lemma 2.11** (`lem:high_prob`, `main.tex`, L448-474): the rounded subgraph `F` is
  `(𝒯, 𝒬)`-FGC with probability at least `1 - 2 · |V|^{-4} ≥ 7/8` (`prob_infeasible_le`).
* **Lemma 2.12** (`lem:rounding`, `main.tex`, L476-484): with probability at least `1/3`
  (in fact `≥ 3/8`), `F` is `(𝒯, 𝒬)`-FGC and has cost at most `200 k^2 log |V| · c · x`
  (`roundingPMF_spec`).
* **Theorem 1.1** (`thm:log-approx`, `main.tex`, L116-118): both the exact-LP-optimum form
  (`log_approx_from_optimalLP`, factor `200 k^2 log |V|`) and the end-to-end algorithm
  combining `ellipsoidSolveLP` and Algorithm 2 (`logApproxPMF`, `logApproxPMF_spec`,
  factor `400 k^2 log |V|`, success probability `≥ 1/3`).
-/

public section

namespace Papers.arxiv_2608_28313

open Finset
open Cslib.WeightedCut
open Cslib.Probability.PMF

section Algorithm2Defs

/-- Scaling factor `100 k^2 log n` used by Algorithm 2 (`alg:edge_selection`, `main.tex`, L388). -/
noncomputable def roundingScale (n k : ℕ) : ℝ :=
  100 * (k : ℝ) ^ 2 * Real.log (n : ℝ)

/-- Heavy edge set `A = {e ∈ E : (100 k^2 log |V|) · x_e ≥ 1}` (`main.tex`, L388). -/
noncomputable def heavyEdges {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) (x : Sym2 V → ℝ) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦ 1 ≤ roundingScale (Fintype.card V) k * x e

/-- Light edge set `B = E \ A` (`main.tex`, L389). -/
noncomputable def lightEdges {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) (x : Sym2 V → ℝ) : Finset (Sym2 V) :=
  G.edgeFinset \ heavyEdges G k x

/-- Clamped sampling probability `min(1, max(0, (100 k^2 log |V|) x_e))` for edge `e`
(`main.tex`, L388-393). -/
noncomputable def roundingEdgeProb {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) (x : Sym2 V → ℝ) (e : {e // e ∈ G.edgeFinset}) : ℝ :=
  min 1 (max 0 (roundingScale (Fintype.card V) k * x e.val))

private lemma roundingEdgeProb_mem_Icc {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) (x : Sym2 V → ℝ) (e : {e // e ∈ G.edgeFinset}) :
    0 ≤ roundingEdgeProb G k x e ∧ roundingEdgeProb G k x e ≤ 1 := by
  unfold roundingEdgeProb
  exact ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private noncomputable def bernBoolPMF (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) (by
    rw [Fintype.sum_bool]
    simp only [↓reduceIte, Bool.false_eq_true, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1),
      add_sub_cancel, ENNReal.ofReal_one])

private lemma bernBoolPMF_true_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernBoolPMF p hp0 hp1 true).toReal = p := by
  simp [bernBoolPMF, ENNReal.toReal_ofReal hp0]

private lemma bernBoolPMF_false_toReal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernBoolPMF p hp0 hp1 false).toReal = 1 - p := by
  simp [bernBoolPMF, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]

/-- Edge subset selected by a Boolean outcome vector `ω : G.edgeFinset → Bool`. -/
def selectedEdges {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (ω : {e // e ∈ G.edgeFinset} → Bool) : Finset (Sym2 V) :=
  (Finset.univ.filter fun e : {e // e ∈ G.edgeFinset} ↦ ω e = true).image Subtype.val

lemma selectedEdges_subset {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (ω : {e // e ∈ G.edgeFinset} → Bool) : selectedEdges G ω ⊆ G.edgeFinset := by
  intro e he
  rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
  exact e'.property

lemma mem_selectedEdges_iff {V : Type*} [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet]
    (ω : {e // e ∈ G.edgeFinset} → Bool) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    e ∈ selectedEdges G ω ↔ ω ⟨e, he⟩ = true := by
  unfold selectedEdges
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨e', he'⟩, hω, rfl⟩
    exact hω
  · intro hω
    exact ⟨⟨e, he⟩, hω, rfl⟩

/-- Independent product distribution over edge-selection outcomes in **Algorithm 2**
(`alg:edge_selection`, `main.tex`, L381-402), via `Cslib.Probability.PMF.pi`. -/
noncomputable def roundingOutcomePMF {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) (x : Sym2 V → ℝ) :
    PMF ({e // e ∈ G.edgeFinset} → Bool) :=
  Cslib.Probability.PMF.pi fun e ↦
    bernBoolPMF (roundingEdgeProb G k x e) (roundingEdgeProb_mem_Icc G k x e).1
      (roundingEdgeProb_mem_Icc G k x e).2

/-- Distribution over output edge sets `F ⊆ E` produced by **Algorithm 2**
(`alg:edge_selection`, `main.tex`, L381-402). -/
noncomputable def roundingPMF {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] (k : ℕ) (x : Sym2 V → ℝ) : PMF (Finset (Sym2 V)) :=
  (roundingOutcomePMF G k x).map (selectedEdges G)

end Algorithm2Defs

section ProbabilityHelpers

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  have hexp1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]
    norm_num
  nlinarith [Real.exp_pos ((1 : ℝ) / 2)]

private lemma half_lt_log_nat {n : ℕ} (hn : 2 ≤ n) : (1 : ℝ) / 2 < Real.log (n : ℝ) := by
  have h2n : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact lt_of_lt_of_le half_lt_log_two (Real.log_le_log (by norm_num) h2n)

private lemma exp_neg_mul_log_eq_zpow {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    Real.exp (-(m : ℝ) * Real.log (n : ℝ)) = (n : ℝ) ^ (-(m : ℤ)) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [neg_mul, zpow_neg, zpow_natCast, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hnpos]

private lemma toOuterMeasure_map_toReal {α β : Type*} [Finite α]
    (p : PMF α) (f : α → β) (S : Set β) :
    ((p.map f).toOuterMeasure S).toReal = (p.toOuterMeasure (f ⁻¹' S)).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite _
  have h1 : (p.map f).toOuterMeasure S = p.toOuterMeasure (f ⁻¹' S) := by
    have hmap_sum : ∀ b : β, (p.map f) b = ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), p a := by
      intro b
      rw [PMF.map_apply, tsum_fintype, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases h : f a = b
      · simp [h]
      · simp [h, Ne.symm h]
    let img : Finset β := Finset.univ.image f
    have htsum : ∑' b, S.indicator (p.map f) b = ∑ b ∈ img, S.indicator (p.map f) b := by
      rw [tsum_eq_sum]
      intro b hb
      have h0 : (p.map f) b = 0 := by
        rw [hmap_sum]
        refine Finset.sum_eq_zero fun a ha ↦ ?_
        exfalso
        exact hb (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, (Finset.mem_filter.mp ha).2⟩)
      by_cases hS : b ∈ S <;> simp [hS, h0]
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply_fintype, htsum]
    calc
      ∑ b ∈ img, S.indicator (p.map f) b
          = ∑ b ∈ img, if b ∈ S then ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), p a else 0 := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hS : b ∈ S <;> simp [hS, hmap_sum]
      _ = ∑ b ∈ img, ∑ a ∈ Finset.univ.filter (fun a ↦ f a = b), if f a ∈ S then p a else 0 := by
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            by_cases hS : b ∈ S
            · simp only [hS, ↓reduceIte]
              refine Finset.sum_congr rfl fun a ha ↦ ?_
              have hfab := (Finset.mem_filter.mp ha).2
              simp [hfab, hS]
            · simp only [hS, ↓reduceIte]
              symm
              refine Finset.sum_eq_zero fun a ha ↦ ?_
              have hfab := (Finset.mem_filter.mp ha).2
              simp [hfab, hS]
      _ = ∑ a : α, if f a ∈ S then p a else 0 := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := img)
              (fun a _ ↦ Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)]
      _ = ∑ a : α, (f ⁻¹' S).indicator p a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            by_cases h : f a ∈ S <;> simp [h]
  rw [h1]

private lemma toOuterMeasure_toReal_inter_support {α : Type*} [Finite α] (p : PMF α) (S : Set α) :
    (p.toOuterMeasure S).toReal = (p.toOuterMeasure (S ∩ p.support)).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite _
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ p.support
  · by_cases hS : a ∈ S <;> simp [hS, ha]
  · have hp0 : p a = 0 := (PMF.apply_eq_zero_iff p a).mpr ha
    by_cases hS : a ∈ S <;> simp [hS, ha, hp0]

private lemma toOuterMeasure_biUnion_toReal_le {α ι : Type*} [Finite α] (p : PMF α)
    (I : Finset ι) (E : ι → Set α) :
    (p.toOuterMeasure (⋃ i ∈ I, E i)).toReal ≤ ∑ i ∈ I, (p.toOuterMeasure (E i)).toReal := by
  classical
  have : Fintype α := Fintype.ofFinite _
  rw [toOuterMeasure_apply_toReal]
  simp_rw [toOuterMeasure_apply_toReal]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  by_cases hmem : a ∈ ⋃ i ∈ I, E i
  · simp only [hmem, ↓reduceIte]
    rcases Set.mem_iUnion₂.mp hmem with ⟨i₀, hi₀, ha₀⟩
    calc
      (p a).toReal = (if a ∈ E i₀ then (p a).toReal else 0) := by simp [ha₀]
      _ ≤ ∑ i ∈ I, if a ∈ E i then (p a).toReal else 0 :=
        Finset.single_le_sum (f := fun i ↦ if a ∈ E i then (p a).toReal else 0)
          (fun i _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]) hi₀
  · simp only [hmem, ↓reduceIte]
    exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]

private lemma heavyEdges_subset_of_mem_support {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (k : ℕ) (x : Sym2 V → ℝ)
    {ω : {e // e ∈ G.edgeFinset} → Bool} (hω : ω ∈ (roundingOutcomePMF G k x).support) :
    heavyEdges G k x ⊆ selectedEdges G ω := by
  classical
  intro e he
  have hmem := Finset.mem_filter.mp he
  have heG : e ∈ G.edgeFinset := hmem.1
  have hge1 : 1 ≤ roundingScale (Fintype.card V) k * x e := hmem.2
  rw [mem_selectedEdges_iff G ω heG]
  have hprob1 : roundingEdgeProb G k x ⟨e, heG⟩ = 1 := by
    unfold roundingEdgeProb
    rw [max_eq_right (by linarith), min_eq_left hge1]
  have hsup := (Cslib.Probability.PMF.mem_support_pi_iff _ ω).mp hω ⟨e, heG⟩
  cases hval : ω ⟨e, heG⟩
  · exfalso
    rw [PMF.mem_support_iff, hval] at hsup
    apply hsup
    simp [bernBoolPMF, hprob1]
  · rfl

private lemma roundingEdgeProb_eq_of_mem_light {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hV : 2 ≤ Fintype.card V)
    {x : Sym2 V → ℝ} (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e)
    {e : {e // e ∈ G.edgeFinset}} (heB : e.val ∈ lightEdges G k x) :
    roundingEdgeProb G k x e = roundingScale (Fintype.card V) k * x e.val := by
  classical
  have hnotA : e.val ∉ heavyEdges G k x := (Finset.mem_sdiff.mp heB).2
  have hlt1 : roundingScale (Fintype.card V) k * x e.val < 1 := by
    by_contra hge
    push Not at hge
    exact hnotA (Finset.mem_filter.mpr ⟨e.property, hge⟩)
  have hscale_nonneg : 0 ≤ roundingScale (Fintype.card V) k := by
    unfold roundingScale
    have hlog := half_lt_log_nat hV
    positivity
  have hprod_nonneg : 0 ≤ roundingScale (Fintype.card V) k * x e.val :=
    mul_nonneg hscale_nonneg (hx e.val e.property)
  unfold roundingEdgeProb
  rw [max_eq_right hprod_nonneg, min_eq_right hlt1.le]

private lemma roundingEdgeProb_le_scale_mul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {k : ℕ} (hV : 2 ≤ Fintype.card V)
    {x : Sym2 V → ℝ} (hx : ∀ e ∈ G.edgeFinset, 0 ≤ x e)
    (e : {e // e ∈ G.edgeFinset}) :
    roundingEdgeProb G k x e ≤ roundingScale (Fintype.card V) k * x e.val := by
  have hscale_nonneg : 0 ≤ roundingScale (Fintype.card V) k := by
    unfold roundingScale
    have hlog := half_lt_log_nat hV
    positivity
  have hprod_nonneg : 0 ≤ roundingScale (Fintype.card V) k * x e.val :=
    mul_nonneg hscale_nonneg (hx e.val e.property)
  unfold roundingEdgeProb
  rw [max_eq_right hprod_nonneg]
  exact min_le_right _ _

end ProbabilityHelpers

section Lemmas29To212

/-- **Lemma 2.9** (`lem:deficient`, `main.tex`, L410-429): for any `δ ≥ 0`, any relaxed LP
solution `x` (`IsRelaxedLPFeasible T Q δ x`), `k ≥ 1`, `|V| ≥ 2`, and any nontrivial cut `R`,
the probability that `R` is deficient in the subgraph sampled by Algorithm 2 is at most
`|V|^{-20k}`. -/
theorem prob_deficient_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    {δ : ℝ} {x : Sym2 V → ℝ} (hx : IsRelaxedLPFeasible T Q δ x)
    (hV : 2 ≤ Fintype.card V) {R : Finset V} (hR : IsNonTrivialCut R) :
    ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal ≤
      (Fintype.card V : ℝ) ^ (-(20 * k : ℤ)) := by
  classical
  rw [roundingPMF, toOuterMeasure_map_toReal, toOuterMeasure_toReal_inter_support]
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog_gt : (1 : ℝ) / 2 < Real.log (n : ℝ) := half_lt_log_nat hV
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hx0 : ∀ e ∈ G.edgeFinset, 0 ≤ x e := fun e he ↦ (((isRelaxedLPFeasible_iff).mp hx).1 e he).1
  let A_R : Finset (Sym2 V) := heavyEdges G k x ∩ cutEdges G.edgeFinset R
  let B_R : Finset (Sym2 V) := lightEdges G k x ∩ cutEdges G.edgeFinset R
  have hA_sub_cut : A_R ⊆ cutEdges G.edgeFinset R := Finset.inter_subset_right
  by_cases hsafeA : ∃ i : Fin k, Q.req i ≤ (A_R ∩ T.tiers i).card
  · rcases hsafeA with ⟨i₀, hi₀⟩
    have hemp : (selectedEdges G ⁻¹' {F | IsDeficientCut T Q F R}) ∩
        (roundingOutcomePMF G k x).support = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hdef hsup
      have hAsub := heavyEdges_subset_of_mem_support G k x hsup
      have hsub_tier : A_R ∩ T.tiers i₀ ⊆ tierCutEdges T (selectedEdges G ω) R i₀ := by
        intro e he
        rcases Finset.mem_inter.mp he with ⟨heAR, heT⟩
        rcases Finset.mem_inter.mp heAR with ⟨heA, hecut⟩
        rw [tierCutEdges_eq_cutEdges_inter]
        exact Finset.mem_inter.mpr
          ⟨mem_cutEdges.mpr ⟨hAsub heA, (mem_cutEdges.mp hecut).2⟩, heT⟩
      have hsafe : IsSafeCut T Q (selectedEdges G ω) R :=
        (isSafeCut_iff).mpr ⟨i₀, hi₀.trans (Finset.card_le_card hsub_tier)⟩
      exact ((isDeficientCut_iff).mp hdef).2 hsafe
    rw [hemp, toOuterMeasure_apply_toReal]
    simp only [Set.mem_empty_iff_false, ↓reduceIte, Finset.sum_const_zero]
    positivity
  · push Not at hsafeA
    have hsat := (satisfiesCutConstraint_iff).mp
      (((isRelaxedLPFeasible_iff).mp hx).2 R hR A_R hA_sub_cut)
    have hpos_gap : ∀ i : Fin k, 0 < (Q.req i : ℝ) - ((A_R ∩ T.tiers i).card : ℝ) := fun i ↦ by
      have : ((A_R ∩ T.tiers i).card : ℝ) < (Q.req i : ℝ) := by exact_mod_cast hsafeA i
      linarith
    have hpos_eq : ∀ i : Fin k,
        posPart ((Q.req i : ℝ) - ((A_R ∩ T.tiers i).card : ℝ)) =
          (Q.req i : ℝ) - ((A_R ∩ T.tiers i).card : ℝ) :=
      fun i ↦ posPart_eq_self (hpos_gap i).le
    have hex_i : ∃ i : Fin k,
        ((Q.req i : ℝ) - ((A_R ∩ T.tiers i).card : ℝ)) / (k : ℝ) ≤
          edgeWeight x (B_R ∩ T.tiers i) := by
      by_contra hall
      push Not at hall
      have hsdiff_eq : ∀ i : Fin k, tierCutEdges T G.edgeFinset R i \ A_R = B_R ∩ T.tiers i := by
        intro i
        ext e
        simp only [Finset.mem_sdiff, tierCutEdges_eq_cutEdges_inter, Finset.mem_inter, A_R, B_R,
          lightEdges, mem_cutEdges]
        tauto
      have hlhs_lt : cutConstraintLHS T Q x R A_R < cutConstraintRHS T Q A_R := by
        rw [cutConstraintLHS_eq_sum]
        have hsum_lt :
            ∑ i : Fin k,
              (∏ j ∈ Finset.univ.erase i, posPart ((Q.req j : ℝ) - ((A_R ∩ T.tiers j).card : ℝ))) *
                edgeWeight x (tierCutEdges T G.edgeFinset R i \ A_R) <
            ∑ i : Fin k,
              (∏ j ∈ Finset.univ.erase i, posPart ((Q.req j : ℝ) - ((A_R ∩ T.tiers j).card : ℝ))) *
                (((Q.req i : ℝ) - ((A_R ∩ T.tiers i).card : ℝ)) / (k : ℝ)) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
          rw [hsdiff_eq i]
          refine mul_lt_mul_of_pos_left (hall i) ?_
          refine Finset.prod_pos fun j _ ↦ ?_
          rw [hpos_eq j]
          exact hpos_gap j
        have hsum_eq :
            ∑ i : Fin k,
              (∏ j ∈ Finset.univ.erase i, posPart ((Q.req j : ℝ) - ((A_R ∩ T.tiers j).card : ℝ))) *
                (((Q.req i : ℝ) - ((A_R ∩ T.tiers i).card : ℝ)) / (k : ℝ)) =
            cutConstraintRHS T Q A_R := by
          have hterm : ∀ i : Fin k,
              (∏ j ∈ Finset.univ.erase i, posPart ((Q.req j : ℝ) - ((A_R ∩ T.tiers j).card : ℝ))) *
                (((Q.req i : ℝ) - ((A_R ∩ T.tiers i).card : ℝ)) / (k : ℝ)) =
              cutConstraintRHS T Q A_R / (k : ℝ) := fun i ↦ by
            rw [mul_div_assoc', ← hpos_eq i, mul_comm (∏ j ∈ _, _),
              Finset.mul_prod_erase Finset.univ
                (fun j : Fin k ↦ posPart ((Q.req j : ℝ) - ((A_R ∩ T.tiers j).card : ℝ)))
                (Finset.mem_univ i),
              cutConstraintRHS_eq_prod]
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hkpos.ne']
        linarith
      linarith
    rcases hex_i with ⟨i, hi⟩
    set r : ℕ := Q.req i - (A_R ∩ T.tiers i).card
    have hr1 : 1 ≤ r := by have := hsafeA i; omega
    have hr_real : (r : ℝ) = (Q.req i : ℝ) - ((A_R ∩ T.tiers i).card : ℝ) := by
      dsimp only [r]
      rw [Nat.cast_sub (hsafeA i).le]
    let score : {e // e ∈ G.edgeFinset} → Bool → ℝ :=
      fun e b ↦ if e.val ∈ B_R ∩ T.tiers i ∧ b = true then 1 else 0
    have hscore : ∀ e b, b ∈ (bernBoolPMF (roundingEdgeProb G k x e)
        (roundingEdgeProb_mem_Icc G k x e).1 (roundingEdgeProb_mem_Icc G k x e).2).support →
        score e b ∈ Set.Icc (0 : ℝ) 1 := by
      intro e b _
      dsimp only [score]
      split_ifs <;> norm_num
    set μ : ℝ := 100 * (k : ℝ) * Real.log (n : ℝ) * (r : ℝ)
    have hmean_ge : μ ≤ ∑ e : {e // e ∈ G.edgeFinset}, ∑ b : Bool,
        (bernBoolPMF (roundingEdgeProb G k x e) (roundingEdgeProb_mem_Icc G k x e).1
          (roundingEdgeProb_mem_Icc G k x e).2 b).toReal * score e b := by
      have hterm_eq : ∀ e : {e // e ∈ G.edgeFinset},
          (∑ b : Bool,
            (bernBoolPMF (roundingEdgeProb G k x e) (roundingEdgeProb_mem_Icc G k x e).1
              (roundingEdgeProb_mem_Icc G k x e).2 b).toReal * score e b) =
          if e.val ∈ B_R ∩ T.tiers i then roundingScale n k * x e.val else 0 := by
        intro e
        rw [Fintype.sum_bool]
        dsimp only [score]
        by_cases he : e.val ∈ B_R ∩ T.tiers i
        · simp only [he, true_and, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
            bernBoolPMF_true_toReal]
          exact roundingEdgeProb_eq_of_mem_light hV hx0
            (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1
        · simp [he]
      simp_rw [hterm_eq]
      rw [← Finset.sum_filter]
      have hsum_eq :
          (∑ e ∈ (Finset.univ : Finset {e // e ∈ G.edgeFinset}).filter
              (fun e ↦ e.val ∈ B_R ∩ T.tiers i), roundingScale n k * x e.val) =
          roundingScale n k * edgeWeight x (B_R ∩ T.tiers i) := by
        rw [edgeWeight_eq_sum, Finset.mul_sum]
        refine Finset.sum_bij (fun (e : {e // e ∈ G.edgeFinset}) _ ↦ e.val) ?_ ?_ ?_ ?_
        · intro e he; exact (Finset.mem_filter.mp he).2
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          have heG : e ∈ G.edgeFinset :=
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1).1
          exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      calc
        μ = roundingScale n k * ((r : ℝ) / (k : ℝ)) := by
              dsimp only [μ, roundingScale]
              field_simp [hkpos.ne']
        _ ≤ roundingScale n k * edgeWeight x (B_R ∩ T.tiers i) := by
              refine mul_le_mul_of_nonneg_left ?_ ?_
              · rw [hr_real]; exact hi
              · unfold roundingScale; positivity
    have hsub_ev :
        (selectedEdges G ⁻¹' {F | IsDeficientCut T Q F R}) ∩
          (roundingOutcomePMF G k x).support ⊆
        {ω | ∑ e : {e // e ∈ G.edgeFinset}, score e (ω e) ≤ (1 - 2 / 3) * μ} := by
      intro ω hω
      rcases hω with ⟨hdef, hsup⟩
      have hunsafe := ((isDeficientCut_iff).mp hdef).2
      rw [isSafeCut_iff] at hunsafe
      push Not at hunsafe
      have hlt_i : (tierCutEdges T (selectedEdges G ω) R i).card < Q.req i := hunsafe i
      have hAsub := heavyEdges_subset_of_mem_support G k x hsup
      have hdisj : Disjoint (A_R ∩ T.tiers i) ((selectedEdges G ω) ∩ (B_R ∩ T.tiers i)) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        have hA : e ∈ heavyEdges G k x := (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).1
        have hB : e ∈ lightEdges G k x :=
          (Finset.mem_inter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h2).2).1).1
        exact (Finset.mem_sdiff.mp hB).2 hA
      have hunion_sub :
          (A_R ∩ T.tiers i) ∪ ((selectedEdges G ω) ∩ (B_R ∩ T.tiers i)) ⊆
            tierCutEdges T (selectedEdges G ω) R i := by
        intro e he
        rw [tierCutEdges_eq_cutEdges_inter]
        rcases Finset.mem_union.mp he with h1 | h2
        · rcases Finset.mem_inter.mp h1 with ⟨heAR, heT⟩
          rcases Finset.mem_inter.mp heAR with ⟨heA, hecut⟩
          exact Finset.mem_inter.mpr
            ⟨mem_cutEdges.mpr ⟨hAsub heA, (mem_cutEdges.mp hecut).2⟩, heT⟩
        · rcases Finset.mem_inter.mp h2 with ⟨heF, heBT⟩
          rcases Finset.mem_inter.mp heBT with ⟨heBR, heT⟩
          exact Finset.mem_inter.mpr
            ⟨mem_cutEdges.mpr ⟨heF, (mem_cutEdges.mp (Finset.mem_inter.mp heBR).2).2⟩, heT⟩
      have hcard_lt : ((selectedEdges G ω) ∩ (B_R ∩ T.tiers i)).card < r := by
        have hsum_le :
            (A_R ∩ T.tiers i).card + ((selectedEdges G ω) ∩ (B_R ∩ T.tiers i)).card ≤
              (tierCutEdges T (selectedEdges G ω) R i).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card hunion_sub
        omega
      have hscore_sum :
          ∑ e : {e // e ∈ G.edgeFinset}, score e (ω e) =
            (((selectedEdges G ω) ∩ (B_R ∩ T.tiers i)).card : ℝ) := by
        dsimp only [score]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        refine Finset.card_bij (fun (e : {e // e ∈ G.edgeFinset}) _ ↦ e.val) ?_ ?_ ?_
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨heBT, htrue⟩
          exact Finset.mem_inter.mpr ⟨(mem_selectedEdges_iff G ω e.property).mpr htrue, heBT⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          rcases Finset.mem_inter.mp he with ⟨heF, heBT⟩
          have heG : e ∈ G.edgeFinset := selectedEdges_subset G ω heF
          exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heBT,
            (mem_selectedEdges_iff G ω heG).mp heF⟩, rfl⟩
      rw [Set.mem_ofPred_eq, hscore_sum]
      have hcard_le_r : (((selectedEdges G ω) ∩ (B_R ∩ T.tiers i)).card : ℝ) ≤ (r : ℝ) := by
        exact_mod_cast hcard_lt.le
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
      have hr_le_mu : (r : ℝ) ≤ (1 - 2 / 3) * μ := by
        dsimp only [μ]
        have h50 : (3 : ℝ) ≤ 100 * (k : ℝ) * Real.log (n : ℝ) := by nlinarith
        nlinarith
      exact hcard_le_r.trans hr_le_mu
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun e : {e // e ∈ G.edgeFinset} ↦
        bernBoolPMF (roundingEdgeProb G k x e) (roundingEdgeProb_mem_Icc G k x e).1
          (roundingEdgeProb_mem_Icc G k x e).2)
      score hscore hmean_ge (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    have hmono := toOuterMeasure_toReal_mono (roundingOutcomePMF G k x) hsub_ev
    have hexp_le : Real.exp (-((2 / 3 : ℝ) ^ 2 * μ / 2)) ≤ (n : ℝ) ^ (-(20 * k : ℤ)) := by
      have hr1' : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
      have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
      have hklog : 0 ≤ (k : ℝ) * Real.log (n : ℝ) := mul_nonneg hkpos.le hlog0
      have harg : -((2 / 3 : ℝ) ^ 2 * μ / 2) ≤ -((20 * k : ℕ) : ℝ) * Real.log (n : ℝ) := by
        dsimp only [μ]
        push_cast
        have hstep : 20 * ((k : ℝ) * Real.log (n : ℝ)) ≤
            (200 / 9 : ℝ) * ((k : ℝ) * Real.log (n : ℝ)) * (r : ℝ) := by
          have h1 : 20 * ((k : ℝ) * Real.log (n : ℝ)) ≤
              (200 / 9 : ℝ) * ((k : ℝ) * Real.log (n : ℝ)) := by nlinarith
          have h2 : (200 / 9 : ℝ) * ((k : ℝ) * Real.log (n : ℝ)) * 1 ≤
              (200 / 9 : ℝ) * ((k : ℝ) * Real.log (n : ℝ)) * (r : ℝ) :=
            mul_le_mul_of_nonneg_left hr1' (by positivity)
          linarith
        linarith
      calc
        Real.exp (-((2 / 3 : ℝ) ^ 2 * μ / 2))
            ≤ Real.exp (-((20 * k : ℕ) : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (n : ℝ) ^ (-((20 * k : ℕ) : ℤ)) := exp_neg_mul_log_eq_zpow hV (20 * k)
        _ = (n : ℝ) ^ (-(20 * k : ℤ)) := by push_cast; rfl
    exact hmono.trans (hch.trans hexp_le)

/-- **Lemma 2.10** (`lem:deficient_big`, `main.tex`, L432-446): for any relaxed LP solution `x`
with `δ ≤ 1 / 20` (in particular any exact LP solution with `δ = 0`), `k ≥ 1`, `q₁ > 0`,
`|V| ≥ 2`, `ℓ ≥ 2k`, and nontrivial cut `R` with `u_x(δ(R)) ≥ ℓ ∏ q_i`, the probability that
`R` is deficient is at most `|V|^{-10ℓ}`. -/
theorem prob_deficient_big_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    (hq0 : 0 < Q.req ⟨0, hk⟩) {δ : ℝ} (hδ1 : δ ≤ 1 / 20)
    {x : Sym2 V → ℝ} (hx : IsRelaxedLPFeasible T Q δ x)
    (hV : 2 ≤ Fintype.card V) {ℓ : ℕ} (hℓ : 2 * k ≤ ℓ)
    {R : Finset V} (hcap : (ℓ : ℝ) * tierReqProd Q ≤ capacityCutWeight T Q x R) :
    ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal ≤
      (Fintype.card V : ℝ) ^ (-(10 * ℓ : ℤ)) := by
  classical
  rw [roundingPMF, toOuterMeasure_map_toReal, toOuterMeasure_toReal_inter_support]
  set n := Fintype.card V
  have hlog_gt : (1 : ℝ) / 2 < Real.log (n : ℝ) := half_lt_log_nat hV
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hx_box := ((isRelaxedLPFeasible_iff).mp hx).1
  have hx0 : ∀ e ∈ G.edgeFinset, 0 ≤ x e := fun e he ↦ (hx_box e he).1
  let A_R : Finset (Sym2 V) := heavyEdges G k x ∩ cutEdges G.edgeFinset R
  let B_R : Finset (Sym2 V) := lightEdges G k x ∩ cutEdges G.edgeFinset R
  by_cases hsafeA : ∃ i : Fin k, Q.req i ≤ (A_R ∩ T.tiers i).card
  · rcases hsafeA with ⟨i₀, hi₀⟩
    have hemp : (selectedEdges G ⁻¹' {F | IsDeficientCut T Q F R}) ∩
        (roundingOutcomePMF G k x).support = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hdef hsup
      have hAsub := heavyEdges_subset_of_mem_support G k x hsup
      have hsub_tier : A_R ∩ T.tiers i₀ ⊆ tierCutEdges T (selectedEdges G ω) R i₀ := by
        intro e he
        rcases Finset.mem_inter.mp he with ⟨heAR, heT⟩
        rcases Finset.mem_inter.mp heAR with ⟨heA, hecut⟩
        rw [tierCutEdges_eq_cutEdges_inter]
        exact Finset.mem_inter.mpr
          ⟨mem_cutEdges.mpr ⟨hAsub heA, (mem_cutEdges.mp hecut).2⟩, heT⟩
      exact ((isDeficientCut_iff).mp hdef).2
        ((isSafeCut_iff).mpr ⟨i₀, hi₀.trans (Finset.card_le_card hsub_tier)⟩)
    rw [hemp, toOuterMeasure_apply_toReal]
    simp only [Set.mem_empty_iff_false, ↓reduceIte, Finset.sum_const_zero]
    positivity
  · push Not at hsafeA
    have hq_pos : ∀ i : Fin k, 0 < Q.req i := fun i ↦
      lt_of_lt_of_le hq0 (Q.mono (show (⟨0, hk⟩ : Fin k) ≤ i from Nat.zero_le _))
    have hex_j : ∃ j : Fin k,
        ((ℓ : ℝ) * (Q.req j : ℝ)) / (k : ℝ) ≤ edgeWeight x (tierCutEdges T G.edgeFinset R j) := by
      by_contra hall
      push Not at hall
      have hlt : capacityCutWeight T Q x R < (ℓ : ℝ) * tierReqProd Q := by
        rw [capacityCutWeight_eq_sum]
        have hpos_Q : ∀ i : Fin k, 0 < tierReqProdExcept Q i := fun i ↦ by
          rw [tierReqProdExcept_eq_prod]
          exact Finset.prod_pos fun m _ ↦ by exact_mod_cast hq_pos m
        have hsum_lt :
            ∑ i : Fin k, tierReqProdExcept Q i * edgeWeight x (tierCutEdges T G.edgeFinset R i) <
              ∑ i : Fin k, tierReqProdExcept Q i * (((ℓ : ℝ) * (Q.req i : ℝ)) / (k : ℝ)) :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ ↦
            mul_lt_mul_of_pos_left (hall i) (hpos_Q i)
        have hsum_eq :
            ∑ i : Fin k, tierReqProdExcept Q i * (((ℓ : ℝ) * (Q.req i : ℝ)) / (k : ℝ)) =
              (ℓ : ℝ) * tierReqProd Q := by
          have hterm : ∀ i : Fin k,
              tierReqProdExcept Q i * (((ℓ : ℝ) * (Q.req i : ℝ)) / (k : ℝ)) =
                ((ℓ : ℝ) * tierReqProd Q) / (k : ℝ) := fun i ↦ by
            rw [tierReqProd_eq_mul_except Q i]
            field_simp [hkpos.ne']
          simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hkpos.ne']
        linarith
      linarith
    rcases hex_j with ⟨j, hj⟩
    have hqj1 : (1 : ℝ) ≤ (Q.req j : ℝ) := by exact_mod_cast hq_pos j
    have hpart_tier :
        edgeWeight x (tierCutEdges T G.edgeFinset R j) =
          edgeWeight x (A_R ∩ T.tiers j) + edgeWeight x (B_R ∩ T.tiers j) := by
      have hunion : tierCutEdges T G.edgeFinset R j = (A_R ∩ T.tiers j) ∪ (B_R ∩ T.tiers j) := by
        ext e
        simp only [tierCutEdges_eq_cutEdges_inter, Finset.mem_inter, Finset.mem_union, A_R, B_R,
          lightEdges, Finset.mem_sdiff]
        constructor
        · rintro ⟨hecut, heT⟩
          by_cases heA : e ∈ heavyEdges G k x
          · exact .inl ⟨⟨heA, hecut⟩, heT⟩
          · exact .inr ⟨⟨⟨cutEdges_subset _ _ hecut, heA⟩, hecut⟩, heT⟩
        · rintro (⟨⟨_, hecut⟩, heT⟩ | ⟨⟨_, hecut⟩, heT⟩) <;> exact ⟨hecut, heT⟩
      have hdisj : Disjoint (A_R ∩ T.tiers j) (B_R ∩ T.tiers j) := by
        rw [Finset.disjoint_left]
        intro e h1 h2
        exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp h2).1).1).2
          (Finset.mem_inter.mp (Finset.mem_inter.mp h1).1).1
      rw [hunion, edgeWeight_union_disjoint hdisj]
    have hA_le : edgeWeight x (A_R ∩ T.tiers j) ≤ (Q.req j : ℝ) * (1 + δ) := by
      have h1 : edgeWeight x (A_R ∩ T.tiers j) ≤ ((A_R ∩ T.tiers j).card : ℝ) * (1 + δ) :=
        edgeWeight_le_card_mul fun e he ↦
          (hx_box e (cutEdges_subset _ _ (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).2)).2
      have hcard_le : ((A_R ∩ T.tiers j).card : ℝ) ≤ (Q.req j : ℝ) := by
        exact_mod_cast (hsafeA j).le
      have h1δ : 0 ≤ 1 + δ := by
        have hboxA : ∀ e ∈ A_R ∩ T.tiers j, 0 ≤ 1 + δ := fun e he ↦ by
          have heG := cutEdges_subset _ _ (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).2
          exact (hx_box e heG).1.trans (hx_box e heG).2
        rcases (A_R ∩ T.tiers j).eq_empty_or_nonempty with hemp | ⟨e₀, he₀⟩
        · by_cases hpos : 0 ≤ 1 + δ
          · exact hpos
          · exfalso
            have hlt : 1 + δ < 0 := lt_of_not_ge hpos
            have : edgeWeight x (tierCutEdges T G.edgeFinset R j) = 0 := by
              rw [edgeWeight_eq_sum]
              refine Finset.sum_eq_zero fun e he ↦ ?_
              have heG := cutEdges_subset _ _
                (Finset.mem_inter.mp (tierCutEdges_eq_cutEdges_inter T _ R j ▸ he)).1
              linarith [(hx_box e heG).1, (hx_box e heG).2]
            have : (0 : ℝ) < ((ℓ : ℝ) * (Q.req j : ℝ)) / (k : ℝ) := by positivity
            linarith
        · exact hboxA e₀ he₀
      exact h1.trans (mul_le_mul_of_nonneg_right hcard_le h1δ)
    have hB_ge : (19 / 40 : ℝ) * (((ℓ : ℝ) * (Q.req j : ℝ)) / (k : ℝ)) ≤
        edgeWeight x (B_R ∩ T.tiers j) := by
      have h2k_le : (2 * (k : ℝ)) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
      have hratio : (1 : ℝ) ≤ (ℓ : ℝ) / (2 * (k : ℝ)) := by
        rw [one_le_div (by positivity)]
        exact h2k_le
      have h1 : (Q.req j : ℝ) * (1 + δ) ≤
          (21 / 40 : ℝ) * (((ℓ : ℝ) * (Q.req j : ℝ)) / (k : ℝ)) := by
        have h21 : 1 + δ ≤ (21 / 20 : ℝ) := by linarith
        have hstep : (1 + δ) * (Q.req j : ℝ) ≤ (21 / 20 : ℝ) * (Q.req j : ℝ) :=
          mul_le_mul_of_nonneg_right h21 (by positivity)
        have hstep2 : (21 / 20 : ℝ) * (Q.req j : ℝ) * 1 ≤
            (21 / 20 : ℝ) * (Q.req j : ℝ) * ((ℓ : ℝ) / (2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hratio (by positivity)
        have hring : (21 / 20 : ℝ) * (Q.req j : ℝ) * ((ℓ : ℝ) / (2 * (k : ℝ))) =
            (21 / 40 : ℝ) * (((ℓ : ℝ) * (Q.req j : ℝ)) / (k : ℝ)) := by ring
        linarith
      linarith
    let score : {e // e ∈ G.edgeFinset} → Bool → ℝ :=
      fun e b ↦ if e.val ∈ B_R ∩ T.tiers j ∧ b = true then 1 else 0
    have hscore : ∀ e b, b ∈ (bernBoolPMF (roundingEdgeProb G k x e)
        (roundingEdgeProb_mem_Icc G k x e).1 (roundingEdgeProb_mem_Icc G k x e).2).support →
        score e b ∈ Set.Icc (0 : ℝ) 1 := by
      intro e b _
      dsimp only [score]
      split_ifs <;> norm_num
    set μ : ℝ := (95 / 2 : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) * (Q.req j : ℝ)
    have hmean_ge : μ ≤ ∑ e : {e // e ∈ G.edgeFinset}, ∑ b : Bool,
        (bernBoolPMF (roundingEdgeProb G k x e) (roundingEdgeProb_mem_Icc G k x e).1
          (roundingEdgeProb_mem_Icc G k x e).2 b).toReal * score e b := by
      have hterm_eq : ∀ e : {e // e ∈ G.edgeFinset},
          (∑ b : Bool,
            (bernBoolPMF (roundingEdgeProb G k x e) (roundingEdgeProb_mem_Icc G k x e).1
              (roundingEdgeProb_mem_Icc G k x e).2 b).toReal * score e b) =
          if e.val ∈ B_R ∩ T.tiers j then roundingScale n k * x e.val else 0 := by
        intro e
        rw [Fintype.sum_bool]
        dsimp only [score]
        by_cases he : e.val ∈ B_R ∩ T.tiers j
        · simp only [he, true_and, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero, add_zero,
            bernBoolPMF_true_toReal]
          exact roundingEdgeProb_eq_of_mem_light hV hx0
            (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1
        · simp [he]
      simp_rw [hterm_eq]
      rw [← Finset.sum_filter]
      have hsum_eq :
          (∑ e ∈ (Finset.univ : Finset {e // e ∈ G.edgeFinset}).filter
              (fun e ↦ e.val ∈ B_R ∩ T.tiers j), roundingScale n k * x e.val) =
          roundingScale n k * edgeWeight x (B_R ∩ T.tiers j) := by
        rw [edgeWeight_eq_sum, Finset.mul_sum]
        refine Finset.sum_bij (fun (e : {e // e ∈ G.edgeFinset}) _ ↦ e.val) ?_ ?_ ?_ ?_
        · intro e he; exact (Finset.mem_filter.mp he).2
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          have heG : e ∈ G.edgeFinset :=
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp (Finset.mem_inter.mp he).1).1).1
          exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
        · intro _ _; rfl
      rw [hsum_eq]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc
        μ = (95 / 2 : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) * (Q.req j : ℝ) * 1 := by ring
        _ ≤ (95 / 2 : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) * (Q.req j : ℝ) * (k : ℝ) :=
              mul_le_mul_of_nonneg_left hk1 (by positivity)
        _ = roundingScale n k * ((19 / 40 : ℝ) * (((ℓ : ℝ) * (Q.req j : ℝ)) / (k : ℝ))) := by
              unfold roundingScale
              field_simp [hkpos.ne']
              ring
        _ ≤ roundingScale n k * edgeWeight x (B_R ∩ T.tiers j) :=
              mul_le_mul_of_nonneg_left hB_ge (by unfold roundingScale; positivity)
    have hsub_ev :
        (selectedEdges G ⁻¹' {F | IsDeficientCut T Q F R}) ∩
          (roundingOutcomePMF G k x).support ⊆
        {ω | ∑ e : {e // e ∈ G.edgeFinset}, score e (ω e) ≤ (1 - 2 / 3) * μ} := by
      intro ω hω
      rcases hω with ⟨hdef, _⟩
      have hunsafe := ((isDeficientCut_iff).mp hdef).2
      rw [isSafeCut_iff] at hunsafe
      push Not at hunsafe
      have hlt_j : (tierCutEdges T (selectedEdges G ω) R j).card < Q.req j := hunsafe j
      have hsub_tier : (selectedEdges G ω) ∩ (B_R ∩ T.tiers j) ⊆
          tierCutEdges T (selectedEdges G ω) R j := by
        intro e he
        rcases Finset.mem_inter.mp he with ⟨heF, heBT⟩
        rcases Finset.mem_inter.mp heBT with ⟨heBR, heT⟩
        rw [tierCutEdges_eq_cutEdges_inter]
        exact Finset.mem_inter.mpr
          ⟨mem_cutEdges.mpr ⟨heF, (mem_cutEdges.mp (Finset.mem_inter.mp heBR).2).2⟩, heT⟩
      have hscore_sum :
          ∑ e : {e // e ∈ G.edgeFinset}, score e (ω e) =
            (((selectedEdges G ω) ∩ (B_R ∩ T.tiers j)).card : ℝ) := by
        dsimp only [score]
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        congr 1
        refine Finset.card_bij (fun (e : {e // e ∈ G.edgeFinset}) _ ↦ e.val) ?_ ?_ ?_
        · intro e he
          rcases (Finset.mem_filter.mp he).2 with ⟨heBT, htrue⟩
          exact Finset.mem_inter.mpr ⟨(mem_selectedEdges_iff G ω e.property).mpr htrue, heBT⟩
        · intro a _ b _ h; exact Subtype.ext h
        · intro e he
          rcases Finset.mem_inter.mp he with ⟨heF, heBT⟩
          have heG : e ∈ G.edgeFinset := selectedEdges_subset G ω heF
          exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heBT,
            (mem_selectedEdges_iff G ω heG).mp heF⟩, rfl⟩
      rw [Set.mem_ofPred_eq, hscore_sum]
      have hcard_le_q : (((selectedEdges G ω) ∩ (B_R ∩ T.tiers j)).card : ℝ) ≤ (Q.req j : ℝ) := by
        exact_mod_cast (Finset.card_le_card hsub_tier).trans hlt_j.le
      have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast (show 2 ≤ ℓ by omega)
      have hq_le_mu : (Q.req j : ℝ) ≤ (1 - 2 / 3) * μ := by
        dsimp only [μ]
        have hstep : (1 : ℝ) ≤ (95 / 6 : ℝ) * (ℓ : ℝ) * Real.log (n : ℝ) := by nlinarith
        have hmul := mul_le_mul_of_nonneg_right hstep (show (0 : ℝ) ≤ (Q.req j : ℝ) by positivity)
        linarith
      exact hcard_le_q.trans hq_le_mu
    have hch := Cslib.Probability.PMF.pi_sum_le_one_sub_mul
      (fun e : {e // e ∈ G.edgeFinset} ↦
        bernBoolPMF (roundingEdgeProb G k x e) (roundingEdgeProb_mem_Icc G k x e).1
          (roundingEdgeProb_mem_Icc G k x e).2)
      score hscore hmean_ge (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    have hmono := toOuterMeasure_toReal_mono (roundingOutcomePMF G k x) hsub_ev
    have hexp_le : Real.exp (-((2 / 3 : ℝ) ^ 2 * μ / 2)) ≤ (n : ℝ) ^ (-(10 * ℓ : ℤ)) := by
      have hlog0 : 0 ≤ Real.log (n : ℝ) := by linarith
      have harg : -((2 / 3 : ℝ) ^ 2 * μ / 2) ≤ -((10 * ℓ : ℕ) : ℝ) * Real.log (n : ℝ) := by
        dsimp only [μ]
        push_cast
        have hℓlog : 0 ≤ (ℓ : ℝ) * Real.log (n : ℝ) := mul_nonneg hℓ_pos.le hlog0
        have h1 : 10 * ((ℓ : ℝ) * Real.log (n : ℝ)) ≤
            (95 / 9 : ℝ) * ((ℓ : ℝ) * Real.log (n : ℝ)) := by nlinarith
        have h2 : (95 / 9 : ℝ) * ((ℓ : ℝ) * Real.log (n : ℝ)) * 1 ≤
            (95 / 9 : ℝ) * ((ℓ : ℝ) * Real.log (n : ℝ)) * (Q.req j : ℝ) :=
          mul_le_mul_of_nonneg_left hqj1 (by positivity)
        linarith
      calc
        Real.exp (-((2 / 3 : ℝ) ^ 2 * μ / 2))
            ≤ Real.exp (-((10 * ℓ : ℕ) : ℝ) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr harg
        _ = (n : ℝ) ^ (-((10 * ℓ : ℕ) : ℤ)) := exp_neg_mul_log_eq_zpow hV (10 * ℓ)
        _ = (n : ℝ) ^ (-(10 * ℓ : ℤ)) := by push_cast; rfl
    exact hmono.trans (hch.trans hexp_le)

/-- **Lemma 2.11** (`lem:high_prob`, `main.tex`, L448-474): for any relaxed LP solution `x`
with `δ ≤ 1 / 20`, `k ≥ 1`, `q₁ > 0`, and `|V| ≥ 2`, the probability that Algorithm 2 outputs
an infeasible edge set is at most `2 · |V|^{-4}` (hence at most `1 / 8`). -/
theorem prob_infeasible_le {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    (hq0 : 0 < Q.req ⟨0, hk⟩) {δ : ℝ} (hδ1 : δ ≤ 1 / 20)
    {x : Sym2 V → ℝ} (hx : IsRelaxedLPFeasible T Q δ x)
    (hV : 2 ≤ Fintype.card V) :
    ((roundingPMF G k x).toOuterMeasure {F | ¬ IsTierFGC T Q F}).toReal ≤
      2 * (Fintype.card V : ℝ) ^ (-4 : ℤ) := by
  classical
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV
  have hqprod_pos : 0 < tierReqProd Q := tierReqProd_pos_of_req_zero_pos Q hk hq0
  have hx0 : ∀ e ∈ G.edgeFinset, 0 ≤ x e := fun e he ↦ (((isRelaxedLPFeasible_iff).mp hx).1 e he).1
  set ux := capacityWeight T Q x
  have hux_nonneg : ∀ e ∈ G.edgeFinset, 0 ≤ ux e := fun e he ↦ capacityWeight_nonneg T Q (hx0 e he)
  have hmin_cut : ∀ R : Finset V, IsNonTrivialCut R →
      tierReqProd Q ≤ edgeWeight ux (cutEdges G.edgeFinset R) := by
    intro R hR
    have hsat := (satisfiesCutConstraint_iff).mp
      (((isRelaxedLPFeasible_iff).mp hx).2 R hR ∅ (Finset.empty_subset _))
    rw [cutConstraintLHS_empty, cutConstraintRHS_empty, ← capacityCutWeight_eq_sum,
      capacityCutWeight_eq] at hsat
    exact hsat
  -- Union bound over all nontrivial cuts.
  have hsub_union :
      (selectedEdges G ⁻¹' {F | ¬ IsTierFGC T Q F}) ⊆
        ⋃ R ∈ nonTrivialCuts V, selectedEdges G ⁻¹' {F | IsDeficientCut T Q F R} := by
    intro ω hω
    rw [Set.mem_preimage, Set.mem_ofPred_eq, isTierFGC_iff] at hω
    push Not at hω
    rcases hω (selectedEdges_subset G ω) with ⟨R, hR, hunsafe⟩
    exact Set.mem_iUnion₂.mpr ⟨R, mem_nonTrivialCuts.mpr hR, (isDeficientCut_iff).mpr ⟨hR, hunsafe⟩⟩
  have hunion_le :
      ((roundingPMF G k x).toOuterMeasure {F | ¬ IsTierFGC T Q F}).toReal ≤
        ∑ R ∈ nonTrivialCuts V,
          ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal := by
    rw [roundingPMF, toOuterMeasure_map_toReal]
    calc
      ((roundingOutcomePMF G k x).toOuterMeasure
          (selectedEdges G ⁻¹' {F | ¬ IsTierFGC T Q F})).toReal
          ≤ ((roundingOutcomePMF G k x).toOuterMeasure
              (⋃ R ∈ nonTrivialCuts V,
                selectedEdges G ⁻¹' {F | IsDeficientCut T Q F R})).toReal :=
            toOuterMeasure_toReal_mono _ hsub_union
      _ ≤ ∑ R ∈ nonTrivialCuts V,
            ((roundingOutcomePMF G k x).toOuterMeasure
              (selectedEdges G ⁻¹' {F | IsDeficientCut T Q F R})).toReal :=
            toOuterMeasure_biUnion_toReal_le _ _ _
      _ = ∑ R ∈ nonTrivialCuts V,
            ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal := by
            refine Finset.sum_congr rfl fun R _ ↦ (toOuterMeasure_map_toReal _ _ _).symm
  -- Partition nontrivial cuts into `C_small` and finite buckets `C_bucket ℓ` for `2k ≤ ℓ < L`.
  set L : ℕ := 2 * k + Nat.ceil (edgeWeight ux G.edgeFinset / tierReqProd Q) + 1
  let C_small : Finset (Finset V) :=
    (nonTrivialCuts V).filter fun R ↦ capacityCutWeight T Q x R < (2 * k : ℝ) * tierReqProd Q
  let C_bucket (ℓ : ℕ) : Finset (Finset V) :=
    (nonTrivialCuts V).filter fun R ↦
      (ℓ : ℝ) * tierReqProd Q ≤ capacityCutWeight T Q x R ∧
        capacityCutWeight T Q x R < ((ℓ + 1 : ℕ) : ℝ) * tierReqProd Q
  have hcover : nonTrivialCuts V ⊆ C_small ∪ (Finset.Ico (2 * k) L).biUnion C_bucket := by
    intro R hR
    by_cases hsm : capacityCutWeight T Q x R < (2 * k : ℝ) * tierReqProd Q
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hR, hsm⟩)
    · push Not at hsm
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
      let ℓ : ℕ := Nat.floor (capacityCutWeight T Q x R / tierReqProd Q)
      have hdiv_nonneg : 0 ≤ capacityCutWeight T Q x R / tierReqProd Q :=
        div_nonneg (capacityCutWeight_nonneg T Q hx0 R) hqprod_pos.le
      have hdiv_ge : ((2 * k : ℕ) : ℝ) ≤ capacityCutWeight T Q x R / tierReqProd Q := by
        rw [le_div_iff₀ hqprod_pos]
        simpa [Nat.cast_mul] using hsm
      have hℓ_ge : 2 * k ≤ ℓ := Nat.le_floor hdiv_ge
      have hcap_le_tot : capacityCutWeight T Q x R ≤ edgeWeight ux G.edgeFinset := by
        rw [capacityCutWeight_eq]
        exact edgeWeight_mono (cutEdges_subset _ _) hux_nonneg
      have hℓ_lt : ℓ < L := by
        have h1 : (ℓ : ℝ) ≤ capacityCutWeight T Q x R / tierReqProd Q :=
          Nat.floor_le hdiv_nonneg
        have h2 : capacityCutWeight T Q x R / tierReqProd Q ≤
            edgeWeight ux G.edgeFinset / tierReqProd Q :=
          div_le_div_of_nonneg_right hcap_le_tot hqprod_pos.le
        have h3 : edgeWeight ux G.edgeFinset / tierReqProd Q ≤
            (Nat.ceil (edgeWeight ux G.edgeFinset / tierReqProd Q) : ℝ) := Nat.le_ceil _
        have h4 : (ℓ : ℝ) < (L : ℝ) := by
          dsimp only [L]
          push_cast
          linarith
        exact_mod_cast h4
      refine ⟨ℓ, Finset.mem_Ico.mpr ⟨hℓ_ge, hℓ_lt⟩, Finset.mem_filter.mpr ⟨hR, ?_, ?_⟩⟩
      · exact (le_div_iff₀ hqprod_pos).mp (Nat.floor_le hdiv_nonneg)
      · have hlt := Nat.lt_floor_add_one (capacityCutWeight T Q x R / tierReqProd Q)
        have hmul := (div_lt_iff₀ hqprod_pos).mp hlt
        simpa [Nat.cast_add, Nat.cast_one] using hmul
  have hsum_split :
      ∑ R ∈ nonTrivialCuts V,
          ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal ≤
        (∑ R ∈ C_small,
          ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal) +
        ∑ ℓ ∈ Finset.Ico (2 * k) L, ∑ R ∈ C_bucket ℓ,
          ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal := by
    let f : Finset V → ℝ := fun R ↦
      ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal
    have hf : ∀ R, 0 ≤ f R := fun _ ↦ ENNReal.toReal_nonneg
    have hsum_union_le : ∀ A B : Finset (Finset V),
        ∑ R ∈ A ∪ B, f R ≤ (∑ R ∈ A, f R) + ∑ R ∈ B, f R := fun A B ↦ by
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
      have hnn : 0 ≤ ∑ R ∈ A ∩ B, f R := Finset.sum_nonneg fun R _ ↦ hf R
      linarith
    have hsum_biUnion_le : ∀ (s : Finset ℕ) (g : ℕ → Finset (Finset V)),
        ∑ R ∈ s.biUnion g, f R ≤ ∑ i ∈ s, ∑ R ∈ g i, f R := fun s g ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact (hsum_union_le (g a) (s.biUnion g)).trans (add_le_add le_rfl ih)
    calc
      ∑ R ∈ nonTrivialCuts V, f R
          ≤ ∑ R ∈ C_small ∪ (Finset.Ico (2 * k) L).biUnion C_bucket, f R :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover fun R _ _ ↦ hf R
      _ ≤ (∑ R ∈ C_small, f R) + ∑ R ∈ (Finset.Ico (2 * k) L).biUnion C_bucket, f R :=
            hsum_union_le _ _
      _ ≤ (∑ R ∈ C_small, f R) + ∑ ℓ ∈ Finset.Ico (2 * k) L, ∑ R ∈ C_bucket ℓ, f R :=
            add_le_add le_rfl (hsum_biUnion_le _ _)
  -- Bound the small-cut sum by `n ^ (-16k) ≤ (1/2) * n ^ (-4)`.
  have hsmall_le :
      ∑ R ∈ C_small, ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℤ) := by
    have hcard : C_small.card ≤ n ^ (4 * k) := by
      have hsub : C_small ⊆ approxMinCuts G ux ((((4 * k : ℕ) : ℝ) / 2) * tierReqProd Q) := by
        intro R hR
        rcases Finset.mem_filter.mp hR with ⟨hnt, hlt⟩
        rw [mem_approxMinCuts]
        refine ⟨mem_nonTrivialCuts.mp hnt, ?_⟩
        rw [← capacityCutWeight_eq]
        have hEq : (((4 * k : ℕ) : ℝ) / 2) * tierReqProd Q = (2 * k : ℝ) * tierReqProd Q := by
          push_cast; ring
        linarith
      exact (Finset.card_le_card hsub).trans
        (card_approxMinCuts_halfInt_le G hux_nonneg hqprod_pos hmin_cut (by omega))
    have hsum1 :
        ∑ R ∈ C_small, ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal ≤
          (C_small.card : ℝ) * (n : ℝ) ^ (-(20 * k : ℤ)) := by
      calc
        _ ≤ ∑ _R ∈ C_small, (n : ℝ) ^ (-(20 * k : ℤ)) :=
              Finset.sum_le_sum fun R hR ↦
                prob_deficient_le hk T Q hx hV (mem_nonTrivialCuts.mp (Finset.mem_filter.mp hR).1)
        _ = (C_small.card : ℝ) * (n : ℝ) ^ (-(20 * k : ℤ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_le : ((n ^ (4 * k) : ℕ) : ℝ) * (n : ℝ) ^ (-(20 * k : ℤ)) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℤ) := by
      rw [Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ hnpos.ne']
      have hexp : ((4 * k : ℕ) : ℤ) + -(20 * k : ℤ) ≤ (-5 : ℤ) := by omega
      have h1 : (n : ℝ) ^ (((4 * k : ℕ) : ℤ) + -(20 * k : ℤ)) ≤ (n : ℝ) ^ (-5 : ℤ) :=
        zpow_le_zpow_right₀ (by linarith) hexp
      have h2 : (n : ℝ) ^ (-5 : ℤ) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℤ) := by
        rw [show (-5 : ℤ) = (-1 : ℤ) + (-4 : ℤ) by norm_num, zpow_add₀ hnpos.ne', zpow_neg_one]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) hn2
      exact h1.trans h2
    calc
      _ ≤ (C_small.card : ℝ) * (n : ℝ) ^ (-(20 * k : ℤ)) := hsum1
      _ ≤ ((n ^ (4 * k) : ℕ) : ℝ) * (n : ℝ) ^ (-(20 * k : ℤ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℤ) := hpow_le
  -- Bound each large bucket `ℓ ≥ 2k` by `n ^ (-2ℓ)`.
  have hbucket_le : ∀ ℓ ∈ Finset.Ico (2 * k) L,
      ∑ R ∈ C_bucket ℓ, ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal ≤
        (n : ℝ) ^ (-(2 * ℓ : ℤ)) := by
    intro ℓ hℓmem
    have hℓ_ge : 2 * k ≤ ℓ := (Finset.mem_Ico.mp hℓmem).1
    have hcard : (C_bucket ℓ).card ≤ n ^ (2 * ℓ + 2) := by
      have hsub : C_bucket ℓ ⊆
          approxMinCuts G ux ((((2 * ℓ + 2 : ℕ) : ℝ) / 2) * tierReqProd Q) := by
        intro R hR
        rcases Finset.mem_filter.mp hR with ⟨hnt, _, hlt⟩
        rw [mem_approxMinCuts]
        refine ⟨mem_nonTrivialCuts.mp hnt, ?_⟩
        rw [← capacityCutWeight_eq]
        have hEq : (((2 * ℓ + 2 : ℕ) : ℝ) / 2) * tierReqProd Q =
            ((ℓ + 1 : ℕ) : ℝ) * tierReqProd Q := by push_cast; ring
        linarith
      exact (Finset.card_le_card hsub).trans
        (card_approxMinCuts_halfInt_le G hux_nonneg hqprod_pos hmin_cut (by omega))
    have hsum1 :
        ∑ R ∈ C_bucket ℓ, ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal ≤
          ((C_bucket ℓ).card : ℝ) * (n : ℝ) ^ (-(10 * ℓ : ℤ)) := by
      calc
        _ ≤ ∑ _R ∈ C_bucket ℓ, (n : ℝ) ^ (-(10 * ℓ : ℤ)) :=
              Finset.sum_le_sum fun R hR ↦
                prob_deficient_big_le hk T Q hq0 hδ1 hx hV hℓ_ge (Finset.mem_filter.mp hR).2.1
        _ = ((C_bucket ℓ).card : ℝ) * (n : ℝ) ^ (-(10 * ℓ : ℤ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
    have hpow_le : ((n ^ (2 * ℓ + 2) : ℕ) : ℝ) * (n : ℝ) ^ (-(10 * ℓ : ℤ)) ≤
        (n : ℝ) ^ (-(2 * ℓ : ℤ)) := by
      rw [Nat.cast_pow, ← zpow_natCast, ← zpow_add₀ hnpos.ne']
      refine zpow_le_zpow_right₀ (by linarith) ?_
      omega
    calc
      _ ≤ ((C_bucket ℓ).card : ℝ) * (n : ℝ) ^ (-(10 * ℓ : ℤ)) := hsum1
      _ ≤ ((n ^ (2 * ℓ + 2) : ℕ) : ℝ) * (n : ℝ) ^ (-(10 * ℓ : ℤ)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
      _ ≤ (n : ℝ) ^ (-(2 * ℓ : ℤ)) := hpow_le
  -- Bound the geometric sum `∑_{ℓ ∈ [2k, L)} n ^ (-2ℓ) ≤ (4/3) * n ^ (-4)`.
  have hgeom_le :
      ∑ ℓ ∈ Finset.Ico (2 * k) L, (n : ℝ) ^ (-(2 * ℓ : ℤ)) ≤ (3 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℤ) := by
    let r : ℝ := (n : ℝ) ^ (-2 : ℤ)
    have hr_nonneg : 0 ≤ r := by positivity
    have hr_le : r ≤ 1 / 4 := by
      dsimp only [r]
      rw [zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    have hshift :
        ∑ ℓ ∈ Finset.Ico (2 * k) L, (n : ℝ) ^ (-(2 * ℓ : ℤ)) =
          (n : ℝ) ^ (-(4 * k : ℤ)) * ∑ j ∈ Finset.range (L - 2 * k), r ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ℓ _ ↦ ℓ - 2 * k) ?_ ?_ ?_ ?_
      · intro ℓ hℓ
        rcases Finset.mem_Ico.mp hℓ with ⟨h1, h2⟩
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb h
        have ha1 := (Finset.mem_Ico.mp ha).1
        have hb1 := (Finset.mem_Ico.mp hb).1
        omega
      · intro j hj
        have hj' := Finset.mem_range.mp hj
        have h2kL : 2 * k ≤ L := by dsimp only [L]; omega
        refine ⟨2 * k + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro ℓ hℓ
        have h1 := (Finset.mem_Ico.mp hℓ).1
        dsimp only [r]
        rw [← zpow_natCast ((n : ℝ) ^ (-2 : ℤ)), ← zpow_mul, ← zpow_add₀ hnpos.ne']
        congr 1
        omega
    rw [hshift]
    have hsum_geom : ∀ m : ℕ, ∑ j ∈ Finset.range m, r ^ j ≤ 1 / (1 - r) := by
      intro m
      have h1r : 0 < 1 - r := by linarith
      induction m with
      | zero => simp only [Finset.range_zero, Finset.sum_empty]; exact div_nonneg zero_le_one h1r.le
      | succ m ih =>
        rw [Finset.sum_range_succ']
        have hmul : ∑ x ∈ Finset.range m, r ^ (x + 1) = r * ∑ x ∈ Finset.range m, r ^ x := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ']
        rw [hmul, pow_zero]
        have hstep : r * ∑ x ∈ Finset.range m, r ^ x ≤ r * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left ih hr_nonneg
        have hEq : r * (1 / (1 - r)) + 1 = 1 / (1 - r) := by
          field_simp [h1r.ne']
          ring
        linarith
    have h1r_le : 1 / (1 - r) ≤ 3 / 2 := by
      have h1r : 0 < 1 - r := by linarith
      rw [div_le_div_iff₀ h1r (by norm_num : (0 : ℝ) < 2)]
      linarith
    have h4k_le : (n : ℝ) ^ (-(4 * k : ℤ)) ≤ (n : ℝ) ^ (-4 : ℤ) :=
      zpow_le_zpow_right₀ (by linarith) (by omega)
    calc
      (n : ℝ) ^ (-(4 * k : ℤ)) * ∑ j ∈ Finset.range (L - 2 * k), r ^ j
          ≤ (n : ℝ) ^ (-(4 * k : ℤ)) * (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left ((hsum_geom (L - 2 * k)).trans h1r_le) (by positivity)
      _ ≤ (n : ℝ) ^ (-4 : ℤ) * (3 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h4k_le (by norm_num)
      _ = (3 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℤ) := by ring
  have hlarge_le :
      ∑ ℓ ∈ Finset.Ico (2 * k) L, ∑ R ∈ C_bucket ℓ,
          ((roundingPMF G k x).toOuterMeasure {F | IsDeficientCut T Q F R}).toReal ≤
        (3 / 2 : ℝ) * (n : ℝ) ^ (-4 : ℤ) :=
    (Finset.sum_le_sum hbucket_le).trans hgeom_le
  linarith [hunion_le, hsum_split, hsmall_le, hlarge_le]

/-- **Lemma 2.12** (`lem:rounding`, `main.tex`, L476-484): for any relaxed LP solution `x`
with `δ ≤ 1 / 20`, `k ≥ 1`, `q₁ > 0`, `|V| ≥ 2`, and non-negative costs `c ≥ 0`, Algorithm 2
outputs an edge set `F` that is simultaneously `(𝒯, 𝒬)`-FGC and satisfies
`c(F) ≤ (200 k^2 log |V|) · ∑_{e ∈ E} c_e x_e` with probability at least `1 / 3` (in fact
at least `3 / 8`). -/
theorem roundingPMF_spec {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    (hq0 : 0 < Q.req ⟨0, hk⟩) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e)
    {δ : ℝ} (hδ1 : δ ≤ 1 / 20) {x : Sym2 V → ℝ} (hx : IsRelaxedLPFeasible T Q δ x)
    (hV : 2 ≤ Fintype.card V) :
    (1 / 3 : ℝ) ≤
      ((roundingPMF G k x).toOuterMeasure
        {F | IsTierFGC T Q F ∧
          edgeSetCost c F ≤ (2 * roundingScale (Fintype.card V) k) * lpCost G c x}).toReal := by
  classical
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV
  have hx0 : ∀ e ∈ G.edgeFinset, 0 ≤ x e := fun e he ↦ (((isRelaxedLPFeasible_iff).mp hx).1 e he).1
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans (by norm_num) (half_lt_log_nat hV)
  have hscale_pos : 0 < roundingScale n k := by
    unfold roundingScale
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  set B : ℝ := (2 * roundingScale n k) * lpCost G c x
  -- Step 1: Infeasibility probability ≤ 1 / 8.
  have hinf_le : ((roundingPMF G k x).toOuterMeasure {F | ¬ IsTierFGC T Q F}).toReal ≤ 1 / 8 := by
    have h1 := prob_infeasible_le hk T Q hq0 hδ1 hx hV
    have h2 : (n : ℝ) ^ (-4 : ℤ) ≤ 1 / 16 := by
      rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) by rfl, zpow_natCast, inv_eq_one_div]
      refine one_div_le_one_div_of_le (by norm_num) ?_
      have : (2 : ℝ) ^ 4 ≤ (n : ℝ) ^ 4 := pow_le_pow_left₀ (by norm_num) hn2 4
      linarith [show (2 : ℝ) ^ 4 = 16 by norm_num]
    linarith
  -- Step 2: Cost exceedance probability ≤ 1 / 2 via Markov's inequality.
  have hcost_le :
      ((roundingPMF G k x).toOuterMeasure {F | B < edgeSetCost c F}).toReal ≤ 1 / 2 := by
    rw [roundingPMF, toOuterMeasure_map_toReal, toOuterMeasure_toReal_inter_support]
    have hcost_eq_sum : ∀ ω : {e // e ∈ G.edgeFinset} → Bool,
        edgeSetCost c (selectedEdges G ω) =
          ∑ e : {e // e ∈ G.edgeFinset}, if ω e = true then c e.val else 0 := by
      intro ω
      rw [edgeSetCost_eq_sum, ← Finset.sum_filter]
      refine (Finset.sum_bij (fun (e : {e // e ∈ G.edgeFinset}) _ ↦ e.val) ?_ ?_ ?_ ?_).symm
      · intro e he
        exact (mem_selectedEdges_iff G ω e.property).mpr (Finset.mem_filter.mp he).2
      · intro a _ b _ h; exact Subtype.ext h
      · intro e he
        have heG := selectedEdges_subset G ω he
        exact ⟨⟨e, heG⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (mem_selectedEdges_iff G ω heG).mp he⟩, rfl⟩
      · intro _ _; rfl
    have hexp_le :
        ∑ ω : {e // e ∈ G.edgeFinset} → Bool,
            (roundingOutcomePMF G k x ω).toReal * edgeSetCost c (selectedEdges G ω) ≤
          roundingScale n k * lpCost G c x := by
      simp_rw [hcost_eq_sum]
      have hlin := Cslib.Probability.PMF.sum_pi_mul_sum
        (fun e : {e // e ∈ G.edgeFinset} ↦
          bernBoolPMF (roundingEdgeProb G k x e) (roundingEdgeProb_mem_Icc G k x e).1
            (roundingEdgeProb_mem_Icc G k x e).2)
        (fun e b ↦ if b = true then c e.val else 0)
      change ∑ ω, (roundingOutcomePMF G k x ω).toReal * _ ≤ _
      rw [roundingOutcomePMF, hlin]
      have hterm : ∀ e : {e // e ∈ G.edgeFinset},
          (∑ b : Bool,
            (bernBoolPMF (roundingEdgeProb G k x e) (roundingEdgeProb_mem_Icc G k x e).1
              (roundingEdgeProb_mem_Icc G k x e).2 b).toReal *
              (if b = true then c e.val else 0)) =
            roundingEdgeProb G k x e * c e.val := fun e ↦ by
        rw [Fintype.sum_bool]
        simp [bernBoolPMF_true_toReal]
      simp_rw [hterm]
      calc
        ∑ e : {e // e ∈ G.edgeFinset}, roundingEdgeProb G k x e * c e.val
            ≤ ∑ e : {e // e ∈ G.edgeFinset}, (roundingScale n k * x e.val) * c e.val :=
              Finset.sum_le_sum fun e _ ↦
                mul_le_mul_of_nonneg_right (roundingEdgeProb_le_scale_mul hV hx0 e)
                  (hc e.val e.property)
        _ = roundingScale n k * ∑ e : {e // e ∈ G.edgeFinset}, c e.val * x e.val := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ ↦ by ring
        _ = roundingScale n k * lpCost G c x := by
              rw [lpCost_eq_sum]
              congr 1
              exact Finset.sum_attach G.edgeFinset (fun e ↦ c e * x e)
    have hlp_nonneg : 0 ≤ lpCost G c x := by
      rw [lpCost_eq_sum]
      exact Finset.sum_nonneg fun e he ↦ mul_nonneg (hc e he) (hx0 e he)
    rcases eq_or_lt_of_le hlp_nonneg with hlp0 | hlp_pos
    · have hemp : (selectedEdges G ⁻¹' {F | B < edgeSetCost c F}) ∩
          (roundingOutcomePMF G k x).support = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro hgt hsup
        have hcost0 : edgeSetCost c (selectedEdges G ω) = 0 := by
          rw [hcost_eq_sum]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          by_cases hce : c e.val = 0
          · simp [hce]
          · have hcpos : 0 < c e.val := lt_of_le_of_ne (hc e.val e.property) (Ne.symm hce)
            have hterm0 : c e.val * x e.val = 0 := by
              have hsum0 : ∑ e' ∈ G.edgeFinset, c e' * x e' = 0 := by
                rw [← lpCost_eq_sum, ← hlp0]
              exact (Finset.sum_eq_zero_iff_of_nonneg
                (fun e' he' ↦ mul_nonneg (hc e' he') (hx0 e' he'))).mp hsum0 e.val e.property
            have hxe0 : x e.val = 0 := (mul_eq_zero.mp hterm0).resolve_left hcpos.ne'
            have hprob0 : roundingEdgeProb G k x e = 0 := by
              unfold roundingEdgeProb
              rw [hxe0, mul_zero, max_self, min_eq_right zero_le_one]
            have hfalse : ω e = false := by
              have hsupe := (Cslib.Probability.PMF.mem_support_pi_iff _ ω).mp hsup e
              cases hval : ω e
              · rfl
              · exfalso
                rw [PMF.mem_support_iff, hval] at hsupe
                exact hsupe (by simp [bernBoolPMF, hprob0])
            simp [hfalse]
        have hB0 : B = 0 := by dsimp only [B]; rw [← hlp0, mul_zero]
        linarith
      rw [hemp, toOuterMeasure_apply_toReal]
      simp only [Set.mem_empty_iff_false, ↓reduceIte, Finset.sum_const_zero]
      norm_num
    · have hBpos : 0 < B := by dsimp only [B]; positivity
      have hmarkov :
          B * ((roundingOutcomePMF G k x).toOuterMeasure
              ((selectedEdges G ⁻¹' {F | B < edgeSetCost c F}) ∩
                (roundingOutcomePMF G k x).support)).toReal ≤
            ∑ ω : {e // e ∈ G.edgeFinset} → Bool,
              (roundingOutcomePMF G k x ω).toReal * edgeSetCost c (selectedEdges G ω) := by
        rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
        refine Finset.sum_le_sum fun ω _ ↦ ?_
        by_cases hω : ω ∈ (selectedEdges G ⁻¹' {F | B < edgeSetCost c F}) ∩
            (roundingOutcomePMF G k x).support
        · simp only [hω, ↓reduceIte]
          have hgt : B < edgeSetCost c (selectedEdges G ω) := hω.1
          rw [mul_comm B]
          exact mul_le_mul_of_nonneg_left hgt.le ENNReal.toReal_nonneg
        · simp only [hω, ↓reduceIte, mul_zero]
          refine mul_nonneg ENNReal.toReal_nonneg ?_
          rw [edgeSetCost_eq_sum]
          exact Finset.sum_nonneg fun e he ↦ hc e (selectedEdges_subset G ω he)
      have hcomb : B * ((roundingOutcomePMF G k x).toOuterMeasure
          ((selectedEdges G ⁻¹' {F | B < edgeSetCost c F}) ∩
            (roundingOutcomePMF G k x).support)).toReal ≤ B / 2 := by
        have hhalf : roundingScale n k * lpCost G c x = B / 2 := by dsimp only [B]; ring
        linarith [hmarkov, hexp_le]
      nlinarith
  -- Step 3: Complement + union bound gives probability ≥ 1 - (1/8 + 1/2) = 3/8 ≥ 1/3.
  let good : Set (Finset (Sym2 V)) := {F | IsTierFGC T Q F ∧ edgeSetCost c F ≤ B}
  have hcompl_sub : goodᶜ ⊆ {F | ¬ IsTierFGC T Q F} ∪ {F | B < edgeSetCost c F} := by
    intro F hF
    rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_le] at hF
    exact hF
  have hbad_le :
      ((roundingPMF G k x).toOuterMeasure goodᶜ).toReal ≤
        ((roundingPMF G k x).toOuterMeasure {F | ¬ IsTierFGC T Q F}).toReal +
        ((roundingPMF G k x).toOuterMeasure {F | B < edgeSetCost c F}).toReal := by
    have h1 := toOuterMeasure_toReal_mono (roundingPMF G k x) hcompl_sub
    have h2 : ((roundingPMF G k x).toOuterMeasure
        ({F | ¬ IsTierFGC T Q F} ∪ {F | B < edgeSetCost c F})).toReal ≤
        ((roundingPMF G k x).toOuterMeasure {F | ¬ IsTierFGC T Q F}).toReal +
        ((roundingPMF G k x).toOuterMeasure {F | B < edgeSetCost c F}).toReal :=
      ENNReal.toReal_le_add (MeasureTheory.measure_union_le _ _)
        (toOuterMeasure_ne_top _ _) (toOuterMeasure_ne_top _ _)
    exact h1.trans h2
  have hsum1 := toOuterMeasure_toReal_add_compl (roundingPMF G k x) good
  linarith

end Lemmas29To212

section Theorem11

/-- **Theorem 1.1 (Exact-LP form)** (`thm:log-approx`, `main.tex`, L116-118, L202):
given an optimal LP solution `xStar`, Algorithm 2 returns a `(𝒯, 𝒬)`-FGC edge set `F` with cost
at most `200 k^2 log |V| · edgeSetCost c F*` for every feasible `F*`, with probability `≥ 1/3`. -/
theorem log_approx_from_optimalLP {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k) (Q : TierReq k)
    (hq0 : 0 < Q.req ⟨0, hk⟩) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e)
    (hV : 2 ≤ Fintype.card V) {xStar : Sym2 V → ℝ} (hopt : IsOptimalLP T Q c xStar) :
    (1 / 3 : ℝ) ≤
      ((roundingPMF G k xStar).toOuterMeasure
        {F | IsTierFGC T Q F ∧
          ∀ Fstar : Finset (Sym2 V), IsTierFGC T Q Fstar →
            edgeSetCost c F ≤ (200 * (k : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ)) *
              edgeSetCost c Fstar}).toReal := by
  have hrel := isRelaxedLPFeasible_of_isLPFeasible (by norm_num : (0 : ℝ) ≤ 1 / 20)
    ((isOptimalLP_iff).mp hopt).1
  have hspec := roundingPMF_spec hk T Q hq0 hc le_rfl hrel hV
  refine hspec.trans (toOuterMeasure_toReal_mono _ fun F hF ↦ ⟨hF.1, fun Fstar hFstar ↦ ?_⟩)
  have hlp_le : lpCost G c xStar ≤ edgeSetCost c Fstar := by
    have hFstar_lp : IsLPFeasible T Q (edgeIndicator Fstar) :=
      (isTierFGC_iff_indicator_isLPFeasible T Q ((isTierFGC_iff).mp hFstar).1).mp hFstar
    rw [← lpCost_edgeIndicator c ((isTierFGC_iff).mp hFstar).1]
    exact ((isOptimalLP_iff).mp hopt).2 _ hFstar_lp
  have hscale_eq : 2 * roundingScale (Fintype.card V) k =
      200 * (k : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) := by
    unfold roundingScale; ring
  have hlog0 : 0 ≤ Real.log (Fintype.card V : ℝ) :=
    le_of_lt (lt_trans (by norm_num) (half_lt_log_nat hV))
  have hfac_nonneg : 0 ≤ 200 * (k : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ) := by positivity
  rw [hscale_eq] at hF
  exact hF.2.trans (mul_le_mul_of_nonneg_left hlp_le hfac_nonneg)

/-- End-to-end randomized approximation algorithm for **Theorem 1.1** (`thm:log-approx`,
`main.tex`, L116-118):
1. If `q₁ = 0`, returns `∅` deterministically.
2. Else if the zero-cost subgraph `E₀ = {e ∈ E : c_e = 0}` is already `(𝒯, 𝒬)`-FGC, returns
   `E₀` deterministically.
3. Otherwise computes `c_min = min {c_e : e ∈ E, c_e > 0}`, runs the ellipsoid LP solver
   `ellipsoidSolveLP T Q c (1/20) (c_min / (200 k^2 log |V|))`, and applies Algorithm 2
   (`roundingPMF`). -/
noncomputable def logApproxPMF {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) (c : Sym2 V → ℝ) : PMF (Finset (Sym2 V)) := by
  classical
  exact
    if Q.req ⟨0, hk⟩ = 0 then
      PMF.pure ∅
    else
      let E0 := G.edgeFinset.filter fun e ↦ c e = 0
      if IsTierFGC T Q E0 then
        PMF.pure E0
      else if hpos : (G.edgeFinset.filter fun e ↦ 0 < c e).Nonempty then
        let cMin := (G.edgeFinset.filter fun e ↦ 0 < c e).inf' hpos c
        let ε := cMin / (2 * roundingScale (Fintype.card V) k)
        let z := ellipsoidSolveLP T Q c (1 / 20) ε
        roundingPMF G k z
      else
        PMF.pure G.edgeFinset

/-- **Theorem 1.1 (End-to-end constructive form)** (`thm:log-approx`, `main.tex`, L116-118):
for every feasible `k`-tier FGC instance with `k ≥ 1`, `|V| ≥ 2`, and non-negative costs `c ≥ 0`,
`logApproxPMF` outputs a `(𝒯, 𝒬)`-FGC edge set `F` satisfying
`edgeSetCost c F ≤ (400 k^2 log |V|) · edgeSetCost c F*` for every feasible `F*`, with
probability at least `1 / 3`. -/
theorem logApproxPMF_spec {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [Fintype G.edgeSet] {k : ℕ} (hk : 0 < k) (T : TierSystem G k)
    (Q : TierReq k) {c : Sym2 V → ℝ} (hc : ∀ e ∈ G.edgeFinset, 0 ≤ c e)
    (hV : 2 ≤ Fintype.card V) (hfeas : IsTierFGC T Q G.edgeFinset) :
    (1 / 3 : ℝ) ≤
      ((logApproxPMF G hk T Q c).toOuterMeasure
        {F | IsTierFGC T Q F ∧
          ∀ Fstar : Finset (Sym2 V), IsTierFGC T Q Fstar →
            edgeSetCost c F ≤ (400 * (k : ℝ) ^ 2 * Real.log (Fintype.card V : ℝ)) *
              edgeSetCost c Fstar}).toReal := by
  classical
  set n := Fintype.card V
  have hlog_pos : 0 < Real.log (n : ℝ) := lt_trans (by norm_num) (half_lt_log_nat hV)
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hfac_nonneg : 0 ≤ 400 * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by positivity
  have hpure_one : ∀ {F₀ : Finset (Sym2 V)}, IsTierFGC T Q F₀ → edgeSetCost c F₀ = 0 →
      (1 / 3 : ℝ) ≤
        ((PMF.pure F₀).toOuterMeasure
          {F | IsTierFGC T Q F ∧
            ∀ Fstar : Finset (Sym2 V), IsTierFGC T Q Fstar →
              edgeSetCost c F ≤ (400 * (k : ℝ) ^ 2 * Real.log (n : ℝ)) *
                edgeSetCost c Fstar}).toReal := by
    intro F₀ hF₀ hcost0
    have hmem : F₀ ∈ {F | IsTierFGC T Q F ∧
        ∀ Fstar : Finset (Sym2 V), IsTierFGC T Q Fstar →
          edgeSetCost c F ≤ (400 * (k : ℝ) ^ 2 * Real.log (n : ℝ)) * edgeSetCost c Fstar} := by
      refine ⟨hF₀, fun Fstar hFstar ↦ ?_⟩
      rw [hcost0]
      have hFstar_nn : 0 ≤ edgeSetCost c Fstar := by
        rw [edgeSetCost_eq_sum]
        exact Finset.sum_nonneg fun e he ↦ hc e (((isTierFGC_iff).mp hFstar).1 he)
      exact mul_nonneg hfac_nonneg hFstar_nn
    rw [PMF.toOuterMeasure_pure_apply]
    simp only [hmem, ↓reduceIte, ENNReal.toReal_one]
    norm_num
  unfold logApproxPMF
  by_cases hq0 : Q.req ⟨0, hk⟩ = 0
  · simp only [hq0, ↓reduceIte]
    exact hpure_one (isTierFGC_of_req_zero T Q hk hq0 (Finset.empty_subset _))
      (by rw [edgeSetCost_eq_sum, Finset.sum_empty])
  · simp only [hq0, ↓reduceIte]
    have hqpos : 0 < Q.req ⟨0, hk⟩ := Nat.pos_of_ne_zero hq0
    set E0 := G.edgeFinset.filter fun e ↦ c e = 0
    by_cases hE0 : IsTierFGC T Q E0
    · simp only [hE0, ↓reduceIte]
      refine hpure_one hE0 ?_
      rw [edgeSetCost_eq_sum]
      exact Finset.sum_eq_zero fun e he ↦ (Finset.mem_filter.mp he).2
    · simp only [hE0, ↓reduceIte]
      have hpos : (G.edgeFinset.filter fun e ↦ 0 < c e).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hEq : E0 = G.edgeFinset := by
          ext e
          simp only [E0, Finset.mem_filter, and_iff_left_iff_imp]
          intro he
          by_contra hne
          have hgt : 0 < c e := lt_of_le_of_ne (hc e he) (Ne.symm hne)
          have hmem : e ∈ G.edgeFinset.filter fun e ↦ 0 < c e := Finset.mem_filter.mpr ⟨he, hgt⟩
          rw [hemp] at hmem
          simp at hmem
        exact hE0 (hEq ▸ hfeas)
      simp only [hpos, ↓reduceDIte]
      set posEdges := G.edgeFinset.filter fun e ↦ 0 < c e
      set cMin := posEdges.inf' hpos c
      have hcMin_pos : 0 < cMin := by
        obtain ⟨e₀, he₀_mem, he₀_eq⟩ := Finset.exists_mem_eq_inf' hpos c
        dsimp only [cMin]
        rw [he₀_eq]
        exact (Finset.mem_filter.mp he₀_mem).2
      have hcost_ge_cMin : ∀ F : Finset (Sym2 V), IsTierFGC T Q F → cMin ≤ edgeSetCost c F := by
        intro F hF
        have hex_pos : ∃ e ∈ F, 0 < c e := by
          by_contra hall
          push Not at hall
          have hsubE0 : F ⊆ E0 := fun e he ↦
            Finset.mem_filter.mpr ⟨((isTierFGC_iff).mp hF).1 he,
              le_antisymm (hall e he) (hc e (((isTierFGC_iff).mp hF).1 he))⟩
          exact hE0 (hF.mono hsubE0 (Finset.filter_subset _ _))
        rcases hex_pos with ⟨e₀, he₀F, he₀_pos⟩
        have he₀_mem : e₀ ∈ posEdges :=
          Finset.mem_filter.mpr ⟨((isTierFGC_iff).mp hF).1 he₀F, he₀_pos⟩
        calc
          cMin ≤ c e₀ := Finset.inf'_le c he₀_mem
          _ ≤ edgeSetCost c F := by
            rw [edgeSetCost_eq_sum]
            exact Finset.single_le_sum (fun e he ↦ hc e (((isTierFGC_iff).mp hF).1 he)) he₀F
      have hscale_pos : 0 < roundingScale n k := by unfold roundingScale; positivity
      set ε := cMin / (2 * roundingScale n k)
      have hε_pos : 0 < ε := div_pos hcMin_pos (by positivity)
      -- Exact LP optimum `xStar` satisfies `ε ≤ lpCost G c xStar`.
      have h1_feas : IsLPFeasible T Q (edgeIndicator G.edgeFinset) :=
        (isTierFGC_iff_indicator_isLPFeasible T Q Subset.rfl).mp hfeas
      obtain ⟨xStar, hxStar⟩ := exists_isOptimalLP T Q c ⟨edgeIndicator G.edgeFinset, h1_feas⟩
      have hε_le_opt : ε ≤ lpCost G c xStar := by
        have hrelStar := isRelaxedLPFeasible_of_isLPFeasible (by norm_num : (0 : ℝ) ≤ 1 / 20)
          ((isOptimalLP_iff).mp hxStar).1
        have hprob := roundingPMF_spec hk T Q hqpos hc le_rfl hrelStar hV
        have hprob_pos : 0 < ((roundingPMF G k xStar).toOuterMeasure
            {F | IsTierFGC T Q F ∧
              edgeSetCost c F ≤ (2 * roundingScale n k) * lpCost G c xStar}).toReal :=
          lt_of_lt_of_le (by norm_num) hprob
        obtain ⟨F₀, hF₀_mem, _⟩ := (toOuterMeasure_toReal_pos_iff _ _).mp hprob_pos
        have hcMin_le := hcost_ge_cMin F₀ hF₀_mem.1
        have hcomb : cMin ≤ (2 * roundingScale n k) * lpCost G c xStar := hcMin_le.trans hF₀_mem.2
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      -- Solve LP via ellipsoid method and round.
      set z := ellipsoidSolveLP T Q c (1 / 20) ε
      have hz := ellipsoidSolveLP_spec hk T Q hqpos hc hfeas (by norm_num : (0 : ℝ) < 1 / 20)
        (by norm_num : (1 / 20 : ℝ) ≤ 1) hε_pos
      have hz_cost : lpCost G c z ≤ 2 * lpCost G c xStar := by
        have h1 := hz.2 xStar ((isOptimalLP_iff).mp hxStar).1
        linarith
      have hround := roundingPMF_spec hk T Q hqpos hc le_rfl hz.1 hV
      refine hround.trans (toOuterMeasure_toReal_mono _ fun F hF ↦ ⟨hF.1, fun Fstar hFstar ↦ ?_⟩)
      have hlp_le : lpCost G c xStar ≤ edgeSetCost c Fstar := by
        have hFstar_lp : IsLPFeasible T Q (edgeIndicator Fstar) :=
          (isTierFGC_iff_indicator_isLPFeasible T Q ((isTierFGC_iff).mp hFstar).1).mp hFstar
        rw [← lpCost_edgeIndicator c ((isTierFGC_iff).mp hFstar).1]
        exact ((isOptimalLP_iff).mp hxStar).2 _ hFstar_lp
      have hscale400 : (2 * roundingScale n k) * 2 = 400 * (k : ℝ) ^ 2 * Real.log (n : ℝ) := by
        unfold roundingScale; ring
      calc
        edgeSetCost c F ≤ (2 * roundingScale n k) * lpCost G c z := hF.2
        _ ≤ (2 * roundingScale n k) * (2 * lpCost G c xStar) :=
              mul_le_mul_of_nonneg_left hz_cost (by positivity)
        _ = (400 * (k : ℝ) ^ 2 * Real.log (n : ℝ)) * lpCost G c xStar := by
              rw [← hscale400]; ring
        _ ≤ (400 * (k : ℝ) ^ 2 * Real.log (n : ℝ)) * edgeSetCost c Fstar :=
              mul_le_mul_of_nonneg_left hlp_le hfac_nonneg

end Theorem11

end Papers.arxiv_2608_28313
