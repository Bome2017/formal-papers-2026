module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Nurisso, Pierrick Leroy, Giovanni
   Petri, Francesco Vaccarino, "Topology and Geometry of the Learning Space of ReLU Networks:
   Connectivity and Singularities", arXiv:2602.00693 (v1), https://arxiv.org/abs/2602.00693.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_00693.Defs
public import Papers.arxiv_2602_00693.NonEmptiness
public import Papers.arxiv_2602_00693.FlowReduction
public import TauCeti.Combinatorics.Network.Hoffman
public import TauCeti.Geometry.Neuromanifold.MLP.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connectedness of Feed-Forward ReLU Invariant Sets via Infinite-Capacity Hoffman Cuts

Formalizes Appendix D.2b and Section 3.2 of `arXiv:2602.00693v1` under standard Lean axioms:

1. **Infinite-capacity Hoffman cut criterion (`Section InfiniteHoffman`)**:
   `cutLowerReal`, `cutUpperSum`, `cutValue` (`eq:value_st_cut`) in `EReal`, and
   `exists_isOutFlowFeasible_iff_forall_cutValue_le_zero` via `TauCeti.exists_isCirculation_iff`
   with finite cap `M = 1 + ∑ u, |c u|`.
2. **Appendix D.2b (`Section AppendixD2b`)**:
   `lemma_s_t_together`, `lemma_closures`, `lemma_s_t_in_S`,
   `exists_isOutFlowFeasible_iff_forall_isForwardStable`, and
   `exists_isInFlowFeasible_iff_forall_isBackwardStable`.
3. **Section 3.2 and MLP bridge (`Section MainConnectedness`, `Section MLPSpecBridge`)**:
   Theorem 1 (`isConnected_invariantSet_iff`, `isConnected_invariantSet_iff_finset`), Corollary 1
   (`isConnected_invariantSet_of_no_bottlenecks`), `TauCeti.Neuromanifold.MLPSpec` bridge
   (`mlpVertex`, `mlpDAG`, `mlpWeightsEquiv`, `forwardMap_mlpDAG_eq_realizeWeights`), and
   Corollary 2 (`isConnected_invariantSet_mlpDAG_iff`).
4. **Section 3.2 experiment DAG (`Section Sec32ExperimentDAG`)**:
   Figure 2d.1 network `expDAG` with weights `(1, θe, √3)`, balance `(θe^2 - 6, 1, 3)`,
   connectedness iff `2 ≤ θe^2 ∧ θe^2 ≤ 6` (sum over `{2, 3, 4}` is `θe^2 - 2`, matching
   `θ_e(0) < √2` at `main.tex:412`), sign-barrier at `θe^2 < 2`, and `-(x₁ + x₂)` at `θe = √3`.

## Source correspondence

- `main.tex` (`arXiv:2602.00693v1`) and `Figures/fig2.pdf`:
  Appendix D.2b (L940–1068) and Section 3.2 (L348–415).
-/

public section

namespace Papers.arxiv_2602_00693

open Finset Matrix Relation Set

section InfiniteHoffman

universe u
variable {V : Type u}

/-- Finite lower-bound cut sum `∑_{x ∈ S, y ∈ T} l_e` across `(S, T)` in `(FF_v^+)`. -/
noncomputable def cutLowerReal [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (S T : Finset (FlowNode G v)) : ℝ :=
  TauCeti.arrowSum (flowLower G c v) S T

theorem cutLowerReal_def [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    (S T : Finset (FlowNode G v)) :
    cutLowerReal G c v S T = TauCeti.arrowSum (flowLower G c v) S T := by rfl

/-- Upper-capacity cut sum `∑_{x ∈ S, y ∈ T} m_e` in `EReal` across `(S, T)` in `(FF_v^+)`. -/
noncomputable def cutUpperSum [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (S T : Finset (FlowNode G v)) : EReal :=
  TauCeti.arrowSum (flowUpper G c v) S T

theorem cutUpperSum_def [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    (S T : Finset (FlowNode G v)) :
    cutUpperSum G c v S T = TauCeti.arrowSum (flowUpper G c v) S T := by rfl

/-- Every upper capacity of `(FF_v^+)` is nonnegative in `EReal`. -/
theorem flowUpper_nonneg (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b) : (0 : EReal) ≤ flowUpper G c v e :=
  le_trans (EReal.coe_nonneg.mpr (flowLower_nonneg G c v e)) (flowLower_le_flowUpper G c v e)

private lemma ereal_sum_nonneg {α : Type*} (s : Finset α) {f : α → EReal}
    (hf : ∀ i ∈ s, (0 : EReal) ≤ f i) : (0 : EReal) ≤ ∑ i ∈ s, f i :=
  Finset.sum_induction f (fun x ↦ (0 : EReal) ≤ x) (fun _ _ ↦ add_nonneg) le_rfl hf

private lemma ereal_le_sum_of_nonneg {α : Type*} {s : Finset α} {f : α → EReal}
    (hf : ∀ i ∈ s, (0 : EReal) ≤ f i) {i : α} (hi : i ∈ s) : f i ≤ ∑ j ∈ s, f j := by
  classical
  rw [← Finset.add_sum_erase s f hi]
  exact le_add_of_nonneg_right
    (ereal_sum_nonneg (s.erase i) fun j hj ↦ hf j (Finset.mem_of_mem_erase hj))

private lemma ereal_sum_coe {α : Type*} (s : Finset α) (f : α → ℝ) :
    (∑ i ∈ s, (f i : EReal)) = ((∑ i ∈ s, f i : ℝ) : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]

theorem cutUpperSum_nonneg [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (S T : Finset (FlowNode G v)) : (0 : EReal) ≤ cutUpperSum G c v S T := by
  rw [cutUpperSum_def, TauCeti.arrowSum_def]
  exact ereal_sum_nonneg S fun _ _ ↦ ereal_sum_nonneg T fun _ _ ↦
    ereal_sum_nonneg univ fun e _ ↦ flowUpper_nonneg G c v e

/-- Cut value `V(S, T) = ∑_{i ∈ S, j ∈ T} l_{ij} - ∑_{i ∈ T, j ∈ S} m_{ij}` (`eq:value_st_cut`),
evaluating to `⊥` whenever an infinite-capacity arc crosses from `T` to `S`. -/
noncomputable def cutValue [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (S T : Finset (FlowNode G v)) : EReal :=
  (cutLowerReal G c v S T : EReal) - cutUpperSum G c v T S

theorem cutValue_def [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G)
    (S T : Finset (FlowNode G v)) :
    cutValue G c v S T = (cutLowerReal G c v S T : EReal) - cutUpperSum G c v T S := by rfl

@[simp] theorem cutValue_empty_left [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (T : Finset (FlowNode G v)) : cutValue G c v ∅ T = 0 := by
  simp [cutValue_def, cutLowerReal_def, cutUpperSum_def]

@[simp] theorem cutValue_empty_right [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (S : Finset (FlowNode G v)) : cutValue G c v S ∅ = 0 := by
  simp [cutValue_def, cutLowerReal_def, cutUpperSum_def]

private lemma cutUpperSum_eq_top_of_exists [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) {S T : Finset (FlowNode G v)}
    (h : ∃ x ∈ S, ∃ y ∈ T, ∃ e : FlowHom G c v x y, flowUpper G c v e = ⊤) :
    cutUpperSum G c v S T = ⊤ := by
  obtain ⟨x, hx, y, hy, e, he⟩ := h
  rw [cutUpperSum_def, TauCeti.arrowSum_def]; refine top_le_iff.mp ?_; rw [← he]
  refine le_trans (le_trans (ereal_le_sum_of_nonneg (fun e' _ ↦ flowUpper_nonneg G c v e')
      (mem_univ e))
    (ereal_le_sum_of_nonneg (s := T) (f := fun y' ↦ ∑ e' : FlowHom G c v x y', flowUpper G c v e')
      (fun _ _ ↦ ereal_sum_nonneg univ fun e' _ ↦ flowUpper_nonneg G c v e') hy))
    (ereal_le_sum_of_nonneg (s := S) (f := fun x' ↦
      ∑ y' ∈ T, ∑ e' : FlowHom G c v x' y', flowUpper G c v e')
      (fun _ _ ↦ ereal_sum_nonneg T fun _ _ ↦
        ereal_sum_nonneg univ fun e' _ ↦ flowUpper_nonneg G c v e') hx)

/-- No infinite-capacity arc crosses from `T` to `S` when `0 < cutValue G c v S T`. -/
theorem not_flowUpper_eq_top_of_zero_lt_cutValue [Fintype V] (G : FeedForwardDAG V)
    (c : Hidden G → ℝ) (v : Hidden G) {S T : Finset (FlowNode G v)}
    (hpos : 0 < cutValue G c v S T) :
    ∀ x ∈ T, ∀ y ∈ S, ∀ e : FlowHom G c v x y, flowUpper G c v e ≠ ⊤ := by
  intro x hx y hy e he
  have hbot : cutValue G c v S T = ⊥ := by
    rw [cutValue_def, cutUpperSum_eq_top_of_exists G c v ⟨x, hx, y, hy, e, he⟩]
    simp [sub_eq_add_neg]
  exact not_lt_of_ge bot_le (hbot ▸ hpos)

private lemma cutUpperSum_eq_coe_arrowSum [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) {S T : Finset (FlowNode G v)} (hi : TauCeti.Assignment (FlowHom G c v) ℝ)
    (hhi : ∀ x ∈ S, ∀ y ∈ T, ∀ e : FlowHom G c v x y, (hi e : EReal) = flowUpper G c v e) :
    cutUpperSum G c v S T = ((TauCeti.arrowSum hi S T : ℝ) : EReal) := by
  rw [cutUpperSum_def, TauCeti.arrowSum_def, TauCeti.arrowSum_def, ← ereal_sum_coe]
  refine Finset.sum_congr rfl fun x hx ↦ ?_; rw [← ereal_sum_coe]
  refine Finset.sum_congr rfl fun y hy ↦ ?_; rw [← ereal_sum_coe]
  exact Finset.sum_congr rfl fun e _ ↦ (hhi x hx y hy e).symm

private lemma arrowSum_flowLower_univ_le [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) :
    TauCeti.arrowSum (flowLower G c v) Finset.univ Finset.univ ≤ ∑ u : Hidden G, |c u| := by
  classical
  rw [TauCeti.arrowSum_def]
  change (∑ x : FlowNode G v, ∑ y : FlowNode G v,
      ∑ e : FlowHom G c v x y, flowLower G c v e) ≤ ∑ u : Hidden G, |c u|
  have hpure : ∀ w, (∑ y : FlowNode G v, ∑ e : FlowHom G c v (.pure w) y, flowLower G c v e) =
      if 0 < c w.1 then c w.1 else 0 := fun w ↦ by
    rw [sum_flowNode, Finset.sum_eq_zero (fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by
        cases e; simp), Fintype.sum_empty, add_zero, zero_add, sum_flowHom_pure_snk]
    split_ifs <;> simp
  have hsrc : (∑ y : FlowNode G v, ∑ e : FlowHom G c v .src y, flowLower G c v e) =
      ∑ w : {x : Hidden G // x ∈ pureAncestors G v}, if c w.1 < 0 then -c w.1 else 0 := by
    rw [sum_flowNode]; simp only [Fintype.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [sum_flowHom_src_pure, Finset.sum_eq_zero (fun _ _ ↦ by split_ifs <;> simp), zero_add]
    split_ifs <;> simp
  have hsnk : (∑ y : FlowNode G v, ∑ e : FlowHom G c v .snk y, flowLower G c v e) = 0 := by
    rw [sum_flowNode]; simp [sum_flowHom_snk_src]
  rw [sum_flowNode, Finset.sum_congr rfl (fun w _ ↦ hpure w), hsrc, hsnk, add_zero,
    ← Finset.sum_add_distrib]
  have habs : (∑ w : {x : Hidden G // x ∈ pureAncestors G v},
      ((if 0 < c w.1 then c w.1 else 0) + (if c w.1 < 0 then -c w.1 else 0))) =
      ∑ u ∈ univ.image (Subtype.val : {x : Hidden G // x ∈ pureAncestors G v} → Hidden G),
        |c u| := by
    rw [Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext h]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rcases lt_trichotomy (c w.1) 0 with h | h | h <;>
      simp [h, not_lt.mpr h.le, abs_of_neg, abs_of_pos]
  exact habs ▸ Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ ↦ abs_nonneg _

private noncomputable def flowUpperCap (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (M : ℝ) : TauCeti.Assignment (FlowHom G c v) ℝ
  | _, _, .internal _ _ _ | _, _, .incoming _ _ _ | _, _, .circ => M
  | _, _, .source (w := w) _ => -c w.1
  | _, _, .sink (w := w) _ => c w.1

private lemma flowUpperCap_eq_of_ne_top (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) (M : ℝ) ⦃a b : FlowNode G v⦄ (e : FlowHom G c v a b)
    (hne : flowUpper G c v e ≠ ⊤) : (flowUpperCap G c v M e : EReal) = flowUpper G c v e := by
  cases e with
  | internal | incoming | circ => simp at hne
  | source | sink => simp [flowUpperCap]

/-- **Infinite-capacity Hoffman circulation criterion** (`L940–955`): `(FF_v^+)` admits a
feasible circulation if and only if every nontrivial cut `(S, Sᶜ)` has `cutValue G c v S Sᶜ ≤ 0`.
-/
theorem exists_isOutFlowFeasible_iff_forall_cutValue_le_zero [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    (∃ f, IsOutFlowFeasible G c v f) ↔
      ∀ S : Finset (FlowNode G v), S.Nonempty → Sᶜ.Nonempty → cutValue G c v S Sᶜ ≤ 0 := by
  classical
  constructor
  · rintro ⟨f, hf⟩ S _ _
    by_cases htop : ∃ x ∈ Sᶜ, ∃ y ∈ S, ∃ e : FlowHom G c v x y, flowUpper G c v e = ⊤
    · rw [cutValue_def, cutUpperSum_eq_top_of_exists G c v htop]; simp [sub_eq_add_neg]
    · push Not at htop; let M : ℝ := 1 + ∑ u : Hidden G, |c u|
      have hupper := cutUpperSum_eq_coe_arrowSum G c v (flowUpperCap G c v M) fun x hx y hy e ↦
        flowUpperCap_eq_of_ne_top G c v M e (htop x hx y hy e)
      have hlo : cutLowerReal G c v S Sᶜ ≤ TauCeti.arrowSum f S Sᶜ :=
        TauCeti.arrowSum_mono (fun _ _ e ↦ hf.lower_le e) S Sᶜ
      have hhi : TauCeti.arrowSum f Sᶜ S ≤ TauCeti.arrowSum (flowUpperCap G c v M) Sᶜ S := by
        rw [TauCeti.arrowSum_def, TauCeti.arrowSum_def]
        refine Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦
          Finset.sum_le_sum fun e _ ↦ EReal.coe_le_coe_iff.mp ?_
        rw [flowUpperCap_eq_of_ne_top G c v M e (htop x hx y hy e)]; exact hf.le_upper e
      have hcirc := hf.isCirculation.arrowSum_compl_eq S
      rw [cutValue_def, hupper, ← EReal.coe_sub]
      exact EReal.coe_nonpos.mpr (by linarith [cutLowerReal_def G c v S Sᶜ])
  · intro hcut; let M : ℝ := 1 + ∑ u : Hidden G, |c u|; have hM_pos : 0 < M := by positivity
    let hiFin := flowUpperCap G c v M
    have hlo : flowLower G c v ≤ hiFin := fun _ _ e ↦ by
      cases e <;> simp [hiFin, flowUpperCap, hM_pos.le]
    have hhoff : ∀ S : Finset (FlowNode G v),
        TauCeti.arrowSum (flowLower G c v) Sᶜ S ≤ TauCeti.arrowSum hiFin S Sᶜ := fun S ↦ by
      by_contra hlt; rw [not_le] at hlt
      have hS_ne : S.Nonempty := by_contra fun h ↦ by simp_all [Finset.not_nonempty_iff_eq_empty]
      have hSc_ne : Sᶜ.Nonempty := by_contra fun h ↦ by simp_all [Finset.not_nonempty_iff_eq_empty]
      have hno_top : ∀ x ∈ S, ∀ y ∈ Sᶜ, ∀ e : FlowHom G c v x y, flowUpper G c v e ≠ ⊤ := by
        intro x hx y hy e he
        have hMe : hiFin e = M := by
          cases e with | internal | incoming | circ => rfl | source | sink => simp at he
        have hM_le : M ≤ TauCeti.arrowSum hiFin S Sᶜ := hMe ▸ TauCeti.apply_le_arrowSum
          (f := hiFin) (fun _ _ e' ↦ le_trans (flowLower_nonneg G c v e') (hlo _ _ e')) hx hy e
        have hlo_le : TauCeti.arrowSum (flowLower G c v) Sᶜ S ≤ ∑ u : Hidden G, |c u| :=
          le_trans (le_trans
            (TauCeti.arrowSum_mono_left (flowLower_nonneg G c v) (subset_univ Sᶜ) S)
            (TauCeti.arrowSum_mono_right (flowLower_nonneg G c v) univ (subset_univ S)))
            (arrowSum_flowLower_univ_le G c v)
        dsimp [M] at hM_le; linarith
      have hupper := cutUpperSum_eq_coe_arrowSum G c v hiFin fun x hx y hy e ↦
        flowUpperCap_eq_of_ne_top G c v M e (hno_top x hx y hy e)
      have hpos : 0 < cutValue G c v Sᶜ S := by
        rw [cutValue_def, cutLowerReal_def, hupper, ← EReal.coe_sub]
        exact EReal.coe_pos.mpr (sub_pos.mpr hlt)
      have hle := hcut Sᶜ hSc_ne (by simpa using hS_ne)
      rw [compl_compl] at hle; exact not_lt_of_ge hle hpos
    obtain ⟨f, hfIcc, hfcirc⟩ := (TauCeti.exists_isCirculation_iff hlo).mpr hhoff
    exact ⟨f, (isOutFlowFeasible_iff G c v f).mpr ⟨hfcirc, fun a b e ↦
      ⟨hfIcc.1 a b e, le_trans (EReal.coe_le_coe_iff.mpr (hfIcc.2 a b e))
        (by cases e <;> simp [hiFin, flowUpperCap])⟩⟩⟩

/-- Infeasibility of `(FF_v^+)` is equivalent to the existence of a strictly positive cut. -/
theorem not_exists_isOutFlowFeasible_iff_exists_pos_cut [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    ¬ (∃ f, IsOutFlowFeasible G c v f) ↔
      ∃ S : Finset (FlowNode G v), S.Nonempty ∧ Sᶜ.Nonempty ∧ 0 < cutValue G c v S Sᶜ := by
  rw [exists_isOutFlowFeasible_iff_forall_cutValue_le_zero]; simp only [not_forall, not_le,
    exists_prop]

end InfiniteHoffman

section AppendixD2b

universe u
variable {V : Type u}

private lemma cutLowerReal_eq_zero_of_src_not_mem_of_snk_mem [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) {S : Finset (FlowNode G v)}
    (hsrc : .src ∉ S) (hsnk : .snk ∈ S) : cutLowerReal G c v S Sᶜ = 0 := by
  classical
  rw [cutLowerReal_def, TauCeti.arrowSum_def]
  refine Finset.sum_eq_zero fun x hx ↦ Finset.sum_eq_zero fun y hy ↦
    Finset.sum_eq_zero fun e _ ↦ ?_
  cases e with
  | internal | incoming | circ => simp
  | source => exact (hsrc hx).elim
  | sink => exact ((Finset.mem_compl.mp hy) hsnk).elim

/-- **Appendix D.2b, Lemma 2** (`lemma:s_t_together`): for any strictly positive cut `(S, Sᶜ)` of
`(FF_v^+)`, the terminals `s` and `t` lie on the same side of the cut. -/
theorem lemma_s_t_together [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (c : Hidden G → ℝ) (v : Hidden G) {S : Finset (FlowNode G v)}
    (hpos : 0 < cutValue G c v S Sᶜ) :
    (.src ∈ S ∧ .snk ∈ S) ∨ (.src ∈ Sᶜ ∧ .snk ∈ Sᶜ) := by
  by_cases hs : .src ∈ S
  · refine Or.inl ⟨hs, by_contra fun ht ↦ not_flowUpper_eq_top_of_zero_lt_cutValue G c v hpos
      .snk (Finset.mem_compl.mpr ht) .src hs FlowHom.circ (flowUpper_circ G c v)⟩
  · refine Or.inr ⟨Finset.mem_compl.mpr hs, Finset.mem_compl.mpr fun ht ↦ ?_⟩
    have hle : cutValue G c v S Sᶜ ≤ 0 := by
      rw [cutValue_def, cutLowerReal_eq_zero_of_src_not_mem_of_snk_mem G c v hs ht,
        EReal.coe_zero, zero_sub]
      cases h : cutUpperSum G c v Sᶜ S using EReal.rec with
      | bot => exact absurd (h ▸ cutUpperSum_nonneg G c v Sᶜ S) (by decide)
      | coe r =>
        rw [← EReal.coe_zero, ← EReal.coe_neg, EReal.coe_le_coe_iff]
        exact neg_nonpos.mpr (EReal.coe_nonneg.mp (h ▸ cutUpperSum_nonneg G c v Sᶜ S))
      | top => simp
    exact not_lt_of_ge hle hpos

/-- **Appendix D.2b, Lemma 3** (`lemma:closures`): if `0 < cutValue G c v S Sᶜ`, then `Sᶜ` is
closed under internal forward edges and `S` is closed under internal backward edges. -/
theorem lemma_closures [Fintype V] [DecidableEq V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) {S : Finset (FlowNode G v)} (hpos : 0 < cutValue G c v S Sᶜ)
    {u w : {x : Hidden G // x ∈ pureAncestors G v}} (e : Edge G)
    (hsrc : e.src = u.1.val) (hdst : e.dst = w.1.val) :
    (.pure u ∈ Sᶜ → .pure w ∈ Sᶜ) ∧ (.pure w ∈ S → .pure u ∈ S) := by
  have hnot : ¬ (.pure u ∈ Sᶜ ∧ .pure w ∈ S) := fun ⟨hu, hw⟩ ↦
    not_flowUpper_eq_top_of_zero_lt_cutValue G c v hpos (.pure u) hu (.pure w) hw
      (FlowHom.internal e hsrc hdst) (flowUpper_internal G c v e hsrc hdst)
  exact ⟨fun hu ↦ Finset.mem_compl.mpr fun hw ↦ hnot ⟨hu, hw⟩,
    fun hw ↦ by_contra fun hu ↦ hnot ⟨Finset.mem_compl.mpr hu, hw⟩⟩

private lemma pure_mem_compl_of_walk_from_outside [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) {S : Finset (FlowNode G v)}
    (hpos : 0 < cutValue G c v S Sᶜ) (hsrc_mem : .src ∈ Sᶜ) :
    ∀ {a b : V}, TauCeti.ArrowWalk G.graph.AdjHom a b →
      (¬ ∃ u ∈ pureAncestors G v, u.val = a) →
      ∀ w : {x : Hidden G // x ∈ pureAncestors G v}, w.1.val = b → .pure w ∈ Sᶜ := by
  intro a b p ha w hw; induction p generalizing w with
  | nil => exact (ha ⟨w.1, w.2, hw⟩).elim
  | @cons y z q arr ih =>
    by_cases hy : ∃ u ∈ pureAncestors G v, u.val = y
    · obtain ⟨u, hu, rfl⟩ := hy
      exact (lemma_closures G c v hpos ⟨u.val, z, arr.down⟩ rfl hw.symm).1 (ih ⟨u, hu⟩ rfl)
    · exact Finset.mem_compl.mpr fun hwS ↦ not_flowUpper_eq_top_of_zero_lt_cutValue G c v hpos
        .src hsrc_mem (.pure w) hwS (FlowHom.incoming ⟨y, z, arr.down⟩ hy hw.symm)
        (flowUpper_incoming G c v _ _ _)

/-- **Appendix D.2b, Lemma 4** (`lemma:s_t_in_S`): for every strictly positive cut `(S, Sᶜ)` of
`(FF_v^+)`, both `s` and `t` belong to `S`. -/
theorem lemma_s_t_in_S [Fintype V] [DecidableEq V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (v : Hidden G) {S : Finset (FlowNode G v)} (hpos : 0 < cutValue G c v S Sᶜ) :
    .src ∈ S ∧ .snk ∈ S := by
  rcases lemma_s_t_together G c v hpos with h | ⟨hsrc_sc, hsnk_sc⟩
  · exact h
  · exfalso
    have hS : S.Nonempty := by_contra fun h ↦ by
      rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, cutValue_empty_left] at hpos; simp at hpos
    have hall : ∀ x : FlowNode G v, x ∈ Sᶜ := fun x ↦ by
      cases x with
      | src => exact hsrc_sc
      | snk => exact hsnk_sc
      | pure w =>
        obtain ⟨s, hs, ⟨p⟩⟩ :=
          G.exists_walk_from_inputs w.1.val w.1.notMem_inputs w.1.notMem_outputs
        exact pure_mem_compl_of_walk_from_outside G c v hpos hsrc_sc p
          (fun ⟨u, _, hu⟩ ↦ u.notMem_inputs (hu ▸ hs)) w rfl
    obtain ⟨x₀, hx₀⟩ := hS; exact (Finset.mem_compl.mp (hall x₀)) hx₀

/-- Finite set of `.pure w` vertices in `FlowNode G v` belonging to `T : Set (Hidden G)`. -/
noncomputable def pureFinset [Fintype V] (G : FeedForwardDAG V) (v : Hidden G)
    (T : Set (Hidden G)) : Finset (FlowNode G v) := by
  classical
  exact Finset.univ.filter fun x : FlowNode G v ↦
    match x with | .pure w => w.1 ∈ T | .src | .snk => False

theorem pureFinset_def [Fintype V] (G : FeedForwardDAG V) (v : Hidden G)
    (T : Set (Hidden G)) :
    pureFinset G v T = let _ := Classical.propDecidable; Finset.univ.filter fun x : FlowNode G v ↦
      match x with | .pure w => w.1 ∈ T | .src | .snk => False := by rfl

@[simp] theorem mem_pureFinset_pure_iff [Fintype V] (G : FeedForwardDAG V) (v : Hidden G)
    (T : Set (Hidden G)) (w : {x : Hidden G // x ∈ pureAncestors G v}) :
    FlowNode.pure w ∈ pureFinset G v T ↔ w.1 ∈ T := by classical simp [pureFinset_def]

@[simp] theorem src_notMem_pureFinset [Fintype V] (G : FeedForwardDAG V) (v : Hidden G)
    (T : Set (Hidden G)) : FlowNode.src ∉ pureFinset G v T := by classical simp [pureFinset_def]

@[simp] theorem snk_notMem_pureFinset [Fintype V] (G : FeedForwardDAG V) (v : Hidden G)
    (T : Set (Hidden G)) : FlowNode.snk ∉ pureFinset G v T := by classical simp [pureFinset_def]

private lemma sum_pureSubtype_filter_eq [Fintype V] (G : FeedForwardDAG V) (v : Hidden G)
    [Fintype {x : Hidden G // x ∈ pureAncestors G v}]
    (T : Set (Hidden G)) (hT : T ⊆ pureAncestors G v) (g : Hidden G → ℝ) :
    (∑ w : {x : Hidden G // x ∈ pureAncestors G v},
        let _ := Classical.propDecidable; if w.1 ∈ T then g w.1 else 0) =
      ∑ u ∈ (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ T)), g u := by
  classical
  rw [← Finset.sum_filter (p := fun w : {x : Hidden G // x ∈ pureAncestors G v} ↦ w.1 ∈ T)]
  exact Finset.sum_bij (fun w _ ↦ w.1)
    (fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hw).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun u hu ↦ ⟨⟨u, hT (Finset.mem_filter.mp hu).2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Exact evaluation of `cutValue G c v (pureFinset G v T)ᶜ (pureFinset G v T)` as `-∑_{u ∈ T} c u`
for any forward-stable subset `T` at `v`. -/
theorem cutValue_compl_pureFinset_eq [Fintype V] [DecidableEq V] (G : FeedForwardDAG V)
    (c : Hidden G → ℝ) (v : Hidden G) {T : Set (Hidden G)} (hT : IsForwardStable G v T) :
    cutValue G c v (pureFinset G v T)ᶜ (pureFinset G v T) =
      ((- ∑ u ∈ (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ T)), c u : ℝ) :
        EReal) := by
  classical
  obtain ⟨hT_sub, hT_fwd⟩ := (isForwardStable_def G v T).mp hT
  let TF := pureFinset G v T; let S := TFᶜ
  have hlo : cutLowerReal G c v S TF =
      ∑ u ∈ Finset.univ.filter (· ∈ T), if c u < 0 then -c u else 0 := by
    have h1 : (∑ x : {w : Hidden G // w ∈ pureAncestors G v}, ∑ y : FlowNode G v,
        ∑ e : FlowHom G c v (.pure x) y,
          if FlowNode.pure x ∈ S ∧ y ∈ TF then flowLower G c v e else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by
        cases e with | internal => split_ifs <;> simp | sink => simp [TF]
    have h2 : (∑ y : FlowNode G v, ∑ e : FlowHom G c v .snk y,
        if FlowNode.snk ∈ S ∧ y ∈ TF then flowLower G c v e else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun e _ ↦ by cases e; split_ifs <;> simp
    rw [cutLowerReal_def, TauCeti.arrowSum_eq_sum_ite, sum_flowNode, h1, h2, zero_add, add_zero,
      sum_flowNode]; simp only [Fintype.sum_empty, add_zero]
    rw [show (∑ w : {x : Hidden G // x ∈ pureAncestors G v}, ∑ e : FlowHom G c v .src (.pure w),
          if FlowNode.src ∈ S ∧ FlowNode.pure w ∈ TF then flowLower G c v e else 0) =
        ∑ w : {x : Hidden G // x ∈ pureAncestors G v},
          if w.1 ∈ T then (if c w.1 < 0 then -c w.1 else 0) else 0 from
      Finset.sum_congr rfl fun w _ ↦ by
        rw [sum_flowHom_src_pure, Finset.sum_eq_zero (fun _ _ ↦ by split_ifs <;> simp), zero_add]
        have hsrcS : FlowNode.src ∈ S := Finset.mem_compl.mpr (src_notMem_pureFinset G v T)
        by_cases hwT : w.1 ∈ T <;> simp [hwT, hsrcS, TF]]
    exact sum_pureSubtype_filter_eq G v T hT_sub (fun u ↦ if c u < 0 then -c u else 0)
  have hno_int : ∀ u w : {x : Hidden G // x ∈ pureAncestors G v},
      FlowNode.pure u ∈ TF → FlowNode.pure w ∈ S →
      IsEmpty (FlowHom G c v (.pure u) (.pure w)) := fun u w hu hw ↦ ⟨fun e ↦ by
    cases e with
    | internal e hsrc hdst =>
      have hwT : w.1 ∉ T := by simpa [S, TF] using hw
      by_cases huv : u.1 = v
      · exact not_mem_pureAncestors_of_src_eq G (huv ▸ hsrc) ⟨w.1, w.2, hdst.symm⟩
      · obtain ⟨w', hw', hw'_val⟩ := hT_fwd u.1 ((mem_pureFinset_pure_iff G v T u).mp hu)
          huv w.1.val (hsrc ▸ hdst ▸ e.adj)
        exact hwT (Hidden.ext hw'_val ▸ hw')⟩
  let hiFin := flowUpperCap G c v 0
  have hupper : cutUpperSum G c v TF S = ((TauCeti.arrowSum hiFin TF S : ℝ) : EReal) :=
    cutUpperSum_eq_coe_arrowSum G c v hiFin fun x hx y hy e ↦ by
      cases e with
      | internal e' h1 h2 => exact ((hno_int _ _ hx hy).false (.internal e' h1 h2)).elim
      | incoming => exact ((src_notMem_pureFinset G v T) hx).elim
      | circ => exact ((snk_notMem_pureFinset G v T) hx).elim
      | source | sink => simp [hiFin, flowUpperCap]
  have hhi_real : TauCeti.arrowSum hiFin TF S =
      ∑ u ∈ Finset.univ.filter (· ∈ T), if 0 < c u then c u else 0 := by
    have hs1 : (∑ y : FlowNode G v, ∑ e : FlowHom G c v .src y,
        if FlowNode.src ∈ TF ∧ y ∈ S then hiFin e else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [TF]
    have hs2 : (∑ y : FlowNode G v, ∑ e : FlowHom G c v .snk y,
        if FlowNode.snk ∈ TF ∧ y ∈ S then hiFin e else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [TF]
    rw [TauCeti.arrowSum_eq_sum_ite, sum_flowNode, hs1, hs2, add_zero, add_zero,
      show (∑ w : {x : Hidden G // x ∈ pureAncestors G v}, ∑ y : FlowNode G v,
          ∑ e : FlowHom G c v (.pure w) y, if FlowNode.pure w ∈ TF ∧ y ∈ S then hiFin e else 0) =
        ∑ w : {x : Hidden G // x ∈ pureAncestors G v},
          if w.1 ∈ T then (if 0 < c w.1 then c w.1 else 0) else 0 from
        Finset.sum_congr rfl fun w _ ↦ by
          rw [sum_flowNode]; simp only [Fintype.sum_empty, add_zero]
          have h0 : (∑ y : {x : Hidden G // x ∈ pureAncestors G v},
              ∑ e : FlowHom G c v (.pure w) (.pure y),
                if FlowNode.pure w ∈ TF ∧ FlowNode.pure y ∈ S then hiFin e else 0) = 0 :=
            Finset.sum_eq_zero fun y _ ↦ Finset.sum_eq_zero fun e _ ↦ by
              by_cases hc : FlowNode.pure w ∈ TF ∧ FlowNode.pure y ∈ S
              · exact ((hno_int w y hc.1 hc.2).false e).elim
              · simp [hc]
          rw [h0, zero_add, sum_flowHom_pure_snk]
          have hsnkS : FlowNode.snk ∈ S := Finset.mem_compl.mpr (snk_notMem_pureFinset G v T)
          by_cases hwT : w.1 ∈ T
          · simp [hwT, hsnkS, TF]; split_ifs <;> simp [hiFin, flowUpperCap]
          · simp [hwT, TF]]
    exact sum_pureSubtype_filter_eq G v T hT_sub (fun u ↦ if 0 < c u then c u else 0)
  rw [cutValue_def, hlo, hupper, hhi_real, ← EReal.coe_sub, ← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib]
  congr 1; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rcases lt_trichotomy (c u) 0 with hc | hc | hc <;> simp [hc, not_lt.mpr hc.le]

/-- **Appendix D.2b, Proposition 12 (out-bottleneck half, `L1013–1049`)**: `(FF_v^+)` admits a
feasible circulation if and only if every forward-stable subset `T ⊆ pureAncestors G v` has
nonnegative total balance `0 ≤ ∑ u ∈ T, c u`. -/
theorem exists_isOutFlowFeasible_iff_forall_isForwardStable [Fintype V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (v : Hidden G) :
    (∃ f, IsOutFlowFeasible G c v f) ↔
      ∀ T : Set (Hidden G), IsForwardStable G v T →
        0 ≤ ∑ u ∈ (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ T)), c u := by
  classical
  constructor
  · intro hf T hT
    by_cases hne : (pureFinset G v T).Nonempty
    · have hcut := (exists_isOutFlowFeasible_iff_forall_cutValue_le_zero G c v).mp hf
        (pureFinset G v T)ᶜ ⟨.src, Finset.mem_compl.mpr (src_notMem_pureFinset G v T)⟩
        (by simpa using hne)
      rw [compl_compl, cutValue_compl_pureFinset_eq G c v hT, EReal.coe_nonpos] at hcut; linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hempty : Finset.univ.filter (· ∈ T) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun u hu ↦ by
          have huT : u ∈ T := (Finset.mem_filter.mp hu).2
          have hmem := (mem_pureFinset_pure_iff G v T
            ⟨u, ((isForwardStable_def G v T).mp hT).1 huT⟩).mpr huT
          rw [hne] at hmem; exact Finset.notMem_empty _ hmem
      rw [hempty, Finset.sum_empty]
  · intro hstab; by_contra hno
    obtain ⟨S, _, _, hpos⟩ := (not_exists_isOutFlowFeasible_iff_exists_pos_cut G c v).mp hno
    obtain ⟨hsrcS, hsnkS⟩ := lemma_s_t_in_S G c v hpos
    let T : Set (Hidden G) :=
      {w : Hidden G | ∃ hw : w ∈ pureAncestors G v, FlowNode.pure ⟨w, hw⟩ ∈ Sᶜ}
    have hT_stab : IsForwardStable G v T := by
      refine (isForwardStable_def G v T).mpr ⟨fun _ ⟨hw, _⟩ ↦ hw, fun u ⟨hu, huSc⟩ huv w hadj ↦ ?_⟩
      obtain ⟨w', hw', hw'_val⟩ := pureAncestors_forwardClosed G hu huv hadj
      exact ⟨w', ⟨hw', (lemma_closures G c v hpos ⟨u.val, w'.val, hw'_val ▸ hadj⟩
        rfl rfl).1 huSc⟩, hw'_val⟩
    have hTF_eq : pureFinset G v T = Sᶜ := by
      ext x; cases x with
      | pure w => simp only [mem_pureFinset_pure_iff, T, Set.mem_ofPred_eq]
                  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨w.2, h⟩⟩
      | src => simp [hsrcS]
      | snk => simp [hsnkS]
    have hcut := cutValue_compl_pureFinset_eq G c v hT_stab
    rw [hTF_eq, compl_compl] at hcut; rw [hcut, EReal.coe_pos] at hpos; linarith [hstab T hT_stab]

private lemma sum_reverseBalance_image_eq [Fintype V] (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (T' : Set (Hidden G.reverse)) :
    (let _ := Classical.propDecidable; ∑ u' ∈ Finset.univ.filter (· ∈ T'), reverseBalance G c u') =
      - (let _ := Classical.propDecidable
        ∑ u ∈ Finset.univ.filter (· ∈ (reverseHiddenEquiv G).symm '' T'), c u) := by
  classical
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun u' _ ↦ (reverseHiddenEquiv G).symm u')
    (fun u' hu' ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, ⟨u', (Finset.mem_filter.mp hu').2, rfl⟩⟩)
    (fun _ _ _ _ h ↦ (reverseHiddenEquiv G).symm.injective h)
    (fun u hu ↦ by
      obtain ⟨u', hu', rfl⟩ := (Finset.mem_filter.mp hu).2
      exact ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩, rfl⟩)
    (fun u' _ ↦ reverseBalance_apply G c u')

/-- **Appendix D.2b, Proposition 12 (in-bottleneck half, `L1051–1065`)**: `(FF_w^-)` admits a
feasible circulation if and only if every backward-stable subset `T ⊆ pureDescendants G w` has
nonpositive total balance `∑ u ∈ T, c u ≤ 0`. -/
theorem exists_isInFlowFeasible_iff_forall_isBackwardStable [Fintype V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) (w : Hidden G) :
    (∃ f, IsInFlowFeasible G c w f) ↔
      ∀ T : Set (Hidden G), IsBackwardStable G w T →
        ∑ u ∈ (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ T)), c u ≤ 0 := by
  classical
  simp only [isInFlowFeasible_iff]
  rw [exists_isOutFlowFeasible_iff_forall_isForwardStable G.reverse (reverseBalance G c)
    (reverseHiddenEquiv G w)]
  constructor
  · intro h T hT; let T' : Set (Hidden G.reverse) := reverseHiddenEquiv G '' T
    have hT' : IsForwardStable G.reverse (reverseHiddenEquiv G w) T' := by
      rw [isForwardStable_reverse_iff]
      simpa [T', Equiv.image_symm_eq_preimage, Equiv.preimage_image] using hT
    have hsum := h T' hT'; rw [sum_reverseBalance_image_eq] at hsum
    have himg : (reverseHiddenEquiv G).symm '' T' = T := by ext u; simp [T']
    rw [himg] at hsum; linarith
  · intro h T' hT'
    have hsum := h ((reverseHiddenEquiv G).symm '' T')
      ((isForwardStable_reverse_iff G w T').mp hT')
    rw [sum_reverseBalance_image_eq]; linarith

end AppendixD2b

section MainConnectedness

universe u
variable {V : Type u}

/-- **Theorem 1** (`theo:connectedness`, `L348–350`): `invariantSet G c` is connected if and only
if every forward-stable subset at every out-bottleneck has nonnegative total balance and every
backward-stable subset at every in-bottleneck has nonpositive total balance. -/
theorem isConnected_invariantSet_iff [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    IsConnected (invariantSet G c) ↔
      (∀ v ∈ outBottlenecks G, ∀ T : Set (Hidden G), IsForwardStable G v T →
        0 ≤ ∑ u ∈ (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ T)), c u) ∧
      (∀ v ∈ inBottlenecks G, ∀ T : Set (Hidden G), IsBackwardStable G v T →
        ∑ u ∈ (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ T)), c u ≤ 0) := by
  rw [isConnected_invariantSet_iff_forall_flowFeasible]
  exact and_congr
    (forall₂_congr fun v _ ↦ exists_isOutFlowFeasible_iff_forall_isForwardStable G c v)
    (forall₂_congr fun v _ ↦ exists_isInFlowFeasible_iff_forall_isBackwardStable G c v)

/-- `Finset`-indexed form of Theorem 1 (`theo:connectedness`). -/
theorem isConnected_invariantSet_iff_finset [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    IsConnected (invariantSet G c) ↔
      (∀ v ∈ outBottlenecks G, ∀ T : Finset (Hidden G),
        IsForwardStable G v (T : Set (Hidden G)) → 0 ≤ ∑ u ∈ T, c u) ∧
      (∀ v ∈ inBottlenecks G, ∀ T : Finset (Hidden G),
        IsBackwardStable G v (T : Set (Hidden G)) → ∑ u ∈ T, c u ≤ 0) := by
  classical
  rw [isConnected_invariantSet_iff]
  refine and_congr
    (forall₂_congr fun v _ ↦ ⟨fun h T hT ↦ by simpa using h (T : Set (Hidden G)) hT,
      fun h T hT ↦ h (Finset.univ.filter (· ∈ T)) (by simpa using hT)⟩)
    (forall₂_congr fun v _ ↦ ⟨fun h T hT ↦ by simpa using h (T : Set (Hidden G)) hT,
      fun h T hT ↦ h (Finset.univ.filter (· ∈ T)) (by simpa using hT)⟩)

/-- Path-connectedness characterization of `invariantSet G c` via Theorem 1. -/
theorem isPathConnected_invariantSet_iff [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ) :
    IsPathConnected (invariantSet G c) ↔
      (∀ v ∈ outBottlenecks G, ∀ T : Set (Hidden G), IsForwardStable G v T →
        0 ≤ ∑ u ∈ (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ T)), c u) ∧
      (∀ v ∈ inBottlenecks G, ∀ T : Set (Hidden G), IsBackwardStable G v T →
        ∑ u ∈ (let _ := Classical.propDecidable; Finset.univ.filter (· ∈ T)), c u ≤ 0) := by
  rw [isPathConnected_invariantSet_iff_isConnected, isConnected_invariantSet_iff]

/-- **Corollary 1** (`L364–366`): if `G` has neither in-bottlenecks nor out-bottlenecks, then
`invariantSet G c` is connected for every balance vector `c`. -/
theorem isConnected_invariantSet_of_no_bottlenecks [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (hin : inBottlenecks G = ∅) (hout : outBottlenecks G = ∅) :
    IsConnected (invariantSet G c) := by
  rw [isConnected_invariantSet_iff]; exact ⟨fun v hv ↦ (hout ▸ hv).elim, fun v hv ↦ (hin ▸ hv).elim⟩

/-- Path-connectedness version of Corollary 1 when `G` has no bottleneck neurons. -/
theorem isPathConnected_invariantSet_of_no_bottlenecks [Fintype V] [DecidableEq V]
    (G : FeedForwardDAG V) (c : Hidden G → ℝ)
    (hin : inBottlenecks G = ∅) (hout : outBottlenecks G = ∅) :
    IsPathConnected (invariantSet G c) :=
  (isPathConnected_invariantSet_iff_isConnected G c).mpr
    (isConnected_invariantSet_of_no_bottlenecks G c hin hout)

end MainConnectedness

section MLPSpecBridge

private lemma mem_vertices_comp_quiver {V : Type*} [Quiver V] {x y z : V}
    (p₁ : Quiver.Path x y) (p₂ : Quiver.Path y z) {w : V} :
    w ∈ TauCeti.ArrowWalk.vertices (p₁.comp p₂) →
      w ∈ TauCeti.ArrowWalk.vertices p₁ ∨ w ∈ TauCeti.ArrowWalk.vertices p₂ := by
  induction p₂ with
  | nil => exact Or.inl
  | cons q e ih =>
    intro hw
    rw [Quiver.Path.comp_cons, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact (ih hw).imp_right fun h ↦ by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]; exact .inl h
    · exact Or.inr (by
        rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
          List.mem_singleton]; exact Or.inr rfl)

/-- Vertex type `(i : Fin (L + 1)) × Fin (A.width i)` of a layered MLP `A`. -/
abbrev mlpVertex {K : Type*} {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec K L) : Type :=
  (i : Fin (L + 1)) × Fin (A.width i)

/-- Layered fully-connected digraph on `mlpVertex A`: `(i, k) → (i + 1, j)` between consecutive
layers. -/
def mlpDigraph {K : Type*} {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec K L) :
    Digraph (mlpVertex A) where
  Adj x y := y.1.val = x.1.val + 1

@[simp] theorem mlpDigraph_adj {K : Type*} {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec K L)
    (x y : mlpVertex A) : (mlpDigraph A).Adj x y ↔ y.1.val = x.1.val + 1 := by rfl

private lemma transGen_mlpDigraph_lt {K : Type*} {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec K L)
    {x y : mlpVertex A} (h : TransGen (mlpDigraph A).Adj x y) : x.1.val < y.1.val := by
  induction h with
  | single hxy => rw [mlpDigraph_adj] at hxy; omega
  | tail _ hyz ih => rw [mlpDigraph_adj] at hyz; omega

private lemma reflTransGen_mlpDigraph_le {K : Type*} {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec K L) {x y : mlpVertex A}
    (h : ReflTransGen (mlpDigraph A).Adj x y) :
    x.1.val ≤ y.1.val ∧ (x.1.val = y.1.val → x = y) := by
  rcases reflTransGen_iff_eq_or_transGen.mp h with rfl | htr
  · exact ⟨le_rfl, fun _ ↦ rfl⟩
  · have hlt := transGen_mlpDigraph_lt A htr
    exact ⟨hlt.le, fun heq ↦ (lt_irrefl x.1.val (heq ▸ hlt)).elim⟩

/-- Feed-forward DAG associated with a nonempty-layer `TauCeti.Neuromanifold.MLPSpec ℝ L` of
positive depth `1 ≤ L`. -/
def mlpDAG {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : 1 ≤ L)
    (hwidth : ∀ i, 0 < A.width i) : FeedForwardDAG (mlpVertex A) where
  graph := mlpDigraph A
  inputs := {x : mlpVertex A | x.1.val = 0}
  outputs := {x : mlpVertex A | x.1.val = L}
  acyclic := fun x hxx ↦ lt_irrefl x.1.val (transGen_mlpDigraph_lt A hxx)
  disjoint_inputs_outputs := Set.disjoint_left.mpr fun _ hx1 hx2 ↦ by
    change _ = 0 at hx1; change _ = L at hx2; omega
  isSource_of_mem_inputs := fun x hx u hu ↦ by
    rw [mlpDigraph_adj] at hu; change x.1.val = 0 at hx; omega
  isSink_of_mem_outputs := fun x hx w hw ↦ by
    rw [mlpDigraph_adj] at hw; change x.1.val = L at hx; have hlt := w.1.isLt; omega
  exists_in_of_mem_hidden := fun v hvi _ ↦ by
    change v.1.val ≠ 0 at hvi; let i' : Fin (L + 1) := ⟨v.1.val - 1, by have := v.1.isLt; omega⟩
    exact ⟨⟨i', ⟨0, hwidth i'⟩⟩, by rw [mlpDigraph_adj]; dsimp [i']; omega⟩
  exists_out_of_mem_hidden := fun v _ hvo ↦ by
    change v.1.val ≠ L at hvo; let i' : Fin (L + 1) := ⟨v.1.val + 1, by have := v.1.isLt; omega⟩
    exact ⟨⟨i', ⟨0, hwidth i'⟩⟩, by rw [mlpDigraph_adj]⟩

@[simp] theorem mlpDAG_graph {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : 1 ≤ L)
    (hwidth : ∀ i, 0 < A.width i) : (mlpDAG A hL hwidth).graph = mlpDigraph A := by rfl

@[simp] theorem mlpDAG_inputs {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : 1 ≤ L)
    (hwidth : ∀ i, 0 < A.width i) :
    (mlpDAG A hL hwidth).inputs = {x : mlpVertex A | x.1.val = 0} := by rfl

@[simp] theorem mlpDAG_outputs {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : 1 ≤ L)
    (hwidth : ∀ i, 0 < A.width i) :
    (mlpDAG A hL hwidth).outputs = {x : mlpVertex A | x.1.val = L} := by rfl

private lemma sigma_fin_cast_eq {L : ℕ} {w : Fin (L + 1) → ℕ} {i j : Fin (L + 1)} (h : j = i)
    (x : Fin (w j)) :
    (⟨i, Fin.cast (congrArg w h) x⟩ : (a : Fin (L + 1)) × Fin (w a)) = ⟨j, x⟩ := by subst h; rfl

/-- Canonical bijection between `MLPSpec` bias-free weight matrices `A.Weights` and edge weights
`Edge (mlpDAG A hL hwidth) → ℝ`. -/
def mlpWeightsEquiv {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : 1 ≤ L)
    (hwidth : ∀ i, 0 < A.width i) : A.Weights ≃ (Edge (mlpDAG A hL hwidth) → ℝ) where
  toFun w e :=
    let i : Fin L := ⟨e.src.1.val, by
      have hadj : e.dst.1.val = e.src.1.val + 1 := by
        simpa [mlpDAG_graph, mlpDigraph_adj] using e.adj
      have hlt := e.dst.1.isLt; omega⟩
    w i (Fin.cast (congrArg A.width (Fin.ext (by
      simpa [mlpDAG_graph, mlpDigraph_adj, i] using e.adj))) e.dst.2)
      (Fin.cast (congrArg A.width (Fin.ext rfl)) e.src.2)
  invFun θ i j k := θ ⟨⟨i.castSucc, k⟩, ⟨i.succ, j⟩, by simp [mlpDAG_graph, mlpDigraph_adj]⟩
  left_inv w := by ext i j k; rfl
  right_inv θ := by
    ext e; dsimp only; congr 1
    exact Edge.ext (sigma_fin_cast_eq (Fin.ext rfl) e.src.2)
      (sigma_fin_cast_eq (Fin.ext (by simpa [mlpDAG_graph, mlpDigraph_adj] using e.adj)) e.dst.2)

@[simp] theorem mlpWeightsEquiv_apply {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : 1 ≤ L)
    (hwidth : ∀ i, 0 < A.width i) (w : A.Weights) (i : Fin L) (j : Fin (A.width i.succ))
    (k : Fin (A.width i.castSucc)) :
    mlpWeightsEquiv A hL hwidth w ⟨⟨i.castSucc, k⟩, ⟨i.succ, j⟩,
      by simp [mlpDAG_graph, mlpDigraph_adj]⟩ = w i j k :=
  congrFun (congrFun (congrFun ((mlpWeightsEquiv A hL hwidth).left_inv w) i) j) k

/-- Canonical bijection between input neurons of `mlpDAG A hL hwidth` and `Fin (A.width 0)`. -/
def mlpInputEquiv {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : 1 ≤ L)
    (hwidth : ∀ i, 0 < A.width i) :
    {v : mlpVertex A // v ∈ (mlpDAG A hL hwidth).inputs} ≃ Fin (A.width 0) where
  toFun v := Fin.cast (congrArg A.width (Fin.ext (by simpa [mlpDAG_inputs] using v.2))) v.1.2
  invFun k := ⟨⟨0, k⟩, by simp [mlpDAG_inputs]⟩
  left_inv v := Subtype.ext
    (sigma_fin_cast_eq (Fin.ext (by simpa [mlpDAG_inputs] using v.2)) v.1.2)
  right_inv _ := rfl

@[simp] theorem mlpInputEquiv_symm_apply {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hL : 1 ≤ L) (hwidth : ∀ i, 0 < A.width i) (k : Fin (A.width 0)) :
    ((mlpInputEquiv A hL hwidth).symm k).1 = ⟨0, k⟩ := by rfl

/-- Canonical bijection between output neurons of `mlpDAG A hL hwidth` and
`Fin (A.width (Fin.last L))`. -/
def mlpOutputEquiv {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : 1 ≤ L)
    (hwidth : ∀ i, 0 < A.width i) :
    {v : mlpVertex A // v ∈ (mlpDAG A hL hwidth).outputs} ≃ Fin (A.width (Fin.last L)) where
  toFun v := Fin.cast (congrArg A.width (Fin.ext (by
    simpa [mlpDAG_outputs, Fin.val_last] using v.2))) v.1.2
  invFun k := ⟨⟨Fin.last L, k⟩, by simp [mlpDAG_outputs]⟩
  left_inv v := Subtype.ext
    (sigma_fin_cast_eq (Fin.ext (by simpa [mlpDAG_outputs, Fin.val_last] using v.2)) v.1.2)
  right_inv _ := rfl

private lemma evalNode_mlpDAG_eq_evalPrefix {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hL : 1 ≤ L) (hwidth : ∀ i, 0 < A.width i) (σ : ℝ → ℝ)
    (hσ : ∀ j : Fin (L - 1), A.activation j = σ) (w : A.Weights) (x : Fin (A.width 0) → ℝ) :
    ∀ (i : Fin (L + 1)) (k : Fin (A.width i)),
      evalNode (mlpDAG A hL hwidth) σ (mlpWeightsEquiv A hL hwidth w)
        (x ∘ mlpInputEquiv A hL hwidth) ⟨i, k⟩ = A.evalPrefix (A.zeroBias w) x i k := by
  intro i; induction i using Fin.induction with
  | zero =>
    intro k; rw [evalNode_of_mem_inputs (mlpDAG A hL hwidth) _ _ _ (by simp [mlpDAG_inputs]),
      A.evalPrefix_zero]; exact congrArg x (Fin.cast_eq_self k)
  | succ i ih =>
    intro k
    have hpre : preact (mlpDAG A hL hwidth) σ (mlpWeightsEquiv A hL hwidth w)
        (x ∘ mlpInputEquiv A hL hwidth) ⟨i.succ, k⟩ =
        (w i *ᵥ A.evalPrefix (A.zeroBias w) x i.castSucc) k := by
      classical
      rw [preact_def, Fintype.sum_sigma, Fintype.sum_eq_single i.castSucc (fun i' hi' ↦
          Finset.sum_eq_zero fun k' _ ↦ dite_eq_right_of_eq_false (eq_false fun hadj ↦ by
            rw [mlpDAG_graph, mlpDigraph_adj] at hadj
            exact hi' (Fin.ext (by dsimp at hadj ⊢; omega)))), Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      have hadj : (mlpDAG A hL hwidth).graph.Adj ⟨i.castSucc, k'⟩ ⟨i.succ, k⟩ := by
        simp [mlpDAG_graph, mlpDigraph_adj]
      rw [dite_eq_left_of_eq_true (eq_true hadj), mlpWeightsEquiv_apply, ih k']
    by_cases ho : i.val + 1 = L
    · rw [evalNode_of_mem_outputs (mlpDAG A hL hwidth) _ _ _ (by simpa [mlpDAG_outputs] using ho),
        hpre, A.evalPrefix_succ, A.layerActivation_of_val_add_one_eq i ho, A.zeroBias_apply]; simp
    · have hlt : i.val + 1 < L := by omega
      rw [evalNode_of_mem_hidden (mlpDAG A hL hwidth) _ _ _ (by simp [mlpDAG_inputs])
          (by simpa [mlpDAG_outputs] using ho), hpre, A.evalPrefix_succ,
        A.layerActivation_of_lt i hlt, hσ, A.zeroBias_apply]; simp

/-- The DAG forward map `forwardMap` on `mlpDAG` with uniform hidden activation `σ` and
weights `mlpWeightsEquiv A hL hwidth w` coincides with `MLPSpec.realizeWeights w`. -/
theorem forwardMap_mlpDAG_eq_realizeWeights {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hL : 1 ≤ L) (hwidth : ∀ i, 0 < A.width i) (σ : ℝ → ℝ)
    (hσ : ∀ j : Fin (L - 1), A.activation j = σ) (w : A.Weights)
    (x : Fin (A.width 0) → ℝ)
    (v : {v : mlpVertex A // v ∈ (mlpDAG A hL hwidth).outputs}) :
    forwardMap (mlpDAG A hL hwidth) σ (mlpWeightsEquiv A hL hwidth w)
        (x ∘ mlpInputEquiv A hL hwidth) v =
      A.realizeWeights w x (mlpOutputEquiv A hL hwidth v) := by
  have hv_eq : v.1 = ⟨Fin.last L, mlpOutputEquiv A hL hwidth v⟩ :=
    (sigma_fin_cast_eq (Fin.ext (by simpa [mlpDAG_outputs, Fin.val_last] using v.2)) v.1.2).symm
  rw [forwardMap_def]; dsimp only
  rw [hv_eq, evalNode_mlpDAG_eq_evalPrefix A hL hwidth σ hσ w x (Fin.last L),
    TauCeti.Neuromanifold.MLPSpec.realizeWeights_def, Function.comp_apply,
    TauCeti.Neuromanifold.MLPSpec.realize_def]

private lemma exists_arrowWalk_mlpDigraph_of_lt {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hwidth : ∀ i, 0 < A.width i)
    (x y : mlpVertex A) (hlt : x.1.val < y.1.val) :
    ∃ p : TauCeti.ArrowWalk (mlpDigraph A).AdjHom x y,
      ∀ z ∈ TauCeti.ArrowWalk.vertices p,
        (z.1.val = x.1.val → z = x) ∧ (z.1.val = y.1.val → z = y) ∧
          x.1.val ≤ z.1.val ∧ z.1.val ≤ y.1.val := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hlt
  induction d generalizing x y with
  | zero =>
    refine ⟨(TauCeti.ArrowWalk.nil x).cons ⟨by rw [mlpDigraph_adj]; omega⟩, fun z hz ↦ ?_⟩
    simp only [TauCeti.ArrowWalk.vertices_cons, TauCeti.ArrowWalk.vertices_nil,
      List.concat_eq_append, List.mem_append, List.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ⟨fun _ ↦ rfl, fun h ↦ absurd h (by omega), le_rfl, hlt.le⟩
    · exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ rfl, hlt.le, le_rfl⟩
  | succ d ih =>
    let m : mlpVertex A := ⟨⟨y.1.val - 1, by have := y.1.isLt; omega⟩, ⟨0, hwidth _⟩⟩
    obtain ⟨q, hq⟩ := ih x m (by dsimp [m]; omega) (by dsimp [m]; omega)
    refine ⟨q.cons ⟨by rw [mlpDigraph_adj]; dsimp [m]; omega⟩, fun z hz ↦ ?_⟩
    simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hz
    rcases hz with hz | rfl
    · obtain ⟨h1, _, h3, h4⟩ := hq z hz
      exact ⟨h1, fun h ↦ absurd h (by dsimp [m] at h4; omega), h3,
        le_trans h4 (by dsimp [m]; omega)⟩
    · exact ⟨fun h ↦ absurd h (by omega), fun _ ↦ rfl, hlt.le, le_rfl⟩

private lemma exists_same_layer_ne {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hL : 1 ≤ L) (hwidth : ∀ i, 0 < A.width i)
    (hhidden : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → 2 ≤ A.width i)
    (v : Hidden (mlpDAG A hL hwidth)) :
    0 < v.val.1.val ∧ v.val.1.val < L ∧ ∃ u : mlpVertex A, u.1 = v.val.1 ∧ u ≠ v.val := by
  have hvi : 0 < v.val.1.val :=
    Nat.pos_of_ne_zero (by have := v.notMem_inputs; simpa [mlpDAG_inputs] using this)
  have hvo : v.val.1.val < L := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp v.val.1.isLt)
    (by have := v.notMem_outputs; simpa [mlpDAG_outputs] using this)
  have hw2 : 2 ≤ A.width v.val.1 := hhidden v.val.1 hvi hvo
  by_cases hv0 : v.val.2.val = 0
  · exact ⟨hvi, hvo, ⟨v.val.1, ⟨1, by omega⟩⟩, rfl, fun h ↦ by
      have := congrArg (fun p : mlpVertex A ↦ p.2.val) h; simp [hv0] at this⟩
  · exact ⟨hvi, hvo, ⟨v.val.1, ⟨0, hwidth v.val.1⟩⟩, rfl, fun h ↦ by
      have := congrArg (fun p : mlpVertex A ↦ p.2.val) h; simp at this; exact hv0 this.symm⟩

/-- When every hidden layer of `A` has at least two neurons, the only pure ancestor of any hidden
neuron `v` is `{v}`. -/
theorem pureAncestors_mlpDAG_eq_singleton {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hL : 1 ≤ L) (hwidth : ∀ i, 0 < A.width i)
    (hhidden : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → 2 ≤ A.width i)
    (v : Hidden (mlpDAG A hL hwidth)) : pureAncestors (mlpDAG A hL hwidth) v = {v} := by
  ext w; rw [Set.mem_singleton_iff]; constructor
  · intro hw; by_contra hne
    obtain ⟨hreach, hwalk⟩ := (mem_pureAncestors_iff).mp hw
    obtain ⟨hle, hsame⟩ := reflTransGen_mlpDigraph_le A hreach
    have hlt : w.val.1.val < v.val.1.val :=
      lt_of_le_of_ne hle fun heq ↦ hne (Hidden.ext (hsame heq))
    obtain ⟨_, hvo, u, hu_layer, huv_ne⟩ := exists_same_layer_ne A hL hwidth hhidden v
    let out : mlpVertex A := ⟨Fin.last L, ⟨0, hwidth (Fin.last L)⟩⟩
    obtain ⟨p₁, hp₁⟩ :=
      exists_arrowWalk_mlpDigraph_of_lt A hwidth w.val u (by rw [hu_layer]; exact hlt)
    obtain ⟨p₂, hp₂⟩ :=
      exists_arrowWalk_mlpDigraph_of_lt A hwidth u out (by simpa [hu_layer, out] using hvo)
    rcases @mem_vertices_comp_quiver (mlpVertex A) ⟨(mlpDigraph A).AdjHom⟩ _ _ _ p₁ p₂ _
        (hwalk out (by simp [mlpDAG_outputs, out]) (p₁.comp p₂)) with hv₁ | hv₂
    · exact huv_ne ((hp₁ v.val hv₁).2.1 (congrArg Fin.val hu_layer.symm)).symm
    · exact huv_ne ((hp₂ v.val hv₂).1 (congrArg Fin.val hu_layer.symm)).symm
  · rintro rfl; exact self_mem_pureAncestors (mlpDAG A hL hwidth) w

/-- When every hidden layer of `A` has at least two neurons, the only pure descendant of any
hidden neuron `v` is `{v}`. -/
theorem pureDescendants_mlpDAG_eq_singleton {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hL : 1 ≤ L) (hwidth : ∀ i, 0 < A.width i)
    (hhidden : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → 2 ≤ A.width i)
    (v : Hidden (mlpDAG A hL hwidth)) : pureDescendants (mlpDAG A hL hwidth) v = {v} := by
  ext w; rw [Set.mem_singleton_iff]; constructor
  · intro hw; by_contra hne
    obtain ⟨hreach, hwalk⟩ := (mem_pureDescendants_iff).mp hw
    obtain ⟨hle, hsame⟩ := reflTransGen_mlpDigraph_le A hreach
    have hlt : v.val.1.val < w.val.1.val :=
      lt_of_le_of_ne hle fun heq ↦ hne (Hidden.ext (hsame heq).symm)
    obtain ⟨hvi, _, u, hu_layer, huv_ne⟩ := exists_same_layer_ne A hL hwidth hhidden v
    let inp : mlpVertex A := ⟨0, ⟨0, hwidth 0⟩⟩
    obtain ⟨p₁, hp₁⟩ :=
      exists_arrowWalk_mlpDigraph_of_lt A hwidth inp u (by simpa [hu_layer, inp] using hvi)
    obtain ⟨p₂, hp₂⟩ :=
      exists_arrowWalk_mlpDigraph_of_lt A hwidth u w.val (by rw [hu_layer]; exact hlt)
    rcases @mem_vertices_comp_quiver (mlpVertex A) ⟨(mlpDigraph A).AdjHom⟩ _ _ _ p₁ p₂ _
        (hwalk inp (by simp [mlpDAG_inputs, inp]) (p₁.comp p₂)) with hv₁ | hv₂
    · exact huv_ne ((hp₁ v.val hv₁).2.1 (congrArg Fin.val hu_layer.symm)).symm
    · exact huv_ne ((hp₂ v.val hv₂).1 (congrArg Fin.val hu_layer.symm)).symm
  · rintro rfl; exact self_mem_pureDescendants (mlpDAG A hL hwidth) w

/-- **Corollary 2** (`cor:MLP`, `L370–375`): for any positive-depth MLP `A` with nonempty layers
whose hidden layers each contain at least two neurons, `invariantSet (mlpDAG A hL hwidth) c` is
connected if and only if `0 ≤ c v` for every out-bottleneck `v` and `c v ≤ 0` for every
in-bottleneck `v`. -/
theorem isConnected_invariantSet_mlpDAG_iff {L : ℕ} (A : TauCeti.Neuromanifold.MLPSpec ℝ L)
    (hL : 1 ≤ L) (hwidth : ∀ i, 0 < A.width i)
    (hhidden : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → 2 ≤ A.width i)
    (c : Hidden (mlpDAG A hL hwidth) → ℝ) :
    IsConnected (invariantSet (mlpDAG A hL hwidth) c) ↔
      (∀ v ∈ outBottlenecks (mlpDAG A hL hwidth), 0 ≤ c v) ∧
      (∀ v ∈ inBottlenecks (mlpDAG A hL hwidth), c v ≤ 0) := by
  classical
  rw [isConnected_invariantSet_iff_finset]
  refine and_congr (forall₂_congr fun v _ ↦ ?_) (forall₂_congr fun v _ ↦ ?_)
  · refine ⟨fun h ↦ by simpa using h {v} ((isForwardStable_def _ _ _).mpr
        ⟨by rw [Finset.coe_singleton]
            exact Set.singleton_subset_iff.mpr (self_mem_pureAncestors _ v),
          fun _ hu hne ↦ (hne (by simpa using hu)).elim⟩),
      fun hcv T hT ↦ ?_⟩
    have hsub : T ⊆ {v} := fun x hx ↦ by
      have hx' := ((isForwardStable_def _ _ _).mp hT).1 hx
      rw [pureAncestors_mlpDAG_eq_singleton A hL hwidth hhidden v] at hx'; simpa using hx'
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp [hcv]
  · refine ⟨fun h ↦ by simpa using h {v} ((isBackwardStable_def _ _ _).mpr
        ⟨by rw [Finset.coe_singleton]
            exact Set.singleton_subset_iff.mpr (self_mem_pureDescendants _ v),
          fun _ hu hne ↦ (hne (by simpa using hu)).elim⟩),
      fun hcv T hT ↦ ?_⟩
    have hsub : T ⊆ {v} := fun x hx ↦ by
      have hx' := ((isBackwardStable_def _ _ _).mp hT).1 hx
      rw [pureDescendants_mlpDAG_eq_singleton A hL hwidth hhidden v] at hx'; simpa using hx'
    rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp [hcv]

/-- Path-connectedness version of Corollary 2 (`cor:MLP`). -/
theorem isPathConnected_invariantSet_mlpDAG_iff {L : ℕ}
    (A : TauCeti.Neuromanifold.MLPSpec ℝ L) (hL : 1 ≤ L) (hwidth : ∀ i, 0 < A.width i)
    (hhidden : ∀ i : Fin (L + 1), 0 < i.val → i.val < L → 2 ≤ A.width i)
    (c : Hidden (mlpDAG A hL hwidth) → ℝ) :
    IsPathConnected (invariantSet (mlpDAG A hL hwidth) c) ↔
      (∀ v ∈ outBottlenecks (mlpDAG A hL hwidth), 0 ≤ c v) ∧
      (∀ v ∈ inBottlenecks (mlpDAG A hL hwidth), c v ≤ 0) := by
  rw [isPathConnected_invariantSet_iff_isConnected,
    isConnected_invariantSet_mlpDAG_iff A hL hwidth hhidden]

end MLPSpecBridge

section Sec32ExperimentDAG

/-- Six-vertex digraph of Figure 2d.1 (`main.tex:407–415`), with inputs `{0, 1}`, hidden neurons
`{2, 3, 4}`, output `{5}`, and directed edges `(0,3), (1,2), (2,3), (2,4), (3,4), (4,5)`. -/
def expDigraph : Digraph (Fin 6) where
  Adj u v := (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
    (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5)

@[simp] theorem expDigraph_adj (u v : Fin 6) :
    expDigraph.Adj u v ↔ (u = 0 ∧ v = 3) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
      (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 5) := by rfl

private lemma transGen_expDigraph_lt {u v : Fin 6} (h : TransGen expDigraph.Adj u v) :
    u.val < v.val := by
  induction h with
  | single huv => rw [expDigraph_adj] at huv; rcases huv with h | h | h | h | h | h <;> omega
  | tail _ hyz ih => rw [expDigraph_adj] at hyz; rcases hyz with h | h | h | h | h | h <;> omega

/-- Feed-forward DAG for the Section 3.2 numerical experiment (`fig2.pdf` d.1). -/
def expDAG : FeedForwardDAG (Fin 6) where
  graph := expDigraph
  inputs := {0, 1}
  outputs := {5}
  acyclic := fun v hv ↦ lt_irrefl v.val (transGen_expDigraph_lt hv)
  disjoint_inputs_outputs := Set.disjoint_left.mpr fun v _ _ ↦ by fin_cases v <;> simp_all
  isSource_of_mem_inputs := fun v _ u hu ↦ by
    rw [expDigraph_adj] at hu; fin_cases v <;> fin_cases u <;> simp_all
  isSink_of_mem_outputs := fun v _ w hw ↦ by
    rw [expDigraph_adj] at hw; fin_cases v <;> fin_cases w <;> simp_all
  exists_in_of_mem_hidden := fun v _ _ ↦ by fin_cases v <;> simp_all
  exists_out_of_mem_hidden := fun v _ _ ↦ by fin_cases v <;> simp_all

@[simp] theorem expDAG_graph : expDAG.graph = expDigraph := by rfl
@[simp] theorem expDAG_inputs : expDAG.inputs = ({0, 1} : Set (Fin 6)) := by rfl
@[simp] theorem expDAG_outputs : expDAG.outputs = ({5} : Set (Fin 6)) := by rfl

/-- Hidden neurons `2`, `3`, `4` of `expDAG`. -/
def expHidden2 : Hidden expDAG := ⟨2, by simp, by simp⟩
/-- Hidden neuron `3` of `expDAG`. -/
def expHidden3 : Hidden expDAG := ⟨3, by simp, by simp⟩
/-- Hidden neuron `4` of `expDAG`. -/
def expHidden4 : Hidden expDAG := ⟨4, by simp, by simp⟩

@[simp] theorem expHidden2_val : expHidden2.val = 2 := by rfl
@[simp] theorem expHidden3_val : expHidden3.val = 3 := by rfl
@[simp] theorem expHidden4_val : expHidden4.val = 4 := by rfl

private lemma expHidden_cases (v : Hidden expDAG) :
    v = expHidden2 ∨ v = expHidden3 ∨ v = expHidden4 := by
  rcases v with ⟨k, h1, h2⟩; fin_cases k
  · exact (h1 (.inl rfl)).elim
  · exact (h1 (.inr rfl)).elim
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr rfl)
  · exact (h2 rfl).elim

/-- Edges `(0, 3)`, `(1, 2)`, `(2, 3)`, `(2, 4)`, `(3, 4)`, `(4, 5)` of `expDAG`. -/
def expEdge03 : Edge expDAG := ⟨0, 3, by simp⟩
/-- Edge `(1, 2)` of `expDAG`. -/
def expEdge12 : Edge expDAG := ⟨1, 2, by simp⟩
/-- Edge `(2, 3)` of `expDAG`. -/
def expEdge23 : Edge expDAG := ⟨2, 3, by simp⟩
/-- Edge `(2, 4)` of `expDAG`. -/
def expEdge24 : Edge expDAG := ⟨2, 4, by simp⟩
/-- Edge `(3, 4)` of `expDAG`. -/
def expEdge34 : Edge expDAG := ⟨3, 4, by simp⟩
/-- Edge `(4, 5)` of `expDAG`. -/
def expEdge45 : Edge expDAG := ⟨4, 5, by simp⟩

@[simp] theorem expEdge03_src : expEdge03.src = 0 := by rfl
@[simp] theorem expEdge03_dst : expEdge03.dst = 3 := by rfl
@[simp] theorem expEdge12_src : expEdge12.src = 1 := by rfl
@[simp] theorem expEdge12_dst : expEdge12.dst = 2 := by rfl
@[simp] theorem expEdge23_src : expEdge23.src = 2 := by rfl
@[simp] theorem expEdge23_dst : expEdge23.dst = 3 := by rfl
@[simp] theorem expEdge24_src : expEdge24.src = 2 := by rfl
@[simp] theorem expEdge24_dst : expEdge24.dst = 4 := by rfl
@[simp] theorem expEdge34_src : expEdge34.src = 3 := by rfl
@[simp] theorem expEdge34_dst : expEdge34.dst = 4 := by rfl
@[simp] theorem expEdge45_src : expEdge45.src = 4 := by rfl
@[simp] theorem expEdge45_dst : expEdge45.dst = 5 := by rfl

private lemma expEdge_cases (e : Edge expDAG) :
    e = expEdge03 ∨ e = expEdge12 ∨ e = expEdge23 ∨
      e = expEdge24 ∨ e = expEdge34 ∨ e = expEdge45 := by
  rcases e with ⟨s, d, h⟩; change expDigraph.Adj s d at h
  fin_cases s <;> fin_cases d <;>
    simp [expEdge03, expEdge12, expEdge23, expEdge24, expEdge34, expEdge45] at h ⊢

private def expEdgeEquiv : Fin 6 ≃ Edge expDAG where
  toFun | 0 => expEdge03 | 1 => expEdge12 | 2 => expEdge23
        | 3 => expEdge24 | 4 => expEdge34 | 5 => expEdge45
  invFun e := if e.src = 0 then 0 else if e.src = 1 then 1
    else if e.src = 2 ∧ e.dst = 3 then 2 else if e.src = 2 then 3 else if e.src = 3 then 4 else 5
  left_inv i := by fin_cases i <;> decide
  right_inv e := by rcases expEdge_cases e with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private lemma sum_expEdge (g : Edge expDAG → ℝ) : (∑ e : Edge expDAG, g e) =
    g expEdge03 + g expEdge12 + g expEdge23 + g expEdge24 + g expEdge34 + g expEdge45 := by
  rw [← Equiv.sum_comp expEdgeEquiv g, Fin.sum_univ_six]; simp [expEdgeEquiv]

private def expHiddenEquiv : Fin 3 ≃ Hidden expDAG where
  toFun | 0 => expHidden2 | 1 => expHidden3 | 2 => expHidden4
  invFun v := if v.val = 2 then 0 else if v.val = 3 then 1 else 2
  left_inv i := by fin_cases i <;> decide
  right_inv v := by rcases expHidden_cases v with rfl | rfl | rfl <;> rfl

private lemma sum_expHidden (g : Hidden expDAG → ℝ) :
    (∑ v : Hidden expDAG, g v) = g expHidden2 + g expHidden3 + g expHidden4 := by
  rw [← Equiv.sum_comp expHiddenEquiv g, Fin.sum_univ_three]; simp [expHiddenEquiv]

/-- Initialization weights from Figure 2d.1 (`1` on `(0,3)`, `θe` on `(1,2)`, `√3` on
`(2,3), (2,4), (3,4), (4,5)`). -/
noncomputable def expInitWeights (θe : ℝ) : Edge expDAG → ℝ := fun e ↦
  if e.src = 0 then 1 else if e.src = 1 then θe else Real.sqrt 3

@[simp] theorem expInitWeights_03 (θe : ℝ) : expInitWeights θe expEdge03 = 1 := by rfl
@[simp] theorem expInitWeights_12 (θe : ℝ) : expInitWeights θe expEdge12 = θe := by rfl
@[simp] theorem expInitWeights_23 (θe : ℝ) : expInitWeights θe expEdge23 = Real.sqrt 3 := by rfl
@[simp] theorem expInitWeights_24 (θe : ℝ) : expInitWeights θe expEdge24 = Real.sqrt 3 := by rfl
@[simp] theorem expInitWeights_34 (θe : ℝ) : expInitWeights θe expEdge34 = Real.sqrt 3 := by rfl
@[simp] theorem expInitWeights_45 (θe : ℝ) : expInitWeights θe expEdge45 = Real.sqrt 3 := by rfl

/-- Balance vector `c = (θe^2 - 6, 1, 3)` on `{expHidden2, expHidden3, expHidden4}` (`L410`). -/
def expBalance (θe : ℝ) : Hidden expDAG → ℝ := fun v ↦
  if v.val = 2 then θe ^ 2 - 6 else if v.val = 3 then 1 else 3

@[simp] theorem expBalance_2 (θe : ℝ) : expBalance θe expHidden2 = θe ^ 2 - 6 := by rfl
@[simp] theorem expBalance_3 (θe : ℝ) : expBalance θe expHidden3 = 1 := by rfl
@[simp] theorem expBalance_4 (θe : ℝ) : expBalance θe expHidden4 = 3 := by rfl

private lemma exp_neuronInner_2 (θ : Edge expDAG → ℝ) :
    neuronInner expDAG θ θ expHidden2.val =
      θ expEdge12 ^ 2 - θ expEdge23 ^ 2 - θ expEdge24 ^ 2 := by
  rw [neuronInner_def, sum_expEdge]; simp [fullIncidenceMatrix_apply]; ring

private lemma exp_neuronInner_3 (θ : Edge expDAG → ℝ) :
    neuronInner expDAG θ θ expHidden3.val =
      θ expEdge03 ^ 2 + θ expEdge23 ^ 2 - θ expEdge34 ^ 2 := by
  rw [neuronInner_def, sum_expEdge]; simp [fullIncidenceMatrix_apply]; ring

private lemma exp_neuronInner_4 (θ : Edge expDAG → ℝ) :
    neuronInner expDAG θ θ expHidden4.val =
      θ expEdge24 ^ 2 + θ expEdge34 ^ 2 - θ expEdge45 ^ 2 := by
  rw [neuronInner_def, sum_expEdge]; simp [fullIncidenceMatrix_apply]; ring

/-- `expInitWeights θe` satisfies the quadratic balance equations for `expBalance θe`. -/
theorem expInitWeights_mem_invariantSet (θe : ℝ) :
    expInitWeights θe ∈ invariantSet expDAG (expBalance θe) := by
  rw [mem_invariantSet_iff_neuronInner]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  intro v; rcases expHidden_cases v with rfl | rfl | rfl
  · rw [exp_neuronInner_2]; simp [hsq]; ring
  · rw [exp_neuronInner_3]; simp [hsq]
  · rw [exp_neuronInner_4]; simp [hsq]

/-- The unique in-bottleneck of `expDAG` is hidden neuron `2`. -/
theorem inBottlenecks_expDAG : inBottlenecks expDAG = {expHidden2} := by
  ext v; rw [mem_inBottlenecks_iff, Set.mem_singleton_iff, Digraph.inDegree_def]
  rcases expHidden_cases v with rfl | rfl | rfl
  · have : expDAG.graph.inNeighborSet expHidden2.val = {1} := by
      ext u; fin_cases u <;> simp [Digraph.mem_inNeighborSet_iff]
    rw [this, Set.ncard_singleton]; exact iff_of_true rfl rfl
  · have : expDAG.graph.inNeighborSet expHidden3.val = {0, 2} := by
      ext u; fin_cases u <;> simp [Digraph.mem_inNeighborSet_iff]
    rw [this, Set.ncard_pair (by decide)]; simp [Hidden.ext_iff]
  · have : expDAG.graph.inNeighborSet expHidden4.val = {2, 3} := by
      ext u; fin_cases u <;> simp [Digraph.mem_inNeighborSet_iff]
    rw [this, Set.ncard_pair (by decide)]; simp [Hidden.ext_iff]

/-- The out-bottlenecks of `expDAG` are hidden neurons `3` and `4`. -/
theorem outBottlenecks_expDAG : outBottlenecks expDAG = {expHidden3, expHidden4} := by
  ext v; rw [mem_outBottlenecks_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
    Digraph.outDegree_def]
  rcases expHidden_cases v with rfl | rfl | rfl
  · have : expDAG.graph.outNeighborSet expHidden2.val = {3, 4} := by
      ext w; fin_cases w <;> simp [Digraph.mem_outNeighborSet_iff]
    rw [this, Set.ncard_pair (by decide)]; simp [Hidden.ext_iff]
  · have : expDAG.graph.outNeighborSet expHidden3.val = {4} := by
      ext w; fin_cases w <;> simp [Digraph.mem_outNeighborSet_iff]
    rw [this, Set.ncard_singleton]; exact iff_of_true rfl (Or.inl rfl)
  · have : expDAG.graph.outNeighborSet expHidden4.val = {5} := by
      ext w; fin_cases w <;> simp [Digraph.mem_outNeighborSet_iff]
    rw [this, Set.ncard_singleton]; exact iff_of_true rfl (Or.inr rfl)

/-- Pure descendants of `expHidden2` in `expDAG` consist solely of `{expHidden2}`. -/
theorem pureDescendants_expHidden2 : pureDescendants expDAG expHidden2 = {expHidden2} := by
  ext v; rw [Set.mem_singleton_iff]; constructor
  · intro hv; obtain ⟨_, hwalk⟩ := (mem_pureDescendants_iff).mp hv
    rcases expHidden_cases v with rfl | rfl | rfl
    · rfl
    · have h := hwalk 0 (by simp) ((TauCeti.ArrowWalk.nil 0).cons ⟨by simp⟩ :
        TauCeti.ArrowWalk expDAG.graph.AdjHom 0 expHidden3.val)
      simp at h
    · have h := hwalk 0 (by simp)
        ((((TauCeti.ArrowWalk.nil 0).cons ⟨by simp⟩ :
          TauCeti.ArrowWalk expDAG.graph.AdjHom 0 (3 : Fin 6))).cons ⟨by simp⟩ :
          TauCeti.ArrowWalk expDAG.graph.AdjHom 0 expHidden4.val)
      simp at h
  · rintro rfl; exact self_mem_pureDescendants expDAG expHidden2

/-- Pure ancestors of `expHidden3` in `expDAG` consist solely of `{expHidden3}`. -/
theorem pureAncestors_expHidden3 : pureAncestors expDAG expHidden3 = {expHidden3} := by
  ext v; rw [Set.mem_singleton_iff]; constructor
  · intro hv; obtain ⟨hreach, hwalk⟩ := (mem_pureAncestors_iff).mp hv
    rcases expHidden_cases v with rfl | rfl | rfl
    · have h := hwalk 5 (by simp)
        ((((TauCeti.ArrowWalk.nil expHidden2.val).cons ⟨by simp⟩ :
          TauCeti.ArrowWalk expDAG.graph.AdjHom expHidden2.val (4 : Fin 6))).cons ⟨by simp⟩ :
          TauCeti.ArrowWalk expDAG.graph.AdjHom expHidden2.val 5)
      simp at h
    · rfl
    · rcases reflTransGen_iff_eq_or_transGen.mp hreach with h | h
      · simp at h
      · exact absurd (transGen_expDigraph_lt h) (by simp)
  · rintro rfl; exact self_mem_pureAncestors expDAG expHidden3

private lemma expHidden4_mem_walk_to_5 {a : Fin 6} (ha : a ≠ 5)
    (p : TauCeti.ArrowWalk expDAG.graph.AdjHom a 5) :
    expHidden4.val ∈ TauCeti.ArrowWalk.vertices p := by
  cases p with
  | nil => exact (ha rfl).elim
  | @cons y _ q arr =>
    have hy4 : y = 4 := by have h := arr.down; fin_cases y <;> simp at h ⊢
    subst hy4; rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append]
    exact Or.inl (mem_walkVertices_end expDAG.graph q)

/-- Every hidden neuron `{2, 3, 4}` is a pure ancestor of out-bottleneck `4` in `expDAG`. -/
theorem pureAncestors_expHidden4 :
    pureAncestors expDAG expHidden4 = {expHidden2, expHidden3, expHidden4} := by
  ext v; rw [Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · intro _; exact expHidden_cases v
  · intro h; refine (mem_pureAncestors_iff).mpr ⟨?_, fun t ht p ↦ ?_⟩
    · rcases h with rfl | rfl | rfl
      · exact ReflTransGen.single (by simp)
      · exact ReflTransGen.single (by simp)
      · exact ReflTransGen.refl
    · change t ∈ ({5} : Set (Fin 6)) at ht; rw [Set.mem_singleton_iff] at ht; subst ht
      exact expHidden4_mem_walk_to_5 (by rcases h with rfl | rfl | rfl <;> decide) p

/-- The forward-stable sets at out-bottleneck `expHidden4` are `∅, {4}, {3, 4}, {2, 3, 4}`. -/
theorem isForwardStable_expHidden4_iff (T : Set (Hidden expDAG)) :
    IsForwardStable expDAG expHidden4 T ↔
      T = ∅ ∨ T = {expHidden4} ∨ T = {expHidden3, expHidden4} ∨
        T = {expHidden2, expHidden3, expHidden4} := by
  rw [isForwardStable_def, pureAncestors_expHidden4]; constructor
  · rintro ⟨_, hfwd⟩
    by_cases h2 : expHidden2 ∈ T
    · obtain ⟨w3, hw3, hv3⟩ := hfwd _ h2 (by simp [Hidden.ext_iff]) 3 (by simp)
      obtain ⟨w4, hw4, hv4⟩ := hfwd _ h2 (by simp [Hidden.ext_iff]) 4 (by simp)
      have h3 : expHidden3 ∈ T := (Hidden.ext hv3 : w3 = expHidden3) ▸ hw3
      have h4 : expHidden4 ∈ T := (Hidden.ext hv4 : w4 = expHidden4) ▸ hw4
      right; right; right; ext x; rcases expHidden_cases x with rfl | rfl | rfl <;> simp [*]
    · by_cases h3 : expHidden3 ∈ T
      · obtain ⟨w4, hw4, hv4⟩ := hfwd _ h3 (by simp [Hidden.ext_iff]) 4 (by simp)
        have h4 : expHidden4 ∈ T := (Hidden.ext hv4 : w4 = expHidden4) ▸ hw4
        right; right; left; ext x
        rcases expHidden_cases x with rfl | rfl | rfl <;> simp [*, Hidden.ext_iff]
      · by_cases h4 : expHidden4 ∈ T
        · right; left; ext x
          rcases expHidden_cases x with rfl | rfl | rfl <;> simp [*, Hidden.ext_iff]
        · left; ext x; rcases expHidden_cases x with rfl | rfl | rfl <;> simp [*]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨Set.empty_subset _, fun _ hu ↦ hu.elim⟩
    · exact ⟨by simp, fun _ hu hne ↦ (hne hu).elim⟩
    · refine ⟨by simp, fun u hu hne w hadj ↦ ?_⟩
      rcases hu with rfl | rfl
      · rw [expDAG_graph, expDigraph_adj] at hadj; fin_cases w <;> simp at hadj
        exact ⟨_, .inr rfl, rfl⟩
      · exact (hne rfl).elim
    · refine ⟨Subset.rfl, fun u _ hne w hadj ↦ ?_⟩
      rcases expHidden_cases u with rfl | rfl | rfl
      · rw [expDAG_graph, expDigraph_adj] at hadj; fin_cases w <;> simp at hadj
        · exact ⟨_, .inr (.inl rfl), rfl⟩
        · exact ⟨_, .inr (.inr rfl), rfl⟩
      · rw [expDAG_graph, expDigraph_adj] at hadj; fin_cases w <;> simp at hadj
        exact ⟨_, .inr (.inr rfl), rfl⟩
      · exact (hne rfl).elim

/-- The total balance over the largest forward-stable set `{2, 3, 4}` is `θe ^ 2 - 2` (correcting
the print typo `θ_e^2 - 4` at `main.tex:411`, matching `θ_e(0) < √2` at `main.tex:412`). -/
theorem sum_expBalance_univ (θe : ℝ) : (∑ u : Hidden expDAG, expBalance θe u) = θe ^ 2 - 2 := by
  rw [sum_expHidden, expBalance_2, expBalance_3, expBalance_4]; ring

/-- Connectedness characterization for the Section 3.2 experiment DAG (`L410–415`):
`invariantSet expDAG (expBalance θe)` is connected iff `2 ≤ θe ^ 2 ∧ θe ^ 2 ≤ 6`. -/
theorem isConnected_invariantSet_expDAG_iff (θe : ℝ) :
    IsConnected (invariantSet expDAG (expBalance θe)) ↔ 2 ≤ θe ^ 2 ∧ θe ^ 2 ≤ 6 := by
  rw [isConnected_invariantSet_iff_finset, outBottlenecks_expDAG, inBottlenecks_expDAG]
  have huniv : ({expHidden2, expHidden3, expHidden4} : Finset (Hidden expDAG)) = Finset.univ := by
    ext v; simp [expHidden_cases v]
  have h34 : expHidden3 ≠ expHidden4 := by simp [Hidden.ext_iff]
  constructor
  · rintro ⟨hout, hin⟩
    have h4 := hout expHidden4 (Or.inr rfl) {expHidden2, expHidden3, expHidden4}
      ((isForwardStable_expHidden4_iff _).mpr (by simp))
    rw [huniv, sum_expBalance_univ] at h4
    have h2 := hin expHidden2 rfl {expHidden2} ((isBackwardStable_def _ _ _).mpr
      ⟨by rw [Finset.coe_singleton, pureDescendants_expHidden2],
        fun _ hx hne ↦ (hne (by simpa using hx)).elim⟩)
    rw [Finset.sum_singleton, expBalance_2] at h2; exact ⟨by linarith, by linarith⟩
  · rintro ⟨hlo, hhi⟩; refine ⟨fun v hv T hT ↦ ?_, fun v hv T hT ↦ ?_⟩
    · rcases hv with rfl | rfl
      · have hsub : T ⊆ {expHidden3} := fun x hx ↦ by
          have hx' := ((isForwardStable_def _ _ _).mp hT).1 hx
          rw [pureAncestors_expHidden3] at hx'; simpa using hx'
        rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp
      · rcases (isForwardStable_expHidden4_iff (T : Set _)).mp hT with h | h | h | h
        · rw [Finset.coe_eq_empty.mp h, Finset.sum_empty]
        · rw [Finset.coe_eq_singleton.mp h, Finset.sum_singleton, expBalance_4]; norm_num
        · have hpair : T = {expHidden3, expHidden4} := Finset.coe_injective (by simpa using h)
          rw [hpair, Finset.sum_pair h34, expBalance_3, expBalance_4]; norm_num
        · have hall : T = {expHidden2, expHidden3, expHidden4} :=
            Finset.coe_injective (by simpa using h)
          rw [hall, huniv, sum_expBalance_univ]; linarith
    · rw [Set.mem_singleton_iff] at hv; subst hv
      have hsub : T ⊆ {expHidden2} := fun x hx ↦ by
        have hx' := ((isBackwardStable_def _ _ _).mp hT).1 hx
        rw [pureDescendants_expHidden2] at hx'; simpa using hx'
      rcases Finset.subset_singleton_iff.mp hsub with rfl | rfl <;> simp [hhi]

/-- At `θe = √3`, `invariantSet expDAG (expBalance (Real.sqrt 3))` is connected (`L415`). -/
theorem isConnected_invariantSet_expDAG_sqrt_three :
    IsConnected (invariantSet expDAG (expBalance (Real.sqrt 3))) := by
  rw [isConnected_invariantSet_expDAG_iff, Real.sq_sqrt (by norm_num)]; norm_num

/-- At `θe = 1`, `invariantSet expDAG (expBalance 1)` is disconnected (`L412–415`). -/
theorem not_isConnected_invariantSet_expDAG_one :
    ¬ IsConnected (invariantSet expDAG (expBalance 1)) := by
  rw [isConnected_invariantSet_expDAG_iff]; norm_num

/-- Summing the three hidden-node balance equations in `expDAG` cancels internal edges `(2,3)`,
`(2,4)`, `(3,4)` and gives `2 - θe^2 ≤ θ_{(4,5)}^2`. -/
theorem sq_sub_ge_of_mem_invariantSet_expDAG {θe : ℝ} {θ : Edge expDAG → ℝ}
    (hθ : θ ∈ invariantSet expDAG (expBalance θe)) : 2 - θe ^ 2 ≤ θ expEdge45 ^ 2 := by
  rw [mem_invariantSet_iff_neuronInner] at hθ
  have h2 := hθ expHidden2; have h3 := hθ expHidden3; have h4 := hθ expHidden4
  rw [exp_neuronInner_2, expBalance_2] at h2; rw [exp_neuronInner_3, expBalance_3] at h3
  rw [exp_neuronInner_4, expBalance_4] at h4
  linarith [sq_nonneg (θ expEdge03), sq_nonneg (θ expEdge12)]

/-- Whenever `θe ^ 2 < 2`, the bottleneck output weight `θ_{(4,5)}` cannot vanish anywhere on
`invariantSet expDAG (expBalance θe)`. -/
theorem expEdge45_ne_zero_of_mem_invariantSet {θe : ℝ} (hlt : θe ^ 2 < 2)
    {θ : Edge expDAG → ℝ} (hθ : θ ∈ invariantSet expDAG (expBalance θe)) :
    θ expEdge45 ≠ 0 := fun hzero ↦ by
  have hge := sq_sub_ge_of_mem_invariantSet_expDAG hθ; rw [hzero] at hge; linarith

/-- **Sign-barrier obstruction (`L413–415`)**: when `θe ^ 2 < 2`, no continuous path inside
`invariantSet expDAG (expBalance θe)` joins a configuration with `0 < θ_{(4,5)}` to one with
`θ'_{(4,5)} < 0`. -/
theorem not_joinedIn_opposite_sign_expDAG {θe : ℝ} (hlt : θe ^ 2 < 2)
    {θ θ' : Edge expDAG → ℝ} (hpos : 0 < θ expEdge45) (hneg : θ' expEdge45 < 0) :
    ¬ JoinedIn (invariantSet expDAG (expBalance θe)) θ θ' := by
  rintro ⟨γ, hγ⟩
  have himg : IsPreconnected ((fun t : unitInterval ↦ γ t expEdge45) '' Set.univ) :=
    (isPreconnected_univ (α := unitInterval)).image _
      ((continuous_apply expEdge45).comp γ.continuous).continuousOn
  have hiv : (0 : ℝ) ∈ Set.Icc (γ 1 expEdge45) (γ 0 expEdge45) := by
    simp only [Path.target, Path.source, Set.mem_Icc]; exact ⟨hneg.le, hpos.le⟩
  obtain ⟨t, -, ht⟩ :=
    himg.Icc_subset ⟨1, Set.mem_univ _, rfl⟩ ⟨0, Set.mem_univ _, rfl⟩ hiv
  exact expEdge45_ne_zero_of_mem_invariantSet hlt (hγ t) ht

private lemma preact_expDAG_eq (σ : ℝ → ℝ) (θ : Edge expDAG → ℝ)
    (x : {v : Fin 6 // v ∈ expDAG.inputs} → ℝ) :
    preact expDAG σ θ x 2 = θ expEdge12 * evalNode expDAG σ θ x 1 ∧
    preact expDAG σ θ x 3 =
      θ expEdge03 * evalNode expDAG σ θ x 0 + θ expEdge23 * evalNode expDAG σ θ x 2 ∧
    preact expDAG σ θ x 4 =
      θ expEdge24 * evalNode expDAG σ θ x 2 + θ expEdge34 * evalNode expDAG σ θ x 3 ∧
    preact expDAG σ θ x 5 = θ expEdge45 * evalNode expDAG σ θ x 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> · rw [preact_eq_sum_edge, sum_expEdge]; simp

/-- Whenever `0 ≤ θ_{(4,5)}`, the ReLU output `forwardMap expDAG relu θ x 5` is nonnegative for
every input `x`. -/
theorem forwardMap_expDAG_relu_nonneg {θ : Edge expDAG → ℝ} (hpos : 0 ≤ θ expEdge45)
    (x : {v : Fin 6 // v ∈ expDAG.inputs} → ℝ) :
    0 ≤ forwardMap expDAG relu θ x ⟨5, by simp⟩ := by
  rw [forwardMap_apply, (preact_expDAG_eq relu θ x).2.2.2,
    evalNode_of_mem_hidden expDAG relu θ x (v := 4) (by simp) (by simp)]
  exact mul_nonneg hpos (relu_nonneg _)

/-- **Learning obstruction at `θe = 1` (`L413–415`)**: every parameter configuration `θ` reachable
from `expInitWeights 1` by a continuous path inside `invariantSet expDAG (expBalance 1)` preserves
`0 < θ_{(4,5)}` and therefore cannot represent `-(x₁ + x₂)` on inputs with `0 < x₁ + x₂`. -/
theorem forwardMap_expDAG_relu_ne_neg_sum_of_joinedIn {θ : Edge expDAG → ℝ}
    (hjoin : JoinedIn (invariantSet expDAG (expBalance 1)) (expInitWeights 1) θ)
    (x : {v : Fin 6 // v ∈ expDAG.inputs} → ℝ)
    (hx : 0 < x ⟨0, by simp⟩ + x ⟨1, by simp⟩) :
    forwardMap expDAG relu θ x ⟨5, by simp⟩ ≠ -(x ⟨0, by simp⟩ + x ⟨1, by simp⟩) := by
  have h45_pos : 0 < θ expEdge45 := by
    by_contra hle; rw [not_lt] at hle
    rcases lt_or_eq_of_le hle with hneg | hzero
    · exact not_joinedIn_opposite_sign_expDAG (θe := 1) (by norm_num)
        (by rw [expInitWeights_45]; positivity) hneg hjoin
    · exact expEdge45_ne_zero_of_mem_invariantSet (θe := 1) (by norm_num)
        (JoinedIn.target_mem hjoin) hzero
  linarith [forwardMap_expDAG_relu_nonneg h45_pos.le x]

/-- At `θe = √3`, the invariant set is path-connected and contains a parameter vector reachable
from `expInitWeights (Real.sqrt 3)` that realizes `-(x₁ + x₂)` on all nonnegative inputs. -/
theorem exists_joinedIn_expDAG_sqrt_three_realizing_neg_sum :
    ∃ θ ∈ invariantSet expDAG (expBalance (Real.sqrt 3)),
      JoinedIn (invariantSet expDAG (expBalance (Real.sqrt 3)))
        (expInitWeights (Real.sqrt 3)) θ ∧
      ∀ x : {v : Fin 6 // v ∈ expDAG.inputs} → ℝ,
        0 ≤ x ⟨0, by simp⟩ → 0 ≤ x ⟨1, by simp⟩ →
          forwardMap expDAG relu θ x ⟨5, by simp⟩ = -(x ⟨0, by simp⟩ + x ⟨1, by simp⟩) := by
  let g : ℝ → ℝ := fun α ↦
    (3 + Real.sqrt (9 + 4 / α ^ 2)) / 2 + (-1 + Real.sqrt (1 + 4 / α ^ 2)) / 2 - (3 + α ^ 2)
  have hg_cont : ContinuousOn g (Set.Icc (1 / 2 : ℝ) 1) := by
    have hdiv : ContinuousOn (fun α : ℝ ↦ 4 / α ^ 2) (Set.Icc (1 / 2) 1) :=
      continuousOn_const.div (continuous_pow 2).continuousOn
        fun x hx ↦ pow_ne_zero 2 (by linarith [hx.1])
    exact (((continuousOn_const.add (hdiv.const_add 9).sqrt).div_const 2).add
      ((continuousOn_const.add (hdiv.const_add 1).sqrt).div_const 2)).sub
      (continuousOn_const.add (continuous_pow 2).continuousOn)
  have hg_half : 0 ≤ g (1 / 2) := by
    have h17 : (4 : ℝ) ≤ Real.sqrt 17 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4) ▸ Real.sqrt_le_sqrt (by norm_num)
    have h25 : Real.sqrt 25 = 5 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    dsimp [g]; norm_num; rw [h25]; linarith
  have hg_one : g 1 ≤ 0 := by
    have h13 : Real.sqrt 13 < 3.61 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3.61) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h5 : Real.sqrt 5 < 2.24 :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.24) ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp [g]; norm_num; linarith
  obtain ⟨α, hαIcc, hα0⟩ :=
    intermediate_value_Icc' (by norm_num : (1 / 2 : ℝ) ≤ 1) hg_cont ⟨hg_one, hg_half⟩
  have hα_pos : 0 < α := by linarith [hαIcc.1]
  have h4α_pos : 0 < 4 / α ^ 2 := div_pos (by norm_num) (sq_pos_of_pos hα_pos)
  let u₂ : ℝ := (3 + Real.sqrt (9 + 4 / α ^ 2)) / 2
  let u₃ : ℝ := (-1 + Real.sqrt (1 + 4 / α ^ 2)) / 2
  have hu₂_pos : 3 < u₂ := by
    have hgt : 3 < Real.sqrt (9 + 4 / α ^ 2) :=
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3) ▸ Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    dsimp [u₂]; linarith
  have hu₃_pos : 0 < u₃ := by
    have hgt : 1 < Real.sqrt (1 + 4 / α ^ 2) := by
      conv_lhs => rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    dsimp [u₃]; linarith
  have hu₂_eq : u₂ ^ 2 - 3 * u₂ = 1 / α ^ 2 := by
    have h : u₂ ^ 2 - 3 * u₂ = (Real.sqrt (9 + 4 / α ^ 2) ^ 2 - 9) / 4 := by dsimp [u₂]; ring
    rw [h, Real.sq_sqrt (by linarith)]; ring
  have hu₃_eq : u₃ ^ 2 + u₃ = 1 / α ^ 2 := by
    have h : u₃ ^ 2 + u₃ = (Real.sqrt (1 + 4 / α ^ 2) ^ 2 - 1) / 4 := by dsimp [u₃]; ring
    rw [h, Real.sq_sqrt (by linarith)]; ring
  have hsum_u : u₂ + u₃ = 3 + α ^ 2 := by dsimp [g] at hα0; dsimp [u₂, u₃]; linarith
  let w24 := Real.sqrt u₂; let w34 := Real.sqrt u₃
  have hw24_pos : 0 < w24 := Real.sqrt_pos.mpr (by linarith)
  have hw34_pos : 0 < w34 := Real.sqrt_pos.mpr hu₃_pos
  let w12 := 1 / (α * w24); let w03 := 1 / (α * w34)
  let θ : Edge expDAG → ℝ := fun e ↦
    if e.src = 0 then w03 else if e.src = 1 then w12
    else if e.src = 2 ∧ e.dst = 3 then 0 else if e.src = 2 then w24
    else if e.src = 3 then w34 else -α
  have hw24_sq : w24 ^ 2 = u₂ := Real.sq_sqrt (by linarith)
  have hw34_sq : w34 ^ 2 = u₃ := Real.sq_sqrt hu₃_pos.le
  have hw12_sq : w12 ^ 2 = u₂ - 3 := by
    have h2 : u₂ - 3 = 1 / (α ^ 2 * u₂) := (eq_div_iff (by positivity)).mpr <| by
      calc (u₂ - 3) * (α ^ 2 * u₂) = α ^ 2 * (u₂ ^ 2 - 3 * u₂) := by ring
        _ = α ^ 2 * (1 / α ^ 2) := by rw [hu₂_eq]
        _ = 1 := mul_one_div_cancel (pow_ne_zero 2 hα_pos.ne')
    dsimp [w12]; rw [div_pow, one_pow, mul_pow, hw24_sq, h2]
  have hw03_sq : w03 ^ 2 = u₃ + 1 := by
    have h2 : u₃ + 1 = 1 / (α ^ 2 * u₃) := (eq_div_iff (by positivity)).mpr <| by
      calc (u₃ + 1) * (α ^ 2 * u₃) = α ^ 2 * (u₃ ^ 2 + u₃) := by ring
        _ = α ^ 2 * (1 / α ^ 2) := by rw [hu₃_eq]
        _ = 1 := mul_one_div_cancel (pow_ne_zero 2 hα_pos.ne')
    dsimp [w03]; rw [div_pow, one_pow, mul_pow, hw34_sq, h2]
  have hθ03 : θ expEdge03 = w03 := by simp [θ]
  have hθ12 : θ expEdge12 = w12 := by simp [θ]
  have hθ23 : θ expEdge23 = 0 := by simp [θ]
  have hθ24 : θ expEdge24 = w24 := by simp [θ]
  have hθ34 : θ expEdge34 = w34 := by simp [θ]
  have hθ45 : θ expEdge45 = -α := by simp [θ]
  have hmem : θ ∈ invariantSet expDAG (expBalance (Real.sqrt 3)) := by
    rw [mem_invariantSet_iff_neuronInner]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    intro v; rcases expHidden_cases v with rfl | rfl | rfl
    · rw [exp_neuronInner_2, expBalance_2, hsq3, hθ12, hθ23, hθ24, hw12_sq, hw24_sq]; ring
    · rw [exp_neuronInner_3, expBalance_3, hθ03, hθ23, hθ34, hw03_sq, hw34_sq]; ring
    · rw [exp_neuronInner_4, expBalance_4, hθ24, hθ34, hθ45, hw24_sq, hw34_sq]; linarith
  have hpc : IsPathConnected (invariantSet expDAG (expBalance (Real.sqrt 3))) :=
    (isPathConnected_invariantSet_iff_isConnected _ _).mpr
      isConnected_invariantSet_expDAG_sqrt_three
  refine ⟨θ, hmem, hpc.joinedIn _ (expInitWeights_mem_invariantSet _) _ hmem, fun x hx0 hx1 ↦ ?_⟩
  have hw12_nn : 0 ≤ w12 := div_nonneg zero_le_one (mul_nonneg hα_pos.le hw24_pos.le)
  have hw03_nn : 0 ≤ w03 := div_nonneg zero_le_one (mul_nonneg hα_pos.le hw34_pos.le)
  have h2_eval : evalNode expDAG relu θ x 2 = w12 * x ⟨1, by simp⟩ := by
    rw [evalNode_of_mem_hidden expDAG relu θ x (v := 2) (by simp) (by simp),
      (preact_expDAG_eq relu θ x).1, evalNode_of_mem_inputs expDAG relu θ x (v := 1) (by simp),
      hθ12]; exact relu_of_nonneg (mul_nonneg hw12_nn hx1)
  have h3_eval : evalNode expDAG relu θ x 3 = w03 * x ⟨0, by simp⟩ := by
    rw [evalNode_of_mem_hidden expDAG relu θ x (v := 3) (by simp) (by simp),
      (preact_expDAG_eq relu θ x).2.1, evalNode_of_mem_inputs expDAG relu θ x (v := 0) (by simp),
      hθ03, hθ23, zero_mul, add_zero]; exact relu_of_nonneg (mul_nonneg hw03_nn hx0)
  have h4_eval : evalNode expDAG relu θ x 4 =
      w24 * (w12 * x ⟨1, by simp⟩) + w34 * (w03 * x ⟨0, by simp⟩) := by
    rw [evalNode_of_mem_hidden expDAG relu θ x (v := 4) (by simp) (by simp),
      (preact_expDAG_eq relu θ x).2.2.1, h2_eval, h3_eval, hθ24, hθ34]
    exact relu_of_nonneg (add_nonneg (mul_nonneg hw24_pos.le (mul_nonneg hw12_nn hx1))
      (mul_nonneg hw34_pos.le (mul_nonneg hw03_nn hx0)))
  rw [forwardMap_apply, (preact_expDAG_eq relu θ x).2.2.2, h4_eval, hθ45]
  have hc1 : -α * (w24 * w12) = -1 := by dsimp [w12]; field_simp [hα_pos.ne', hw24_pos.ne']
  have hc0 : -α * (w34 * w03) = -1 := by dsimp [w03]; field_simp [hα_pos.ne', hw34_pos.ne']
  calc -α * (w24 * (w12 * x ⟨1, by simp⟩) + w34 * (w03 * x ⟨0, by simp⟩))
      = (-α * (w24 * w12)) * x ⟨1, by simp⟩ + (-α * (w34 * w03)) * x ⟨0, by simp⟩ := by ring
    _ = -(x ⟨0, by simp⟩ + x ⟨1, by simp⟩) := by rw [hc1, hc0]; ring

end Sec32ExperimentDAG

end Papers.arxiv_2602_00693
