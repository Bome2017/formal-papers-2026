module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende, David Engström,
   Yassine Ghannane, Duri Andrea Janett, Artur Riazanov, "Average-Case Hardness of
   Binary-Encoded Clique in Proof and Communication Complexity", arXiv:2605.10941,
   https://arxiv.org/abs/2605.10941. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10941.RandCommCounterexamples
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.2 (Part 2) & Theorem 1.3: Randomized Communication Lower Bounds

This module proves Theorem 6.2 (`thm:CC-lowerbound`), Theorem 6.1 (`thm:rand-comm-lb`),
Theorem 1.3 (`thm:Comm-informal`), and the compiling counterexample `not_CC_lowerbound_one_sided` to
literal one-sided Theorem 6.2.

## Main results

* `Papers.arxiv_2605_10941.det_uniform_success_le`, `Papers.arxiv_2605_10941.thm_CC_lowerbound`
  (`thm:CC-lowerbound`): `Ω(√(n^0.45 / s))` randomized communication lower bound on symmetrically
  `s`-almost-complete graphs.
* `Papers.arxiv_2605_10941.not_CC_lowerbound_one_sided`: refutes literal one-sided Theorem 6.2 on
  `badOneSidedGraph h` via an explicit deterministic protocol of cost `5 * h + 2`.
* `Papers.arxiv_2605_10941.thm_rand_comm_lb` (`thm:rand-comm-lb`): average-case randomized
  communication lower bound on `G(n, p, k)`.
* `Papers.arxiv_2605_10941.thm_Comm_informal` (`thm:Comm-informal`): Theorem 1.3 for
  `bCliqueCommRel G` on `G(N, p)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_10941

open scoped BigOperators
open Finset Filter Topology Cslib.Communication Cslib.Communication.Lifting Cslib.Probability

section Theorem62

theorem det_uniform_success_le {k h : ℕ}
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s : ℝ}
    (hG : IsSymAlmostComplete G s) (hs0 : 0 ≤ s)
    (P : Protocol (Fin k → Fin h → Bool) (Fin k → Fin h → Bool)
      ((Fin k × (Fin (2 * h) → Bool)) × (Fin k × (Fin (2 * h) → Bool))))
    {ε_c : ℝ} (hεc : 0 < ε_c) {d : ℕ}
    (hd : 3 * (P.depth : ℝ) ≤ (1 / 20 : ℝ) * ε_c * (d : ℝ)) :
    let ν : PMF ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool)) :=
      Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty
    1 - P.distributionalError ν (bCliqueBlockCommRel G) ≤
      ε_c + (1 + (d : ℝ) ^ 2) * (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) := by
  classical
  intro ν
  set m : ℕ := k * h
  let P' : Protocol (Fin m → Fin 2) (Fin m → Fin 2)
      ((Fin k × (Fin (2 * h) → Bool)) × (Fin k × (Fin (2 * h) → Bool))) :=
    P.comap (blockHalfEquiv k h).symm (blockHalfEquiv k h).symm
  have hdepth' : P'.depth = P.depth := Protocol.depth_comap ..
  have hd' : 3 * (P'.depth : ℝ) ≤ (1 - (19 / 20 : ℝ)) * ε_c * (d : ℝ) := by
    rw [hdepth']; linarith
  obtain ⟨T, hTX, hTY, hTI, hTJ, hTV, htail⟩ :=
    thm_ggjl_cleanup (γ := 19 / 20) (by norm_num) hεc P' hd'
  -- Express `1 - err(P)` as `(#succ) / (2^m)^2` over `(Fin m → Fin 2) × (Fin m → Fin 2)`.
  let U : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)) := Finset.univ
  have hU_card : (U.card : ℝ) = ((2 : ℝ) ^ m) ^ 2 := by
    simp only [U, Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Finset.prod_const,
      Fintype.card_fin]
    push_cast; ring
  have hU_pos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ 2 := by positivity
  let succSet : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)) :=
    U.filter fun p ↦ bCliqueBlockCommRel G ((blockHalfEquiv k h).symm p.1)
      ((blockHalfEquiv k h).symm p.2) (P'.run p.1 p.2)
  have hsucc_eq : 1 - P.distributionalError ν (bCliqueBlockCommRel G) =
      (succSet.card : ℝ) / ((2 : ℝ) ^ m) ^ 2 := by
    have herr : P.distributionalError ν (bCliqueBlockCommRel G) =
        ((Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
          ¬ bCliqueBlockCommRel G q.1 q.2 (P.run q.1 q.2)).card : ℝ) /
          ((Finset.univ : Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card : ℝ) := by
      simp only [Protocol.distributionalError, Cslib.Probability.PMF.errorProb, ν]
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
      rfl
    have hcard_eq : (Finset.univ : Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card =
        U.card := by
      simp only [U, Finset.card_univ]
      exact Fintype.card_congr (Equiv.prodCongr (blockHalfEquiv k h) (blockHalfEquiv k h))
    have hcompl : (Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
          ¬ bCliqueBlockCommRel G q.1 q.2 (P.run q.1 q.2)).card + succSet.card = U.card := by
      have hsucc_bij : succSet.card =
          (Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
            bCliqueBlockCommRel G q.1 q.2 (P.run q.1 q.2)).card := by
        refine Finset.card_bij
          (fun p _ ↦ ((blockHalfEquiv k h).symm p.1, (blockHalfEquiv k h).symm p.2)) ?_ ?_ ?_
        · intro p hp
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
            simpa [P', Protocol.run_comap] using (Finset.mem_filter.1 hp).2⟩
        · intro p₁ _ p₂ _ heq
          rcases Prod.mk.inj heq with ⟨h1, h2⟩
          exact Prod.ext ((blockHalfEquiv k h).symm.injective h1)
            ((blockHalfEquiv k h).symm.injective h2)
        · intro q hq
          refine ⟨(blockHalfEquiv k h q.1, blockHalfEquiv k h q.2),
            Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩,
            Prod.ext ((blockHalfEquiv k h).symm_apply_apply _)
              ((blockHalfEquiv k h).symm_apply_apply _)⟩
          simpa [P', Protocol.run_comap] using (Finset.mem_filter.1 hq).2
      rw [hsucc_bij, ← hcard_eq, add_comm]
      have hdisj : Disjoint
          (Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
            bCliqueBlockCommRel G q.1 q.2 (P.run q.1 q.2))
          (Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
            ¬ bCliqueBlockCommRel G q.1 q.2 (P.run q.1 q.2)) :=
        Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
      have hunion :
          (Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
            bCliqueBlockCommRel G q.1 q.2 (P.run q.1 q.2)) ∪
          (Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
            ¬ bCliqueBlockCommRel G q.1 q.2 (P.run q.1 q.2)) = Finset.univ := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact em _
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    rw [herr, hcard_eq, hU_card]
    have hcr : ((Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
          ¬ bCliqueBlockCommRel G q.1 q.2 (P.run q.1 q.2)).card : ℝ) + (succSet.card : ℝ) =
        ((2 : ℝ) ^ m) ^ 2 := by
      rw [← hU_card]; exact_mod_cast hcompl
    field_simp [hU_pos.ne']
    linarith
  rw [hsucc_eq, div_le_iff₀ hU_pos]
  -- Partition `succSet` across the leaves of `T`:
  -- (A) heavy leaves (`|I| + |J| > d`),
  -- (B) good safe leaves (`|I| + |J| ≤ d` and `{a, b} ⊈ D_ℓ`),
  -- (C) good dangerous leaves (`|I| + |J| ≤ d` and `{a, b} ⊆ D_ℓ`).
  have hsucc_sum : (succSet.card : ℝ) ≤
      (T.leaves.map fun ℓ ↦ (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum := by
    have hcov : succSet ⊆ (T.leaves.map fun ℓ ↦ (ℓ.X ×ˢ ℓ.Y).filter (· ∈ succSet)).foldr
        (· ∪ ·) ∅ := by
      intro ⟨x, y⟩ hp
      obtain ⟨ℓ, hℓ, hxℓ, hyℓ⟩ := T.exists_leaf_mem hTV x (hTX.symm ▸ Finset.mem_univ _)
        y (hTY.symm ▸ Finset.mem_univ _)
      have hfold : ∀ (L : List (SubcubeLeaf m _)), ℓ ∈ L →
          (x, y) ∈ (L.map fun ℓ' ↦ (ℓ'.X ×ˢ ℓ'.Y).filter (· ∈ succSet)).foldr (· ∪ ·) ∅ := by
        intro L hL
        induction L with
        | nil => cases hL
        | cons ℓ' L' ih =>
          simp only [List.map_cons, List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.1 hL with rfl | hmem
          · left; exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hxℓ, hyℓ⟩, hp⟩
          · right; exact ih hmem
      exact hfold T.leaves hℓ
    have hfold_le : ∀ (L : List (Finset ((Fin m → Fin 2) × (Fin m → Fin 2)))),
        ((L.foldr (· ∪ ·) (∅ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)))).card : ℝ) ≤
          (L.map fun A ↦ (A.card : ℝ)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons A L' ih =>
        simp only [List.foldr_cons, List.map_cons, List.sum_cons]
        have h1 : ((A ∪ L'.foldr (· ∪ ·)
              (∅ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)))).card : ℝ) ≤
            (A.card : ℝ) + ((L'.foldr (· ∪ ·)
              (∅ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)))).card : ℝ) := by
          exact_mod_cast Finset.card_union_le A _
        linarith
    have h1 : (succSet.card : ℝ) ≤
        (((T.leaves.map fun ℓ ↦ (ℓ.X ×ˢ ℓ.Y).filter (· ∈ succSet)).foldr (· ∪ ·)
          (∅ : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)))).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hcov
    have h2 := hfold_le (T.leaves.map fun ℓ ↦ (ℓ.X ×ˢ ℓ.Y).filter (· ∈ succSet))
    rw [List.map_map] at h2
    exact h1.trans h2
  -- Split `T.leaves` into heavy, good-safe, and good-dangerous leaves.
  let O := (Fin k × (Fin (2 * h) → Bool)) × (Fin k × (Fin (2 * h) → Bool))
  let isHeavy (ℓ : SubcubeLeaf m O) : Bool := decide (d < ℓ.I.card + ℓ.J.card)
  let isDang (ℓ : SubcubeLeaf m O) : Bool :=
    decide (ℓ.I.card + ℓ.J.card ≤ d ∧ ℓ.out.1.1 ≠ ℓ.out.2.1 ∧
      ℓ.out.1.1 ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J ∧ ℓ.out.2.1 ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J)
  let isSafe (ℓ : SubcubeLeaf m O) : Bool :=
    decide (ℓ.I.card + ℓ.J.card ≤ d ∧ ℓ.out.1.1 ≠ ℓ.out.2.1 ∧
      ¬ (ℓ.out.1.1 ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J ∧ ℓ.out.2.1 ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J))
  have hsplit3 : (T.leaves.map fun ℓ ↦ (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum ≤
      ((T.leaves.filter isHeavy).map fun ℓ ↦ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum +
      ((T.leaves.filter isSafe).map fun ℓ ↦
        (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum +
      ((T.leaves.filter isDang).map fun ℓ ↦
        (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum := by
    have hle : ∀ L : List (SubcubeLeaf m O), (∀ ℓ ∈ L, ℓ ∈ T.leaves) →
        (L.map fun ℓ ↦ (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum ≤
        ((L.filter isHeavy).map fun ℓ ↦ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum +
        ((L.filter isSafe).map fun ℓ ↦
          (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum +
        ((L.filter isDang).map fun ℓ ↦
          (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons ℓ L' ih =>
        intro hL
        have ih' := ih fun ℓ' hℓ' ↦ hL ℓ' (List.mem_cons_of_mem _ hℓ')
        have hℓ_prop := T.valid_leaf_props hTV ℓ (hL ℓ (List.mem_cons_self ..))
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases hh : d < ℓ.I.card + ℓ.J.card
        · have hH : isHeavy ℓ = true := decide_eq_true hh
          have hS : isSafe ℓ = false := decide_eq_false (by omega)
          have hD : isDang ℓ = false := decide_eq_false (by omega)
          simp only [hH, hS, hD, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
          have hcard : (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ) ≤
              (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ) := by
            have := Finset.card_filter_le (ℓ.X ×ˢ ℓ.Y) (· ∈ succSet)
            rw [Finset.card_product] at this
            exact_mod_cast this
          linarith
        · have hle_d : ℓ.I.card + ℓ.J.card ≤ d := Nat.le_of_not_lt hh
          have hH : isHeavy ℓ = false := decide_eq_false hh
          by_cases hne : ℓ.out.1.1 ≠ ℓ.out.2.1
          · by_cases hdang : ℓ.out.1.1 ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J ∧
                ℓ.out.2.1 ∈ blocksOf ℓ.I ∪ blocksOf ℓ.J
            · have hS : isSafe ℓ = false := decide_eq_false (fun h ↦ h.2.2 hdang)
              have hD : isDang ℓ = true := decide_eq_true ⟨hle_d, hne, hdang.1, hdang.2⟩
              simp only [hH, hS, hD, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
              linarith
            · have hS : isSafe ℓ = true := decide_eq_true ⟨hle_d, hne, hdang⟩
              have hD : isDang ℓ = false := decide_eq_false (fun h ↦ hdang ⟨h.2.2.1, h.2.2.2⟩)
              simp only [hH, hS, hD, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.sum_cons]
              linarith
          · -- `ℓ.out.1.1 = ℓ.out.2.1`: no `(x, y) ∈ ℓ.X × ℓ.Y` can satisfy `bCliqueBlockCommRel`.
            push Not at hne
            have hS : isSafe ℓ = false := decide_eq_false (fun h ↦ h.2.1 hne)
            have hD : isDang ℓ = false := decide_eq_false (fun h ↦ h.2.1 hne)
            simp only [hH, hS, hD, ↓reduceIte, Bool.false_eq_true]
            have hemp : ((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro ⟨x, y⟩ hxy hsucc
              rcases Finset.mem_product.1 hxy with ⟨hx, hy⟩
              have hrel := (Finset.mem_filter.1 hsucc).2
              rw [hℓ_prop.2.2.2.2.2 x hx y hy] at hrel
              exact hrel.1 hne
            rw [hemp, Finset.card_empty, Nat.cast_zero]
            linarith
    exact hle T.leaves fun _ h ↦ h
  -- Bound (B): safe leaves via repaired Claim 6.4 (`γ = 0.95`).
  have hsafe_bd : ((T.leaves.filter isSafe).map fun ℓ ↦
      (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum ≤
      (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) * ((2 : ℝ) ^ m) ^ 2 := by
    have h1 : ((T.leaves.filter isSafe).map fun ℓ ↦
        (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum ≤
        (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
          ((T.leaves.filter isSafe).map fun ℓ ↦ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum := by
      have hleaf : ∀ ℓ ∈ T.leaves.filter isSafe,
          (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ) ≤
          (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) * ((ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)) := by
        intro ℓ hℓ
        rcases List.mem_filter.1 hℓ with ⟨hℓT, hℓS⟩
        rcases of_decide_eq_true hℓS with ⟨_, hne, hnsafe⟩
        have hprops := T.valid_leaf_props hTV ℓ hℓT
        have hsub : ((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet) ⊆
            (ℓ.X ×ˢ ℓ.Y).filter fun p ↦
              ¬ G.Adj
                (mkHalfVertex ℓ.out.1.1 (decodeBlock p.1 ℓ.out.1.1) (decodeBlock p.2 ℓ.out.1.1))
                (mkHalfVertex ℓ.out.2.1 (decodeBlock p.1 ℓ.out.2.1)
                  (decodeBlock p.2 ℓ.out.2.1)) := by
          intro ⟨x, y⟩ hp
          rcases Finset.mem_filter.1 hp with ⟨hxy, hsucc⟩
          rcases Finset.mem_product.1 hxy with ⟨hx, hy⟩
          have hrel := (Finset.mem_filter.1 hsucc).2
          rw [hprops.2.2.2.2.2 x hx y hy] at hrel
          refine Finset.mem_filter.2 ⟨hxy, ?_⟩
          rcases hrel with ⟨_, h1, h2, hnadj⟩
          simp_rw [decodeBlock_eq]
          rwa [← h1, ← h2]
        have hle1 : (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ) ≤
            (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦
              ¬ G.Adj
                (mkHalfVertex ℓ.out.1.1 (decodeBlock p.1 ℓ.out.1.1) (decodeBlock p.2 ℓ.out.1.1))
                (mkHalfVertex ℓ.out.2.1 (decodeBlock p.1 ℓ.out.2.1)
                  (decodeBlock p.2 ℓ.out.2.1))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
        have h64 := claim_some_unfixed hG hs0 ℓ hprops.1 hne hnsafe
        linarith
      have hgen : ∀ L : List (SubcubeLeaf m O),
          (∀ ℓ ∈ L, (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ) ≤
            (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) * ((ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ))) →
          (L.map fun ℓ ↦ (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum ≤
          (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
            (L.map fun ℓ ↦ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum := by
        intro L
        induction L with
        | nil => intro _; simp
        | cons ℓ L' ih =>
          intro hL
          simp only [List.map_cons, List.sum_cons, mul_add]
          exact add_le_add (hL ℓ (List.mem_cons_self ..))
            (ih fun ℓ' hℓ' ↦ hL ℓ' (List.mem_cons_of_mem _ hℓ'))
      exact hgen (T.leaves.filter isSafe) hleaf
    have hmass : ((T.leaves.filter isSafe).map fun ℓ ↦ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum ≤
        ((2 : ℝ) ^ m) ^ 2 := by
      have hpw : (T.leaves.filter isSafe).Pairwise
          (fun ℓ₁ ℓ₂ ↦ Disjoint (ℓ₁.X ×ˢ ℓ₁.Y) (ℓ₂.X ×ˢ ℓ₂.Y)) :=
        (T.leaves_pairwise_disjoint hTV).filter _
      have heq := list_sum_card_eq_sum_indicator U
        ((T.leaves.filter isSafe).map fun ℓ ↦ ℓ.X ×ˢ ℓ.Y)
        (fun _ _ ↦ Finset.subset_univ _)
        (by rw [List.pairwise_map]; exact hpw)
      rw [List.map_map] at heq
      have hmap_eq : ((T.leaves.filter isSafe).map fun ℓ ↦ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)) =
          ((T.leaves.filter isSafe).map fun ℓ ↦ ((ℓ.X ×ˢ ℓ.Y).card : ℝ)) := by
        refine List.map_congr_left fun ℓ _ ↦ ?_
        rw [Finset.card_product, Nat.cast_mul]
      rw [hmap_eq]
      change ((T.leaves.filter isSafe).map ((fun A : Finset _ ↦ (A.card : ℝ)) ∘
        fun ℓ ↦ ℓ.X ×ˢ ℓ.Y)).sum ≤ _
      rw [heq, ← hU_card]
      calc ∑ p ∈ U,
            (if ∃ A ∈ (T.leaves.filter isSafe).map fun ℓ ↦ ℓ.X ×ˢ ℓ.Y, p ∈ A then (1 : ℝ) else 0)
          ≤ ∑ _p ∈ U, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
        _ = (U.card : ℝ) := by simp
    exact h1.trans (mul_le_mul_of_nonneg_left hmass (by positivity))
  -- Bound (C): good dangerous leaves via `firstEntryNodes` + repaired Claim 6.5 (`γ = 0.95`).
  have hdang_bd : ((T.leaves.filter isDang).map fun ℓ ↦
      (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum ≤
      (d : ℝ) ^ 2 * (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) * ((2 : ℝ) ^ m) ^ 2 := by
    -- Each `(x, y)` in a dangerous leaf `ℓ` with output blocks `(a, b)` (`a ≠ b`) lands in a unique
    -- `v ∈ firstEntryNodes a b d T` and satisfies `¬ G.Adj (a, x_a, y_a) (b, x_b, y_b)`.
    let badPairSet (a b : Fin k) : Finset ((Fin m → Fin 2) × (Fin m → Fin 2)) :=
      U.filter fun p ↦
        (∃ v ∈ firstEntryNodes a b d T, p.1 ∈ v.X ∧ p.2 ∈ v.Y) ∧
        ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
          (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))
    have hstep_sum : ((T.leaves.filter isDang).map fun ℓ ↦
        (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum ≤
        ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a, ((badPairSet a b).card : ℝ) := by
      have hpw : (T.leaves.filter isDang).Pairwise
          (fun ℓ₁ ℓ₂ ↦ Disjoint ((ℓ₁.X ×ˢ ℓ₁.Y).filter (· ∈ succSet))
            ((ℓ₂.X ×ˢ ℓ₂.Y).filter (· ∈ succSet))) :=
        ((T.leaves_pairwise_disjoint hTV).filter _).imp fun h ↦
          h.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have heq := list_sum_card_eq_sum_indicator U
        ((T.leaves.filter isDang).map fun ℓ ↦ (ℓ.X ×ˢ ℓ.Y).filter (· ∈ succSet))
        (fun _ _ ↦ Finset.subset_univ _)
        (by rw [List.pairwise_map]; exact hpw)
      rw [List.map_map] at heq
      change ((T.leaves.filter isDang).map ((fun A : Finset _ ↦ (A.card : ℝ)) ∘
        fun ℓ ↦ (ℓ.X ×ˢ ℓ.Y).filter (· ∈ succSet))).sum ≤ _
      rw [heq]
      have hrhs : ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a, ((badPairSet a b).card : ℝ) =
          ∑ p ∈ U, ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
            if p ∈ badPairSet a b then (1 : ℝ) else 0 := by
        have h1 : ∀ a b : Fin k, ((badPairSet a b).card : ℝ) =
            ∑ p ∈ U, if p ∈ badPairSet a b then (1 : ℝ) else 0 := fun a b ↦ by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 (Finset.subset_univ _)]
        simp_rw [h1]
        trans ∑ a : Fin k, ∑ p ∈ U, ∑ b ∈ Finset.univ.erase a,
            if p ∈ badPairSet a b then (1 : ℝ) else 0
        · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      rw [hrhs]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      split_ifs with hmem
      · obtain ⟨_, hA, hpA⟩ := hmem
        rw [List.mem_map] at hA
        obtain ⟨ℓ, hℓ, rfl⟩ := hA
        rcases List.mem_filter.1 hℓ with ⟨hℓT, hℓD⟩
        rcases of_decide_eq_true hℓD with ⟨hℓd, hne, haD, hbD⟩
        rcases Finset.mem_filter.1 hpA with ⟨hpxy, hpsucc⟩
        rcases Finset.mem_product.1 hpxy with ⟨hpx, hpy⟩
        have hprops := T.valid_leaf_props hTV ℓ hℓT
        have hrel := (Finset.mem_filter.1 hpsucc).2
        rw [hprops.2.2.2.2.2 p.1 hpx p.2 hpy] at hrel
        obtain ⟨v, hv, hvX, hvY⟩ := exists_firstEntry_covering_leaf hTV ℓ hℓT hℓd haD hbD
        have hp_bad : p ∈ badPairSet ℓ.out.1.1 ℓ.out.2.1 := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨v, hv, hvX hpx, hvY hpy⟩, ?_⟩
          rcases hrel with ⟨_, h1, h2, hnadj⟩
          simp_rw [decodeBlock_eq]
          rwa [← h1, ← h2]
        have hsingle1 : (if p ∈ badPairSet ℓ.out.1.1 ℓ.out.2.1 then (1 : ℝ) else 0) ≤
            ∑ b ∈ Finset.univ.erase ℓ.out.1.1, if p ∈ badPairSet ℓ.out.1.1 b then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun b ↦ if p ∈ badPairSet ℓ.out.1.1 b then (1 : ℝ) else 0)
            (fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ _⟩)
        have hsingle2 : (∑ b ∈ Finset.univ.erase ℓ.out.1.1,
              if p ∈ badPairSet ℓ.out.1.1 b then (1 : ℝ) else 0) ≤
            ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a, if p ∈ badPairSet a b then (1 : ℝ) else 0 :=
          Finset.single_le_sum
            (f := fun a ↦ ∑ b ∈ Finset.univ.erase a, if p ∈ badPairSet a b then (1 : ℝ) else 0)
            (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num)
            (Finset.mem_univ _)
        simp only [hp_bad, ↓reduceIte] at hsingle1
        exact hsingle1.trans hsingle2
      · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
    -- For each `a ≠ b`, bound `(badPairSet a b).card` by `claim_all_fixed`.
    have hpair_bd : ∀ (a : Fin k), ∀ b ∈ Finset.univ.erase a,
        ((badPairSet a b).card : ℝ) ≤
        (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
          ((firstEntryNodes a b d T).map fun v ↦ (v.X.card : ℝ) * (v.Y.card : ℝ)).sum := by
      intro a b hb
      have hab : a ≠ b := (Finset.mem_erase.1 hb).1.symm
      have hbad_le : ((badPairSet a b).card : ℝ) ≤
          ((firstEntryNodes a b d T).map fun v ↦
            (((v.X ×ˢ v.Y).filter fun p ↦
              ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
                (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))).card : ℝ)).sum := by
        let nonAdjPred : (Fin m → Fin 2) × (Fin m → Fin 2) → Prop := fun p ↦
          ¬ G.Adj (mkHalfVertex a (decodeBlock p.1 a) (decodeBlock p.2 a))
            (mkHalfVertex b (decodeBlock p.1 b) (decodeBlock p.2 b))
        have hpw : (firstEntryNodes a b d T).Pairwise
            (fun v₁ v₂ ↦ Disjoint ((v₁.X ×ˢ v₁.Y).filter nonAdjPred)
              ((v₂.X ×ˢ v₂.Y).filter nonAdjPred)) :=
          (firstEntryNodes_pairwise_disjoint (a := a) (b := b) (d := d) hTV).imp
            fun h ↦ h.mono (Finset.filter_subset nonAdjPred _) (Finset.filter_subset nonAdjPred _)
        have heq := list_sum_card_eq_sum_indicator U
          ((firstEntryNodes a b d T).map fun v ↦ (v.X ×ˢ v.Y).filter nonAdjPred)
          (fun _ _ ↦ Finset.subset_univ _)
          (by rw [List.pairwise_map]; exact hpw)
        rw [List.map_map] at heq
        change _ ≤ ((firstEntryNodes a b d T).map ((fun A : Finset _ ↦ (A.card : ℝ)) ∘
          fun v ↦ (v.X ×ˢ v.Y).filter nonAdjPred)).sum
        rw [heq]
        have h1 : ((badPairSet a b).card : ℝ) =
            ∑ p ∈ U, if p ∈ badPairSet a b then (1 : ℝ) else 0 := by
          rw [Finset.sum_boole, Finset.filter_mem_eq_inter,
            Finset.inter_eq_right.2 (Finset.subset_univ _)]
        rw [h1]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        split_ifs with hp1 hp2
        · exact le_rfl
        · exfalso; apply hp2
          rcases (Finset.mem_filter.1 hp1).2 with ⟨⟨v, hv, hpx, hpy⟩, hnadj⟩
          exact ⟨_, List.mem_map.2 ⟨v, hv, rfl⟩,
            Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hpx, hpy⟩, hnadj⟩⟩
        · norm_num
        · exact le_rfl
      exact hbad_le.trans (claim_all_fixed hG hs0 hTV hTI hTJ d hab)
    -- Double-count the total mass of `firstEntryNodes a b d T` across all `(a, b)`: `≤ d^2 * |U|`.
    have hmass_bd : ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
        ((firstEntryNodes a b d T).map fun v ↦ (v.X.card : ℝ) * (v.Y.card : ℝ)).sum ≤
        (d : ℝ) ^ 2 * ((2 : ℝ) ^ m) ^ 2 := by
      have hterm_eq : ∀ a b : Fin k,
          ((firstEntryNodes a b d T).map fun v ↦ (v.X.card : ℝ) * (v.Y.card : ℝ)).sum =
          ∑ p ∈ U, if ∃ v ∈ firstEntryNodes a b d T, p.1 ∈ v.X ∧ p.2 ∈ v.Y then (1 : ℝ) else 0 := by
        intro a b
        have heq := list_sum_card_eq_sum_indicator U
          ((firstEntryNodes a b d T).map fun v ↦ v.X ×ˢ v.Y)
          (fun _ _ ↦ Finset.subset_univ _)
          (by rw [List.pairwise_map]; exact firstEntryNodes_pairwise_disjoint hTV)
        rw [List.map_map] at heq
        have hmap_eq : ((firstEntryNodes a b d T).map fun v ↦ (v.X.card : ℝ) * (v.Y.card : ℝ)) =
            ((firstEntryNodes a b d T).map fun v ↦ ((v.X ×ˢ v.Y).card : ℝ)) := by
          refine List.map_congr_left fun v _ ↦ by rw [Finset.card_product, Nat.cast_mul]
        rw [hmap_eq]
        change ((firstEntryNodes a b d T).map ((fun A : Finset _ ↦ (A.card : ℝ)) ∘
          fun v ↦ v.X ×ˢ v.Y)).sum = _
        rw [heq]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        simp only [List.mem_map, exists_exists_and_eq_and, Finset.mem_product]
      simp_rw [hterm_eq]
      have hswap : ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
            ∑ p ∈ U, (if ∃ v ∈ firstEntryNodes a b d T, p.1 ∈ v.X ∧ p.2 ∈ v.Y then (1 : ℝ) else 0) =
          ∑ p ∈ U, ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
            if ∃ v ∈ firstEntryNodes a b d T, p.1 ∈ v.X ∧ p.2 ∈ v.Y then (1 : ℝ) else 0 := by
        trans ∑ a : Fin k, ∑ p ∈ U, ∑ b ∈ Finset.univ.erase a,
            if ∃ v ∈ firstEntryNodes a b d T, p.1 ∈ v.X ∧ p.2 ∈ v.Y then (1 : ℝ) else 0
        · exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm
        · exact Finset.sum_comm
      rw [hswap, ← hU_card]
      calc ∑ p ∈ U, ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
              (if ∃ v ∈ firstEntryNodes a b d T, p.1 ∈ v.X ∧ p.2 ∈ v.Y then (1 : ℝ) else 0)
          ≤ ∑ _p ∈ U, (d : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            obtain ⟨Dstar, _, hDcard, hDhit⟩ := exists_active_blocks_le hTV
              (by simp [hTI, hTJ]) p.1 (hTX.symm ▸ Finset.mem_univ _)
              p.2 (hTY.symm ▸ Finset.mem_univ _)
            calc ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
                    (if ∃ v ∈ firstEntryNodes a b d T, p.1 ∈ v.X ∧ p.2 ∈ v.Y then (1 : ℝ) else 0)
                ≤ ∑ a : Fin k, ∑ b : Fin k,
                    if a ∈ Dstar ∧ b ∈ Dstar then (1 : ℝ) else 0 := by
                  refine Finset.sum_le_sum fun a _ ↦ ?_
                  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset a _)
                    fun _ _ _ ↦ by split_ifs <;> norm_num).trans ?_
                  refine Finset.sum_le_sum fun b _ ↦ ?_
                  split_ifs with h1 h2
                  · exact le_rfl
                  · exact absurd (hDhit a b h1) h2
                  · norm_num
                  · exact le_rfl
              _ = (Dstar.card : ℝ) ^ 2 := by
                  rw [← Finset.sum_product', Finset.univ_product_univ, Finset.sum_boole]
                  have hfilt : (Finset.univ.filter fun q : Fin k × Fin k ↦
                      q.1 ∈ Dstar ∧ q.2 ∈ Dstar) = Dstar ×ˢ Dstar := by ext q; simp
                  rw [hfilt, Finset.card_product, Nat.cast_mul, sq]
              _ ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hDcard) 2
        _ = (U.card : ℝ) * (d : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = (d : ℝ) ^ 2 * (U.card : ℝ) := mul_comm _ _
    calc ((T.leaves.filter isDang).map fun ℓ ↦
          (((ℓ.X ×ˢ ℓ.Y).filter fun p ↦ p ∈ succSet).card : ℝ)).sum
        ≤ ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a, ((badPairSet a b).card : ℝ) := hstep_sum
      _ ≤ ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
            (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
              ((firstEntryNodes a b d T).map fun v ↦ (v.X.card : ℝ) * (v.Y.card : ℝ)).sum :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b hb ↦ hpair_bd a b hb
      _ = (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
            ∑ a : Fin k, ∑ b ∈ Finset.univ.erase a,
              ((firstEntryNodes a b d T).map fun v ↦ (v.X.card : ℝ) * (v.Y.card : ℝ)).sum := by
          simp_rw [← Finset.mul_sum]
      _ ≤ (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) * ((d : ℝ) ^ 2 * ((2 : ℝ) ^ m) ^ 2) :=
          mul_le_mul_of_nonneg_left hmass_bd (by positivity)
      _ = (d : ℝ) ^ 2 * (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) * ((2 : ℝ) ^ m) ^ 2 := by ring
  -- Combine all three bounds: heavy (`htail`), safe (`hsafe_bd`), and dangerous (`hdang_bd`).
  have hheavy_eq : ((T.leaves.filter isHeavy).map fun ℓ ↦ (ℓ.X.card : ℝ) * (ℓ.Y.card : ℝ)).sum ≤
      ε_c * ((2 : ℝ) ^ m) ^ 2 := htail
  nlinarith

/-- Any depth-0 deterministic protocol for `bCliqueBlockCommRel G` on `h ≥ 1` has uniform error at
least `3/4` (since a fixed output vertex matches at most a `2^(-2h) ≤ 1/4` fraction of `(x, y)`). -/
private theorem depth_pos_of_distributionalError_lt {k h : ℕ} (hh : 1 ≤ h)
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))}
    (P : Protocol (Fin k → Fin h → Bool) (Fin k → Fin h → Bool)
      ((Fin k × (Fin (2 * h) → Bool)) × (Fin k × (Fin (2 * h) → Bool))))
    {ε : ℝ} (hε : ε < 3 / 4)
    (herr : P.distributionalError
      (Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
      (bCliqueBlockCommRel G) ≤ ε) :
    1 ≤ P.depth := by
  classical
  by_contra h0
  have hd0 : P.depth = 0 := by omega
  cases P with
  | alice _ _ _ => simp [Protocol.depth] at hd0
  | bob _ _ _ => simp [Protocol.depth] at hd0
  | output out =>
    set a : Fin k := out.1.1
    set u_x : Fin h → Bool := (splitHalfEquiv h out.1.2).1
    set u_y : Fin h → Bool := (splitHalfEquiv h out.1.2).2
    let S : Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool)) :=
      Finset.univ.filter fun q ↦ bCliqueBlockCommRel G q.1 q.2 out
    have hS_sub : S ⊆ (Finset.univ.filter fun x : Fin k → Fin h → Bool ↦ x a = u_x) ×ˢ
        (Finset.univ.filter fun y : Fin k → Fin h → Bool ↦ y a = u_y) := by
      intro ⟨x, y⟩ hq
      have hrel := (Finset.mem_filter.1 hq).2
      have h1 : out.1 = mkHalfVertex a (x a) (y a) := hrel.2.1
      have hpair : splitHalfEquiv h out.1.2 = (x a, y a) := by
        have := congrArg (fun v : Fin k × (Fin (2 * h) → Bool) ↦ splitHalfEquiv h v.2) h1
        rwa [splitHalfEquiv_mkHalfVertex] at this
      exact Finset.mem_product.2
        ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (Prod.mk.inj hpair).1.symm⟩,
         Finset.mem_filter.2 ⟨Finset.mem_univ _, (Prod.mk.inj hpair).2.symm⟩⟩
    have hfix_card : ∀ w : Fin h → Bool,
        (Finset.univ.filter fun x : Fin k → Fin h → Bool ↦ x a = w).card * 2 ^ h =
        (Finset.univ : Finset (Fin k → Fin h → Bool)).card := by
      intro w
      let e : {x : Fin k → Fin h → Bool // x a = w} ≃ ({i : Fin k // i ≠ a} → (Fin h → Bool)) :=
        { toFun := fun ⟨x, _⟩ i ↦ x i.1
          invFun := fun f ↦ ⟨fun i ↦ if hi : i = a then w else f ⟨i, hi⟩, by simp⟩
          left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (by
            funext i; by_cases hi : i = a
            · subst hi; simp [hx]
            · simp [hi])
          right_inv := fun f ↦ by funext ⟨i, hi⟩; simp [hi] }
      have h1 : (Finset.univ.filter fun x : Fin k → Fin h → Bool ↦ x a = w).card =
          Fintype.card ({i : Fin k // i ≠ a} → (Fin h → Bool)) := by
        rw [← Fintype.card_subtype]
        exact Fintype.card_congr e
      have h2 : Fintype.card ({i : Fin k // i ≠ a} → (Fin h → Bool)) =
          (2 ^ h) ^ (k - 1) := by
        rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
          show Fintype.card {i : Fin k // i = a} = 1 from Fintype.card_unique,
          Fintype.card_fin, Fintype.card_pi]
        simp
      have h3 : (Finset.univ : Finset (Fin k → Fin h → Bool)).card = (2 ^ h) ^ k := by
        rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_pi]
        simp
      rw [h1, h2, h3, ← pow_succ]
      have hk_pos : 1 ≤ k := Nat.succ_le_of_lt ((Nat.zero_le a.1).trans_lt a.isLt)
      congr 1; omega
    have h4S : 4 * S.card ≤
        (Finset.univ : Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card := by
      have hle := Finset.card_le_card hS_sub
      rw [Finset.card_product] at hle
      have hcard_u : (Finset.univ : Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card =
          ((Finset.univ.filter fun x : Fin k → Fin h → Bool ↦ x a = u_x).card * 2 ^ h) *
          ((Finset.univ.filter fun y : Fin k → Fin h → Bool ↦ y a = u_y).card * 2 ^ h) := by
        rw [hfix_card u_x, hfix_card u_y]
        simp [Finset.card_univ]
      have h2h : 2 ≤ 2 ^ h := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) hh
      calc 4 * S.card
          ≤ 4 * ((Finset.univ.filter fun x : Fin k → Fin h → Bool ↦ x a = u_x).card *
              (Finset.univ.filter fun y : Fin k → Fin h → Bool ↦ y a = u_y).card) :=
            Nat.mul_le_mul_left 4 hle
        _ ≤ (2 ^ h * 2 ^ h) * ((Finset.univ.filter fun x : Fin k → Fin h → Bool ↦ x a = u_x).card *
              (Finset.univ.filter fun y : Fin k → Fin h → Bool ↦ y a = u_y).card) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul h2h h2h)
        _ = (Finset.univ : Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card := by
            rw [hcard_u]; ring
    have herr_eq : (Protocol.output out).distributionalError
        (Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty)
        (bCliqueBlockCommRel G) =
        1 - (S.card : ℝ) /
          ((Finset.univ : Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card : ℝ) := by
      simp only [Protocol.distributionalError, Cslib.Probability.PMF.errorProb, Protocol.run]
      rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFinset_toReal]
      have htot : S.card +
          (Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
            ¬ bCliqueBlockCommRel G q.1 q.2 out).card =
          (Finset.univ : Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card := by
        have hdisj : Disjoint S (Finset.univ.filter fun q ↦ ¬ bCliqueBlockCommRel G q.1 q.2 out) :=
          Finset.disjoint_filter.2 fun _ _ h1 h2 ↦ h2 h1
        have hunion : S ∪ (Finset.univ.filter fun q ↦ ¬ bCliqueBlockCommRel G q.1 q.2 out) =
            Finset.univ := by
          ext q; simp only [S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]; exact em _
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hpos : (0 : ℝ) < ((Finset.univ :
          Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card : ℝ) := by
        exact_mod_cast Finset.univ_nonempty.card_pos
      have htot_r : (S.card : ℝ) +
          ((Finset.univ.filter fun q : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
            ¬ bCliqueBlockCommRel G q.1 q.2 out).card : ℝ) =
          ((Finset.univ : Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card : ℝ) := by
        exact_mod_cast htot
      have hfilt_eq : (Finset.univ.filter fun x : (Fin k → Fin h → Bool) × (Fin k → Fin h → Bool) ↦
          x ∈ {x | ¬ bCliqueBlockCommRel G x.1 x.2 out}) =
          (Finset.univ.filter fun q ↦ ¬ bCliqueBlockCommRel G q.1 q.2 out) := by ext q; simp
      rw [hfilt_eq]
      field_simp [hpos.ne']
      linarith
    rw [herr_eq] at herr
    have hpos : (0 : ℝ) < ((Finset.univ :
        Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card : ℝ) := by
      exact_mod_cast Finset.univ_nonempty.card_pos
    have hdiv : (S.card : ℝ) / ((Finset.univ :
        Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card : ℝ) ≤ 1 / 4 := by
      rw [div_le_iff₀ hpos]
      have h4r : 4 * (S.card : ℝ) ≤ ((Finset.univ :
          Finset ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool))).card : ℝ) := by
        exact_mod_cast h4S
      linarith
    linarith

/-- **Theorem 6.2 (`thm:CC-lowerbound`, `sec-binCliqueRandComm.tex:19-23`, repaired with
`IsSymAlmostComplete` and `γ = 0.95`)**:
For any `h ≥ 1`, `s > 0`, error `0 ≤ ε < 3/4`, and symmetrically `s`-almost-complete graph `G`
over `k` blocks of size `n = 2^(2h)`, every public-coin randomized communication protocol `μ`
solving `bCliqueBlockCommRel G` with error `ε` has cost at least `c(ε) * √(n^0.45 / s)`
(specifically `c(ε) = (1 - ε) * √((1 - ε) / 2) / 122`). In particular, for `ε = 1/3`,
`(1 / 317) * √(n^0.45 / s) ≤ PublicCoin.ecomplexity (1 / 3) (bCliqueBlockCommRel G) univ univ`. -/
theorem thm_CC_lowerbound {k h : ℕ} (hh : 1 ≤ h)
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s ε : ℝ}
    (hG : IsSymAlmostComplete G s) (hs : 0 < s) (hε0 : 0 ≤ ε) (hε : ε < 3 / 4)
    (μ : PublicCoin (Fin k → Fin h → Bool) (Fin k → Fin h → Bool)
      ((Fin k × (Fin (2 * h) → Bool)) × (Fin k × (Fin (2 * h) → Bool))))
    (hμ : μ.Solves ε (bCliqueBlockCommRel G) Set.univ Set.univ) :
    ((1 - ε) * Real.sqrt ((1 - ε) / 2) / 122) *
      Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s) ≤
      (μ.depth.toNat : ℝ) ∨ μ.depth = ⊤ := by
  by_cases htop : μ.depth = ⊤
  · right; exact htop
  left
  let ν : PMF ((Fin k → Fin h → Bool) × (Fin k → Fin h → Bool)) :=
    Cslib.Probability.PMF.uniformOfFinset Finset.univ Finset.univ_nonempty
  obtain ⟨P, hP_supp, hP_err⟩ := hμ.exists_distributionalError_le ν (fun _ _ ↦ ⟨trivial, trivial⟩)
  have hP_le_μ : (P.depth : ℝ) ≤ (μ.depth.toNat : ℝ) := by
    have h1 : (P.depth : ℕ∞) ≤ μ.depth := PublicCoin.depth_le_depth hP_supp
    have h2 : P.depth ≤ μ.depth.toNat := by
      cases hμd : μ.depth with
      | top => exact absurd hμd htop
      | coe m => rw [hμd] at h1; exact_mod_cast h1
    exact_mod_cast h2
  have hP_pos : (1 : ℝ) ≤ (P.depth : ℝ) := by
    exact_mod_cast depth_pos_of_distributionalError_lt hh P hε hP_err
  have h1ε_pos : 0 < 1 - ε := by linarith
  set ε_c : ℝ := (1 - ε) / 2
  have hεc_pos : 0 < ε_c := by positivity
  set d : ℕ := Nat.ceil (120 * (P.depth : ℝ) / (1 - ε))
  have hd_ge : 120 * (P.depth : ℝ) / (1 - ε) ≤ (d : ℝ) := Nat.le_ceil _
  have hd_cond : 3 * (P.depth : ℝ) ≤ (1 / 20 : ℝ) * ε_c * (d : ℝ) := by
    have h1 : 120 * (P.depth : ℝ) ≤ (d : ℝ) * (1 - ε) := (div_le_iff₀ h1ε_pos).1 hd_ge
    dsimp only [ε_c]; linarith
  have hdet := det_uniform_success_le hG hs.le P hεc_pos hd_cond
  dsimp only at hdet
  have hstep1 : (1 - ε) / 2 ≤ (1 + (d : ℝ) ^ 2) * (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) := by
    dsimp only [ε_c] at hdet; linarith
  have hpow_pos : (0 : ℝ) < (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) := by positivity
  have hstep2 : ((1 - ε) / 2) * ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s) ≤ (1 + (d : ℝ)) ^ 2 := by
    have h1 : ((1 - ε) / 2) * ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s) ≤ 1 + (d : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hstep1
        (show (0 : ℝ) ≤ (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s by positivity)
      have hcan : (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
          ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s) = 1 := by
        field_simp [hs.ne', hpow_pos.ne']
      calc ((1 - ε) / 2) * ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s)
          ≤ (1 + (d : ℝ) ^ 2) * (s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
              ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s) := hmul
        _ = (1 + (d : ℝ) ^ 2) * ((s / (2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ)) *
              ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s)) := by ring
        _ = 1 + (d : ℝ) ^ 2 := by rw [hcan, mul_one]
    have h2 : 1 + (d : ℝ) ^ 2 ≤ (1 + (d : ℝ)) ^ 2 := by
      have : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      nlinarith
    exact h1.trans h2
  have hsqrt : Real.sqrt ((1 - ε) / 2) * Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s) ≤
      1 + (d : ℝ) := by
    rw [← Real.sqrt_mul (by positivity)]
    calc Real.sqrt (((1 - ε) / 2) * ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s))
        ≤ Real.sqrt ((1 + (d : ℝ)) ^ 2) := Real.sqrt_le_sqrt hstep2
      _ = 1 + (d : ℝ) := Real.sqrt_sq (by positivity)
  have hd_le : (d : ℝ) ≤ 120 * (P.depth : ℝ) / (1 - ε) + 1 := by
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have h1d_le : 1 + (d : ℝ) ≤ (122 / (1 - ε)) * (P.depth : ℝ) := by
    have h2le : (2 : ℝ) ≤ (2 / (1 - ε)) * (P.depth : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h1ε_pos]
      nlinarith
    have heq : 120 * (P.depth : ℝ) / (1 - ε) + (2 / (1 - ε)) * (P.depth : ℝ) =
        (122 / (1 - ε)) * (P.depth : ℝ) := by ring
    linarith
  have hcomb : Real.sqrt ((1 - ε) / 2) * Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s) ≤
      (122 / (1 - ε)) * (P.depth : ℝ) := hsqrt.trans h1d_le
  have hmul := mul_le_mul_of_nonneg_left hcomb (show (0 : ℝ) ≤ (1 - ε) / 122 by positivity)
  have hcan : ((1 - ε) / 122) * ((122 / (1 - ε)) * (P.depth : ℝ)) = (P.depth : ℝ) := by
    field_simp [h1ε_pos.ne']
  have hlhs : ((1 - ε) / 122) *
      (Real.sqrt ((1 - ε) / 2) * Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s)) =
      ((1 - ε) * Real.sqrt ((1 - ε) / 2) / 122) *
        Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s) := by ring
  linarith

/-- `ℕ∞` `PublicCoin.ecomplexity` corollary of Theorem 6.2 (`thm:CC-lowerbound`). -/
theorem thm_CC_lowerbound_ecomplexity {k h : ℕ} (hh : 1 ≤ h)
    {G : SimpleGraph (Fin k × (Fin (2 * h) → Bool))} {s ε : ℝ}
    (hG : IsSymAlmostComplete G s) (hs : 0 < s) (hε0 : 0 ≤ ε) (hε : ε < 3 / 4) :
    (Nat.floor (((1 - ε) * Real.sqrt ((1 - ε) / 2) / 122) *
      Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s)) : ℕ∞) ≤
    PublicCoin.ecomplexity ε (bCliqueBlockCommRel G) Set.univ Set.univ := by
  rw [PublicCoin.le_ecomplexity_iff]
  intro μ hμ
  rcases thm_CC_lowerbound hh hG hs hε0 hε μ hμ with hle | htop
  · cases hμd : μ.depth with
    | top => exact le_top
    | coe m =>
      rw [hμd, ENat.toNat_natCast] at hle
      exact_mod_cast Nat.floor_le_of_le hle
  · rw [htop]; exact le_top

end Theorem62

/-! ### Counterexample to Literal One-Sided Theorem 6.2 (`badOneSidedGraph`) -/

section OneSidedCommCounterexample

/-- Alice transmits a bit-vector `f x : Fin m → Bool` one bit at a time (cost `m`) and continues
with `cont (f x)`. -/
private def aliceSendVec {X Y O : Type*} :
    ∀ {m : ℕ}, (X → Fin m → Bool) → ((Fin m → Bool) → Protocol X Y O) → Protocol X Y O
  | 0, _, cont => cont Fin.elim0
  | _ + 1, f, cont =>
    .alice (fun x ↦ f x 0)
      (aliceSendVec (fun x i ↦ f x i.succ) fun v ↦ cont (Fin.cons false v))
      (aliceSendVec (fun x i ↦ f x i.succ) fun v ↦ cont (Fin.cons true v))

private theorem aliceSendVec_run {X Y O : Type*} :
    ∀ {m : ℕ} (f : X → Fin m → Bool) (cont : (Fin m → Bool) → Protocol X Y O) (x : X) (y : Y),
      (aliceSendVec f cont).run x y = (cont (f x)).run x y
  | 0, f, cont, x, y => by
    have h : f x = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp [aliceSendVec, h]
  | m + 1, f, cont, x, y => by
    simp only [aliceSendVec, Protocol.run]
    cases hf : f x 0
    · simp only [Bool.cond_false, aliceSendVec_run]
      have hcons : Fin.cons false (fun i : Fin m ↦ f x i.succ) = f x := by
        funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact hf.symm
      rw [hcons]
    · simp only [Bool.cond_true, aliceSendVec_run]
      have hcons : Fin.cons true (fun i : Fin m ↦ f x i.succ) = f x := by
        funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact hf.symm
      rw [hcons]

private theorem aliceSendVec_depth_le {X Y O : Type*} :
    ∀ {m d : ℕ} (f : X → Fin m → Bool) (cont : (Fin m → Bool) → Protocol X Y O),
      (∀ v, (cont v).depth ≤ d) → (aliceSendVec f cont).depth ≤ m + d
  | 0, _, _, _, h => by simpa [aliceSendVec] using h Fin.elim0
  | m + 1, d, f, cont, h => by
    simp only [aliceSendVec, Protocol.depth]
    have h0 := aliceSendVec_depth_le (fun x i ↦ f x i.succ)
      (fun v ↦ cont (Fin.cons false v)) (fun v ↦ h _)
    have h1 := aliceSendVec_depth_le (fun x i ↦ f x i.succ)
      (fun v ↦ cont (Fin.cons true v)) (fun v ↦ h _)
    omega

/-- Bob transmits a bit-vector `g y : Fin m → Bool` one bit at a time (cost `m`) and continues
with `cont (g y)`. -/
private def bobSendVec {X Y O : Type*} :
    ∀ {m : ℕ}, (Y → Fin m → Bool) → ((Fin m → Bool) → Protocol X Y O) → Protocol X Y O
  | 0, _, cont => cont Fin.elim0
  | _ + 1, g, cont =>
    .bob (fun y ↦ g y 0)
      (bobSendVec (fun y i ↦ g y i.succ) fun v ↦ cont (Fin.cons false v))
      (bobSendVec (fun y i ↦ g y i.succ) fun v ↦ cont (Fin.cons true v))

private theorem bobSendVec_run {X Y O : Type*} :
    ∀ {m : ℕ} (g : Y → Fin m → Bool) (cont : (Fin m → Bool) → Protocol X Y O) (x : X) (y : Y),
      (bobSendVec g cont).run x y = (cont (g y)).run x y
  | 0, g, cont, x, y => by
    have h : g y = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp [bobSendVec, h]
  | m + 1, g, cont, x, y => by
    simp only [bobSendVec, Protocol.run]
    cases hg : g y 0
    · simp only [Bool.cond_false, bobSendVec_run]
      have hcons : Fin.cons false (fun i : Fin m ↦ g y i.succ) = g y := by
        funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact hg.symm
      rw [hcons]
    · simp only [Bool.cond_true, bobSendVec_run]
      have hcons : Fin.cons true (fun i : Fin m ↦ g y i.succ) = g y := by
        funext i; refine Fin.cases ?_ (fun _ ↦ rfl) i; exact hg.symm
      rw [hcons]

private theorem bobSendVec_depth_le {X Y O : Type*} :
    ∀ {m d : ℕ} (g : Y → Fin m → Bool) (cont : (Fin m → Bool) → Protocol X Y O),
      (∀ v, (cont v).depth ≤ d) → (bobSendVec g cont).depth ≤ m + d
  | 0, _, _, _, h => by simpa [bobSendVec] using h Fin.elim0
  | m + 1, d, g, cont, h => by
    simp only [bobSendVec, Protocol.depth]
    have h0 := bobSendVec_depth_le (fun y i ↦ g y i.succ)
      (fun v ↦ cont (Fin.cons false v)) (fun v ↦ h _)
    have h1 := bobSendVec_depth_le (fun y i ↦ g y i.succ)
      (fun v ↦ cont (Fin.cons true v)) (fun v ↦ h _)
    omega

/-- **Counterexample to literal one-sided Theorem 6.2 (`thm:CC-lowerbound`)**:
For every `h ≥ 1`, `badOneSidedGraph h` satisfies literal one-sided `1`-almost-completeness
(`IsAlmostComplete (badOneSidedGraph h) 1`), yet `bCliqueBlockCommRel (badOneSidedGraph h)` admits
a **deterministic** communication protocol of depth at most `5 * h + 2` (Bob finds a pigeonhole
collision `y_i = y_j`, sends `(i, j, y_i)`, and Alice sends `(x_i, x_j)`). Consequently, for every
constant `c > 0` and `ε ≥ 0`, there exists `h ≥ 1` where the communication complexity is strictly
below `c * √(n^0.45 / 1)`. -/
theorem badOneSidedGraph_comm_le (h : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    IsAlmostComplete (badOneSidedGraph h) 1 ∧
    PublicCoin.ecomplexity ε (bCliqueBlockCommRel (badOneSidedGraph h)) Set.univ Set.univ ≤
      (5 * h + 2 : ℕ) := by
  classical
  refine ⟨badOneSidedGraph_isAlmostComplete h, ?_⟩
  have hcoll : ∀ y : Fin (2 ^ h + 1) → Fin h → Bool,
      ∃ p : Fin (2 ^ h + 1) × Fin (2 ^ h + 1), p.1 ≠ p.2 ∧ y p.1 = y p.2 := by
    intro y
    by_contra hno
    push Not at hno
    have hinj : Function.Injective y := fun i j hij ↦ by
      by_contra hne; exact hno (i, j) hne hij
    have hcard := Fintype.card_le_of_injective y hinj
    simp at hcard
  let encIdx (i : Fin (2 ^ h + 1)) : Fin (h + 1) → Bool := fun t ↦ Nat.testBit i.val t.val
  have henc_inj : Function.Injective encIdx := by
    intro i j heq
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro t
    by_cases ht : t < h + 1
    · exact congrFun heq ⟨t, ht⟩
    · have h2p : 2 ^ h + 1 ≤ 2 ^ (h + 1) := by
        rw [pow_succ]; have : 1 ≤ 2 ^ h := Nat.one_le_two_pow; omega
      have h2t : 2 ^ (h + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le i.isLt (h2p.trans h2t)),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le j.isLt (h2p.trans h2t))]
  let decIdx (v : Fin (h + 1) → Bool) : Fin (2 ^ h + 1) :=
    if hv : ∃ i, encIdx i = v then hv.choose else ⟨0, Nat.succ_pos _⟩
  have hdec_enc : ∀ i, decIdx (encIdx i) = i := fun i ↦ by
    have hv : ∃ i', encIdx i' = encIdx i := ⟨i, rfl⟩
    simp only [decIdx, hv, ↓reduceDIte]
    exact henc_inj hv.choose_spec
  let P : Protocol (Fin (2 ^ h + 1) → Fin h → Bool) (Fin (2 ^ h + 1) → Fin h → Bool)
      ((Fin (2 ^ h + 1) × (Fin (2 * h) → Bool)) × (Fin (2 ^ h + 1) × (Fin (2 * h) → Bool))) :=
    bobSendVec (fun y ↦ encIdx (hcoll y).choose.1) fun vi ↦
      bobSendVec (fun y ↦ encIdx (hcoll y).choose.2) fun vj ↦
        bobSendVec (fun y ↦ y (hcoll y).choose.1) fun yi ↦
          let i := decIdx vi
          let j := decIdx vj
          aliceSendVec (fun x ↦ x i) fun xi ↦
            aliceSendVec (fun x ↦ x j) fun xj ↦
              .output (mkHalfVertex i xi yi, mkHalfVertex j xj yi)
  have hP_solves : P.Solves (bCliqueBlockCommRel (badOneSidedGraph h)) Set.univ Set.univ := by
    intro x _ y _
    simp only [P, bobSendVec_run, aliceSendVec_run, Protocol.run, hdec_enc]
    set i := (hcoll y).choose.1
    set j := (hcoll y).choose.2
    have hspec := (hcoll y).choose_spec
    refine ⟨hspec.1, rfl, ?_, ?_⟩
    · simp only [mkHalfVertex_fst]
      rw [show y i = y j from hspec.2]
    · rw [badOneSidedGraph_adj]
      simp only [mkHalfVertex_fst, splitHalfEquiv_mkHalfVertex, not_and, not_not]
      exact fun _ ↦ trivial
  have hP_depth : P.depth ≤ 5 * h + 2 := by
    have h1 : P.depth ≤ (h + 1) + ((h + 1) + (h + (h + (h + 0)))) :=
      bobSendVec_depth_le (fun y ↦ encIdx (hcoll y).choose.1)
        (fun vi ↦ bobSendVec (fun y ↦ encIdx (hcoll y).choose.2) fun vj ↦
          bobSendVec (fun y ↦ y (hcoll y).choose.1) fun yi ↦
            aliceSendVec (fun x : Fin (2 ^ h + 1) → Fin h → Bool ↦ x (decIdx vi)) fun xi ↦
              aliceSendVec (fun x : Fin (2 ^ h + 1) → Fin h → Bool ↦ x (decIdx vj)) fun xj ↦
                Protocol.output (mkHalfVertex (decIdx vi) xi yi, mkHalfVertex (decIdx vj) xj yi))
        (d := (h + 1) + (h + (h + (h + 0)))) fun vi ↦
          bobSendVec_depth_le _ _ fun vj ↦
            bobSendVec_depth_le _ _ fun yi ↦
              aliceSendVec_depth_le _ _ fun xi ↦
                aliceSendVec_depth_le _ _ fun _xj ↦ le_rfl
    omega
  have hle : PublicCoin.ecomplexity ε (bCliqueBlockCommRel (badOneSidedGraph h))
      Set.univ Set.univ ≤ (P.depth : ℕ∞) := by
    simpa [PublicCoin.depth_pure] using
      PublicCoin.ecomplexity_le_depth (PublicCoin.solves_pure hP_solves hε)
  exact hle.trans (by exact_mod_cast hP_depth)

/-- Asymptotic refutation of literal one-sided Theorem 6.2: for every constant `c > 0` and error
`ε ≥ 0`, there exists `h ≥ 1` such that `badOneSidedGraph h` satisfies `IsAlmostComplete _ 1`
while its communication complexity is strictly below `c * √((2^(2h))^0.45 / 1)`. -/
theorem not_CC_lowerbound_one_sided {c ε : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) :
    ∃ h : ℕ, 1 ≤ h ∧
      IsAlmostComplete (badOneSidedGraph h) 1 ∧
      PublicCoin.ecomplexity ε (bCliqueBlockCommRel (badOneSidedGraph h)) Set.univ Set.univ ≤
        (5 * h + 2 : ℕ) ∧
      ((5 * h + 2 : ℕ) : ℝ) < c * Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / 1) := by
  have hlim : Tendsto (fun h : ℕ ↦ ((5 * h + 2 : ℕ) : ℝ) / ((2 : ℝ) ^ (9 / 20 : ℝ)) ^ h)
      atTop (nhds 0) := by
    have hbase : (1 : ℝ) < (2 : ℝ) ^ (9 / 20 : ℝ) :=
      Real.one_lt_rpow (by norm_num) (by norm_num)
    have hlin : Tendsto (fun h : ℕ ↦ (h : ℝ) / ((2 : ℝ) ^ (9 / 20 : ℝ)) ^ h) atTop (nhds 0) := by
      simpa using tendsto_pow_const_div_const_pow_of_one_lt 1 hbase
    have hconst : Tendsto (fun h : ℕ ↦ (1 : ℝ) / ((2 : ℝ) ^ (9 / 20 : ℝ)) ^ h) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt hbase)
    have hcomb := (hlin.const_mul 5).add (hconst.const_mul 2)
    simp only [mul_zero, add_zero] at hcomb
    refine hcomb.congr fun h ↦ ?_
    push_cast; ring
  have hev := (hlim.eventually (Iio_mem_nhds hc)).and (Filter.eventually_ge_atTop 1)
  obtain ⟨h, hh_lt, hh1⟩ := hev.exists
  refine ⟨h, hh1, (badOneSidedGraph_comm_le h hε).1, (badOneSidedGraph_comm_le h hε).2, ?_⟩
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (9 / 20 : ℝ)) ^ h := by positivity
  have hlt := (div_lt_iff₀ hpos).1 hh_lt
  have hsqrt_eq : Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / 1) =
      ((2 : ℝ) ^ (9 / 20 : ℝ)) ^ h := by
    rw [div_one, Real.sqrt_eq_rpow,
      show (2 ^ (2 * h) : ℝ) = (2 : ℝ) ^ ((2 * h : ℕ) : ℝ) from (Real.rpow_natCast 2 _).symm,
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast ((2 : ℝ) ^ (9 / 20 : ℝ)), ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  rw [hsqrt_eq]; linarith

end OneSidedCommCounterexample

/-! ### Theorem 6.1 (`thm:rand-comm-lb`) and Theorem 1.3 (`thm:Comm-informal`) -/

section RandomGraphComm

/-- **Theorem 6.1 (`thm:rand-comm-lb`, `sec-binCliqueRandComm.tex:4-25`)**:
For any `0 ≤ ε < 3/4`, any sequences `k : ℕ → ℕ` (`∀ h, 1 ≤ k h`) and `p : ℕ → unitInterval`,
asymptotically almost surely as `h → ∞` (`n = 2^(2h)`), a random `k`-partite graph
`G ~ G(n, p, k)` forces `bCliqueBlockCommRel G` to have public-coin `ε`-error communication
complexity at least
`c * min (1 / √(n^0.05 * (1 - p)), n^0.225 / √(log(kn)))`
(which in turn is `≥ c * min (1 / √(n^0.05 * (1 - p)), n^0.225 / log(kn))` for `h ≥ 2`). -/
theorem thm_rand_comm_lb {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 3 / 4) :
    ∃ c : ℝ, 0 < c ∧
      ∀ (k : ℕ → ℕ) (_hk : ∀ h, 1 ≤ k h) (p : ℕ → unitInterval),
        Tendsto (fun h : ℕ ↦
          let n : ℝ := (2 ^ (2 * h) : ℝ)
          let term1 : ℝ :=
            if (p h : ℝ) < 1 then 1 / Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ)))
            else n ^ (9 / 40 : ℝ) / Real.sqrt (Real.log ((k h : ℝ) * n))
          let term2 : ℝ := n ^ (9 / 40 : ℝ) / Real.sqrt (Real.log ((k h : ℝ) * n))
          ((kPartiteErdosRenyiPMF (k h) (2 * h) (p h)).toOuterMeasure
            {G | (Nat.floor (c * min term1 term2) : ℕ∞) ≤
              PublicCoin.ecomplexity ε (bCliqueBlockCommRel G) Set.univ Set.univ}).toReal)
          atTop (nhds 1) := by
  set c₀ : ℝ := (1 - ε) * Real.sqrt ((1 - ε) / 2) / 122
  have hc₀_pos : 0 < c₀ := by
    have : 0 < 1 - ε := by linarith
    positivity
  set c : ℝ := c₀ / (3 * Real.exp 1)
  have hc_pos : 0 < c := by positivity
  refine ⟨c, hc_pos, fun k hk p ↦ ?_⟩
  have hconc := lemma_probability_concentrates k p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hconc tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 2] with h hh2
    dsimp only
    set n : ℝ := (2 ^ (2 * h) : ℝ)
    set m : ℝ := (2 ^ h : ℝ)
    set s : ℝ := max (2 * m * (1 - (p h : ℝ))) (9 * Real.exp 2 * Real.log ((k h : ℝ) * n))
    set term1 : ℝ :=
      if (p h : ℝ) < 1 then 1 / Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ)))
      else n ^ (9 / 40 : ℝ) / Real.sqrt (Real.log ((k h : ℝ) * n))
    set term2 : ℝ := n ^ (9 / 40 : ℝ) / Real.sqrt (Real.log ((k h : ℝ) * n))
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((kPartiteErdosRenyiPMF (k h) (2 * h) (p h)).toOuterMeasure.mono fun G hG ↦ ?_)
    have hn_pos : 0 < n := by positivity
    have hk_ge1 : (1 : ℝ) ≤ (k h : ℝ) := by exact_mod_cast hk h
    have hn_ge4 : (4 : ℝ) ≤ n := by
      have h4 : 4 ≤ 2 ^ (2 * h) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
      change (4 : ℝ) ≤ (2 ^ (2 * h) : ℝ)
      exact_mod_cast h4
    have hlog_pos : 0 < Real.log ((k h : ℝ) * n) := Real.log_pos (by nlinarith)
    have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hbd := thm_CC_lowerbound_ecomplexity (by omega : 1 ≤ h) hG hs_pos hε0 hε
    refine le_trans ?_ hbd
    have hreal_le : c * min term1 term2 ≤ c₀ * Real.sqrt (n ^ (9 / 20 : ℝ) / s) := by
      have h3e : (2 : ℝ) ≤ 3 * Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ); linarith
      have hsqrt2 : Real.sqrt 2 ≤ 3 * Real.exp 1 := by
        have h1 : Real.sqrt 2 ≤ 2 := by
          calc Real.sqrt 2 ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
            _ = 2 := Real.sqrt_sq (by norm_num)
        linarith
      have hle_sqrt : min term1 term2 / (3 * Real.exp 1) ≤ Real.sqrt (n ^ (9 / 20 : ℝ) / s) := by
        rcases max_cases (2 * m * (1 - (p h : ℝ))) (9 * Real.exp 2 * Real.log ((k h : ℝ) * n))
          with ⟨hs_eq, _⟩ | ⟨hs_eq, _⟩
        · have hp_lt : (p h : ℝ) < 1 := by
            by_contra hge; push Not at hge
            have h1mp : 1 - (p h : ℝ) ≤ 0 := by linarith
            have : s ≤ 0 := by
              dsimp only [s]; rw [hs_eq]
              exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h1mp
            linarith
          have hm_eq : m = n ^ (1 / 2 : ℝ) := by
            dsimp only [m, n]
            rw [show (2 ^ (2 * h) : ℝ) = (2 : ℝ) ^ ((2 * h : ℕ) : ℝ) from
                (Real.rpow_natCast 2 _).symm,
              ← Real.rpow_mul (by norm_num),
              show (2 ^ h : ℝ) = (2 : ℝ) ^ (h : ℝ) from (Real.rpow_natCast 2 _).symm]
            congr 1; push_cast; ring
          have hfrac : n ^ (9 / 20 : ℝ) / s =
              1 / (2 * (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ)))) := by
            dsimp only [s]; rw [hs_eq, hm_eq]
            have h1mp : 0 < 1 - (p h : ℝ) := by linarith
            have hpow : n ^ (9 / 20 : ℝ) * n ^ (1 / 20 : ℝ) = n ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_add hn_pos]; norm_num
            rw [div_eq_div_iff (by positivity) (by positivity)]
            calc n ^ (9 / 20 : ℝ) * (2 * (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ))))
                = 2 * (n ^ (9 / 20 : ℝ) * n ^ (1 / 20 : ℝ)) * (1 - (p h : ℝ)) := by ring
              _ = 1 * (2 * n ^ (1 / 2 : ℝ) * (1 - (p h : ℝ))) := by rw [hpow]; ring
          rw [hfrac, Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by norm_num)]
          have ht1 : term1 = 1 / Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ))) := by
            simp [term1, hp_lt]
          have hmin : min term1 term2 ≤ 1 / Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ))) :=
            (min_le_left term1 term2).trans_eq ht1
          have hden_pos : 0 < Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ))) :=
            Real.sqrt_pos.2 (mul_pos (by positivity) (by linarith))
          calc min term1 term2 / (3 * Real.exp 1)
              ≤ (1 / Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ)))) / (3 * Real.exp 1) :=
                div_le_div_of_nonneg_right hmin (by positivity)
            _ = 1 / ((3 * Real.exp 1) * Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ)))) := by
                ring
            _ ≤ 1 / (Real.sqrt 2 * Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ)))) :=
                one_div_le_one_div_of_le (by positivity)
                  (mul_le_mul_of_nonneg_right hsqrt2 hden_pos.le)
        · have hmin : min term1 term2 ≤ term2 := min_le_right _ _
          have hsqrt_eq : Real.sqrt (n ^ (9 / 20 : ℝ) / s) = term2 / (3 * Real.exp 1) := by
            dsimp only [s]; rw [hs_eq, Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity)]
            have hnum : Real.sqrt (n ^ (9 / 20 : ℝ)) = n ^ (9 / 40 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
            have h9e2 : Real.sqrt (9 * Real.exp 2) = 3 * Real.exp 1 := by
              have hsq : 9 * Real.exp 2 = (3 * Real.exp 1) ^ 2 := by
                rw [mul_pow, ← Real.exp_nat_mul]; norm_num
              rw [hsq, Real.sqrt_sq (by positivity)]
            rw [hnum, h9e2]; dsimp only [term2]; ring
          rw [hsqrt_eq]
          exact div_le_div_of_nonneg_right hmin (by positivity)
      have heq : c * min term1 term2 = c₀ * (min term1 term2 / (3 * Real.exp 1)) := by
        dsimp only [c]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left hle_sqrt hc₀_pos.le
    have hfl : Nat.floor (c * min term1 term2) ≤
        Nat.floor (((1 - ε) * Real.sqrt ((1 - ε) / 2) / 122) *
          Real.sqrt ((2 ^ (2 * h) : ℝ) ^ (9 / 20 : ℝ) / s)) :=
      Nat.floor_mono hreal_le
    exact_mod_cast hfl
  · exact Filter.Eventually.of_forall fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

/-- **Theorem 1.3 (`thm:Comm-informal`, `sec-introduction.tex:88-90`,
`sec-binCliqueRandComm.tex:16`)**:
For `k = n = 2^(2h)`, `N = k * n = n^2`, and `p = 1 - n^(-1/3)`, a random graph `G ~ G(N, p)`
asymptotically almost surely makes `bCliqueCNF G` unsatisfiable AND forces the public-coin
`ε`-error randomized communication complexity (`0 ≤ ε < 3/4`) of `bCliqueCommRel G` to be at least
`c * N^(17/240)` (`= c * n^(17/120) = N^Ω(1)`). -/
theorem thm_Comm_informal {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 3 / 4) :
    let k : ℕ → ℕ := fun h ↦ 2 ^ (2 * h)
    let p : ℕ → unitInterval := fun h ↦
      ⟨1 - (2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ)), by
        have hn1 : (1 : ℝ) ≤ (2 ^ (2 * h) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
        have hle1 : (2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ)) ≤ 1 := by
          rw [Real.rpow_neg (by positivity),
            inv_le_one₀ (Real.rpow_pos_of_pos (by positivity) _)]
          exact Real.one_le_rpow hn1 (by norm_num)
        have hpos : (0 : ℝ) < (2 ^ (2 * h) : ℝ) ^ (-(1 / 3 : ℝ)) :=
          Real.rpow_pos_of_pos (by positivity) _
        exact ⟨by linarith, by linarith⟩⟩
    Tendsto (fun h : ℕ ↦
      ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure
        {G | ¬ (bCliqueCNF G).Satisfiable}).toReal) atTop (nhds 1) ∧
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun h : ℕ ↦
        let N : ℝ := ((k h * 2 ^ (2 * h) : ℕ) : ℝ)
        ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure
          {G | (Nat.floor (c * N ^ (17 / 240 : ℝ)) : ℕ∞) ≤
            PublicCoin.ecomplexity ε (bCliqueCommRel G) Set.univ Set.univ}).toReal)
        atTop (nhds 1) := by
  intro k p
  refine ⟨thm_CP_informal.1, ?_⟩
  obtain ⟨c, hc_pos, h61⟩ := thm_rand_comm_lb hε0 hε
  refine ⟨c, hc_pos, ?_⟩
  have hk_pos : ∀ h, 1 ≤ k h := fun _ ↦ Nat.one_le_two_pow
  have h61' := h61 k hk_pos p
  have ht_n : Tendsto (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) atTop atTop := by
    have : (fun h : ℕ ↦ (2 ^ (2 * h) : ℝ)) = fun h ↦ (4 : ℝ) ^ h := by
      funext h; rw [pow_mul]; norm_num
    rw [this]
    exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog_o :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 6 by norm_num)).tendsto_div_nhds_zero.comp ht_n
  have hev_log : ∀ᶠ h : ℕ in atTop,
      Real.log (2 ^ (2 * h) : ℝ) / (2 ^ (2 * h) : ℝ) ^ (1 / 6 : ℝ) ≤ 1 / 2 :=
    hlog_o.eventually (Iic_mem_nhds (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h61' tendsto_const_nhds ?_ ?_
  · filter_upwards [hev_log, Filter.eventually_ge_atTop 2] with h hlog hh2
    dsimp only
    set n : ℝ := (2 ^ (2 * h) : ℝ)
    set N : ℝ := ((k h * 2 ^ (2 * h) : ℕ) : ℝ)
    have hn_pos : 0 < n := by positivity
    have hN_eq : N = n ^ (2 : ℕ) := by dsimp only [N, k, n]; push_cast; ring
    have hN17 : N ^ (17 / 240 : ℝ) = n ^ (17 / 120 : ℝ) := by
      rw [hN_eq, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
    have hp_lt : (p h : ℝ) < 1 := by
      dsimp only [p]; linarith [Real.rpow_pos_of_pos hn_pos (-(1 / 3 : ℝ))]
    have h1mp : 1 - (p h : ℝ) = n ^ (-(1 / 3 : ℝ)) := by dsimp only [p, n]; ring
    have hterm1 : 1 / Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ))) = n ^ (17 / 120 : ℝ) := by
      rw [h1mp, ← Real.rpow_add hn_pos, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le, one_div,
        ← Real.rpow_neg hn_pos.le]
      norm_num
    have hkn : (k h : ℝ) * n = n ^ (2 : ℕ) := by dsimp only [k, n]; push_cast; ring
    have hlog_pos : 0 < Real.log ((k h : ℝ) * n) := by
      rw [hkn, Real.log_pow]
      have hn2 : (2 : ℝ) ≤ n := by
        have h2 : 2 ≤ 2 ^ (2 * h) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (2 * h) := Nat.pow_le_pow_right (by norm_num) (by omega)
        change (2 : ℝ) ≤ (2 ^ (2 * h) : ℝ)
        exact_mod_cast h2
      have : 0 < Real.log n := Real.log_pos (by linarith)
      positivity
    have hlog_le : Real.log ((k h : ℝ) * n) ≤ n ^ (1 / 6 : ℝ) := by
      rw [hkn, Real.log_pow]
      have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hn_pos (1 / 6 : ℝ))).1 hlog
      norm_num at h1 ⊢; linarith
    have hsqrt_log : Real.sqrt (Real.log ((k h : ℝ) * n)) ≤ n ^ (1 / 12 : ℝ) := by
      calc Real.sqrt (Real.log ((k h : ℝ) * n))
          ≤ Real.sqrt (n ^ (1 / 6 : ℝ)) := Real.sqrt_le_sqrt hlog_le
        _ = n ^ (1 / 12 : ℝ) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; norm_num
    have hterm2 : n ^ (17 / 120 : ℝ) ≤ n ^ (9 / 40 : ℝ) / Real.sqrt (Real.log ((k h : ℝ) * n)) := by
      rw [le_div_iff₀ (Real.sqrt_pos.2 hlog_pos)]
      calc n ^ (17 / 120 : ℝ) * Real.sqrt (Real.log ((k h : ℝ) * n))
          ≤ n ^ (17 / 120 : ℝ) * n ^ (1 / 12 : ℝ) :=
            mul_le_mul_of_nonneg_left hsqrt_log (by positivity)
        _ = n ^ (9 / 40 : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hmin_ge : N ^ (17 / 240 : ℝ) ≤
        min (if (p h : ℝ) < 1 then 1 / Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ)))
             else n ^ (9 / 40 : ℝ) / Real.sqrt (Real.log ((k h : ℝ) * n)))
            (n ^ (9 / 40 : ℝ) / Real.sqrt (Real.log ((k h : ℝ) * n))) := by
      rw [hN17, le_min_iff]
      exact ⟨by simp only [hp_lt, ↓reduceIte, hterm1, le_rfl], hterm2⟩
    have hmap : kPartiteErdosRenyiPMF (k h) (2 * h) (p h) =
        (erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).map
          (fun G ↦ G ⊓ completeKPartite (k h) (2 * h)) := by
      rw [kPartiteErdosRenyiPMF_eq_map, erdosRenyiPMF_eq_map, PMF.map_comp]; rfl
    rw [hmap, PMF.toOuterMeasure_map_apply]
    refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
      ((erdosRenyiPMF (Fin (k h) × (Fin (2 * h) → Bool)) (p h)).toOuterMeasure.mono ?_)
    intro G hG
    have hfl : (Nat.floor (c * N ^ (17 / 240 : ℝ)) : ℕ∞) ≤
        (Nat.floor (c * min (if (p h : ℝ) < 1 then
          1 / Real.sqrt (n ^ (1 / 20 : ℝ) * (1 - (p h : ℝ)))
          else n ^ (9 / 40 : ℝ) / Real.sqrt (Real.log ((k h : ℝ) * n)))
          (n ^ (9 / 40 : ℝ) / Real.sqrt (Real.log ((k h : ℝ) * n)))) : ℕ∞) := by
      exact_mod_cast Nat.floor_mono (mul_le_mul_of_nonneg_left hmin_ge hc_pos.le)
    exact hfl.trans (hG.trans (bCliqueComm_to_block G ε))
  · exact Filter.Eventually.of_forall fun _ ↦
      ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by rw [ENNReal.ofReal_one]; exact Cslib.Probability.PMF.toOuterMeasure_le_one _ _)

end RandomGraphComm


end Papers.arxiv_2605_10941
