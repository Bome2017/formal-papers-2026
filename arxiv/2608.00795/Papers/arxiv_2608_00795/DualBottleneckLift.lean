module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eungyu Woo, Donghoon Shin, "Exact
   Algorithms for Minimum Steiner Point Trees", arXiv:2608.00795,
   https://arxiv.org/abs/2608.00795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00795.TopologyLift

import Papers.arxiv_2608_00795.TreePruning
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact Dual Bottleneck Semialgebraic Lift (Appendix B, `main.tex:925`)

This module constructs `dualFixedLift` and proves `dualFixedLift_spec`, realizing the fixed-count
dual bottleneck feasibility problem (`eqdualfixedtopology`, `main.tex:879–891`) as a compact basic
closed semialgebraic lift on `1 + (2(n - 2) + 3|E(H)|)` variables with `O(n)` polynomial
constraints and constant metric-dependent degree for every fixed `p ∈ ℚ≥1 ∪ {∞}`.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

/-! ## Compact Dual Semialgebraic Lift (`dualFixedLift`, `main.tex:925`) -/

section DualLift

variable {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
  (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset)

private noncomputable def dualIdxT : Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  Fin.castAdd (2 * (n - 2) + 3 * H.edgeFinset.card) 0

private noncomputable def dualIdxX (s : Fin (n - 2)) (c : Fin 2) :
    Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  Fin.natAdd 1 ⟨2 * s.val + c.val, by omega⟩

private noncomputable def dualIdxR (e : Fin H.edgeFinset.card) (c : Fin 2) :
    Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  Fin.natAdd 1 ⟨2 * (n - 2) + 3 * e.val + c.val, by omega⟩

private noncomputable def dualIdxS (e : Fin H.edgeFinset.card) :
    Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  Fin.natAdd 1 ⟨2 * (n - 2) + 3 * e.val + 2, by omega⟩

private noncomputable def dualEdgeEndpoints (e : Fin H.edgeFinset.card) :
    (Fin n ⊕ Fin (n - 2)) × (Fin n ⊕ Fin (n - 2)) :=
  let h := exists_endpoints_of_mem_edgeSet ((FullSteinerTopology.mem_edgeFinset H _).mp (eEdge e).2)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private theorem dualEdgeEndpoints_eq (e : Fin H.edgeFinset.card) :
    (eEdge e).val = s((dualEdgeEndpoints H eEdge e).1, (dualEdgeEndpoints H eEdge e).2) := by
  let h := exists_endpoints_of_mem_edgeSet ((FullSteinerTopology.mem_edgeFinset H _).mp (eEdge e).2)
  exact (Classical.choose_spec (Classical.choose_spec h)).1

private noncomputable def dualVPoly (v : Fin n ⊕ Fin (n - 2)) (c : Fin 2) :
    MvPolynomial (Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ :=
  match v with
  | Sum.inl i => MvPolynomial.C (P.pos i c)
  | Sum.inr s => MvPolynomial.X (dualIdxX H s c)

private noncomputable def dualYPoly (e : Fin H.edgeFinset.card) (c : Fin 2) :
    MvPolynomial (Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ :=
  dualVPoly P H (dualEdgeEndpoints H eEdge e).1 c -
    dualVPoly P H (dualEdgeEndpoints H eEdge e).2 c

private noncomputable def dualTPoly (q : Fin H.edgeFinset.card → ℕ) (e : Fin H.edgeFinset.card) :
    MvPolynomial (Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ :=
  MvPolynomial.C (q e : ℝ) * MvPolynomial.X (dualIdxT H)

private noncomputable def dualCommonIneqs :
    Finset (MvPolynomial (Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ) := by
  classical
  let boxIneqs := Finset.univ.biUnion fun s : Fin (n - 2) ↦
    Finset.univ.biUnion fun c : Fin 2 ↦
      ({MvPolynomial.C (P.boxMin c) - MvPolynomial.X (dualIdxX H s c),
        MvPolynomial.X (dualIdxX H s c) - MvPolynomial.C (P.boxMax c)} :
        Finset (MvPolynomial _ ℝ))
  let tIneqs : Finset (MvPolynomial _ ℝ) :=
    {-MvPolynomial.X (dualIdxT H), MvPolynomial.X (dualIdxT H) - MvPolynomial.C P.boundingBoxDiam}
  exact boxIneqs ∪ tIneqs

/-- Compact basic closed semialgebraic lift of the dual bottleneck feasibility problem for a fixed
integer segment-count vector `q : Fin |E(H)| → ℕ` (`main.tex:925`). -/
noncomputable def dualFixedLift (q : Fin H.edgeFinset.card → ℕ) :
    BasicClosedSemialgSet (1 + (2 * (n - 2) + 3 * H.edgeFinset.card)) := by
  classical
  let common := dualCommonIneqs P H
  exact match P.metric with
  | .infty =>
    let eqs := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
      ({MvPolynomial.X (dualIdxR H e 0), MvPolynomial.X (dualIdxR H e 1),
        MvPolynomial.X (dualIdxS H e)} : Finset (MvPolynomial _ ℝ))
    let met := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
      Finset.univ.biUnion fun c : Fin 2 ↦
        ({dualYPoly P H eEdge e c - dualTPoly H q e,
          -dualYPoly P H eEdge e c - dualTPoly H q e} : Finset (MvPolynomial _ ℝ))
    ⟨eqs, common ∪ met⟩
  | .rat r _ =>
    if r = 1 then
      let eqs := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
        ({MvPolynomial.X (dualIdxR H e 0), MvPolynomial.X (dualIdxR H e 1),
          MvPolynomial.X (dualIdxS H e)} : Finset (MvPolynomial _ ℝ))
      let met := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
        ({dualYPoly P H eEdge e 0 + dualYPoly P H eEdge e 1 - dualTPoly H q e,
          dualYPoly P H eEdge e 0 - dualYPoly P H eEdge e 1 - dualTPoly H q e,
          -dualYPoly P H eEdge e 0 + dualYPoly P H eEdge e 1 - dualTPoly H q e,
          -dualYPoly P H eEdge e 0 - dualYPoly P H eEdge e 1 - dualTPoly H q e} :
          Finset (MvPolynomial _ ℝ))
      ⟨eqs, common ∪ met⟩
    else
      let a : ℕ := r.num.natAbs
      let b : ℕ := r.den
      let eqs := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
        ({MvPolynomial.X (dualIdxS H e) ^ b - dualTPoly H q e,
          MvPolynomial.X (dualIdxR H e 0) ^ (2 * b) - (dualYPoly P H eEdge e 0) ^ 2,
          MvPolynomial.X (dualIdxR H e 1) ^ (2 * b) - (dualYPoly P H eEdge e 1) ^ 2} :
          Finset (MvPolynomial _ ℝ))
      let met := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
        ({-MvPolynomial.X (dualIdxR H e 0), -MvPolynomial.X (dualIdxR H e 1),
          -MvPolynomial.X (dualIdxS H e),
          MvPolynomial.X (dualIdxR H e 0) ^ a + MvPolynomial.X (dualIdxR H e 1) ^ a -
            MvPolynomial.X (dualIdxS H e) ^ a} : Finset (MvPolynomial _ ℝ))
      ⟨eqs, common ∪ met⟩

private def dualPackAux (x : Fin (n - 2) → (Fin 2 → ℝ))
    (rV : Fin H.edgeFinset.card → Fin 2 → ℝ) (sV : Fin H.edgeFinset.card → ℝ) :
    Fin (2 * (n - 2) + 3 * H.edgeFinset.card) → ℝ := fun j ↦
  if h1 : j.val < 2 * (n - 2) then
    x ⟨j.val / 2, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by norm_num)⟩
  else
    let k := j.val - 2 * (n - 2)
    if h2 : k % 3 < 2 then rV ⟨k / 3, by omega⟩ ⟨k % 3, h2⟩
    else sV ⟨k / 3, by omega⟩

private theorem dualPackAux_T (t : Fin 1 → ℝ) (x : Fin (n - 2) → Fin 2 → ℝ)
    (rV : Fin H.edgeFinset.card → Fin 2 → ℝ) (sV : Fin H.edgeFinset.card → ℝ) :
    Fin.append t (dualPackAux H x rV sV) (dualIdxT H) = t 0 := by
  simp [dualIdxT, Fin.append_left]

private theorem dualPackAux_X (t : Fin 1 → ℝ) (x : Fin (n - 2) → Fin 2 → ℝ)
    (rV : Fin H.edgeFinset.card → Fin 2 → ℝ) (sV : Fin H.edgeFinset.card → ℝ)
    (s : Fin (n - 2)) (c : Fin 2) :
    Fin.append t (dualPackAux H x rV sV) (dualIdxX H s c) = x s c := by
  simp only [dualIdxX, Fin.append_right, dualPackAux]
  have hlt : 2 * s.val + c.val < 2 * (n - 2) := by omega
  simp only [hlt, ↓reduceDIte]
  have h1 : (⟨(2 * s.val + c.val) / 2, by omega⟩ : Fin (n - 2)) = s := Fin.ext (by dsimp; omega)
  have h2 : (⟨(2 * s.val + c.val) % 2, Nat.mod_lt _ (by norm_num)⟩ : Fin 2) = c :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2]

private theorem dualPackAux_R (t : Fin 1 → ℝ) (x : Fin (n - 2) → Fin 2 → ℝ)
    (rV : Fin H.edgeFinset.card → Fin 2 → ℝ) (sV : Fin H.edgeFinset.card → ℝ)
    (e : Fin H.edgeFinset.card) (c : Fin 2) :
    Fin.append t (dualPackAux H x rV sV) (dualIdxR H e c) = rV e c := by
  simp only [dualIdxR, Fin.append_right, dualPackAux]
  have hnot : ¬(2 * (n - 2) + 3 * e.val + c.val < 2 * (n - 2)) := by omega
  have hmod : (2 * (n - 2) + 3 * e.val + c.val - 2 * (n - 2)) % 3 < 2 := by omega
  simp only [hnot, hmod, ↓reduceDIte]
  have h1 : (⟨(2 * (n - 2) + 3 * e.val + c.val - 2 * (n - 2)) / 3, by omega⟩ :
      Fin H.edgeFinset.card) = e := Fin.ext (by dsimp; omega)
  have h2 : (⟨(2 * (n - 2) + 3 * e.val + c.val - 2 * (n - 2)) % 3, hmod⟩ : Fin 2) = c :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2]

private theorem dualPackAux_S (t : Fin 1 → ℝ) (x : Fin (n - 2) → Fin 2 → ℝ)
    (rV : Fin H.edgeFinset.card → Fin 2 → ℝ) (sV : Fin H.edgeFinset.card → ℝ)
    (e : Fin H.edgeFinset.card) :
    Fin.append t (dualPackAux H x rV sV) (dualIdxS H e) = sV e := by
  simp only [dualIdxS, Fin.append_right, dualPackAux]
  have hnot : ¬(2 * (n - 2) + 3 * e.val + 2 < 2 * (n - 2)) := by omega
  have hnot2 : ¬((2 * (n - 2) + 3 * e.val + 2 - 2 * (n - 2)) % 3 < 2) := by omega
  simp only [hnot, hnot2, ↓reduceDIte]
  have h1 : (⟨(2 * (n - 2) + 3 * e.val + 2 - 2 * (n - 2)) / 3, by omega⟩ :
      Fin H.edgeFinset.card) = e := Fin.ext (by dsimp; omega)
  rw [h1]

private theorem dual_isCompact_of_bounds
    {C : Set (Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card)) → ℝ)}
    (hcl : IsClosed C)
    (hB : ∃ B : ℝ, ∀ u ∈ C,
      |u (dualIdxT H)| ≤ B ∧
      (∀ s c, |u (dualIdxX H s c)| ≤ B) ∧
      (∀ e c, |u (dualIdxR H e c)| ≤ B) ∧
      (∀ e, |u (dualIdxS H e)| ≤ B)) : IsCompact C := by
  rcases hB with ⟨B, hB⟩
  have hbox : IsCompact (Set.pi Set.univ fun _ :
      Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card)) ↦ Set.Icc (-B) B) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset hcl fun u hu idx _ ↦ ?_
  rcases hB u hu with ⟨hT, hX, hR, hS⟩
  rw [Set.mem_Icc, ← abs_le]
  by_cases h0 : idx.val = 0
  · have : idx = dualIdxT H := Fin.ext h0
    rw [this]; exact hT
  · by_cases hlt2 : idx.val - 1 < 2 * (n - 2)
    · have hs : (idx.val - 1) / 2 < n - 2 := by omega
      have hc : (idx.val - 1) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : idx = dualIdxX H ⟨(idx.val - 1) / 2, hs⟩ ⟨(idx.val - 1) % 2, hc⟩ :=
        Fin.ext (by simp [dualIdxX]; omega)
      rw [this]; exact hX _ _
    · have hrem : idx.val - 1 - 2 * (n - 2) < 3 * H.edgeFinset.card := by have := idx.isLt; omega
      have he : (idx.val - 1 - 2 * (n - 2)) / 3 < H.edgeFinset.card := by omega
      set rem := (idx.val - 1 - 2 * (n - 2)) % 3
      have hrem3 : rem < 3 := Nat.mod_lt _ (by norm_num)
      by_cases hr2 : rem < 2
      · have : idx = dualIdxR H ⟨(idx.val - 1 - 2 * (n - 2)) / 3, he⟩ ⟨rem, hr2⟩ :=
          Fin.ext (by simp [dualIdxR, rem]; omega)
        rw [this]; exact hR _ _
      · have : idx = dualIdxS H ⟨(idx.val - 1 - 2 * (n - 2)) / 3, he⟩ :=
          Fin.ext (by simp [dualIdxS]; omega)
        rw [this]; exact hS _

private theorem dualCommonIneqs_card_deg :
    (dualCommonIneqs P H).card ≤ 4 * (n - 2) + 2 ∧
      (dualCommonIneqs P H).sup MvPolynomial.totalDegree ≤ 1 := by
  classical
  let boxIneqs := Finset.univ.biUnion fun s : Fin (n - 2) ↦
    Finset.univ.biUnion fun c : Fin 2 ↦
      ({MvPolynomial.C (P.boxMin c) - MvPolynomial.X (dualIdxX H s c),
        MvPolynomial.X (dualIdxX H s c) - MvPolynomial.C (P.boxMax c)} :
        Finset (MvPolynomial _ ℝ))
  let tIneqs : Finset (MvPolynomial _ ℝ) :=
    {-MvPolynomial.X (dualIdxT H), MvPolynomial.X (dualIdxT H) - MvPolynomial.C P.boundingBoxDiam}
  have hbox_c : boxIneqs.card ≤ 4 * (n - 2) := by
    calc boxIneqs.card ≤ ∑ _s : Fin (n - 2), 4 :=
          (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two).trans
              (by decide)))
      _ = 4 * (n - 2) := by simp [mul_comm]
  have ht_c : tIneqs.card ≤ 2 := Finset.card_le_two
  have hbox_d : boxIneqs.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [boxIneqs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨s, c, rfl | rfl⟩
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (by simp)
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (by simp)
  have ht_d : tIneqs.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [tIneqs, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact (BasicClosedSemialgSet.totalDegree_neg_le _).trans (by simp)
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (by simp)
  have heq : dualCommonIneqs P H = boxIneqs ∪ tIneqs := by
    ext p
    simp only [dualCommonIneqs, boxIneqs, tIneqs, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  rw [heq]
  refine ⟨(Finset.card_union_le _ _).trans (by omega), ?_⟩
  rw [Finset.sup_union]; omega

private theorem eval_dualCommonIneqs_iff
    (u : Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card)) → ℝ) :
    (∀ p ∈ dualCommonIneqs P H, MvPolynomial.eval u p ≤ 0) ↔
      (∀ s : Fin (n - 2), (fun c ↦ u (dualIdxX H s c)) ∈ P.boundingBox) ∧
      0 ≤ u (dualIdxT H) ∧ u (dualIdxT H) ≤ P.boundingBoxDiam := by
  classical
  simp only [dualCommonIneqs, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    refine ⟨fun s ↦ P.mem_boundingBox_iff.mpr fun c ↦ ?_, ?_, ?_⟩
    · have h1 := h _ (Or.inl ⟨s, c, Or.inl rfl⟩)
      have h2 := h _ (Or.inl ⟨s, c, Or.inr rfl⟩)
      simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_nonpos] at h1 h2
      exact ⟨h1, h2⟩
    · have h1 := h _ (Or.inr (Or.inl rfl))
      simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h1
      exact h1
    · have h1 := h _ (Or.inr (Or.inr rfl))
      simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonpos] at h1
      exact h1
  · rintro ⟨hx, ht0, htd⟩ p hp
    rcases hp with ⟨s, c, rfl | rfl⟩ | rfl | rfl
    · have hsc := (P.mem_boundingBox_iff.mp (hx s)) c
      simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_nonpos]; exact hsc.1
    · have hsc := (P.mem_boundingBox_iff.mp (hx s)) c
      simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_nonpos]; exact hsc.2
    · simp only [map_neg, MvPolynomial.eval_X, neg_nonpos]; exact ht0
    · simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonpos]; exact htd

private theorem eval_dualYPoly
    (u : Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card)) → ℝ)
    (e : Fin H.edgeFinset.card) (c : Fin 2) :
    MvPolynomial.eval u (dualYPoly P H eEdge e c) =
      FullSteinerTopology.vertexPos P (fun s j ↦ u (dualIdxX H s j))
          (dualEdgeEndpoints H eEdge e).1 c -
        FullSteinerTopology.vertexPos P (fun s j ↦ u (dualIdxX H s j))
          (dualEdgeEndpoints H eEdge e).2 c := by
  have hv : ∀ v, MvPolynomial.eval u (dualVPoly P H v c) =
      FullSteinerTopology.vertexPos P (fun s j ↦ u (dualIdxX H s j)) v c := fun v ↦ by
    cases v <;> simp [dualVPoly]
  simp only [dualYPoly, map_sub, hv]

private theorem dualYPoly_deg (e : Fin H.edgeFinset.card) (c : Fin 2) :
    (dualYPoly P H eEdge e c).totalDegree ≤ 1 := by
  have hv : ∀ v, (dualVPoly P H v c).totalDegree ≤ 1 := fun v ↦ by cases v <;> simp [dualVPoly]
  exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le (hv _) (hv _))

private theorem dualTPoly_deg (q : Fin H.edgeFinset.card → ℕ) (e : Fin H.edgeFinset.card) :
    (dualTPoly H q e).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_mul _ _).trans
    (by rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X])

private theorem dual_box_coord_bound :
    ∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ z : Fin 2 → ℝ, z ∈ P.boundingBox → ∀ c : Fin 2, |z c| ≤ Bx := by
  refine ⟨max (max |P.boxMin 0| |P.boxMax 0|) (max |P.boxMin 1| |P.boxMax 1|),
    le_trans (abs_nonneg _) (le_trans (le_max_left _ _) (le_max_left _ _)), fun z hz c ↦ ?_⟩
  have hmem := (P.mem_boundingBox_iff.mp hz) c
  rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
  · have h1 : |z 0| ≤ max |P.boxMin 0| |P.boxMax 0| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (P.boxMin 0), le_max_left |P.boxMin 0| |P.boxMax 0|],
        by linarith [le_abs_self (P.boxMax 0), le_max_right |P.boxMin 0| |P.boxMax 0|]⟩
    exact h1.trans (le_max_left _ _)
  · have h1 : |z 1| ≤ max |P.boxMin 1| |P.boxMax 1| :=
      abs_le.mpr ⟨by linarith [neg_abs_le (P.boxMin 1), le_max_left |P.boxMin 1| |P.boxMax 1|],
        by linarith [le_abs_self (P.boxMax 1), le_max_right |P.boxMin 1| |P.boxMax 1|]⟩
    exact h1.trans (le_max_right _ _)

private def DualFixedLiftSpec (q : Fin H.edgeFinset.card → ℕ) : Prop :=
  let S := dualFixedLift P H eEdge q
  IsCompact S.carrier ∧
    S.numConstraints ≤ 4 * (n - 2) + 7 * H.edgeFinset.card + 2 ∧
    S.maxDegree ≤ max 2 (metricPolyDegree P.metric) ∧
    S.projCarrier = {tv : Fin 1 → ℝ |
      0 ≤ tv 0 ∧ tv 0 ≤ P.boundingBoxDiam ∧
      ∃ x : Fin (n - 2) → (Fin 2 → ℝ), (∀ s, x s ∈ P.boundingBox) ∧
        ∀ e : H.edgeFinset,
          FullSteinerTopology.edgeLength P x e.val ≤ tv 0 * (q (eEdge.symm e) : ℝ)}

private theorem dual_card_biUnion_triple_le {α β : Type*} [Fintype α] [DecidableEq β]
    (f g h : α → β) :
    (Finset.univ.biUnion fun a ↦ ({f a, g a, h a} : Finset β)).card ≤ 3 * Fintype.card α := by
  calc (Finset.univ.biUnion fun a ↦ ({f a, g a, h a} : Finset β)).card
      ≤ ∑ _a : α, 3 :=
        (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
    _ = 3 * Fintype.card α := by simp [mul_comm]

private theorem dual_card_biUnion_quad_le {α β : Type*} [Fintype α] [DecidableEq β]
    (f g h k : α → β) :
    (Finset.univ.biUnion fun a ↦ ({f a, g a, h a, k a} : Finset β)).card ≤
      4 * Fintype.card α := by
  calc (Finset.univ.biUnion fun a ↦ ({f a, g a, h a, k a} : Finset β)).card
      ≤ ∑ _a : α, 4 :=
        (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1))
    _ = 4 * Fintype.card α := by simp [mul_comm]

private noncomputable def dualZeroAuxEqs :
    Finset (MvPolynomial (Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ) := by
  classical
  exact Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
    ({MvPolynomial.X (dualIdxR H e 0), MvPolynomial.X (dualIdxR H e 1),
      MvPolynomial.X (dualIdxS H e)} : Finset (MvPolynomial _ ℝ))

private theorem dualZeroAux_isCompact
    (met : Finset (MvPolynomial (Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ)) :
    IsCompact (BasicClosedSemialgSet.mk (dualZeroAuxEqs H)
      (dualCommonIneqs P H ∪ met)).carrier := by
  classical
  obtain ⟨Bx, _, hBx⟩ := dual_box_coord_bound P
  refine dual_isCompact_of_bounds H (BasicClosedSemialgSet.isClosed_carrier _)
    ⟨max P.boundingBoxDiam Bx, fun u hu ↦ ?_⟩
  rw [BasicClosedSemialgSet.mem_carrier_iff] at hu
  obtain ⟨hx, ht0, htd⟩ := (eval_dualCommonIneqs_iff P H u).mp
    fun p hp ↦ hu.2 p (Finset.mem_union_left _ hp)
  refine ⟨by rw [abs_of_nonneg ht0]; exact htd.trans (le_max_left _ _),
    fun s c ↦ (hBx _ (hx s) c).trans (le_max_right _ _), fun e c ↦ ?_, fun e ↦ ?_⟩
  · rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · have h0 := hu.1 (MvPolynomial.X (dualIdxR H e 0))
        (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by simp⟩)
      rw [MvPolynomial.eval_X] at h0; rw [h0, abs_zero]
      exact P.boundingBoxDiam_nonneg.trans (le_max_left _ _)
    · have h0 := hu.1 (MvPolynomial.X (dualIdxR H e 1))
        (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by simp⟩)
      rw [MvPolynomial.eval_X] at h0; rw [h0, abs_zero]
      exact P.boundingBoxDiam_nonneg.trans (le_max_left _ _)
  · have h0 := hu.1 (MvPolynomial.X (dualIdxS H e))
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by simp⟩)
    rw [MvPolynomial.eval_X] at h0; rw [h0, abs_zero]
    exact P.boundingBoxDiam_nonneg.trans (le_max_left _ _)

private theorem dual_projCarrier_eq (q : Fin H.edgeFinset.card → ℕ)
    (eqs met : Finset (MvPolynomial (Fin (1 + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ))
    (hfwd : ∀ (tv : Fin 1 → ℝ) (y : Fin (2 * (n - 2) + 3 * H.edgeFinset.card) → ℝ),
      (∀ p ∈ eqs, MvPolynomial.eval (Fin.append tv y) p = 0) →
      (∀ p ∈ met, MvPolynomial.eval (Fin.append tv y) p ≤ 0) →
      0 ≤ tv 0 → tv 0 ≤ P.boundingBoxDiam →
      ∀ e0 : Fin H.edgeFinset.card,
        lpNorm P.metric
          (FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).1 -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).2) ≤ tv 0 * (q e0 : ℝ))
    (hbwd : ∀ (tv : Fin 1 → ℝ),
      0 ≤ tv 0 → tv 0 ≤ P.boundingBoxDiam →
      ∀ (x : Fin (n - 2) → (Fin 2 → ℝ)), (∀ s, x s ∈ P.boundingBox) →
      (∀ e : H.edgeFinset,
        FullSteinerTopology.edgeLength P x e.val ≤ tv 0 * (q (eEdge.symm e) : ℝ)) →
      ∃ (rV : Fin H.edgeFinset.card → Fin 2 → ℝ) (sV : Fin H.edgeFinset.card → ℝ),
        (∀ p ∈ eqs, MvPolynomial.eval (Fin.append tv (dualPackAux H x rV sV)) p = 0) ∧
        (∀ p ∈ met, MvPolynomial.eval (Fin.append tv (dualPackAux H x rV sV)) p ≤ 0)) :
    (BasicClosedSemialgSet.mk eqs (dualCommonIneqs P H ∪ met)).projCarrier =
      {tv : Fin 1 → ℝ |
        0 ≤ tv 0 ∧ tv 0 ≤ P.boundingBoxDiam ∧
        ∃ x : Fin (n - 2) → (Fin 2 → ℝ), (∀ s, x s ∈ P.boundingBox) ∧
          ∀ e : H.edgeFinset,
            FullSteinerTopology.edgeLength P x e.val ≤ tv 0 * (q (eEdge.symm e) : ℝ)} := by
  ext tv
  simp only [BasicClosedSemialgSet.mem_projCarrier_iff, BasicClosedSemialgSet.mem_carrier_iff,
    Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, heqU, hineqU⟩
    obtain ⟨hx, ht0, htd⟩ := (eval_dualCommonIneqs_iff P H (Fin.append tv y)).mp
      fun p hp ↦ hineqU p (Finset.mem_union_left _ hp)
    simp only [dualIdxT, Fin.append_left] at ht0 htd
    refine ⟨ht0, htd, fun s c ↦ Fin.append tv y (dualIdxX H s c), hx, fun e ↦ ?_⟩
    set e0 := eEdge.symm e
    have he_eq : e.val =
        s((dualEdgeEndpoints H eEdge e0).1, (dualEdgeEndpoints H eEdge e0).2) := by
      have := dualEdgeEndpoints_eq H eEdge e0; simpa [e0] using this
    rw [he_eq, FullSteinerTopology.edgeLength_mk]
    exact hfwd tv y heqU (fun p hp ↦ hineqU p (Finset.mem_union_right _ hp)) ht0 htd e0
  · rintro ⟨ht0, htd, x, hx, hbd⟩
    obtain ⟨rV, sV, heqM, hineqM⟩ := hbwd tv ht0 htd x hx hbd
    refine ⟨dualPackAux H x rV sV, heqM, fun p hp ↦ ?_⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · refine (eval_dualCommonIneqs_iff P H _).mpr ⟨?_, ?_, ?_⟩ p hp
      · intro s; convert hx s using 1; ext c; exact dualPackAux_X H tv x rV sV s c
      · rw [dualPackAux_T]; exact ht0
      · rw [dualPackAux_T]; exact htd
    · exact hineqM p hp

private theorem dualFixedLift_spec_infty (q : Fin H.edgeFinset.card → ℕ)
    (hmet : P.metric = .infty) :
    DualFixedLiftSpec P H eEdge q := by
  unfold DualFixedLiftSpec
  classical
  obtain ⟨hcom_c, hcom_d⟩ := dualCommonIneqs_card_deg P H
  let d := H.edgeFinset.card
  let eqs := dualZeroAuxEqs H
  let met := Finset.univ.biUnion fun e : Fin d ↦
    Finset.univ.biUnion fun c : Fin 2 ↦
      ({dualYPoly P H eEdge e c - dualTPoly H q e,
        -dualYPoly P H eEdge e c - dualTPoly H q e} : Finset (MvPolynomial _ ℝ))
  have hS : dualFixedLift P H eEdge q = ⟨eqs, dualCommonIneqs P H ∪ met⟩ := by
    apply BasicClosedSemialgSet.ext <;>
      (ext p; simp [dualFixedLift, hmet, eqs, dualZeroAuxEqs, met, d])
  dsimp only; rw [hS]
  have heqs_c : eqs.card ≤ 3 * d := by
    simpa [eqs, dualZeroAuxEqs, d] using dual_card_biUnion_triple_le
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (dualIdxR H e 0))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (dualIdxR H e 1))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (dualIdxS H e))
  have hmet_c : met.card ≤ 4 * d := by
    calc met.card ≤ ∑ _e : Fin d, 4 :=
          (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two).trans
              (by decide)))
      _ = 4 * d := by simp [mul_comm]
  have heqs_d : eqs.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [eqs, dualZeroAuxEqs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨e, rfl | rfl | rfl⟩ <;> simp
  have hmet_d : met.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨e, c, rfl | rfl⟩
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le (dualYPoly_deg P H eEdge e c) (dualTPoly_deg H q e))
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((BasicClosedSemialgSet.totalDegree_neg_le _).trans (dualYPoly_deg P H eEdge e c))
          (dualTPoly_deg H q e))
  refine ⟨dualZeroAux_isCompact P H met, ?_, ?_, ?_⟩
  · rw [BasicClosedSemialgSet.numConstraints_eq]; dsimp only
    have := Finset.card_union_le (dualCommonIneqs P H) met
    omega
  · rw [BasicClosedSemialgSet.maxDegree_eq]; dsimp only
    rw [Finset.sup_union, hmet, metricPolyDegree_infty]
    omega
  · refine dual_projCarrier_eq P H eEdge q eqs met ?_ ?_
    · intro tv y _ hineqM _ _ e0
      rw [hmet, lpNorm_infty_eq, max_le_iff]
      have hcoord : ∀ c : Fin 2,
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).1 c -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).2 c| ≤ tv 0 * (q e0 : ℝ) := fun c ↦ by
        have h1 := hineqM (dualYPoly P H eEdge e0 c - dualTPoly H q e0)
          (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, by simp⟩⟩)
        have h2 := hineqM (-dualYPoly P H eEdge e0 c - dualTPoly H q e0)
          (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, by simp⟩⟩)
        simp only [map_sub, map_neg, eval_dualYPoly, dualTPoly, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, dualIdxT, Fin.append_left, sub_nonpos] at h1 h2
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      exact ⟨hcoord 0, hcoord 1⟩
    · intro tv _ _ x _ hbd
      refine ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · simp only [eqs, dualZeroAuxEqs, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ⟨e, rfl | rfl | rfl⟩
        · simp [dualPackAux_R]
        · simp [dualPackAux_R]
        · simp [dualPackAux_S]
      · simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hp
        have hx_eq : (fun s j ↦ Fin.append tv (dualPackAux H x (fun _ _ ↦ 0) (fun _ ↦ 0))
            (dualIdxX H s j)) = x := by ext s j; exact dualPackAux_X H tv x _ _ s j
        rcases hp with ⟨e, c, rfl | rfl⟩ <;>
        · have hb := hbd (eEdge e)
          rw [dualEdgeEndpoints_eq H eEdge e, FullSteinerTopology.edgeLength_mk, hmet,
            lpNorm_infty_eq] at hb
          have hc : |FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 c -
              FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 c| ≤
              tv 0 * (q e : ℝ) := by
            fin_cases c
            · exact (le_max_left _ _).trans (by simpa using hb)
            · exact (le_max_right _ _).trans (by simpa using hb)
          simp only [map_sub, map_neg, eval_dualYPoly, dualTPoly, map_mul, MvPolynomial.eval_C,
            MvPolynomial.eval_X, dualPackAux_T, hx_eq, sub_nonpos]
          linarith [le_abs_self (FullSteinerTopology.vertexPos P x
              (dualEdgeEndpoints H eEdge e).1 c -
            FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 c),
            neg_le_abs (FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 c -
              FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 c)]

private theorem dualFixedLift_spec_l1 (q : Fin H.edgeFinset.card → ℕ)
    {r : ℚ} {hr : 1 ≤ r} (hmet : P.metric = .rat r hr) (hr1 : r = 1) :
    DualFixedLiftSpec P H eEdge q := by
  unfold DualFixedLiftSpec
  classical
  obtain ⟨hcom_c, hcom_d⟩ := dualCommonIneqs_card_deg P H
  let d := H.edgeFinset.card
  let eqs := dualZeroAuxEqs H
  let met := Finset.univ.biUnion fun e : Fin d ↦
    ({dualYPoly P H eEdge e 0 + dualYPoly P H eEdge e 1 - dualTPoly H q e,
      dualYPoly P H eEdge e 0 - dualYPoly P H eEdge e 1 - dualTPoly H q e,
      -dualYPoly P H eEdge e 0 + dualYPoly P H eEdge e 1 - dualTPoly H q e,
      -dualYPoly P H eEdge e 0 - dualYPoly P H eEdge e 1 - dualTPoly H q e} :
      Finset (MvPolynomial _ ℝ))
  have hS : dualFixedLift P H eEdge q = ⟨eqs, dualCommonIneqs P H ∪ met⟩ := by
    apply BasicClosedSemialgSet.ext <;>
      (ext p; simp [dualFixedLift, hmet, hr1, eqs, dualZeroAuxEqs, met, d])
  dsimp only; rw [hS]
  have heqs_c : eqs.card ≤ 3 * d := by
    simpa [eqs, dualZeroAuxEqs, d] using dual_card_biUnion_triple_le
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (dualIdxR H e 0))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (dualIdxR H e 1))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (dualIdxS H e))
  have hmet_c : met.card ≤ 4 * d := by
    simpa [d] using dual_card_biUnion_quad_le
      (fun e : Fin d ↦ dualYPoly P H eEdge e 0 + dualYPoly P H eEdge e 1 - dualTPoly H q e)
      (fun e : Fin d ↦ dualYPoly P H eEdge e 0 - dualYPoly P H eEdge e 1 - dualTPoly H q e)
      (fun e : Fin d ↦ -dualYPoly P H eEdge e 0 + dualYPoly P H eEdge e 1 - dualTPoly H q e)
      (fun e : Fin d ↦ -dualYPoly P H eEdge e 0 - dualYPoly P H eEdge e 1 - dualTPoly H q e)
  have heqs_d : eqs.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [eqs, dualZeroAuxEqs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨e, rfl | rfl | rfl⟩ <;> simp
  have hmet_d : met.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨e, rfl | rfl | rfl | rfl⟩
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans
          (max_le (dualYPoly_deg P H eEdge e 0) (dualYPoly_deg P H eEdge e 1)))
          (dualTPoly_deg H q e))
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
          (max_le (dualYPoly_deg P H eEdge e 0) (dualYPoly_deg P H eEdge e 1)))
          (dualTPoly_deg H q e))
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans
          (max_le ((BasicClosedSemialgSet.totalDegree_neg_le _).trans
              (dualYPoly_deg P H eEdge e 0))
            (dualYPoly_deg P H eEdge e 1)))
          (dualTPoly_deg H q e))
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
          (max_le ((BasicClosedSemialgSet.totalDegree_neg_le _).trans
              (dualYPoly_deg P H eEdge e 0))
            (dualYPoly_deg P H eEdge e 1)))
          (dualTPoly_deg H q e))
  refine ⟨dualZeroAux_isCompact P H met, ?_, ?_, ?_⟩
  · rw [BasicClosedSemialgSet.numConstraints_eq]; dsimp only
    have := Finset.card_union_le (dualCommonIneqs P H) met
    omega
  · rw [BasicClosedSemialgSet.maxDegree_eq]; dsimp only
    rw [Finset.sup_union]
    simp only [hmet, metricPolyDegree_rat, hr1, ↓reduceIte]
    omega
  · refine dual_projCarrier_eq P H eEdge q eqs met ?_ ?_
    · intro tv y _ hineqM _ _ e0
      rw [hmet]
      have hr1' : (LpMetricParam.rat r hr) = .rat 1 le_rfl := by subst hr1; rfl
      rw [hr1', lpNorm_one_eq]
      have hpp := hineqM _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl⟩)
      have hpm := hineqM _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
        simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)⟩)
      have hmp := hineqM _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr (Or.inl rfl))⟩)
      have hmm := hineqM _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr (Or.inr rfl))⟩)
      simp only [map_sub, map_add, map_neg, eval_dualYPoly, dualTPoly, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, dualIdxT, Fin.append_left, sub_nonpos]
        at hpp hpm hmp hmm
      simp only [Pi.sub_apply]
      rcases abs_cases (FullSteinerTopology.vertexPos P
          (fun s j ↦ Fin.append tv y (dualIdxX H s j)) (dualEdgeEndpoints H eEdge e0).1 0 -
        FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
          (dualEdgeEndpoints H eEdge e0).2 0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      rcases abs_cases (FullSteinerTopology.vertexPos P
          (fun s j ↦ Fin.append tv y (dualIdxX H s j)) (dualEdgeEndpoints H eEdge e0).1 1 -
        FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
          (dualEdgeEndpoints H eEdge e0).2 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      linarith
    · intro tv _ _ x _ hbd
      refine ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · simp only [eqs, dualZeroAuxEqs, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ⟨e, rfl | rfl | rfl⟩
        · simp [dualPackAux_R]
        · simp [dualPackAux_R]
        · simp [dualPackAux_S]
      · simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hp
        have hx_eq : (fun s j ↦ Fin.append tv (dualPackAux H x (fun _ _ ↦ 0) (fun _ ↦ 0))
            (dualIdxX H s j)) = x := by ext s j; exact dualPackAux_X H tv x _ _ s j
        rcases hp with ⟨e, rfl | rfl | rfl | rfl⟩ <;>
        · have hb := hbd (eEdge e)
          rw [dualEdgeEndpoints_eq H eEdge e, FullSteinerTopology.edgeLength_mk, hmet] at hb
          have hr1' : (LpMetricParam.rat r hr) = .rat 1 le_rfl := by subst hr1; rfl
          rw [hr1', lpNorm_one_eq] at hb
          simp only [map_sub, map_add, map_neg, eval_dualYPoly, dualTPoly, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, dualPackAux_T, hx_eq, sub_nonpos]
          have hb' : |FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 0 -
              FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 0| +
            |FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 1 -
              FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 1| ≤
              tv 0 * (q e : ℝ) := by simpa using hb
          linarith [le_abs_self (FullSteinerTopology.vertexPos P x
              (dualEdgeEndpoints H eEdge e).1 0 -
            FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 0),
            neg_le_abs (FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 0 -
              FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 0),
            le_abs_self (FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 1 -
              FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 1),
            neg_le_abs (FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 1 -
              FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 1)]

private theorem dualFixedLift_spec_lrat (q : Fin H.edgeFinset.card → ℕ)
    {r : ℚ} {hr : 1 ≤ r} (hmet : P.metric = .rat r hr) (hr1 : r ≠ 1) :
    DualFixedLiftSpec P H eEdge q := by
  unfold DualFixedLiftSpec
  classical
  obtain ⟨Bx, hBx_nn, hBx⟩ := dual_box_coord_bound P
  obtain ⟨hcom_c, hcom_d⟩ := dualCommonIneqs_card_deg P H
  let d := H.edgeFinset.card
  let a := r.num.natAbs
  let b := r.den
  have hb_pos : 0 < b := r.den_pos
  have ha_eq : a = r.num.toNat := by
    have hnn : 0 ≤ r.num := Rat.num_nonneg.mpr (le_trans zero_le_one hr)
    omega
  let eqs := Finset.univ.biUnion fun e : Fin d ↦
    ({MvPolynomial.X (dualIdxS H e) ^ b - dualTPoly H q e,
      MvPolynomial.X (dualIdxR H e 0) ^ (2 * b) - (dualYPoly P H eEdge e 0) ^ 2,
      MvPolynomial.X (dualIdxR H e 1) ^ (2 * b) - (dualYPoly P H eEdge e 1) ^ 2} :
      Finset (MvPolynomial _ ℝ))
  let met := Finset.univ.biUnion fun e : Fin d ↦
    ({-MvPolynomial.X (dualIdxR H e 0), -MvPolynomial.X (dualIdxR H e 1),
      -MvPolynomial.X (dualIdxS H e),
      MvPolynomial.X (dualIdxR H e 0) ^ a + MvPolynomial.X (dualIdxR H e 1) ^ a -
        MvPolynomial.X (dualIdxS H e) ^ a} : Finset (MvPolynomial _ ℝ))
  have hS : dualFixedLift P H eEdge q = ⟨eqs, dualCommonIneqs P H ∪ met⟩ := by
    apply BasicClosedSemialgSet.ext <;> (
      ext p
      simp only [dualFixedLift, hmet, hr1, ↓reduceIte, eqs, met, a, b, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact Iff.rfl)
  dsimp only; rw [hS]
  have heqs_c : eqs.card ≤ 3 * d := by
    simpa [d] using dual_card_biUnion_triple_le
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (dualIdxS H e) ^ b - dualTPoly H q e)
      (fun e : Fin d ↦
        MvPolynomial.X (R := ℝ) (dualIdxR H e 0) ^ (2 * b) - (dualYPoly P H eEdge e 0) ^ 2)
      (fun e : Fin d ↦
        MvPolynomial.X (R := ℝ) (dualIdxR H e 1) ^ (2 * b) - (dualYPoly P H eEdge e 1) ^ 2)
  have hmet_c : met.card ≤ 4 * d := by
    simpa [d] using dual_card_biUnion_quad_le
      (fun e : Fin d ↦ -MvPolynomial.X (R := ℝ) (dualIdxR H e 0))
      (fun e : Fin d ↦ -MvPolynomial.X (R := ℝ) (dualIdxR H e 1))
      (fun e : Fin d ↦ -MvPolynomial.X (R := ℝ) (dualIdxS H e))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (dualIdxR H e 0) ^ a +
        MvPolynomial.X (R := ℝ) (dualIdxR H e 1) ^ a -
        MvPolynomial.X (R := ℝ) (dualIdxS H e) ^ a)
  have heqs_d : eqs.sup MvPolynomial.totalDegree ≤ max 2 (max (2 * b) a) := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [eqs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨e, rfl | rfl | rfl⟩
    · refine (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans (by simp; omega)
      · exact (dualTPoly_deg H q e).trans (by omega)
    · refine (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans (by simp)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans
          ((Nat.mul_le_mul_left 2 (dualYPoly_deg P H eEdge e 0)).trans (by omega))
    · refine (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans (by simp)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans
          ((Nat.mul_le_mul_left 2 (dualYPoly_deg P H eEdge e 1)).trans (by omega))
  have hmet_d : met.sup MvPolynomial.totalDegree ≤ max 2 (max (2 * b) a) := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨e, rfl | rfl | rfl | rfl⟩
    · exact (BasicClosedSemialgSet.totalDegree_neg_le _).trans (by simp)
    · exact (BasicClosedSemialgSet.totalDegree_neg_le _).trans (by simp)
    · exact (BasicClosedSemialgSet.totalDegree_neg_le _).trans (by simp)
    · refine (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_add _ _).trans (max_le
          ((BasicClosedSemialgSet.totalDegree_pow_le _ _).trans (by simp))
          ((BasicClosedSemialgSet.totalDegree_pow_le _ _).trans (by simp)))
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let qMax : ℝ := ((Finset.univ.sup q : ℕ) : ℝ)
    let B : ℝ := max (max P.boundingBoxDiam Bx) (max (qMax * P.boundingBoxDiam + 1) (2 * Bx + 1))
    refine dual_isCompact_of_bounds H (BasicClosedSemialgSet.isClosed_carrier _)
      ⟨B, fun u hu ↦ ?_⟩
    rw [BasicClosedSemialgSet.mem_carrier_iff] at hu
    obtain ⟨hx, ht0, htd⟩ := (eval_dualCommonIneqs_iff P H u).mp
      fun p hp ↦ hu.2 p (Finset.mem_union_left _ hp)
    have hpow_le : ∀ (z M : ℝ) (k : ℕ), 0 ≤ z → 0 ≤ M → 1 ≤ k → z ^ k ≤ M → z ≤ M + 1 := by
      intro z M k hz hM hk hzk
      by_cases hz1 : z ≤ 1
      · linarith
      · push Not at hz1
        have hzk1 : z ≤ z ^ k := by
          calc z = z ^ 1 := (pow_one z).symm
            _ ≤ z ^ k := pow_le_pow_right₀ hz1.le hk
        linarith
    have hv_mem : ∀ v, FullSteinerTopology.vertexPos P (fun s j ↦ u (dualIdxX H s j)) v ∈
        P.boundingBox := fun v ↦ by
      cases v with
      | inl i => simp [P.pos_mem_boundingBox i]
      | inr s => simp [hx s]
    refine ⟨by rw [abs_of_nonneg ht0]; exact (htd.trans (le_max_left _ _)).trans (le_max_left _ _),
      fun s c ↦ ((hBx _ (hx s) c).trans (le_max_right _ _)).trans (le_max_left _ _),
      fun e c ↦ ?_, fun e ↦ ?_⟩
    · have hr_nn : 0 ≤ u (dualIdxR H e c) := by
        rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
        · have h0 := hu.2 _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
              simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl⟩))
          simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h0; exact h0
        · have h0 := hu.2 _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
              simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)⟩))
          simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h0; exact h0
      have hr_eq : u (dualIdxR H e c) ^ (2 * b) =
          (FullSteinerTopology.vertexPos P (fun s j ↦ u (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e).1 c -
           FullSteinerTopology.vertexPos P (fun s j ↦ u (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e).2 c) ^ 2 := by
        rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
        · have h0 := hu.1 _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)⟩)
          simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_dualYPoly, sub_eq_zero] at h0
          exact h0
        · have h0 := hu.1 _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr rfl)⟩)
          simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_dualYPoly, sub_eq_zero] at h0
          exact h0
      have hy_le : |FullSteinerTopology.vertexPos P (fun s j ↦ u (dualIdxX H s j))
          (dualEdgeEndpoints H eEdge e).1 c -
        FullSteinerTopology.vertexPos P (fun s j ↦ u (dualIdxX H s j))
          (dualEdgeEndpoints H eEdge e).2 c| ≤ 2 * Bx := by
        have h1 := hBx _ (hv_mem (dualEdgeEndpoints H eEdge e).1) c
        have h2 := hBx _ (hv_mem (dualEdgeEndpoints H eEdge e).2) c
        exact (abs_sub _ _).trans (by linarith)
      have hrb : u (dualIdxR H e c) ^ b ≤ 2 * Bx := by
        have hsq : (u (dualIdxR H e c) ^ b) ^ 2 ≤ (2 * Bx) ^ 2 := by
          rw [← pow_mul, mul_comm b 2, hr_eq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hy_le 2
        nlinarith [pow_nonneg hr_nn b]
      rw [abs_of_nonneg hr_nn]
      exact ((hpow_le _ _ b hr_nn (by linarith) hb_pos hrb).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    · have hs_nn : 0 ≤ u (dualIdxS H e) := by
        have h0 := hu.2 _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inr (Or.inl rfl))⟩))
        simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h0; exact h0
      have hs_eq : u (dualIdxS H e) ^ b = (q e : ℝ) * u (dualIdxT H) := by
        have h0 := hu.1 _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl⟩)
        simp only [map_sub, map_pow, MvPolynomial.eval_X, dualTPoly, map_mul,
          MvPolynomial.eval_C, sub_eq_zero] at h0
        exact h0
      have hq_le : (q e : ℝ) ≤ qMax := by
        dsimp only [qMax]
        exact_mod_cast Finset.le_sup (f := q) (Finset.mem_univ e)
      have hs_le : u (dualIdxS H e) ^ b ≤ qMax * P.boundingBoxDiam := by
        rw [hs_eq]
        exact mul_le_mul hq_le htd ht0 (Nat.cast_nonneg _)
      rw [abs_of_nonneg hs_nn]
      exact ((hpow_le _ _ b hs_nn (mul_nonneg (Nat.cast_nonneg _) P.boundingBoxDiam_nonneg)
        hb_pos hs_le).trans (le_max_left _ _)).trans (le_max_right _ _)
  · rw [BasicClosedSemialgSet.numConstraints_eq]; dsimp only
    have := Finset.card_union_le (dualCommonIneqs P H) met
    omega
  · rw [BasicClosedSemialgSet.maxDegree_eq]; dsimp only
    rw [Finset.sup_union]
    simp only [hmet, metricPolyDegree_rat, hr1, ↓reduceIte]
    omega
  · have hrR_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)
    have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have ha_cast : (a : ℝ) = (r.num : ℝ) := by
      have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr (le_trans zero_le_one hr)
      have h : (a : ℤ) = r.num := by rw [ha_eq]; exact Int.toNat_of_nonneg hnum_nn
      exact_mod_cast h
    have hr_div : (r : ℝ) = (a : ℝ) / (b : ℝ) := by rw [ha_cast, Rat.cast_def]
    have hpow_rpow : ∀ (z w : ℝ), 0 ≤ z → z ^ b = w → z ^ a = w ^ (r : ℝ) := fun z w hz hzb ↦ by
      rw [← hzb, hr_div, ← Real.rpow_natCast z a, ← Real.rpow_natCast z b, ← Real.rpow_mul hz]
      congr 1; field_simp [hbR_pos.ne']
    refine dual_projCarrier_eq P H eEdge q eqs met ?_ ?_
    · intro tv y heqU hineqM ht0 _ e0
      rw [hmet, lpNorm_rat_eq hr]
      set rv0 := Fin.append tv y (dualIdxR H e0 0)
      set rv1 := Fin.append tv y (dualIdxR H e0 1)
      set sv := Fin.append tv y (dualIdxS H e0)
      have hrv0 : 0 ≤ rv0 := by
        have h0 := hineqM _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl⟩)
        simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h0; exact h0
      have hrv1 : 0 ≤ rv1 := by
        have h0 := hineqM _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)⟩)
        simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h0; exact h0
      have hsv : 0 ≤ sv := by
        have h0 := hineqM _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (Or.inl rfl))⟩)
        simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h0; exact h0
      have hsb : sv ^ b = (q e0 : ℝ) * tv 0 := by
        have h0 := heqU _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl⟩)
        simp only [map_sub, map_pow, MvPolynomial.eval_X, dualTPoly, map_mul,
          MvPolynomial.eval_C, dualIdxT, Fin.append_left, sub_eq_zero] at h0
        exact h0
      have hr0b2 : rv0 ^ (2 * b) =
          (FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).1 0 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).2 0) ^ 2 := by
        have h0 := heqU _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)⟩)
        simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_dualYPoly, sub_eq_zero] at h0
        exact h0
      have hr1b2 : rv1 ^ (2 * b) =
          (FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).1 1 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).2 1) ^ 2 := by
        have h0 := heqU _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr rfl)⟩)
        simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_dualYPoly, sub_eq_zero] at h0
        exact h0
      have hineq : rv0 ^ a + rv1 ^ a ≤ sv ^ a := by
        have h0 := hineqM _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (Or.inr rfl))⟩)
        simp only [map_sub, map_add, map_pow, MvPolynomial.eval_X, sub_nonpos] at h0
        exact h0
      have hr0b : rv0 ^ b =
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).1 0 -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).2 0| := by
        have hsq : (rv0 ^ b) ^ 2 =
            |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
              (dualEdgeEndpoints H eEdge e0).1 0 -
            FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
              (dualEdgeEndpoints H eEdge e0).2 0| ^ 2 := by
          rw [← pow_mul, mul_comm b 2, hr0b2, sq_abs]
        nlinarith [pow_nonneg hrv0 b, abs_nonneg (FullSteinerTopology.vertexPos P
            (fun s j ↦ Fin.append tv y (dualIdxX H s j)) (dualEdgeEndpoints H eEdge e0).1 0 -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).2 0)]
      have hr1b : rv1 ^ b =
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).1 1 -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).2 1| := by
        have hsq : (rv1 ^ b) ^ 2 =
            |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
              (dualEdgeEndpoints H eEdge e0).1 1 -
            FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
              (dualEdgeEndpoints H eEdge e0).2 1| ^ 2 := by
          rw [← pow_mul, mul_comm b 2, hr1b2, sq_abs]
        nlinarith [pow_nonneg hrv1 b, abs_nonneg (FullSteinerTopology.vertexPos P
            (fun s j ↦ Fin.append tv y (dualIdxX H s j)) (dualEdgeEndpoints H eEdge e0).1 1 -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
            (dualEdgeEndpoints H eEdge e0).2 1)]
      have hsum_rpow :
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
              (dualEdgeEndpoints H eEdge e0).1 0 -
            FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
              (dualEdgeEndpoints H eEdge e0).2 0| ^ (r : ℝ) +
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
              (dualEdgeEndpoints H eEdge e0).1 1 -
            FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append tv y (dualIdxX H s j))
              (dualEdgeEndpoints H eEdge e0).2 1| ^ (r : ℝ) ≤
            (tv 0 * (q e0 : ℝ)) ^ (r : ℝ) := by
        rw [← hpow_rpow rv0 _ hrv0 hr0b, ← hpow_rpow rv1 _ hrv1 hr1b,
          ← hpow_rpow sv _ hsv (by rw [hsb, mul_comm])]
        exact hineq
      have hfinal := Real.rpow_le_rpow (by positivity) hsum_rpow
        (one_div_nonneg.mpr hrR_pos.le)
      rw [← Real.rpow_mul (mul_nonneg ht0 (Nat.cast_nonneg _)), mul_one_div_cancel hrR_pos.ne',
        Real.rpow_one] at hfinal
      exact hfinal
    · intro tv ht0 _ x _ hbd
      have hexR : ∀ e : Fin d, ∃ r0 r1 sV : ℝ,
          0 ≤ r0 ∧ 0 ≤ r1 ∧ 0 ≤ sV ∧ sV ^ b = (q e : ℝ) * tv 0 ∧
          r0 ^ (2 * b) = (FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 0 -
            FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 0) ^ 2 ∧
          r1 ^ (2 * b) = (FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 1 -
            FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 1) ^ 2 ∧
          r0 ^ a + r1 ^ a ≤ sV ^ a := fun e ↦ by
        let dy0 := FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 0 -
          FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 0
        let dy1 := FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).1 1 -
          FullSteinerTopology.vertexPos P x (dualEdgeEndpoints H eEdge e).2 1
        let r0 := |dy0| ^ (1 / (b : ℝ))
        let r1 := |dy1| ^ (1 / (b : ℝ))
        let sV := ((q e : ℝ) * tv 0) ^ (1 / (b : ℝ))
        have hqt_nn : 0 ≤ (q e : ℝ) * tv 0 := mul_nonneg (Nat.cast_nonneg _) ht0
        have hr0b : r0 ^ b = |dy0| := by
          dsimp only [r0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
            one_div_mul_cancel hbR_pos.ne', Real.rpow_one]
        have hr1b : r1 ^ b = |dy1| := by
          dsimp only [r1]; rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
            one_div_mul_cancel hbR_pos.ne', Real.rpow_one]
        have hsb : sV ^ b = (q e : ℝ) * tv 0 := by
          dsimp only [sV]; rw [← Real.rpow_natCast, ← Real.rpow_mul hqt_nn,
            one_div_mul_cancel hbR_pos.ne', Real.rpow_one]
        refine ⟨r0, r1, sV, Real.rpow_nonneg (abs_nonneg _) _, Real.rpow_nonneg (abs_nonneg _) _,
          Real.rpow_nonneg hqt_nn _, hsb, ?_, ?_, ?_⟩
        · rw [mul_comm 2 b, pow_mul, hr0b, sq_abs]
        · rw [mul_comm 2 b, pow_mul, hr1b, sq_abs]
        · rw [hpow_rpow r0 _ (Real.rpow_nonneg (abs_nonneg _) _) hr0b,
            hpow_rpow r1 _ (Real.rpow_nonneg (abs_nonneg _) _) hr1b,
            hpow_rpow sV _ (Real.rpow_nonneg hqt_nn _) hsb]
          have hb := hbd (eEdge e)
          rw [dualEdgeEndpoints_eq H eEdge e, FullSteinerTopology.edgeLength_mk, hmet,
            lpNorm_rat_eq hr] at hb
          have hle : (|dy0| ^ (r : ℝ) + |dy1| ^ (r : ℝ)) ^ (1 / (r : ℝ)) ≤
              (q e : ℝ) * tv 0 := by
            simpa [dy0, dy1, mul_comm] using hb
          have hp := Real.rpow_le_rpow (by positivity) hle hrR_pos.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hrR_pos.ne',
            Real.rpow_one] at hp
      choose r0 r1 sV hr0 hr1' hs0 hsb hr0b hr1b hineq_ab using hexR
      let rV : Fin d → Fin 2 → ℝ := fun e c ↦ if c = 0 then r0 e else r1 e
      have hx_eq : (fun s j ↦ Fin.append tv (dualPackAux H x rV sV) (dualIdxX H s j)) = x := by
        ext s j; exact dualPackAux_X H tv x rV sV s j
      refine ⟨rV, sV, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · simp only [eqs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rcases hp with ⟨e, rfl | rfl | rfl⟩
        · simp only [map_sub, map_pow, MvPolynomial.eval_X, dualTPoly, map_mul,
            MvPolynomial.eval_C, dualPackAux_S, dualPackAux_T, sub_eq_zero]
          exact hsb e
        · simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_dualYPoly, dualPackAux_R, rV,
            ↓reduceIte, hx_eq, sub_eq_zero]
          exact hr0b e
        · simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_dualYPoly, dualPackAux_R, rV,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hx_eq, sub_eq_zero]
          exact hr1b e
      · simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rcases hp with ⟨e, rfl | rfl | rfl | rfl⟩
        · simp only [map_neg, MvPolynomial.eval_X, dualPackAux_R, rV, ↓reduceIte, neg_nonpos]
          exact hr0 e
        · simp only [map_neg, MvPolynomial.eval_X, dualPackAux_R, rV,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, neg_nonpos]
          exact hr1' e
        · simp only [map_neg, MvPolynomial.eval_X, dualPackAux_S, neg_nonpos]
          exact hs0 e
        · simp only [map_sub, map_add, map_pow, MvPolynomial.eval_X, dualPackAux_R,
            dualPackAux_S, rV, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, sub_nonpos]
          exact hineq_ab e

/-- Full specification of `dualFixedLift P H eEdge q`: compact carrier, `O(n)` constraints,
constant metric-dependent degree, and exact projection onto feasible bottleneck values `t`. -/
theorem dualFixedLift_spec (q : Fin H.edgeFinset.card → ℕ) :
    let S := dualFixedLift P H eEdge q
    IsCompact S.carrier ∧
      S.numConstraints ≤ 4 * (n - 2) + 7 * H.edgeFinset.card + 2 ∧
      S.maxDegree ≤ max 2 (metricPolyDegree P.metric) ∧
      S.projCarrier = {tv : Fin 1 → ℝ |
        0 ≤ tv 0 ∧ tv 0 ≤ P.boundingBoxDiam ∧
        ∃ x : Fin (n - 2) → (Fin 2 → ℝ), (∀ s, x s ∈ P.boundingBox) ∧
          ∀ e : H.edgeFinset,
            FullSteinerTopology.edgeLength P x e.val ≤ tv 0 * (q (eEdge.symm e) : ℝ)} := by
  cases hmet : P.metric with
  | infty =>
    have h := dualFixedLift_spec_infty P H eEdge q hmet
    unfold DualFixedLiftSpec at h
    rwa [hmet] at h
  | rat r hr =>
    by_cases hr1 : r = 1
    · have h := dualFixedLift_spec_l1 P H eEdge q hmet hr1
      unfold DualFixedLiftSpec at h
      rwa [hmet] at h
    · have h := dualFixedLift_spec_lrat P H eEdge q hmet hr1
      unfold DualFixedLiftSpec at h
      rwa [hmet] at h

end DualLift

end Papers.arxiv_2608_00795
