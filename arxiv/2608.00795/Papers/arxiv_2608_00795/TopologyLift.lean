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

public import Papers.arxiv_2608_00795.Defs
public import Papers.arxiv_2608_00795.FullSteiner
public import Papers.arxiv_2608_00795.ConvexBody
public import Papers.arxiv_2608_00795.SemialgLift
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Compact Semialgebraic Lifts for Fixed Full Steiner Topologies

This module constructs the explicit compact basic closed semialgebraic lifts `thresholdBodyLift`
(`L_{H, M}`, `main.tex:458–469`) and `compactCountBodyLift` (`main.tex:368–379`) on `O(n)`
variables and constraints with metric-dependent degree, and proves `TauCeti.IsSemialgebraic`
membership for `thresholdBody P H M` and `compactCountBody P H`.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

/-! ## Explicit Compact Semialgebraic Lifts of `K_{H, M}` and `compactCountBody P H` -/

/-- Constant polynomial degree bound depending only on the fixed `L_p` metric (`main.tex` §2.1). -/
def metricPolyDegree : LpMetricParam → ℕ
  | .infty => 1
  | .rat q _ => if q = 1 then 1 else max (2 * q.den) q.num.natAbs

/-- Value of `metricPolyDegree` for `L_∞`. -/
@[simp]
theorem metricPolyDegree_infty : metricPolyDegree .infty = 1 := by rfl

/-- Value of `metricPolyDegree` for rational `L_q`. -/
theorem metricPolyDegree_rat {q : ℚ} (hq : 1 ≤ q) :
    metricPolyDegree (.rat q hq) = if q = 1 then 1 else max (2 * q.den) q.num.natAbs := by rfl

section TopologyLift

variable {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
  (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset)

private noncomputable def liftIdxQ (e : Fin H.edgeFinset.card) :
    Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  Fin.castAdd _ e

private noncomputable def liftIdxX (s : Fin (n - 2)) (c : Fin 2) :
    Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  Fin.natAdd H.edgeFinset.card ⟨2 * s.val + c.val, by omega⟩

private noncomputable def liftIdxR (e : Fin H.edgeFinset.card) (c : Fin 2) :
    Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  Fin.natAdd H.edgeFinset.card ⟨2 * (n - 2) + 3 * e.val + c.val, by omega⟩

private noncomputable def liftIdxS (e : Fin H.edgeFinset.card) :
    Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  Fin.natAdd H.edgeFinset.card ⟨2 * (n - 2) + 3 * e.val + 2, by omega⟩

private noncomputable def liftEdgeEndpoints (e : Fin H.edgeFinset.card) :
    (Fin n ⊕ Fin (n - 2)) × (Fin n ⊕ Fin (n - 2)) :=
  let h := exists_endpoints_of_mem_edgeSet ((FullSteinerTopology.mem_edgeFinset H _).mp (eEdge e).2)
  (Classical.choose h, Classical.choose (Classical.choose_spec h))

private theorem liftEdgeEndpoints_eq (e : Fin H.edgeFinset.card) :
    (eEdge e).val = s((liftEdgeEndpoints H eEdge e).1, (liftEdgeEndpoints H eEdge e).2) := by
  let h := exists_endpoints_of_mem_edgeSet ((FullSteinerTopology.mem_edgeFinset H _).mp (eEdge e).2)
  exact (Classical.choose_spec (Classical.choose_spec h)).1

private noncomputable def liftVPoly (v : Fin n ⊕ Fin (n - 2)) (c : Fin 2) :
    MvPolynomial (Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ :=
  match v with
  | Sum.inl i => MvPolynomial.C (P.pos i c)
  | Sum.inr s => MvPolynomial.X (liftIdxX H s c)

private noncomputable def liftYPoly (e : Fin H.edgeFinset.card) (c : Fin 2) :
    MvPolynomial (Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ :=
  liftVPoly P H (liftEdgeEndpoints H eEdge e).1 c -
    liftVPoly P H (liftEdgeEndpoints H eEdge e).2 c

private noncomputable def liftTPoly (e : Fin H.edgeFinset.card) :
    MvPolynomial (Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ :=
  MvPolynomial.C P.R * MvPolynomial.X (liftIdxQ H e)

private noncomputable def liftCommonIneqs (cap : ℝ) (isSumCap : Bool) :
    Finset (MvPolynomial (Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ) := by
  classical
  let boxIneqs := Finset.univ.biUnion fun s : Fin (n - 2) ↦
    Finset.univ.biUnion fun c : Fin 2 ↦
      ({MvPolynomial.C (P.boxMin c) - MvPolynomial.X (liftIdxX H s c),
        MvPolynomial.X (liftIdxX H s c) - MvPolynomial.C (P.boxMax c)} :
        Finset (MvPolynomial _ ℝ))
  let qNonneg := Finset.univ.image fun e : Fin H.edgeFinset.card ↦
    -(MvPolynomial.X (liftIdxQ H e) : MvPolynomial _ ℝ)
  let capIneqs : Finset (MvPolynomial _ ℝ) :=
    if isSumCap then
      {(∑ e : Fin H.edgeFinset.card, MvPolynomial.X (liftIdxQ H e)) - MvPolynomial.C cap}
    else Finset.univ.image fun e : Fin H.edgeFinset.card ↦
      MvPolynomial.X (liftIdxQ H e) - MvPolynomial.C cap
  exact boxIneqs ∪ qNonneg ∪ capIneqs

private noncomputable def buildTopologyLift (cap : ℝ) (isSumCap : Bool) :
    BasicClosedSemialgSet (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) := by
  classical
  let common := liftCommonIneqs P H cap isSumCap
  exact match P.metric with
  | .infty =>
    let eqs := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
      ({MvPolynomial.X (liftIdxR H e 0), MvPolynomial.X (liftIdxR H e 1),
        MvPolynomial.X (liftIdxS H e)} : Finset (MvPolynomial _ ℝ))
    let met := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
      Finset.univ.biUnion fun c : Fin 2 ↦
        ({liftYPoly P H eEdge e c - liftTPoly P H e,
          -liftYPoly P H eEdge e c - liftTPoly P H e} : Finset (MvPolynomial _ ℝ))
    ⟨eqs, common ∪ met⟩
  | .rat q _ =>
    if q = 1 then
      let eqs := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
        ({MvPolynomial.X (liftIdxR H e 0), MvPolynomial.X (liftIdxR H e 1),
          MvPolynomial.X (liftIdxS H e)} : Finset (MvPolynomial _ ℝ))
      let met := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
        ({liftYPoly P H eEdge e 0 + liftYPoly P H eEdge e 1 - liftTPoly P H e,
          liftYPoly P H eEdge e 0 - liftYPoly P H eEdge e 1 - liftTPoly P H e,
          -liftYPoly P H eEdge e 0 + liftYPoly P H eEdge e 1 - liftTPoly P H e,
          -liftYPoly P H eEdge e 0 - liftYPoly P H eEdge e 1 - liftTPoly P H e} :
          Finset (MvPolynomial _ ℝ))
      ⟨eqs, common ∪ met⟩
    else
      let a := q.num.natAbs
      let b := q.den
      let eqs := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
        ({MvPolynomial.X (liftIdxS H e) ^ b - liftTPoly P H e,
          MvPolynomial.X (liftIdxR H e 0) ^ (2 * b) - (liftYPoly P H eEdge e 0) ^ 2,
          MvPolynomial.X (liftIdxR H e 1) ^ (2 * b) - (liftYPoly P H eEdge e 1) ^ 2} :
          Finset (MvPolynomial _ ℝ))
      let met := Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
        ({-MvPolynomial.X (liftIdxR H e 0), -MvPolynomial.X (liftIdxR H e 1),
          -MvPolynomial.X (liftIdxS H e),
          MvPolynomial.X (liftIdxR H e 0) ^ a + MvPolynomial.X (liftIdxR H e 1) ^ a -
            MvPolynomial.X (liftIdxS H e) ^ a} : Finset (MvPolynomial _ ℝ))
      ⟨eqs, common ∪ met⟩

private def packAux (x : Fin (n - 2) → Fin 2 → ℝ) (rV : Fin H.edgeFinset.card → Fin 2 → ℝ)
    (sV : Fin H.edgeFinset.card → ℝ) : Fin (2 * (n - 2) + 3 * H.edgeFinset.card) → ℝ :=
  fun k ↦
    if h1 : k.val < 2 * (n - 2) then
      x ⟨k.val / 2, by omega⟩ ⟨k.val % 2, Nat.mod_lt _ (by omega)⟩
    else
      let off := k.val - 2 * (n - 2)
      if h2 : off % 3 < 2 then
        rV ⟨off / 3, by omega⟩ ⟨off % 3, h2⟩
      else
        sV ⟨off / 3, by omega⟩

private theorem packAux_Q (q : Fin H.edgeFinset.card → ℝ) (x rV sV) (e : Fin H.edgeFinset.card) :
    Fin.append q (packAux H x rV sV) (liftIdxQ H e) = q e := by
  simp [liftIdxQ]

private theorem packAux_X (q : Fin H.edgeFinset.card → ℝ) (x rV sV) (s : Fin (n - 2)) (c : Fin 2) :
    Fin.append q (packAux H x rV sV) (liftIdxX H s c) = x s c := by
  simp only [liftIdxX, Fin.append_right, packAux]
  have hlt : 2 * s.val + c.val < 2 * (n - 2) := by omega
  simp only [hlt, ↓reduceDIte]
  have h1 : (⟨(2 * s.val + c.val) / 2, by omega⟩ : Fin (n - 2)) = s := Fin.ext (by dsimp; omega)
  have h2 : (⟨(2 * s.val + c.val) % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2) = c :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2]

private theorem packAux_R (q : Fin H.edgeFinset.card → ℝ) (x rV sV)
    (e : Fin H.edgeFinset.card) (c : Fin 2) :
    Fin.append q (packAux H x rV sV) (liftIdxR H e c) = rV e c := by
  simp only [liftIdxR, Fin.append_right, packAux]
  have hnot : ¬(2 * (n - 2) + 3 * e.val + c.val < 2 * (n - 2)) := by omega
  have hlt2 : (2 * (n - 2) + 3 * e.val + c.val - 2 * (n - 2)) % 3 < 2 := by omega
  simp only [hnot, hlt2, ↓reduceDIte]
  have h1 : (⟨(2 * (n - 2) + 3 * e.val + c.val - 2 * (n - 2)) / 3, by omega⟩ :
      Fin H.edgeFinset.card) = e := Fin.ext (by dsimp; omega)
  have h2 : (⟨(2 * (n - 2) + 3 * e.val + c.val - 2 * (n - 2)) % 3, hlt2⟩ : Fin 2) = c :=
    Fin.ext (by dsimp; omega)
  rw [h1, h2]

private theorem packAux_S (q : Fin H.edgeFinset.card → ℝ) (x rV sV) (e : Fin H.edgeFinset.card) :
    Fin.append q (packAux H x rV sV) (liftIdxS H e) = sV e := by
  simp only [liftIdxS, Fin.append_right, packAux]
  have hnot : ¬(2 * (n - 2) + 3 * e.val + 2 < 2 * (n - 2)) := by omega
  have hnot2 : ¬((2 * (n - 2) + 3 * e.val + 2 - 2 * (n - 2)) % 3 < 2) := by omega
  simp only [hnot, hnot2, ↓reduceDIte]
  have h1 : (⟨(2 * (n - 2) + 3 * e.val + 2 - 2 * (n - 2)) / 3, by omega⟩ :
      Fin H.edgeFinset.card) = e := Fin.ext (by dsimp; omega)
  rw [h1]

private theorem isCompact_of_lift_bounds
    {C : Set (Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) → ℝ)}
    (hcl : IsClosed C)
    (hB : ∃ B : ℝ, ∀ u ∈ C,
      (∀ e, |u (liftIdxQ H e)| ≤ B) ∧
      (∀ s c, |u (liftIdxX H s c)| ≤ B) ∧
      (∀ e c, |u (liftIdxR H e c)| ≤ B) ∧
      (∀ e, |u (liftIdxS H e)| ≤ B)) : IsCompact C := by
  rcases hB with ⟨B, hB⟩
  let d := H.edgeFinset.card
  have hbox : IsCompact (Set.pi Set.univ fun _ : Fin (d + (2 * (n - 2) + 3 * d)) ↦
      Set.Icc (-B) B) := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine hbox.of_isClosed_subset hcl fun u hu idx _ ↦ ?_
  rcases hB u hu with ⟨hQ, hX, hR, hS⟩
  rw [Set.mem_Icc, ← abs_le]
  by_cases hlt : idx.val < d
  · have : idx = liftIdxQ H ⟨idx.val, hlt⟩ := Fin.ext rfl
    rw [this]; exact hQ _
  · by_cases hlt2 : idx.val - d < 2 * (n - 2)
    · have hs : (idx.val - d) / 2 < n - 2 := by omega
      have hc : (idx.val - d) % 2 < 2 := Nat.mod_lt _ (by norm_num)
      have : idx = liftIdxX H ⟨(idx.val - d) / 2, hs⟩ ⟨(idx.val - d) % 2, hc⟩ :=
        Fin.ext (by simp [liftIdxX]; omega)
      rw [this]; exact hX _ _
    · have hrem : idx.val - d - 2 * (n - 2) < 3 * d := by have := idx.isLt; omega
      have he : (idx.val - d - 2 * (n - 2)) / 3 < d := by omega
      set rem := (idx.val - d - 2 * (n - 2)) % 3
      have hrem3 : rem < 3 := Nat.mod_lt _ (by norm_num)
      by_cases hr2 : rem < 2
      · have : idx = liftIdxR H ⟨(idx.val - d - 2 * (n - 2)) / 3, he⟩ ⟨rem, hr2⟩ :=
          Fin.ext (by simp [liftIdxR, rem]; omega)
        rw [this]; exact hR _ _
      · have : idx = liftIdxS H ⟨(idx.val - d - 2 * (n - 2)) / 3, he⟩ :=
          Fin.ext (by simp [liftIdxS]; omega)
        rw [this]; exact hS _

private theorem liftCommonIneqs_card_deg (cap : ℝ) (isSumCap : Bool) :
    (liftCommonIneqs P H cap isSumCap).card ≤ 4 * (n - 2) + 2 * H.edgeFinset.card + 1 ∧
      (liftCommonIneqs P H cap isSumCap).sup MvPolynomial.totalDegree ≤ 1 := by
  classical
  let d := H.edgeFinset.card
  let boxIneqs := Finset.univ.biUnion fun s : Fin (n - 2) ↦
    Finset.univ.biUnion fun c : Fin 2 ↦
      ({MvPolynomial.C (P.boxMin c) - MvPolynomial.X (liftIdxX H s c),
        MvPolynomial.X (liftIdxX H s c) - MvPolynomial.C (P.boxMax c)} :
        Finset (MvPolynomial _ ℝ))
  let qNonneg := Finset.univ.image fun e : Fin d ↦
    -(MvPolynomial.X (liftIdxQ H e) : MvPolynomial _ ℝ)
  let capIneqs : Finset (MvPolynomial _ ℝ) :=
    if isSumCap then {(∑ e : Fin d, MvPolynomial.X (liftIdxQ H e)) - MvPolynomial.C cap}
    else Finset.univ.image fun e : Fin d ↦ MvPolynomial.X (liftIdxQ H e) - MvPolynomial.C cap
  have hbox_c : boxIneqs.card ≤ 4 * (n - 2) := by
    calc boxIneqs.card ≤ ∑ s : Fin (n - 2), (Finset.univ.biUnion fun c : Fin 2 ↦
            ({MvPolynomial.C (P.boxMin c) - MvPolynomial.X (liftIdxX H s c),
              MvPolynomial.X (liftIdxX H s c) - MvPolynomial.C (P.boxMax c)} :
              Finset (MvPolynomial _ ℝ))).card := Finset.card_biUnion_le
      _ ≤ ∑ _s : Fin (n - 2), 4 := Finset.sum_le_sum fun s _ ↦
            (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two).trans
              (by decide))
      _ = 4 * (n - 2) := by simp [mul_comm]
  have hqnn_c : qNonneg.card ≤ d := Finset.card_image_le.trans (by simp)
  have hcap_c : capIneqs.card ≤ d + 1 := by
    cases isSumCap
    · simp only [capIneqs, Bool.false_eq_true, ↓reduceIte]
      exact Finset.card_image_le.trans (by simp)
    · simp [capIneqs]
  have hbox_d : boxIneqs.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [boxIneqs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨s, c, rfl | rfl⟩
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (by simp)
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (by simp)
  have hqnn_d : qNonneg.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    rcases Finset.mem_image.mp hp with ⟨e, _, rfl⟩
    exact (BasicClosedSemialgSet.totalDegree_neg_le _).trans (by simp)
  have hcap_d : capIneqs.sup MvPolynomial.totalDegree ≤ 1 := by
    cases isSumCap
    · simp only [capIneqs, Bool.false_eq_true, ↓reduceIte]
      refine Finset.sup_le fun p hp ↦ ?_
      rcases Finset.mem_image.mp hp with ⟨e, _, rfl⟩
      exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (by simp)
    · simp only [capIneqs, ↓reduceIte, Finset.sup_singleton]
      refine (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le ?_ (by simp))
      exact (BasicClosedSemialgSet.totalDegree_sum_le _ _).trans (Finset.sup_le fun _ _ ↦ by simp)
  refine ⟨?_, ?_⟩
  · change (boxIneqs ∪ qNonneg ∪ capIneqs).card ≤ 4 * (n - 2) + 2 * d + 1
    have hu1 := Finset.card_union_le (boxIneqs ∪ qNonneg) capIneqs
    have hu2 := Finset.card_union_le boxIneqs qNonneg
    omega
  · change (boxIneqs ∪ qNonneg ∪ capIneqs).sup MvPolynomial.totalDegree ≤ 1
    rw [Finset.sup_union, Finset.sup_union]
    omega

private theorem eval_liftCommonIneqs_iff (cap : ℝ) (isSumCap : Bool)
    (u : Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) → ℝ) :
    (∀ p ∈ liftCommonIneqs P H cap isSumCap, MvPolynomial.eval u p ≤ 0) ↔
      (∀ s : Fin (n - 2), (fun c ↦ u (liftIdxX H s c)) ∈ P.boundingBox) ∧
      (∀ e : Fin H.edgeFinset.card, 0 ≤ u (liftIdxQ H e)) ∧
      (if isSumCap then ∑ e, u (liftIdxQ H e) ≤ cap else ∀ e, u (liftIdxQ H e) ≤ cap) := by
  classical
  simp only [liftCommonIneqs, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  constructor
  · intro h
    refine ⟨fun s ↦ (P.mem_boundingBox_iff).mpr fun c ↦ ?_, fun e ↦ ?_, ?_⟩
    · have h1 := h _ (Or.inl (Or.inl ⟨s, c, Or.inl rfl⟩))
      have h2 := h _ (Or.inl (Or.inl ⟨s, c, Or.inr rfl⟩))
      simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_nonpos] at h1 h2
      exact ⟨h1, h2⟩
    · have h1 := h _ (Or.inl (Or.inr ⟨e, rfl⟩))
      simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h1
      exact h1
    · cases isSumCap
      · simp only [Bool.false_eq_true, ↓reduceIte]
        intro e
        have h1 := h _ (Or.inr (by
          simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨e, rfl⟩))
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonpos] at h1
        exact h1
      · simp only [↓reduceIte]
        have h1 := h ((∑ e : Fin H.edgeFinset.card, MvPolynomial.X (liftIdxQ H e)) -
          MvPolynomial.C cap) (Or.inr (by simp))
        simp only [map_sub, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonpos] at h1
        exact h1
  · rintro ⟨hx, hqnn, hcap⟩ p hp
    rcases hp with (⟨s, c, rfl | rfl⟩ | ⟨e, rfl⟩) | hcp
    · have hsc := (P.mem_boundingBox_iff.mp (hx s)) c
      simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_nonpos]; exact hsc.1
    · have hsc := (P.mem_boundingBox_iff.mp (hx s)) c
      simp only [map_sub, MvPolynomial.eval_C, MvPolynomial.eval_X, sub_nonpos]; exact hsc.2
    · simp only [map_neg, MvPolynomial.eval_X, neg_nonpos]; exact hqnn e
    · cases isSumCap
      · simp only [Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_univ,
          true_and] at hcp hcap
        rcases hcp with ⟨e, rfl⟩
        simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonpos]
        exact hcap e
      · simp only [↓reduceIte, Finset.mem_singleton] at hcp hcap
        subst hcp
        simp only [map_sub, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_nonpos]
        exact hcap

private theorem eval_liftYPoly
    (u : Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) → ℝ)
    (e : Fin H.edgeFinset.card) (c : Fin 2) :
    MvPolynomial.eval u (liftYPoly P H eEdge e c) =
      FullSteinerTopology.vertexPos P (fun s j ↦ u (liftIdxX H s j))
          (liftEdgeEndpoints H eEdge e).1 c -
        FullSteinerTopology.vertexPos P (fun s j ↦ u (liftIdxX H s j))
          (liftEdgeEndpoints H eEdge e).2 c := by
  have hv : ∀ v, MvPolynomial.eval u (liftVPoly P H v c) =
      FullSteinerTopology.vertexPos P (fun s j ↦ u (liftIdxX H s j)) v c := fun v ↦ by
    cases v <;> simp [liftVPoly]
  simp only [liftYPoly, map_sub, hv]

private theorem liftYPoly_deg (e : Fin H.edgeFinset.card) (c : Fin 2) :
    (liftYPoly P H eEdge e c).totalDegree ≤ 1 := by
  have hv : ∀ v, (liftVPoly P H v c).totalDegree ≤ 1 := fun v ↦ by cases v <;> simp [liftVPoly]
  exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le (hv _) (hv _))

private theorem liftTPoly_deg (e : Fin H.edgeFinset.card) :
    (liftTPoly P H e).totalDegree ≤ 1 :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp)

private theorem box_coord_bound :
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

private theorem q_le_cap_of_common (cap : ℝ) (isSumCap : Bool)
    (u : Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) → ℝ)
    (hqnn : ∀ e, 0 ≤ u (liftIdxQ H e))
    (hcap : if isSumCap then ∑ e, u (liftIdxQ H e) ≤ cap else ∀ e, u (liftIdxQ H e) ≤ cap)
    (e : Fin H.edgeFinset.card) : u (liftIdxQ H e) ≤ cap := by
  cases isSumCap
  · simpa using hcap e
  · simp only [↓reduceIte] at hcap
    exact (Finset.single_le_sum (fun e' _ ↦ hqnn e') (Finset.mem_univ e)).trans hcap

private def BuildTopologyLiftSpec (cap : ℝ) (isSumCap : Bool) : Prop :=
  let S := buildTopologyLift P H eEdge cap isSumCap
  IsCompact S.carrier ∧
    S.numConstraints ≤ 4 * (n - 2) + 9 * H.edgeFinset.card + 1 ∧
    S.maxDegree ≤ max 2 (metricPolyDegree P.metric) ∧
    S.projCarrier = {q : Fin H.edgeFinset.card → ℝ |
      (q ∘ eEdge.symm) ∈ countBody P H ∧
      if isSumCap then ∑ e, q e ≤ cap else ∀ e, q e ≤ cap}

private theorem lift_card_biUnion_triple_le {α β : Type*} [Fintype α] [DecidableEq β]
    (f g h : α → β) :
    (Finset.univ.biUnion fun a ↦ ({f a, g a, h a} : Finset β)).card ≤ 3 * Fintype.card α := by
  calc (Finset.univ.biUnion fun a ↦ ({f a, g a, h a} : Finset β)).card
      ≤ ∑ _a : α, 3 :=
        (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
    _ = 3 * Fintype.card α := by simp [mul_comm]

private theorem lift_card_biUnion_quad_le {α β : Type*} [Fintype α] [DecidableEq β]
    (f g h k : α → β) :
    (Finset.univ.biUnion fun a ↦ ({f a, g a, h a, k a} : Finset β)).card ≤
      4 * Fintype.card α := by
  calc (Finset.univ.biUnion fun a ↦ ({f a, g a, h a, k a} : Finset β)).card
      ≤ ∑ _a : α, 4 :=
        (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)) 1))
    _ = 4 * Fintype.card α := by simp [mul_comm]

private noncomputable def liftZeroAuxEqs :
    Finset (MvPolynomial (Fin (H.edgeFinset.card +
      (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ) := by
  classical
  exact Finset.univ.biUnion fun e : Fin H.edgeFinset.card ↦
    ({MvPolynomial.X (liftIdxR H e 0), MvPolynomial.X (liftIdxR H e 1),
      MvPolynomial.X (liftIdxS H e)} : Finset (MvPolynomial _ ℝ))

private theorem liftZeroAux_isCompact (cap : ℝ) (hcap : 0 ≤ cap) (isSumCap : Bool)
    (met : Finset (MvPolynomial (Fin (H.edgeFinset.card +
      (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ)) :
    IsCompact (BasicClosedSemialgSet.mk (liftZeroAuxEqs H)
      (liftCommonIneqs P H cap isSumCap ∪ met)).carrier := by
  classical
  obtain ⟨Bx, _, hBx⟩ := box_coord_bound P
  refine isCompact_of_lift_bounds H (BasicClosedSemialgSet.isClosed_carrier _)
    ⟨max cap Bx, fun u hu ↦ ?_⟩
  rw [BasicClosedSemialgSet.mem_carrier_iff] at hu
  obtain ⟨hx, hqnn, hcapU⟩ := (eval_liftCommonIneqs_iff P H cap isSumCap u).mp
    fun p hp ↦ hu.2 p (Finset.mem_union_left _ hp)
  refine ⟨fun e ↦ by
      rw [abs_of_nonneg (hqnn e)]
      exact (q_le_cap_of_common H cap isSumCap u hqnn hcapU e).trans (le_max_left _ _),
    fun s c ↦ (hBx _ (hx s) c).trans (le_max_right _ _), fun e c ↦ ?_, fun e ↦ ?_⟩
  · rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
    · have h0 := hu.1 (MvPolynomial.X (liftIdxR H e 0))
        (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by simp⟩)
      rw [MvPolynomial.eval_X] at h0; rw [h0, abs_zero]; exact hcap.trans (le_max_left _ _)
    · have h0 := hu.1 (MvPolynomial.X (liftIdxR H e 1))
        (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by simp⟩)
      rw [MvPolynomial.eval_X] at h0; rw [h0, abs_zero]; exact hcap.trans (le_max_left _ _)
  · have h0 := hu.1 (MvPolynomial.X (liftIdxS H e))
      (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by simp⟩)
    rw [MvPolynomial.eval_X] at h0; rw [h0, abs_zero]; exact hcap.trans (le_max_left _ _)

private theorem lift_projCarrier_eq (cap : ℝ) (isSumCap : Bool)
    (eqs met : Finset (MvPolynomial
      (Fin (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card))) ℝ))
    (hfwd : ∀ (q : Fin H.edgeFinset.card → ℝ)
      (y : Fin (2 * (n - 2) + 3 * H.edgeFinset.card) → ℝ),
      (∀ p ∈ eqs, MvPolynomial.eval (Fin.append q y) p = 0) →
      (∀ p ∈ met, MvPolynomial.eval (Fin.append q y) p ≤ 0) →
      (∀ e : Fin H.edgeFinset.card, 0 ≤ q e) →
      ∀ e0 : Fin H.edgeFinset.card,
        lpNorm P.metric (FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2) ≤ P.R * q e0)
    (hbwd : ∀ (q : Fin H.edgeFinset.card → ℝ),
      (∀ e : H.edgeFinset, 0 ≤ (q ∘ eEdge.symm) e) →
      ∀ (x : Fin (n - 2) → (Fin 2 → ℝ)), (∀ s, x s ∈ P.boundingBox) →
      (∀ e : H.edgeFinset,
        FullSteinerTopology.edgeLength P x e.val ≤ P.R * (q ∘ eEdge.symm) e) →
      ∃ (rV : Fin H.edgeFinset.card → Fin 2 → ℝ) (sV : Fin H.edgeFinset.card → ℝ),
        (∀ p ∈ eqs, MvPolynomial.eval (Fin.append q (packAux H x rV sV)) p = 0) ∧
        (∀ p ∈ met, MvPolynomial.eval (Fin.append q (packAux H x rV sV)) p ≤ 0)) :
    (BasicClosedSemialgSet.mk eqs (liftCommonIneqs P H cap isSumCap ∪ met)).projCarrier =
      {q : Fin H.edgeFinset.card → ℝ |
        (q ∘ eEdge.symm) ∈ countBody P H ∧
        if isSumCap then ∑ e, q e ≤ cap else ∀ e, q e ≤ cap} := by
  ext q
  simp only [BasicClosedSemialgSet.mem_projCarrier_iff, BasicClosedSemialgSet.mem_carrier_iff,
    Set.mem_ofPred_eq, mem_countBody_iff]
  constructor
  · rintro ⟨y, heqU, hineqU⟩
    obtain ⟨hx, hqnn, hcapU⟩ := (eval_liftCommonIneqs_iff P H cap isSumCap (Fin.append q y)).mp
      fun p hp ↦ hineqU p (Finset.mem_union_left _ hp)
    simp only [liftIdxQ, Fin.append_left] at hqnn hcapU
    refine ⟨⟨fun e ↦ hqnn (eEdge.symm e), fun s c ↦ Fin.append q y (liftIdxX H s c), hx,
      fun e ↦ ?_⟩, hcapU⟩
    set e0 := eEdge.symm e
    have he_eq : e.val =
        s((liftEdgeEndpoints H eEdge e0).1, (liftEdgeEndpoints H eEdge e0).2) := by
      have := liftEdgeEndpoints_eq H eEdge e0; simpa [e0] using this
    rw [he_eq, FullSteinerTopology.edgeLength_mk]
    exact hfwd q y heqU (fun p hp ↦ hineqU p (Finset.mem_union_right _ hp)) hqnn e0
  · rintro ⟨⟨hqnn, x, hx, hbd⟩, hcapQ⟩
    obtain ⟨rV, sV, heqM, hineqM⟩ := hbwd q hqnn x hx hbd
    refine ⟨packAux H x rV sV, heqM, fun p hp ↦ ?_⟩
    rcases Finset.mem_union.mp hp with hp | hp
    · refine (eval_liftCommonIneqs_iff P H cap isSumCap _).mpr ⟨?_, ?_, ?_⟩ p hp
      · intro s; convert hx s using 1; ext c; exact packAux_X H q x rV sV s c
      · intro e; rw [packAux_Q]; simpa using hqnn (eEdge e)
      · simp only [packAux_Q]; exact hcapQ
    · exact hineqM p hp

private theorem buildTopologyLift_spec_infty (cap : ℝ) (hcap : 0 ≤ cap) (isSumCap : Bool)
    (hmet : P.metric = .infty) :
    BuildTopologyLiftSpec P H eEdge cap isSumCap := by
  unfold BuildTopologyLiftSpec
  classical
  obtain ⟨hcom_c, hcom_d⟩ := liftCommonIneqs_card_deg P H cap isSumCap
  let d := H.edgeFinset.card
  let eqs := liftZeroAuxEqs H
  let met := Finset.univ.biUnion fun e : Fin d ↦
    Finset.univ.biUnion fun c : Fin 2 ↦
      ({liftYPoly P H eEdge e c - liftTPoly P H e,
        -liftYPoly P H eEdge e c - liftTPoly P H e} : Finset (MvPolynomial _ ℝ))
  have hS : buildTopologyLift P H eEdge cap isSumCap =
      ⟨eqs, liftCommonIneqs P H cap isSumCap ∪ met⟩ := by
    apply BasicClosedSemialgSet.ext <;>
      (ext p; simp [buildTopologyLift, hmet, eqs, liftZeroAuxEqs, met, d])
  dsimp only; rw [hS]
  have heqs_c : eqs.card ≤ 3 * d := by
    simpa [eqs, liftZeroAuxEqs, d] using lift_card_biUnion_triple_le
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (liftIdxR H e 0))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (liftIdxR H e 1))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (liftIdxS H e))
  have hmet_c : met.card ≤ 4 * d := by
    calc met.card ≤ ∑ _e : Fin d, 4 :=
          (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun _ _ ↦
            (Finset.card_biUnion_le).trans ((Finset.sum_le_sum fun _ _ ↦ Finset.card_le_two).trans
              (by decide)))
      _ = 4 * d := by simp [mul_comm]
  have heqs_d : eqs.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [eqs, liftZeroAuxEqs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨e, rfl | rfl | rfl⟩ <;> simp
  have hmet_d : met.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨e, c, rfl | rfl⟩
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le (liftYPoly_deg P H eEdge e c) (liftTPoly_deg P H e))
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((BasicClosedSemialgSet.totalDegree_neg_le _).trans (liftYPoly_deg P H eEdge e c))
          (liftTPoly_deg P H e))
  refine ⟨liftZeroAux_isCompact P H cap hcap isSumCap met, ?_, ?_, ?_⟩
  · rw [BasicClosedSemialgSet.numConstraints_eq]
    dsimp only
    have := Finset.card_union_le (liftCommonIneqs P H cap isSumCap) met
    omega
  · rw [BasicClosedSemialgSet.maxDegree_eq, Finset.sup_union]
    simp only [metricPolyDegree, hmet]
    omega
  · refine lift_projCarrier_eq P H eEdge cap isSumCap eqs met ?_ ?_
    · intro q y _ hineqM _ e0
      rw [hmet, lpNorm_infty_eq, max_le_iff]
      have hcoord : ∀ c : Fin 2,
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 c -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 c| ≤ P.R * q e0 := fun c ↦ by
        have h1 := hineqM (liftYPoly P H eEdge e0 c - liftTPoly P H e0)
          (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, by simp⟩⟩)
        have h2 := hineqM (-liftYPoly P H eEdge e0 c - liftTPoly P H e0)
          (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _,
            Finset.mem_biUnion.mpr ⟨c, Finset.mem_univ _, by simp⟩⟩)
        simp only [map_sub, map_neg, eval_liftYPoly, liftTPoly, map_mul, MvPolynomial.eval_C,
          MvPolynomial.eval_X, liftIdxQ, Fin.append_left, sub_nonpos] at h1 h2
        exact abs_le.mpr ⟨by linarith, h1⟩
      exact ⟨hcoord 0, hcoord 1⟩
    · intro q _ x _ hbd
      refine ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · simp only [eqs, liftZeroAuxEqs, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ⟨e, rfl | rfl | rfl⟩
        · simp [packAux_R]
        · simp [packAux_R]
        · simp [packAux_S]
      · simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rcases hp with ⟨e, c, rfl | rfl⟩
        · have hb := hbd (eEdge e)
          rw [liftEdgeEndpoints_eq H eEdge e, FullSteinerTopology.edgeLength_mk, hmet,
            lpNorm_infty_eq] at hb
          have hc : |FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 c -
              FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 c| ≤
              P.R * q e := by
            fin_cases c
            · exact (le_max_left _ _).trans (by simpa using hb)
            · exact (le_max_right _ _).trans (by simpa using hb)
          simp only [map_sub, eval_liftYPoly, liftTPoly, map_mul, MvPolynomial.eval_C,
            MvPolynomial.eval_X, packAux_Q, sub_nonpos]
          have hx_eq : (fun s j ↦ Fin.append q (packAux H x (fun _ _ ↦ 0) (fun _ ↦ 0))
              (liftIdxX H s j)) = x := by ext s j; exact packAux_X H q x _ _ s j
          rw [hx_eq]; exact (le_abs_self _).trans hc
        · have hb := hbd (eEdge e)
          rw [liftEdgeEndpoints_eq H eEdge e, FullSteinerTopology.edgeLength_mk, hmet,
            lpNorm_infty_eq] at hb
          have hc : |FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 c -
              FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 c| ≤
              P.R * q e := by
            fin_cases c
            · exact (le_max_left _ _).trans (by simpa using hb)
            · exact (le_max_right _ _).trans (by simpa using hb)
          simp only [map_sub, map_neg, eval_liftYPoly, liftTPoly, map_mul, MvPolynomial.eval_C,
            MvPolynomial.eval_X, packAux_Q, sub_nonpos]
          have hx_eq : (fun s j ↦ Fin.append q (packAux H x (fun _ _ ↦ 0) (fun _ ↦ 0))
              (liftIdxX H s j)) = x := by ext s j; exact packAux_X H q x _ _ s j
          rw [hx_eq]; exact (neg_le_abs _).trans hc

private theorem buildTopologyLift_spec_l1 (cap : ℝ) (hcap : 0 ≤ cap) (isSumCap : Bool)
    {r : ℚ} {hr : 1 ≤ r} (hmet : P.metric = .rat r hr) (hr1 : r = 1) :
    BuildTopologyLiftSpec P H eEdge cap isSumCap := by
  unfold BuildTopologyLiftSpec
  classical
  obtain ⟨hcom_c, hcom_d⟩ := liftCommonIneqs_card_deg P H cap isSumCap
  let d := H.edgeFinset.card
  let eqs := liftZeroAuxEqs H
  let met := Finset.univ.biUnion fun e : Fin d ↦
    ({liftYPoly P H eEdge e 0 + liftYPoly P H eEdge e 1 - liftTPoly P H e,
      liftYPoly P H eEdge e 0 - liftYPoly P H eEdge e 1 - liftTPoly P H e,
      -liftYPoly P H eEdge e 0 + liftYPoly P H eEdge e 1 - liftTPoly P H e,
      -liftYPoly P H eEdge e 0 - liftYPoly P H eEdge e 1 - liftTPoly P H e} :
      Finset (MvPolynomial _ ℝ))
  have hS : buildTopologyLift P H eEdge cap isSumCap =
      ⟨eqs, liftCommonIneqs P H cap isSumCap ∪ met⟩ := by
    apply BasicClosedSemialgSet.ext <;>
      (ext p; simp [buildTopologyLift, hmet, hr1, eqs, liftZeroAuxEqs, met, d])
  dsimp only; rw [hS]
  have heqs_c : eqs.card ≤ 3 * d := by
    simpa [eqs, liftZeroAuxEqs, d] using lift_card_biUnion_triple_le
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (liftIdxR H e 0))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (liftIdxR H e 1))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (liftIdxS H e))
  have hmet_c : met.card ≤ 4 * d := by
    simpa [d] using lift_card_biUnion_quad_le
      (fun e : Fin d ↦ liftYPoly P H eEdge e 0 + liftYPoly P H eEdge e 1 - liftTPoly P H e)
      (fun e : Fin d ↦ liftYPoly P H eEdge e 0 - liftYPoly P H eEdge e 1 - liftTPoly P H e)
      (fun e : Fin d ↦ -liftYPoly P H eEdge e 0 + liftYPoly P H eEdge e 1 - liftTPoly P H e)
      (fun e : Fin d ↦ -liftYPoly P H eEdge e 0 - liftYPoly P H eEdge e 1 - liftTPoly P H e)
  have heqs_d : eqs.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [eqs, liftZeroAuxEqs, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with ⟨e, rfl | rfl | rfl⟩ <;> simp
  have hmet_d : met.sup MvPolynomial.totalDegree ≤ 1 := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨e, rfl | rfl | rfl | rfl⟩
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans
          (max_le (liftYPoly_deg P H eEdge e 0) (liftYPoly_deg P H eEdge e 1)))
          (liftTPoly_deg P H e))
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
          (max_le (liftYPoly_deg P H eEdge e 0) (liftYPoly_deg P H eEdge e 1)))
          (liftTPoly_deg P H e))
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((MvPolynomial.totalDegree_add _ _).trans
          (max_le ((BasicClosedSemialgSet.totalDegree_neg_le _).trans
              (liftYPoly_deg P H eEdge e 0))
            (liftYPoly_deg P H eEdge e 1)))
          (liftTPoly_deg P H e))
    · exact (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
        (max_le ((BasicClosedSemialgSet.totalDegree_sub_le _ _).trans
          (max_le ((BasicClosedSemialgSet.totalDegree_neg_le _).trans
              (liftYPoly_deg P H eEdge e 0))
            (liftYPoly_deg P H eEdge e 1)))
          (liftTPoly_deg P H e))
  refine ⟨liftZeroAux_isCompact P H cap hcap isSumCap met, ?_, ?_, ?_⟩
  · rw [BasicClosedSemialgSet.numConstraints_eq]
    dsimp only
    have := Finset.card_union_le (liftCommonIneqs P H cap isSumCap) met
    omega
  · rw [BasicClosedSemialgSet.maxDegree_eq, Finset.sup_union]
    simp only [metricPolyDegree, hmet, hr1, ↓reduceIte]
    omega
  · refine lift_projCarrier_eq P H eEdge cap isSumCap eqs met ?_ ?_
    · intro q y _ hineqM _ e0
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
      simp only [map_sub, map_add, map_neg, eval_liftYPoly, liftTPoly, map_mul,
        MvPolynomial.eval_C, MvPolynomial.eval_X, liftIdxQ, Fin.append_left, sub_nonpos]
        at hpp hpm hmp hmm
      simp only [Pi.sub_apply]
      change |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 0 -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 0| +
        |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 1 -
          FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 1| ≤ P.R * q e0
      rcases abs_cases (FullSteinerTopology.vertexPos P
          (fun s j ↦ Fin.append q y (liftIdxX H s j)) (liftEdgeEndpoints H eEdge e0).1 0 -
        FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
          (liftEdgeEndpoints H eEdge e0).2 0) with ⟨h0, _⟩ | ⟨h0, _⟩ <;>
      rcases abs_cases (FullSteinerTopology.vertexPos P
          (fun s j ↦ Fin.append q y (liftIdxX H s j)) (liftEdgeEndpoints H eEdge e0).1 1 -
        FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
          (liftEdgeEndpoints H eEdge e0).2 1) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      linarith
    · intro q _ x _ hbd
      refine ⟨fun _ _ ↦ 0, fun _ ↦ 0, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · simp only [eqs, liftZeroAuxEqs, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with ⟨e, rfl | rfl | rfl⟩
        · simp [packAux_R]
        · simp [packAux_R]
        · simp [packAux_S]
      · simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hp
        have hx_eq : (fun s j ↦ Fin.append q (packAux H x (fun _ _ ↦ 0) (fun _ ↦ 0))
            (liftIdxX H s j)) = x := by ext s j; exact packAux_X H q x _ _ s j
        rcases hp with ⟨e, rfl | rfl | rfl | rfl⟩ <;>
        · have hb := hbd (eEdge e)
          rw [liftEdgeEndpoints_eq H eEdge e, FullSteinerTopology.edgeLength_mk, hmet] at hb
          have hr1' : (LpMetricParam.rat r hr) = .rat 1 le_rfl := by subst hr1; rfl
          rw [hr1', lpNorm_one_eq] at hb
          simp only [map_sub, map_add, map_neg, eval_liftYPoly, liftTPoly, map_mul,
            MvPolynomial.eval_C, MvPolynomial.eval_X, packAux_Q, hx_eq, sub_nonpos]
          have h0 := le_abs_self
            (FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 0 -
              FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 0)
          have h0' := neg_le_abs
            (FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 0 -
              FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 0)
          have h1 := le_abs_self
            (FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 1 -
              FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 1)
          have h1' := neg_le_abs
            (FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 1 -
              FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 1)
          have hb' : |FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 0 -
              FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 0| +
            |FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 1 -
              FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 1| ≤
              P.R * q e := by
            simpa using hb
          linarith

private theorem buildTopologyLift_spec_lrat (cap : ℝ) (hcap : 0 ≤ cap) (isSumCap : Bool)
    {r : ℚ} {hr : 1 ≤ r} (hmet : P.metric = .rat r hr) (hr1 : r ≠ 1) :
    BuildTopologyLiftSpec P H eEdge cap isSumCap := by
  unfold BuildTopologyLiftSpec
  classical
  obtain ⟨Bx, hBx_nn, hBx⟩ := box_coord_bound P
  obtain ⟨hcom_c, hcom_d⟩ := liftCommonIneqs_card_deg P H cap isSumCap
  let d := H.edgeFinset.card
  let a := r.num.natAbs
  let b := r.den
  have hb_pos : 0 < b := r.den_pos
  have ha_eq : a = r.num.toNat := by
    have hnn : 0 ≤ r.num := Rat.num_nonneg.mpr (le_trans zero_le_one hr)
    omega
  let eqs := Finset.univ.biUnion fun e : Fin d ↦
    ({MvPolynomial.X (liftIdxS H e) ^ b - liftTPoly P H e,
      MvPolynomial.X (liftIdxR H e 0) ^ (2 * b) - (liftYPoly P H eEdge e 0) ^ 2,
      MvPolynomial.X (liftIdxR H e 1) ^ (2 * b) - (liftYPoly P H eEdge e 1) ^ 2} :
      Finset (MvPolynomial _ ℝ))
  let met := Finset.univ.biUnion fun e : Fin d ↦
    ({-MvPolynomial.X (liftIdxR H e 0), -MvPolynomial.X (liftIdxR H e 1),
      -MvPolynomial.X (liftIdxS H e),
      MvPolynomial.X (liftIdxR H e 0) ^ a + MvPolynomial.X (liftIdxR H e 1) ^ a -
        MvPolynomial.X (liftIdxS H e) ^ a} : Finset (MvPolynomial _ ℝ))
  have hS : buildTopologyLift P H eEdge cap isSumCap =
      ⟨eqs, liftCommonIneqs P H cap isSumCap ∪ met⟩ := by
    apply BasicClosedSemialgSet.ext <;> (
      ext p
      simp only [buildTopologyLift, hmet, hr1, ↓reduceIte, eqs, met, a, b, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      exact Iff.rfl)
  dsimp only; rw [hS]
  have heqs_c : eqs.card ≤ 3 * d := by
    simpa [d] using lift_card_biUnion_triple_le
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (liftIdxS H e) ^ b - liftTPoly P H e)
      (fun e : Fin d ↦
        MvPolynomial.X (R := ℝ) (liftIdxR H e 0) ^ (2 * b) - (liftYPoly P H eEdge e 0) ^ 2)
      (fun e : Fin d ↦
        MvPolynomial.X (R := ℝ) (liftIdxR H e 1) ^ (2 * b) - (liftYPoly P H eEdge e 1) ^ 2)
  have hmet_c : met.card ≤ 4 * d := by
    simpa [d] using lift_card_biUnion_quad_le
      (fun e : Fin d ↦ -MvPolynomial.X (R := ℝ) (liftIdxR H e 0))
      (fun e : Fin d ↦ -MvPolynomial.X (R := ℝ) (liftIdxR H e 1))
      (fun e : Fin d ↦ -MvPolynomial.X (R := ℝ) (liftIdxS H e))
      (fun e : Fin d ↦ MvPolynomial.X (R := ℝ) (liftIdxR H e 0) ^ a +
        MvPolynomial.X (R := ℝ) (liftIdxR H e 1) ^ a -
        MvPolynomial.X (R := ℝ) (liftIdxS H e) ^ a)
  have heqs_d : eqs.sup MvPolynomial.totalDegree ≤ max 2 (max (2 * b) a) := by
    refine Finset.sup_le fun p hp ↦ ?_
    simp only [eqs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hp
    rcases hp with ⟨e, rfl | rfl | rfl⟩
    · refine (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans (by simp; omega)
      · exact (liftTPoly_deg P H e).trans (by omega)
    · refine (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans (by simp)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans
          ((Nat.mul_le_mul_left 2 (liftYPoly_deg P H eEdge e 0)).trans (by omega))
    · refine (BasicClosedSemialgSet.totalDegree_sub_le _ _).trans (max_le ?_ ?_)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans (by simp)
      · exact (BasicClosedSemialgSet.totalDegree_pow_le _ _).trans
          ((Nat.mul_le_mul_left 2 (liftYPoly_deg P H eEdge e 1)).trans (by omega))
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
  · let B : ℝ := max (max cap Bx) (max (P.R * cap + 1) (2 * Bx + 1))
    refine isCompact_of_lift_bounds H (BasicClosedSemialgSet.isClosed_carrier _)
      ⟨B, fun u hu ↦ ?_⟩
    rw [BasicClosedSemialgSet.mem_carrier_iff] at hu
    obtain ⟨hx, hqnn, hcapU⟩ := (eval_liftCommonIneqs_iff P H cap isSumCap u).mp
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
    have hv_mem : ∀ v, FullSteinerTopology.vertexPos P (fun s j ↦ u (liftIdxX H s j)) v ∈
        P.boundingBox := fun v ↦ by
      cases v with
      | inl i => simp [P.pos_mem_boundingBox i]
      | inr s => simp [hx s]
    refine ⟨fun e ↦ by
        rw [abs_of_nonneg (hqnn e)]
        exact ((q_le_cap_of_common H cap isSumCap u hqnn hcapU e).trans
          (le_max_left _ _)).trans (le_max_left _ _),
      fun s c ↦ ((hBx _ (hx s) c).trans (le_max_right _ _)).trans (le_max_left _ _),
      fun e c ↦ ?_, fun e ↦ ?_⟩
    · have hr_nn : 0 ≤ u (liftIdxR H e c) := by
        rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
        · have h0 := hu.2 _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
              simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl⟩))
          simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h0; exact h0
        · have h0 := hu.2 _ (Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
              simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)⟩))
          simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h0; exact h0
      have hr_eq : u (liftIdxR H e c) ^ (2 * b) =
          (FullSteinerTopology.vertexPos P (fun s j ↦ u (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e).1 c -
           FullSteinerTopology.vertexPos P (fun s j ↦ u (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e).2 c) ^ 2 := by
        rcases (by fin_cases c <;> simp : c = 0 ∨ c = 1) with rfl | rfl
        · have h0 := hu.1 _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)⟩)
          simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_liftYPoly, sub_eq_zero] at h0
          exact h0
        · have h0 := hu.1 _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
            simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr rfl)⟩)
          simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_liftYPoly, sub_eq_zero] at h0
          exact h0
      have hy_le : |FullSteinerTopology.vertexPos P (fun s j ↦ u (liftIdxX H s j))
          (liftEdgeEndpoints H eEdge e).1 c -
        FullSteinerTopology.vertexPos P (fun s j ↦ u (liftIdxX H s j))
          (liftEdgeEndpoints H eEdge e).2 c| ≤ 2 * Bx := by
        have h1 := hBx _ (hv_mem (liftEdgeEndpoints H eEdge e).1) c
        have h2 := hBx _ (hv_mem (liftEdgeEndpoints H eEdge e).2) c
        exact (abs_sub _ _).trans (by linarith)
      have hrb : u (liftIdxR H e c) ^ b ≤ 2 * Bx := by
        have hsq : (u (liftIdxR H e c) ^ b) ^ 2 ≤ (2 * Bx) ^ 2 := by
          rw [← pow_mul, mul_comm b 2, hr_eq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hy_le 2
        nlinarith [pow_nonneg hr_nn b]
      rw [abs_of_nonneg hr_nn]
      exact ((hpow_le _ _ b hr_nn (by linarith) hb_pos hrb).trans (le_max_right _ _)).trans
        (le_max_right _ _)
    · have hs_nn : 0 ≤ u (liftIdxS H e) := by
        have h0 := hu.2 _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact Or.inr (Or.inr (Or.inl rfl))⟩))
        simp only [map_neg, MvPolynomial.eval_X, neg_nonpos] at h0; exact h0
      have hs_eq : u (liftIdxS H e) ^ b = P.R * u (liftIdxQ H e) := by
        have h0 := hu.1 _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl⟩)
        simp only [map_sub, map_pow, MvPolynomial.eval_X, liftTPoly, map_mul,
          MvPolynomial.eval_C, sub_eq_zero] at h0
        exact h0
      have hs_le : u (liftIdxS H e) ^ b ≤ P.R * cap := by
        rw [hs_eq]
        exact mul_le_mul_of_nonneg_left
          (q_le_cap_of_common H cap isSumCap u hqnn hcapU e) P.R_pos.le
      rw [abs_of_nonneg hs_nn]
      exact ((hpow_le _ _ b hs_nn (mul_nonneg P.R_pos.le hcap) hb_pos hs_le).trans
        (le_max_left _ _)).trans (le_max_right _ _)
  · rw [BasicClosedSemialgSet.numConstraints_eq]
    dsimp only
    have := Finset.card_union_le (liftCommonIneqs P H cap isSumCap) met
    omega
  · rw [BasicClosedSemialgSet.maxDegree_eq, Finset.sup_union]
    simp only [metricPolyDegree, hmet, hr1, ↓reduceIte]
    omega
  · have hrR_pos : (0 : ℝ) < (r : ℝ) := lt_of_lt_of_le zero_lt_one (by exact_mod_cast hr)
    have hbR_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
    have ha_cast : (a : ℝ) = (r.num : ℝ) := by
      have hnum_nn : 0 ≤ r.num := Rat.num_nonneg.mpr (le_trans zero_le_one hr)
      have h : (a : ℤ) = r.num := by rw [ha_eq]; exact Int.toNat_of_nonneg hnum_nn
      exact_mod_cast h
    have hr_div : (r : ℝ) = (a : ℝ) / (b : ℝ) := by rw [ha_cast, Rat.cast_def]
    refine lift_projCarrier_eq P H eEdge cap isSumCap eqs met ?_ ?_
    · intro q y heqU hineqM hqnn e0
      rw [hmet, lpNorm_rat_eq hr]
      set rv0 := Fin.append q y (liftIdxR H e0 0)
      set rv1 := Fin.append q y (liftIdxR H e0 1)
      set sv := Fin.append q y (liftIdxS H e0)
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
      have hsb : sv ^ b = P.R * q e0 := by
        have h0 := heqU _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inl rfl⟩)
        simp only [map_sub, map_pow, MvPolynomial.eval_X, liftTPoly, map_mul,
          MvPolynomial.eval_C, liftIdxQ, Fin.append_left, sub_eq_zero] at h0
        exact h0
      have hr0b2 : rv0 ^ (2 * b) =
          (FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 0 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 0) ^ 2 := by
        have h0 := heqU _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inl rfl)⟩)
        simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_liftYPoly, sub_eq_zero] at h0
        exact h0
      have hr1b2 : rv1 ^ (2 * b) =
          (FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 1 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 1) ^ 2 := by
        have h0 := heqU _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]; exact Or.inr (Or.inr rfl)⟩)
        simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_liftYPoly, sub_eq_zero] at h0
        exact h0
      have hineq : rv0 ^ a + rv1 ^ a ≤ sv ^ a := by
        have h0 := hineqM _ (Finset.mem_biUnion.mpr ⟨e0, Finset.mem_univ _, by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact Or.inr (Or.inr (Or.inr rfl))⟩)
        simp only [map_sub, map_add, map_pow, MvPolynomial.eval_X, sub_nonpos] at h0
        exact h0
      have hpow_rpow : ∀ (z w : ℝ), 0 ≤ z → z ^ b = w → z ^ a = w ^ (r : ℝ) := fun z w hz hzb ↦ by
        rw [← hzb, hr_div, ← Real.rpow_natCast z a, ← Real.rpow_natCast z b,
          ← Real.rpow_mul hz]
        congr 1; field_simp [hbR_pos.ne']
      have hr0b : rv0 ^ b =
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 0 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 0| := by
        have hsq : (rv0 ^ b) ^ 2 =
            |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
              (liftEdgeEndpoints H eEdge e0).1 0 -
             FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
              (liftEdgeEndpoints H eEdge e0).2 0| ^ 2 := by
          rw [← pow_mul, mul_comm b 2, hr0b2, sq_abs]
        nlinarith [pow_nonneg hrv0 b, abs_nonneg
          (FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 0 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 0)]
      have hr1b : rv1 ^ b =
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 1 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 1| := by
        have hsq : (rv1 ^ b) ^ 2 =
            |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
              (liftEdgeEndpoints H eEdge e0).1 1 -
             FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
              (liftEdgeEndpoints H eEdge e0).2 1| ^ 2 := by
          rw [← pow_mul, mul_comm b 2, hr1b2, sq_abs]
        nlinarith [pow_nonneg hrv1 b, abs_nonneg
          (FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 1 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 1)]
      have hsum_rpow :
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 0 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 0| ^ (r : ℝ) +
          |FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).1 1 -
           FullSteinerTopology.vertexPos P (fun s j ↦ Fin.append q y (liftIdxX H s j))
            (liftEdgeEndpoints H eEdge e0).2 1| ^ (r : ℝ) ≤ (P.R * q e0) ^ (r : ℝ) := by
        rw [← hpow_rpow rv0 _ hrv0 hr0b, ← hpow_rpow rv1 _ hrv1 hr1b, ← hpow_rpow sv _ hsv hsb]
        exact hineq
      have hfinal := Real.rpow_le_rpow (by positivity) hsum_rpow
        (by positivity : (0 : ℝ) ≤ 1 / (r : ℝ))
      rw [← Real.rpow_mul (mul_nonneg P.R_pos.le (hqnn e0)),
        mul_one_div_cancel hrR_pos.ne', Real.rpow_one] at hfinal
      exact hfinal
    · intro q hqnn x _ hbd
      have hexR : ∀ e : Fin d, ∃ r0 r1 s : ℝ,
          0 ≤ r0 ∧ 0 ≤ r1 ∧ 0 ≤ s ∧
          s ^ b = P.R * q e ∧
          r0 ^ (2 * b) = (FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 0 -
            FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 0) ^ 2 ∧
          r1 ^ (2 * b) = (FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 1 -
            FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 1) ^ 2 ∧
          r0 ^ a + r1 ^ a ≤ s ^ a := fun e ↦ by
        have hb := hbd (eEdge e)
        rw [liftEdgeEndpoints_eq H eEdge e, FullSteinerTopology.edgeLength_mk, hmet,
          lpNorm_rat_eq hr] at hb
        have hqe_nn : 0 ≤ P.R * q e := mul_nonneg P.R_pos.le (by simpa using hqnn (eEdge e))
        set dy0 := FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 0 -
          FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 0
        set dy1 := FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).1 1 -
          FullSteinerTopology.vertexPos P x (liftEdgeEndpoints H eEdge e).2 1
        refine ⟨|dy0| ^ (1 / (b : ℝ)), |dy1| ^ (1 / (b : ℝ)), (P.R * q e) ^ (1 / (b : ℝ)),
          by positivity, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
        · rw [← Real.rpow_natCast, ← Real.rpow_mul hqe_nn, one_div_mul_cancel hbR_pos.ne',
            Real.rpow_one]
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          have hexp : 1 / (b : ℝ) * ((2 * b : ℕ) : ℝ) = (2 : ℝ) := by
            push_cast; field_simp [hbR_pos.ne']
          rw [hexp, Real.rpow_two, sq_abs]
        · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
          have hexp : 1 / (b : ℝ) * ((2 * b : ℕ) : ℝ) = (2 : ℝ) := by
            push_cast; field_simp [hbR_pos.ne']
          rw [hexp, Real.rpow_two, sq_abs]
        · have hpow_eq : ∀ w : ℝ, 0 ≤ w → (w ^ (1 / (b : ℝ))) ^ a = w ^ (r : ℝ) :=
            fun w hw ↦ by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hw, hr_div]
              congr 1; ring
          rw [hpow_eq _ (abs_nonneg _), hpow_eq _ (abs_nonneg _), hpow_eq _ hqe_nn]
          have hle : (|dy0| ^ (r : ℝ) + |dy1| ^ (r : ℝ)) ^ (1 / (r : ℝ)) ≤ P.R * q e := by
            simpa [dy0, dy1] using hb
          have hp := Real.rpow_le_rpow (by positivity) hle hrR_pos.le
          rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hrR_pos.ne',
            Real.rpow_one] at hp
      choose r0 r1 sV hr0 hr1' hs0 hsb hr0b hr1b hineq_ab using hexR
      let rV : Fin d → Fin 2 → ℝ := fun e c ↦ if c = 0 then r0 e else r1 e
      have hx_eq : (fun s j ↦ Fin.append q (packAux H x rV sV) (liftIdxX H s j)) = x := by
        ext s j; exact packAux_X H q x rV sV s j
      refine ⟨rV, sV, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
      · simp only [eqs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rcases hp with ⟨e, rfl | rfl | rfl⟩
        · simp only [map_sub, map_pow, MvPolynomial.eval_X, liftTPoly, map_mul,
            MvPolynomial.eval_C, packAux_S, packAux_Q, sub_eq_zero]
          exact hsb e
        · simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_liftYPoly, packAux_R, rV,
            ↓reduceIte, hx_eq, sub_eq_zero]
          exact hr0b e
        · simp only [map_sub, map_pow, MvPolynomial.eval_X, eval_liftYPoly, packAux_R, rV,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, hx_eq, sub_eq_zero]
          exact hr1b e
      · simp only [met, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rcases hp with ⟨e, rfl | rfl | rfl | rfl⟩
        · simp only [map_neg, MvPolynomial.eval_X, packAux_R, rV, ↓reduceIte, neg_nonpos]
          exact hr0 e
        · simp only [map_neg, MvPolynomial.eval_X, packAux_R, rV,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, neg_nonpos]
          exact hr1' e
        · simp only [map_neg, MvPolynomial.eval_X, packAux_S, neg_nonpos]
          exact hs0 e
        · simp only [map_sub, map_add, map_pow, MvPolynomial.eval_X, packAux_R, packAux_S, rV,
            ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, sub_nonpos]
          exact hineq_ab e


private theorem buildTopologyLift_spec (cap : ℝ) (hcap : 0 ≤ cap) (isSumCap : Bool) :
    let S := buildTopologyLift P H eEdge cap isSumCap
    IsCompact S.carrier ∧
      S.numConstraints ≤ 4 * (n - 2) + 9 * H.edgeFinset.card + 1 ∧
      S.maxDegree ≤ max 2 (metricPolyDegree P.metric) ∧
      S.projCarrier = {q : Fin H.edgeFinset.card → ℝ |
        (q ∘ eEdge.symm) ∈ countBody P H ∧
        if isSumCap then ∑ e, q e ≤ cap else ∀ e, q e ≤ cap} := by
  cases hmet : P.metric with
  | infty =>
    have h := buildTopologyLift_spec_infty P H eEdge cap hcap isSumCap hmet
    unfold BuildTopologyLiftSpec at h
    rwa [hmet] at h
  | rat r hr =>
    by_cases hr1 : r = 1
    · have h := buildTopologyLift_spec_l1 P H eEdge cap hcap isSumCap hmet hr1
      unfold BuildTopologyLiftSpec at h
      rwa [hmet] at h
    · have h := buildTopologyLift_spec_lrat P H eEdge cap hcap isSumCap hmet hr1
      unfold BuildTopologyLiftSpec at h
      rwa [hmet] at h

end TopologyLift

/-- Compact basic closed semialgebraic lift `L_{H, M}` of the threshold body `K_{H, M}`
(`main.tex:458–469`). -/
noncomputable def thresholdBodyLift {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (M : ℕ) :
    BasicClosedSemialgSet (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  buildTopologyLift P H eEdge ((M : ℝ) + 1 / 2) true

/-- Specification of `thresholdBodyLift`: compact carrier, `O(n)` constraints, constant
metric-dependent degree, and exact projection onto `thresholdBody P H M`. -/
theorem thresholdBodyLift_spec {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) (M : ℕ) :
    let S := thresholdBodyLift P H eEdge M
    IsCompact S.carrier ∧
      S.numConstraints ≤ 4 * (n - 2) + 9 * H.edgeFinset.card + 1 ∧
      S.maxDegree ≤ max 2 (metricPolyDegree P.metric) ∧
      S.projCarrier = {q : Fin H.edgeFinset.card → ℝ |
        (q ∘ eEdge.symm) ∈ thresholdBody P H M} := by
  have h := buildTopologyLift_spec P H eEdge ((M : ℝ) + 1 / 2) (by positivity) true
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  change (buildTopologyLift P H eEdge ((M : ℝ) + 1 / 2) true).projCarrier = _
  rw [h.2.2.2]
  ext q
  simp only [Set.mem_ofPred_eq, ↓reduceIte, mem_thresholdBody_iff]
  have hsum : (∑ e : H.edgeFinset, (q ∘ eEdge.symm) e) = ∑ e : Fin H.edgeFinset.card, q e :=
    Fintype.sum_equiv eEdge.symm _ _ fun _ ↦ rfl
  rw [hsum]

/-- Compact basic closed semialgebraic lift of `compactCountBody P H`
(`main.tex` equation `eqcompactcontinuouscountrelaxation`, lines 368–379). -/
noncomputable def compactCountBodyLift {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) :
    BasicClosedSemialgSet (H.edgeFinset.card + (2 * (n - 2) + 3 * H.edgeFinset.card)) :=
  buildTopologyLift P H eEdge (P.boundingBoxDiam / P.R) false

/-- Specification of `compactCountBodyLift`: compact carrier, `O(n)` constraints, constant
metric-dependent degree, and exact projection onto `compactCountBody P H`. -/
theorem compactCountBodyLift_spec {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) :
    let S := compactCountBodyLift P H eEdge
    IsCompact S.carrier ∧
      S.numConstraints ≤ 4 * (n - 2) + 9 * H.edgeFinset.card + 1 ∧
      S.maxDegree ≤ max 2 (metricPolyDegree P.metric) ∧
      S.projCarrier = {q : Fin H.edgeFinset.card → ℝ |
        (q ∘ eEdge.symm) ∈ compactCountBody P H} := by
  have h := buildTopologyLift_spec P H eEdge (P.boundingBoxDiam / P.R)
    (div_nonneg P.boundingBoxDiam_nonneg P.R_pos.le) false
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  change (buildTopologyLift P H eEdge (P.boundingBoxDiam / P.R) false).projCarrier = _
  rw [h.2.2.2]
  ext q
  simp only [Set.mem_ofPred_eq, Bool.false_eq_true, ↓reduceIte, mem_compactCountBody_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun e ↦ h2 (eEdge.symm e)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun e ↦ by simpa using h2 (eEdge e)⟩

/-- `thresholdBody P H M` is semialgebraic (`TauCeti.IsSemialgebraic`). -/
theorem isSemialgebraic_thresholdBody {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (M : ℕ) : TauCeti.IsSemialgebraic (thresholdBody P H M) := by
  let eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hS := (thresholdBodyLift P H eEdge M).isSemialgebraic_projCarrier
  rw [(thresholdBodyLift_spec P H eEdge M).2.2.2] at hS
  have hpre := hS.preimage_comp eEdge
  convert hpre using 1
  ext q
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hcomp : (q ∘ eEdge) ∘ eEdge.symm = q := by ext e; simp
  rw [hcomp]

/-- `compactCountBody P H` is semialgebraic (`TauCeti.IsSemialgebraic`). -/
theorem isSemialgebraic_compactCountBody {n : ℕ} (P : TerminalInstance n)
    (H : FullSteinerTopology n) : TauCeti.IsSemialgebraic (compactCountBody P H) := by
  let eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset :=
    (Fintype.equivFinOfCardEq (by simp)).symm
  have hS := (compactCountBodyLift P H eEdge).isSemialgebraic_projCarrier
  rw [(compactCountBodyLift_spec P H eEdge).2.2.2] at hS
  have hpre := hS.preimage_comp eEdge
  convert hpre using 1
  ext q
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  have hcomp : (q ∘ eEdge) ∘ eEdge.symm = q := by ext e; simp
  rw [hcomp]

end Papers.arxiv_2608_00795
