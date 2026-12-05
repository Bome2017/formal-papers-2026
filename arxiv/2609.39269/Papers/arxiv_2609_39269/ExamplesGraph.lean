module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Helber, Oliver Bachtler, Tom
   Wüllner, "Optimal Refinement in Dynamic Discretisation Discovery for Continuous-Time Service
   Network Design", arXiv:2609.39269, https://arxiv.org/abs/2609.39269. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39269.CandidateGraph
import Mathlib.Tactic.FinCases

/-!
# Graph-Based Refinement Examples (`fig:motivation-DW` and `fig:markingrule`)

This module formalizes the two graph-based refinement examples from Section 4 of the paper
(`sections/refinement.tex`), using standard Lean axioms only:

1. **Cross-contamination motivation (`fig:motivation-DW`, `sections/refinement.tex:218-277`)**:
   A concrete 5-node, 2-commodity SND instance (`crossContamInst`) and solution (`crossContamSol`)
   realizing the core path $v_0 \to v_1 \to v_2$ with $\tau(v_0 v_1) = \tau(v_1 v_2) = 3$,
   $\underline{t}_{k_1}(v_0) = 1$, $\underline{t}_{k_2}(v_0) = 2$,
   $\overline{t}_{k_1}(v_2) = 6$, $\overline{t}_{k_2}(v_2) = 7$, and no too-long single-arc paths.
   We prove that its minimal too-long paths are precisely the 6 paths of `fig:motivation-DW`, that
   naive node-level propagation on $D_S$ suffers cross-contamination at $u_{12}$ and yields
   $\pi(u_{22}) = 7 \le \overline{t}(u_{22})$ even under the full discretisation
   $\mathcal{T}_{\mathrm{full}}$, and that time-expansion in $D_\mathcal{W}$ separates
   $(u_{12}, 4)$ from $(u_{12}, 5)$ so that $\pi_{(u_{22}, 8)} = 8 > 7$ and every boundary node
   satisfies $\pi_w > \overline{t}(w)$.

2. **Marking rule illustration (`fig:markingrule`, `sections/refinement.tex:541-594`)**:
   A concrete 6-node, 2-commodity SND instance (`markingRuleInst`) and solution (`markingRuleSol`)
   realizing the 4 dispatch nodes $u_0, u_1, u_2, u_3$ with windows $[1,4], [1,4], [2,3], [2,4]$
   and arcs $u_0 \to u_1$ ($\tau = 1$), $u_1 \to u_2$ ($\tau = 3$), $u_1 \to u_3$ ($\tau = 3$).
   We prove exact $[\mathrm{req}(w), \mathrm{cap}(w)]$ values at all 8 timed nodes of
   `fig:markingrule:candidategraph`, verify that the marking rule (`teGraph_adj_iff_marking_rule`)
   keeps $(u_0, 1) \to (u_1, 2)$, $(u_1, 1) \to (u_2, 4)$, $(u_1, 2) \to (u_3, 5)$ and rejects
   $(u_1, 2) \to (u_2, 5)$, and show that $(u_2, 5)$, $(u_3, 2)$, $(u_2, 2)$ are isolated in
   $D_\mathcal{W}$.
-/

public section

namespace Papers.arxiv_2609_39269

open TauCeti

private local instance instDecidableEqConsolidation {V K : Type*}
    [DecidableEq V] [DecidableEq K] : DecidableEq (Consolidation V K) := fun a b =>
  if h : a.src = b.src ∧ a.dst = b.dst ∧ a.commodities = b.commodities then
    isTrue (by rcases a; rcases b; simp_all)
  else
    isFalse (by intro heq; subst heq; exact h ⟨rfl, rfl, rfl⟩)

/-! ### Shared Potential and Walk Helpers -/

section Helpers

private lemma existsUnique_of_filter_card_eq_one {α : Type*}
    (s : Finset α) (P : α → Prop) [DecidablePred P]
    (h : (s.filter P).card = 1) : ∃! c, c ∈ s ∧ P c := by
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp h
  have hmem : c ∈ s.filter P := by rw [hc]; exact Finset.mem_singleton_self c
  refine ⟨c, Finset.mem_filter.mp hmem, fun c' hc' => ?_⟩
  have hmem' : c' ∈ s.filter P := Finset.mem_filter.mpr hc'
  rw [hc, Finset.mem_singleton] at hmem'
  exact hmem'

private lemma dist_ge_of_potential {V K : Type*} [Fintype V] [Fintype K] [Nonempty K]
    (I : SNDInstance V K) (φ : V → ℤ)
    (hφ : ∀ x y, I.network.Adj x y → φ y - φ x ≤ (I.travelTime x y : ℤ))
    {a b : V} (hab : Nonempty (ArrowWalk I.network.AdjHom a b)) :
    φ b - φ a ≤ (I.dist a b : ℤ) := by
  obtain ⟨p, -, hp⟩ := I.exists_walk_netWalkDuration_eq_dist hab
  rw [← hp]
  clear hab hp
  let : Quiver V := ⟨I.network.AdjHom⟩
  induction p with
  | nil => simp
  | cons q e ih =>
    have hstep := hφ _ _ e.down
    change φ _ - φ a ≤ (I.netWalkDuration (ArrowWalk.cons q e) : ℤ)
    rw [SNDInstance.netWalkDuration_cons]
    have ih' : φ _ - φ a ≤ (I.netWalkDuration q : ℤ) := ih
    omega

private lemma dist_le_step {V K : Type*} [Fintype V] [Fintype K] [Nonempty K]
    (I : SNDInstance V K) {a b : V} (h : I.network.Adj a b) :
    I.dist a b ≤ I.travelTime a b := by
  simpa using I.dist_le_netWalkDuration ((ArrowWalk.nil (Q := I.network.AdjHom) a).cons ⟨h⟩)

private lemma dist_le_two {V K : Type*} [Fintype V] [Fintype K] [Nonempty K]
    (I : SNDInstance V K) {a m b : V} (h₁ : I.network.Adj a m) (h₂ : I.network.Adj m b) :
    I.dist a b ≤ I.travelTime a m + I.travelTime m b := by
  simpa using I.dist_le_netWalkDuration
    (((ArrowWalk.nil (Q := I.network.AdjHom) a).cons ⟨h₁⟩).cons ⟨h₂⟩)

private lemma dist_le_three {V K : Type*} [Fintype V] [Fintype K] [Nonempty K]
    (I : SNDInstance V K) {a m₁ m₂ b : V}
    (h₁ : I.network.Adj a m₁) (h₂ : I.network.Adj m₁ m₂) (h₃ : I.network.Adj m₂ b) :
    I.dist a b ≤ I.travelTime a m₁ + I.travelTime m₁ m₂ + I.travelTime m₂ b := by
  simpa using I.dist_le_netWalkDuration
    ((((ArrowWalk.nil (Q := I.network.AdjHom) a).cons ⟨h₁⟩).cons ⟨h₂⟩).cons ⟨h₃⟩)

private lemma walk2_walkVertex {α : Type*} {D : Digraph α} {u m v : α}
    (e₁ : D.AdjHom u m) (e₂ : D.AdjHom m v) :
    let W := ((ArrowWalk.nil (Q := D.AdjHom) u).cons e₁).cons e₂
    walkVertex W 0 (by simp [W]) = u ∧
    walkVertex W 1 (by simp [W]) = m ∧
    walkVertex W 2 (by simp [W]) = v := by
  refine ⟨walkVertex_zero _ _, ?_, walkVertex_length _ _⟩
  let W₁ := (ArrowWalk.nil (Q := D.AdjHom) u).cons e₁
  have h1 : (1 : ℕ) ≤ W₁.length := le_rfl
  rw [walkVertex_def, walkSplit_cons_of_le W₁ e₂ h1 (by simp [W₁]), ← walkVertex_def]
  exact walkVertex_length W₁ h1

end Helpers

/-! ### Naive Node-Level Propagation on $D_S$ -/

section NaivePropagation

variable {V K : Type*} [Fintype V] [Fintype K] [Nonempty K]

/-- An arc `(u', u)` of $D_S$ is a minimal-TLP arc if it appears consecutively on some
positive-length minimal too-long path in $D_S$. -/
def IsMinimalTLPArc {I : SNDInstance V K} (S : SNDSolution I) (u' u : V × K) : Prop :=
  ∃ p : SNDInstance.PosWalk S.dispatchGraph, S.IsMinimalTooLong p.walk ∧
    ∃ (i : ℕ) (hi : i < p.walk.length),
      walkVertex p.walk i hi.le = u' ∧ walkVertex p.walk (i + 1) hi = u

@[simp]
lemma isMinimalTLPArc_iff {I : SNDInstance V K} (S : SNDSolution I) (u' u : V × K) :
    IsMinimalTLPArc S u' u ↔
      ∃ p : SNDInstance.PosWalk S.dispatchGraph, S.IsMinimalTooLong p.walk ∧
        ∃ (i : ℕ) (hi : i < p.walk.length),
          walkVertex p.walk i hi.le = u' ∧ walkVertex p.walk (i + 1) hi = u := by rfl

/-- Naive node-level relaxed arrival-time propagation on $D_S$ (`sections/refinement.tex:262-265`):
at nodes with no incoming minimal-TLP arc, $\pi(u) = \underline{t}(u)$; otherwise $\pi(u)$ is the
minimum of $\lfloor \pi(u') \rfloor_{\mathcal{T}_{u' u}} + \tau(u' u)$ over all predecessors $u'$
connected to $u$ along a minimal too-long path. -/
def IsNaiveNodePropagation {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) (π : V × K → ℕ) : Prop :=
  ∀ u : V × K,
    ((¬ ∃ u', IsMinimalTLPArc S u' u) → π u = I.edt u.2 u.1) ∧
    ((∃ u', IsMinimalTLPArc S u' u) →
      (∀ u', IsMinimalTLPArc S u' u →
        π u ≤ T.roundDown u'.1 u.1 (π u') + I.travelTime u'.1 u.1) ∧
      (∃ u', IsMinimalTLPArc S u' u ∧
        π u = T.roundDown u'.1 u.1 (π u') + I.travelTime u'.1 u.1))

lemma isNaiveNodePropagation_def {I : SNDInstance V K} (S : SNDSolution I)
    (T : TimeDiscretisation I) (π : V × K → ℕ) :
    IsNaiveNodePropagation S T π =
      (∀ u : V × K,
        ((¬ ∃ u', IsMinimalTLPArc S u' u) → π u = I.edt u.2 u.1) ∧
        ((∃ u', IsMinimalTLPArc S u' u) →
          (∀ u', IsMinimalTLPArc S u' u →
            π u ≤ T.roundDown u'.1 u.1 (π u') + I.travelTime u'.1 u.1) ∧
          (∃ u', IsMinimalTLPArc S u' u ∧
            π u = T.roundDown u'.1 u.1 (π u') + I.travelTime u'.1 u.1))) := by rfl

end NaivePropagation

/-! ### Example 1: Cross-Contamination Motivation (`fig:motivation-DW`) -/

section CrossContaminationExample

-- Vertices: 0 = s, 1 = v₀, 2 = v₁, 3 = v₂, 4 = d; commodities: 0 = k₁, 1 = k₂.

private def ccAdjBool : Fin 5 → Fin 5 → Bool
  | 0, 1 | 0, 2 | 0, 3 | 1, 2 | 2, 3 | 1, 4 | 2, 4 | 3, 4 | 4, 0 => true
  | _, _ => false

private def ccNet : Digraph (Fin 5) where Adj u w := ccAdjBool u w = true
private def ccRel : Fin 2 → ℕ | 0 => 0 | 1 => 1
private def ccDead : Fin 2 → ℕ | 0 => 8 | 1 => 9

private def ccTau : Fin 5 → Fin 5 → ℕ
  | 0, 1 => 1 | 0, 2 => 2 | 0, 3 => 2 | 1, 2 => 3 | 2, 3 => 3
  | 1, 4 => 3 | 2, 4 => 3 | 3, 4 => 2 | 4, 0 => 100 | _, _ => 1

private def ccStep {a b : Fin 5} (h : ccAdjBool a b = true) : ArrowWalk ccNet.AdjHom a b :=
  (ArrowWalk.nil (Q := ccNet.AdjHom) a).cons ⟨h⟩

/-- Concrete 5-node, 2-commodity SND instance realizing `fig:motivation-DW`
(`sections/refinement.tex:218-277`). Vertices `1, 2, 3` correspond to $v_0, v_1, v_2$, while `0`
and `4` are the shared origin and destination setting exact time bounds
$\underline{t}_{k_1}(v_0) = 1$, $\underline{t}_{k_2}(v_0) = 2$,
$\overline{t}_{k_1}(v_2) = 6$, $\overline{t}_{k_2}(v_2) = 7$ with no too-long single-arc walk. -/
def crossContamInst : SNDInstance (Fin 5) (Fin 2) where
  network := ccNet
  origin _ := 0
  dest _ := 4
  origin_ne_dest _ := by decide
  release := ccRel
  deadline := ccDead
  travelTime := ccTau
  travelTime_pos u w _ := by fin_cases u <;> fin_cases w <;> decide
  demand _ := 1
  flowCost _ _ _ := 0
  vehCap _ _ := 2
  vehCap_pos _ _ _ := by decide
  vehCost _ _ := 1
  connected_from_origin _ v := by
    match v with
    | 0 => exact ⟨ArrowWalk.nil 0⟩
    | 1 | 2 | 3 => exact ⟨ccStep rfl⟩
    | 4 => exact ⟨(ccStep (a := 0) (b := 1) rfl).comp (ccStep (a := 1) (b := 4) rfl)⟩
  connected_to_dest _ v := by
    match v with
    | 0 => exact ⟨(ccStep (a := 0) (b := 1) rfl).comp (ccStep (a := 1) (b := 4) rfl)⟩
    | 1 | 2 | 3 => exact ⟨ccStep rfl⟩
    | 4 => exact ⟨ArrowWalk.nil 4⟩
  min_release_zero := ⟨0, rfl⟩

private def ccPotFrom0 : Fin 5 → ℤ | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 2 | 4 => 4
private def ccPotTo4 : Fin 5 → ℤ | 0 => -4 | 1 => -3 | 2 => -3 | 3 => -2 | 4 => 0

private lemma cc_dist_from0 (v : Fin 5) : crossContamInst.dist 0 v = (ccPotFrom0 v).toNat := by
  have hv : ∀ x y, crossContamInst.network.Adj x y →
      ccPotFrom0 y - ccPotFrom0 x ≤ (crossContamInst.travelTime x y : ℤ) := fun x y h => by
    fin_cases x <;> fin_cases y <;> simp_all [crossContamInst, ccNet, ccAdjBool, ccTau, ccPotFrom0]
  have hge : ccPotFrom0 v - ccPotFrom0 0 ≤ (crossContamInst.dist 0 v : ℤ) :=
    dist_ge_of_potential crossContamInst ccPotFrom0 hv (crossContamInst.connected_from_origin 0 v)
  have hle : crossContamInst.dist 0 v ≤ (ccPotFrom0 v).toNat := by
    match v with
    | 0 => simp [ccPotFrom0]
    | 1 => exact dist_le_step crossContamInst (a := 0) (b := 1) rfl
    | 2 => exact dist_le_step crossContamInst (a := 0) (b := 2) rfl
    | 3 => exact dist_le_step crossContamInst (a := 0) (b := 3) rfl
    | 4 => exact dist_le_two crossContamInst (a := 0) (m := 1) (b := 4) rfl rfl
  fin_cases v <;> simp only [ccPotFrom0] at hge hle ⊢ <;> omega

private lemma cc_dist_to4 (v : Fin 5) : crossContamInst.dist v 4 = (-ccPotTo4 v).toNat := by
  have hv : ∀ x y, crossContamInst.network.Adj x y →
      ccPotTo4 y - ccPotTo4 x ≤ (crossContamInst.travelTime x y : ℤ) := fun x y h => by
    fin_cases x <;> fin_cases y <;> simp_all [crossContamInst, ccNet, ccAdjBool, ccTau, ccPotTo4]
  have hge : ccPotTo4 4 - ccPotTo4 v ≤ (crossContamInst.dist v 4 : ℤ) :=
    dist_ge_of_potential crossContamInst ccPotTo4 hv (crossContamInst.connected_to_dest 0 v)
  have hle : crossContamInst.dist v 4 ≤ (-ccPotTo4 v).toNat := by
    match v with
    | 0 => exact dist_le_two crossContamInst (a := 0) (m := 1) (b := 4) rfl rfl
    | 1 => exact dist_le_step crossContamInst (a := 1) (b := 4) rfl
    | 2 => exact dist_le_step crossContamInst (a := 2) (b := 4) rfl
    | 3 => exact dist_le_step crossContamInst (a := 3) (b := 4) rfl
    | 4 => simp [ccPotTo4]
  fin_cases v <;> simp only [ccPotTo4] at hge hle ⊢ <;> omega

private lemma cc_edt (k : Fin 2) (v : Fin 5) :
    crossContamInst.edt k v = ccRel k + (ccPotFrom0 v).toNat := by
  rw [SNDInstance.edt_def]; exact congrArg (ccRel k + ·) (cc_dist_from0 v)

private lemma cc_ldt (k : Fin 2) (v : Fin 5) :
    crossContamInst.ldt k v = (ccDead k : ℤ) - ((-ccPotTo4 v).toNat : ℤ) := by
  rw [SNDInstance.ldt_def]
  have hd : crossContamInst.dist v (crossContamInst.dest k) = (-ccPotTo4 v).toNat := cc_dist_to4 v
  rw [hd]; rfl

/-- The four explicitly labelled time bounds of `fig:motivation-DW`:
$\underline{t}_{k_1}(v_0) = 1$, $\underline{t}_{k_2}(v_0) = 2$,
$\overline{t}_{k_1}(v_2) = 6$, $\overline{t}_{k_2}(v_2) = 7$. -/
theorem crossContamInst_figure_bounds :
    crossContamInst.edt 0 1 = 1 ∧ crossContamInst.edt 1 1 = 2 ∧
    crossContamInst.ldt 0 3 = 6 ∧ crossContamInst.ldt 1 3 = 7 := by
  simp [cc_edt, cc_ldt, ccRel, ccDead, ccPotFrom0, ccPotTo4]

/-- The time horizon of `crossContamInst` is $10$. -/
theorem crossContamInst_horizon : crossContamInst.horizon = 10 := by
  rw [SNDInstance.horizon_def]
  have h : (Finset.univ.image crossContamInst.deadline) = ({8, 9} : Finset ℕ) := by decide
  simp [h]

private def ccMainPath : ArrowWalk crossContamInst.network.AdjHom 0 4 :=
  ((((ArrowWalk.nil (Q := crossContamInst.network.AdjHom) 0).cons
    (⟨rfl⟩ : crossContamInst.network.AdjHom 0 1)).cons
    (⟨rfl⟩ : crossContamInst.network.AdjHom 1 2)).cons
    (⟨rfl⟩ : crossContamInst.network.AdjHom 2 3)).cons
    (⟨rfl⟩ : crossContamInst.network.AdjHom 3 4)

private lemma ccMainPath_arcs :
    walkArcPairs ccMainPath = [(0, 1), (1, 2), (2, 3), (3, 4)] := by
  simp only [ccMainPath, walkArcPairs_cons, walkArcPairs_nil]; rfl

private lemma ccMainPath_vertices : ccMainPath.vertices = [0, 1, 2, 3, 4] := by
  simp only [ccMainPath, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; rfl

private def ccCons : Finset (Consolidation (Fin 5) (Fin 2)) :=
  { ⟨0, 1, {0}⟩, ⟨0, 1, {1}⟩, ⟨1, 2, {0, 1}⟩, ⟨2, 3, {0, 1}⟩, ⟨3, 4, {0}⟩, ⟨3, 4, {1}⟩ }

/-- SND solution for `fig:motivation-DW`: both commodities traverse $s \to v_0 \to v_1 \to v_2 \to
d$, consolidated as $\{k_1, k_2\}$ on both $(v_0, v_1)$ and $(v_1, v_2)$. -/
def crossContamSol : SNDSolution crossContamInst where
  path _ := ccMainPath
  path_isPath _ := by
    change ccMainPath.IsPath; rw [ArrowWalk.isPath_def, ccMainPath_vertices]; decide
  consolidations := ccCons
  cons_adj c hc := by
    simp only [ccCons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  cons_nonempty c hc := by
    simp only [ccCons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unique_on_path k x y hxy := by
    change (x, y) ∈ walkArcPairs ccMainPath at hxy; rw [ccMainPath_arcs] at hxy
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · refine existsUnique_of_filter_card_eq_one ccCons _ ?_; fin_cases k <;> decide
  mem_path_of_cons c hc k hk := by
    change (c.src, c.dst) ∈ walkArcPairs ccMainPath; rw [ccMainPath_arcs]
    simp only [ccCons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases k <;> simp_all

private lemma cc_dispatchVertices_all (u : Fin 5 × Fin 2) :
    u ∈ crossContamSol.dispatchVertices := by
  rw [SNDSolution.mem_dispatchVertices_iff]
  change u.1 ∈ ccMainPath.vertices; rw [ccMainPath_vertices]; fin_cases u <;> decide

private lemma cc_dispatchGraph_adj_iff (u u' : Fin 5 × Fin 2) :
    crossContamSol.dispatchGraph.Adj u u' ↔
      (u.1 = 0 ∧ u'.1 = 1 ∧ u.2 = u'.2) ∨ (u.1 = 1 ∧ u'.1 = 2) ∨
      (u.1 = 2 ∧ u'.1 = 3) ∨ (u.1 = 3 ∧ u'.1 = 4 ∧ u.2 = u'.2) := by
  rw [SNDSolution.dispatchGraph_adj_iff]; change (∃ c ∈ ccCons, _) ↔ _
  simp only [ccCons, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  rcases u with ⟨v, k⟩; rcases u' with ⟨v', k'⟩
  fin_cases v <;> fin_cases k <;> fin_cases v' <;> fin_cases k' <;> decide

/-- No single-node walk in `crossContamSol` is too-long. -/
theorem crossContamSol_noSingleNodeTooLong : crossContamSol.NoSingleNodeTooLong := by
  rw [SNDSolution.noSingleNodeTooLong_iff]
  rintro ⟨v, k⟩ _; rw [cc_edt, cc_ldt]; fin_cases k <;> fin_cases v <;> decide

/-- No single-arc walk in `crossContamSol` is too-long (`sections/refinement.tex:219`). -/
theorem crossContamSol_noSingleArcTooLong {u u' : Fin 5 × Fin 2}
    (hadj : crossContamSol.dispatchGraph.Adj u u') :
    ¬ crossContamInst.IsTooLong ((ArrowWalk.nil (Q := crossContamSol.dispatchGraph.AdjHom) u).cons
      ⟨hadj⟩) := by
  rw [SNDInstance.isTooLong_iff, SNDInstance.realArrivalTime_cons, SNDInstance.realArrivalTime_nil,
    cc_edt, cc_ldt, not_lt]
  rw [cc_dispatchGraph_adj_iff] at hadj
  rcases u with ⟨v, k⟩; rcases u' with ⟨v', k'⟩
  fin_cases v <;> fin_cases k <;> fin_cases v' <;> fin_cases k' <;>
    simp_all [crossContamInst, ccTau, ccRel, ccDead, ccPotFrom0, ccPotTo4]

/-- The 2-arc dispatch walk $u_{0, j_0} \to u_{1, j_1} \to u_{2, j_2}$ on $v_0 \to v_1 \to v_2$
in `crossContamSol`. -/
def crossContamWalk (j₀ j₁ j₂ : Fin 2) :
    ArrowWalk crossContamSol.dispatchGraph.AdjHom (1, j₀) (3, j₂) :=
  ((ArrowWalk.nil (Q := crossContamSol.dispatchGraph.AdjHom) (1, j₀)).cons
    ⟨(cc_dispatchGraph_adj_iff (1, j₀) (2, j₁)).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩).cons
    ⟨(cc_dispatchGraph_adj_iff (2, j₁) (3, j₂)).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

private lemma ccWalk_realArrivalTime (j₀ j₁ j₂ : Fin 2) :
    crossContamInst.realArrivalTime (crossContamWalk j₀ j₁ j₂) = ccRel j₀ + 7 := by
  simp only [crossContamWalk, SNDInstance.realArrivalTime_cons, SNDInstance.realArrivalTime_nil,
    cc_edt]
  fin_cases j₀ <;> rfl

private lemma ccWalk_vertices (j₀ j₁ j₂ : Fin 2) :
    walkVertex (crossContamWalk j₀ j₁ j₂) 0 (by simp [crossContamWalk]) = (1, j₀) ∧
    walkVertex (crossContamWalk j₀ j₁ j₂) 1 (by simp [crossContamWalk]) = (2, j₁) ∧
    walkVertex (crossContamWalk j₀ j₁ j₂) 2 (by simp [crossContamWalk]) = (3, j₂) :=
  walk2_walkVertex _ _

private lemma ccWalk_walkRealTime (j₀ j₁ j₂ : Fin 2) :
    crossContamInst.walkRealTime (crossContamWalk j₀ j₁ j₂) 0 (by simp [crossContamWalk]) =
      ccRel j₀ + 1 ∧
    crossContamInst.walkRealTime (crossContamWalk j₀ j₁ j₂) 1 (by simp [crossContamWalk]) =
      ccRel j₀ + 4 ∧
    crossContamInst.walkRealTime (crossContamWalk j₀ j₁ j₂) 2 (by simp [crossContamWalk]) =
      ccRel j₀ + 7 := by
  have hvs := ccWalk_vertices j₀ j₁ j₂
  have hrt0 : crossContamInst.walkRealTime (crossContamWalk j₀ j₁ j₂) 0
      (by simp [crossContamWalk]) = ccRel j₀ + 1 := by
    rw [SNDInstance.walkRealTime_zero, cc_edt]; rfl
  have hrt1 : crossContamInst.walkRealTime (crossContamWalk j₀ j₁ j₂) 1
      (by simp [crossContamWalk]) = ccRel j₀ + 4 := by
    have hs := crossContamInst.walkRealTime_succ (crossContamWalk j₀ j₁ j₂) 0
      (by simp [crossContamWalk])
    rw [hrt0, hvs.1, hvs.2.1] at hs; exact hs
  have hrt2 : crossContamInst.walkRealTime (crossContamWalk j₀ j₁ j₂) 2
      (by simp [crossContamWalk]) = ccRel j₀ + 7 := by
    have hlen : (crossContamWalk j₀ j₁ j₂).length = 2 := rfl
    rw [crossContamInst.walkRealTime_eq_of_eq _ (by simp [crossContamWalk]) le_rfl hlen.symm,
      SNDInstance.walkRealTime_length, ccWalk_realArrivalTime]
  exact ⟨hrt0, hrt1, hrt2⟩

/-- Exact classification on the 8 core paths $u_{0,j_0} u_{1,j_1} u_{2,j_2}$: the 6 paths with
$(j_0, j_2) \neq (0, 1)$ are minimal too-long, whereas $u_{01} u_{11} u_{22}$ and
$u_{01} u_{12} u_{22}$ are not too-long (`sections/refinement.tex:221`). -/
theorem crossContamWalk_isMinimalTooLong_iff (j₀ j₁ j₂ : Fin 2) :
    crossContamSol.IsMinimalTooLong (crossContamWalk j₀ j₁ j₂) ↔ ¬ (j₀ = 0 ∧ j₂ = 1) := by
  have hdisp : crossContamSol.IsDispatchWalk (crossContamWalk j₀ j₁ j₂) :=
    (crossContamSol.isDispatchWalk_iff _).mpr (cc_dispatchVertices_all _)
  rw [isMinimalTooLong_iff_lateness_slackConsumption hdisp]
  have hlen : (crossContamWalk j₀ j₁ j₂).length = 2 := rfl
  have hvs := ccWalk_vertices j₀ j₁ j₂
  obtain ⟨hrt0, hrt1, _⟩ := ccWalk_walkRealTime j₀ j₁ j₂
  constructor
  · rintro ⟨_, hend, _⟩ ⟨rfl, rfl⟩
    rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply, ccWalk_realArrivalTime,
      cc_ldt] at hend
    simp [ccRel, ccDead, ccPotTo4] at hend
  · intro hne
    refine ⟨fun i hi => ?_, ?_, fun i hi0 hi => ?_⟩
    · have hi' : i = 0 ∨ i = 1 := by omega
      rcases hi' with rfl | rfl
      · rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply, hvs.1, hrt0, cc_ldt]
        fin_cases j₀ <;> decide
      · rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply, hvs.2.1, hrt1, cc_ldt]
        fin_cases j₀ <;> fin_cases j₁ <;> decide
    · rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply, ccWalk_realArrivalTime,
        cc_ldt]
      fin_cases j₀ <;> fin_cases j₂ <;> simp_all [ccRel, ccDead, ccPotTo4]
    · have hi' : i = 1 ∨ i = 2 := by omega
      rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply, ccWalk_realArrivalTime,
        cc_ldt]
      rcases hi' with rfl | rfl
      · rw [SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply, hvs.2.1, hrt1,
          cc_edt]
        fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;>
          simp_all [ccRel, ccDead, ccPotFrom0, ccPotTo4]
      · rw [SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply,
          walkVertex_eq_of_eq _ hi le_rfl hlen.symm, walkVertex_length,
          crossContamInst.walkRealTime_eq_of_eq _ hi le_rfl hlen.symm,
          SNDInstance.walkRealTime_length, ccWalk_realArrivalTime, cc_edt]
        fin_cases j₀ <;> fin_cases j₂ <;> simp_all [ccRel, ccDead, ccPotFrom0, ccPotTo4]

/-- The two non-too-long paths $u_{01} u_{11} u_{22}$ and $u_{01} u_{12} u_{22}$. -/
theorem crossContamWalk_not_isTooLong_01 (j₁ : Fin 2) :
    ¬ crossContamInst.IsTooLong (crossContamWalk 0 j₁ 1) := by
  rw [SNDInstance.isTooLong_iff, ccWalk_realArrivalTime, cc_ldt]; decide

private lemma cc_adj_val_eq {u u' : Fin 5 × Fin 2}
    (h : crossContamSol.dispatchGraph.Adj u u') : u'.1.val = u.1.val + 1 := by
  rw [cc_dispatchGraph_adj_iff] at h
  rcases u with ⟨v, k⟩; rcases u' with ⟨v', k'⟩
  fin_cases v <;> fin_cases v' <;> simp_all

private lemma cc_walk_val_eq {u v : Fin 5 × Fin 2}
    (W : ArrowWalk crossContamSol.dispatchGraph.AdjHom u v) :
    v.1.val = u.1.val + W.length := by
  let : Quiver (Fin 5 × Fin 2) := ⟨crossContamSol.dispatchGraph.AdjHom⟩
  induction W with
  | nil => simp
  | cons q e ih =>
    have hstep := cc_adj_val_eq e.down
    change _ = u.1.val + (ArrowWalk.length (Q := crossContamSol.dispatchGraph.AdjHom) q + 1)
    omega

private lemma cc_walkDuration_of_len2 {u v : Fin 5 × Fin 2}
    (W : ArrowWalk crossContamSol.dispatchGraph.AdjHom u v) (hlen : W.length = 2) :
    (u.1 = 1 → crossContamInst.walkDuration W = 6) ∧
    (u.1 = 2 → crossContamInst.walkDuration W = 5) := by
  have he0 := walkVertex_adj W 0 (by omega)
  have he1 := walkVertex_adj W 1 (by omega)
  have hv0 : walkVertex W 0 (by omega) = u := walkVertex_zero W _
  have hv2 : walkVertex W 2 (by omega) = v := by
    rw [walkVertex_eq_of_eq W (by omega) le_rfl hlen.symm, walkVertex_length]
  rw [hv0] at he0; rw [hv2] at he1
  have h1 := cc_adj_val_eq he0
  have h2 := cc_adj_val_eq he1
  have hdur : crossContamInst.walkDuration W =
      crossContamInst.travelTime u.1 (walkVertex W 1 (by omega)).1 +
        crossContamInst.travelTime (walkVertex W 1 (by omega)).1 v.1 := by
    have hs1 := crossContamInst.walkRealTime_succ W 0 (by omega)
    have hs2 := crossContamInst.walkRealTime_succ W 1 (by omega)
    simp only [Nat.zero_add] at hs1
    rw [SNDInstance.walkRealTime_zero, hv0] at hs1
    rw [hv2, hs1] at hs2
    have hlast : crossContamInst.walkRealTime W 2 (by omega) =
        crossContamInst.realArrivalTime W := by
      rw [crossContamInst.walkRealTime_eq_of_eq W (by omega) le_rfl hlen.symm,
        SNDInstance.walkRealTime_length]
    rw [hlast, crossContamInst.realArrivalTime_eq_edt_add_walkDuration] at hs2
    omega
  constructor <;> intro hu
  · have hm : (walkVertex W 1 (by omega)).1 = 2 := Fin.ext (by rw [hu] at h1; exact h1)
    have hv : v.1 = 3 := Fin.ext (by rw [hm] at h2; exact h2)
    rw [hdur, hu, hm, hv]; rfl
  · have hm : (walkVertex W 1 (by omega)).1 = 3 := Fin.ext (by rw [hu] at h1; exact h1)
    have hv : v.1 = 4 := Fin.ext (by rw [hm] at h2; exact h2)
    rw [hdur, hu, hm, hv]; rfl

/-- Every minimal too-long path in `crossContamSol` starts at $v_0$, ends at $v_2$, has length 2,
and satisfies $(j_0, j_2) \neq (0, 1)$ — i.e., the 6 paths of `fig:motivation-DW` are ALL minimal
too-long paths in `crossContamSol`. -/
theorem crossContamSol_minimalTooLong_spec {u v : Fin 5 × Fin 2}
    {W : ArrowWalk crossContamSol.dispatchGraph.AdjHom u v}
    (hW : crossContamSol.IsMinimalTooLong W) :
    u.1 = 1 ∧ v.1 = 3 ∧ W.length = 2 ∧ ¬ (u.2 = 0 ∧ v.2 = 1) := by
  have hpos : 0 < W.length :=
    hW.length_pos_of_noSingleNodeTooLong crossContamSol_noSingleNodeTooLong
  have hlat_pos := lateness_end_pos_of_isMinimalTooLong hW
  have hlat_pref := lateness_prefix_nonpos_of_isMinimalTooLong hW
  have hslack := lateness_le_slackConsumption_of_isMinimalTooLong hW
  have hval := cc_walk_val_eq W
  -- u.1 ≠ 0: step 0 → 1 has slack consumption 0, contradicting 0 < lateness ≤ slack.
  have hu0 : u.1 ≠ 0 := by
    intro hu0
    have h1 := lt_of_lt_of_le hlat_pos (hslack 1 Nat.one_pos hpos)
    have hadj := walkVertex_adj W 0 hpos
    have hrt1 := crossContamInst.walkRealTime_succ W 0 hpos
    simp only [Nat.zero_add, walkVertex_zero, SNDInstance.walkRealTime_zero] at hadj hrt1
    rw [SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply, hrt1] at h1
    rw [cc_dispatchGraph_adj_iff] at hadj
    rcases u with ⟨u1, k1⟩; dsimp only at hu0; subst hu0
    have hnext : (walkVertex W 1 hpos).1 = 1 ∧ (walkVertex W 1 hpos).2 = k1 := by
      rcases hadj with ⟨_, h1', h2'⟩ | ⟨h', _⟩ | ⟨h', _⟩ | ⟨h', _⟩ <;>
        first | exact ⟨h1', h2'.symm⟩ | simp at h'
    dsimp only at h1
    rw [hnext.1, hnext.2, cc_edt, cc_edt] at h1
    have ht01 : crossContamInst.travelTime 0 1 = 1 := rfl
    rw [ht01] at h1; fin_cases k1 <;> simp [ccRel, ccPotFrom0] at h1
  have hlen_ne1 : W.length ≠ 1 := by
    intro hlen1
    cases W with
    | nil => simp at hlen1
    | cons q e =>
      cases q with
      | nil =>
        exact crossContamSol_noSingleArcTooLong e.down
          ((SNDSolution.isMinimalTooLong_def crossContamSol _).mp hW).2.1
      | cons _ _ => simp at hlen1
  have hcase : (u.1 = 1 ∧ v.1 = 3 ∧ W.length = 2) ∨
      (u.1 = 2 ∧ v.1 = 4 ∧ W.length = 2) ∨ (u.1 = 1 ∧ v.1 = 4 ∧ W.length = 3) := by
    have hu_ne : u.1.val ≠ 0 := fun h => hu0 (Fin.ext h)
    have : (u.1.val = 1 ∧ v.1.val = 3 ∧ W.length = 2) ∨
        (u.1.val = 2 ∧ v.1.val = 4 ∧ W.length = 2) ∨
        (u.1.val = 1 ∧ v.1.val = 4 ∧ W.length = 3) := by
      have := u.1.isLt; have := v.1.isLt; omega
    rcases this with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨Fin.ext h1, Fin.ext h2, h3⟩
    · exact Or.inr (Or.inl ⟨Fin.ext h1, Fin.ext h2, h3⟩)
    · exact Or.inr (Or.inr ⟨Fin.ext h1, Fin.ext h2, h3⟩)
  rcases hcase with ⟨hu1, hv1, hlen2⟩ | ⟨hu1, hv1, hlen2⟩ | ⟨hu1, hv1, hlen3⟩
  · refine ⟨hu1, hv1, hlen2, fun ⟨hk0, hk1⟩ => ?_⟩
    have hdur := (cc_walkDuration_of_len2 W hlen2).1 hu1
    rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply,
      crossContamInst.realArrivalTime_eq_edt_add_walkDuration, hdur, hu1, hv1, hk0, hk1,
      cc_edt, cc_ldt] at hlat_pos
    simp [ccRel, ccDead, ccPotFrom0, ccPotTo4] at hlat_pos
  · exfalso
    have hdur := (cc_walkDuration_of_len2 W hlen2).2 hu1
    rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply,
      crossContamInst.realArrivalTime_eq_edt_add_walkDuration, hdur, hu1, hv1,
      cc_edt, cc_ldt] at hlat_pos
    rcases u with ⟨_, ku⟩; rcases v with ⟨_, kv⟩
    fin_cases ku <;> fin_cases kv <;> simp [ccRel, ccDead, ccPotFrom0, ccPotTo4] at hlat_pos
  · exfalso
    set sp := walkSplit W 2 (by omega)
    have hpdur := (cc_walkDuration_of_len2 sp.pref sp.pref_length).1 hu1
    have hmid1 : sp.mid.1 = 3 :=
      Fin.ext (by have := cc_walk_val_eq sp.pref; rw [hu1, sp.pref_length] at this; exact this)
    have he2 := walkVertex_adj W 2 (by omega)
    have hv2 : walkVertex W 2 (by omega) = sp.mid := by rw [walkVertex_def]
    have hv3 : walkVertex W 3 (by omega) = v := by
      rw [walkVertex_eq_of_eq W (by omega) le_rfl hlen3.symm, walkVertex_length]
    rw [hv2, hv3, cc_dispatchGraph_adj_iff] at he2
    have hkeq : sp.mid.2 = v.2 := by
      rcases he2 with ⟨h, _, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, hk⟩ <;>
        first | exact hk | (rw [hmid1] at h; exact absurd h (by decide))
    have hrt2 : crossContamInst.walkRealTime W 2 (by omega) = crossContamInst.edt u.2 1 + 6 := by
      rw [SNDInstance.walkRealTime_def]; change crossContamInst.realArrivalTime sp.pref = _
      rw [crossContamInst.realArrivalTime_eq_edt_add_walkDuration, hpdur, hu1]
    have hrt3 : crossContamInst.realArrivalTime W = crossContamInst.edt u.2 1 + 8 := by
      have hs := crossContamInst.walkRealTime_succ W 2 (by omega)
      rw [hv2, hv3, hrt2, hmid1, hv1] at hs
      rw [crossContamInst.walkRealTime_eq_of_eq W (by omega) le_rfl hlen3.symm,
        SNDInstance.walkRealTime_length] at hs
      exact hs
    have hp2 := hlat_pref 2 (by omega)
    rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply, hv2, hrt2, hmid1, hkeq,
      cc_edt, cc_ldt] at hp2
    rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply, hrt3, hv1,
      cc_edt, cc_ldt] at hlat_pos
    rcases u with ⟨_, ku⟩; rcases v with ⟨_, kv⟩
    fin_cases ku <;> fin_cases kv <;> simp [ccRel, ccDead, ccPotFrom0, ccPotTo4] at hp2 hlat_pos

/-- Exact characterisation of minimal-TLP arcs in `crossContamSol`: all 8 core arcs between
$v_0 \to v_1$ and $v_1 \to v_2$ appear on minimal too-long paths, and no other arcs do. -/
theorem crossContamSol_isMinimalTLPArc_iff (u' u : Fin 5 × Fin 2) :
    IsMinimalTLPArc crossContamSol u' u ↔ (u'.1 = 1 ∧ u.1 = 2) ∨ (u'.1 = 2 ∧ u.1 = 3) := by
  constructor
  · rintro ⟨p, hpmin, i, hi, rfl, rfl⟩
    obtain ⟨hu1, hv1, hlen, -⟩ := crossContamSol_minimalTooLong_spec hpmin
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · refine Or.inl ⟨by rw [walkVertex_zero]; exact hu1, ?_⟩
      have hstep := cc_adj_val_eq (walkVertex_adj p.walk 0 hi)
      rw [walkVertex_zero, hu1] at hstep; exact Fin.ext hstep
    · refine Or.inr ⟨?_, by
        rw [walkVertex_eq_of_eq p.walk hi le_rfl hlen.symm, walkVertex_length]; exact hv1⟩
      have hstep := cc_adj_val_eq (walkVertex_adj p.walk 0 (by omega))
      rw [walkVertex_zero, hu1] at hstep; exact Fin.ext hstep
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rcases u' with ⟨v', j₀⟩; rcases u with ⟨v, j₁⟩; subst h1; subst h2
      exact ⟨⟨(1, j₀), (3, 0), crossContamWalk j₀ j₁ 0, by simp [crossContamWalk]⟩,
        (crossContamWalk_isMinimalTooLong_iff j₀ j₁ 0).mpr (by rintro ⟨_, h⟩; simp at h),
        0, by simp [crossContamWalk], (ccWalk_vertices j₀ j₁ 0).1, (ccWalk_vertices j₀ j₁ 0).2.1⟩
    · rcases u' with ⟨v', j₁⟩; rcases u with ⟨v, j₂⟩; subst h1; subst h2
      exact ⟨⟨(1, 1), (3, j₂), crossContamWalk 1 j₁ j₂, by simp [crossContamWalk]⟩,
        (crossContamWalk_isMinimalTooLong_iff 1 j₁ j₂).mpr (by rintro ⟨h, _⟩; simp at h),
        1, by simp [crossContamWalk], (ccWalk_vertices 1 j₁ j₂).2.1, (ccWalk_vertices 1 j₁ j₂).2.2⟩

private lemma cc_full_roundDown_of_le_ten (a b : Fin 5) {t : ℕ} (ht : t ≤ 10) :
    (TimeDiscretisation.full crossContamInst).roundDown a b t = t :=
  (TimeDiscretisation.full crossContamInst).roundDown_eq_self
    ((TimeDiscretisation.mem_full_points crossContamInst t a b).mpr (by
      rw [crossContamInst_horizon]; exact ht))

/-- Under the full time discretisation $\mathcal{T}_{\mathrm{full}}$, every minimal too-long path
in `crossContamSol` is $\mathcal{T}_{\mathrm{full}}$-relaxed too-long
(`sections/refinement.tex:222`). -/
theorem crossContamSol_all_minimalTooLong_relaxedTooLong_full :
    ∀ (u v : Fin 5 × Fin 2) (W : ArrowWalk crossContamSol.dispatchGraph.AdjHom u v),
      crossContamSol.IsMinimalTooLong W →
      crossContamInst.IsRelaxedTooLong (TimeDiscretisation.full crossContamInst) W := by
  intro u v W hW
  obtain ⟨hu1, hv1, hlen, hne⟩ := crossContamSol_minimalTooLong_spec hW
  have h1 := walkVertex_adj W 0 (by omega)
  have hv0 : walkVertex W 0 (by omega) = u := walkVertex_zero W _
  have hv2 : walkVertex W 2 (by omega) = v := by
    rw [walkVertex_eq_of_eq W (by omega) le_rfl hlen.symm, walkVertex_length]
  rw [hv0] at h1
  have hm1 : (walkVertex W 1 (by omega)).1 = 2 :=
    Fin.ext (by have := cc_adj_val_eq h1; rw [hu1] at this; exact this)
  have hr0 : crossContamInst.walkRelaxedTime (TimeDiscretisation.full crossContamInst) W 0
      (by omega) = crossContamInst.edt u.2 1 := by rw [SNDInstance.walkRelaxedTime_zero, hu1]
  have hr1 : crossContamInst.walkRelaxedTime (TimeDiscretisation.full crossContamInst) W 1
      (by omega) = crossContamInst.edt u.2 1 + 3 := by
    have hs := crossContamInst.walkRelaxedTime_succ (TimeDiscretisation.full crossContamInst)
      W 0 (by omega)
    rw [hr0, hv0, hu1, hm1, cc_full_roundDown_of_le_ten _ _ (by
      rw [cc_edt]; match u.2 with | 0 => decide | 1 => decide)] at hs
    exact hs
  have hr2 : crossContamInst.relaxedArrivalTime (TimeDiscretisation.full crossContamInst) W =
      crossContamInst.edt u.2 1 + 6 := by
    have hs := crossContamInst.walkRelaxedTime_succ (TimeDiscretisation.full crossContamInst)
      W 1 (by omega)
    rw [hr1, hv2, hm1, hv1, cc_full_roundDown_of_le_ten _ _ (by
      rw [cc_edt]; match u.2 with | 0 => decide | 1 => decide),
      crossContamInst.walkRelaxedTime_eq_of_eq _ W (by omega) le_rfl hlen.symm,
      SNDInstance.walkRelaxedTime_length] at hs
    exact hs
  rw [SNDInstance.isRelaxedTooLong_iff, hr2, hv1, cc_edt, cc_ldt]
  rcases u with ⟨_, ku⟩; rcases v with ⟨_, kv⟩
  fin_cases ku <;> fin_cases kv <;> simp_all [ccRel, ccDead, ccPotFrom0, ccPotTo4]

/-- Cross-contamination failure of naive node-level propagation (`sections/refinement.tex:266-270`):
under the full discretisation $\mathcal{T}_{\mathrm{full}}$, any naive node-level propagation $\pi$
on $D_S$ assigns $\pi(u_{12}) = 4$ (contaminated by $u_{01} u_{12} u_{21}$) and
$\pi(u_{22}) = 7 \not> 7 = \overline{t}(u_{22})$. Moreover, such a $\pi$ uniquely exists. -/
theorem crossContamSol_naiveNodePropagation_crossContamination
    {π : Fin 5 × Fin 2 → ℕ}
    (hπ : IsNaiveNodePropagation crossContamSol (TimeDiscretisation.full crossContamInst) π) :
    π (1, 0) = 1 ∧ π (1, 1) = 2 ∧ π (2, 1) = 4 ∧ π (3, 1) = 7 ∧
    ¬ (crossContamInst.ldt 1 3 < (π (3, 1) : ℤ)) := by
  have ht12 : crossContamInst.travelTime 1 2 = 3 := rfl
  have ht23 : crossContamInst.travelTime 2 3 = 3 := rfl
  have h1 : ∀ k : Fin 2, π (1, k) = ccRel k + 1 := fun k => by
    have hno : ¬ ∃ u', IsMinimalTLPArc crossContamSol u' (1, k) := by
      rintro ⟨u', hu'⟩; rw [crossContamSol_isMinimalTLPArc_iff] at hu'; simp at hu'
    rw [(hπ (1, k)).1 hno, cc_edt]; rfl
  have h2_eq : ∀ j₁ : Fin 2, π (2, j₁) = 4 := fun j₁ => by
    have harc : IsMinimalTLPArc crossContamSol (1, 0) (2, j₁) :=
      (crossContamSol_isMinimalTLPArc_iff (1, 0) (2, j₁)).mpr (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨hle, ⟨u', hu', heq⟩⟩ := (hπ (2, j₁)).2 ⟨(1, 0), harc⟩
    have hle4 : π (2, j₁) ≤ 4 := by
      have h := hle (1, 0) harc
      rw [h1 0, cc_full_roundDown_of_le_ten 1 2 (by decide)] at h; exact h
    have hge4 : 4 ≤ π (2, j₁) := by
      rw [crossContamSol_isMinimalTLPArc_iff] at hu'
      rcases hu' with ⟨hv', _⟩ | ⟨_, h23⟩
      · rcases u' with ⟨v', k'⟩; dsimp only at hv' heq; subst hv'
        rw [h1 k', cc_full_roundDown_of_le_ten 1 2 (by match k' with | 0 => decide | 1 => decide),
          ht12] at heq
        match k' with | 0 => simp [ccRel] at heq; omega | 1 => simp [ccRel] at heq; omega
      · simp at h23
    omega
  have h31 : π (3, 1) = 7 := by
    have harc : IsMinimalTLPArc crossContamSol (2, 1) (3, 1) :=
      (crossContamSol_isMinimalTLPArc_iff (2, 1) (3, 1)).mpr (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨hle, ⟨u', hu', heq⟩⟩ := (hπ (3, 1)).2 ⟨(2, 1), harc⟩
    have hle7 : π (3, 1) ≤ 7 := by
      have h := hle (2, 1) harc
      rw [h2_eq 1, cc_full_roundDown_of_le_ten 2 3 (by decide)] at h; exact h
    have hge7 : 7 ≤ π (3, 1) := by
      rw [crossContamSol_isMinimalTLPArc_iff] at hu'
      rcases hu' with ⟨_, h32⟩ | ⟨hv', _⟩
      · simp at h32
      · rcases u' with ⟨v', k'⟩; dsimp only at hv' heq; subst hv'
        rw [h2_eq k', cc_full_roundDown_of_le_ten 2 3 (by decide), ht23] at heq; omega
    omega
  exact ⟨h1 0, h1 1, h2_eq 1, h31, by rw [h31, cc_ldt]; decide⟩

/-- Existence of a naive node-level propagation witness on `crossContamSol` under
$\mathcal{T}_{\mathrm{full}}$ (non-vacuity of
`crossContamSol_naiveNodePropagation_crossContamination`). -/
theorem crossContamSol_exists_naiveNodePropagation :
    ∃ π : Fin 5 × Fin 2 → ℕ,
      IsNaiveNodePropagation crossContamSol (TimeDiscretisation.full crossContamInst) π := by
  let π : Fin 5 × Fin 2 → ℕ := fun u =>
    if u.1 = 2 then 4 else if u.1 = 3 then 7 else crossContamInst.edt u.2 u.1
  have hpi1 : ∀ k : Fin 2, π (1, k) = ccRel k + 1 := fun k => by
    change (if (1 : Fin 5) = 2 then 4 else if (1 : Fin 5) = 3 then 7 else crossContamInst.edt k 1) =
      ccRel k + 1
    simp [cc_edt, ccPotFrom0]
  have hpi2 : ∀ k : Fin 2, π (2, k) = 4 := fun _ => rfl
  have hpi3 : ∀ k : Fin 2, π (3, k) = 7 := fun _ => rfl
  have ht12 : crossContamInst.travelTime 1 2 = 3 := rfl
  have ht23 : crossContamInst.travelTime 2 3 = 3 := rfl
  refine ⟨π, fun ⟨v, k⟩ => ?_⟩
  match v with
  | 0 | 1 | 4 =>
    exact ⟨fun _ => rfl, fun ⟨u', hu'⟩ => by
      rw [crossContamSol_isMinimalTLPArc_iff] at hu'; simp at hu'⟩
  | 2 =>
    have harc : IsMinimalTLPArc crossContamSol (1, 0) (2, k) :=
      (crossContamSol_isMinimalTLPArc_iff _ _).mpr (Or.inl ⟨rfl, rfl⟩)
    refine ⟨fun hno => absurd ⟨(1, 0), harc⟩ hno, fun _ => ⟨fun u' hu' => ?_, ⟨(1, 0), harc, ?_⟩⟩⟩
    · rw [crossContamSol_isMinimalTLPArc_iff] at hu'
      rcases hu' with ⟨hv', _⟩ | ⟨_, h23⟩
      · rcases u' with ⟨v', k'⟩; dsimp only at hv' ⊢; subst hv'
        rw [hpi2, hpi1, ht12, cc_full_roundDown_of_le_ten 1 2
          (by match k' with | 0 => decide | 1 => decide)]
        match k' with | 0 => decide | 1 => decide
      · simp at h23
    · dsimp only; rw [hpi2, hpi1, ht12, cc_full_roundDown_of_le_ten 1 2 (by decide)]; rfl
  | 3 =>
    have harc : IsMinimalTLPArc crossContamSol (2, 1) (3, k) :=
      (crossContamSol_isMinimalTLPArc_iff _ _).mpr (Or.inr ⟨rfl, rfl⟩)
    refine ⟨fun hno => absurd ⟨(2, 1), harc⟩ hno, fun _ => ⟨fun u' hu' => ?_, ⟨(2, 1), harc, ?_⟩⟩⟩
    · rw [crossContamSol_isMinimalTLPArc_iff] at hu'
      rcases hu' with ⟨_, h32⟩ | ⟨hv', _⟩
      · simp at h32
      · rcases u' with ⟨v', k'⟩; dsimp only at hv' ⊢; subst hv'
        rw [hpi3, hpi2, ht23, cc_full_roundDown_of_le_ten 2 3 (by decide)]
    · dsimp only; rw [hpi3, hpi2, ht23, cc_full_roundDown_of_le_ten 2 3 (by decide)]

private lemma cc_teVertices_time_le_eight {w : (Fin 5 × Fin 2) × ℕ}
    (hw : w ∈ teVertices crossContamSol) : w.2 ≤ 8 := by
  rcases (mem_teVertices_iff crossContamSol w).mp hw with ⟨⟨src, dst, W, hpos⟩, hpmin, i, hi, rfl⟩
  obtain ⟨hu1, _, hlen, -⟩ := crossContamSol_minimalTooLong_spec hpmin
  rw [SNDInstance.walkTimedNode_def]
  have hle : crossContamInst.walkRealTime W i hi ≤ crossContamInst.realArrivalTime W := by
    rw [SNDInstance.walkRealTime_def, crossContamInst.realArrivalTime_eq_edt_add_walkDuration,
      crossContamInst.realArrivalTime_eq_edt_add_walkDuration]
    set hsp := walkSplit W i hi
    have hcomp : crossContamInst.walkDuration W =
        crossContamInst.walkDuration hsp.pref + crossContamInst.walkDuration hsp.suff := by
      rw [← SNDInstance.walkDuration_comp, hsp.comp_eq]
    omega
  rw [crossContamInst.realArrivalTime_eq_edt_add_walkDuration,
    (cc_walkDuration_of_len2 W hlen).1 hu1, hu1, cc_edt] at hle
  exact le_trans hle (by match src.2 with | 0 => decide | 1 => decide)

private lemma cc_teRelaxedTime_full_eq_snd {w : (Fin 5 × Fin 2) × ℕ}
    (hw : w ∈ teVertices crossContamSol) :
    teRelaxedTime crossContamSol (TimeDiscretisation.full crossContamInst) w = w.2 := by
  obtain ⟨w₀, P, hw₀, hreal, hrel⟩ :=
    exists_path_realising_teRelaxedTime (TimeDiscretisation.full crossContamInst) hw
  have hmem : ∀ (i : ℕ) (hi : i ≤ P.length), walkVertex P i hi ∈ teVertices crossContamSol :=
    fun i hi => by
      rw [walkVertex_def]
      exact mem_teVerticesOf_end_of_walk (walkSplit P i hi).pref
        (teStarts_subset_teVertices crossContamSol hw₀)
  have heq : ∀ (i : ℕ) (hi : i ≤ P.length),
      crossContamInst.walkRelaxedTime (TimeDiscretisation.full crossContamInst) (projTEWalk P) i
        (by rw [projTEWalk_length]; exact hi) =
      crossContamInst.walkRealTime (projTEWalk P) i (by rw [projTEWalk_length]; exact hi) := by
    intro i
    induction i with
    | zero => intro _; rw [SNDInstance.walkRelaxedTime_zero, SNDInstance.walkRealTime_zero]
    | succ i ih =>
      intro hi
      have hilt : i < P.length := hi
      have hilt' : i < (projTEWalk P).length := by rw [projTEWalk_length]; exact hilt
      rw [crossContamInst.walkRelaxedTime_succ _ _ i hilt',
        crossContamInst.walkRealTime_succ _ i hilt', ih hilt.le,
        cc_full_roundDown_of_le_ten _ _ (by
          rw [hreal i hilt.le]
          exact le_trans (cc_teVertices_time_le_eight (hmem i hilt.le)) (by decide))]
  have hlast := heq P.length le_rfl
  rw [hrel P.length le_rfl, hreal P.length le_rfl, walkVertex_length] at hlast
  exact hlast

/-- Resolution via time-expansion in $D_\mathcal{W}$ (`sections/refinement.tex:272-277`):
$(u_{12}, 4)$ and $(u_{12}, 5)$ are distinct vertices of $D_\mathcal{W}$,
$(u_{22}, 8) \in \mathcal{B}_\mathcal{W}$, and under $\mathcal{T}_{\mathrm{full}}$ we have
$\pi_{(u_{22}, 8)} = 8 > 7 = \overline{t}(u_{22})$ as well as $\pi_w > \overline{t}(w)$ for every
boundary node $w \in \mathcal{B}_\mathcal{W}$. -/
theorem crossContamSol_teGraph_resolves_crossContamination :
    ((2, 1), 4) ∈ teVertices crossContamSol ∧
    ((2, 1), 5) ∈ teVertices crossContamSol ∧
    (((2, 1), 4) : (Fin 5 × Fin 2) × ℕ) ≠ ((2, 1), 5) ∧
    ((3, 1), 8) ∈ teBoundaries crossContamSol ∧
    teRelaxedTime crossContamSol (TimeDiscretisation.full crossContamInst) ((3, 1), 8) = 8 ∧
    crossContamInst.ldt 1 3 <
      (teRelaxedTime crossContamSol (TimeDiscretisation.full crossContamInst) ((3, 1), 8) : ℤ) ∧
    ∀ w ∈ teBoundaries crossContamSol,
      crossContamInst.ldt w.1.2 w.1.1 <
        (teRelaxedTime crossContamSol (TimeDiscretisation.full crossContamInst) w : ℤ) := by
  have h12_4 : ((2, 1), 4) ∈ teVertices crossContamSol :=
    (mem_teVertices_iff _ _).mpr
      ⟨⟨(1, 0), (3, 0), crossContamWalk 0 1 0, by simp [crossContamWalk]⟩,
        (crossContamWalk_isMinimalTooLong_iff 0 1 0).mpr (by decide), 1, by simp [crossContamWalk],
        by rw [SNDInstance.walkTimedNode_def, (ccWalk_vertices 0 1 0).2.1,
          (ccWalk_walkRealTime 0 1 0).2.1]; rfl⟩
  have h12_5 : ((2, 1), 5) ∈ teVertices crossContamSol :=
    (mem_teVertices_iff _ _).mpr
      ⟨⟨(1, 1), (3, 1), crossContamWalk 1 1 1, by simp [crossContamWalk]⟩,
        (crossContamWalk_isMinimalTooLong_iff 1 1 1).mpr (by decide), 1, by simp [crossContamWalk],
        by rw [SNDInstance.walkTimedNode_def, (ccWalk_vertices 1 1 1).2.1,
          (ccWalk_walkRealTime 1 1 1).2.1]; rfl⟩
  have h22_8 : ((3, 1), 8) ∈ teBoundaries crossContamSol :=
    (mem_teBoundaries_iff _ _).mpr
      ⟨⟨(1, 1), (3, 1), crossContamWalk 1 1 1, by simp [crossContamWalk]⟩,
        (crossContamWalk_isMinimalTooLong_iff 1 1 1).mpr (by decide),
        by rw [ccWalk_realArrivalTime]; rfl⟩
  have hpi8 : teRelaxedTime crossContamSol (TimeDiscretisation.full crossContamInst) ((3, 1), 8) =
      8 := cc_teRelaxedTime_full_eq_snd (teBoundaries_subset_teVertices crossContamSol h22_8)
  have hall : ∀ w ∈ teBoundaries crossContamSol,
      crossContamInst.ldt w.1.2 w.1.1 <
        (teRelaxedTime crossContamSol (TimeDiscretisation.full crossContamInst) w : ℤ) :=
    (all_minimalTooLong_relaxedTooLong_iff_teRelaxedTime_gt_ldt
      crossContamSol_noSingleNodeTooLong (TimeDiscretisation.full crossContamInst)).mp
      crossContamSol_all_minimalTooLong_relaxedTooLong_full
  exact ⟨h12_4, h12_5, by decide, h22_8, hpi8, hall _ h22_8, hall⟩

end CrossContaminationExample

/-! ### Example 2: Marking Rule Illustration (`fig:markingrule`) -/

section MarkingRuleExample

-- Vertices: 0 = s, 1 = v₀, 2 = v₁, 3 = v₂, 4 = w, 5 = t; commodities: 0 = k₁, 1 = k₂.
-- Figure dispatch nodes: u₀ = (1, 0), u₁ = (2, 0), u₂ = (3, 1), u₃ = (3, 0).

private def mrAdjBool : Fin 6 → Fin 6 → Bool
  | 0, 1 | 0, 2 | 0, 4 | 1, 2 | 2, 3 | 2, 4 | 4, 3 | 1, 5 | 2, 5 | 3, 5 | 5, 0 => true
  | _, _ => false

private def mrNet : Digraph (Fin 6) where Adj u w := mrAdjBool u w = true
private def mrTau : Fin 6 → Fin 6 → ℕ | 2, 3 => 3 | 5, 0 => 100 | _, _ => 1
private def mrOrig : Fin 2 → Fin 6 | 0 => 0 | 1 => 2
private def mrDead : Fin 2 → ℕ | 0 => 5 | 1 => 4

private def mrStep {a b : Fin 6} (h : mrAdjBool a b = true) : ArrowWalk mrNet.AdjHom a b :=
  (ArrowWalk.nil (Q := mrNet.AdjHom) a).cons ⟨h⟩

/-- Concrete 6-node, 2-commodity SND instance realizing `fig:markingrule:dispatchgraph`
(`sections/refinement.tex:541-594`). Dispatch nodes $u_0 = (v_0, k_1)$, $u_1 = (v_1, k_1)$,
$u_2 = (v_2, k_2)$, $u_3 = (v_2, k_1)$ have exact windows $[1,4], [1,4], [2,3], [2,4]$ and arc
travel times $\tau(v_0, v_1) = 1$, $\tau(v_1, v_2) = 3$. -/
def markingRuleInst : SNDInstance (Fin 6) (Fin 2) where
  network := mrNet
  origin := mrOrig
  dest _ := 5
  origin_ne_dest k := by fin_cases k <;> decide
  release _ := 0
  deadline := mrDead
  travelTime := mrTau
  travelTime_pos u w _ := by fin_cases u <;> fin_cases w <;> decide
  demand _ := 1
  flowCost _ _ _ := 0
  vehCap _ _ := 2
  vehCap_pos _ _ _ := by decide
  vehCost _ _ := 1
  connected_from_origin k v := by
    match k, v with
    | 0, 0 => exact ⟨ArrowWalk.nil 0⟩
    | 0, 1 | 0, 2 | 0, 4 => exact ⟨mrStep rfl⟩
    | 0, 3 => exact ⟨(mrStep (a := 0) (b := 4) rfl).comp (mrStep (a := 4) (b := 3) rfl)⟩
    | 0, 5 => exact ⟨(mrStep (a := 0) (b := 1) rfl).comp (mrStep (a := 1) (b := 5) rfl)⟩
    | 1, 0 => exact ⟨(mrStep (a := 2) (b := 5) rfl).comp (mrStep (a := 5) (b := 0) rfl)⟩
    | 1, 1 => exact ⟨((mrStep (a := 2) (b := 5) rfl).comp (mrStep (a := 5) (b := 0) rfl)).comp
        (mrStep (a := 0) (b := 1) rfl)⟩
    | 1, 2 => exact ⟨ArrowWalk.nil 2⟩
    | 1, 3 => exact ⟨(mrStep (a := 2) (b := 4) rfl).comp (mrStep (a := 4) (b := 3) rfl)⟩
    | 1, 4 | 1, 5 => exact ⟨mrStep rfl⟩
  connected_to_dest _ v := by
    match v with
    | 0 => exact ⟨(mrStep (a := 0) (b := 1) rfl).comp (mrStep (a := 1) (b := 5) rfl)⟩
    | 1 | 2 | 3 => exact ⟨mrStep rfl⟩
    | 4 => exact ⟨(mrStep (a := 4) (b := 3) rfl).comp (mrStep (a := 3) (b := 5) rfl)⟩
    | 5 => exact ⟨ArrowWalk.nil 5⟩
  min_release_zero := ⟨0, rfl⟩

private def mrPotFrom0 : Fin 6 → ℤ | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 2 | 4 => 1 | 5 => 2
private def mrPotFrom2 : Fin 6 → ℤ | 0 => 101 | 1 => 102 | 2 => 0 | 3 => 2 | 4 => 1 | 5 => 1
private def mrPotTo5 : Fin 6 → ℤ | 0 => -2 | 1 => -1 | 2 => -1 | 3 => -1 | 4 => -2 | 5 => 0

private lemma mr_dist_from0 (v : Fin 6) : markingRuleInst.dist 0 v = (mrPotFrom0 v).toNat := by
  have hv : ∀ x y, markingRuleInst.network.Adj x y →
      mrPotFrom0 y - mrPotFrom0 x ≤ (markingRuleInst.travelTime x y : ℤ) := fun x y h => by
    fin_cases x <;> fin_cases y <;> simp_all [markingRuleInst, mrNet, mrAdjBool, mrTau, mrPotFrom0]
  have hge : mrPotFrom0 v - mrPotFrom0 0 ≤ (markingRuleInst.dist 0 v : ℤ) :=
    dist_ge_of_potential markingRuleInst mrPotFrom0 hv (markingRuleInst.connected_from_origin 0 v)
  have hle : markingRuleInst.dist 0 v ≤ (mrPotFrom0 v).toNat := by
    match v with
    | 0 => simp [mrPotFrom0]
    | 1 | 2 | 4 => exact dist_le_step markingRuleInst rfl
    | 3 => exact dist_le_two markingRuleInst (a := 0) (m := 4) (b := 3) rfl rfl
    | 5 => exact dist_le_two markingRuleInst (a := 0) (m := 1) (b := 5) rfl rfl
  fin_cases v <;> simp only [mrPotFrom0] at hge hle ⊢ <;> omega

private lemma mr_dist_from2 (v : Fin 6) : markingRuleInst.dist 2 v = (mrPotFrom2 v).toNat := by
  have hv : ∀ x y, markingRuleInst.network.Adj x y →
      mrPotFrom2 y - mrPotFrom2 x ≤ (markingRuleInst.travelTime x y : ℤ) := fun x y h => by
    fin_cases x <;> fin_cases y <;> simp_all [markingRuleInst, mrNet, mrAdjBool, mrTau, mrPotFrom2]
  have hge : mrPotFrom2 v - mrPotFrom2 2 ≤ (markingRuleInst.dist 2 v : ℤ) :=
    dist_ge_of_potential markingRuleInst mrPotFrom2 hv (markingRuleInst.connected_from_origin 1 v)
  have hle : markingRuleInst.dist 2 v ≤ (mrPotFrom2 v).toNat := by
    match v with
    | 0 => exact dist_le_two markingRuleInst (a := 2) (m := 5) (b := 0) rfl rfl
    | 1 => exact dist_le_three markingRuleInst (a := 2) (m₁ := 5) (m₂ := 0) (b := 1) rfl rfl rfl
    | 2 => simp [mrPotFrom2]
    | 3 => exact dist_le_two markingRuleInst (a := 2) (m := 4) (b := 3) rfl rfl
    | 4 | 5 => exact dist_le_step markingRuleInst rfl
  fin_cases v <;> simp only [mrPotFrom2] at hge hle ⊢ <;> omega

private lemma mr_dist_to5 (v : Fin 6) : markingRuleInst.dist v 5 = (-mrPotTo5 v).toNat := by
  have hv : ∀ x y, markingRuleInst.network.Adj x y →
      mrPotTo5 y - mrPotTo5 x ≤ (markingRuleInst.travelTime x y : ℤ) := fun x y h => by
    fin_cases x <;> fin_cases y <;> simp_all [markingRuleInst, mrNet, mrAdjBool, mrTau, mrPotTo5]
  have hge : mrPotTo5 5 - mrPotTo5 v ≤ (markingRuleInst.dist v 5 : ℤ) :=
    dist_ge_of_potential markingRuleInst mrPotTo5 hv (markingRuleInst.connected_to_dest 0 v)
  have hle : markingRuleInst.dist v 5 ≤ (-mrPotTo5 v).toNat := by
    match v with
    | 0 => exact dist_le_two markingRuleInst (a := 0) (m := 1) (b := 5) rfl rfl
    | 1 | 2 | 3 => exact dist_le_step markingRuleInst rfl
    | 4 => exact dist_le_two markingRuleInst (a := 4) (m := 3) (b := 5) rfl rfl
    | 5 => simp [mrPotTo5]
  fin_cases v <;> simp only [mrPotTo5] at hge hle ⊢ <;> omega

private lemma mr_edt0 (v : Fin 6) : markingRuleInst.edt 0 v = (mrPotFrom0 v).toNat := by
  rw [SNDInstance.edt_def]; change 0 + markingRuleInst.dist 0 v = _
  rw [Nat.zero_add, mr_dist_from0]

private lemma mr_edt1 (v : Fin 6) : markingRuleInst.edt 1 v = (mrPotFrom2 v).toNat := by
  rw [SNDInstance.edt_def]; change 0 + markingRuleInst.dist 2 v = _
  rw [Nat.zero_add, mr_dist_from2]

private lemma mr_ldt (k : Fin 2) (v : Fin 6) :
    markingRuleInst.ldt k v = (mrDead k : ℤ) - ((-mrPotTo5 v).toNat : ℤ) := by
  rw [SNDInstance.ldt_def]
  have hd : markingRuleInst.dist v (markingRuleInst.dest k) = (-mrPotTo5 v).toNat := mr_dist_to5 v
  rw [hd]; rfl

private def mrPath0 : ArrowWalk markingRuleInst.network.AdjHom 0 5 :=
  ((((ArrowWalk.nil (Q := markingRuleInst.network.AdjHom) 0).cons
    (⟨rfl⟩ : markingRuleInst.network.AdjHom 0 1)).cons
    (⟨rfl⟩ : markingRuleInst.network.AdjHom 1 2)).cons
    (⟨rfl⟩ : markingRuleInst.network.AdjHom 2 3)).cons
    (⟨rfl⟩ : markingRuleInst.network.AdjHom 3 5)

private def mrPath1 : ArrowWalk markingRuleInst.network.AdjHom 2 5 :=
  ((ArrowWalk.nil (Q := markingRuleInst.network.AdjHom) 2).cons
    (⟨rfl⟩ : markingRuleInst.network.AdjHom 2 3)).cons
    (⟨rfl⟩ : markingRuleInst.network.AdjHom 3 5)

private lemma mrPath0_arcs : walkArcPairs mrPath0 = [(0, 1), (1, 2), (2, 3), (3, 5)] := by
  simp only [mrPath0, walkArcPairs_cons, walkArcPairs_nil]; rfl

private lemma mrPath1_arcs : walkArcPairs mrPath1 = [(2, 3), (3, 5)] := by
  simp only [mrPath1, walkArcPairs_cons, walkArcPairs_nil]; rfl

private lemma mrPath0_vertices : mrPath0.vertices = [0, 1, 2, 3, 5] := by
  simp only [mrPath0, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; rfl

private lemma mrPath1_vertices : mrPath1.vertices = [2, 3, 5] := by
  simp only [mrPath1, ArrowWalk.vertices_cons, ArrowWalk.vertices_nil]; rfl

private def mrCons : Finset (Consolidation (Fin 6) (Fin 2)) :=
  { ⟨0, 1, {0}⟩, ⟨1, 2, {0}⟩, ⟨2, 3, {0, 1}⟩, ⟨3, 5, {0}⟩, ⟨3, 5, {1}⟩ }

/-- SND solution for `fig:markingrule`: $k_1$ traverses $s \to v_0 \to v_1 \to v_2 \to t$,
$k_2$ traverses $v_1 \to v_2 \to t$, and they are consolidated on $(v_1, v_2)$. -/
def markingRuleSol : SNDSolution markingRuleInst where
  path | 0 => mrPath0 | 1 => mrPath1
  path_isPath k := by
    match k with
    | 0 => change mrPath0.IsPath; rw [ArrowWalk.isPath_def, mrPath0_vertices]; decide
    | 1 => change mrPath1.IsPath; rw [ArrowWalk.isPath_def, mrPath1_vertices]; decide
  consolidations := mrCons
  cons_adj c hc := by
    simp only [mrCons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> rfl
  cons_nonempty c hc := by
    simp only [mrCons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide
  unique_on_path k x y hxy := by
    match k with
    | 0 =>
      change (x, y) ∈ walkArcPairs mrPath0 at hxy; rw [mrPath0_arcs] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact existsUnique_of_filter_card_eq_one mrCons _ (by decide)
    | 1 =>
      change (x, y) ∈ walkArcPairs mrPath1 at hxy; rw [mrPath1_arcs] at hxy
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        exact existsUnique_of_filter_card_eq_one mrCons _ (by decide)
  mem_path_of_cons c hc k hk := by
    simp only [mrCons, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
      match k with
      | 0 => change (_, _) ∈ walkArcPairs mrPath0; rw [mrPath0_arcs]; simp_all
      | 1 => change (_, _) ∈ walkArcPairs mrPath1; rw [mrPath1_arcs]; simp_all

private lemma mr_dispatchVertices_iff (u : Fin 6 × Fin 2) :
    u ∈ markingRuleSol.dispatchVertices ↔
      (u.2 = 0 ∧ u.1 ∈ ({0, 1, 2, 3, 5} : Finset (Fin 6))) ∨
      (u.2 = 1 ∧ u.1 ∈ ({2, 3, 5} : Finset (Fin 6))) := by
  rw [SNDSolution.mem_dispatchVertices_iff]; rcases u with ⟨v, k⟩
  match k with
  | 0 => change v ∈ mrPath0.vertices ↔ _; rw [mrPath0_vertices]; fin_cases v <;> decide
  | 1 => change v ∈ mrPath1.vertices ↔ _; rw [mrPath1_vertices]; fin_cases v <;> decide

private lemma mr_dispatchGraph_adj_iff (u u' : Fin 6 × Fin 2) :
    markingRuleSol.dispatchGraph.Adj u u' ↔
      (u = (0, 0) ∧ u' = (1, 0)) ∨ (u = (1, 0) ∧ u' = (2, 0)) ∨
      (u.1 = 2 ∧ u'.1 = 3) ∨ (u = (3, 0) ∧ u' = (5, 0)) ∨ (u = (3, 1) ∧ u' = (5, 1)) := by
  rw [SNDSolution.dispatchGraph_adj_iff]; change (∃ c ∈ mrCons, _) ↔ _
  simp only [mrCons, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
  rcases u with ⟨v, k⟩; rcases u' with ⟨v', k'⟩
  fin_cases v <;> fin_cases k <;> fin_cases v' <;> fin_cases k' <;> decide

/-- No single-node walk in `markingRuleSol` is too-long. -/
theorem markingRuleSol_noSingleNodeTooLong : markingRuleSol.NoSingleNodeTooLong := by
  rw [SNDSolution.noSingleNodeTooLong_iff]
  rintro ⟨v, k⟩ hu; rw [mr_dispatchVertices_iff] at hu
  match k with
  | 0 => rw [mr_edt0, mr_ldt]; fin_cases v <;> simp_all [mrPotFrom0, mrPotTo5, mrDead]
  | 1 => rw [mr_edt1, mr_ldt]; fin_cases v <;> simp_all [mrPotFrom2, mrPotTo5, mrDead]

/-- Exact time windows and dispatch arcs of `fig:markingrule:dispatchgraph`:
$u_0 = (1, 0)$ has $[1, 4]$, $u_1 = (2, 0)$ has $[1, 4]$, $u_2 = (3, 1)$ has $[2, 3]$,
$u_3 = (3, 0)$ has $[2, 4]$, with arcs $u_0 \to u_1$ ($\tau = 1$), $u_1 \to u_2$ ($\tau = 3$),
and $u_1 \to u_3$ ($\tau = 3$). -/
theorem markingRuleInst_figure_windows :
    (markingRuleInst.edt 0 1 = 1 ∧ markingRuleInst.ldt 0 1 = 4) ∧
    (markingRuleInst.edt 0 2 = 1 ∧ markingRuleInst.ldt 0 2 = 4) ∧
    (markingRuleInst.edt 1 3 = 2 ∧ markingRuleInst.ldt 1 3 = 3) ∧
    (markingRuleInst.edt 0 3 = 2 ∧ markingRuleInst.ldt 0 3 = 4) ∧
    markingRuleSol.dispatchGraph.Adj (1, 0) (2, 0) ∧
    markingRuleSol.dispatchGraph.Adj (2, 0) (3, 1) ∧
    markingRuleSol.dispatchGraph.Adj (2, 0) (3, 0) ∧
    markingRuleInst.travelTime 1 2 = 1 ∧ markingRuleInst.travelTime 2 3 = 3 := by
  refine ⟨⟨by rw [mr_edt0]; rfl, by rw [mr_ldt]; rfl⟩,
    ⟨by rw [mr_edt0]; rfl, by rw [mr_ldt]; rfl⟩,
    ⟨by rw [mr_edt1]; rfl, by rw [mr_ldt]; rfl⟩,
    ⟨by rw [mr_edt0]; rfl, by rw [mr_ldt]; rfl⟩,
    (mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
    (mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
    (mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl, rfl⟩

/-- Dispatch walk $u_1 \to u_2$ in `markingRuleSol`. -/
def mrWalk_u1u2 : ArrowWalk markingRuleSol.dispatchGraph.AdjHom (2, 0) (3, 1) :=
  (ArrowWalk.nil (Q := markingRuleSol.dispatchGraph.AdjHom) (2, 0)).cons
    ⟨(mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

/-- Dispatch walk $u_1 \to u_3$ in `markingRuleSol`. -/
def mrWalk_u1u3 : ArrowWalk markingRuleSol.dispatchGraph.AdjHom (2, 0) (3, 0) :=
  (ArrowWalk.nil (Q := markingRuleSol.dispatchGraph.AdjHom) (2, 0)).cons
    ⟨(mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

/-- Dispatch walk $u_0 \to u_1 \to u_3$ in `markingRuleSol`. -/
def mrWalk_u0u1u3 : ArrowWalk markingRuleSol.dispatchGraph.AdjHom (1, 0) (3, 0) :=
  ((ArrowWalk.nil (Q := markingRuleSol.dispatchGraph.AdjHom) (1, 0)).cons
    ⟨(mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩).cons
    ⟨(mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

/-- Dispatch walk $u_0 \to u_1 \to u_2$ in `markingRuleSol`. -/
def mrWalk_u0u1u2 : ArrowWalk markingRuleSol.dispatchGraph.AdjHom (1, 0) (3, 1) :=
  ((ArrowWalk.nil (Q := markingRuleSol.dispatchGraph.AdjHom) (1, 0)).cons
    ⟨(mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩).cons
    ⟨(mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩

/-- Path classification in `fig:markingrule` (`sections/refinement.tex:543-544`):
$u_1 u_2$ and $u_0 u_1 u_3$ are minimal too-long paths, $u_1 u_3$ arrives at time $4$ and is
feasible (not too-long), and $u_0 u_1 u_2$ is not minimal too-long. -/
theorem markingRuleSol_walks_classification :
    markingRuleSol.IsMinimalTooLong mrWalk_u1u2 ∧
    markingRuleSol.IsMinimalTooLong mrWalk_u0u1u3 ∧
    markingRuleInst.realArrivalTime mrWalk_u1u3 = 4 ∧
    ¬ markingRuleInst.IsTooLong mrWalk_u1u3 ∧
    markingRuleInst.realArrivalTime mrWalk_u0u1u3 = 5 ∧
    ¬ markingRuleSol.IsMinimalTooLong mrWalk_u0u1u2 := by
  have hrt_u1u2 : markingRuleInst.realArrivalTime mrWalk_u1u2 = 4 := by
    simp only [mrWalk_u1u2, SNDInstance.realArrivalTime_cons, SNDInstance.realArrivalTime_nil,
      mr_edt0]; rfl
  have hrt_u1u3 : markingRuleInst.realArrivalTime mrWalk_u1u3 = 4 := by
    simp only [mrWalk_u1u3, SNDInstance.realArrivalTime_cons, SNDInstance.realArrivalTime_nil,
      mr_edt0]; rfl
  have hrt_u0u1u3 : markingRuleInst.realArrivalTime mrWalk_u0u1u3 = 5 := by
    simp only [mrWalk_u0u1u3, SNDInstance.realArrivalTime_cons, SNDInstance.realArrivalTime_nil,
      mr_edt0]; rfl
  have hrt_u0u1u2 : markingRuleInst.realArrivalTime mrWalk_u0u1u2 = 5 := by
    simp only [mrWalk_u0u1u2, SNDInstance.realArrivalTime_cons, SNDInstance.realArrivalTime_nil,
      mr_edt0]; rfl
  have hmin1 : markingRuleSol.IsMinimalTooLong mrWalk_u1u2 := by
    have hdisp : markingRuleSol.IsDispatchWalk mrWalk_u1u2 :=
      (markingRuleSol.isDispatchWalk_iff _).mpr ((mr_dispatchVertices_iff _).mpr (by decide))
    rw [isMinimalTooLong_iff_lateness_slackConsumption hdisp]
    have hlen : mrWalk_u1u2.length = 1 := rfl
    refine ⟨fun i hi => ?_, ?_, fun i hi0 hi => ?_⟩
    · have : i = 0 := by omega
      subst this
      rw [SNDInstance.walkTimedNode_zero, SNDInstance.lateness_apply, mr_edt0, mr_ldt]; decide
    · rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply, hrt_u1u2, mr_ldt]; decide
    · have : i = 1 := by omega
      subst this
      rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply, hrt_u1u2, mr_ldt,
        SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply,
        walkVertex_eq_of_eq _ hi le_rfl hlen.symm, walkVertex_length,
        markingRuleInst.walkRealTime_eq_of_eq _ hi le_rfl hlen.symm,
        SNDInstance.walkRealTime_length, hrt_u1u2, mr_edt1]; decide
  have hmin2 : markingRuleSol.IsMinimalTooLong mrWalk_u0u1u3 := by
    have hdisp : markingRuleSol.IsDispatchWalk mrWalk_u0u1u3 :=
      (markingRuleSol.isDispatchWalk_iff _).mpr ((mr_dispatchVertices_iff _).mpr (by decide))
    rw [isMinimalTooLong_iff_lateness_slackConsumption hdisp]
    have hlen : mrWalk_u0u1u3.length = 2 := rfl
    have hv1 : walkVertex mrWalk_u0u1u3 1 (by simp [hlen]) = (2, 0) := (walk2_walkVertex _ _).2.1
    have hrt1 : markingRuleInst.walkRealTime mrWalk_u0u1u3 1 (by simp [hlen]) = 2 := by
      have hs := markingRuleInst.walkRealTime_succ mrWalk_u0u1u3 0 (by simp [hlen])
      simp only [Nat.zero_add] at hs
      rw [SNDInstance.walkRealTime_zero, walkVertex_zero] at hs; rw [hs, mr_edt0, hv1]; rfl
    refine ⟨fun i hi => ?_, ?_, fun i hi0 hi => ?_⟩
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · rw [SNDInstance.walkTimedNode_zero, SNDInstance.lateness_apply, mr_edt0, mr_ldt]; decide
      · rw [SNDInstance.walkTimedNode_def, SNDInstance.lateness_apply, hv1, hrt1, mr_ldt]; decide
    · rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply, hrt_u0u1u3, mr_ldt]; decide
    · rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply, hrt_u0u1u3, mr_ldt]
      rcases (by omega : i = 1 ∨ i = 2) with rfl | rfl
      · rw [SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply, hv1, hrt1, mr_edt0]
        decide
      · rw [SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply,
          walkVertex_eq_of_eq _ hi le_rfl hlen.symm, walkVertex_length,
          markingRuleInst.walkRealTime_eq_of_eq _ hi le_rfl hlen.symm,
          SNDInstance.walkRealTime_length, hrt_u0u1u3, mr_edt0]; decide
  have hnot_u1u3 : ¬ markingRuleInst.IsTooLong mrWalk_u1u3 := by
    rw [SNDInstance.isTooLong_iff, hrt_u1u3, mr_ldt]; decide
  have hnot_u0u1u2 : ¬ markingRuleSol.IsMinimalTooLong mrWalk_u0u1u2 := by
    intro hmin
    have hlen : mrWalk_u0u1u2.length = 2 := rfl
    have hv1 : walkVertex mrWalk_u0u1u2 1 (by simp [hlen]) = (2, 0) := (walk2_walkVertex _ _).2.1
    have hrt1 : markingRuleInst.walkRealTime mrWalk_u0u1u2 1 (by simp [hlen]) = 2 := by
      have hs := markingRuleInst.walkRealTime_succ mrWalk_u0u1u2 0 (by simp [hlen])
      simp only [Nat.zero_add] at hs
      rw [SNDInstance.walkRealTime_zero, walkVertex_zero] at hs; rw [hs, mr_edt0, hv1]; rfl
    have hsl := lateness_le_slackConsumption_of_isMinimalTooLong hmin 1 Nat.one_pos (by simp [hlen])
    rw [SNDInstance.walkTimedNode_length, SNDInstance.lateness_apply, hrt_u0u1u2, mr_ldt,
      SNDInstance.walkTimedNode_def, SNDInstance.slackConsumption_apply, hv1, hrt1, mr_edt0] at hsl
    simp [mrDead, mrPotTo5, mrPotFrom0] at hsl
  exact ⟨hmin1, hmin2, hrt_u1u3, hnot_u1u3, hrt_u0u1u3, hnot_u0u1u2⟩

private lemma mr_candVertices_21_eq_zero {t : ℕ}
    (h : ((2, 1), t) ∈ candVertices markingRuleSol) : t = 0 := by
  have h' := (mem_candVertices_iff _ _).mp h
  cases h' with
  | base _ _ => rw [mr_edt1]; rfl
  | step _ _ hadj _ => rw [mr_dispatchGraph_adj_iff] at hadj; simp at hadj

private lemma mr_base {u : Fin 6 × Fin 2} {t : ℕ}
    (hu : u ∈ markingRuleSol.dispatchVertices) (ht : markingRuleInst.edt u.2 u.1 = t) :
    (u, t) ∈ candStarts markingRuleSol := ht ▸ base_mem_candStarts hu

private lemma mr_base_u0 : ((1, 0), 1) ∈ candStarts markingRuleSol :=
  mr_base ((mr_dispatchVertices_iff _).mpr (by decide)) (by rw [mr_edt0]; rfl)

private lemma mr_base_u1 : ((2, 0), 1) ∈ candStarts markingRuleSol :=
  mr_base ((mr_dispatchVertices_iff _).mpr (by decide)) (by rw [mr_edt0]; rfl)

private lemma mr_base_u2 : ((3, 1), 2) ∈ candStarts markingRuleSol :=
  mr_base ((mr_dispatchVertices_iff _).mpr (by decide)) (by rw [mr_edt1]; rfl)

private lemma mr_base_u3 : ((3, 0), 2) ∈ candStarts markingRuleSol :=
  mr_base ((mr_dispatchVertices_iff _).mpr (by decide)) (by rw [mr_edt0]; rfl)

private lemma mr_adj_u0t1_u1t2 : (candGraph markingRuleSol).Adj ((1, 0), 1) ((2, 0), 2) :=
  (candGraph_adj_iff _ _ _).mpr ⟨candStarts_subset_candVertices _ mr_base_u0,
    by rw [SNDInstance.lateness_apply, mr_ldt]; decide,
    (mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl,
    by rw [SNDInstance.slackConsumption_apply, mr_edt0]; decide⟩

private lemma mr_mem_u1t2 : ((2, 0), 2) ∈ candVertices markingRuleSol :=
  (candGraph_adj_spec mr_adj_u0t1_u1t2).2.1

private lemma mr_adj_u1t1_u2t4 : (candGraph markingRuleSol).Adj ((2, 0), 1) ((3, 1), 4) :=
  (candGraph_adj_iff _ _ _).mpr ⟨candStarts_subset_candVertices _ mr_base_u1,
    by rw [SNDInstance.lateness_apply, mr_ldt]; decide,
    (mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl,
    by rw [SNDInstance.slackConsumption_apply, mr_edt1]; decide⟩

private lemma mr_adj_u1t2_u2t5 : (candGraph markingRuleSol).Adj ((2, 0), 2) ((3, 1), 5) :=
  (candGraph_adj_iff _ _ _).mpr ⟨mr_mem_u1t2,
    by rw [SNDInstance.lateness_apply, mr_ldt]; decide,
    (mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl,
    by rw [SNDInstance.slackConsumption_apply, mr_edt1]; decide⟩

private lemma mr_adj_u1t2_u3t5 : (candGraph markingRuleSol).Adj ((2, 0), 2) ((3, 0), 5) :=
  (candGraph_adj_iff _ _ _).mpr ⟨mr_mem_u1t2,
    by rw [SNDInstance.lateness_apply, mr_ldt]; decide,
    (mr_dispatchGraph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), rfl,
    by rw [SNDInstance.slackConsumption_apply, mr_edt0]; decide⟩

private lemma mr_bound_u2t4 : ((3, 1), 4) ∈ candBoundaries markingRuleSol :=
  (mem_candBoundaries_iff _ _).mpr
    ⟨(candGraph_adj_spec mr_adj_u1t1_u2t4).2.1, by rw [SNDInstance.lateness_apply, mr_ldt]; decide⟩

private lemma mr_bound_u2t5 : ((3, 1), 5) ∈ candBoundaries markingRuleSol :=
  (mem_candBoundaries_iff _ _).mpr
    ⟨(candGraph_adj_spec mr_adj_u1t2_u2t5).2.1, by rw [SNDInstance.lateness_apply, mr_ldt]; decide⟩

private lemma mr_bound_u3t5 : ((3, 0), 5) ∈ candBoundaries markingRuleSol :=
  (mem_candBoundaries_iff _ _).mpr
    ⟨(candGraph_adj_spec mr_adj_u1t2_u3t5).2.1, by rw [SNDInstance.lateness_apply, mr_ldt]; decide⟩

private lemma mr_in_u1t2 (w' : (Fin 6 × Fin 2) × ℕ) :
    w' ∈ (candGraph markingRuleSol).inNeighborSet ((2, 0), 2) ↔ w' = ((1, 0), 1) := by
  rw [Digraph.inNeighborSet_def]
  refine ⟨fun hadj => ?_, fun h => h ▸ mr_adj_u0t1_u1t2⟩
  obtain ⟨-, -, -, hda, htime, -, -⟩ := candGraph_adj_spec hadj
  rw [mr_dispatchGraph_adj_iff] at hda; rcases w' with ⟨u', t'⟩
  have hu' : u' = (1, 0) := by
    rcases hda with ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact h | simp at h
  subst hu'
  have ht : t' = 1 := by change (2 : ℕ) = t' + 1 at htime; omega
  subst ht; rfl

private lemma mr_in_layer3 {k : Fin 2} {t : ℕ} (ht : 3 < t)
    (hwit : (candGraph markingRuleSol).Adj ((2, 0), t - 3) ((3, k), t))
    (w' : (Fin 6 × Fin 2) × ℕ) :
    w' ∈ (candGraph markingRuleSol).inNeighborSet ((3, k), t) ↔ w' = ((2, 0), t - 3) := by
  rw [Digraph.inNeighborSet_def]
  refine ⟨fun hadj => ?_, fun h => h ▸ hwit⟩
  obtain ⟨hw', -, -, hda, htime, -, -⟩ := candGraph_adj_spec hadj
  rw [mr_dispatchGraph_adj_iff] at hda; rcases w' with ⟨⟨v', k'⟩, t'⟩
  have hv' : v' = 2 := by
    rcases hda with ⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> first | exact h | simp at h
  subst hv'
  have ht' : t' = t - 3 := by change t = t' + 3 at htime; omega
  subst ht'
  match k' with
  | 0 => rfl
  | 1 => exact absurd (mr_candVertices_21_eq_zero hw') (by omega)

private lemma mr_out_u1t2 (w' : (Fin 6 × Fin 2) × ℕ) :
    w' ∈ (candGraph markingRuleSol).outNeighborSet ((2, 0), 2) ↔
      w' = ((3, 0), 5) ∨ w' = ((3, 1), 5) := by
  rw [Digraph.outNeighborSet_def]
  refine ⟨fun hadj => ?_, by rintro (rfl | rfl); exacts [mr_adj_u1t2_u3t5, mr_adj_u1t2_u2t5]⟩
  obtain ⟨-, -, -, hda, htime, -, -⟩ := candGraph_adj_spec hadj
  rw [mr_dispatchGraph_adj_iff] at hda; rcases w' with ⟨⟨v', k'⟩, t'⟩
  have hv' : v' = 3 := by
    rcases hda with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> first | exact h | simp at h
  subst hv'
  have ht : t' = 5 := by change t' = 2 + 3 at htime; omega
  subst ht
  match k' with | 0 => exact Or.inl rfl | 1 => exact Or.inr rfl

private lemma mr_not_start {w : (Fin 6 × Fin 2) × ℕ}
    (h : markingRuleInst.edt w.1.2 w.1.1 < w.2) : w ∉ candStarts markingRuleSol := fun hs => by
  have h0 := ((mem_candStarts_iff _ _).mp hs).2
  rw [SNDInstance.slackConsumption_apply] at h0; omega

private lemma mr_cap_singleton {w p : (Fin 6 × Fin 2) × ℕ}
    (hw : w ∈ candVertices markingRuleSol)
    (hns : w ∉ candStarts markingRuleSol)
    (hin : ∀ w', w' ∈ (candGraph markingRuleSol).inNeighborSet w ↔ w' = p) :
    candCap markingRuleSol w =
      min ((markingRuleInst.slackConsumption w).toNat : ℕ∞) (candCap markingRuleSol p) := by
  rw [candCap_of_not_mem_candStarts hw hns]
  have hsup : (⨆ (w' : (Fin 6 × Fin 2) × ℕ)
      (_ : w' ∈ (candGraph markingRuleSol).inNeighborSet w),
      candCap markingRuleSol w') = candCap markingRuleSol p :=
    le_antisymm (iSup₂_le fun w' hw' => by rw [(hin w').mp hw'])
      (le_iSup₂_of_le p ((hin p).mpr rfl) le_rfl)
  rw [hsup]

private lemma mr_cap_u1t2 : candCap markingRuleSol ((2, 0), 2) = 1 := by
  rw [mr_cap_singleton mr_mem_u1t2 (mr_not_start (by rw [mr_edt0]; decide)) mr_in_u1t2,
    candCap_of_mem_candStarts mr_base_u0, min_top_right, SNDInstance.slackConsumption_apply,
    mr_edt0]; rfl

private lemma mr_cap_u2t4 : candCap markingRuleSol ((3, 1), 4) = 2 := by
  rw [mr_cap_singleton (candBoundaries_subset_candVertices _ mr_bound_u2t4)
      (mr_not_start (by rw [mr_edt1]; decide)) (mr_in_layer3 (t := 4) (by decide) mr_adj_u1t1_u2t4),
    candCap_of_mem_candStarts mr_base_u1, min_top_right, SNDInstance.slackConsumption_apply,
    mr_edt1]; rfl

private lemma mr_cap_u2t5 : candCap markingRuleSol ((3, 1), 5) = 1 := by
  rw [mr_cap_singleton (candBoundaries_subset_candVertices _ mr_bound_u2t5)
      (mr_not_start (by rw [mr_edt1]; decide)) (mr_in_layer3 (t := 5) (by decide) mr_adj_u1t2_u2t5),
    mr_cap_u1t2, SNDInstance.slackConsumption_apply, mr_edt1]; decide

private lemma mr_cap_u3t5 : candCap markingRuleSol ((3, 0), 5) = 1 := by
  rw [mr_cap_singleton (candBoundaries_subset_candVertices _ mr_bound_u3t5)
      (mr_not_start (by rw [mr_edt0]; decide)) (mr_in_layer3 (t := 5) (by decide) mr_adj_u1t2_u3t5),
    mr_cap_u1t2, SNDInstance.slackConsumption_apply, mr_edt0]; decide

private lemma mr_req_u2t4 : candReq markingRuleSol ((3, 1), 4) = 1 := by
  rw [candReq_of_mem_candBoundaries markingRuleSol_noSingleNodeTooLong mr_bound_u2t4,
    SNDInstance.lateness_apply, mr_ldt]; rfl

private lemma mr_req_u2t5 : candReq markingRuleSol ((3, 1), 5) = 2 := by
  rw [candReq_of_mem_candBoundaries markingRuleSol_noSingleNodeTooLong mr_bound_u2t5,
    SNDInstance.lateness_apply, mr_ldt]; rfl

private lemma mr_req_u3t5 : candReq markingRuleSol ((3, 0), 5) = 1 := by
  rw [candReq_of_mem_candBoundaries markingRuleSol_noSingleNodeTooLong mr_bound_u3t5,
    SNDInstance.lateness_apply, mr_ldt]; rfl

private lemma mr_req_u1t2 : candReq markingRuleSol ((2, 0), 2) = 1 := by
  have hnb : ((2, 0), 2) ∉ candBoundaries markingRuleSol := fun h => by
    have hl := ((mem_candBoundaries_iff _ _).mp h).2
    rw [SNDInstance.lateness_apply, mr_ldt] at hl; simp [mrDead, mrPotTo5] at hl
  rw [candReq_of_not_mem_candBoundaries mr_mem_u1t2 hnb]
  have hsc : ((markingRuleInst.slackConsumption ((2, 0), 2)).toNat : ℕ∞) = 1 := by
    rw [SNDInstance.slackConsumption_apply, mr_edt0]; rfl
  rw [hsc]
  refine le_antisymm ?_ (le_iInf fun w' => le_iInf fun hw' => le_iInf fun hle => ?_)
  · exact iInf_le_of_le ((3, 0), 5) (iInf_le_of_le ((mr_out_u1t2 _).mpr (Or.inl rfl))
      (iInf_le_of_le (by rw [mr_req_u3t5]) (by rw [mr_req_u3t5])))
  · rcases (mr_out_u1t2 w').mp hw' with rfl | rfl
    · rw [mr_req_u3t5]
    · rw [mr_req_u2t5] at hle ⊢; exact absurd hle (by decide)

/-- Exact $[\mathrm{req}(w), \mathrm{cap}(w)]$ labels at all 8 timed nodes of
`fig:markingrule:candidategraph` (`sections/refinement.tex:571-578`). -/
theorem markingRuleSol_figure_req_cap_labels :
    (candReq markingRuleSol ((1, 0), 1) = ⊤ ∧ candCap markingRuleSol ((1, 0), 1) = ⊤) ∧
    (candReq markingRuleSol ((2, 0), 2) = 1 ∧ candCap markingRuleSol ((2, 0), 2) = 1) ∧
    (candReq markingRuleSol ((3, 1), 5) = 2 ∧ candCap markingRuleSol ((3, 1), 5) = 1) ∧
    (candReq markingRuleSol ((3, 0), 5) = 1 ∧ candCap markingRuleSol ((3, 0), 5) = 1) ∧
    (candReq markingRuleSol ((2, 0), 1) = ⊤ ∧ candCap markingRuleSol ((2, 0), 1) = ⊤) ∧
    (candReq markingRuleSol ((3, 1), 4) = 1 ∧ candCap markingRuleSol ((3, 1), 4) = 2) ∧
    (candReq markingRuleSol ((3, 1), 2) = ⊤ ∧ candCap markingRuleSol ((3, 1), 2) = ⊤) ∧
    (candReq markingRuleSol ((3, 0), 2) = ⊤ ∧ candCap markingRuleSol ((3, 0), 2) = ⊤) :=
  ⟨⟨candReq_of_mem_candStarts mr_base_u0, candCap_of_mem_candStarts mr_base_u0⟩,
   ⟨mr_req_u1t2, mr_cap_u1t2⟩, ⟨mr_req_u2t5, mr_cap_u2t5⟩, ⟨mr_req_u3t5, mr_cap_u3t5⟩,
   ⟨candReq_of_mem_candStarts mr_base_u1, candCap_of_mem_candStarts mr_base_u1⟩,
   ⟨mr_req_u2t4, mr_cap_u2t4⟩,
   ⟨candReq_of_mem_candStarts mr_base_u2, candCap_of_mem_candStarts mr_base_u2⟩,
   ⟨candReq_of_mem_candStarts mr_base_u3, candCap_of_mem_candStarts mr_base_u3⟩⟩

/-- Exact marking-rule verdicts on the 4 candidate arcs of `fig:markingrule:candidategraph`
(`sections/refinement.tex:581-584`): $(u_0, 1) \to (u_1, 2)$, $(u_1, 1) \to (u_2, 4)$, and
$(u_1, 2) \to (u_3, 5)$ are kept ($\checkmark$), while $(u_1, 2) \to (u_2, 5)$ is rejected
($\times$) because $\mathrm{req}(u_2, 5) = 2 > 1 = \mathrm{cap}(u_1, 2)$. -/
theorem markingRuleSol_figure_arc_verdicts :
    (teGraph markingRuleSol).Adj ((1, 0), 1) ((2, 0), 2) ∧
    (teGraph markingRuleSol).Adj ((2, 0), 1) ((3, 1), 4) ∧
    (teGraph markingRuleSol).Adj ((2, 0), 2) ((3, 0), 5) ∧
    ¬ (teGraph markingRuleSol).Adj ((2, 0), 2) ((3, 1), 5) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [teGraph_adj_iff_marking_rule mr_adj_u0t1_u1t2, mr_req_u1t2,
      candCap_of_mem_candStarts mr_base_u0]; exact ⟨by decide, le_top⟩
  · rw [teGraph_adj_iff_marking_rule mr_adj_u1t1_u2t4, mr_req_u2t4,
      candCap_of_mem_candStarts mr_base_u1]; exact ⟨by decide, le_top⟩
  · rw [teGraph_adj_iff_marking_rule mr_adj_u1t2_u3t5, mr_req_u3t5, mr_cap_u1t2]
    exact ⟨by decide, le_rfl⟩
  · rw [teGraph_adj_iff_marking_rule mr_adj_u1t2_u2t5, mr_req_u2t5, mr_cap_u1t2]
    rintro ⟨_, hle⟩; exact absurd hle (by decide)

private lemma mr_candReq_sink_eq_top {k : Fin 2} {t : ℕ}
    (ht : (t : ℤ) ≤ markingRuleInst.ldt k 5) :
    candReq markingRuleSol ((5, k), t) = ⊤ := by
  rw [candReq_def]
  refine le_antisymm le_top (le_iInf₂ fun l hl => ?_)
  rw [isLExtendable_iff] at hl; rcases hl with ⟨wₙ, P, hwₙ, _, _⟩
  cases P with
  | nil =>
    have hl := ((mem_candBoundaries_iff _ _).mp hwₙ).2
    rw [SNDInstance.lateness_apply] at hl; dsimp only at hl; omega
  | cons Q e =>
    have he0 := walkVertex_adj (ArrowWalk.cons Q e) 0 (Nat.succ_pos _)
    rw [walkVertex_zero] at he0
    have hda := (candGraph_adj_spec he0).2.2.2.1
    rw [mr_dispatchGraph_adj_iff] at hda
    rcases hda with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h

/-- Isolation of $(u_2, 5)$, $(u_3, 2)$, and $(u_2, 2)$ in $D_\mathcal{W}$
(`sections/refinement.tex:546`): each lies in $V(D_\mathcal{W}^\uparrow)$ but has no incoming or
outgoing arcs in $D_\mathcal{W}$ and is therefore excluded from $V(D_\mathcal{W})$ (and removed
by Algorithm 2). -/
theorem markingRuleSol_isolated_nodes :
    ∀ w ∈ ({((3, 1), 5), ((3, 0), 2), ((3, 1), 2)} : Finset ((Fin 6 × Fin 2) × ℕ)),
      w ∈ candVertices markingRuleSol ∧
      (teGraph markingRuleSol).inNeighborSet w = ∅ ∧
      (teGraph markingRuleSol).outNeighborSet w = ∅ ∧
      w ∉ teVertices markingRuleSol := by
  intro w hw
  have hno_in_start : ∀ w₀ ∈ candStarts markingRuleSol,
      (teGraph markingRuleSol).inNeighborSet w₀ = ∅ := fun w₀ hs =>
    Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
      have hemp := (inNeighborSet_candGraph_eq_empty_iff
        (candStarts_subset_candVertices _ hs)).mpr hs
      have hm : x ∈ (candGraph markingRuleSol).inNeighborSet w₀ := by
        rw [Digraph.inNeighborSet_def] at hx ⊢
        exact teGraph_le_candGraph markingRuleSol x w₀ hx
      rw [hemp] at hm; exact hm
  have hnot_vert : ∀ w₀, (teGraph markingRuleSol).inNeighborSet w₀ = ∅ →
      (teGraph markingRuleSol).outNeighborSet w₀ = ∅ → w₀ ∉ teVertices markingRuleSol := by
    intro w₀ hin hout hmem
    rcases (mem_teVertices_iff markingRuleSol w₀).mp hmem with ⟨p, hpmin, i, hi, rfl⟩
    by_cases h0 : i < p.walk.length
    · have hm : markingRuleInst.walkTimedNode p.walk (i + 1) h0 ∈
          (teGraph markingRuleSol).outNeighborSet (markingRuleInst.walkTimedNode p.walk i hi) := by
        rw [Digraph.outNeighborSet_def]
        exact (teGraph_adj_iff markingRuleSol _ _).mpr ⟨p, hpmin, i, h0, rfl, rfl⟩
      rw [hout] at hm; exact hm
    · have hpos : 0 < p.walk.length := p.length_pos
      have hm : markingRuleInst.walkTimedNode p.walk (i - 1) (by omega) ∈
          (teGraph markingRuleSol).inNeighborSet (markingRuleInst.walkTimedNode p.walk i hi) := by
        rw [Digraph.inNeighborSet_def]
        exact (teGraph_adj_iff markingRuleSol _ _).mpr
          ⟨p, hpmin, i - 1, by omega, rfl, by
            have h1 : i = i - 1 + 1 := by omega
            simp only [SNDInstance.walkTimedNode_def]
            exact Prod.ext (walkVertex_eq_of_eq _ hi (by omega) h1)
              (markingRuleInst.walkRealTime_eq_of_eq _ hi (by omega) h1)⟩
      rw [hin] at hm; exact hm
  have hout_layer3_start : ∀ k : Fin 2,
      (teGraph markingRuleSol).outNeighborSet ((3, k), 2) = ∅ := fun k =>
    Set.eq_empty_iff_forall_notMem.mpr fun y hy => by
      rw [Digraph.outNeighborSet_def] at hy
      have hc := teGraph_le_candGraph markingRuleSol ((3, k), 2) y hy
      obtain ⟨-, -, -, hda, htime, -, -⟩ := candGraph_adj_spec hc
      rw [mr_dispatchGraph_adj_iff] at hda
      have hy_eq : y = ((5, k), 3) := by
        rcases y with ⟨uy, ty⟩
        have huy : uy = (5, k) := by
          match k with
          | 0 =>
            rcases hda with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ <;>
              first | exact h | simp at h
          | 1 =>
            rcases hda with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩ <;>
              first | exact h | simp at h
        subst huy
        have hty : ty = 3 := by change ty = 2 + 1 at htime; omega
        subst hty; rfl
      subst hy_eq
      have hmr := (teGraph_adj_iff_marking_rule hc).mp hy
      have htop : candReq markingRuleSol ((5, k), 3) = ⊤ :=
        mr_candReq_sink_eq_top (by rw [mr_ldt]; match k with | 0 => decide | 1 => decide)
      rw [htop] at hmr; exact lt_irrefl _ hmr.1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · have hin : (teGraph markingRuleSol).inNeighborSet ((3, 1), 5) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx => by
        rw [Digraph.inNeighborSet_def] at hx
        have hc := teGraph_le_candGraph markingRuleSol x ((3, 1), 5) hx
        have hx_eq : x = ((2, 0), 2) := (mr_in_layer3 (t := 5) (by decide) mr_adj_u1t2_u2t5 x).mp
          (by rw [Digraph.inNeighborSet_def]; exact hc)
        subst hx_eq; exact markingRuleSol_figure_arc_verdicts.2.2.2 hx
    have hout : (teGraph markingRuleSol).outNeighborSet ((3, 1), 5) = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy => by
        rw [Digraph.outNeighborSet_def] at hy
        have hemp := outNeighborSet_candGraph_eq_empty_of_mem_candBoundaries mr_bound_u2t5
        have hm : y ∈ (candGraph markingRuleSol).outNeighborSet ((3, 1), 5) := by
          rw [Digraph.outNeighborSet_def]
          exact teGraph_le_candGraph markingRuleSol ((3, 1), 5) y hy
        rw [hemp] at hm; exact hm
    exact ⟨candBoundaries_subset_candVertices _ mr_bound_u2t5, hin, hout, hnot_vert _ hin hout⟩
  · have hin := hno_in_start _ mr_base_u3
    exact ⟨candStarts_subset_candVertices _ mr_base_u3, hin, hout_layer3_start 0,
      hnot_vert _ hin (hout_layer3_start 0)⟩
  · have hin := hno_in_start _ mr_base_u2
    exact ⟨candStarts_subset_candVertices _ mr_base_u2, hin, hout_layer3_start 1,
      hnot_vert _ hin (hout_layer3_start 1)⟩

end MarkingRuleExample

end Papers.arxiv_2609_39269
