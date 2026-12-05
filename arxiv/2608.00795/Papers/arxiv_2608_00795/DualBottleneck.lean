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

public import Papers.arxiv_2608_00795.BottleneckHybrid
public import Papers.arxiv_2608_00795.DualBottleneckLift

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Appendix B: Dual Bottleneck Steiner Value via Full Topologies (Lemmas 24–25, Theorem 26)

This module formalizes Appendix B of Woo and Shin (*Exact Algorithms for Minimum Steiner Point
Trees with Bounded Edge Length*, `arXiv:2608.00795`):

* **Fixed-topology dual program (`dualFixedFeasible`, `dualFixedVal`, `eqdualfixedtopology`,
  `main.tex:871–891`)**: defines `ρ_{H, j} ∈ WithTop ℝ` (`+∞` when infeasible) with budget
  `1ᵀ q ≤ n + j - 1`, `x_s ∈ B(P)`, `0 ≤ t ≤ Δ_B`, and `‖X_u(x) - X_v(x)‖_p ≤ t q_e`.
* **Lemma 24 (`lemdualfullequivalence`, `main.tex:893–909`)**: `β_j(P) = min_{H ∈ ℱ_n} ρ_{H, j}`
  for all `n ≥ 3` and `j ≥ 0`.
* **Stars-and-bars enumeration (`natSumLeFinset`, `card_natSumLeFinset`, `main.tex:921–924`)**:
  exact count `Nat.choose (j + 3 * n - 4) (2 * n - 3)` of integer count vectors `q ∈ ℕ^{2n-3}`
  satisfying `1ᵀ q ≤ n + j - 1`.
* **Compact dual semialgebraic lift (`dualFixedLift`, `dualFixedLift_spec`)** and
  **Lemma 25 (`lemdualfixedcomputation`, `main.tex:911–926`)**: computes `ρ_{H, j}` and a
  minimizing witness `(q, x)` (when finite) in `n^{O(n)} * Nat.choose (j + 3 * n - 4) (2 * n - 3)`.
* **Theorem 26 (`thmdualebstdirect`, `main.tex:928–947`)**: exact closed forms for `n = 1` (`0`)
  and `n = 2` (`‖p₀ - p₁‖_p / (j + 1)`), and deterministic `(n + j)^{O(n)}` full-topology
  algorithm returning `β_j(P)` together with a witness `(H, x, q)` expanding to at most `j`
  Steiner points (`≤ n + j` vertices) attaining `β_j(P)`.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

open Cslib (FreeM)
open scoped Nat

/-! ## Fixed-Topology Dual Bottleneck Program (`eqdualfixedtopology`) and Lemma 24 -/

/-- Feasibility of `(q, x, t)` for the fixed-topology dual bottleneck program
(`eqdualfixedtopology`, `main.tex:879–891`). -/
def dualFixedFeasible {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n) (j : ℕ)
    (q : H.edgeFinset → ℕ) (x : Fin (n - 2) → (Fin 2 → ℝ)) (t : ℝ) : Prop :=
  (∑ e : H.edgeFinset, q e) ≤ n + j - 1 ∧
  (∀ s : Fin (n - 2), x s ∈ P.boundingBox) ∧
  0 ≤ t ∧ t ≤ P.boundingBoxDiam ∧
  ∀ e : H.edgeFinset, FullSteinerTopology.edgeLength P x e.val ≤ t * (q e : ℝ)

/-- Optimal value `ρ_{H, j} ∈ WithTop ℝ` of the fixed-topology dual bottleneck program
(`eqdualfixedtopology`, `main.tex:878–891`), taking value `⊤` (`+∞`) when infeasible. -/
noncomputable def dualFixedVal {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (j : ℕ) : WithTop ℝ := by
  classical
  exact if ∃ q x t, dualFixedFeasible P H j q x t then
    ((sInf {t : ℝ | ∃ q x, dualFixedFeasible P H j q x t} : ℝ) : WithTop ℝ)
  else ⊤

/-- Any feasible `(q, x, t)` gives `dualFixedVal P H j ≤ (t : WithTop ℝ)`. -/
theorem dualFixedVal_le {n : ℕ} {P : TerminalInstance n} {H : FullSteinerTopology n} {j : ℕ}
    {q : H.edgeFinset → ℕ} {x : Fin (n - 2) → (Fin 2 → ℝ)} {t : ℝ}
    (hfeas : dualFixedFeasible P H j q x t) :
    dualFixedVal P H j ≤ (t : WithTop ℝ) := by
  classical
  unfold dualFixedVal
  have hex : ∃ q x t, dualFixedFeasible P H j q x t := ⟨q, x, t, hfeas⟩
  simp only [hex, ↓reduceIte]
  norm_cast
  refine csInf_le ⟨0, ?_⟩ ⟨q, x, hfeas⟩
  rintro t' ⟨_, _, ht'⟩
  exact ht'.2.2.1

/-- Lower bound on `dualFixedVal P H j` from a uniform lower bound on feasible `t`. -/
theorem le_dualFixedVal {n : ℕ} {P : TerminalInstance n} {H : FullSteinerTopology n} {j : ℕ}
    {b : ℝ} (hbd : ∀ q x t, dualFixedFeasible P H j q x t → b ≤ t) :
    (b : WithTop ℝ) ≤ dualFixedVal P H j := by
  classical
  unfold dualFixedVal
  split_ifs with hex
  · norm_cast
    rcases hex with ⟨q, x, t, ht⟩
    refine le_csInf ⟨t, q, x, ht⟩ ?_
    rintro t' ⟨q', x', ht'⟩
    exact hbd q' x' t' ht'
  · exact le_top

/-- **Lemma 24 (`lemdualfullequivalence`, `main.tex:893–909`)**: For `n ≥ 3` and budget `j ≥ 0`,
`β_j(P) = min_{H ∈ ℱ_n} ρ_{H, j}`, and the minimum is attained by a feasible `(H, q, x, β_j(P))`. -/
theorem lemdualfullequivalence {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n) (j : ℕ) :
    (∀ (H : FullSteinerTopology n) (q : H.edgeFinset → ℕ) (x : Fin (n - 2) → (Fin 2 → ℝ))
        (t : ℝ), dualFixedFeasible P H j q x t → bottleneckValue P j ≤ t) ∧
    (∃ (H : FullSteinerTopology n) (q : H.edgeFinset → ℕ) (x : Fin (n - 2) → (Fin 2 → ℝ)),
      dualFixedFeasible P H j q x (bottleneckValue P j) ∧
      dualFixedVal P H j = (bottleneckValue P j : WithTop ℝ)) ∧
    (∀ H : FullSteinerTopology n, (bottleneckValue P j : WithTop ℝ) ≤ dualFixedVal P H j) := by
  have hle_all : ∀ (H : FullSteinerTopology n) (q : H.edgeFinset → ℕ)
      (x : Fin (n - 2) → (Fin 2 → ℝ)) (t : ℝ),
      dualFixedFeasible P H j q x t → bottleneckValue P j ≤ t := by
    intro H q x t hfeas
    classical
    let qExt : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ :=
      fun e ↦ if he : e ∈ H.edgeFinset then q ⟨e, he⟩ else 0
    have hbd : ∀ e ∈ H.edgeFinset, FullSteinerTopology.edgeLength P x e ≤ (qExt e : ℝ) * t := by
      intro e he
      simp only [qExt, he, ↓reduceDIte]
      linarith [hfeas.2.2.2.2 ⟨e, he⟩]
    obtain ⟨_, T, hT_bot⟩ := expand_full_rep (by omega) hfeas.2.2.1 H x qExt hbd
    have hsum_eq : ∑ e ∈ H.edgeFinset, qExt e = ∑ e : H.edgeFinset, q e := by
      rw [← Finset.sum_attach H.edgeFinset]
      refine Finset.sum_congr rfl fun e _ ↦ by simp only [qExt, e.2, ↓reduceDIte]
    have hk_le : (∑ e ∈ H.edgeFinset, qExt e) + 1 - n ≤ j := by
      have := hfeas.1; omega
    exact (bottleneckValue_le hk_le T).trans hT_bot
  have hle_val : ∀ H : FullSteinerTopology n,
      (bottleneckValue P j : WithTop ℝ) ≤ dualFixedVal P H j := fun H ↦
    le_dualFixedVal (hle_all H)
  -- Converse: build auxiliary `TerminalInstance` with edge bound `R' = β_j(P) > 0` and apply
  -- `optSteinerCount_eq_min_mu` (Lemma 9)!
  have hβ_pos : 0 < bottleneckValue P j := bottleneckValue_pos (by omega) P j
  let P' : TerminalInstance n :=
    { metric := P.metric
      pos := P.pos
      pos_injective := P.pos_injective
      R := bottleneckValue P j
      R_pos := hβ_pos }
  obtain ⟨k, hk_le, Topt, hTopt_bot⟩ := exists_optimal_bottleneck_tree (by omega) P j
  let Topt' : GeometricSteinerTree P' k :=
    { graph := Topt.graph
      isTree := Topt.isTree
      coord := Topt.coord
      coord_terminal := Topt.coord_terminal }
  have hTopt'_feas : Topt'.IsFeasible := (Topt'.isFeasible_iff).mpr fun u v huv ↦ by
    have h1 := Topt.lpNorm_le_bottleneck huv
    rw [hTopt_bot] at h1
    exact h1
  have hopt'_le : optSteinerCount P' ≤ j := (optSteinerCount_le Topt' hTopt'_feas).trans hk_le
  obtain ⟨_, ⟨H, hH_mu⟩, _⟩ := optSteinerCount_eq_min_mu hn P'
  obtain ⟨x, hx_box, hx_obj⟩ := FullSteinerTopology.exists_mu_minimizer P' H
  let q : H.edgeFinset → ℕ := fun e ↦ FullSteinerTopology.edgeSegCount P' x e.val
  let xBox : Fin (n - 2) → (Fin 2 → ℝ) := fun s ↦ P.clampToBox (x s)
  have hfeas_H : dualFixedFeasible P H j q xBox (bottleneckValue P j) := by
    refine ⟨?_, fun s ↦ P.clampToBox_mem_boundingBox (x s), hβ_pos.le,
      bottleneckValue_le_boundingBoxDiam P (by omega) j, fun e ↦ ?_⟩
    · have hsum_obj : ∑ e : H.edgeFinset, q e = FullSteinerTopology.topoObj P' H x := by
        rw [FullSteinerTopology.topoObj_eq, ← Finset.sum_attach H.edgeFinset]
        rfl
      rw [hsum_obj, hx_obj, ← hH_mu]
      omega
    · have hceil := Nat.le_ceil (FullSteinerTopology.edgeLength P' x e.val / P'.R)
      have h1 := (div_le_iff₀ P'.R_pos).mp hceil
      have hlen_le : FullSteinerTopology.edgeLength P xBox e.val ≤
          FullSteinerTopology.edgeLength P' x e.val := by
        induction e.val using Sym2.ind with
        | _ u v =>
          simp only [FullSteinerTopology.edgeLength_mk]
          have hv : ∀ w, FullSteinerTopology.vertexPos P xBox w =
              P.clampToBox (FullSteinerTopology.vertexPos P' x w) := fun w ↦ by
            cases w with
            | inl i =>
              simp only [FullSteinerTopology.vertexPos_inl, P']
              exact (P.clampToBox_pos i).symm
            | inr s =>
              simp only [FullSteinerTopology.vertexPos_inr, xBox]
          rw [hv u, hv v]
          exact P.lpNorm_clampToBox_sub_le _ _
      dsimp only [q]
      rw [FullSteinerTopology.edgeSegCount_eq]
      linarith
  have hval_eq : dualFixedVal P H j = (bottleneckValue P j : WithTop ℝ) :=
    le_antisymm (dualFixedVal_le hfeas_H) (hle_val H)
  exact ⟨hle_all, ⟨H, q, xBox, hfeas_H, hval_eq⟩, hle_val⟩

/-! ## Exact Stars-and-Bars Enumeration (`main.tex:921–924`) -/

/-- Exact `Finset` of all vectors `q : Fin d → ℕ` satisfying `∑ i, q i ≤ Q`. -/
def natSumLeFinset : (d Q : ℕ) → Finset (Fin d → ℕ)
  | 0, _ => {Fin.elim0}
  | d + 1, Q =>
      (Finset.range (Q + 1)).biUnion fun c ↦
        (natSumLeFinset d (Q - c)).image (fun q : Fin d → ℕ ↦ (Fin.cons c q : Fin (d + 1) → ℕ))

/-- Exact membership characterization of `natSumLeFinset d Q`. -/
theorem mem_natSumLeFinset_iff :
    ∀ (d Q : ℕ) (q : Fin d → ℕ), q ∈ natSumLeFinset d Q ↔ (∑ i : Fin d, q i) ≤ Q
  | 0, Q, q => by
    have hq : q = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    simp [natSumLeFinset, hq]
  | d + 1, Q, q => by
    simp only [natSumLeFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Fin.sum_univ_succ]
    constructor
    · rintro ⟨c, hc, q', hq', rfl⟩
      have hsum := (mem_natSumLeFinset_iff d (Q - c) q').mp hq'
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro hle
      refine ⟨q 0, by omega, fun i ↦ q i.succ, ?_, ?_⟩
      · exact (mem_natSumLeFinset_iff d (Q - q 0) _).mpr (by omega)
      · ext i
        refine Fin.cases (by simp) (fun j ↦ by simp) i

private theorem sum_range_add_choose (d : ℕ) :
    ∀ Q : ℕ, (∑ m ∈ Finset.range (Q + 1), Nat.choose (m + d) d) = Nat.choose (Q + d + 1) (d + 1)
  | 0 => by simp
  | Q + 1 => by
    rw [Finset.sum_range_succ, sum_range_add_choose d Q]
    have h1 : Q + 1 + d + 1 = (Q + d + 1) + 1 := by omega
    have h2 : Q + 1 + d = Q + d + 1 := by omega
    rw [h1, h2, add_comm]
    exact (Nat.choose_succ_succ (Q + d + 1) d).symm

/-- Exact stars-and-bars cardinality (`main.tex:923`):
`(natSumLeFinset d Q).card = Nat.choose (Q + d) d`. -/
theorem card_natSumLeFinset :
    ∀ (d Q : ℕ), (natSumLeFinset d Q).card = Nat.choose (Q + d) d
  | 0, Q => by simp [natSumLeFinset]
  | d + 1, Q => by
    simp only [natSumLeFinset]
    rw [Finset.card_biUnion]
    · have hterm : ∀ c ∈ Finset.range (Q + 1),
          ((natSumLeFinset d (Q - c)).image
            (fun q : Fin d → ℕ ↦ (Fin.cons c q : Fin (d + 1) → ℕ))).card =
            Nat.choose (Q - c + d) d := fun c _ ↦ by
        rw [Finset.card_image_of_injective _ (fun q₁ q₂ h ↦ by
          ext i; have := congrFun h i.succ; simpa using this)]
        exact card_natSumLeFinset d (Q - c)
      rw [Finset.sum_congr rfl hterm]
      have hrev : (∑ c ∈ Finset.range (Q + 1), Nat.choose (Q - c + d) d) =
          ∑ m ∈ Finset.range (Q + 1), Nat.choose (m + d) d := by
        refine Finset.sum_bij (fun c _ ↦ Q - c) ?_ ?_ ?_ ?_
        · intro c hc; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hc; omega)
        · intro c₁ hc₁ c₂ hc₂ h
          have h1 := Finset.mem_range.mp hc₁
          have h2 := Finset.mem_range.mp hc₂
          omega
        · intro m hm
          have h1 := Finset.mem_range.mp hm
          exact ⟨Q - m, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rw [hrev, sum_range_add_choose d Q, add_assoc]
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      rcases Finset.mem_image.mp hq₁ with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp hq₂ with ⟨q₂, _, hcons⟩
      have h0 := congrFun hcons 0
      simp only [Fin.cons_zero] at h0
      exact hne h0.symm

/-! ## Lemma 25 (`lemdualfixedcomputation`) and Theorem 26 (`thmdualebstdirect`) -/

/-- Single-`q` dual minimization cost bound (`n^{O(n)}`). -/
def dualSingleCost (n : ℕ) (m : LpMetricParam) (cBPR : ℕ) : ℕ :=
  ((22 * n + 4) * (max 2 (metricPolyDegree m) + 2)) ^ (cBPR * (10 * n + 2) + 1)

private theorem dualFixedLift_isCompact {n : ℕ} (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset)
    (q : Fin H.edgeFinset.card → ℕ) :
    IsCompact (dualFixedLift P H eEdge q).carrier :=
  (dualFixedLift_spec P H eEdge q).1

private noncomputable def pickBetterDual {α : Type*} (t : ℝ) (a : α) :
    Option (ℝ × α) → Option (ℝ × α)
  | none => some (t, a)
  | some (tB, aB) => if t < tB then some (t, a) else some (tB, aB)

private noncomputable def dualFixedStepBest {n : ℕ} (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset)
    (q : Fin H.edgeFinset.card → ℕ)
    (res : Option (ℝ × (Fin 1 → ℝ) × (Fin (2 * (n - 2) + 3 * H.edgeFinset.card) → ℝ)))
    (best : Option (ℝ × (H.edgeFinset → ℕ) × (Fin (n - 2) → (Fin 2 → ℝ)))) :
    Option (ℝ × (H.edgeFinset → ℕ) × (Fin (n - 2) → (Fin 2 → ℝ))) := by
  classical
  let S := dualFixedLift P H eEdge q
  have hS := dualFixedLift_spec P H eEdge q
  exact match res with
    | none => best
    | some (tMin, tvMin, _) =>
      if hmem : tvMin ∈ S.projCarrier then
        have hex : ∃ x : Fin (n - 2) → (Fin 2 → ℝ), (∀ s, x s ∈ P.boundingBox) ∧
            ∀ e : H.edgeFinset,
              FullSteinerTopology.edgeLength P x e.val ≤ tvMin 0 * (q (eEdge.symm e) : ℝ) := by
          rw [hS.2.2.2] at hmem; exact hmem.2.2
        pickBetterDual tMin (q ∘ eEdge.symm, Classical.choose hex) best
      else best

private noncomputable def dualFixedLoop {n : ℕ} (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset) :
    List (Fin H.edgeFinset.card → ℕ) →
      Option (ℝ × (H.edgeFinset → ℕ) × (Fin (n - 2) → (Fin 2 → ℝ))) →
      FreeM CompOp (Option (ℝ × (H.edgeFinset → ℕ) × (Fin (n - 2) → (Fin 2 → ℝ))))
  | [], best => pure best
  | q :: rest, best => do
    let res ← semialgMinProg (dualFixedLift P H eEdge q) (dualFixedLift_isCompact P H eEdge q)
      (MvPolynomial.X 0)
    dualFixedLoop P H eEdge rest (dualFixedStepBest P H eEdge q res best)

private theorem dualFixedLoop_spec {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n)
    (H : FullSteinerTopology n) (eEdge : Fin H.edgeFinset.card ≃ H.edgeFinset)
    (j cBPR cDV : ℕ) :
    ∀ (L : List (Fin H.edgeFinset.card → ℕ))
      (best : Option (ℝ × (H.edgeFinset → ℕ) × (Fin (n - 2) → (Fin 2 → ℝ)))),
      (∀ q ∈ L, (∑ i, q i) ≤ n + j - 1) →
      (∀ t q x, best = some (t, q, x) → dualFixedFeasible P H j q x t) →
      (match (dualFixedLoop P H eEdge L best).eval compInterp with
        | none =>
            best = none ∧
            ∀ q ∈ L, ∀ x t, ¬dualFixedFeasible P H j (q ∘ eEdge.symm) x t
        | some (tStar, qStar, xStar) =>
            dualFixedFeasible P H j qStar xStar tStar ∧
            (∀ tB qB xB, best = some (tB, qB, xB) → tStar ≤ tB) ∧
            (∀ q ∈ L, ∀ x t, dualFixedFeasible P H j (q ∘ eEdge.symm) x t → tStar ≤ t)) ∧
      (dualFixedLoop P H eEdge L best).cost compInterp (compWeight cBPR cDV) ≤
        L.length * dualSingleCost n P.metric cBPR
  | [], best, _, hbest => by
    simp only [dualFixedLoop, FreeM.eval_pure, FreeM.cost_pure, List.length_nil, zero_mul,
      le_refl, and_true]
    cases best with
    | none => exact ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | some triple =>
      rcases triple with ⟨tB, qB, xB⟩
      refine ⟨hbest tB qB xB rfl, fun t' q' x' h ↦ by
        injection h with h1; rcases h1 with ⟨rfl, rfl, rfl⟩; exact le_rfl,
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | q :: rest, best, hL, hbest => by
    classical
    simp only [dualFixedLoop, FreeM.eval_bind, FreeM.cost_bind, List.length_cons]
    let S := dualFixedLift P H eEdge q
    have hS := dualFixedLift_spec P H eEdge q
    have hthm2 := thmsemialgopt S (dualFixedLift_isCompact P H eEdge q) (MvPolynomial.X 0) cBPR cDV
    have hcard : H.edgeFinset.card = 2 * n - 3 := H.card_edgeFinset (by omega)
    have hq_sum : (∑ e : H.edgeFinset, (q ∘ eEdge.symm) e) ≤ n + j - 1 := by
      have h1 : (∑ e : H.edgeFinset, (q ∘ eEdge.symm) e) = ∑ i, q i :=
        Fintype.sum_equiv eEdge.symm _ _ fun _ ↦ rfl
      rw [h1]; exact hL q List.mem_cons_self
    have hstep_cost : (semialgMinProg S (dualFixedLift_isCompact P H eEdge q)
        (MvPolynomial.X 0)).cost compInterp (compWeight cBPR cDV) ≤
          dualSingleCost n P.metric cBPR := by
      rw [hthm2.2]
      unfold dualSingleCost
      have hcon : S.numConstraints + 2 ≤ 22 * n + 4 := by
        have h1 : S.numConstraints ≤ 4 * (n - 2) + 7 * H.edgeFinset.card + 2 := hS.2.1
        omega
      have hdeg : max S.maxDegree (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℝ).totalDegree
          + 2 ≤ max 2 (metricPolyDegree P.metric) + 2 := by
        have h1 : S.maxDegree ≤ max 2 (metricPolyDegree P.metric) := hS.2.2.1
        simp only [MvPolynomial.totalDegree_X]
        omega
      have hdim : 1 + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1 ≤ 10 * n + 2 := by omega
      calc ((S.numConstraints + 2) *
              (max S.maxDegree (MvPolynomial.X (0 : Fin 1) :
                MvPolynomial (Fin 1) ℝ).totalDegree + 2)) ^
            (cBPR * (1 + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1) + 1)
          ≤ ((22 * n + 4) * (max 2 (metricPolyDegree P.metric) + 2)) ^
              (cBPR * (1 + (2 * (n - 2) + 3 * H.edgeFinset.card) + 1) + 1) :=
            Nat.pow_le_pow_left (Nat.mul_le_mul hcon hdeg) _
        _ ≤ ((22 * n + 4) * (max 2 (metricPolyDegree P.metric) + 2)) ^
              (cBPR * (10 * n + 2) + 1) :=
            Nat.pow_le_pow_right (by positivity) (by nlinarith)
    cases hres : (semialgMinProg S (dualFixedLift_isCompact P H eEdge q)
        (MvPolynomial.X 0)).eval compInterp with
    | none =>
      rw [hres] at hthm2
      have hstep_none : dualFixedStepBest P H eEdge q none best = best := rfl
      rw [hstep_none]
      have hno_q : ∀ x t, ¬dualFixedFeasible P H j (q ∘ eEdge.symm) x t := fun x t hf ↦ by
        have hmem : (fun _ : Fin 1 ↦ t) ∈ S.projCarrier := by
          rw [hS.2.2.2]; exact ⟨hf.2.2.1, hf.2.2.2.1, x, hf.2.1, hf.2.2.2.2⟩
        rw [hthm2.1] at hmem; exact Set.notMem_empty _ hmem
      have ih := dualFixedLoop_spec hn P H eEdge j cBPR cDV rest best
        (fun q' hq' ↦ hL q' (List.mem_cons_of_mem q hq')) hbest
      refine ⟨?_, ?_⟩
      · cases hrest : (dualFixedLoop P H eEdge rest best).eval compInterp with
        | none =>
          rw [hrest] at ih
          refine ⟨ih.1.1, fun q' hq' x t ↦ ?_⟩
          rcases List.mem_cons.mp hq' with rfl | hq_rest
          · exact hno_q x t
          · exact ih.1.2 q' hq_rest x t
        | some triple =>
          rcases triple with ⟨tS, qS, xS⟩
          rw [hrest] at ih
          refine ⟨ih.1.1, ih.1.2.1, fun q' hq' x t hf ↦ ?_⟩
          rcases List.mem_cons.mp hq' with rfl | hq_rest
          · exact False.elim (hno_q x t hf)
          · exact ih.1.2.2 q' hq_rest x t hf
      · have : (rest.length + 1) * dualSingleCost n P.metric cBPR =
            dualSingleCost n P.metric cBPR + rest.length * dualSingleCost n P.metric cBPR := by
          ring
        linarith [ih.2]
    | some triple =>
      rcases triple with ⟨tMin, tvMin, yMin⟩
      rw [hres] at hthm2
      have hmem : tvMin ∈ S.projCarrier := hthm2.1.1
      have htMin_eq : tMin = tvMin 0 := by simpa [MvPolynomial.eval_X] using hthm2.1.2.2.1
      have htv_prop := hmem
      rw [hS.2.2.2] at htv_prop
      have hex : ∃ x : Fin (n - 2) → (Fin 2 → ℝ), (∀ s, x s ∈ P.boundingBox) ∧
          ∀ e : H.edgeFinset,
            FullSteinerTopology.edgeLength P x e.val ≤ tvMin 0 * (q (eEdge.symm e) : ℝ) :=
        htv_prop.2.2
      let xMin := Classical.choose hex
      have hxMin_spec := Classical.choose_spec hex
      have hstep_some :
          dualFixedStepBest P H eEdge q (some (tMin, tvMin, yMin)) best =
            pickBetterDual tMin (q ∘ eEdge.symm, xMin) best := by
        unfold dualFixedStepBest
        dsimp only
        split_ifs with h
        · rfl
        · exact absurd hmem h
      rw [hstep_some]
      have hq_feas : dualFixedFeasible P H j (q ∘ eEdge.symm) xMin tMin := by
        rw [htMin_eq]
        exact ⟨hq_sum, hxMin_spec.1, htv_prop.1, htv_prop.2.1, hxMin_spec.2⟩
      have hq_min : ∀ x t, dualFixedFeasible P H j (q ∘ eEdge.symm) x t →
          tMin ≤ t := fun x t hf ↦ by
        have hmem_t : (fun _ : Fin 1 ↦ t) ∈ S.projCarrier := by
          rw [hS.2.2.2]; exact ⟨hf.2.2.1, hf.2.2.2.1, x, hf.2.1, hf.2.2.2.2⟩
        have hle := hthm2.1.2.2.2 (fun _ ↦ t) hmem_t
        simpa [MvPolynomial.eval_X] using hle
      let best' := pickBetterDual tMin (q ∘ eEdge.symm, xMin) best
      have hbest' : ∀ t' q' x', best' = some (t', q', x') → dualFixedFeasible P H j q' x' t' := by
        intro t' q' x' h
        cases hbe : best with
        | none =>
          simp only [best', pickBetterDual, hbe] at h
          injection h with h1; rcases h1 with ⟨rfl, rfl, rfl⟩; exact hq_feas
        | some tb =>
          rcases tb with ⟨tB, qB, xB⟩
          simp only [best', pickBetterDual, hbe] at h
          split_ifs at h with hlt
          · injection h with h1; rcases h1 with ⟨rfl, rfl, rfl⟩; exact hq_feas
          · injection h with h1; rcases h1 with ⟨rfl, rfl, rfl⟩; exact hbest t' q' x' hbe
      have ih := dualFixedLoop_spec hn P H eEdge j cBPR cDV rest best'
        (fun q' hq' ↦ hL q' (List.mem_cons_of_mem q hq')) hbest'
      refine ⟨?_, ?_⟩
      · cases hrest : (dualFixedLoop P H eEdge rest best').eval compInterp with
        | none =>
          rw [hrest] at ih
          cases hbe : best with
          | none => simp [best', pickBetterDual, hbe] at ih
          | some tb =>
            rcases tb with ⟨tB, qB, xB⟩
            simp only [best', pickBetterDual, hbe] at ih
            split_ifs at ih <;> simp at ih
        | some triple =>
          rcases triple with ⟨tS, qS, xS⟩
          rw [hrest] at ih
          have htS_le_tMin : tS ≤ tMin := by
            cases hbe : best with
            | none =>
              exact ih.1.2.1 tMin (q ∘ eEdge.symm) xMin (by simp [best', pickBetterDual, hbe])
            | some tb =>
              rcases tb with ⟨tB, qB, xB⟩
              by_cases hlt : tMin < tB
              · exact ih.1.2.1 tMin (q ∘ eEdge.symm) xMin
                  (by simp [best', pickBetterDual, hbe, hlt])
              · exact (ih.1.2.1 tB qB xB
                  (by simp [best', pickBetterDual, hbe, hlt])).trans (le_of_not_gt hlt)
          refine ⟨ih.1.1, ?_, ?_⟩
          · intro tB qB xB hbe
            by_cases hlt : tMin < tB
            · exact htS_le_tMin.trans hlt.le
            · exact ih.1.2.1 tB qB xB (by simp [best', pickBetterDual, hbe, hlt])
          · intro q' hq' x t hf
            rcases List.mem_cons.mp hq' with rfl | hq_rest
            · exact htS_le_tMin.trans (hq_min x t hf)
            · exact ih.1.2.2 q' hq_rest x t hf
      · have : (rest.length + 1) * dualSingleCost n P.metric cBPR =
            dualSingleCost n P.metric cBPR + rest.length * dualSingleCost n P.metric cBPR := by
          ring
        linarith [ih.2]

private noncomputable def dualEdgeEquiv {n : ℕ} (H : FullSteinerTopology n) :
    Fin H.edgeFinset.card ≃ H.edgeFinset :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe H.edgeFinset)).symm

/-- Algorithm of **Lemma 25** (`lemdualfixedcomputation`, `main.tex:911–926`) computing `ρ_{H, j}`
and a minimizing witness `(q, x)` (when finite) for fixed `H ∈ ℱ_n`. -/
noncomputable def dualFixedProg {n : ℕ} (P : TerminalInstance n) (H : FullSteinerTopology n)
    (j : ℕ) : FreeM CompOp (Option (ℝ × (H.edgeFinset → ℕ) × (Fin (n - 2) → (Fin 2 → ℝ)))) :=
  dualFixedLoop P H (dualEdgeEquiv H)
    (natSumLeFinset H.edgeFinset.card (n + j - 1)).toList none

/-- **Lemma 25 (`lemdualfixedcomputation`, `main.tex:911–926`)**: For fixed `H ∈ ℱ_n` (`n ≥ 3`),
`dualFixedProg` computes `ρ_{H, j}` and a minimizing witness `(q, x)` (when finite) in
`n^{O(n)} * Nat.choose (j + 3 * n - 4) (2 * n - 3)` operations. -/
theorem lemdualfixedcomputation (m : LpMetricParam) (cBPR cDV : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ), 3 ≤ n → ∀ (P : TerminalInstance n) (H : FullSteinerTopology n)
      (j : ℕ), P.metric = m →
      (match (dualFixedProg P H j).eval compInterp with
        | none => dualFixedVal P H j = ⊤
        | some (tStar, qStar, xStar) =>
            (tStar : WithTop ℝ) = dualFixedVal P H j ∧
            dualFixedFeasible P H j qStar xStar tStar) ∧
      (dualFixedProg P H j).cost compInterp (compWeight cBPR cDV) ≤
        n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3) := by
  let degM : ℕ := max 2 (metricPolyDegree m) + 2
  let B : ℕ := 26 * degM
  let C : ℕ := 2 * (B + 1) * (10 * cBPR + 2)
  refine ⟨C, fun n hn P H j hmet ↦ ?_⟩
  classical
  unfold dualFixedProg
  let eEdge := dualEdgeEquiv H
  let allQ : List (Fin H.edgeFinset.card → ℕ) :=
    (natSumLeFinset H.edgeFinset.card (n + j - 1)).toList
  have hallQ_sum : ∀ q ∈ allQ, (∑ i, q i) ≤ n + j - 1 := fun q hq ↦
    (mem_natSumLeFinset_iff _ _ q).mp (Finset.mem_toList.mp hq)
  have hloop := dualFixedLoop_spec hn P H eEdge j cBPR cDV allQ none hallQ_sum
    (fun _ _ _ h ↦ absurd h (by simp))
  have hcard_e : H.edgeFinset.card = 2 * n - 3 := H.card_edgeFinset (by omega)
  have hlen : allQ.length = Nat.choose (j + 3 * n - 4) (2 * n - 3) := by
    dsimp only [allQ]
    rw [Finset.length_toList, card_natSumLeFinset, hcard_e]
    congr 1; omega
  have hsingle_le : dualSingleCost n m cBPR ≤ n ^ (C * n) := by
    unfold dualSingleCost
    have hn3 : 3 ≤ n := hn
    have hbase : (22 * n + 4) * degM ≤ n ^ (B + 1) := by
      have h1 : 22 * n + 4 ≤ 26 * n := by omega
      have h2 : (22 * n + 4) * degM ≤ B * n := by dsimp only [B]; nlinarith
      have hB_pow : B ≤ 2 ^ B := by
        induction B with
        | zero => norm_num
        | succ k ih =>
          have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ]; omega
      have hB_n : B ≤ n ^ B := hB_pow.trans (Nat.pow_le_pow_left (by omega) B)
      calc (22 * n + 4) * degM ≤ B * n := h2
        _ ≤ n ^ B * n := Nat.mul_le_mul_right n hB_n
        _ = n ^ (B + 1) := (pow_succ n B).symm
    have hexp : cBPR * (10 * n + 2) + 1 ≤ 2 * (10 * cBPR + 2) * n := by nlinarith
    calc ((22 * n + 4) * degM) ^ (cBPR * (10 * n + 2) + 1)
        ≤ (n ^ (B + 1)) ^ (cBPR * (10 * n + 2) + 1) := Nat.pow_le_pow_left hbase _
      _ = n ^ ((B + 1) * (cBPR * (10 * n + 2) + 1)) := (pow_mul _ _ _).symm
      _ ≤ n ^ ((B + 1) * (2 * (10 * cBPR + 2) * n)) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hexp)
      _ = n ^ (C * n) := by congr 1; dsimp only [C]; ring
  have hcost_final :
      (dualFixedLoop P H eEdge allQ none).cost compInterp (compWeight cBPR cDV) ≤
        n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3) := by
    have h1 := hloop.2
    rw [hlen, hmet] at h1
    rw [mul_comm]
    exact h1.trans (Nat.mul_le_mul_left _ hsingle_le)
  refine ⟨?_, hcost_final⟩
  cases hres : (dualFixedLoop P H eEdge allQ none).eval compInterp with
  | none =>
    rw [hres] at hloop
    unfold dualFixedVal
    have hno : ¬∃ q x t, dualFixedFeasible P H j q x t := by
      rintro ⟨q, x, t, hf⟩
      let qFin : Fin H.edgeFinset.card → ℕ := q ∘ eEdge
      have hqFin_mem : qFin ∈ allQ := by
        refine Finset.mem_toList.mpr ((mem_natSumLeFinset_iff _ _ qFin).mpr ?_)
        have hsum : (∑ i, qFin i) = ∑ e : H.edgeFinset, q e :=
          Fintype.sum_equiv eEdge _ _ fun _ ↦ rfl
        rw [hsum]; exact hf.1
      have hcomp_eq : qFin ∘ eEdge.symm = q := by ext e; simp [qFin]
      exact hloop.1.2 qFin hqFin_mem x t (by rwa [hcomp_eq])
    simp [hno]
  | some triple =>
    rcases triple with ⟨tStar, qStar, xStar⟩
    rw [hres] at hloop
    refine ⟨le_antisymm ?_ (dualFixedVal_le hloop.1.1), hloop.1.1⟩
    refine le_dualFixedVal fun q x t hf ↦ ?_
    let qFin : Fin H.edgeFinset.card → ℕ := q ∘ eEdge
    have hqFin_mem : qFin ∈ allQ := by
      refine Finset.mem_toList.mpr ((mem_natSumLeFinset_iff _ _ qFin).mpr ?_)
      have hsum : (∑ i, qFin i) = ∑ e : H.edgeFinset, q e :=
        Fintype.sum_equiv eEdge _ _ fun _ ↦ rfl
      rw [hsum]; exact hf.1
    have hcomp_eq : qFin ∘ eEdge.symm = q := by ext e; simp [qFin]
    exact hloop.1.2.2 qFin hqFin_mem x t (by rwa [hcomp_eq])

/-- Base case `n = 1` of Theorem 26 (`main.tex:940`): `β_j(P) = 0`. -/
theorem bottleneckValue_one (P : TerminalInstance 1) (j : ℕ) : bottleneckValue P j = 0 := by
  have : Subsingleton (Fin (1 + 0)) := by change Subsingleton (Fin 1); infer_instance
  let T : GeometricSteinerTree P 0 :=
    { graph := ⊥
      isTree := SimpleGraph.IsTree.of_subsingleton
      coord := fun i ↦ P.pos i
      coord_terminal := fun _ ↦ rfl }
  have hbot0 : T.bottleneck = 0 :=
    le_antisymm ((T.bottleneck_le_iff le_rfl).mpr fun _ _ h ↦ False.elim h) T.bottleneck_nonneg
  exact le_antisymm ((bottleneckValue_le (Nat.zero_le j) T).trans hbot0.le)
    (bottleneckValue_nonneg P j)

/-- Base case `n = 2` of Theorem 26 (`main.tex:940`): `β_j(P) = ‖p₀ - p₁‖_p / (j + 1)`. -/
theorem bottleneckValue_two (P : TerminalInstance 2) (j : ℕ) :
    bottleneckValue P j = lpNorm P.metric (P.pos 0 - P.pos 1) / ((j + 1 : ℕ) : ℝ) := by
  let B : ℝ := lpNorm P.metric (P.pos 0 - P.pos 1) / ((j + 1 : ℕ) : ℝ)
  have hB_nn : 0 ≤ B := div_nonneg (lpNorm_nonneg _ _) (Nat.cast_nonneg _)
  have hj1_pos : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
  refine le_antisymm ?_ ?_
  · let H := fullSteinerTopologyTwo
    let x : Fin (2 - 2) → (Fin 2 → ℝ) := Fin.elim0
    let qf : Sym2 (Fin 2 ⊕ Fin 0) → ℕ := fun _ ↦ j + 1
    have hbd : ∀ e ∈ H.edgeFinset, FullSteinerTopology.edgeLength P x e ≤ (qf e : ℝ) * B := by
      intro e he
      rw [FullSteinerTopology.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        rcases u with i | s <;> rcases v with l | s'
        · fin_cases i <;> fin_cases l
          · exact False.elim (H.graph.loopless.irrefl _ he)
          · simp only [FullSteinerTopology.edgeLength_mk, FullSteinerTopology.vertexPos_inl, qf, B]
            rw [mul_div_cancel₀ _ hj1_pos.ne']
            exact le_rfl
          · simp only [FullSteinerTopology.edgeLength_mk, FullSteinerTopology.vertexPos_inl, qf, B]
            rw [lpNorm_sub_comm, mul_div_cancel₀ _ hj1_pos.ne']
            exact le_rfl
          · exact False.elim (H.graph.loopless.irrefl _ he)
        · exact Fin.elim0 s'
        · exact Fin.elim0 s
        · exact Fin.elim0 s
    obtain ⟨_, T, hT_bot⟩ := expand_full_rep le_rfl hB_nn H x qf hbd
    have hsum : ∑ e ∈ H.edgeFinset, qf e = j + 1 := by simp [qf, H.card_edgeFinset le_rfl]
    have hk_le : (∑ e ∈ H.edgeFinset, qf e) + 1 - 2 ≤ j := by omega
    exact (bottleneckValue_le hk_le T).trans hT_bot
  · obtain ⟨k, hk_le, T, hT_bot⟩ := exists_optimal_bottleneck_tree (by omega) P j
    rw [← hT_bot]
    obtain ⟨p⟩ := T.isTree.connected (Fin.castAdd k 0) (Fin.castAdd k 1)
    let r := p.bypass
    have hr_path : r.IsPath := SimpleGraph.Walk.bypass_isPath p
    have hr_len : r.length ≤ k + 1 := by
      have h1 : r.support.length ≤ Fintype.card (Fin (2 + k)) :=
        hr_path.support_nodup.length_le_card
      rw [SimpleGraph.Walk.length_support, Fintype.card_fin] at h1
      omega
    have hr_pos : 1 ≤ r.length := by
      by_contra h0
      have hlen0 : r.length = 0 := by omega
      have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
      have : (Fin.castAdd k 0 : Fin (2 + k)).val = (Fin.castAdd k 1 : Fin (2 + k)).val :=
        congrArg Fin.val heq
      simp at this
    have hseg := (straighten_path_segment P.metric (P.pos 0) (P.pos 1) (r.length - 1) T.bottleneck
      (fun m ↦ T.coord (r.getVert m.val))
      (by simp only [Fin.val_zero, SimpleGraph.Walk.getVert_zero]; exact T.coord_terminal 0)
      (by
        have heq : (Fin.last (r.length - 1 + 1)).val = r.length := by simp; omega
        rw [heq, SimpleGraph.Walk.getVert_length, T.coord_terminal])
      (fun m ↦ T.lpNorm_le_bottleneck (r.adj_getVert_succ (i := m.val) (by omega)))).1
    have hlenR : ((r.length - 1 + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : r.length - 1 + 1 ≤ j + 1)
    have hdist : lpNorm P.metric (P.pos 0 - P.pos 1) ≤ ((j + 1 : ℕ) : ℝ) * T.bottleneck :=
      hseg.trans (mul_le_mul_of_nonneg_right hlenR T.bottleneck_nonneg)
    exact (div_le_iff₀' hj1_pos).mpr hdist

private noncomputable def dualAllStepBest {n : ℕ} (P : TerminalInstance n)
    (H : FullSteinerTopology n)
    (res : Option (ℝ × (H.edgeFinset → ℕ) × (Fin (n - 2) → (Fin 2 → ℝ))))
    (best : Option (ℝ × ImplicitRepresentation P)) :
    Option (ℝ × ImplicitRepresentation P) := by
  classical
  exact match res with
    | none => best
    | some (tH, qH, xH) =>
      let rep : ImplicitRepresentation P :=
        { topology := H
          branchCoord := xH
          segCount := fun e ↦ if he : e ∈ H.edgeFinset then qH ⟨e, he⟩ else 0 }
      pickBetterDual tH rep best

private noncomputable def dualAllTopologiesLoop {n : ℕ} (P : TerminalInstance n) (j : ℕ) :
    List (FullTopologyClass n) → Option (ℝ × ImplicitRepresentation P) →
      FreeM CompOp (Option (ℝ × ImplicitRepresentation P))
  | [], best => pure best
  | c :: rest, best => do
    let H := Quotient.out c
    let res ← dualFixedProg P H j
    dualAllTopologiesLoop P j rest (dualAllStepBest P H res best)

/-- Full-topology deterministic algorithm of **Theorem 26** (`thmdualebstdirect`,
`main.tex:928–947`) computing `β_j(P)` (and for `n ≥ 3`, an implicit optimizer `(H, x, q)`
expanding to at most `j` Steiner points) in `(n + j)^{O(n)}` time. -/
noncomputable def dualDirectProg {n : ℕ} (P : TerminalInstance n) (j : ℕ) :
    FreeM CompOp (ℝ × Option (ImplicitRepresentation P)) := by
  classical
  exact if h1 : n = 1 then
    do
      let _ ← FreeM.lift (CompOp.unitStep 1)
      pure (0, none)
  else if h2 : n = 2 then
    do
      let _ ← FreeM.lift (CompOp.unitStep 1)
      pure (lpNorm P.metric (P.pos ⟨0, by omega⟩ - P.pos ⟨1, by omega⟩) / ((j + 1 : ℕ) : ℝ), none)
  else if h3 : 3 ≤ n then
    let : Fintype (FullTopologyClass n) := Fintype.ofFinite _
    let allClasses : List (FullTopologyClass n) := Finset.univ.toList
    do
      let res ← dualAllTopologiesLoop P j allClasses none
      match res with
      | none => pure (0, none)
      | some (t, rep) => pure (t, some rep)
  else
    pure (0, none)

private theorem dualAllTopologiesLoop_spec {n : ℕ} (hn : 3 ≤ n) (P : TerminalInstance n)
    (j C : ℕ) (cBPR cDV : ℕ)
    (hfix : ∀ H : FullSteinerTopology n,
      (match (dualFixedProg P H j).eval compInterp with
        | none => dualFixedVal P H j = ⊤
        | some (tStar, qStar, xStar) =>
            (tStar : WithTop ℝ) = dualFixedVal P H j ∧
            dualFixedFeasible P H j qStar xStar tStar) ∧
      (dualFixedProg P H j).cost compInterp (compWeight cBPR cDV) ≤
        n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3)) :
    ∀ (L : List (FullTopologyClass n)) (best : Option (ℝ × ImplicitRepresentation P)),
      (∀ t rep, best = some (t, rep) →
        dualFixedFeasible P rep.topology j (fun e ↦ rep.segCount e.val) rep.branchCoord t) →
      (match (dualAllTopologiesLoop P j L best).eval compInterp with
        | none => best = none ∧ ∀ c ∈ L, dualFixedVal P (Quotient.out c) j = ⊤
        | some (tS, repS) =>
            dualFixedFeasible P repS.topology j (fun e ↦ repS.segCount e.val) repS.branchCoord tS ∧
            (∀ tB repB, best = some (tB, repB) → tS ≤ tB) ∧
            (∀ c ∈ L, (tS : WithTop ℝ) ≤ dualFixedVal P (Quotient.out c) j)) ∧
      (dualAllTopologiesLoop P j L best).cost compInterp (compWeight cBPR cDV) ≤
        L.length * (n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3))
  | [], best, hbest => by
    simp only [dualAllTopologiesLoop, FreeM.eval_pure, FreeM.cost_pure, List.length_nil, zero_mul,
      le_refl, and_true]
    cases best with
    | none => exact ⟨rfl, fun _ h ↦ False.elim (List.not_mem_nil h)⟩
    | some p =>
      rcases p with ⟨tB, repB⟩
      exact ⟨hbest tB repB rfl, fun t' r' h ↦ by
        injection h with h1; rcases h1 with ⟨rfl, rfl⟩; exact le_rfl,
        fun _ h ↦ False.elim (List.not_mem_nil h)⟩
  | c :: rest, best, hbest => by
    classical
    simp only [dualAllTopologiesLoop, FreeM.eval_bind, FreeM.cost_bind, List.length_cons]
    let H := Quotient.out c
    have hH := hfix H
    cases hres : (dualFixedProg P H j).eval compInterp with
    | none =>
      rw [hres] at hH
      have hstep_none : dualAllStepBest P H none best = best := rfl
      rw [hstep_none]
      have ih := dualAllTopologiesLoop_spec hn P j C cBPR cDV hfix rest best hbest
      refine ⟨?_, ?_⟩
      · cases hrest : (dualAllTopologiesLoop P j rest best).eval compInterp with
        | none =>
          rw [hrest] at ih
          refine ⟨ih.1.1, fun c' hc' ↦ ?_⟩
          rcases List.mem_cons.mp hc' with rfl | hc_rest
          · exact hH.1
          · exact ih.1.2 c' hc_rest
        | some p =>
          rcases p with ⟨tS, repS⟩
          rw [hrest] at ih
          refine ⟨ih.1.1, ih.1.2.1, fun c' hc' ↦ ?_⟩
          rcases List.mem_cons.mp hc' with rfl | hc_rest
          · rw [hH.1]; exact le_top
          · exact ih.1.2.2 c' hc_rest
      · have : (rest.length + 1) * (n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3)) =
            n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3) +
            rest.length * (n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3)) := by ring
        linarith [hH.2, ih.2]
    | some triple =>
      rcases triple with ⟨tH, qH, xH⟩
      rw [hres] at hH
      let rep : ImplicitRepresentation P :=
        { topology := H
          branchCoord := xH
          segCount := fun e ↦ if he : e ∈ H.edgeFinset then qH ⟨e, he⟩ else 0 }
      have hstep_some : dualAllStepBest P H (some (tH, qH, xH)) best =
          pickBetterDual tH rep best := rfl
      rw [hstep_some]
      have hrep_feas : dualFixedFeasible P rep.topology j
          (fun e ↦ rep.segCount e.val) rep.branchCoord tH := by
        have hq_eq : (fun e : H.edgeFinset ↦ rep.segCount e.val) = qH := by
          ext e; simp [rep, e.2]
        simpa [rep, hq_eq] using hH.1.2
      let best' := pickBetterDual tH rep best
      have hbest' : ∀ t' rep', best' = some (t', rep') →
          dualFixedFeasible P rep'.topology j
            (fun e ↦ rep'.segCount e.val) rep'.branchCoord t' := by
        intro t' rep' h
        cases hbe : best with
        | none =>
          simp only [best', pickBetterDual, hbe] at h
          injection h with h1; rcases h1 with ⟨rfl, rfl⟩; exact hrep_feas
        | some pb =>
          rcases pb with ⟨tB, repB⟩
          simp only [best', pickBetterDual, hbe] at h
          split_ifs at h with hlt
          · injection h with h1; rcases h1 with ⟨rfl, rfl⟩; exact hrep_feas
          · injection h with h1; rcases h1 with ⟨rfl, rfl⟩; exact hbest t' rep' hbe
      have ih := dualAllTopologiesLoop_spec hn P j C cBPR cDV hfix rest best' hbest'
      refine ⟨?_, ?_⟩
      · cases hrest : (dualAllTopologiesLoop P j rest best').eval compInterp with
        | none =>
          rw [hrest] at ih
          cases hbe : best with
          | none => simp [best', pickBetterDual, hbe] at ih
          | some pb =>
            rcases pb with ⟨tB, repB⟩
            simp only [best', pickBetterDual, hbe] at ih
            split_ifs at ih <;> simp at ih
        | some p =>
          rcases p with ⟨tS, repS⟩
          rw [hrest] at ih
          have htS_le_tH : tS ≤ tH := by
            cases hbe : best with
            | none => exact ih.1.2.1 tH rep (by simp [best', pickBetterDual, hbe])
            | some pb =>
              rcases pb with ⟨tB, repB⟩
              by_cases hlt : tH < tB
              · exact ih.1.2.1 tH rep (by simp [best', pickBetterDual, hbe, hlt])
              · exact (ih.1.2.1 tB repB
                  (by simp [best', pickBetterDual, hbe, hlt])).trans (le_of_not_gt hlt)
          refine ⟨ih.1.1, ?_, ?_⟩
          · intro tB repB hbe
            by_cases hlt : tH < tB
            · exact htS_le_tH.trans hlt.le
            · exact ih.1.2.1 tB repB (by simp [best', pickBetterDual, hbe, hlt])
          · intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hc_rest
            · rw [← hH.1.1]; exact_mod_cast htS_le_tH
            · exact ih.1.2.2 c' hc_rest
      · have : (rest.length + 1) * (n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3)) =
            n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3) +
            rest.length * (n ^ (C * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3)) := by ring
        linarith [hH.2, ih.2]

private theorem dualFixedVal_iso {n : ℕ} (P : TerminalInstance n) {H₁ H₂ : FullSteinerTopology n}
    (hiso : FullSteinerTopology.IsIso H₁ H₂) (j : ℕ) :
    dualFixedVal P H₁ j = dualFixedVal P H₂ j := by
  classical
  have hle : ∀ {A B : FullSteinerTopology n}, FullSteinerTopology.IsIso A B →
      dualFixedVal P A j ≤ dualFixedVal P B j := by
    intro A B hAB
    obtain ⟨σ, hσ⟩ := (FullSteinerTopology.isIso_iff A B).mp hAB
    have hmap : ∀ qB xB t, dualFixedFeasible P B j qB xB t →
        ∃ qA xA, dualFixedFeasible P A j qA xA t := fun qB xB t hB ↦ by
      let eV : (Fin n ⊕ Fin (n - 2)) ≃ (Fin n ⊕ Fin (n - 2)) :=
        Equiv.sumCongr (Equiv.refl (Fin n)) σ
      let eE : A.edgeFinset ≃ B.edgeFinset :=
        { toFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map eV e, by
            rw [FullSteinerTopology.mem_edgeFinset] at he ⊢
            induction e using Sym2.ind with
            | _ u v => exact (hσ u v).mp he⟩
          invFun := fun ⟨e, he⟩ ↦ ⟨Sym2.map eV.symm e, by
            rw [FullSteinerTopology.mem_edgeFinset] at he ⊢
            induction e using Sym2.ind with
            | _ u v =>
              have h := (hσ (eV.symm u) (eV.symm v)).mpr
              exact h (by simpa [eV] using he)⟩
          left_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by
            induction e using Sym2.ind with
            | _ u v => change s(eV.symm (eV u), eV.symm (eV v)) = s(u, v); simp)
          right_inv := fun ⟨e, _⟩ ↦ Subtype.ext (by
            induction e using Sym2.ind with
            | _ u v => change s(eV (eV.symm u), eV (eV.symm v)) = s(u, v); simp) }
      let xA : Fin (n - 2) → (Fin 2 → ℝ) := fun s ↦ xB (σ s)
      let qA : A.edgeFinset → ℕ := fun e ↦ qB (eE e)
      refine ⟨qA, xA, ?_, fun s ↦ hB.2.1 (σ s), hB.2.2.1, hB.2.2.2.1, fun ⟨e, he⟩ ↦ ?_⟩
      · have hsum : ∑ e : A.edgeFinset, qA e = ∑ e : B.edgeFinset, qB e :=
          Fintype.sum_equiv eE _ _ fun _ ↦ rfl
        rw [hsum]; exact hB.1
      · have hlen_eq : FullSteinerTopology.edgeLength P xA e =
            FullSteinerTopology.edgeLength P xB (eE ⟨e, he⟩).val := by
          induction e using Sym2.ind with
          | _ u v =>
            change FullSteinerTopology.edgeLength P xA s(u, v) =
              FullSteinerTopology.edgeLength P xB s(eV u, eV v)
            simp only [FullSteinerTopology.edgeLength_mk]
            have hv : ∀ w, FullSteinerTopology.vertexPos P xA w =
                FullSteinerTopology.vertexPos P xB (eV w) := fun w ↦ by
              cases w <;> simp [eV, xA]
            rw [hv u, hv v]
        rw [hlen_eq]
        exact hB.2.2.2.2 (eE ⟨e, he⟩)
    unfold dualFixedVal
    split_ifs with hA hB hB
    · norm_cast
      rcases hB with ⟨q0, x0, t0, ht0⟩
      refine le_csInf ⟨t0, q0, x0, ht0⟩ ?_
      rintro t ⟨qB, xB, htB⟩
      obtain ⟨qA, xA, htA⟩ := hmap qB xB t htB
      refine csInf_le ⟨0, ?_⟩ ⟨qA, xA, htA⟩
      rintro t' ⟨_, _, ht'⟩; exact ht'.2.2.1
    · exact le_top
    · rcases hB with ⟨qB, xB, t, htB⟩
      obtain ⟨qA, xA, htA⟩ := hmap qB xB t htB
      exact False.elim (hA ⟨qA, xA, t, htA⟩)
    · exact le_rfl
  exact le_antisymm (hle hiso) (hle ((FullSteinerTopology.isIso_equivalence n).symm hiso))

/-- **Theorem 26 (`thmdualebstdirect`, `main.tex:928–947`)**: For every fixed metric `m` and
asymptotic constants `cBPR, cDV`, `dualDirectProg` computes `β_j(P)` deterministically in
`(n + j)^{O(n)}` time for every `n ≥ 1` and `j ≥ 0`. For `n ≥ 3`, it returns a full topology,
branch coordinates, and segment counts whose expansion attains `β_j(P)` with at most `j` Steiner
points (`≤ n + j` vertices). -/
theorem thmdualebstdirect (m : LpMetricParam) (cBPR cDV : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ (P : TerminalInstance n) (j : ℕ), P.metric = m →
      let res := (dualDirectProg P j).eval compInterp
      res.1 = bottleneckValue P j ∧
        (3 ≤ n → ∃ rep : ImplicitRepresentation P,
          res.2 = some rep ∧
          dualFixedFeasible P rep.topology j (fun e ↦ rep.segCount e.val) rep.branchCoord
            (bottleneckValue P j) ∧
          ∃ k ≤ j, ∃ T : GeometricSteinerTree P k, T.bottleneck = bottleneckValue P j) ∧
        (dualDirectProg P j).cost compInterp (compWeight cBPR cDV) ≤
          (n + j + 2) ^ (C * n) := by
  obtain ⟨Cfix, hCfix⟩ := lemdualfixedcomputation m cBPR cDV
  refine ⟨Cfix + 10, fun n hn P j hmet ↦ ?_⟩
  classical
  unfold dualDirectProg
  by_cases h1 : n = 1
  · subst h1
    simp only [↓reduceDIte, FreeM.eval_bind, FreeM.eval_pure,
      FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, compWeight_unitStep, add_zero]
    refine ⟨(bottleneckValue_one P j).symm, fun h3 ↦ by omega,
      Nat.one_le_pow _ _ (by omega)⟩
  · by_cases h2 : n = 2
    · subst h2
      simp only [h1, ↓reduceDIte, FreeM.eval_bind, FreeM.eval_pure,
        FreeM.cost_bind, FreeM.cost_lift, FreeM.cost_pure, compWeight_unitStep, add_zero]
      refine ⟨(bottleneckValue_two P j).symm, fun h3 ↦ by omega,
        Nat.one_le_pow _ _ (by omega)⟩
    · have h3 : 3 ≤ n := by omega
      simp only [h1, h2, h3, ↓reduceDIte, FreeM.eval_bind, FreeM.cost_bind]
      let : Fintype (FullTopologyClass n) := Fintype.ofFinite _
      let allClasses : List (FullTopologyClass n) := Finset.univ.toList
      have hfix : ∀ H : FullSteinerTopology n,
          (match (dualFixedProg P H j).eval compInterp with
            | none => dualFixedVal P H j = ⊤
            | some (tStar, qStar, xStar) =>
                (tStar : WithTop ℝ) = dualFixedVal P H j ∧
                dualFixedFeasible P H j qStar xStar tStar) ∧
          (dualFixedProg P H j).cost compInterp (compWeight cBPR cDV) ≤
            n ^ (Cfix * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3) :=
        fun H ↦ hCfix n h3 P H j hmet
      have hloop := dualAllTopologiesLoop_spec h3 P j Cfix cBPR cDV hfix allClasses none
        (fun _ _ h ↦ absurd h (by simp))
      have hlem24 := lemdualfullequivalence h3 P j
      obtain ⟨Hstar, qStar, xStar, hstar_feas, hstar_val⟩ := hlem24.2.1
      let cStar : FullTopologyClass n := Quotient.mk (FullSteinerTopology.setoid n) Hstar
      have hcStar_mem : cStar ∈ allClasses := Finset.mem_toList.mpr (Finset.mem_univ _)
      have hcStar_val :
          dualFixedVal P (Quotient.out cStar) j = (bottleneckValue P j : WithTop ℝ) := by
        have hiso : FullSteinerTopology.IsIso (Quotient.out cStar) Hstar :=
          (FullSteinerTopology.setoid_r_iff _ _).mp (Quotient.exact (Quotient.out_eq cStar))
        rw [dualFixedVal_iso P hiso j, hstar_val]
      have hlen : allClasses.length = (2 * n - 5)‼ := by
        dsimp only [allClasses]
        rw [Finset.length_toList, Finset.card_univ, ← Nat.card_eq_fintype_card]
        exact (card_fullTopologyClass h3).1
      have hcont_zero :
          (match (dualAllTopologiesLoop P j allClasses none).eval compInterp with
            | none => (pure ((0 : ℝ), (none : Option (ImplicitRepresentation P))) :
                FreeM CompOp (ℝ × Option (ImplicitRepresentation P)))
            | some (t, rep) => (pure (t, some rep) :
                FreeM CompOp (ℝ × Option (ImplicitRepresentation P)))).cost
              compInterp (compWeight cBPR cDV) = 0 := by
        cases (dualAllTopologiesLoop P j allClasses none).eval compInterp <;> simp
      rw [hcont_zero, add_zero]
      have hcost_bd :
          (dualAllTopologiesLoop P j allClasses none).cost compInterp (compWeight cBPR cDV) ≤
            (n + j + 2) ^ ((Cfix + 10) * n) := by
        have h1 := hloop.2
        rw [hlen] at h1
        have hF : (2 * n - 5)‼ ≤ (n + j + 2) ^ (2 * n) := by
          have hdf := doubleFactorial_le_pow h3
          have hsq : (n + j + 2) ^ 2 = (n + j + 2) * (n + j + 2) := sq _
          have h2n : 2 * n ≤ (n + j + 2) ^ 2 := by nlinarith
          calc (2 * n - 5)‼ ≤ (2 * n) ^ n := hdf
            _ ≤ ((n + j + 2) ^ 2) ^ n := Nat.pow_le_pow_left h2n n
            _ = (n + j + 2) ^ (2 * n) := (pow_mul _ _ _).symm
        have hnc : n ^ (Cfix * n) ≤ (n + j + 2) ^ (Cfix * n) :=
          Nat.pow_le_pow_left (by omega) _
        have hchoose : Nat.choose (j + 3 * n - 4) (2 * n - 3) ≤ (n + j + 2) ^ (6 * n) := by
          have hle1 : Nat.choose (j + 3 * n - 4) (2 * n - 3) ≤ (j + 3 * n - 4) ^ (2 * n - 3) :=
            Nat.choose_le_pow _ _
          have hbase : j + 3 * n - 4 ≤ (n + j + 2) ^ 3 := by
            have hsub : j + 3 * n - 4 ≤ j + 3 * n := Nat.sub_le _ _
            have hsq : (n + j + 2) ^ 2 = (n + j + 2) * (n + j + 2) := sq _
            have h2 : j + 3 * n ≤ (n + j + 2) ^ 2 := by nlinarith
            exact hsub.trans (h2.trans (Nat.pow_le_pow_right (by omega) (by omega)))
          calc Nat.choose (j + 3 * n - 4) (2 * n - 3)
              ≤ (j + 3 * n - 4) ^ (2 * n - 3) := hle1
            _ ≤ ((n + j + 2) ^ 3) ^ (2 * n - 3) := Nat.pow_le_pow_left hbase _
            _ = (n + j + 2) ^ (3 * (2 * n - 3)) := (pow_mul _ _ _).symm
            _ ≤ (n + j + 2) ^ (6 * n) := Nat.pow_le_pow_right (by omega) (by omega)
        calc (dualAllTopologiesLoop P j allClasses none).cost compInterp (compWeight cBPR cDV)
            ≤ (2 * n - 5)‼ * (n ^ (Cfix * n) * Nat.choose (j + 3 * n - 4) (2 * n - 3)) := h1
          _ ≤ (n + j + 2) ^ (2 * n) *
                ((n + j + 2) ^ (Cfix * n) * (n + j + 2) ^ (6 * n)) :=
              Nat.mul_le_mul hF (Nat.mul_le_mul hnc hchoose)
          _ = (n + j + 2) ^ (2 * n + (Cfix * n + 6 * n)) := by rw [← pow_add, ← pow_add]
          _ ≤ (n + j + 2) ^ ((Cfix + 10) * n) :=
              Nat.pow_le_pow_right (by omega) (by nlinarith)
      cases hres : (dualAllTopologiesLoop P j allClasses none).eval compInterp with
      | none =>
        rw [hres] at hloop
        have htop := hloop.1.2 cStar hcStar_mem
        rw [hcStar_val] at htop
        exact absurd htop (WithTop.coe_ne_top)
      | some p =>
        rcases p with ⟨tS, repS⟩
        rw [hres] at hloop
        simp only [FreeM.eval_pure]
        have htS_ge : bottleneckValue P j ≤ tS := hlem24.1 repS.topology _ _ tS hloop.1.1
        have htS_le : tS ≤ bottleneckValue P j := by
          have h1 := hloop.1.2.2 cStar hcStar_mem
          rw [hcStar_val] at h1
          exact_mod_cast h1
        have htS_eq : tS = bottleneckValue P j := le_antisymm htS_le htS_ge
        refine ⟨htS_eq, fun _ ↦ ⟨repS, rfl, htS_eq ▸ hloop.1.1, ?_⟩, hcost_bd⟩
        -- Expand `repS` via `expand_full_rep` to an explicit tree with `≤ j` Steiner points.
        let qExt : Sym2 (Fin n ⊕ Fin (n - 2)) → ℕ :=
          fun e ↦ if e ∈ repS.topology.edgeFinset then repS.segCount e else 0
        have hbd : ∀ e ∈ repS.topology.edgeFinset,
            FullSteinerTopology.edgeLength P repS.branchCoord e ≤
              (qExt e : ℝ) * bottleneckValue P j := fun e he ↦ by
          simp only [qExt, he, ↓reduceIte]
          have h1 := (htS_eq ▸ hloop.1.1).2.2.2.2 ⟨e, he⟩
          linarith
        obtain ⟨_, T, hT_bot⟩ := expand_full_rep (by omega) (bottleneckValue_nonneg P j)
          repS.topology repS.branchCoord qExt hbd
        have hsum_eq : ∑ e ∈ repS.topology.edgeFinset, qExt e =
            ∑ e : repS.topology.edgeFinset, repS.segCount e.val := by
          rw [← Finset.sum_attach repS.topology.edgeFinset]
          refine Finset.sum_congr rfl fun e _ ↦ by simp only [qExt, e.2, ↓reduceIte]
        have hk_le : (∑ e ∈ repS.topology.edgeFinset, qExt e) + 1 - n ≤ j := by
          have h1 := hloop.1.1.1
          rw [← hsum_eq] at h1
          omega
        exact ⟨_, hk_le, T, le_antisymm hT_bot (bottleneckValue_le hk_le T)⟩

end Papers.arxiv_2608_00795
