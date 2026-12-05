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

public import Papers.arxiv_2608_00795.Algorithms

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bottleneck Equivalence, Hybrid Algorithm, and Non-Degenerate Witnesses (Lemma 18, Thms. 19–20)

This module formalizes Section 3.6 of Woo and Shin (*Exact Algorithms for Minimum Steiner Point
Trees with Bounded Edge Length*, `arXiv:2608.00795`) and provides unconditional non-degenerate
joint-hypothesis witness theorems covering all standing hypotheses:

* **Attainment of `β_j(P)` (`exists_optimal_bottleneck_tree`, `main.tex:605–609`)**: projecting
  Steiner coordinates into `B(P)` and minimizing over the finitely many abstract trees with at
  most `j` Steiner vertices proves that `bottleneckValue P j` is always attained.
* **Lemma 18 (`lembottleneckthreshold`, `main.tex:611–618`)**: STP-MSPBEL feasibility with at
  most `j` Steiner points is equivalent to `β_j(P) ≤ R`, whence `k* = min {j | β_j(P) ≤ R}`,
  together with the `k* = 0` threshold-graph connectivity characterization (`main.tex:644`).
* **Hybrid model (`HybridOp`, `hybridInterp`, `hybridWeight`) & Theorem 19
  (`thmbandyapadhyay`, `main.tex:620–626`)**: extends `CompOp` with the `j^{O(j)} n^{O(1)}`
  bottleneck Steiner tree primitive of Bandyapadhyay et al. (2024), interpreted unconditionally
  via `exists_optimal_bottleneck_tree`.
* **Theorem 20 (`thmhybrid`, `main.tex:627–650`)**: deterministic hybrid bounds
  `min {n^{O(n)}, k^{O(k)} n^{O(1)}}` for computing `k*`, `n^{O(n)}` for an optimal implicit
  representation, and `min {n^{O(n)} + O(n + k*), k^{O(k)} n^{O(1)}}` for an explicit optimum
  (polynomial in `n` when `k* = 0`).
* **Non-degenerate joint-hypothesis witnesses**: concrete non-collinear `3`-terminal instances
  under `L₂`, `L₁`, `L_∞`, and `L_{3/2}`, plus a concrete full-dimensional `2`-dimensional
  compact convex body with explicit inner/outer Euclidean balls.

All proofs are unconditional under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2608_00795

open Cslib (FreeM)

/-! ## Attainment of the Bottleneck Value `β_j(P)` (`main.tex:605–609`) -/

/-- All vertices of `T.clampSteiner` lie in `P.boundingBox`. -/
theorem GeometricSteinerTree.clampSteiner_mem_boundingBox {n k : ℕ} {P : TerminalInstance n}
    (T : GeometricSteinerTree P k) (v : Fin (n + k)) :
    T.clampSteiner.coord v ∈ P.boundingBox := by
  rw [T.clampSteiner_coord]
  exact P.clampToBox_mem_boundingBox (T.coord v)

private theorem fold_max_nonneg {α : Type*} (S : Finset α) (f : α → ℝ) :
    0 ≤ S.fold max (0 : ℝ) f := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact ih.trans (le_max_right _ _)

private theorem le_fold_max_of_mem {α : Type*} {S : Finset α} {f : α → ℝ} {a : α}
    (ha : a ∈ S) : f a ≤ S.fold max (0 : ℝ) f := by
  classical
  induction S using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty _ ha)
  | insert b s hb ih =>
    rw [Finset.fold_insert hb]
    rcases Finset.mem_insert.mp ha with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private theorem fold_max_le_of_forall {α : Type*} {S : Finset α} {f : α → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hf : ∀ a ∈ S, f a ≤ b) : S.fold max (0 : ℝ) f ≤ b := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.fold_insert ha]
    exact max_le (hf a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hf x (Finset.mem_insert_of_mem hx))

private noncomputable def treeOfCoords {n k : ℕ} (P : TerminalInstance n)
    (G : SimpleGraph (Fin (n + k))) (hG : G.IsTree) (x : Fin k → (Fin 2 → ℝ)) :
    GeometricSteinerTree P k where
  graph := G
  isTree := hG
  coord := fun v ↦ if hv : v.val < n then P.pos ⟨v.val, hv⟩ else x ⟨v.val - n, by omega⟩
  coord_terminal := fun i ↦ by simp [Fin.castAdd]

private theorem continuous_treeOfCoords_bottleneck {n k : ℕ} (P : TerminalInstance n)
    (G : SimpleGraph (Fin (n + k))) (hG : G.IsTree) :
    Continuous (fun x : Fin k → (Fin 2 → ℝ) ↦ (treeOfCoords P G hG x).bottleneck) := by
  classical
  have hcoord : ∀ v : Fin (n + k),
      Continuous (fun x : Fin k → (Fin 2 → ℝ) ↦ (treeOfCoords P G hG x).coord v) := fun v ↦ by
    dsimp only [treeOfCoords]
    split_ifs with hv
    · exact continuous_const
    · exact continuous_apply _
  have hedge : ∀ e : Sym2 (Fin (n + k)),
      Continuous (fun x : Fin k → (Fin 2 → ℝ) ↦
        Sym2.lift ⟨fun u v ↦ lpNorm P.metric
            ((treeOfCoords P G hG x).coord u - (treeOfCoords P G hG x).coord v),
          fun _ _ ↦ lpNorm_sub_comm P.metric _ _⟩ e) := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      change Continuous (fun x : Fin k → (Fin 2 → ℝ) ↦
        lpNorm P.metric ((treeOfCoords P G hG x).coord u - (treeOfCoords P G hG x).coord v))
      exact (continuous_lpNorm P.metric).comp ((hcoord u).sub (hcoord v))
  let S : Finset (Sym2 (Fin (n + k))) := G.edgeFinset
  have hbot_eq : (fun x : Fin k → (Fin 2 → ℝ) ↦ (treeOfCoords P G hG x).bottleneck) =
      fun x ↦ S.fold max (0 : ℝ) (fun e ↦
        Sym2.lift ⟨fun u v ↦ lpNorm P.metric
            ((treeOfCoords P G hG x).coord u - (treeOfCoords P G hG x).coord v),
          fun _ _ ↦ lpNorm_sub_comm P.metric _ _⟩ e) := by
    ext x
    have hge0 : 0 ≤ S.fold max (0 : ℝ) (fun e ↦
        Sym2.lift ⟨fun u v ↦ lpNorm P.metric
            ((treeOfCoords P G hG x).coord u - (treeOfCoords P G hG x).coord v),
          fun _ _ ↦ lpNorm_sub_comm P.metric _ _⟩ e) :=
      fold_max_nonneg S _
    refine le_antisymm ?_ ?_
    · refine ((treeOfCoords P G hG x).bottleneck_le_iff hge0).mpr fun u v huv ↦ ?_
      have hmem : s(u, v) ∈ S := G.mem_edgeFinset.mpr huv
      simpa only [Sym2.lift_mk] using le_fold_max_of_mem (f := fun e ↦
        Sym2.lift ⟨fun u v ↦ lpNorm P.metric
            ((treeOfCoords P G hG x).coord u - (treeOfCoords P G hG x).coord v),
          fun _ _ ↦ lpNorm_sub_comm P.metric _ _⟩ e) hmem
    · refine fold_max_le_of_forall (treeOfCoords P G hG x).bottleneck_nonneg fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := G.mem_edgeFinset.mp he
        exact (treeOfCoords P G hG x).lpNorm_le_bottleneck huv
  rw [hbot_eq]
  clear hbot_eq
  induction S using Finset.induction_on with
  | empty =>
    simpa using (continuous_const : Continuous fun _ : Fin k → (Fin 2 → ℝ) ↦ (0 : ℝ))
  | insert a s ha ih =>
    have hfold : (fun x : Fin k → (Fin 2 → ℝ) ↦
        (insert a s).fold max (0 : ℝ) (fun e ↦
          Sym2.lift ⟨fun u v ↦ lpNorm P.metric
              ((treeOfCoords P G hG x).coord u - (treeOfCoords P G hG x).coord v),
            fun _ _ ↦ lpNorm_sub_comm P.metric _ _⟩ e)) =
        fun x ↦ max
          (Sym2.lift ⟨fun u v ↦ lpNorm P.metric
              ((treeOfCoords P G hG x).coord u - (treeOfCoords P G hG x).coord v),
            fun _ _ ↦ lpNorm_sub_comm P.metric _ _⟩ a)
          (s.fold max (0 : ℝ) (fun e ↦
            Sym2.lift ⟨fun u v ↦ lpNorm P.metric
                ((treeOfCoords P G hG x).coord u - (treeOfCoords P G hG x).coord v),
              fun _ _ ↦ lpNorm_sub_comm P.metric _ _⟩ e)) := by
      ext x; exact Finset.fold_insert ha
    rw [hfold]
    exact (hedge a).max ih

/-- **Attainment of `β_j(P)` (`main.tex:605–609`)**: For every `n ≥ 1` and budget `j : ℕ`, there
exists a geometric Steiner tree `T` with `k ≤ j` Steiner points attaining
`T.bottleneck = β_j(P)`. -/
theorem exists_optimal_bottleneck_tree {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) (j : ℕ) :
    ∃ k ≤ j, ∃ T : GeometricSteinerTree P k, T.bottleneck = bottleneckValue P j := by
  classical
  -- For each `k ≤ j` and each abstract tree `G` on `Fin (n + k)`, compactness of `B(P)^k` gives
  -- a minimizing coordinate assignment `x_{k, G} ∈ B(P)^k`.
  let TreeIdx := Σ k : Fin (j + 1), {G : SimpleGraph (Fin (n + k.val)) // G.IsTree}
  let : Fintype TreeIdx := Fintype.ofFinite TreeIdx
  have hTree_min : ∀ idx : TreeIdx,
      ∃ T : GeometricSteinerTree P idx.1.val,
        T.graph = idx.2.val ∧
        ∀ T' : GeometricSteinerTree P idx.1.val, T'.graph = idx.2.val →
          T.bottleneck ≤ T'.bottleneck := by
    rintro ⟨⟨k, _⟩, ⟨G, hG⟩⟩
    dsimp only
    let box : Set (Fin k → (Fin 2 → ℝ)) := Set.pi Set.univ fun _ : Fin k ↦ P.boundingBox
    have hbox_comp : IsCompact box := isCompact_univ_pi fun _ ↦ P.isCompact_boundingBox
    have hbox_ne : box.Nonempty :=
      ⟨fun _ ↦ P.pos ⟨0, hn⟩, fun _ _ ↦ P.pos_mem_boundingBox ⟨0, hn⟩⟩
    obtain ⟨xMin, _, hxMin⟩ := hbox_comp.exists_isMinOn hbox_ne
      (continuous_treeOfCoords_bottleneck P G hG).continuousOn
    refine ⟨treeOfCoords P G hG xMin, rfl, fun T' hT' ↦ ?_⟩
    let x' : Fin k → (Fin 2 → ℝ) := fun s ↦ T'.clampSteiner.coord ⟨n + s.val, by omega⟩
    have hx'_mem : x' ∈ box := fun s _ ↦ T'.clampSteiner_mem_boundingBox _
    have hmin_le : (treeOfCoords P G hG xMin).bottleneck ≤ (treeOfCoords P G hG x').bottleneck :=
      hxMin hx'_mem
    have hbot_eq : (treeOfCoords P G hG x').bottleneck = T'.clampSteiner.bottleneck := by
      have hcoord_eq : (treeOfCoords P G hG x').coord = T'.clampSteiner.coord := by
        ext v c
        dsimp only [treeOfCoords, x']
        split_ifs with hv
        · have hv' : v = Fin.castAdd k ⟨v.val, hv⟩ := Fin.ext rfl
          conv_rhs => rw [hv']
          rw [T'.clampSteiner.coord_terminal]
        · have hv' : (⟨n + (v.val - n), by omega⟩ : Fin (n + k)) = v := Fin.ext (by dsimp; omega)
          rw [hv']
      refine le_antisymm ?_ ?_
      · refine ((treeOfCoords P G hG x').bottleneck_le_iff T'.clampSteiner.bottleneck_nonneg).mpr
          fun u v huv ↦ ?_
        rw [hcoord_eq]
        exact T'.clampSteiner.lpNorm_le_bottleneck (by rw [T'.clampSteiner_graph, hT']; exact huv)
      · refine (T'.clampSteiner.bottleneck_le_iff (treeOfCoords P G hG x').bottleneck_nonneg).mpr
          fun u v huv ↦ ?_
        rw [← hcoord_eq]
        rw [T'.clampSteiner_graph, hT'] at huv
        exact (treeOfCoords P G hG x').lpNorm_le_bottleneck huv
    exact hmin_le.trans (hbot_eq.le.trans T'.bottleneck_clampSteiner_le)
  choose Tof hTof_graph hTof_min using hTree_min
  obtain ⟨T0, _⟩ := exists_zero_steiner_tree P hn
  have hne_univ : (Finset.univ : Finset TreeIdx).Nonempty :=
    ⟨⟨⟨0, Nat.succ_pos j⟩, ⟨T0.graph, T0.isTree⟩⟩, Finset.mem_univ _⟩
  obtain ⟨idxStar, _, hidxStar_min⟩ :=
    (Finset.univ : Finset TreeIdx).exists_min_image (fun idx ↦ (Tof idx).bottleneck) hne_univ
  refine ⟨idxStar.1.val, Nat.lt_succ_iff.mp idxStar.1.isLt, Tof idxStar, ?_⟩
  refine le_antisymm ?_ (bottleneckValue_le (Nat.lt_succ_iff.mp idxStar.1.isLt) (Tof idxStar))
  refine le_bottleneckValue hn P j fun k hk T ↦ ?_
  let idx : TreeIdx := ⟨⟨k, Nat.lt_succ_of_le hk⟩, ⟨T.graph, T.isTree⟩⟩
  exact (hidxStar_min idx (Finset.mem_univ idx)).trans (hTof_min idx T rfl)

/-- For `n ≥ 2` and any budget `j : ℕ`, `0 < bottleneckValue P j`. -/
theorem bottleneckValue_pos {n : ℕ} (hn : 2 ≤ n) (P : TerminalInstance n) (j : ℕ) :
    0 < bottleneckValue P j := by
  obtain ⟨k, _, T, hT⟩ := exists_optimal_bottleneck_tree (by omega) P j
  rw [← hT]
  obtain ⟨p⟩ := T.isTree.connected (Fin.castAdd k ⟨0, by omega⟩) (Fin.castAdd k ⟨1, by omega⟩)
  let r := p.bypass
  have hr_len : 1 ≤ r.length := by
    by_contra h0
    have hlen0 : r.length = 0 := by omega
    have heq := SimpleGraph.Walk.eq_of_length_eq_zero hlen0
    have hval : (Fin.castAdd k ⟨0, by omega⟩ : Fin (n + k)).val =
        (Fin.castAdd k ⟨1, by omega⟩ : Fin (n + k)).val := congrArg Fin.val heq
    simp at hval
  have hseg := (straighten_path_segment P.metric (P.pos ⟨0, by omega⟩) (P.pos ⟨1, by omega⟩)
    (r.length - 1) T.bottleneck
    (fun m ↦ T.coord (r.getVert m.val))
    (by simp only [Fin.val_zero, SimpleGraph.Walk.getVert_zero]; exact T.coord_terminal _)
    (by
      have heq : (Fin.last (r.length - 1 + 1)).val = r.length := by simp; omega
      rw [heq, SimpleGraph.Walk.getVert_length, T.coord_terminal])
    (fun m ↦ T.lpNorm_le_bottleneck (r.adj_getVert_succ (i := m.val) (by omega)))).1
  have hdist_pos : 0 < lpNorm P.metric (P.pos ⟨0, by omega⟩ - P.pos ⟨1, by omega⟩) := by
    rcases lt_or_eq_of_le (lpNorm_nonneg P.metric (P.pos ⟨0, by omega⟩ - P.pos ⟨1, by omega⟩)) with
      h | h
    · exact h
    · have hpeq := sub_eq_zero.mp ((lpNorm_eq_zero_iff P.metric _).mp h.symm)
      have := P.pos_injective hpeq
      have h01 : (0 : ℕ) = 1 := congrArg Fin.val this
      omega
  have hlen_pos : (0 : ℝ) < ((r.length - 1 + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < r.length - 1 + 1)
  nlinarith

/-! ## Lemma 18 (`lembottleneckthreshold`): Bottleneck Threshold Relation -/

/-- The threshold graph `G_R(P)` on `Fin n` connecting distinct terminals within `L_p` distance `R`
(`main.tex:644`). -/
def thresholdGraph {n : ℕ} (P : TerminalInstance n) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ lpNorm P.metric (P.pos i - P.pos j) ≤ P.R
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [lpNorm_sub_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Lemma 18 (`lembottleneckthreshold`, `main.tex:611–618`)**: For every `n ≥ 1` and `j : ℕ`,
`P` has a feasible STP-MSPBEL tree with at most `j` Steiner points iff `β_j(P) ≤ R`, and hence
`optSteinerCount P = min {j ∈ ℕ | β_j(P) ≤ R}`. -/
theorem lembottleneckthreshold {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) :
    (∀ j : ℕ, (∃ k ≤ j, ∃ T : GeometricSteinerTree P k, T.IsFeasible) ↔
      bottleneckValue P j ≤ P.R) ∧
    optSteinerCount P = sInf {j : ℕ | bottleneckValue P j ≤ P.R} := by
  have hiff : ∀ j : ℕ, (∃ k ≤ j, ∃ T : GeometricSteinerTree P k, T.IsFeasible) ↔
      bottleneckValue P j ≤ P.R := fun j ↦ by
    constructor
    · rintro ⟨k, hk, T, hfeas⟩
      exact (bottleneckValue_le hk T).trans ((T.isFeasible_iff_bottleneck_le).mp hfeas)
    · intro hle
      obtain ⟨k, hk, T, hT⟩ := exists_optimal_bottleneck_tree hn P j
      exact ⟨k, hk, T, (T.isFeasible_iff_bottleneck_le).mpr (by linarith)⟩
  refine ⟨hiff, ?_⟩
  obtain ⟨Topt, hopt_feas⟩ := exists_optimal_geometricSteinerTree P hn
  have hmem_opt : optSteinerCount P ∈ {j : ℕ | bottleneckValue P j ≤ P.R} :=
    (hiff (optSteinerCount P)).mp ⟨optSteinerCount P, le_rfl, Topt, hopt_feas⟩
  refine le_antisymm ?_ (Nat.sInf_le hmem_opt)
  refine le_csInf ⟨optSteinerCount P, hmem_opt⟩ ?_
  intro j hj
  obtain ⟨k, hk, T, hfeas⟩ := (hiff j).mpr hj
  exact (optSteinerCount_le T hfeas).trans hk

private theorem castSteinerTree_isFeasible {n k₁ k₂ : ℕ} {P : TerminalInstance n} (h : k₁ = k₂)
    (T : GeometricSteinerTree P k₁) (hT : T.IsFeasible) : (castSteinerTree h T).IsFeasible := by
  rw [GeometricSteinerTree.isFeasible_iff_bottleneck_le, bottleneck_castSteinerTree]
  exact (T.isFeasible_iff_bottleneck_le).mp hT

private theorem sigma_eq_rec {α : Type*} {F : α → Type*} {a b : α} (h : a = b) (x : F a) :
    (⟨a, x⟩ : Σ k, F k) = ⟨b, h ▸ x⟩ := by
  subst h; rfl

private theorem isFeasible_eq_rec {n k₁ k₂ : ℕ} {P : TerminalInstance n} (h : k₁ = k₂)
    (T : GeometricSteinerTree P k₁) (hT : T.IsFeasible) : (h ▸ T).IsFeasible := by
  subst h; exact hT

/-- Zero-Steiner-point connectivity characterization (`main.tex:644`): `optSteinerCount P = 0`
iff `thresholdGraph P` is connected, and any spanning tree of `thresholdGraph P` gives an
explicit feasible `GeometricSteinerTree P 0`. -/
theorem optSteinerCount_eq_zero_iff_connected {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) :
    optSteinerCount P = 0 ↔ (thresholdGraph P).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  constructor
  · intro h0
    obtain ⟨T, hfeas⟩ := exists_optimal_geometricSteinerTree P hn
    let T0 : GeometricSteinerTree P 0 := castSteinerTree h0 T
    have hfeas0 : T0.IsFeasible := castSteinerTree_isFeasible h0 T hfeas
    have hti : ∀ v : Fin n, T0.coord v = P.pos v := fun v ↦ by
      have h := T0.coord_terminal v
      have hcast : Fin.castAdd 0 v = v := Fin.ext rfl
      rwa [hcast] at h
    have hsub : T0.graph ≤ thresholdGraph P := fun i j hij ↦
      ⟨T0.graph.ne_of_adj hij, by
        have hlen := (T0.isFeasible_iff).mp hfeas0 i j hij
        rwa [hti i, hti j] at hlen⟩
    exact T0.isTree.connected.mono hsub
  · intro hconn
    obtain ⟨H, hH_le, hH_tree⟩ := hconn.exists_isTree_le
    let T : GeometricSteinerTree P 0 :=
      { graph := H
        isTree := hH_tree
        coord := P.pos
        coord_terminal := fun _ ↦ rfl }
    have hfeas : T.IsFeasible := (T.isFeasible_iff).mpr fun i j hij ↦ (hH_le hij).2
    exact Nat.eq_zero_of_le_zero (optSteinerCount_le T hfeas)

/-! ## Hybrid Computation Model, Theorem 19 (`thmbandyapadhyay`), and Theorem 20 (`thmhybrid`) -/

/-- Hybrid operation signature extending `CompOp` with the Bottleneck Steiner Tree primitive of
Bandyapadhyay et al. (2024) (**Theorem 19**, `thmbandyapadhyay`, `main.tex:620–626`). -/
inductive HybridOp : Type → Type where
  /-- Charge `c` unit-cost scalar/arithmetic/integer/matrix operations. -/
  | unitStep (c : ℕ) : HybridOp Unit
  /-- Exact polynomial minimization over a compact `BasicClosedSemialgSet (r + m)` (Theorem 2). -/
  | semialgMin {r m : ℕ} (S : BasicClosedSemialgSet (r + m)) (hcomp : IsCompact S.carrier)
      (f : MvPolynomial (Fin r) ℝ) : HybridOp (Option (ℝ × (Fin r → ℝ) × (Fin m → ℝ)))
  /-- Exact linear / quadratic minimization (`deg f ≤ 2`) over a compact set `C ⊆ ℝ^r`. -/
  | convexMinPoly {r : ℕ} (C : Set (Fin r → ℝ)) (hcomp : IsCompact C)
      (f : MvPolynomial (Fin r) ℝ) (hdeg : f.totalDegree ≤ 2) (costA : ℕ) :
      HybridOp (Option (ℝ × (Fin r → ℝ)))
  /-- Exact shortest nonzero lattice vector under a well-centered symmetric convex norm
  (Theorem 3). -/
  | generalNormSVP {r : ℕ} (hr : 1 ≤ r) (M : Matrix (Fin r) (Fin r) ℝ) (hM : IsUnit M.det)
      (K : WellCenteredBody r) (memCost : ℕ) : HybridOp (Fin r → ℤ)
  /-- Exact Bottleneck Steiner Tree with budget at most `j` Steiner points
  (**Theorem 19**, `thmbandyapadhyay`, cost `j^{O(j)} n^{O(1)}`). -/
  | bottleneckSteiner {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) (j : ℕ) :
      HybridOp (Σ k : Fin (j + 1), GeometricSteinerTree P k.val)

/-- Embed a base `CompOp` operation into `HybridOp`. -/
def liftCompOp : {ι : Type} → CompOp ι → HybridOp ι
  | _, .unitStep c => .unitStep c
  | _, .semialgMin S hcomp f => .semialgMin S hcomp f
  | _, .convexMinPoly C hcomp f hdeg costA => .convexMinPoly C hcomp f hdeg costA
  | _, .generalNormSVP hr M hM K memCost => .generalNormSVP hr M hM K memCost

/-- Unconditional honest mathematical interpreter for `HybridOp` under standard Lean axioms. -/
noncomputable def hybridInterp : {ι : Type} → HybridOp ι → ι
  | _, .unitStep c => compInterp (.unitStep c)
  | _, .semialgMin S hcomp f => compInterp (.semialgMin S hcomp f)
  | _, .convexMinPoly C hcomp f hdeg costA => compInterp (.convexMinPoly C hcomp f hdeg costA)
  | _, .generalNormSVP hr M hM K memCost => compInterp (.generalNormSVP hr M hM K memCost)
  | _, .bottleneckSteiner hn P j =>
      let h := exists_optimal_bottleneck_tree hn P j
      let k := Classical.choose h
      let hk := (Classical.choose_spec h).1
      let T := Classical.choose (Classical.choose_spec h).2
      ⟨⟨k, Nat.lt_succ_of_le hk⟩, T⟩

/-- Operation-cost weight for `HybridOp`, parameterized by arbitrary asymptotic constants
`cBPR, cDV` (for `CompOp`) and `cBST, cBSTn` (for Bandyapadhyay et al. `j^{O(j)} n^{O(1)}`). -/
noncomputable def hybridWeight (cBPR cDV cBST cBSTn : ℕ) : {ι : Type} → HybridOp ι → ℕ
  | _, .unitStep c => compWeight cBPR cDV (.unitStep c)
  | _, .semialgMin S hcomp f => compWeight cBPR cDV (.semialgMin S hcomp f)
  | _, .convexMinPoly C hcomp f hdeg costA =>
      compWeight cBPR cDV (.convexMinPoly C hcomp f hdeg costA)
  | _, .generalNormSVP hr M hM K memCost =>
      compWeight cBPR cDV (.generalNormSVP hr M hM K memCost)
  | _, @HybridOp.bottleneckSteiner n _ _ j =>
      (j + 1) ^ (cBST * (j + 1)) * (n + 1) ^ cBSTn

private theorem liftCompOp_interp {ι : Type} (op : CompOp ι) :
    hybridInterp (liftCompOp op) = compInterp op := by
  cases op <;> rfl

private theorem liftCompOp_weight (cBPR cDV cBST cBSTn : ℕ) {ι : Type} (op : CompOp ι) :
    hybridWeight cBPR cDV cBST cBSTn (liftCompOp op) = compWeight cBPR cDV op := by
  cases op <;> rfl

/-- Lift any `FreeM CompOp α` program into `FreeM HybridOp α`, preserving evaluation and cost. -/
def liftCompProg {α : Type} (p : FreeM CompOp α) : FreeM HybridOp α :=
  p.liftM (fun op ↦ FreeM.lift (liftCompOp op))

/-- Lifting a `CompOp` program into `HybridOp` preserves evaluation and cost verbatim. -/
theorem liftCompProg_spec {α : Type} (cBPR cDV cBST cBSTn : ℕ) (p : FreeM CompOp α) :
    (liftCompProg p).eval hybridInterp = p.eval compInterp ∧
    (liftCompProg p).cost hybridInterp (hybridWeight cBPR cDV cBST cBSTn) =
      p.cost compInterp (compWeight cBPR cDV) := by
  induction p using FreeM.induction with
  | pure a =>
    simp [liftCompProg, FreeM.liftM_pure]
  | lift_bind op cont ih =>
    have hbind : (FreeM.lift op).bind cont = FreeM.lift op >>= cont := rfl
    rw [hbind]
    simp only [liftCompProg, FreeM.liftM_lift_bind, FreeM.eval_bind, FreeM.eval_lift,
      FreeM.cost_bind, FreeM.cost_lift, liftCompOp_interp, liftCompOp_weight]
    have hih := ih (compInterp op)
    exact ⟨hih.1, congrArg (compWeight cBPR cDV op + ·) hih.2⟩

/-- **Theorem 19 (`thmbandyapadhyay`, `main.tex:620–626`)**: Bottleneck Steiner Tree program
computing an explicit tree with at most `j` Steiner points attaining `β_j(P)` in
`j^{O(j)} n^{O(1)}` time for any fixed `p ∈ ℚ_{≥ 1} ∪ {∞}`. -/
noncomputable def bottleneckSteinerProg {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) (j : ℕ) :
    FreeM HybridOp (Σ k : Fin (j + 1), GeometricSteinerTree P k.val) :=
  FreeM.lift (.bottleneckSteiner hn P j)

/-- Correctness and `j^{O(j)} n^{O(1)}` cost of `bottleneckSteinerProg` (**Theorem 19**,
`thmbandyapadhyay`). -/
theorem thmbandyapadhyay {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) (j : ℕ)
    (cBPR cDV cBST cBSTn : ℕ) :
    let res := (bottleneckSteinerProg hn P j).eval hybridInterp
    res.2.bottleneck = bottleneckValue P j ∧
      (bottleneckSteinerProg hn P j).cost hybridInterp (hybridWeight cBPR cDV cBST cBSTn) =
        (j + 1) ^ (cBST * (j + 1)) * (n + 1) ^ cBSTn := by
  have hspec := Classical.choose_spec (Classical.choose_spec
    (exists_optimal_bottleneck_tree hn P j)).2
  exact ⟨hspec, rfl⟩

/-- Parameterized sequential budget search (`j = start, start + 1, ...`) stopping at the first
budget where `β_j(P) ≤ R` (`main.tex:644–647`). -/
private noncomputable def bottleneckSearchLoop {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) :
    (start rem : ℕ) → FreeM HybridOp (Option (Σ k : ℕ, GeometricSteinerTree P k))
  | _, 0 => pure none
  | start, rem + 1 => do
    let res ← bottleneckSteinerProg hn P start
    if res.2.bottleneck ≤ P.R then
      pure (some ⟨res.1.val, res.2⟩)
    else
      bottleneckSearchLoop hn P (start + 1) rem

private theorem bottleneckSearchLoop_spec {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n)
    (cBPR cDV cBST cBSTn : ℕ) :
    ∀ (rem start : ℕ), start ≤ optSteinerCount P → optSteinerCount P < start + rem →
      (∃ T : GeometricSteinerTree P (optSteinerCount P),
        (bottleneckSearchLoop hn P start rem).eval hybridInterp = some ⟨optSteinerCount P, T⟩ ∧
        T.IsFeasible) ∧
      (bottleneckSearchLoop hn P start rem).cost hybridInterp (hybridWeight cBPR cDV cBST cBSTn) ≤
        (optSteinerCount P + 1 - start) *
          ((optSteinerCount P + 1) ^ (cBST * (optSteinerCount P + 1)) * (n + 1) ^ cBSTn)
  | 0, start, hlo, hhi => by omega
  | rem + 1, start, hlo, hhi => by
    simp only [bottleneckSearchLoop, FreeM.eval_bind, FreeM.cost_bind]
    have hbst := thmbandyapadhyay hn P start cBPR cDV cBST cBSTn
    set res := (bottleneckSteinerProg hn P start).eval hybridInterp
    have hlem18 := (lembottleneckthreshold hn P).1 start
    by_cases hle : res.2.bottleneck ≤ P.R
    · simp only [hle, ↓reduceIte, FreeM.eval_pure, FreeM.cost_pure, add_zero]
      have hfeas : res.2.IsFeasible := (res.2.isFeasible_iff_bottleneck_le).mpr hle
      have hk_ge : optSteinerCount P ≤ res.1.val := optSteinerCount_le res.2 hfeas
      have hk_le : res.1.val ≤ start := Nat.lt_succ_iff.mp res.1.isLt
      have hstart_eq : start = optSteinerCount P := by omega
      have hres_k : res.1.val = optSteinerCount P := by omega
      let Tcast : GeometricSteinerTree P (optSteinerCount P) := hres_k ▸ res.2
      have hsig_eq : (⟨res.1.val, res.2⟩ : Σ k : ℕ, GeometricSteinerTree P k) =
          ⟨optSteinerCount P, Tcast⟩ :=
        sigma_eq_rec hres_k res.2
      refine ⟨⟨Tcast, by rw [hsig_eq], isFeasible_eq_rec hres_k res.2 hfeas⟩, ?_⟩
      rw [hbst.2, hstart_eq]
      have h1 : optSteinerCount P + 1 - optSteinerCount P = 1 := by omega
      rw [h1, one_mul]
    · simp only [hle, ↓reduceIte]
      have hnot_eq : start ≠ optSteinerCount P := by
        intro heq
        subst heq
        obtain ⟨Topt, hopt_feas⟩ := exists_optimal_geometricSteinerTree P hn
        have hβ_le : bottleneckValue P (optSteinerCount P) ≤ P.R :=
          hlem18.mp ⟨optSteinerCount P, le_rfl, Topt, hopt_feas⟩
        exact hle (by rw [hbst.1]; exact hβ_le)
      have ih := bottleneckSearchLoop_spec hn P cBPR cDV cBST cBSTn rem (start + 1)
        (by omega) (by omega)
      refine ⟨ih.1, ?_⟩
      have hterm_le : (start + 1) ^ (cBST * (start + 1)) * (n + 1) ^ cBSTn ≤
          (optSteinerCount P + 1) ^ (cBST * (optSteinerCount P + 1)) * (n + 1) ^ cBSTn := by
        refine Nat.mul_le_mul_right _ ?_
        calc (start + 1) ^ (cBST * (start + 1))
            ≤ (optSteinerCount P + 1) ^ (cBST * (start + 1)) :=
              Nat.pow_le_pow_left (by omega) _
          _ ≤ (optSteinerCount P + 1) ^ (cBST * (optSteinerCount P + 1)) :=
              Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left cBST (by omega))
      have hmul : (optSteinerCount P + 1 - start) *
            ((optSteinerCount P + 1) ^ (cBST * (optSteinerCount P + 1)) * (n + 1) ^ cBSTn) =
          ((optSteinerCount P + 1) ^ (cBST * (optSteinerCount P + 1)) * (n + 1) ^ cBSTn) +
          (optSteinerCount P + 1 - (start + 1)) *
            ((optSteinerCount P + 1) ^ (cBST * (optSteinerCount P + 1)) * (n + 1) ^ cBSTn) := by
        have hsub : optSteinerCount P + 1 - start = (optSteinerCount P + 1 - (start + 1)) + 1 := by
          omega
        rw [hsub, add_mul, one_mul, add_comm]
      rw [hbst.2]
      linarith [ih.2]

/-- Parameterized bottleneck-search algorithm (`main.tex:643–647`): first tests connectivity of
`thresholdGraph P` in polynomial time (`k = 0` case), then queries `bottleneckSteinerProg` for
`j = 1, 2, ..., k*`, returning an explicit feasible STP-MSPBEL optimum in `k^{O(k)} n^{O(1)}`
(and polynomial time `n^2 + 1` when `k = 0`). -/
noncomputable def paramExplicitProg {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n) :
    FreeM HybridOp (Σ k : ℕ, GeometricSteinerTree P k) := by
  classical
  exact do
    let _ ← FreeM.lift (.unitStep (n ^ 2 + 1))
    if hconn : (thresholdGraph P).Connected then
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      let htree := hconn.exists_isTree_le
      let H := Classical.choose htree
      let hH := Classical.choose_spec htree
      let T0 : GeometricSteinerTree P 0 :=
        { graph := H
          isTree := hH.2
          coord := P.pos
          coord_terminal := fun _ ↦ rfl }
      pure ⟨0, T0⟩
    else
      let res ← bottleneckSearchLoop hn P 1 (optSteinerCount P)
      match res with
      | some pair => pure pair
      | none =>
        let hT0 := exists_zero_steiner_tree P hn
        pure ⟨0, Classical.choose hT0⟩

/-- Correctness and `k^{O(k)} n^{O(1)}` (polynomial for `k = 0`) cost of `paramExplicitProg`. -/
theorem paramExplicitProg_spec {n : ℕ} (hn : 1 ≤ n) (P : TerminalInstance n)
    (cBPR cDV cBST cBSTn : ℕ) :
    let res := (paramExplicitProg hn P).eval hybridInterp
    (res.1 = optSteinerCount P ∧ res.2.IsFeasible ∧ res.2.HasDistinctCoords) ∧
      (optSteinerCount P = 0 →
        (paramExplicitProg hn P).cost hybridInterp (hybridWeight cBPR cDV cBST cBSTn) =
          n ^ 2 + 1) ∧
      (1 ≤ optSteinerCount P →
        (paramExplicitProg hn P).cost hybridInterp (hybridWeight cBPR cDV cBST cBSTn) ≤
          (n ^ 2 + 1) + optSteinerCount P *
            ((optSteinerCount P + 1) ^ (cBST * (optSteinerCount P + 1)) * (n + 1) ^ cBSTn)) := by
  classical
  dsimp only
  by_cases hconn : (thresholdGraph P).Connected
  · have hopt0 : optSteinerCount P = 0 := (optSteinerCount_eq_zero_iff_connected hn P).mpr hconn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hH := Classical.choose_spec hconn.exists_isTree_le
    let T0 : GeometricSteinerTree P 0 :=
      { graph := Classical.choose hconn.exists_isTree_le
        isTree := hH.2
        coord := P.pos
        coord_terminal := fun _ ↦ rfl }
    have hfeas : T0.IsFeasible := (T0.isFeasible_iff).mpr fun i j hij ↦ (hH.1 hij).2
    have hres_eq : (paramExplicitProg hn P).eval hybridInterp = ⟨0, T0⟩ := by
      unfold paramExplicitProg
      simp only [FreeM.eval_bind, hconn, ↓reduceDIte, FreeM.eval_pure]
      rfl
    have hcost_eq :
        (paramExplicitProg hn P).cost hybridInterp (hybridWeight cBPR cDV cBST cBSTn) =
          n ^ 2 + 1 := by
      unfold paramExplicitProg
      simp only [FreeM.cost_bind, FreeM.cost_lift, hybridWeight, compWeight_unitStep, hconn,
        ↓reduceDIte, FreeM.cost_pure, add_zero]
    rw [hres_eq, hcost_eq]
    exact ⟨⟨hopt0.symm, hfeas, hasDistinctCoords_of_optimal hn T0 hfeas hopt0.symm⟩,
      fun _ ↦ rfl, fun h1 ↦ by omega⟩
  · have hopt_pos : 1 ≤ optSteinerCount P := by
      by_contra h0
      have hk0 : optSteinerCount P = 0 := by omega
      exact hconn ((optSteinerCount_eq_zero_iff_connected hn P).mp hk0)
    have hloop := bottleneckSearchLoop_spec hn P cBPR cDV cBST cBSTn (optSteinerCount P) 1
      hopt_pos (by omega)
    obtain ⟨⟨T, hloop_eval, hT_feas⟩, hloop_cost⟩ := hloop
    have hres_eq : (paramExplicitProg hn P).eval hybridInterp = ⟨optSteinerCount P, T⟩ := by
      unfold paramExplicitProg
      simp only [FreeM.eval_bind, hconn, ↓reduceDIte, hloop_eval, FreeM.eval_pure]
    have hcost_le :
        (paramExplicitProg hn P).cost hybridInterp (hybridWeight cBPR cDV cBST cBSTn) ≤
          (n ^ 2 + 1) + optSteinerCount P *
            ((optSteinerCount P + 1) ^ (cBST * (optSteinerCount P + 1)) * (n + 1) ^ cBSTn) := by
      unfold paramExplicitProg
      simp only [FreeM.cost_bind, FreeM.cost_lift, hybridWeight, compWeight_unitStep, hconn,
        ↓reduceDIte, hloop_eval, FreeM.cost_pure, add_zero]
      have hsub : optSteinerCount P + 1 - 1 = optSteinerCount P := by omega
      rw [hsub] at hloop_cost
      omega
    rw [hres_eq]
    exact ⟨⟨rfl, hT_feas, hasDistinctCoords_of_optimal hn T hT_feas rfl⟩,
      fun h0 ↦ by omega, fun _ ↦ hcost_le⟩

/-- **Theorem 20 (`thmhybrid`, `main.tex:627–650`)**: For every fixed metric
`m ∈ ℚ_{≥ 1} ∪ {∞}` and universal asymptotic constants `cBPR, cDV, cBST, cBSTn`:
1. The optimum value `k = optSteinerCount P` is computed deterministically in
   `min {n^{O(n)}, k^{O(k)} n^{O(1)}}` (polynomial in `n` when `k = 0`).
2. An optimal implicit representation is computed in `n^{O(n)}` time (for `n ≥ 3`).
3. An explicit feasible optimum with strictly distinct coordinates is computed in
   `min {n^{O(n)} + O(n + k), k^{O(k)} n^{O(1)}}` (polynomial in `n` when `k = 0`). -/
theorem thmhybrid (m : LpMetricParam) (cBPR cDV cBST cBSTn : ℕ) :
    ∃ (C_n C_k C_poly C_rep : ℕ),
      ∀ (n : ℕ) (hn : 2 ≤ n) (P : TerminalInstance n), P.metric = m →
        let k := optSteinerCount P
        let implicitCost :=
          (liftCompProg (algBranchFullTopology P cBPR)).cost hybridInterp
            (hybridWeight cBPR cDV cBST cBSTn)
        let paramCost :=
          (paramExplicitProg (by omega) P).cost hybridInterp
            (hybridWeight cBPR cDV cBST cBSTn)
        -- (1) Exact value `k` via the faster of the two deterministic procedures:
        min implicitCost paramCost ≤ min (n ^ (C_n * n)) ((k + 1) ^ (C_k * k) * n ^ C_poly) ∧
        -- (2) Optimal implicit representation in `n^{O(n)}`:
        ((liftCompProg (algBranchFullTopology P cBPR)).eval hybridInterp).IsOptimal ∧
        implicitCost ≤ n ^ (C_n * n) ∧
        -- (3) Explicit feasible optimum in `min {n^{O(n)} + O(n + k), k^{O(k)} n^{O(1)}}`:
        ∃ (T1 : GeometricSteinerTree P k) (reportTime : ℕ)
          (T2 : GeometricSteinerTree P k),
          T1.IsFeasible ∧ T1.HasDistinctCoords ∧ T2.IsFeasible ∧ T2.HasDistinctCoords ∧
          min (implicitCost + reportTime) paramCost ≤
            min (n ^ (C_n * n) + C_rep * (n + k)) ((k + 1) ^ (C_k * k) * n ^ C_poly) := by
  obtain ⟨C_det, hC_det⟩ := thmdetcomplexity m cBPR cDV
  obtain ⟨C₁, C₂, hcor17⟩ := corexplicitcomplexity m cBPR cDV
  let C_n : ℕ := max C_det C₁ + 1
  refine ⟨C_n, 2 * cBST + 2, 2 * cBSTn + 4, C₂, fun n hn P hmet ↦ ?_⟩
  let k := optSteinerCount P
  have hlift := liftCompProg_spec cBPR cDV cBST cBSTn (algBranchFullTopology P cBPR)
  have hcorr := (thmcorrectness (by omega) P cBPR).1
  obtain ⟨T1, reportTime, hT1_feas, hT1_dist, hT1_cost⟩ := hcor17 n hn P hmet
  have hparam := paramExplicitProg_spec (by omega) P cBPR cDV cBST cBSTn
  set resP := (paramExplicitProg (by omega) P).eval hybridInterp
  have hk_eq : resP.1 = k := hparam.1.1
  let T2 : GeometricSteinerTree P k := castSteinerTree hk_eq resP.2
  have hT2_feas : T2.IsFeasible := castSteinerTree_isFeasible hk_eq resP.2 hparam.1.2.1
  have hT2_dist : T2.HasDistinctCoords := hasDistinctCoords_of_optimal (by omega) T2 hT2_feas rfl
  have himp_le : (liftCompProg (algBranchFullTopology P cBPR)).cost hybridInterp
      (hybridWeight cBPR cDV cBST cBSTn) ≤ n ^ (C_n * n) := by
    rw [hlift.2]
    by_cases h2 : n = 2
    · subst h2
      rw [(algBranchFullTopology_two P cBPR cDV).2]
      exact Nat.one_le_pow _ _ (by norm_num)
    · have h3 : 3 ≤ n := by omega
      exact (hC_det n h3 P hmet).trans
        (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right n (by dsimp only [C_n]; omega)))
  have hexp1_le : (liftCompProg (algBranchFullTopology P cBPR)).cost hybridInterp
      (hybridWeight cBPR cDV cBST cBSTn) + reportTime ≤ n ^ (C_n * n) + C₂ * (n + k) := by
    rw [hlift.2]
    have hpow : n ^ (C₁ * n) ≤ n ^ (C_n * n) :=
      Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right n (by dsimp only [C_n]; omega))
    linarith [hT1_cost, hpow]
  have hparam_le : (paramExplicitProg (by omega) P).cost hybridInterp
      (hybridWeight cBPR cDV cBST cBSTn) ≤
        (k + 1) ^ ((2 * cBST + 2) * k) * n ^ (2 * cBSTn + 4) := by
    have hn1_le : n + 1 ≤ n ^ 2 := by nlinarith
    have hn_pow_bst : (n + 1) ^ cBSTn ≤ n ^ (2 * cBSTn) := by
      rw [pow_mul]; exact Nat.pow_le_pow_left hn1_le cBSTn
    have hn2_1 : n ^ 2 + 1 ≤ n ^ 4 := by nlinarith
    by_cases hk0 : k = 0
    · rw [hparam.2.1 hk0, hk0, mul_zero, pow_zero, one_mul]
      exact hn2_1.trans (Nat.pow_le_pow_right (by omega) (by omega))
    · have hk1 : 1 ≤ k := by omega
      have h1 := hparam.2.2 hk1
      have hpow_k : k * (k + 1) ^ (cBST * (k + 1)) ≤ (k + 1) ^ ((2 * cBST + 2) * k) := by
        have hk_le : k ≤ (k + 1) ^ 1 := by simp
        have hexp : 1 + cBST * (k + 1) ≤ (2 * cBST + 2) * k := by nlinarith
        calc k * (k + 1) ^ (cBST * (k + 1))
            ≤ (k + 1) ^ 1 * (k + 1) ^ (cBST * (k + 1)) := Nat.mul_le_mul_right _ hk_le
          _ = (k + 1) ^ (1 + cBST * (k + 1)) := (pow_add _ _ _).symm
          _ ≤ (k + 1) ^ ((2 * cBST + 2) * k) := Nat.pow_le_pow_right (by omega) hexp
      have hge1 : 1 ≤ (k + 1) ^ ((2 * cBST + 2) * k) := Nat.one_le_pow _ _ (by omega)
      have hge1_n : 1 ≤ n ^ (2 * cBSTn) := Nat.one_le_pow _ _ (by omega)
      have hmain : (n ^ 2 + 1) + k * ((k + 1) ^ (cBST * (k + 1)) * (n + 1) ^ cBSTn) ≤
          (k + 1) ^ ((2 * cBST + 2) * k) * n ^ (2 * cBSTn + 4) := by
        have hterm1 : n ^ 2 + 1 ≤ (k + 1) ^ ((2 * cBST + 2) * k) * (n ^ (2 * cBSTn) * n ^ 3) := by
          have hprod : 1 ≤ (k + 1) ^ ((2 * cBST + 2) * k) * n ^ (2 * cBSTn) :=
            Nat.mul_le_mul hge1 hge1_n
          calc n ^ 2 + 1 ≤ n ^ 3 := by nlinarith
            _ = 1 * n ^ 3 := (one_mul _).symm
            _ ≤ ((k + 1) ^ ((2 * cBST + 2) * k) * n ^ (2 * cBSTn)) * n ^ 3 :=
                Nat.mul_le_mul_right _ hprod
            _ = (k + 1) ^ ((2 * cBST + 2) * k) * (n ^ (2 * cBSTn) * n ^ 3) := by ring
        have hterm2 : k * ((k + 1) ^ (cBST * (k + 1)) * (n + 1) ^ cBSTn) ≤
            (k + 1) ^ ((2 * cBST + 2) * k) * (n ^ (2 * cBSTn) * n ^ 3) := by
          calc k * ((k + 1) ^ (cBST * (k + 1)) * (n + 1) ^ cBSTn)
              = (k * (k + 1) ^ (cBST * (k + 1))) * (n + 1) ^ cBSTn := by ring
            _ ≤ (k + 1) ^ ((2 * cBST + 2) * k) * n ^ (2 * cBSTn) :=
                Nat.mul_le_mul hpow_k hn_pow_bst
            _ ≤ (k + 1) ^ ((2 * cBST + 2) * k) * (n ^ (2 * cBSTn) * n ^ 3) :=
                Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by positivity))
        have h2n3 : 2 * (n ^ (2 * cBSTn) * n ^ 3) ≤ n ^ (2 * cBSTn + 4) := by
          have : 2 * n ^ 3 ≤ n ^ 4 := by nlinarith
          calc 2 * (n ^ (2 * cBSTn) * n ^ 3) = n ^ (2 * cBSTn) * (2 * n ^ 3) := by ring
            _ ≤ n ^ (2 * cBSTn) * n ^ 4 := Nat.mul_le_mul_left _ this
            _ = n ^ (2 * cBSTn + 4) := (pow_add _ _ _).symm
        nlinarith
      exact h1.trans hmain
  refine ⟨min_le_min himp_le hparam_le, by rwa [hlift.1], himp_le,
    T1, reportTime, T2, hT1_feas, hT1_dist, hT2_feas, hT2_dist, min_le_min hexp1_le hparam_le⟩

/-! ## Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

/-- Non-collinear `3`-terminal witness instance `P = {(0,0), (2,0), (0,2)}` with edge bound `R = 1`
under any fixed `L_p` metric `m` (`p ∈ ℚ_{≥ 1} ∪ {∞}`). -/
def witnessTriangleInstance (m : LpMetricParam) : TerminalInstance 3 where
  metric := m
  pos := fun i ↦
    match i with
    | ⟨0, _⟩ => ![0, 0]
    | ⟨1, _⟩ => ![2, 0]
    | ⟨2, _⟩ => ![0, 2]
  pos_injective := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  R := 1
  R_pos := one_pos

/-- Joint non-vacuity witness for **Theorems 14, 15, 16, and 20** across Euclidean (`L₂`),
Manhattan (`L₁`), Chebyshev (`L_∞`), and fractional (`L_{3/2}`) metrics: every pairwise terminal
distance exceeds `R = 1`, so `optSteinerCount ≥ 1` (strictly non-degenerate) and Algorithm 1
produces an optimal implicit representation and explicit optimal tree with distinct coordinates. -/
theorem witness_triangle_nondegenerate (m : LpMetricParam) (cBPR : ℕ) :
    let P := witnessTriangleInstance m
    1 ≤ optSteinerCount P ∧
      ((algBranchFullTopology P cBPR).eval compInterp).IsOptimal ∧
      ∃ T : GeometricSteinerTree P (optSteinerCount P),
        T.IsFeasible ∧ T.HasDistinctCoords := by
  intro P
  have hnot_conn : ¬(thresholdGraph P).Connected := by
    intro hconn
    have hreach := hconn ⟨0, by omega⟩ ⟨1, by omega⟩
    obtain ⟨w⟩ := hreach
    cases w with
    | @cons _ v _ hadj _ =>
      have hlen : lpNorm m (P.pos ⟨0, by omega⟩ - P.pos v) ≤ 1 := hadj.2
      fin_cases v
      · exact hadj.1 rfl
      · have hsub : P.pos ⟨0, by omega⟩ - P.pos ⟨1, by omega⟩ = ![-2, 0] := by
          ext k; fin_cases k <;> simp [P, witnessTriangleInstance]
        have hc := abs_apply_le_lpNorm m ![-2, 0] 0
        norm_num at hc
        change lpNorm m (P.pos ⟨0, by omega⟩ - P.pos ⟨1, by omega⟩) ≤ 1 at hlen
        rw [hsub] at hlen
        linarith
      · have hsub : P.pos ⟨0, by omega⟩ - P.pos ⟨2, by omega⟩ = ![0, -2] := by
          ext k; fin_cases k <;> simp [P, witnessTriangleInstance]
        have hc := abs_apply_le_lpNorm m ![0, -2] 1
        norm_num at hc
        change lpNorm m (P.pos ⟨0, by omega⟩ - P.pos ⟨2, by omega⟩) ≤ 1 at hlen
        rw [hsub] at hlen
        linarith
  have hk_pos : 1 ≤ optSteinerCount P := by
    by_contra h0
    have hk0 : optSteinerCount P = 0 := by omega
    exact hnot_conn ((optSteinerCount_eq_zero_iff_connected (by omega) P).mp hk0)
  have hcorr := (thmcorrectness (by omega) P cBPR).1
  obtain ⟨T, hT_feas⟩ := exists_optimal_geometricSteinerTree P (by omega)
  exact ⟨hk_pos, hcorr, T, hT_feas, hasDistinctCoords_of_optimal (by omega) T hT_feas rfl⟩

/-- Concrete `2`-dimensional full-dimensional compact convex body `[0, 2]²` with explicit center
`(1, 1)`, inner ball radius `1`, outer ball radius `2`, and integer point `(1, 1) ∈ C ∩ ℤ²`,
serving as an unconditional non-degenerate joint-hypothesis witness for **Lemmas 21–23** and
**Theorem 4** (`thmconvexintegerfeas`). -/
theorem witness_convex_int_feas_nondegenerate (costA cBPR cDV : ℕ) :
    let C : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 2
    let c : Fin 2 → ℝ := fun _ ↦ 1
    ∃ (hcomp : IsCompact C) (hconv : Convex ℝ C) (hball : C ⊆ euclidBall c 2),
      (interior C).Nonempty ∧
      (∃ z : Fin 2 → ℤ,
        (convexIntFeasProg 2 C hcomp hconv c 2 (by norm_num) hball costA).eval compInterp =
          some z ∧ (fun i ↦ (z i : ℝ)) ∈ C) := by
  intro C c
  have hcomp : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hconv : Convex ℝ C := convex_pi fun _ _ ↦ convex_Icc 0 2
  have hball : C ⊆ euclidBall c 2 := by
    intro x hx
    rw [mem_euclidBall_iff]
    have hsq : (euclidNorm (x - c)) ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [euclidNorm_sq, Fin.sum_univ_two]
      have h0 : x 0 ∈ Set.Icc (0 : ℝ) 2 := hx 0 (Set.mem_univ 0)
      have h1 : x 1 ∈ Set.Icc (0 : ℝ) 2 := hx 1 (Set.mem_univ 1)
      have h0' : (x 0 - 1) ^ 2 ≤ 1 := by nlinarith [h0.1, h0.2]
      have h1' : (x 1 - 1) ^ 2 ≤ 1 := by nlinarith [h1.1, h1.2]
      simp only [c, Pi.sub_apply]
      linarith
    nlinarith [euclidNorm_nonneg (x - c)]
  have hint : (interior C).Nonempty := by
    refine ⟨c, interior_maximal ?_ Metric.isOpen_ball
      (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))⟩
    intro x hx i _
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hi : |x i - 1| < 1 := lt_of_le_of_lt (norm_le_pi_norm (x - c) i) hx
    rw [abs_lt] at hi
    exact ⟨by linarith, by linarith⟩
  have hfeas := thmconvexintegerfeas 2 C hcomp hconv c 2 (by norm_num) hball costA cBPR cDV
  refine ⟨hcomp, hconv, hball, hint, ?_⟩
  cases hres :
      (convexIntFeasProg 2 C hcomp hconv c 2 (by norm_num) hball costA).eval compInterp with
  | none =>
    rw [hres] at hfeas
    have hc_mem : (fun _ : Fin 2 ↦ ((1 : ℤ) : ℝ)) ∈ C := fun _ _ ↦ by norm_num
    exact absurd hc_mem (hfeas.1 (fun _ ↦ 1))
  | some z =>
    rw [hres] at hfeas
    exact ⟨z, rfl, hfeas.1⟩

end Papers.arxiv_2608_00795
