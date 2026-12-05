module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Floris Geerts, Rihan Hai,
   Alfons Laarman, Joon Hyung Lee, Guillermo A. Pérez, "Quadratic Sums-of-Powers for
   Fixed-Parameter Tractable Quantum-Circuit Simulation", arXiv:2605.29944,
   https://arxiv.org/abs/2605.29944. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_29944.CircuitSop

/-!
# Realizing Arbitrary Graphs as SOP Variable Graphs (Section 5, Lemma 3)

This module formalizes Lemma 3 (`lem:realize-any-graph`) of arXiv:2605.29944: every finite simple
graph `Γ = (W, F)` is realized as the SOP variable graph `G_{C_Γ}` of an explicit `{H, CZ}` circuit
`C_Γ` on `|W|` qubits with `2 |W| + |F|` gates.

## Main definitions

* `realizeCircuit r Γ`: constructs an `{H, CZ}` circuit `C_Γ` on `|W|` qubits by applying a layer
  of `H` gates on every qubit, a `CZ` gate for every edge of `Γ`, and a second layer of `H` gates
  on every qubit.

## Main results

* `realizeCircuit_isHCZ`: `realizeCircuit r Γ` uses only `{H, CZ}` gates.
* `realizeCircuit_length`: `(realizeCircuit r Γ).length = 2 * |W| + |E(Γ)|`.
* `realizeCircuit_hadamardDepth`, `realizeCircuit_boundaryCompatible`: every wire has Hadamard
  depth `2`, so every input-output basis pair `(y, z)` is boundary-compatible.
* `realizeCircuit_sopVariableGraph_iso` (Lemma 3, `lem:realize-any-graph`):
  `sopVariableGraph (realizeCircuit r Γ) ≃g Γ`.
-/

public section

namespace Papers.arxiv_2605_29944

section RealizeGraph

/-- Auxiliary list of `CZ` gates for a finite list of graph edges on `Fin n`, choosing an ordered
endpoint pair via `Quot.out` for each edge. -/
private noncomputable def czLayerOfEdges {r n : ℕ} (H : SimpleGraph (Fin n))
    (edges : List (Sym2 (Fin n))) (hmem : ∀ e ∈ edges, e ∈ H.edgeSet) :
    List (HDiagCZGate r n) :=
  edges.attach.map fun ⟨e, he⟩ ↦
    let p := e.out
    have hp : s(p.1, p.2) = e := Quot.out_eq e
    have hadj : H.Adj p.1 p.2 := by
      have h1 : e ∈ H.edgeSet := hmem e he
      rw [← hp] at h1
      exact h1
    HDiagCZGate.cz p.1 p.2 hadj.ne

private theorem length_czLayerOfEdges {r n : ℕ} (H : SimpleGraph (Fin n))
    (edges : List (Sym2 (Fin n))) (hmem : ∀ e ∈ edges, e ∈ H.edgeSet) :
    (czLayerOfEdges (r := r) H edges hmem).length = edges.length := by
  simp [czLayerOfEdges]

private theorem hadamardDepthBefore_le_depth {r n : ℕ} (C : HDiagCZCircuit r n) (a : Fin n)
    (k : ℕ) : HDiagCZCircuit.hadamardDepthBefore C a k ≤ HDiagCZCircuit.hadamardDepth C a := by
  rw [HDiagCZCircuit.hadamardDepth_eq]
  by_cases hk : k ≤ C.length
  · exact HDiagCZCircuit.hadamardDepthBefore_mono C a hk
  · rw [HDiagCZCircuit.hadamardDepthBefore_eq_card, HDiagCZCircuit.hadamardDepthBefore_eq_card]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨i.isLt, hi.2⟩

private theorem hadamardDepth_append {r n : ℕ} (C₁ C₂ : HDiagCZCircuit r n) (a : Fin n) :
    HDiagCZCircuit.hadamardDepth (C₁ ++ C₂) a =
      HDiagCZCircuit.hadamardDepth C₁ a + HDiagCZCircuit.hadamardDepth C₂ a := by
  induction C₁ with
  | nil => simp [HDiagCZCircuit.hadamardDepth_nil]
  | cons g gs ih =>
    simp only [List.cons_append, HDiagCZCircuit.hadamardDepth_cons, ih]
    omega

private theorem hadamardDepthBefore_append_left {r n : ℕ} (C₁ C₂ : HDiagCZCircuit r n)
    (a : Fin n) {k : ℕ} (hk : k ≤ C₁.length) :
    HDiagCZCircuit.hadamardDepthBefore (C₁ ++ C₂) a k =
      HDiagCZCircuit.hadamardDepthBefore C₁ a k := by
  induction C₁ generalizing k with
  | nil =>
    have hk0 : k = 0 := by simpa using hk
    subst hk0; simp
  | cons g gs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.cons_append, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
      rw [ih (by simpa using hk)]

private theorem hadamardDepthBefore_append_right {r n : ℕ} (C₁ C₂ : HDiagCZCircuit r n)
    (a : Fin n) (k : ℕ) :
    HDiagCZCircuit.hadamardDepthBefore (C₁ ++ C₂) a (C₁.length + k) =
      HDiagCZCircuit.hadamardDepth C₁ a + HDiagCZCircuit.hadamardDepthBefore C₂ a k := by
  induction C₁ with
  | nil => simp [HDiagCZCircuit.hadamardDepth_nil]
  | cons g gs ih =>
    simp only [List.cons_append, List.length_cons, HDiagCZCircuit.hadamardDepth_cons]
    have hrew : gs.length + 1 + k = (gs.length + k) + 1 := by omega
    rw [hrew, HDiagCZCircuit.hadamardDepthBefore_cons_succ, ih]
    omega

private theorem hadamardDepth_czLayerOfEdges {r n : ℕ} (H : SimpleGraph (Fin n))
    (edges : List (Sym2 (Fin n))) (hmem : ∀ e ∈ edges, e ∈ H.edgeSet) (a : Fin n) :
    HDiagCZCircuit.hadamardDepth (czLayerOfEdges (r := r) H edges hmem) a = 0 := by
  suffices h : ∀ (L : List (HDiagCZGate r n)), (∀ g ∈ L, g.isHadamardOn a = false) →
      HDiagCZCircuit.hadamardDepth L a = 0 by
    apply h
    intro g hg
    simp only [czLayerOfEdges, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hg
    rcases hg with ⟨_, _, rfl⟩
    simp
  intro L hL
  induction L with
  | nil => simp [HDiagCZCircuit.hadamardDepth_nil]
  | cons g gs ih =>
    simp only [HDiagCZCircuit.hadamardDepth_cons, hL g (by simp), Bool.false_eq_true, ↓reduceIte,
      zero_add]
    exact ih fun g' hg' ↦ hL g' (by simp [hg'])

private theorem hadamardDepthBefore_czLayerOfEdges {r n : ℕ} (H : SimpleGraph (Fin n))
    (edges : List (Sym2 (Fin n))) (hmem : ∀ e ∈ edges, e ∈ H.edgeSet) (a : Fin n) (k : ℕ) :
    HDiagCZCircuit.hadamardDepthBefore (czLayerOfEdges (r := r) H edges hmem) a k = 0 := by
  have hle := hadamardDepthBefore_le_depth (czLayerOfEdges (r := r) H edges hmem) a k
  rw [hadamardDepth_czLayerOfEdges] at hle
  omega

private theorem hadamardDepth_hadamardLayer {r n : ℕ} (a : Fin n) :
    HDiagCZCircuit.hadamardDepth ((List.finRange n).map (HDiagCZGate.hadamard (r := r))) a = 1 := by
  have hcount : ∀ (L : List (Fin n)),
      HDiagCZCircuit.hadamardDepth (L.map (HDiagCZGate.hadamard (r := r))) a = L.count a := by
    intro L
    induction L with
    | nil => simp [HDiagCZCircuit.hadamardDepth_nil]
    | cons x xs ih =>
      rw [List.map_cons, HDiagCZCircuit.hadamardDepth_cons, ih, List.count_cons]
      simp only [HDiagCZGate.isHadamardOn_hadamard, beq_iff_eq]
      by_cases hxa : x = a
      · subst hxa; simp [add_comm]
      · simp [hxa]
  rw [hcount, List.Nodup.count (List.nodup_finRange n)]
  simp

private theorem hadamardDepthBefore_hadamardLayer_eq_zero {r n : ℕ} (a : Fin n)
    {k : ℕ} (hk : k ≤ a.val) :
    HDiagCZCircuit.hadamardDepthBefore
      ((List.finRange n).map (HDiagCZGate.hadamard (r := r))) a k = 0 := by
  have htake : ∀ (L : List (Fin n)) (m : ℕ), (∀ x ∈ L.take m, x ≠ a) →
      HDiagCZCircuit.hadamardDepthBefore (L.map (HDiagCZGate.hadamard (r := r))) a m = 0 := by
    intro L
    induction L with
    | nil => intro m _; simp [HDiagCZCircuit.hadamardDepthBefore_nil]
    | cons x xs ih =>
      intro m hmem
      cases m with
      | zero => simp
      | succ m' =>
        rw [List.map_cons, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
        have hx : x ≠ a := hmem x (by simp)
        have hxs : ∀ y ∈ xs.take m', y ≠ a := fun y hy ↦ hmem y (by simp [hy])
        rw [ih m' hxs]
        simp [hx]
  apply htake
  intro x hx
  rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
  rw [List.getElem_take, List.getElem_finRange]
  have hjm : j < k := by
    rw [List.length_take, List.length_finRange] at hj
    omega
  intro heq
  have := congrArg Fin.val heq
  simp at this
  omega

private theorem hadamardDepthBefore_hadamardLayer_eq_one {r n : ℕ} (a : Fin n)
    {k : ℕ} (hk : a.val < k) :
    HDiagCZCircuit.hadamardDepthBefore
      ((List.finRange n).map (HDiagCZGate.hadamard (r := r))) a k = 1 := by
  have hle : HDiagCZCircuit.hadamardDepthBefore
      ((List.finRange n).map (HDiagCZGate.hadamard (r := r))) a k ≤ 1 := by
    simpa [hadamardDepth_hadamardLayer] using
      hadamardDepthBefore_le_depth
        ((List.finRange n).map (HDiagCZGate.hadamard (r := r))) a k
  have hge : 1 ≤ HDiagCZCircuit.hadamardDepthBefore
      ((List.finRange n).map (HDiagCZGate.hadamard (r := r))) a k := by
    have hstep : ∀ (L : List (Fin n)) (m : ℕ), a ∈ L.take m →
        1 ≤ HDiagCZCircuit.hadamardDepthBefore (L.map (HDiagCZGate.hadamard (r := r))) a m := by
      intro L
      induction L with
      | nil => intro m h; simp at h
      | cons x xs ih =>
        intro m h
        cases m with
        | zero => simp at h
        | succ m' =>
          rw [List.map_cons, HDiagCZCircuit.hadamardDepthBefore_cons_succ]
          simp only [List.take_succ_cons, List.mem_cons] at h
          rcases h with rfl | hmem
          · simp
          · have := ih m' hmem; omega
    apply hstep
    rw [List.mem_iff_getElem]
    refine ⟨a.val, ?_, ?_⟩
    · rw [List.length_take, List.length_finRange]; have := a.isLt; omega
    · rw [List.getElem_take, List.getElem_finRange]; simp
  omega

/-- **Lemma 3 (`lem:realize-any-graph`) construction**: given any finite simple graph `Γ = (W, F)`,
construct the `{H, CZ}` circuit `C_Γ` on `|W|` qubits consisting of:
1. one `H` gate on every qubit,
2. one `CZ` gate for every edge `{u, v} ∈ F`, and
3. one final `H` gate on every qubit. -/
noncomputable def realizeCircuit (r : ℕ) {W : Type*} [Fintype W] (Γ : SimpleGraph W) :
    HDiagCZCircuit r (Fintype.card W) := by
  classical
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let H : SimpleGraph (Fin (Fintype.card W)) := Γ.map eW.toEmbedding
  let edges : List (Sym2 (Fin (Fintype.card W))) := H.edgeFinset.toList
  have hmem : ∀ e ∈ edges, e ∈ H.edgeSet := fun e he ↦
    H.mem_edgeFinset.mp (Finset.mem_toList.mp he)
  exact ((List.finRange (Fintype.card W)).map HDiagCZGate.hadamard) ++
    czLayerOfEdges H edges hmem ++
    ((List.finRange (Fintype.card W)).map HDiagCZGate.hadamard)

/-- `realizeCircuit r Γ` uses only `{H, CZ}` gates (Lemma 3). -/
theorem realizeCircuit_isHCZ (r : ℕ) {W : Type*} [Fintype W] (Γ : SimpleGraph W) :
    (realizeCircuit r Γ).IsHCZ := by
  classical
  rw [HDiagCZCircuit.isHCZ_iff]
  intro g hg
  unfold realizeCircuit at hg
  simp only [List.mem_append, List.mem_map, List.mem_finRange, true_and] at hg
  rcases hg with (⟨a, rfl⟩ | hcz) | ⟨a, rfl⟩
  · simp
  · simp only [czLayerOfEdges, List.mem_map, List.mem_attach, true_and, Subtype.exists] at hcz
    rcases hcz with ⟨_, _, rfl⟩
    simp
  · simp

/-- `realizeCircuit r Γ` has exact gate count `2 * |W| + |E(Γ)|` (Lemma 3). -/
theorem realizeCircuit_length (r : ℕ) {W : Type*} [Fintype W] (Γ : SimpleGraph W)
    [Fintype Γ.edgeSet] :
    (realizeCircuit r Γ).length = 2 * Fintype.card W + Γ.edgeFinset.card := by
  classical
  unfold realizeCircuit
  simp only [List.length_append, List.length_map, List.length_finRange, length_czLayerOfEdges,
    Finset.length_toList]
  let eW : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  have hcard : (Γ.map eW.toEmbedding).edgeFinset.card = Γ.edgeFinset.card := by
    let iso : Γ ≃g Γ.map eW.toEmbedding :=
      { toEquiv := eW
        map_rel_iff' := fun {a b} ↦ by
          simp only [SimpleGraph.map_adj, Equiv.toEmbedding_apply, eW.injective.eq_iff]
          exact ⟨fun ⟨a', b', h, ha, hb⟩ ↦ ha ▸ hb ▸ h, fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩ }
    refine Finset.card_bij (fun e _ ↦ Sym2.map eW.symm e) ?_ ?_ ?_
    · intro e he
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at huv ⊢
      exact (iso.map_rel_iff.mp (by simpa [iso] using huv))
    · intro e₁ _ e₂ _ heq
      exact Sym2.map.injective eW.symm.injective heq
    · intro e he
      refine Sym2.ind (fun u v huv ↦ ?_) e he
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at huv
      refine ⟨s(eW u, eW v), ?_, by simp⟩
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      exact iso.map_rel_iff.mpr huv
  rw [hcard]
  omega

/-- Every wire of `realizeCircuit r Γ` has Hadamard depth `2`. -/
theorem realizeCircuit_hadamardDepth (r : ℕ) {W : Type*} [Fintype W] (Γ : SimpleGraph W)
    (a : Fin (Fintype.card W)) :
    (realizeCircuit r Γ).hadamardDepth a = 2 := by
  classical
  unfold realizeCircuit
  rw [hadamardDepth_append, hadamardDepth_append, hadamardDepth_hadamardLayer,
    hadamardDepth_czLayerOfEdges]

/-- Every input-output pair `(y, z)` is boundary-compatible with `realizeCircuit r Γ`. -/
theorem realizeCircuit_boundaryCompatible (r : ℕ) {W : Type*} [Fintype W] (Γ : SimpleGraph W)
    (y z : Fin (Fintype.card W) → Bool) :
    BoundaryCompatible (realizeCircuit r Γ) y z := by
  rw [boundaryCompatible_iff]
  intro a h0
  rw [realizeCircuit_hadamardDepth] at h0
  omega

/-- **Lemma 3 (`lem:realize-any-graph`)**: for every finite simple graph `Γ = (W, F)`, the SOP
variable graph of `realizeCircuit r Γ` is isomorphic to `Γ`. -/
noncomputable def realizeCircuit_sopVariableGraph_iso (r : ℕ) {W : Type*} [Fintype W]
    (Γ : SimpleGraph W) :
    sopVariableGraph (realizeCircuit r Γ) ≃g Γ := by
  classical
  let n := Fintype.card W
  let eW : W ≃ Fin n := Fintype.equivFin W
  let H : SimpleGraph (Fin n) := Γ.map eW.toEmbedding
  have hH_adj : ∀ a b : Fin n, H.Adj a b ↔ Γ.Adj (eW.symm a) (eW.symm b) := fun a b ↦ by
    simp only [H, SimpleGraph.map_adj, Equiv.toEmbedding_apply]
    constructor
    · rintro ⟨u, v, huv, rfl, rfl⟩; simpa using huv
    · intro h; exact ⟨eW.symm a, eW.symm b, h, eW.apply_symm_apply a, eW.apply_symm_apply b⟩
  let edges : List (Sym2 (Fin n)) := H.edgeFinset.toList
  have hmem : ∀ e ∈ edges, e ∈ H.edgeSet := fun e he ↦
    H.mem_edgeFinset.mp (Finset.mem_toList.mp he)
  let L1 : List (HDiagCZGate r n) := (List.finRange n).map HDiagCZGate.hadamard
  let L2 : List (HDiagCZGate r n) := czLayerOfEdges H edges hmem
  let L3 : List (HDiagCZGate r n) := (List.finRange n).map HDiagCZGate.hadamard
  have hC_eq : realizeCircuit r Γ = L1 ++ L2 ++ L3 := rfl
  have hL1_len : L1.length = n := by simp [L1]
  have hL2_len : L2.length = edges.length := length_czLayerOfEdges H edges hmem
  have hL12_len : (L1 ++ L2).length = n + edges.length := by
    rw [List.length_append, hL1_len, hL2_len]
  have hL123_len : (L1 ++ L2 ++ L3).length = n + edges.length + n := by
    rw [List.length_append, hL12_len, hL1_len]
  have hlenC : (realizeCircuit r Γ).length = n + edges.length + n := by
    rw [hC_eq, hL123_len]
  refine
    { toFun := fun v ↦ eW.symm v.wire
      invFun := fun w ↦ ⟨eW w, 1, le_rfl, by rw [realizeCircuit_hadamardDepth]; omega⟩
      left_inv := fun v ↦ by
        have h1 := v.one_le_seg
        have h2 := v.seg_lt
        rw [realizeCircuit_hadamardDepth] at h2
        exact FreeSegmentVar.ext (by simp) (by dsimp only; omega)
      right_inv := fun w ↦ by simp
      map_rel_iff' := fun {u v} ↦ ?_ }
  change Γ.Adj (eW.symm u.wire) (eW.symm v.wire) ↔ (sopVariableGraph (realizeCircuit r Γ)).Adj u v
  have hu_seg : u.seg = 1 := by
    have h1 := u.one_le_seg; have h2 := u.seg_lt
    rw [realizeCircuit_hadamardDepth] at h2; omega
  have hv_seg : v.seg = 1 := by
    have h1 := v.one_le_seg; have h2 := v.seg_lt
    rw [realizeCircuit_hadamardDepth] at h2; omega
  rw [sopVariableGraph_adj_iff, ← hH_adj]
  -- Evaluate `crossMultiplicity`: only the `CZ` layer `L2` can cross two free segments, and each
  -- edge of `H` appears at most once in the nodup list `edges`.
  have hmult : crossMultiplicity (realizeCircuit r Γ) u v =
      if H.Adj u.wire v.wire then 1 else 0 := by
    rw [crossMultiplicity_eq_card]
    let S : Finset (Fin (realizeCircuit r Γ).length) :=
      Finset.univ.filter fun i ↦ gateCrosses (realizeCircuit r Γ) i u v
    have hcard_eq : (Finset.univ.filter (fun i : Fin (realizeCircuit r Γ).length ↦
        gateCrosses (realizeCircuit r Γ) i u v)).card = S.card := by
      congr 1
    rw [hcard_eq]
    -- Characterize membership in `S`: `i` must lie in `L2` (`n ≤ i < n + edges.length`) with
    -- corresponding edge equal to `s(u.wire, v.wire)`.
    have hmem_S : ∀ i : Fin (realizeCircuit r Γ).length,
        i ∈ S ↔ ∃ (j : Fin edges.length),
          i.val = n + j.val ∧ edges.get j = s(u.wire, v.wire) := by
      intro i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi1 : i.val < n
      · -- Layer 1: `.hadamard a` at index `i.val`, `segBeforeGate` has `seg = 0`.
        have hget : (realizeCircuit r Γ).get i = HDiagCZGate.hadamard ⟨i.val, hi1⟩ := by
          rw [List.get_eq_getElem]
          have h1 : (realizeCircuit r Γ)[i.val]'i.isLt = (L1 ++ L2 ++ L3)[i.val]'(by omega) := rfl
          rw [h1, List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
          simp [L1]
        have hbef0 : (segBeforeGate (realizeCircuit r Γ) ⟨i.val, hi1⟩ i).seg = 0 := by
          rw [segBeforeGate_seg]
          change HDiagCZCircuit.hadamardDepthBefore (L1 ++ L2 ++ L3) ⟨i.val, hi1⟩ i.val = 0
          rw [List.append_assoc, hadamardDepthBefore_append_left L1 (L2 ++ L3) _ (by omega)]
          exact hadamardDepthBefore_hadamardLayer_eq_zero ⟨i.val, hi1⟩ le_rfl
        have hnot : ¬ gateCrosses (realizeCircuit r Γ) i u v := by
          rw [gateCrosses_of_hadamard hget]
          rintro (⟨h1, _⟩ | ⟨h1, _⟩)
          · have hseg := congrArg SegmentVar.seg h1
            rw [hbef0, FreeSegmentVar.toSegmentVar_seg] at hseg; omega
          · have hseg := congrArg SegmentVar.seg h1
            rw [hbef0, FreeSegmentVar.toSegmentVar_seg] at hseg; omega
        constructor
        · exact fun h ↦ (hnot h).elim
        · rintro ⟨j, hj, _⟩; omega
      · by_cases hi2 : i.val < n + edges.length
        · -- Layer 2: `.cz p.1 p.2 _` at `j = i.val - n`.
          let j : Fin edges.length := ⟨i.val - n, by omega⟩
          have hij : i.val = n + j.val := by dsimp [j]; omega
          have hadj_j : H.Adj (edges.get j).out.1 (edges.get j).out.2 := by
            have hm : edges.get j ∈ H.edgeSet := hmem _ (List.get_mem _ _)
            rw [← Quot.out_eq (edges.get j)] at hm
            exact hm
          have hget : (realizeCircuit r Γ).get i =
              HDiagCZGate.cz (edges.get j).out.1 (edges.get j).out.2 hadj_j.ne := by
            rw [List.get_eq_getElem]
            have h1 : (realizeCircuit r Γ)[i.val]'i.isLt = (L1 ++ L2 ++ L3)[i.val]'(by omega) := rfl
            rw [h1, List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp only [hL1_len, L2, czLayerOfEdges, List.getElem_map, List.getElem_attach]
            rfl
          have hbef_one : ∀ a : Fin n, (segBeforeGate (realizeCircuit r Γ) a i).seg = 1 := by
            intro a
            rw [segBeforeGate_seg]
            change HDiagCZCircuit.hadamardDepthBefore (L1 ++ L2 ++ L3) a i.val = 1
            rw [List.append_assoc,
              show i.val = L1.length + j.val by omega,
              hadamardDepthBefore_append_right L1 (L2 ++ L3) a j.val,
              hadamardDepth_hadamardLayer,
              hadamardDepthBefore_append_left L2 L3 a (by omega),
              hadamardDepthBefore_czLayerOfEdges, add_zero]
          constructor
          · intro hcr
            rw [gateCrosses_of_cz hget] at hcr
            refine ⟨j, hij, ?_⟩
            rw [← Quot.out_eq (edges.get j), Sym2.eq_iff]
            rcases hcr with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              exact ⟨by simpa [segBeforeGate_wire] using congrArg SegmentVar.wire h1,
                by simpa [segBeforeGate_wire] using congrArg SegmentVar.wire h2⟩
            · right
              exact ⟨by simpa [segBeforeGate_wire] using congrArg SegmentVar.wire h1,
                by simpa [segBeforeGate_wire] using congrArg SegmentVar.wire h2⟩
          · rintro ⟨j', hj', hedge⟩
            have hjj' : j' = j := Fin.ext (by omega)
            subst hjj'
            rw [gateCrosses_of_cz hget]
            rw [← Quot.out_eq (edges.get j), Sym2.eq_iff] at hedge
            rcases hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · left
              exact ⟨SegmentVar.ext
                (by rw [segBeforeGate_wire, FreeSegmentVar.toSegmentVar_wire]; exact h1)
                (by rw [hbef_one, FreeSegmentVar.toSegmentVar_seg]; exact hu_seg.symm),
                SegmentVar.ext
                (by rw [segBeforeGate_wire, FreeSegmentVar.toSegmentVar_wire]; exact h2)
                (by rw [hbef_one, FreeSegmentVar.toSegmentVar_seg]; exact hv_seg.symm)⟩
            · right
              exact ⟨SegmentVar.ext
                (by rw [segBeforeGate_wire, FreeSegmentVar.toSegmentVar_wire]; exact h1)
                (by rw [hbef_one, FreeSegmentVar.toSegmentVar_seg]; exact hv_seg.symm),
                SegmentVar.ext
                (by rw [segBeforeGate_wire, FreeSegmentVar.toSegmentVar_wire]; exact h2)
                (by rw [hbef_one, FreeSegmentVar.toSegmentVar_seg]; exact hu_seg.symm)⟩
        · -- Layer 3: `.hadamard m`, `segAfterGate` has `seg = 2`.
          let m : Fin n := ⟨i.val - (n + edges.length), by omega⟩
          have hget : (realizeCircuit r Γ).get i = HDiagCZGate.hadamard m := by
            rw [List.get_eq_getElem]
            have h1 : (realizeCircuit r Γ)[i.val]'i.isLt = (L1 ++ L2 ++ L3)[i.val]'(by omega) := rfl
            rw [h1, List.getElem_append_right (by omega)]
            simp [L3, m, hL12_len]
          have haft2 : (segAfterGate (realizeCircuit r Γ) m i).seg = 2 := by
            rw [segAfterGate_seg]
            change HDiagCZCircuit.hadamardDepthBefore (L1 ++ L2 ++ L3) m (i.val + 1) = 2
            rw [show i.val + 1 = (L1 ++ L2).length + (m.val + 1) by dsimp [m]; omega,
              hadamardDepthBefore_append_right (L1 ++ L2) L3 m (m.val + 1),
              hadamardDepth_append, hadamardDepth_hadamardLayer, hadamardDepth_czLayerOfEdges,
              hadamardDepthBefore_hadamardLayer_eq_one m (by omega)]
          have hnot : ¬ gateCrosses (realizeCircuit r Γ) i u v := by
            rw [gateCrosses_of_hadamard hget]
            rintro (⟨_, h2⟩ | ⟨_, h2⟩)
            · have hseg := congrArg SegmentVar.seg h2
              rw [haft2, FreeSegmentVar.toSegmentVar_seg] at hseg; omega
            · have hseg := congrArg SegmentVar.seg h2
              rw [haft2, FreeSegmentVar.toSegmentVar_seg] at hseg; omega
          constructor
          · exact fun h ↦ (hnot h).elim
          · rintro ⟨j, hj, _⟩; omega
    by_cases hadj : H.Adj u.wire v.wire
    · simp only [hadj, ↓reduceIte]
      have hmem_e : s(u.wire, v.wire) ∈ edges := Finset.mem_toList.mpr (H.mem_edgeFinset.mpr hadj)
      rcases List.mem_iff_get.mp hmem_e with ⟨j₀, hj₀⟩
      let i₀ : Fin (realizeCircuit r Γ).length := ⟨n + j₀.val, by omega⟩
      have hS_eq : S = {i₀} := by
        ext i
        rw [hmem_S, Finset.mem_singleton]
        constructor
        · rintro ⟨j, hij, hj⟩
          have hnodup : edges.Nodup := Finset.nodup_toList H.edgeFinset
          have hjj : j = j₀ := (List.nodup_iff_injective_get.mp hnodup) (hj.trans hj₀.symm)
          exact Fin.ext (by simp [i₀, hij, hjj])
        · rintro rfl
          exact ⟨j₀, rfl, hj₀⟩
      rw [hS_eq, Finset.card_singleton]
    · simp only [hadj, ↓reduceIte]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rcases (hmem_S i).mp hi with ⟨j, _, hj⟩
      have hme : s(u.wire, v.wire) ∈ H.edgeSet := hj ▸ hmem _ (List.get_mem _ _)
      exact hadj hme
  rw [hmult]
  by_cases h : H.Adj u.wire v.wire <;> simp [h]

end RealizeGraph

end Papers.arxiv_2605_29944

end
