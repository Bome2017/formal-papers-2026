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

public import Papers.arxiv_2605_29944.CircuitDefs

/-!
# Tensor-Network Minor and Contraction-Complexity Bounds (Lemma 1)

This module formalizes Section 3.2 (`sec:treewidth`) of arXiv:2605.29944:

## Main results

* `minorBranchSet`, `isMinorModel_sopVariableGraph_tensorLineGraph`,
  `isMinor_sopVariableGraph_tensorLineGraph` (Lemma 1, `lem:sop-minor-line`): for every circuit `C`
  over `{H, D_{α,β}, CZ}` (in particular over `{H, T, CZ}`), the SOP variable graph `G_C` is a
  minor of the tensor-network line graph `L(N_C)`.
* `treewidth_sopVariableGraph_le_contractionComplexity` (Lemma 1, `lem:sop-minor-line`):
  `tw(G_C) ≤ tw(L(N_C)) = cc(N_C)`.
* `multigraphToSimple`, `treewidth_lineGraph_le_maxArity_mul`,
  `tensorNetworkGraph_arity_le_four`: bounded-arity tensor-network treewidth comparison
  `tw(L(N)) ≤ Δ * (tw(N) + 1) - 1` (Section 3.2, Table 1), with `Δ = 4` for circuits.
-/

public section

namespace Papers.arxiv_2605_29944

open scoped Graph

/-! ### 1. Lemma 1 (`lem:sop-minor-line`): `G_C` is a Minor of `L(N_C)` -/

section MinorOfLineGraph

variable {r n : ℕ}

/-- A bond's segment index equals the Hadamard depth immediately after `b.src`. -/
private theorem segmentIndex_eq_hadamardDepthBefore_src_succ {C : HDiagCZCircuit r n}
    (b : CircuitBond C) :
    b.segmentIndex = C.hadamardDepthBefore b.wire (b.src.val + 1) := by
  rw [CircuitBond.segmentIndex_eq, HDiagCZCircuit.hadamardDepthBefore_eq_card,
    HDiagCZCircuit.hadamardDepthBefore_eq_card]
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hk_lt, hkH⟩
    refine ⟨?_, hkH⟩
    by_contra hge
    have hgt : b.src < k := Fin.lt_def.mpr (by omega)
    exact b.no_between k hgt (Fin.lt_def.mpr hk_lt) (HDiagCZGate.actsOn_of_isHadamardOn hkH)
  · rintro ⟨hk_lt, hkH⟩
    exact ⟨Nat.lt_of_lt_of_le hk_lt b.src_lt_dst, hkH⟩

/-- Existence of the minimal gate strictly after `p` acting on wire `a`. -/
private theorem exists_next_bond {C : HDiagCZCircuit r n} {a : Fin n} {p q : Fin C.length}
    (hp : (C.get p).actsOn a) (hq : (C.get q).actsOn a) (hpq : p < q) :
    ∃ b : CircuitBond C, b.wire = a ∧ b.src = p ∧ b.dst ≤ q := by
  let S : Finset (Fin C.length) := Finset.univ.filter fun k ↦ p < k ∧ (C.get k).actsOn a
  have hS : S.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hq⟩⟩
  let d := S.min' hS
  have hd_props := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hd_le_q : d ≤ q := Finset.min'_le S q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hq⟩)
  refine ⟨⟨a, p, d, hd_props.1, hp, hd_props.2, fun k hpk hkd hkact ↦ ?_⟩, rfl, rfl, hd_le_q⟩
  have hdk : d ≤ k := Finset.min'_le S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpk, hkact⟩)
  exact not_lt_of_ge hdk hkd

/-- Existence of the maximal gate strictly before `q` acting on wire `a`. -/
private theorem exists_prev_bond {C : HDiagCZCircuit r n} {a : Fin n} {p q : Fin C.length}
    (hp : (C.get p).actsOn a) (hq : (C.get q).actsOn a) (hpq : p < q) :
    ∃ b : CircuitBond C, b.wire = a ∧ p ≤ b.src ∧ b.dst = q := by
  let S : Finset (Fin C.length) := Finset.univ.filter fun k ↦ k < q ∧ (C.get k).actsOn a
  have hS : S.Nonempty := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hp⟩⟩
  let s := S.max' hS
  have hs_props := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hp_le_s : p ≤ s := Finset.le_max' S p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq, hp⟩)
  refine ⟨⟨a, s, q, hs_props.1, hs_props.2, hq, fun k hsk hkq hkact ↦ ?_⟩, rfl, hp_le_s, rfl⟩
  have hks : k ≤ s := Finset.le_max' S k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkq, hkact⟩)
  exact not_lt_of_ge hks hsk

/-- If `C.hadamardDepthBefore a k < C.hadamardDepthBefore a m`, there exists a Hadamard gate on
wire `a` at some position `i` with `k ≤ i < m`. -/
private theorem exists_hadamard_between {C : HDiagCZCircuit r n} {a : Fin n} {k m : ℕ}
    (hlt : C.hadamardDepthBefore a k < C.hadamardDepthBefore a m) :
    ∃ i : Fin C.length, k ≤ i.val ∧ i.val < m ∧ (C.get i).isHadamardOn a := by
  by_contra hno
  push Not at hno
  have hle : C.hadamardDepthBefore a m ≤ C.hadamardDepthBefore a k := by
    rw [HDiagCZCircuit.hadamardDepthBefore_eq_card, HDiagCZCircuit.hadamardDepthBefore_eq_card]
    refine Finset.card_le_card fun i hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    refine ⟨?_, hi.2⟩
    by_contra hge
    exact hno i (by omega) hi.1 hi.2
  omega

/-- The branch set `B(v) ⊆ E(N_C)` of a free segment variable `v : FreeSegmentVar C` in `L(N_C)`:
all internal bonds lying on wire `v.wire` in segment `v.seg` (Step 1 of Lemma 1). -/
def minorBranchSet (C : HDiagCZCircuit r n) (v : FreeSegmentVar C) :
    Set E(tensorNetworkGraph C) :=
  {e : E(tensorNetworkGraph C) | e.1.wire = v.wire ∧ e.1.segmentIndex = v.seg}

/-- Every branch set `minorBranchSet C v` is nonempty (Step 1 of Lemma 1). -/
private theorem minorBranchSet_nonempty (C : HDiagCZCircuit r n) (v : FreeSegmentVar C) :
    (minorBranchSet C v).Nonempty := by
  have hreach : ∀ m ≤ C.length, v.seg ≤ C.hadamardDepthBefore v.wire m →
      ∃ p : Fin C.length, p.val < m ∧ (C.get p).isHadamardOn v.wire ∧
        C.hadamardDepthBefore v.wire (p.val + 1) = v.seg := by
    intro m
    induction m with
    | zero => intro _ h; simp at h; have := v.one_le_seg; omega
    | succ m ih =>
      intro hm hge
      let pm : Fin C.length := ⟨m, hm⟩
      by_cases hprev : v.seg ≤ C.hadamardDepthBefore v.wire m
      · obtain ⟨p, hp, hH, hEq⟩ := ih (Nat.le_of_lt hm) hprev
        exact ⟨p, Nat.lt_succ_of_lt hp, hH, hEq⟩
      · have hstep := C.hadamardDepthBefore_succ v.wire pm
        have hpm : pm.val = m := rfl
        rw [hpm] at hstep
        by_cases hH : (C.get pm).isHadamardOn v.wire
        · refine ⟨pm, Nat.lt_succ_self m, hH, ?_⟩
          simp only [hH, ↓reduceIte] at hstep
          change C.hadamardDepthBefore v.wire (m + 1) = v.seg
          omega
        · simp only [hH, ↓reduceIte, add_zero] at hstep; omega
  obtain ⟨p, _, hpH, hp_seg⟩ := hreach C.length le_rfl
    (by rw [← HDiagCZCircuit.hadamardDepth_eq]; exact Nat.le_of_lt v.seg_lt)
  have hlt_right : C.hadamardDepthBefore v.wire (p.val + 1) <
      C.hadamardDepthBefore v.wire C.length := by
    rw [hp_seg, ← HDiagCZCircuit.hadamardDepth_eq]; exact v.seg_lt
  obtain ⟨q, hqp, _, hqH⟩ := exists_hadamard_between hlt_right
  obtain ⟨b, hbw, hbs, _⟩ := exists_next_bond (HDiagCZGate.actsOn_of_isHadamardOn hpH)
    (HDiagCZGate.actsOn_of_isHadamardOn hqH) (Fin.mk_lt_mk.mpr (by omega))
  refine ⟨⟨b, mem_edgeSet_tensorNetworkGraph C b⟩, hbw, ?_⟩
  rw [segmentIndex_eq_hadamardDepthBefore_src_succ, hbw, hbs, hp_seg]

/-- **Lemma 1 (`lem:sop-minor-line`, minor model)**: the branch sets `minorBranchSet C` form a
valid connected minor model of `G_C` inside `L(N_C)`. -/
theorem isMinorModel_sopVariableGraph_tensorLineGraph (C : HDiagCZCircuit r n) :
    SimpleGraph.IsMinorModel (sopVariableGraph C) (tensorLineGraph C) (minorBranchSet C) := by
  refine (SimpleGraph.isMinorModel_iff _ _ _).mpr ⟨minorBranchSet_nonempty C, ?_, ?_, ?_⟩
  · -- 2. Every branch set `B(v)` induces a connected subgraph of `L(N_C)`.
    intro v
    have hreach_le : ∀ d : ℕ, ∀ (e₁ e₂ : minorBranchSet C v),
        e₁.1.1.src.val ≤ e₂.1.1.src.val → e₂.1.1.src.val - e₁.1.1.src.val = d →
        ((tensorLineGraph C).induce (minorBranchSet C v)).Reachable e₁ e₂ := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro e₁ e₂ hle hd
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hsrc : e₁.1.1.src = e₂.1.1.src := Fin.ext heq
          have hw : e₁.1.1.wire = e₂.1.1.wire := e₁.2.1.trans e₂.2.1.symm
          have hdst : e₁.1.1.dst = e₂.1.1.dst := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with h12 | h21
            · exact e₂.1.1.no_between e₁.1.1.dst (hsrc ▸ e₁.1.1.src_lt_dst) h12
                (hw ▸ e₁.1.1.dst_acts)
            · exact e₁.1.1.no_between e₂.1.1.dst (hsrc.symm ▸ e₂.1.1.src_lt_dst) h21
                (hw.symm ▸ e₂.1.1.dst_acts)
          have he : e₁ = e₂ := Subtype.ext (Subtype.ext (CircuitBond.ext hw hsrc hdst))
          subst he; exact SimpleGraph.Reachable.refl _
        · have hdst_le : e₁.1.1.dst ≤ e₂.1.1.src := by
            by_contra hgt
            exact e₁.1.1.no_between e₂.1.1.src hlt (lt_of_not_ge hgt)
              (e₁.2.1.trans e₂.2.1.symm ▸ e₂.1.1.src_acts)
          have hdst_lt_dst : e₁.1.1.dst < e₂.1.1.dst := lt_of_le_of_lt hdst_le e₂.1.1.src_lt_dst
          obtain ⟨b', hb'w, hb's, _⟩ := exists_next_bond e₁.1.1.dst_acts
            (e₁.2.1.trans e₂.2.1.symm ▸ e₂.1.1.dst_acts) hdst_lt_dst
          have hnotH : ¬ (C.get e₁.1.1.dst).isHadamardOn v.wire := by
            intro hH
            have h1 := C.hadamardDepthBefore_succ v.wire e₁.1.1.dst
            simp only [hH, ↓reduceIte] at h1
            have hmono := C.hadamardDepthBefore_mono v.wire
              (show e₁.1.1.dst.val + 1 ≤ e₂.1.1.dst.val from hdst_lt_dst)
            have hs1 : C.hadamardDepthBefore v.wire e₁.1.1.dst.val = v.seg := by
              rw [← e₁.2.1, ← CircuitBond.segmentIndex_eq]; exact e₁.2.2
            have hs2 : C.hadamardDepthBefore v.wire e₂.1.1.dst.val = v.seg := by
              rw [← e₂.2.1, ← CircuitBond.segmentIndex_eq]; exact e₂.2.2
            omega
          have hb'_mem : (⟨b', mem_edgeSet_tensorNetworkGraph C b'⟩ :
              E(tensorNetworkGraph C)) ∈ minorBranchSet C v := by
            refine ⟨hb'w.trans e₁.2.1, ?_⟩
            rw [segmentIndex_eq_hadamardDepthBefore_src_succ, hb'w, hb's, e₁.2.1,
              C.hadamardDepthBefore_succ]
            simp only [hnotH, ↓reduceIte, add_zero]
            rw [← e₁.2.1, ← CircuitBond.segmentIndex_eq]
            exact e₁.2.2
          let e' : minorBranchSet C v := ⟨⟨b', mem_edgeSet_tensorNetworkGraph C b'⟩, hb'_mem⟩
          have hadj : ((tensorLineGraph C).induce (minorBranchSet C v)).Adj e₁ e' := by
            change (tensorLineGraph C).Adj e₁.1 e'.1
            rw [tensorLineGraph_adj_iff]
            refine ⟨?_, e₁.1.1.dst, ?_, ?_⟩
            · intro heq
              have hs := congrArg (fun z : E(tensorNetworkGraph C) ↦ z.1.src) heq
              exact ne_of_lt e₁.1.1.src_lt_dst (hs.trans hb's)
            · exact tensorNetworkGraph_inc_iff.mpr (Or.inr rfl)
            · exact tensorNetworkGraph_inc_iff.mpr (Or.inl hb's.symm)
          have hlt_d : e₂.1.1.src.val - e'.1.1.src.val < d := by
            have hsrc_lt : e₁.1.1.src.val < e'.1.1.src.val := by
              change e₁.1.1.src.val < b'.src.val
              rw [hb's]; exact e₁.1.1.src_lt_dst
            have hle' : e'.1.1.src.val ≤ e₂.1.1.src.val := by
              change b'.src.val ≤ e₂.1.1.src.val; rw [hb's]; exact hdst_le
            omega
          exact hadj.reachable.trans
            (ih _ hlt_d e' e₂ (by change b'.src.val ≤ _; rw [hb's]; exact hdst_le) rfl)
    obtain ⟨e₀, he₀⟩ := minorBranchSet_nonempty C v
    refine (SimpleGraph.connected_iff _).mpr ⟨fun e₁ e₂ ↦ ?_, ⟨⟨e₀, he₀⟩⟩⟩
    rcases le_total e₁.1.1.src.val e₂.1.1.src.val with h | h
    · exact hreach_le _ e₁ e₂ h rfl
    · exact (hreach_le _ e₂ e₁ h rfl).symm
  · -- 3. Branch sets are pairwise disjoint.
    intro u v huv
    rw [Set.disjoint_left]
    intro e hu hv
    exact huv (FreeSegmentVar.ext (hu.1.symm.trans hv.1) (hu.2.symm.trans hv.2))
  · -- 4. Every edge of `G_C` has an edge between its branch sets in `L(N_C)`.
    intro u v hadj
    rw [sopVariableGraph_adj_iff] at hadj
    have hpos : 0 < crossMultiplicity C u v := by
      rcases hadj with ⟨k, hk⟩; omega
    rw [crossMultiplicity_eq_card] at hpos
    obtain ⟨i, hi_mem⟩ := Finset.card_pos.mp hpos
    have hcross : gateCrosses C i u v := (Finset.mem_filter.mp hi_mem).2
    have prev_in_branch : ∀ (a : Fin n) (w : FreeSegmentVar C),
        (C.get i).actsOn a → segBeforeGate C a i = w.toSegmentVar →
        ∃ e : E(tensorNetworkGraph C), e ∈ minorBranchSet C w ∧
          (tensorNetworkGraph C).Inc e.1 i ∧ e.1.dst = i := by
      intro a w hact hseg
      have hwa : a = w.wire := by simpa using congrArg SegmentVar.wire hseg
      have hsw : C.hadamardDepthBefore a i.val = w.seg := by
        simpa using congrArg SegmentVar.seg hseg
      have hlt0 : C.hadamardDepthBefore a 0 < C.hadamardDepthBefore a i.val := by
        rw [HDiagCZCircuit.hadamardDepthBefore_zero, hsw]; exact w.one_le_seg
      obtain ⟨p, _, hpi, hpH⟩ := exists_hadamard_between hlt0
      obtain ⟨b, hbw, _, hbd⟩ := exists_prev_bond (HDiagCZGate.actsOn_of_isHadamardOn hpH) hact
        (Fin.mk_lt_mk.mpr hpi)
      refine ⟨⟨b, mem_edgeSet_tensorNetworkGraph C b⟩, ⟨hbw.trans hwa, ?_⟩,
        tensorNetworkGraph_inc_iff.mpr (Or.inr hbd.symm), hbd⟩
      rw [CircuitBond.segmentIndex_eq, hbw, hbd, hsw]
    have next_in_branch : ∀ (a : Fin n) (w : FreeSegmentVar C),
        (C.get i).actsOn a → segAfterGate C a i = w.toSegmentVar →
        ∃ e : E(tensorNetworkGraph C), e ∈ minorBranchSet C w ∧
          (tensorNetworkGraph C).Inc e.1 i ∧ e.1.src = i := by
      intro a w hact hseg
      have hwa : a = w.wire := by simpa using congrArg SegmentVar.wire hseg
      have hsw : C.hadamardDepthBefore a (i.val + 1) = w.seg := by
        simpa using congrArg SegmentVar.seg hseg
      have hlt_end : C.hadamardDepthBefore a (i.val + 1) < C.hadamardDepthBefore a C.length := by
        rw [hsw, ← HDiagCZCircuit.hadamardDepth_eq, hwa]; exact w.seg_lt
      obtain ⟨q, hqi, _, hqH⟩ := exists_hadamard_between hlt_end
      obtain ⟨b, hbw, hbs, _⟩ := exists_next_bond hact (HDiagCZGate.actsOn_of_isHadamardOn hqH)
        (Fin.mk_lt_mk.mpr (by omega))
      refine ⟨⟨b, mem_edgeSet_tensorNetworkGraph C b⟩, ⟨hbw.trans hwa, ?_⟩,
        tensorNetworkGraph_inc_iff.mpr (Or.inl hbs.symm), hbs⟩
      rw [segmentIndex_eq_hadamardDepthBefore_src_succ, hbw, hbs, hsw]
    cases hget : C.get i with
    | hadamard a =>
      rw [gateCrosses_of_hadamard hget] at hcross
      have hact : (C.get i).actsOn a := by rw [hget]; simp
      rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · obtain ⟨e₁, he₁, hinc₁, hdst₁⟩ := prev_in_branch a u hact hu
        obtain ⟨e₂, he₂, hinc₂, hsrc₂⟩ := next_in_branch a v hact hv
        refine ⟨e₁, he₁, e₂, he₂, tensorLineGraph_adj_iff.mpr ⟨?_, i, hinc₁, hinc₂⟩⟩
        intro heq
        have hs := congrArg (fun z : E(tensorNetworkGraph C) ↦ z.1.src) heq
        have hlt := e₁.1.src_lt_dst
        rw [hdst₁, ← hsrc₂, ← hs] at hlt
        exact lt_irrefl _ hlt
      · obtain ⟨e₁, he₁, hinc₁, hdst₁⟩ := prev_in_branch a v hact hv
        obtain ⟨e₂, he₂, hinc₂, hsrc₂⟩ := next_in_branch a u hact hu
        refine ⟨e₂, he₂, e₁, he₁, tensorLineGraph_adj_iff.mpr ⟨?_, i, hinc₂, hinc₁⟩⟩
        intro heq
        have hs := congrArg (fun z : E(tensorNetworkGraph C) ↦ z.1.src) heq
        have hlt := e₁.1.src_lt_dst
        rw [hdst₁, ← hsrc₂, hs] at hlt
        exact lt_irrefl _ hlt
    | diag _ _ _ _ =>
      exact (not_gateCrosses_of_diag hget u v hcross).elim
    | cz a b hne =>
      rw [gateCrosses_of_cz hget] at hcross
      have hact_a : (C.get i).actsOn a := by rw [hget]; simp
      have hact_b : (C.get i).actsOn b := by rw [hget]; simp
      rcases hcross with ⟨hu, hv⟩ | ⟨hv, hu⟩
      · obtain ⟨e₁, he₁, hinc₁, _⟩ := prev_in_branch a u hact_a hu
        obtain ⟨e₂, he₂, hinc₂, _⟩ := prev_in_branch b v hact_b hv
        refine ⟨e₁, he₁, e₂, he₂, tensorLineGraph_adj_iff.mpr ⟨?_, i, hinc₁, hinc₂⟩⟩
        intro heq
        have huw : u.wire = a := by simpa using (congrArg SegmentVar.wire hu).symm
        have hvw : v.wire = b := by simpa using (congrArg SegmentVar.wire hv).symm
        have hw1 : e₁.1.wire = a := he₁.1.trans huw
        have hw2 : e₂.1.wire = b := he₂.1.trans hvw
        exact hne (hw1.symm.trans
          ((congrArg (fun z : E(tensorNetworkGraph C) ↦ z.1.wire) heq).trans hw2))
      · obtain ⟨e₁, he₁, hinc₁, _⟩ := prev_in_branch a v hact_a hv
        obtain ⟨e₂, he₂, hinc₂, _⟩ := prev_in_branch b u hact_b hu
        refine ⟨e₂, he₂, e₁, he₁, tensorLineGraph_adj_iff.mpr ⟨?_, i, hinc₂, hinc₁⟩⟩
        intro heq
        have hvw : v.wire = a := by simpa using (congrArg SegmentVar.wire hv).symm
        have huw : u.wire = b := by simpa using (congrArg SegmentVar.wire hu).symm
        have hw1 : e₁.1.wire = a := he₁.1.trans hvw
        have hw2 : e₂.1.wire = b := he₂.1.trans huw
        exact hne (hw1.symm.trans
          ((congrArg (fun z : E(tensorNetworkGraph C) ↦ z.1.wire) heq.symm).trans hw2))

/-- **Lemma 1 (`lem:sop-minor-line`, minor statement)**: For every circuit `C` over
`{H, D_{α,β}, CZ}` (in particular over `{H, T, CZ}`), `G_C` is a minor of `L(N_C)`. -/
theorem isMinor_sopVariableGraph_tensorLineGraph (C : HDiagCZCircuit r n) :
    SimpleGraph.IsMinor (sopVariableGraph C) (tensorLineGraph C) :=
  ⟨minorBranchSet C, isMinorModel_sopVariableGraph_tensorLineGraph C⟩

/-- **Lemma 1 (`lem:sop-minor-line`, treewidth bound)**: For every circuit `C` over
`{H, D_{α,β}, CZ}` (in particular over `{H, T, CZ}`),
`tw(G_C) ≤ tw(L(N_C)) = cc(N_C)`. -/
theorem treewidth_sopVariableGraph_le_contractionComplexity (C : HDiagCZCircuit r n) :
    (sopVariableGraph C).treewidth ≤ contractionComplexity C := by
  rw [contractionComplexity_eq]
  exact (isMinor_sopVariableGraph_tensorLineGraph C).treewidth_le

end MinorOfLineGraph

/-! ### 2. Bounded-Arity Tensor-Network Treewidth Bound (Section 3.2, Table 1) -/

section BoundedArityLineGraph

/-- Underlying simple graph of a multigraph `N : Graph α β` on `V(N)`. -/
def multigraphToSimple {α β : Type*} (N : Graph α β) : SimpleGraph V(N) where
  Adj u v := u ≠ v ∧ N.Adj u.1 v.1
  symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, hadj.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- **Bounded-arity line-graph treewidth bound** (Section 3.2, Table 1): if every vertex of a
finite multigraph `N` is incident to at most `Δ` edges, then
`tw(L(N)) ≤ Δ * (tw(N) + 1) - 1`. -/
theorem treewidth_lineGraph_le_maxArity_mul {α β : Type*} (N : Graph α β)
    [Finite V(N)] [Finite E(N)] (Δ : ℕ)
    (hΔ : ∀ v : V(N), (Subtype.val ⁻¹' N.incidenceSet v.1 : Set E(N)).ncard ≤ Δ) :
    N.lineGraph.treewidth ≤ Δ * ((multigraphToSimple N).treewidth + 1) - 1 := by
  classical
  let G := multigraphToSimple N
  obtain ⟨m, T, X, hTD, hbags⟩ := G.hasTreewidthLe_treewidth
  let Y : Fin m → Set E(N) := fun t ↦ {e : E(N) | ∃ v ∈ X t, N.Inc e.1 v.1}
  rw [SimpleGraph.treewidth_le_iff]
  refine ⟨m, T, Y, ⟨hTD.isTree, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · ext e
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Y, Set.mem_ofPred_eq]
    obtain ⟨u, _, huv⟩ := (N.edge_mem_iff_exists_isLink e.1).mp e.2
    have hu : u ∈ V(N) := N.left_mem_of_isLink huv
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨u, hu⟩
    exact ⟨t, ⟨u, hu⟩, ht, ⟨_, huv⟩⟩
  · intro e₁ e₂ hadj
    rw [Graph.lineGraph_adj] at hadj
    obtain ⟨_, x, hx1, hx2⟩ := hadj
    have hxV : x ∈ V(N) := hx1.vertex_mem
    obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨x, hxV⟩
    exact ⟨t, ⟨⟨x, hxV⟩, ht, hx1⟩, ⟨⟨x, hxV⟩, ht, hx2⟩⟩
  · intro e
    obtain ⟨u, v, huv⟩ := (N.edge_mem_iff_exists_isLink e.1).mp e.2
    have huV : u ∈ V(N) := N.left_mem_of_isLink huv
    have hvV : v ∈ V(N) := N.left_mem_of_isLink huv.symm
    let u' : V(N) := ⟨u, huV⟩
    let v' : V(N) := ⟨v, hvV⟩
    have hfiber : {t : Fin m | e ∈ Y t} = {t : Fin m | u' ∈ X t} ∪ {t : Fin m | v' ∈ X t} := by
      ext t
      simp only [Set.mem_ofPred_eq, Y, Set.mem_union]
      constructor
      · rintro ⟨w, hw, hinc⟩
        obtain ⟨z, hwz⟩ := hinc
        rcases N.eq_or_eq_of_isLink_of_isLink hwz huv with rfl | rfl
        · exact Or.inl hw
        · exact Or.inr hw
      · rintro (hu | hv)
        · exact ⟨u', hu, ⟨v, huv⟩⟩
        · exact ⟨v', hv, ⟨u, huv.symm⟩⟩
    change (T.induce {t : Fin m | e ∈ Y t}).Preconnected
    rw [hfiber]
    have hmeet : ({t : Fin m | u' ∈ X t} ∩ {t : Fin m | v' ∈ X t}).Nonempty := by
      by_cases hne : u' = v'
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex u'
        exact ⟨t, ht, hne ▸ ht⟩
      · obtain ⟨t, hu, hv⟩ := hTD.exists_bag_of_adj (show G.Adj u' v' from ⟨hne, e.1, huv⟩)
        exact ⟨t, hu, hv⟩
    obtain ⟨t₀, ht₀u, ht₀v⟩ := hmeet
    have hconnU := hTD.preconnected_fiber u'
    have hconnV := hTD.preconnected_fiber v'
    let homU : T.induce {t : Fin m | u' ∈ X t} →g
        T.induce ({t : Fin m | u' ∈ X t} ∪ {t : Fin m | v' ∈ X t}) :=
      ⟨fun z ↦ ⟨z.1, Or.inl z.2⟩, fun h ↦ h⟩
    let homV : T.induce {t : Fin m | v' ∈ X t} →g
        T.induce ({t : Fin m | u' ∈ X t} ∪ {t : Fin m | v' ∈ X t}) :=
      ⟨fun z ↦ ⟨z.1, Or.inr z.2⟩, fun h ↦ h⟩
    have liftU : ∀ t (ht : u' ∈ X t),
        (T.induce ({t : Fin m | u' ∈ X t} ∪ {t : Fin m | v' ∈ X t})).Reachable
          ⟨t₀, Or.inl ht₀u⟩ ⟨t, Or.inl ht⟩ := fun t ht ↦ by
      obtain ⟨p⟩ := hconnU ⟨t₀, ht₀u⟩ ⟨t, ht⟩
      exact ⟨p.map homU⟩
    have liftV : ∀ t (ht : v' ∈ X t),
        (T.induce ({t : Fin m | u' ∈ X t} ∪ {t : Fin m | v' ∈ X t})).Reachable
          ⟨t₀, Or.inl ht₀u⟩ ⟨t, Or.inr ht⟩ := fun t ht ↦ by
      obtain ⟨p⟩ := hconnV ⟨t₀, ht₀v⟩ ⟨t, ht⟩
      exact ⟨p.map homV⟩
    rintro ⟨t₁, ht₁ | ht₁⟩ ⟨t₂, ht₂ | ht₂⟩
    · exact (liftU t₁ ht₁).symm.trans (liftU t₂ ht₂)
    · exact (liftU t₁ ht₁).symm.trans (liftV t₂ ht₂)
    · exact (liftV t₁ ht₁).symm.trans (liftU t₂ ht₂)
    · exact (liftV t₁ ht₁).symm.trans (liftV t₂ ht₂)
  · refine ⟨Set.toFinite _, ?_⟩
    have hsub : Y t = ⋃ v ∈ X t, (Subtype.val ⁻¹' N.incidenceSet v.1 : Set E(N)) := by
      ext e
      simp [Y, Graph.mem_incidenceSet]
    rw [hsub]
    have hcard_le : (⋃ v ∈ X t, (Subtype.val ⁻¹' N.incidenceSet v.1 : Set E(N))).ncard ≤
        (X t).ncard * Δ := by
      have hfinX : (X t).Finite := (hbags t).1
      let F : Finset V(N) := hfinX.toFinset
      have hF : (F : Set V(N)) = X t := hfinX.coe_toFinset
      have hcardF : F.card = (X t).ncard := by rw [← Set.ncard_coe_finset, hF]
      rw [← hcardF, ← hF]
      clear hF hcardF
      induction F using Finset.induction_on with
      | empty => simp
      | @insert x s hxs ih =>
        rw [Finset.coe_insert, Set.biUnion_insert, Finset.card_insert_of_notMem hxs,
          Nat.add_one_mul, add_comm (s.card * Δ)]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (hΔ x) ih)
    have hmul : (X t).ncard * Δ ≤ Δ * ((multigraphToSimple N).treewidth + 1) := by
      rw [mul_comm]
      exact Nat.mul_le_mul_left Δ (hbags t).2
    exact (hcard_le.trans hmul).trans (by omega)

/-- Every gate tensor in `tensorNetworkGraph C` has arity at most `4` (`H`, `D` have `≤ 2`, `CZ`
has `≤ 4`). -/
theorem tensorNetworkGraph_arity_le_four {r n : ℕ} (C : HDiagCZCircuit r n)
    (v : V(tensorNetworkGraph C)) :
    (Subtype.val ⁻¹' (tensorNetworkGraph C).incidenceSet v.1 :
      Set E(tensorNetworkGraph C)).ncard ≤ 4 := by
  classical
  let S : Set E(tensorNetworkGraph C) :=
    Subtype.val ⁻¹' (tensorNetworkGraph C).incidenceSet v.1
  let f : S → {w : Fin n // (C.get v.1).actsOn w} × Bool := fun e ↦
    if h : e.1.1.src = v.1 then
      (⟨e.1.1.wire, h ▸ e.1.1.src_acts⟩, true)
    else
      have hdst : e.1.1.dst = v.1 := by
        have hinc : (tensorNetworkGraph C).Inc e.1.1 v.1 := e.2
        rcases tensorNetworkGraph_inc_iff.mp hinc with hs | hd
        · exact (h hs.symm).elim
        · exact hd.symm
      (⟨e.1.1.wire, hdst ▸ e.1.1.dst_acts⟩, false)
  have hf : Function.Injective f := by
    intro e₁ e₂ heq
    have hwire : e₁.1.1.wire = e₂.1.1.wire := by
      have h1 := congrArg (fun p ↦ p.1.1) heq
      dsimp only [f] at h1
      split_ifs at h1 <;> exact h1
    have hside : (e₁.1.1.src = v.1) ↔ (e₂.1.1.src = v.1) := by
      have h2 := congrArg Prod.snd heq
      dsimp only [f] at h2
      split_ifs at h2 with h1 h2' <;> simp_all
    apply Subtype.ext; apply Subtype.ext
    by_cases hs1 : e₁.1.1.src = v.1
    · have hs2 : e₂.1.1.src = v.1 := hside.mp hs1
      have hdst : e₁.1.1.dst = e₂.1.1.dst := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h12 | h21
        · exact e₂.1.1.no_between e₁.1.1.dst (hs2 ▸ hs1 ▸ e₁.1.1.src_lt_dst) h12
            (hwire ▸ e₁.1.1.dst_acts)
        · exact e₁.1.1.no_between e₂.1.1.dst (hs1 ▸ hs2 ▸ e₂.1.1.src_lt_dst) h21
            (hwire.symm ▸ e₂.1.1.dst_acts)
      exact CircuitBond.ext hwire (hs1.trans hs2.symm) hdst
    · have hs2 : e₂.1.1.src ≠ v.1 := mt hside.mpr hs1
      have hd1 : e₁.1.1.dst = v.1 :=
        ((tensorNetworkGraph_inc_iff.mp e₁.2).resolve_left (Ne.symm hs1)).symm
      have hd2 : e₂.1.1.dst = v.1 :=
        ((tensorNetworkGraph_inc_iff.mp e₂.2).resolve_left (Ne.symm hs2)).symm
      have hsrc : e₁.1.1.src = e₂.1.1.src := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h12 | h21
        · exact e₁.1.1.no_between e₂.1.1.src h12 (hd1 ▸ hd2 ▸ e₂.1.1.src_lt_dst)
            (hwire.symm ▸ e₂.1.1.src_acts)
        · exact e₂.1.1.no_between e₁.1.1.src h21 (hd2 ▸ hd1 ▸ e₁.1.1.src_lt_dst)
            (hwire ▸ e₁.1.1.src_acts)
      exact CircuitBond.ext hwire hsrc (hd1.trans hd2.symm)
  have hcardS : S.ncard ≤ Fintype.card ({w : Fin n // (C.get v.1).actsOn w} × Bool) := by
    let _ : Fintype S := Fintype.ofFinite S
    rw [← Set.fintypeCard_eq_ncard]
    exact Fintype.card_le_of_injective f hf
  have hacts : Fintype.card {w : Fin n // (C.get v.1).actsOn w} ≤ 2 := by
    cases hget : C.get v.1 with
    | hadamard a =>
      have hinj : Function.Injective
          (fun _ : {w : Fin n // (HDiagCZGate.hadamard a : HDiagCZGate r n).actsOn w} ↦ ()) := by
        intro w₁ w₂ _
        have h1 : a = w₁.1 := by simpa using w₁.2
        have h2 : a = w₂.1 := by simpa using w₂.2
        exact Subtype.ext (h1.symm.trans h2)
      exact (Fintype.card_le_of_injective _ hinj).trans (by simp)
    | diag a α hα d =>
      have hinj : Function.Injective
          (fun _ : {w : Fin n // (HDiagCZGate.diag a α hα d : HDiagCZGate r n).actsOn w} ↦ ()) := by
        intro w₁ w₂ _
        have h1 : a = w₁.1 := by simpa using w₁.2
        have h2 : a = w₂.1 := by simpa using w₂.2
        exact Subtype.ext (h1.symm.trans h2)
      exact (Fintype.card_le_of_injective _ hinj).trans (by simp)
    | cz a b hne =>
      let g : {w : Fin n // (HDiagCZGate.cz a b hne : HDiagCZGate r n).actsOn w} → Bool :=
        fun w ↦ decide (w.1 = a)
      have hg : Function.Injective g := by
        intro w₁ w₂ h
        have hw1 : a = w₁.1 ∨ b = w₁.1 := by simpa using w₁.2
        have hw2 : a = w₂.1 ∨ b = w₂.1 := by simpa using w₂.2
        apply Subtype.ext
        rcases hw1 with h1 | h1 <;> rcases hw2 with h2 | h2
        · exact h1.symm.trans h2
        · simp [g, ← h1, ← h2, hne.symm] at h
        · simp [g, ← h1, ← h2, hne.symm] at h
        · exact h1.symm.trans h2
      exact (Fintype.card_le_of_injective g hg).trans (by simp)
  calc S.ncard ≤ Fintype.card ({w : Fin n // (C.get v.1).actsOn w} × Bool) := hcardS
    _ = Fintype.card {w : Fin n // (C.get v.1).actsOn w} * 2 := by simp
    _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 hacts
    _ = 4 := rfl

end BoundedArityLineGraph

end Papers.arxiv_2605_29944

end
