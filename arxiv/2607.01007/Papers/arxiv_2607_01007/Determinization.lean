module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01007.DetCode
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Tighter Bounds for Wheeler Determinization (Theorem 1 & Appendix B)

This module completes the proof of **Theorem 1** (`thm:determinization`, `main.tex:119–121`,
Section 4 `main.tex:198–210`, and Appendix B `main.tex:387–388`) of Bille, Gørtz, Pérez-López,
and Tarnow (*"Tighter Bounds for Wheeler Determinization"*, `arXiv:2607.01007`): given a sorted
Wheeler NFA `A` with `n` vertices and `m` edges, `wheelerDetProgram` constructs its Wheeler
determinization `D` (including accepting states in `O(1)` per state via Appendix B prefix sums)
in `O(|A| + |D|)` worst-case Word-RAM time (`≤ 673 * A.size + 641 * detSize A + 467` instructions).

## Main results

* `Papers.arxiv_2607_01007.WDFAOutputDecoding.language_eq` and
  `Papers.arxiv_2607_01007.WDFAOutputDecoding.isWheelerDFA`: the decoded automaton `D_out` is
  deterministic, accepts `A.language`, and is a Wheeler DFA under the pulled-back Wheeler order.
* `Papers.arxiv_2607_01007.thm_determinization`: **Theorem 1** (`main.tex:119–121`, Section 4,
  Appendix B) — `wheelerDetProgram` executes in `O(|A| + |D|)` time and outputs an exact
  isomorphic encoding of `wheelerDet A`.
* `Papers.arxiv_2607_01007.thm_determinization_time_n_sigma` and
  `Papers.arxiv_2607_01007.thm_determinization_linear_const_alphabet`: `O(n_A * σ)` and
  constant-alphabet `O(n_A)` time corollaries (`main.tex:210`).
* `Papers.arxiv_2607_01007.thm_determinization_witness`: concrete non-vacuity witness on a
  nondeterministic 4-vertex, 4-edge Wheeler NFA whose determinization has 3 states (including the
  non-singleton interval `[1, 2]`), 2 edges, and accepts `[0, 1]`.
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM DetReg

/-! ### Graph-theoretic properties of `wheelerDet A` and decoded output `D_out` -/

section Combinatorics

variable {n : ℕ} {α : Type*}

/-- Finite set of reachable intervals of `A`. -/
private noncomputable def detReachFinset (A : Automaton (Fin n) α) : Finset (Interval n) := by
  classical
  exact Finset.univ.filter fun I ↦ I ∈ A.reachableIntervals

private theorem mem_detReachFinset {A : Automaton (Fin n) α} {I : Interval n} :
    I ∈ detReachFinset A ↔ I ∈ A.reachableIntervals := by
  classical
  simp [detReachFinset]

private theorem detNumVertices_eq_card (A : Automaton (Fin n) α) :
    detNumVertices A = (detReachFinset A).card := by
  classical
  rw [detNumVertices_eq]
  have hcoe : (detReachFinset A : Set (Interval n)) = A.reachableIntervals := by
    ext I; exact mem_detReachFinset
  rw [← hcoe, Set.ncard_coe_finset]

private theorem lo_mem_toSet (I : Interval n) : I.lo ∈ I.toSet :=
  (Interval.mem_toSet I I.lo).2 I.lo_mem

private theorem detNumVertices_pos (A : Automaton (Fin n) α) : 1 ≤ detNumVertices A := by
  rw [detNumVertices_eq_card]
  exact Finset.card_pos.2 ⟨Interval.singleton A.start,
    mem_detReachFinset.2 ((A.mem_reachableIntervals_iff _).2
      ⟨[], (Interval.toSet_singleton A.start).trans (Automaton.reachSet_nil A).symm⟩)⟩

private theorem detNumVertices_le_two_mul [LinearOrder α] {A : Automaton (Fin n) α}
    (hA : A.IsWheelerNFA) : detNumVertices A ≤ 2 * n := by
  have h := wheelerDet_card_vertices_le hA
  rw [Automaton.numVertices_eq, Fintype.card_fin] at h
  omega

/-- Exact edge count of `wheelerDet A` equals the sum of outgoing label counts over all reachable
intervals. -/
private theorem wheelerDet_numEdges_eq_sum [LinearOrder α] [Fintype α]
    {A : Automaton (Fin n) α} (hW : A.IsWheeler) :
    (wheelerDet A).numEdges = ∑ I ∈ detReachFinset A, (intervalOutLabels A I).card := by
  classical
  rw [Automaton.numEdges_eq, ← Finset.card_sigma]
  refine Finset.card_bij (fun e _ ↦ ⟨e.1.1, e.2.2⟩) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_sigma]
    refine ⟨mem_detReachFinset.2 e.1.2, mem_intervalOutLabels.2 ?_⟩
    rw [mem_wheelerDet_edges] at he
    exact ⟨e.2.1.1.lo, he ▸ lo_mem_toSet e.2.1.1⟩
  · intro e₁ he₁ e₂ he₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨h1, ha⟩ := heq
    have hI : e₁.1 = e₂.1 := Subtype.ext h1
    rw [mem_wheelerDet_edges] at he₁ he₂
    have hJ : e₁.2.1 = e₂.2.1 :=
      Subtype.ext (Interval.toSet_injective (he₁.trans (by rw [h1, ha]; exact he₂.symm)))
    exact Prod.ext hI (Prod.ext hJ ha)
  · rintro ⟨I, a⟩ hmem
    rw [Finset.mem_sigma] at hmem
    obtain ⟨w, hw⟩ := (A.mem_reachableIntervals_iff I).1 (mem_detReachFinset.1 hmem.1)
    have hne : (A.reachSet (w ++ [a])).Nonempty := by
      rw [Automaton.reachSet_snoc, ← hw]
      exact mem_intervalOutLabels.1 hmem.2
    obtain ⟨J, hJ⟩ := reachSet_isInterval hW (w ++ [a]) hne
    have hJstep : J.toSet = A.stepSet I.toSet a := by rw [hJ, Automaton.reachSet_snoc, ← hw]
    refine ⟨(⟨I, (A.mem_reachableIntervals_iff I).2 ⟨w, hw⟩⟩,
      ⟨J, (A.mem_reachableIntervals_iff J).2 ⟨w ++ [a], hJ⟩⟩, a), ?_, rfl⟩
    exact (mem_wheelerDet_edges A _ _ _).2 hJstep

/-- Any subset `S ⊆ A.reachableIntervals` containing `[s, s]` and closed under `stepSet` equals
`A.reachableIntervals`. -/
private theorem reachableIntervals_eq_of_closed [LinearOrder α] {A : Automaton (Fin n) α}
    (hW : A.IsWheeler) {S : Finset (Interval n)}
    (hsub : ∀ I ∈ S, I ∈ A.reachableIntervals)
    (hstart : Interval.singleton A.start ∈ S)
    (hclosed : ∀ I ∈ S, ∀ a : α, ∀ J : Interval n, J.toSet = A.stepSet I.toSet a → J ∈ S) :
    S = detReachFinset A := by
  ext I
  rw [mem_detReachFinset, A.mem_reachableIntervals_iff]
  refine ⟨fun h ↦ (A.mem_reachableIntervals_iff I).1 (hsub I h), ?_⟩
  rintro ⟨w, hw⟩
  induction w using List.reverseRecOn generalizing I with
  | nil =>
    rw [Automaton.reachSet_nil] at hw
    have hEq : I = Interval.singleton A.start :=
      Interval.toSet_injective (hw.trans (Interval.toSet_singleton A.start).symm)
    exact hEq ▸ hstart
  | append_singleton w a ih =>
    have hne : (A.reachSet w).Nonempty := by
      have hlo : I.lo ∈ A.stepSet (A.reachSet w) a := by
        rw [← Automaton.reachSet_snoc, ← hw]; exact lo_mem_toSet I
      obtain ⟨u, hu, _⟩ := (Automaton.mem_stepSet_iff _ _ _ _).1 hlo
      exact ⟨u, hu⟩
    obtain ⟨P, hP⟩ := reachSet_isInterval hW w hne
    exact hclosed P (ih P hP) a I (by rw [hw, Automaton.reachSet_snoc, ← hP])

/-- Transport `MTr` across an automaton graph isomorphism. -/
private theorem mtr_iso_iff {V₁ V₂ : Type*} {A₁ : Automaton V₁ α} {A₂ : Automaton V₂ α}
    (iso : V₁ ≃ V₂)
    (hedge : ∀ u v a, (u, v, a) ∈ A₁.edges ↔ (iso u, iso v, a) ∈ A₂.edges)
    (u v : V₁) (w : List α) :
    A₁.toCslibNA.MTr u w v ↔ A₂.toCslibNA.MTr (iso u) w (iso v) := by
  induction w generalizing u with
  | nil => simp [Cslib.LTS.MTr.nil_iff, iso.injective.eq_iff]
  | cons a w ih =>
    simp only [Cslib.LTS.MTr.cons_iff, Automaton.toCslibNA_tr]
    constructor
    · rintro ⟨u', hu, hmtr⟩
      exact ⟨iso u', (hedge u u' a).1 hu, (ih u').1 hmtr⟩
    · rintro ⟨v', hv, hmtr⟩
      refine ⟨iso.symm v', (hedge u (iso.symm v') a).2 (by simpa using hv),
        (ih (iso.symm v')).2 (by simpa using hmtr)⟩

/-- Any decoded WDFA `dec.D_out` is deterministic. -/
theorem WDFAOutputDecoding.isDeterministic [LinearOrder α] [Fintype α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {outList : List ℕ}
    (dec : WDFAOutputDecoding A code outList) : dec.D_out.IsDeterministic := by
  rw [Automaton.isDeterministic_iff]
  intro u v₁ v₂ a h₁ h₂
  rw [dec.iso_edges] at h₁ h₂
  exact dec.iso.injective ((Automaton.isDeterministic_iff _).1 (wheelerDet_isDeterministic A)
    _ _ _ _ h₁ h₂)

/-- Any decoded WDFA `dec.D_out` accepts the exact same language as `A`. -/
theorem WDFAOutputDecoding.language_eq [LinearOrder α] [Fintype α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {outList : List ℕ}
    (hW : A.IsWheeler) (dec : WDFAOutputDecoding A code outList) :
    dec.D_out.language = A.language := by
  rw [← wheelerDet_language hW]
  ext w
  rw [Automaton.mem_language_iff, Automaton.mem_language_iff]
  constructor
  · rintro ⟨v, hv, hacc⟩
    rw [Automaton.mem_reachSet_iff_mtr, mtr_iso_iff dec.iso dec.iso_edges, dec.iso_start] at hv
    exact ⟨dec.iso v, (Automaton.mem_reachSet_iff_mtr _ _ _).2 hv, (dec.iso_accept v).1 hacc⟩
  · rintro ⟨v, hv, hacc⟩
    rw [Automaton.mem_reachSet_iff_mtr] at hv
    refine ⟨dec.iso.symm v, ?_, (dec.iso_accept _).2 (by simpa using hacc)⟩
    rw [Automaton.mem_reachSet_iff_mtr, mtr_iso_iff dec.iso dec.iso_edges, dec.iso_start,
      Equiv.apply_symm_apply]
    exact hv

/-- Any decoded WDFA `dec.D_out` is a Wheeler DFA under the Wheeler order pulled back along
`dec.iso` from `detStateLinearOrder hA`. -/
theorem WDFAOutputDecoding.isWheelerDFA [LinearOrder α] [Fintype α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {outList : List ℕ}
    (hA : A.IsWheelerNFA) (dec : WDFAOutputDecoding A code outList) :
    let _ : LinearOrder (DetState A) := detStateLinearOrder hA
    @Automaton.IsWheelerDFA (Fin dec.nD) α
      (LinearOrder.lift' dec.iso dec.iso.injective) _ dec.D_out := by
  let _ : LinearOrder (DetState A) := detStateLinearOrder hA
  let _ : LinearOrder (Fin dec.nD) := LinearOrder.lift' dec.iso dec.iso.injective
  have hD := wheelerDet_isWheelerDFA hA
  rw [Automaton.isWheelerDFA_iff]
  refine ⟨⟨?_, ?_, ?_⟩, dec.isDeterministic⟩
  · intro u v a u' v' a' h1 h2 hlt
    rw [dec.iso_edges] at h1 h2
    exact hD.isWheeler.w1 _ _ _ _ _ _ h1 h2 hlt
  · intro u v u' v' a h1 h2 hlt
    rw [dec.iso_edges] at h1 h2
    exact hD.isWheeler.w2 _ _ _ _ _ h1 h2 hlt
  · intro v v' hno hhas
    have hno' : ¬ (wheelerDet A).HasInEdge (dec.iso v) := by
      rw [Automaton.hasInEdge_iff]
      rintro ⟨u, a, hu⟩
      exact hno ((Automaton.hasInEdge_iff _ _).2
        ⟨dec.iso.symm u, a, (dec.iso_edges _ _ _).2 (by simpa using hu)⟩)
    have hhas' : (wheelerDet A).HasInEdge (dec.iso v') := by
      obtain ⟨u, a, hu⟩ := (Automaton.hasInEdge_iff _ _).1 hhas
      exact (Automaton.hasInEdge_iff _ _).2 ⟨dec.iso u, a, (dec.iso_edges _ _ _).1 hu⟩
    exact hD.isWheeler.sources_first _ _ hno' hhas'

end Combinatorics

/-! ### Phase 2 BFS Invariant (`DetQueueInv`, `DetEdgesInv`, `DetBFSInv`) -/

section BFSInvariant

variable {n : ℕ} {α : Type*} [LinearOrder α]

/-- Queue, `vid`, and `DynSetRep` invariant for the first `qTail` discovered reachable intervals. -/
private structure DetQueueInv (A : Automaton (Fin n) α) (w m qTail : ℕ)
    (qInt : ℕ → Interval n) (mem : ℕ → ℕ) : Prop where
  pos : 1 ≤ qTail
  le_nD : qTail ≤ detNumVertices A
  start_eq : qInt 0 = Interval.singleton A.start
  reach : ∀ id < qTail, qInt id ∈ A.reachableIntervals
  inj : ∀ id₁ id₂, id₁ < qTail → id₂ < qTail → qInt id₁ = qInt id₂ → id₁ = id₂
  vlo : ∀ id < qTail, mem (detVLoAddr n m + id) = (qInt id).lo.val
  vhi : ∀ id < qTail, mem (detVHiAddr n m + id) = (qInt id).hi.val
  vid : ∀ id < qTail, mem (detVidAddr n m + (qInt id).endpointSum) = id
  dyn : DynSetRep (n := n) w (detDynAddr n m) mem ((Finset.range qTail).image qInt)

/-- Emitted-edge invariant for the first `mCur` triples stored at `detOutEAddr n m`. -/
private structure DetEdgesInv (A : Automaton (Fin n) α) (code : α ↪o ℕ)
    (m qHead qTail mCur : ℕ) (qInt : ℕ → Interval n) (mem : ℕ → ℕ) : Prop where
  count_eq : mCur = ∑ id ∈ Finset.range qHead, (intervalOutLabels A (qInt id)).card
  valid : ∀ e < mCur,
    let uId := mem (detOutEAddr n m + 3 * e)
    let vId := mem (detOutEAddr n m + 3 * e + 1)
    let c := mem (detOutEAddr n m + 3 * e + 2)
    uId < qHead ∧ vId < qTail ∧
      ∃ a : α, code a = c ∧ (qInt vId).toSet = A.stepSet (qInt uId).toSet a
  nodup : ∀ e₁ e₂, e₁ < mCur → e₂ < mCur →
    mem (detOutEAddr n m + 3 * e₁) = mem (detOutEAddr n m + 3 * e₂) →
    mem (detOutEAddr n m + 3 * e₁ + 1) = mem (detOutEAddr n m + 3 * e₂ + 1) →
    mem (detOutEAddr n m + 3 * e₁ + 2) = mem (detOutEAddr n m + 3 * e₂ + 2) → e₁ = e₂
  complete : ∀ uId < qHead, ∀ a ∈ intervalOutLabels A (qInt uId),
    ∃ e < mCur, ∃ vId < qTail,
      mem (detOutEAddr n m + 3 * e) = uId ∧
      mem (detOutEAddr n m + 3 * e + 1) = vId ∧
      mem (detOutEAddr n m + 3 * e + 2) = code a ∧
      (qInt vId).toSet = A.stepSet (qInt uId).toSet a

/-- Outer BFS loop invariant on state `s : Data 84`. -/
private structure DetBFSInv (A : Automaton (Fin n) α) (code : α ↪o ℕ) (w m : ℕ)
    (s : Data 84) : Prop where
  base : DetBaseRegs n m s
  head_le_tail : s.regs dQHead ≤ s.regs dQTail
  ed : EdgeDiscRep A code m (detEdAddr n m) s.mem
  finPref : ∀ k ≤ n, s.mem (detFinPrefAddr n m + k) = detAcceptRank A k
  state : ∃ qInt : ℕ → Interval n,
    DetQueueInv A w m (s.regs dQTail) qInt s.mem ∧
    DetEdgesInv A code m (s.regs dQHead) (s.regs dQTail) (s.regs dMD) qInt s.mem

private theorem detQueueInv_sum_edges_le [Fintype α] {A : Automaton (Fin n) α}
    (hW : A.IsWheeler) {w m qTail k : ℕ} {qInt : ℕ → Interval n} {mem : ℕ → ℕ}
    (hQ : DetQueueInv A w m qTail qInt mem) (hk : k ≤ qTail) :
    (∑ id ∈ Finset.range k, (intervalOutLabels A (qInt id)).card) ≤ (wheelerDet A).numEdges := by
  classical
  rw [wheelerDet_numEdges_eq_sum hW]
  have hinj : Set.InjOn qInt (Finset.range k : Set ℕ) := fun i hi j hj heq ↦ by
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    exact hQ.inj i j (lt_of_lt_of_le hi hk) (lt_of_lt_of_le hj hk) heq
  rw [← Finset.sum_image (f := fun I ↦ (intervalOutLabels A I).card) hinj]
  refine Finset.sum_le_sum_of_subset (fun I hI ↦ ?_)
  obtain ⟨id, hid, rfl⟩ := Finset.mem_image.1 hI
  exact mem_detReachFinset.2 (hQ.reach id (lt_of_lt_of_le (Finset.mem_range.1 hid) hk))

/-- Phase 1 establishes `DetBFSInv` with `dQHead = 0`, `dQTail = 1`, `dMD = 0`. -/
private theorem detInit_bfsInv {w : ℕ} {A : Automaton (Fin n) α} {code : α ↪o ℕ}
    {y : Data 84} (hB : DetBaseRegs n A.numEdges y)
    (hH : y.regs dQHead = 0) (hT : y.regs dQTail = 1) (hMD : y.regs dMD = 0)
    (hEd : EdgeDiscRep A code A.numEdges (detEdAddr n A.numEdges) y.mem)
    (hFP : ∀ k ≤ n, y.mem (detFinPrefAddr n A.numEdges + k) = detAcceptRank A k)
    (hDyn : DynSetRep (n := n) w (detDynAddr n A.numEdges) y.mem {Interval.singleton A.start})
    (hLo : y.mem (detVLoAddr n A.numEdges) = A.start.val)
    (hHi : y.mem (detVHiAddr n A.numEdges) = A.start.val)
    (hVid : y.mem (detVidAddr n A.numEdges + (Interval.singleton A.start).endpointSum) = 0) :
    DetBFSInv A code w A.numEdges y := by
  refine ⟨hB, by lia, hEd, hFP, fun _ ↦ Interval.singleton A.start, ?_, ?_⟩
  · refine ⟨by lia, by
      rw [hT]; exact detNumVertices_pos A, rfl,
      fun _ _ ↦ (A.mem_reachableIntervals_iff _).2
        ⟨[], (Interval.toSet_singleton A.start).trans (Automaton.reachSet_nil A).symm⟩,
      fun i j hi hj _ ↦ by
      omega,
      fun id hid ↦ by
        have h0 : id = 0 := by omega
        subst h0; simpa only [Nat.add_zero, Interval.singleton_lo] using hLo,
      fun id hid ↦ by
        have h0 : id = 0 := by omega
        subst h0; simpa only [Nat.add_zero, Interval.singleton_hi] using hHi,
      fun id hid ↦ by
        have h0 : id = 0 := by omega
        subst h0; exact hVid, ?_⟩
    rw [hT]
    have himg : (Finset.range 1).image (fun _ ↦ Interval.singleton A.start) =
        {Interval.singleton A.start} := by ext I; simp
    rwa [himg]
  · refine ⟨by rw [hMD, hH]; simp, fun _ he ↦ by
      omega, fun _ _ he _ ↦ by
      omega,
      fun _ hu ↦ by omega⟩

end BFSInvariant

/-! ### Phase 2 Inner Edge Step (`detInnerEdgeCode_spec`, `≤ 54` instructions/edge) -/

section InnerEdge

variable {n : ℕ} {α : Type*} [LinearOrder α] [Fintype α]

/-- Factored Step 1 of `detInnerEdgeCode`: load `r = Q[k]`, `lo = Elo[r]`, `hi = Ehi[r]`,
`c = Orig[r]` and populate `DynSetReg` arguments (`11` instructions). -/
private theorem detInnerEdgeLoad_spec {m nD mD w k occ r lo hi c : ℕ}
    (hfit : Fits w (detMaxWord n m nD mD)) (hk : k < occ) (hocc : occ ≤ m) (hr : r < m)
    {s : Data 84} (hB : DetBaseRegs n m s) (hK : s.regs dK = k)
    (hmQ : s.mem (edQAddr (detEdAddr n m) n m + k) = r)
    (hmLo : s.mem (edEloAddr (detEdAddr n m) n m + r) = lo)
    (hmHi : s.mem (edEhiAddr (detEdAddr n m) n m + r) = hi)
    (hmOrig : s.mem (edOrigAddr (detEdAddr n m) n m + r) = c) :
    let p1 : Code .standard 84 := ram[
      dS0 ← dQBase + dK; dS0 ← *dS0; dS1 ← dEloBase + dS0; dS1 ← *dS1;
      dS2 ← dEhiBase + dS0; dS2 ← *dS2; dS4 ← dOrigBase + dS0; dS4 ← *dS4;
      dDynBaseR ← dDynBase; dDynLoR ← dS1; dDynHiR ← dS2 ]
    ∃ z, ExecWithin w p1 s z 11 ∧ z.mem = s.mem ∧
      (∀ reg : Fin 84, reg.val < 23 → z.regs reg = s.regs reg) ∧
      z.regs dS1 = lo ∧ z.regs dS2 = hi ∧ z.regs dS4 = c ∧
      z.regs dDynBaseR = detDynAddr n m ∧ z.regs dDynLoR = lo ∧ z.regs dDynHiR = hi := by
  intro p1
  refine WP.exists_execWithin (by
    dsimp only [p1]
    wram_exec [hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, hK]
    · refine ⟨rfl, fun reg hreg ↦ ?_, by
        wram_simp [hmQ, hmLo], by wram_simp [hmQ, hmHi],
        by wram_simp [hmQ, hmOrig], by wram_simp, by wram_simp [hmQ, hmLo],
        by wram_simp [hmQ, hmHi]⟩
      have h1 : reg ≠ dS0 := fun h ↦ by subst h; simp at hreg
      have h2 : reg ≠ dS1 := fun h ↦ by subst h; simp at hreg
      have h3 : reg ≠ dS2 := fun h ↦ by subst h; simp at hreg
      have h4 : reg ≠ dS4 := fun h ↦ by subst h; simp at hreg
      have h5 : reg ≠ dDynBaseR := fun h ↦ by subst h; simp [dDynBaseR, detDynEmbed] at hreg
      have h6 : reg ≠ dDynLoR := fun h ↦ by subst h; simp [dDynLoR, detDynEmbed] at hreg
      have h7 : reg ≠ dDynHiR := fun h ↦ by subst h; simp [dDynHiR, detDynEmbed] at hreg
      wram_simp [h1, h2, h3, h4, h5, h6, h7]
    all_goals exact hfit.of_le (by
      (try rw [hmQ]); lia))

/-- Factored Step 3a of `detInnerEdgeCode`: enqueue newly discovered interval `[lo, hi]` at ID
`qTail` and reload `DynSetReg` args (`12` instructions). -/
private theorem detInnerEdgeNewPrep_spec {m nD mD w qTail lo hi : ℕ}
    (hfit : Fits w (detMaxWord n m nD mD)) (hqT : qTail < 2 * n) (hlo : lo < n) (hhi : hi < n)
    {s : Data 84} (hB : DetBaseRegs n m s) (hQT : s.regs dQTail = qTail)
    (hS1 : s.regs dS1 = lo) (hS2 : s.regs dS2 = hi) :
    let pNew : Code .standard 84 := ram[
      dS3 ← dQTail; dS0 ← dS1 + dS2; dS0 ← dVidBase + dS0; *dS0 ← dS3;
      dS0 ← dVLo + dS3; *dS0 ← dS1; dS0 ← dVHi + dS3; *dS0 ← dS2;
      dQTail ← dQTail + dOne; dDynBaseR ← dDynBase; dDynLoR ← dS1; dDynHiR ← dS2 ]
    ∃ z, ExecWithin w pNew s z 12 ∧
      (∀ reg : Fin 84, reg.val < 23 → reg ≠ dQTail → z.regs reg = s.regs reg) ∧
      z.regs dQTail = qTail + 1 ∧ z.regs dS3 = qTail ∧ z.regs dS4 = s.regs dS4 ∧
      z.regs dDynBaseR = detDynAddr n m ∧ z.regs dDynLoR = lo ∧ z.regs dDynHiR = hi ∧
      z.mem = Function.update (Function.update (Function.update s.mem
        (detVidAddr n m + (lo + hi)) qTail) (detVLoAddr n m + qTail) lo)
        (detVHiAddr n m + qTail) hi := by
  intro pNew
  refine WP.exists_execWithin (by
    dsimp only [pNew]
    wram_exec [hB.2.2.2.2.2.1, hB.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1,
      hB.2.2.2.2.2.2.2.2.2.2.1, hQT, hS1, hS2]
    · refine ⟨fun reg hreg hne ↦ ?_, by
        wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp⟩
      have h1 : reg ≠ dS0 := fun h ↦ by subst h; simp at hreg
      have h2 : reg ≠ dS3 := fun h ↦ by subst h; simp at hreg
      have h3 : reg ≠ dDynBaseR := fun h ↦ by subst h; simp [dDynBaseR, detDynEmbed] at hreg
      have h4 : reg ≠ dDynLoR := fun h ↦ by subst h; simp [dDynLoR, detDynEmbed] at hreg
      have h5 : reg ≠ dDynHiR := fun h ↦ by subst h; simp [dDynHiR, detDynEmbed] at hreg
      wram_simp [hne, h1, h2, h3, h4, h5]
    all_goals exact hfit.of_le (by
      lia))

/-- Factored Step 3b of `detInnerEdgeCode`: look up existing vertex ID `vid[lo + hi]` (`3`
instructions). -/
private theorem detInnerEdgeOld_spec {m nD mD w lo hi dstId : ℕ}
    (hfit : Fits w (detMaxWord n m nD mD)) (hlo : lo < n) (hhi : hi < n)
    {s : Data 84} (hB : DetBaseRegs n m s) (hS1 : s.regs dS1 = lo) (hS2 : s.regs dS2 = hi)
    (hmVid : s.mem (detVidAddr n m + (lo + hi)) = dstId) :
    let pOld : Code .standard 84 := ram[ dS0 ← dS1 + dS2; dS0 ← dVidBase + dS0; dS3 ← *dS0 ]
    ∃ z, ExecWithin w pOld s z 3 ∧ z.mem = s.mem ∧
      (∀ reg : Fin 84, reg.val < 23 → z.regs reg = s.regs reg) ∧
      z.regs dS3 = dstId ∧ z.regs dS4 = s.regs dS4 := by
  intro pOld
  refine WP.exists_execWithin (by
    dsimp only [pOld]
    wram_exec [hB.2.2.2.2.2.2.1, hS1, hS2]
    · refine ⟨rfl, fun reg hreg ↦ ?_, by
      wram_simp [hmVid], by wram_simp⟩
      have h1 : reg ≠ dS0 := fun h ↦ by subst h; simp at hreg
      have h2 : reg ≠ dS3 := fun h ↦ by subst h; simp at hreg
      wram_simp [h1, h2]
    all_goals exact hfit.of_le (by
      lia))

/-- Factored Step 4 of `detInnerEdgeCode`: append edge `(qHead, dstId, c)` at `outE + 3 * mCur`,
increment `dMD` and `dK` (`10` instructions). -/
private theorem detInnerEdgeEmit_spec {m nD mD w qHead mCur dstId c k : ℕ}
    (hfit : Fits w (detMaxWord n m nD mD)) (hmCur : mCur < mD) (hk : k < mD)
    {s : Data 84} (hB : DetBaseRegs n m s) (hQH : s.regs dQHead = qHead)
    (hMD : s.regs dMD = mCur) (hS3 : s.regs dS3 = dstId) (hS4 : s.regs dS4 = c)
    (hK : s.regs dK = k) :
    let pEmit : Code .standard 84 := ram[
      dS0 ← #3; dS0 ← dS0 * dMD; dS0 ← dOutE + dS0; *dS0 ← dQHead;
      dS0 ← dS0 + dOne; *dS0 ← dS3; dS0 ← dS0 + dOne; *dS0 ← dS4;
      dMD ← dMD + dOne; dK ← dK + dOne ]
    ∃ z, ExecWithin w pEmit s z 10 ∧
      (∀ reg : Fin 84, reg.val < 22 → reg ≠ dMD → z.regs reg = s.regs reg) ∧
      z.regs dMD = mCur + 1 ∧ z.regs dK = k + 1 ∧
      z.mem = Function.update (Function.update (Function.update s.mem
        (detOutEAddr n m + 3 * mCur) qHead) (detOutEAddr n m + 3 * mCur + 1) dstId)
        (detOutEAddr n m + 3 * mCur + 2) c := by
  intro pEmit
  refine WP.exists_execWithin (by
    dsimp only [pEmit]
    wram_exec [hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1, hQH, hMD, hS3, hS4, hK]
    · refine ⟨fun reg hreg hne ↦ ?_, by
      wram_simp, by wram_simp, by wram_simp⟩
      have h1 : reg ≠ dS0 := fun h ↦ by subst h; simp at hreg
      have h2 : reg ≠ dK := fun h ↦ by subst h; simp at hreg
      wram_simp [hne, h1, h2]
    all_goals exact hfit.of_le (by
      lia))

/-- Complete specification of one inner-loop iteration (`detInnerEdgeCode`, `≤ 54` instructions).
Preserves memory outside `[detDynAddr, ∞)` (`< detDynAddr` untouched, including `EdgeDiscRep`,
`Q/Elo/Ehi/Orig`, and `finPref`), updates the dynamic set & queue if target `J` is new, and writes
the next outgoing edge `(qHead, dstId, code a)` at `detOutEAddr n m + 3 * mCur`. -/
private theorem detInnerEdgeCode_spec {w qHead qTail m₀ k occ : ℕ}
    {A : Automaton (Fin n) α} {code : α ↪o ℕ}
    (hA : A.IsWheelerNFA)
    (hfit : Fits w (detMaxWord n A.numEdges (detNumVertices A) (wheelerDet A).numEdges))
    (hw : 0 < w)
    (hqH : qHead < qTail) (hk : k < occ) (hocc : occ ≤ A.numEdges)
    (hm_lt : m₀ + k < (wheelerDet A).numEdges)
    {s : Data 84} (hB : DetBaseRegs n A.numEdges s)
    (hQH : s.regs dQHead = qHead) (hQT : s.regs dQTail = qTail)
    (hMD : s.regs dMD = m₀ + k) (hOcc : s.regs dOcc = occ) (hK : s.regs dK = k)
    {qInt : ℕ → Interval n} (hQ : DetQueueInv A w A.numEdges qTail qInt s.mem)
    (r : ℕ) (hr : r < A.numEdges) (a : α) (J : Interval n)
    (hJstep : J.toSet = A.stepSet (qInt qHead).toSet a)
    (hmQ : s.mem (edQAddr (detEdAddr n A.numEdges) n A.numEdges + k) = r)
    (hmLo : s.mem (edEloAddr (detEdAddr n A.numEdges) n A.numEdges + r) = J.lo.val)
    (hmHi : s.mem (edEhiAddr (detEdAddr n A.numEdges) n A.numEdges + r) = J.hi.val)
    (hmOrig : s.mem (edOrigAddr (detEdAddr n A.numEdges) n A.numEdges + r) = code a) :
    let m := A.numEdges
    ∃ z qTail' qInt' dstId, ExecWithin w detInnerEdgeCode s z 54 ∧
      DetBaseRegs n m z ∧ z.regs dQHead = qHead ∧ z.regs dQTail = qTail' ∧
      z.regs dMD = m₀ + k + 1 ∧ z.regs dOcc = occ ∧ z.regs dK = k + 1 ∧
      qTail ≤ qTail' ∧ dstId < qTail' ∧
      (∀ id < qTail, qInt' id = qInt id) ∧ qInt' dstId = J ∧
      DetQueueInv A w m qTail' qInt' z.mem ∧
      (∀ addr < detDynAddr n m, z.mem addr = s.mem addr) ∧
      (∀ e < m₀ + k, ∀ off < 3,
        z.mem (detOutEAddr n m + 3 * e + off) = s.mem (detOutEAddr n m + 3 * e + off)) ∧
      z.mem (detOutEAddr n m + 3 * (m₀ + k)) = qHead ∧
      z.mem (detOutEAddr n m + 3 * (m₀ + k) + 1) = dstId ∧
      z.mem (detOutEAddr n m + 3 * (m₀ + k) + 2) = code a := by
  intro m
  change Fits w (detMaxWord n m (detNumVertices A) (wheelerDet A).numEdges) at hfit
  have hnD_le : detNumVertices A ≤ 2 * n := detNumVertices_le_two_mul hA
  have hJreach : J ∈ A.reachableIntervals := by
    obtain ⟨word, hword⟩ := (A.mem_reachableIntervals_iff _).1 (hQ.reach qHead hqH)
    exact (A.mem_reachableIntervals_iff _).2
      ⟨word ++ [a], by rw [hJstep, Automaton.reachSet_snoc, ← hword]⟩
  have hC : IsPrefixSuffixFamily A.reachableIntervals := reachableIntervals_isPrefixSuffix hA
  have hSC : (((Finset.range qTail).image qInt : Finset (Interval n)) : Set (Interval n)) ⊆
      A.reachableIntervals := by
    intro I hI
    obtain ⟨id, hid, rfl⟩ := Finset.mem_image.1 hI
    exact hQ.reach id (Finset.mem_range.1 hid)
  have hfit_2n : Fits w (2 * n) := hfit.of_le (by lia)
  have hfit_dynW : Fits w (detDynAddr n m + dynSetWords n w) := hfit.of_le (by
     have := dynSetWords_le_two_mul (n := n) hw
     lia)
  -- Step 1: load Q[k], Elo[r], Ehi[r], Orig[r]
  obtain ⟨s₁, hs₁, hs₁_mem, hs₁_r, s₁S1, s₁S2, s₁S4, s₁dB, s₁dL, s₁dH⟩ :=
    detInnerEdgeLoad_spec hfit hk hocc hr hB hK hmQ hmLo hmHi hmOrig
  have hB₁ : DetBaseRegs n m s₁ := detBaseRegs_of_eq hB (fun reg h _ _ _ _ _ ↦ hs₁_r reg (by lia))
  -- Step 2: dynSetSearchCode.rename detDynEmbed
  obtain ⟨ySr, hySr, hySr_mem, _, _, _, hySr_iff, hySr_le⟩ :=
    dynSetSearch_spec hC hSC hw hfit_2n hfit_dynW hJreach (x := s₁.comap detDynEmbed)
      (by simpa only [Data.comap_mem, hs₁_mem] using hQ.dyn) s₁dB s₁dL s₁dH
  let s₂ := ySr.extend detDynEmbed s₁
  have hs₂ : ExecWithin w (dynSetSearchCode.rename detDynEmbed) s₁ s₂ 9 :=
    hySr.rename detDynEmbed_injective
  have hs₂_mem : s₂.mem = s.mem := by change ySr.mem = s.mem; rw [hySr_mem, Data.comap_mem, hs₁_mem]
  have hs₂_r : ∀ reg : Fin 84, reg.val < 28 → s₂.regs reg = s₁.regs reg := fun reg hreg ↦ by
    dsimp only [s₂]; rw [Data.extend_regs_of_notMem]
    rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [detDynEmbed] at this; omega
  have hB₂ : DetBaseRegs n m s₂ :=
    detBaseRegs_of_eq hB₁ (fun reg h _ _ _ _ _ ↦ hs₂_r reg (by omega))
  have s₂Res : s₂.regs dDynResR = ySr.regs DynSetReg.rRes := by
    dsimp only [s₂, dDynResR]; exact Data.extend_regs_of_eq detDynEmbed_injective ySr s₁ _ _ rfl
  have s₂S1 : s₂.regs dS1 = J.lo.val := (hs₂_r dS1 (by decide)).trans s₁S1
  have s₂S2 : s₂.regs dS2 = J.hi.val := (hs₂_r dS2 (by decide)).trans s₁S2
  have s₂S4 : s₂.regs dS4 = code a := (hs₂_r dS4 (by decide)).trans s₁S4
  have s₂QH : s₂.regs dQHead = qHead :=
    (hs₂_r dQHead (by decide)).trans ((hs₁_r dQHead (by decide)).trans hQH)
  have s₂QT : s₂.regs dQTail = qTail :=
    (hs₂_r dQTail (by decide)).trans ((hs₁_r dQTail (by decide)).trans hQT)
  have s₂MD : s₂.regs dMD = m₀ + k :=
    (hs₂_r dMD (by decide)).trans ((hs₁_r dMD (by decide)).trans hMD)
  have s₂Occ : s₂.regs dOcc = occ :=
    (hs₂_r dOcc (by decide)).trans ((hs₁_r dOcc (by decide)).trans hOcc)
  have s₂K : s₂.regs dK = k := (hs₂_r dK (by decide)).trans ((hs₁_r dK (by decide)).trans hK)
  -- Step 3: branch on whether `J` is already in `H`
  let brCode : Code .standard 84 :=
    Code.branch (.eq dDynResR dZero)
      ((ram[
        dS3 ← dQTail; dS0 ← dS1 + dS2; dS0 ← dVidBase + dS0; *dS0 ← dS3;
        dS0 ← dVLo + dS3; *dS0 ← dS1; dS0 ← dVHi + dS3; *dS0 ← dS2;
        dQTail ← dQTail + dOne; dDynBaseR ← dDynBase; dDynLoR ← dS1; dDynHiR ← dS2
      ]).seq (dynSetInsertCode.rename detDynEmbed))
      (ram[ dS0 ← dS1 + dS2; dS0 ← dVidBase + dS0; dS3 ← *dS0 ])
  obtain ⟨s₃, qTail', qInt', dstId, hs₃, hB₃, s₃QH, s₃QT, s₃MD, s₃Occ, s₃K, s₃S3, s₃S4,
      hqT_le, hdst_lt, hqInt_ext, hqInt_dst, hQ₃, hs₃_pre, hs₃_out⟩ :
      ∃ z qTail' qInt' dstId, ExecWithin w brCode s₂ z 23 ∧
        DetBaseRegs n m z ∧ z.regs dQHead = qHead ∧ z.regs dQTail = qTail' ∧
        z.regs dMD = m₀ + k ∧ z.regs dOcc = occ ∧ z.regs dK = k ∧
        z.regs dS3 = dstId ∧ z.regs dS4 = code a ∧
        qTail ≤ qTail' ∧ dstId < qTail' ∧
        (∀ id < qTail, qInt' id = qInt id) ∧ qInt' dstId = J ∧
        DetQueueInv A w m qTail' qInt' z.mem ∧
        (∀ addr < detDynAddr n m, z.mem addr = s.mem addr) ∧
        (∀ addr ≥ detOutEAddr n m, z.mem addr = s.mem addr) := by
    by_cases hJmem : J ∈ (Finset.range qTail).image qInt
    · -- Existing vertex (`dDynResR = 1 ≠ 0`, takes `neg` branch)
      have hres1 : s₂.regs dDynResR = 1 := s₂Res.trans (hySr_iff.2 hJmem)
      have hnc : ¬ (Cond.eq dDynResR dZero).Holds s₂ := by
        change s₂.regs dDynResR ≠ s₂.regs dZero
        rw [hres1, hB₂.2.2.2.2.2.2.2.2.2.2.2.1]; decide
      obtain ⟨dstId, hdstR, hdstEq⟩ := Finset.mem_image.1 hJmem
      have hdstLt : dstId < qTail := Finset.mem_range.1 hdstR
      have hmVid : s₂.mem (detVidAddr n m + (J.lo.val + J.hi.val)) = dstId := by
        rw [hs₂_mem, ← Interval.endpointSum_eq, ← hdstEq]; exact hQ.vid dstId hdstLt
      obtain ⟨z, hz, hz_mem, hz_r, hz3, hz4⟩ :=
        detInnerEdgeOld_spec hfit J.lo.isLt J.hi.isLt hB₂ s₂S1 s₂S2 hmVid
      have hz_s : z.mem = s.mem := hz_mem.trans hs₂_mem
      refine ⟨z, qTail, qInt, dstId, (ExecWithin.branch_neg hnc hz).mono (by lia),
        detBaseRegs_of_eq hB₂ (fun reg h _ _ _ _ _ ↦ hz_r reg (by lia)),
        (hz_r dQHead (by decide)).trans s₂QH, (hz_r dQTail (by decide)).trans s₂QT,
        (hz_r dMD (by decide)).trans s₂MD, (hz_r dOcc (by decide)).trans s₂Occ,
        (hz_r dK (by decide)).trans s₂K, hz3, hz4.trans s₂S4, le_rfl, hdstLt,
        fun _ _ ↦ rfl, hdstEq, by simpa only [hz_s] using hQ,
        fun addr _ ↦ congrFun hz_s addr, fun addr _ ↦ congrFun hz_s addr⟩
    · -- New vertex (`dDynResR = 0`, takes `pos` branch)
      have hres0 : s₂.regs dDynResR = 0 := by
        have hne1 : ySr.regs DynSetReg.rRes ≠ 1 := fun h ↦ hJmem (hySr_iff.1 h)
        rw [s₂Res]; omega
      have hc : (Cond.eq dDynResR dZero).Holds s₂ := by
        change s₂.regs dDynResR = s₂.regs dZero
        rw [hres0, hB₂.2.2.2.2.2.2.2.2.2.2.2.1]
      have hqT_lt_nD : qTail + 1 ≤ detNumVertices A := by
        classical
        rw [detNumVertices_eq_card]
        have hsub' : insert J ((Finset.range qTail).image qInt) ⊆ detReachFinset A := by
          intro I hI
          rcases Finset.mem_insert.1 hI with rfl | hI'
          · exact mem_detReachFinset.2 hJreach
          · exact mem_detReachFinset.2 (hSC hI')
        have hcard_img : ((Finset.range qTail).image qInt).card = qTail := by
            rw [Finset.card_image_of_injOn (fun i hi j hj h ↦ by
              simp only [Finset.coe_range, Set.mem_Iio] at hi hj; exact hQ.inj i j hi hj h),
            Finset.card_range]
        have hle := Finset.card_le_card hsub'
        rw [Finset.card_insert_of_notMem hJmem, hcard_img] at hle
        exact hle
      have hqT_lt_2n : qTail < 2 * n := by omega
      obtain ⟨u, hu, hu_r, huQT, hu3, hu4, hudB, hudL, hudH, hu_mem⟩ :=
        detInnerEdgeNewPrep_spec hfit hqT_lt_2n J.lo.isLt J.hi.isLt hB₂ s₂QT s₂S1 s₂S2
      have hu_dyn :
          DynSetRep (n := n) w (detDynAddr n m) u.mem ((Finset.range qTail).image qInt) := by
        have hEq :
            ∀ q < dynSetWords n w, u.mem (detDynAddr n m + q) = s.mem (detDynAddr n m + q) := by
          intro q hq
          have hq2 : q < 2 * n := lt_of_lt_of_le hq (dynSetWords_le_two_mul hw)
          have h1 : detDynAddr n m + q ≠ detVHiAddr n m + qTail := by lia
          have h2 : detDynAddr n m + q ≠ detVLoAddr n m + qTail := by lia
          have h3 : detDynAddr n m + q ≠ detVidAddr n m + (J.lo.val + J.hi.val) := by lia
          rw [hu_mem, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3, hs₂_mem]
        exact ⟨fun q hq ↦ by
          rw [hEq q hq]; exact hQ.dyn.words_fit q hq,
          fun k hk ↦ by
          rw [hEq _ (div_lt_dynSetWords hw hk)]; exact hQ.dyn.bit_iff k hk,
          fun k hk1 hk2 ↦ by
            have hq : k / w < dynSetWords n w := (Nat.div_lt_iff_lt_mul hw).2 (by omega)
            rw [hEq _ hq]; exact hQ.dyn.pad_zero k hk1 hk2⟩
      obtain ⟨yIns, hyIns, hDyn_ins, hmod_ins, _, _, _⟩ :=
        dynSetInsert_spec hw hfit_2n hfit_dynW (x := u.comap detDynEmbed)
          (by simpa only [Data.comap_mem] using hu_dyn) hudB hudL hudH
      let z := yIns.extend detDynEmbed u
      have hz : ExecWithin w (dynSetInsertCode.rename detDynEmbed) u z 10 :=
        hyIns.rename detDynEmbed_injective
      have hz_r : ∀ reg : Fin 84, reg.val < 28 → z.regs reg = u.regs reg := fun reg hreg ↦ by
        dsimp only [z]; rw [Data.extend_regs_of_notMem]
        rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [detDynEmbed] at this; lia
      have hdisj_ins : ∀ addr, addr < detDynAddr n m ∨ detVidAddr n m ≤ addr →
          z.mem addr = u.mem addr := fun addr haddr ↦ by
        change yIns.mem addr = u.mem addr
        rw [hmod_ins addr (by
          have := dynSetWords_le_two_mul (n := n) hw
          simp only [Block.mem_footprint, Block.Owns]; lia), Data.comap_mem]
      let qInt' : ℕ → Interval n := Function.update qInt qTail J
      have himg' : (Finset.range (qTail + 1)).image qInt' =
          insert J ((Finset.range qTail).image qInt) := by
        ext I
        simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
        constructor
        · rintro ⟨id, hid, rfl⟩
          by_cases heq : id = qTail
          · subst heq; exact Or.inl (Function.update_self _ _ _)
          · exact Or.inr ⟨id, by omega, (Function.update_of_ne heq _ _).symm⟩
        · rintro (rfl | ⟨id, hid, rfl⟩)
          · exact ⟨qTail, by
          omega, Function.update_self _ _ _⟩
          · exact ⟨id, by omega, Function.update_of_ne (by omega) _ _⟩
      have hQ' : DetQueueInv A w m (qTail + 1) qInt' z.mem := by
        refine ⟨by omega, hqT_lt_nD, by
            dsimp only [qInt']; rw [Function.update_of_ne (by have := hQ.pos; omega), hQ.start_eq],
          fun id hid ↦ by
            by_cases heq : id = qTail
            · subst heq; simp only [qInt', Function.update_self]; exact hJreach
            · simp only [qInt', Function.update_of_ne heq]; exact hQ.reach id (by omega),
          fun i₁ i₂ h1 h2 heq ↦ by
            by_cases e1 : i₁ = qTail <;> by_cases e2 : i₂ = qTail
            · omega
            · subst e1
              simp only [qInt', Function.update_self, Function.update_of_ne e2] at heq
              exact absurd (Finset.mem_image.2 ⟨i₂, Finset.mem_range.2 (by omega), heq.symm⟩) hJmem
            · subst e2
              simp only [qInt', Function.update_self, Function.update_of_ne e1] at heq
              exact absurd (Finset.mem_image.2 ⟨i₁, Finset.mem_range.2 (by omega), heq⟩) hJmem
            · simp only [qInt', Function.update_of_ne e1, Function.update_of_ne e2] at heq
              exact hQ.inj i₁ i₂ (by omega) (by omega) heq,
          fun id hid ↦ ?_, fun id hid ↦ ?_, fun id hid ↦ ?_, ?_⟩
        · rw [hdisj_ins _ (Or.inr (by lia)), hu_mem,
            Function.update_of_ne (by lia)]
          by_cases heq : id = qTail
          · subst heq; simp only [qInt', Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by
              have := J.lo.isLt; have := J.hi.isLt; lia), hs₂_mem]
            simp only [qInt', Function.update_of_ne heq]; exact hQ.vlo id (by omega)
        · rw [hdisj_ins _ (Or.inr (by lia)), hu_mem]
          by_cases heq : id = qTail
          · subst heq; simp only [qInt', Function.update_self]
          · rw [Function.update_of_ne (by omega), Function.update_of_ne (by lia),
              Function.update_of_ne (by have := J.lo.isLt; have := J.hi.isLt; lia), hs₂_mem]
            simp only [qInt', Function.update_of_ne heq]; exact hQ.vhi id (by omega)
        · rw [hdisj_ins _ (Or.inr (by lia)), hu_mem,
            Function.update_of_ne (by
              have := (qInt' id).lo.isLt; have := (qInt' id).hi.isLt
              rw [Interval.endpointSum_eq]; lia),
            Function.update_of_ne (by
              have := (qInt' id).lo.isLt; have := (qInt' id).hi.isLt
              rw [Interval.endpointSum_eq]; lia)]
          by_cases heq : id = qTail
          · subst heq
            simp only [qInt', Function.update_self, Interval.endpointSum_eq]
          · have hneq_int : qInt id ≠ J := fun h ↦
              hJmem (Finset.mem_image.2 ⟨id, Finset.mem_range.2 (by omega), h⟩)
            have hneq_sum : (qInt id).endpointSum ≠ J.endpointSum := fun hs ↦
              hneq_int (hC.endpointSum_injOn (hQ.reach id (by omega)) hJreach hs)
            simp only [qInt', Function.update_of_ne heq]
            rw [Function.update_of_ne (by rw [← Interval.endpointSum_eq]; omega), hs₂_mem]
            exact hQ.vid id (by omega)
        · rw [himg']; exact hDyn_ins
      refine ⟨z, qTail + 1, qInt', qTail, (ExecWithin.branch_pos hc (hu.seq hz)).mono (by omega),
        detBaseRegs_of_eq hB₂ (fun reg h _ _ hQT' _ _ ↦
          (hz_r reg (by omega)).trans (hu_r reg (by omega) hQT')),
        (hz_r dQHead (by decide)).trans ((hu_r dQHead (by decide) (by decide)).trans s₂QH),
        (hz_r dQTail (by decide)).trans huQT,
        (hz_r dMD (by decide)).trans ((hu_r dMD (by decide) (by decide)).trans s₂MD),
        (hz_r dOcc (by decide)).trans ((hu_r dOcc (by decide) (by decide)).trans s₂Occ),
        (hz_r dK (by decide)).trans ((hu_r dK (by decide) (by decide)).trans s₂K),
        (hz_r dS3 (by decide)).trans hu3,
        (hz_r dS4 (by decide)).trans (hu4.trans s₂S4),
        by omega, by omega, fun id hid ↦ Function.update_of_ne (by omega) _ _,
        Function.update_self _ _ _, hQ', fun addr haddr ↦ ?_, fun addr haddr ↦ ?_⟩
      · rw [hdisj_ins addr (Or.inl haddr), hu_mem,
          Function.update_of_ne (by lia),
          Function.update_of_ne (by lia),
          Function.update_of_ne (by lia), hs₂_mem]
      · rw [hdisj_ins addr (Or.inr (by lia)),
          hu_mem, Function.update_of_ne (by lia),
          Function.update_of_ne (by lia),
          Function.update_of_ne (by
            have := J.lo.isLt; have := J.hi.isLt; lia), hs₂_mem]
  -- Step 4: emit edge `(qHead, dstId, code a)` at `detOutEAddr + 3 * (m₀ + k)`
  obtain ⟨z, hz, hz_r, hzMD, hzK, hz_mem⟩ :=
    detInnerEdgeEmit_spec hfit hm_lt (by lia) hB₃ s₃QH s₃MD s₃S3 s₃S4 s₃K
  have hdisj_emit : ∀ addr < detOutEAddr n m, z.mem addr = s₃.mem addr := fun addr haddr ↦ by
    rw [hz_mem, Function.update_of_ne (by lia), Function.update_of_ne (by lia),
      Function.update_of_ne (by lia)]
  have hQ_z : DetQueueInv A w m qTail' qInt' z.mem := by
    have hqT'_le : qTail' ≤ 2 * n := hQ₃.le_nD.trans hnD_le
    refine ⟨hQ₃.pos, hQ₃.le_nD, hQ₃.start_eq, hQ₃.reach, hQ₃.inj,
      fun id hid ↦ by
        rw [hdisj_emit _ (by lia)]; exact hQ₃.vlo id hid,
      fun id hid ↦ by
        rw [hdisj_emit _ (by lia)]; exact hQ₃.vhi id hid,
      fun id hid ↦ by
        rw [hdisj_emit _ (by
          have := (qInt' id).lo.isLt; have := (qInt' id).hi.isLt
          rw [Interval.endpointSum_eq]; lia)]
        exact hQ₃.vid id hid, ?_⟩
    have hdyn_eq :
        ∀ q < dynSetWords n w, z.mem (detDynAddr n m + q) = s₃.mem (detDynAddr n m + q) :=
      fun q hq ↦ hdisj_emit _ (by
         have := dynSetWords_le_two_mul (n := n) hw
         lia)
    exact ⟨fun q hq ↦ by
      rw [hdyn_eq q hq]; exact hQ₃.dyn.words_fit q hq,
      fun j hj ↦ by
      rw [hdyn_eq _ (div_lt_dynSetWords hw hj)]; exact hQ₃.dyn.bit_iff j hj,
      fun j hj1 hj2 ↦ by
        have hq : j / w < dynSetWords n w := (Nat.div_lt_iff_lt_mul hw).2 (by omega)
        rw [hdyn_eq _ hq]; exact hQ₃.dyn.pad_zero j hj1 hj2⟩
  refine ⟨z, qTail', qInt', dstId, (hs₁.seq (hs₂.seq (hs₃.seq hz))).mono (by omega),
    detBaseRegs_of_eq hB₃ (fun reg h _ _ _ hMD' _ ↦ hz_r reg (by omega) hMD'),
    (hz_r dQHead (by decide) (by decide)).trans s₃QH,
    (hz_r dQTail (by decide) (by decide)).trans s₃QT,
    hzMD, (hz_r dOcc (by decide) (by decide)).trans s₃Occ, hzK,
    hqT_le, hdst_lt, hqInt_ext, hqInt_dst, hQ_z,
    fun addr haddr ↦ (hdisj_emit addr (by lia)).trans (hs₃_pre addr haddr),
    fun e he off hoff ↦ by
        rw [hz_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hs₃_out _ (by omega)],
    by
      rw [hz_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_self],
    by rw [hz_mem, Function.update_of_ne (by omega), Function.update_self],
    by rw [hz_mem, Function.update_self]⟩

end InnerEdge

/-! ### Phase 2 Outer BFS Step (`detBfsStepCode_spec`) and Complete BFS Loop -/

section BFSLoop

variable {n : ℕ} {α : Type*} [LinearOrder α] [Fintype α]

/-- Factored setup of `detBfsStepCode`: load `[vLo[qHead], vHi[qHead]]` into `EdgeDisc` query
registers (`9` instructions). -/
private theorem detBfsSetup_spec {m nD mD w qHead lo hi : ℕ}
    (hfit : Fits w (detMaxWord n m nD mD)) (hqH : qHead < 2 * n)
    {s : Data 84} (hB : DetBaseRegs n m s) (hQH : s.regs dQHead = qHead)
    (hmLo : s.mem (detVLoAddr n m + qHead) = lo) (hmHi : s.mem (detVHiAddr n m + qHead) = hi) :
    let pSetup : Code .standard 84 := ram[
      dS0 ← dVLo + dQHead; dS1 ← *dS0; dS0 ← dVHi + dQHead; dS2 ← *dS0;
      dEdN ← dN; dEdM ← dM; dEdEb ← dEdBase; dEdI ← dS1; dEdJ ← dS2 ]
    ∃ z, ExecWithin w pSetup s z 9 ∧ z.mem = s.mem ∧
      (∀ reg : Fin 84, reg.val < 23 → z.regs reg = s.regs reg) ∧
      z.regs dEdN = n ∧ z.regs dEdM = m ∧ z.regs dEdEb = detEdAddr n m ∧
      z.regs dEdI = lo ∧ z.regs dEdJ = hi := by
  intro pSetup
  refine WP.exists_execWithin (by
    dsimp only [pSetup]
    wram_exec [hB.1, hB.2.1, hB.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1, hQH]
    · refine ⟨rfl, fun reg hreg ↦ ?_, by
        wram_simp, by wram_simp, by wram_simp,
        by wram_simp [hmLo], by wram_simp [hmHi]⟩
      have h1 : reg ≠ dS0 := fun h ↦ by subst h; simp at hreg
      have h2 : reg ≠ dS1 := fun h ↦ by subst h; simp at hreg
      have h3 : reg ≠ dS2 := fun h ↦ by subst h; simp at hreg
      have h4 : reg ≠ dEdN := fun h ↦ by subst h; simp [dEdN, detEdEmbed] at hreg
      have h5 : reg ≠ dEdM := fun h ↦ by subst h; simp [dEdM, detEdEmbed] at hreg
      have h6 : reg ≠ dEdEb := fun h ↦ by subst h; simp [dEdEb, detEdEmbed] at hreg
      have h7 : reg ≠ dEdI := fun h ↦ by subst h; simp [dEdI, detEdEmbed] at hreg
      have h8 : reg ≠ dEdJ := fun h ↦ by subst h; simp [dEdJ, detEdEmbed] at hreg
      wram_simp [h1, h2, h3, h4, h5, h6, h7, h8]
    all_goals exact hfit.of_le (by lia))

/-- Factored post-query step: copy `dEdOcc` to `dOcc` and zero `dK` (`2` instructions). -/
private theorem detBfsPostQuery_spec {w occ : ℕ} {s : Data 84} (hOcc : s.regs dEdOcc = occ) :
    let pPost : Code .standard 84 := ram[ dOcc ← dEdOcc; dK ← #0 ]
    ∃ z, ExecWithin w pPost s z 2 ∧ z.mem = s.mem ∧
      (∀ reg : Fin 84, reg.val < 21 → z.regs reg = s.regs reg) ∧
      z.regs dOcc = occ ∧ z.regs dK = 0 := by
  intro pPost
  refine WP.exists_execWithin (by
    dsimp only [pPost]
    wram_exec [hOcc]
    refine ⟨rfl, fun reg hreg ↦ ?_, by wram_simp, by wram_simp⟩
    have h1 : reg ≠ dOcc := fun h ↦ by subst h; simp at hreg
    have h2 : reg ≠ dK := fun h ↦ by subst h; simp at hreg
    wram_simp [h1, h2])

omit [Fintype α] in
private theorem edgeDiscRep_of_eq_block {m eb : ℕ}
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {mem mem' : ℕ → ℕ}
    (hrep : EdgeDiscRep A code m eb mem)
    (heq : ∀ a, (Block.mk eb (edSpace n m)).Owns a → mem' a = mem a) :
    EdgeDiscRep A code m eb mem' :=
  ⟨csrEncodes_of_eq hrep.csr (fun a ha ↦ heq a (by simp only [Block.Owns] at ha ⊢; lia)),
   fun hm ↦ crqRep_of_eq false hm (hrep.crq_first hm)
     (fun _ he ↦ heq _ (by simp only [Block.Owns]; lia))
     (fun a ha ↦ heq a (by simp only [Block.Owns] at ha ⊢; lia)),
   fun hm ↦ crqRep_of_eq true hm (hrep.crq_last hm)
     (fun _ he ↦ heq _ (by simp only [Block.Owns]; lia))
     (fun a ha ↦ heq a (by simp only [Block.Owns] at ha ⊢; lia))⟩

/-- Complete outer BFS step (`detBfsStepCode_spec`): expands vertex `qHead` with `occ` distinct
outgoing labels in `≤ 616 * occ + 394` instructions, preserving `DetBFSInv` and advancing
`dQHead ↦ qHead + 1` and `dMD ↦ dMD + occ`. -/
private theorem detBfsStepCode_spec {w : ℕ} {A : Automaton (Fin n) α} {code : α ↪o ℕ}
    (hA : A.IsWheelerNFA)
    (hfit : Fits w (detMaxWord n A.numEdges (detNumVertices A) (wheelerDet A).numEdges))
    (hw : 0 < w) {s : Data 84} (hInv : DetBFSInv A code w A.numEdges s)
    (hcond : (Cond.lt dQHead dQTail).Holds s) :
    let m := A.numEdges
    ∃ y occ, ExecWithin w detBfsStepCode s y (616 * occ + 394) ∧
      DetBFSInv A code w m y ∧
      y.regs dQHead = s.regs dQHead + 1 ∧
      y.regs dMD = s.regs dMD + occ ∧
      y.regs dMD ≤ (wheelerDet A).numEdges := by
  intro m
  change Fits w (detMaxWord n m (detNumVertices A) (wheelerDet A).numEdges) at hfit
  have hlt : s.regs dQHead < s.regs dQTail := by simpa only [Cond.holds_lt] using hcond
  set qHead := s.regs dQHead with hQH_eq
  set qTail₀ := s.regs dQTail with hQT_eq
  set m₀ := s.regs dMD with hMD_eq
  obtain ⟨qInt₀, hQ₀, hE₀⟩ := hInv.state
  let I : Interval n := qInt₀ qHead
  let occ : ℕ := (intervalOutLabels A I).card
  have hnD_le : detNumVertices A ≤ 2 * n := detNumVertices_le_two_mul hA
  have hqH_lt_2n : qHead < 2 * n := by have := hQ₀.le_nD; omega
  have hm_sum_le : m₀ + occ ≤ (wheelerDet A).numEdges := by
    have hsum := detQueueInv_sum_edges_le hA.isWheeler hQ₀ (by omega : qHead + 1 ≤ qTail₀)
    rw [Finset.sum_range_succ, ← hE₀.count_eq] at hsum
    exact hsum
  have hocc_le_m : occ ≤ m := by
    have hsub : intervalOutLabels A I ⊆ A.edges.image (fun e ↦ e.2.2) := by
      intro a ha
      obtain ⟨v, hv⟩ := mem_intervalOutLabels.1 ha
      obtain ⟨u, _, hedge⟩ := (Automaton.mem_stepSet_iff _ _ _ _).1 hv
      exact Finset.mem_image.2 ⟨(u, v, a), hedge, rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
      rw [← Automaton.numEdges_eq]))
  -- 1. Setup EdgeDiscovery query
  obtain ⟨s₁, hs₁, hs₁_mem, hs₁_r, s₁N, s₁M, s₁Eb, s₁I, s₁J⟩ :=
    detBfsSetup_spec hfit hqH_lt_2n hInv.base hQH_eq.symm (hQ₀.vlo qHead hlt) (hQ₀.vhi qHead hlt)
  -- 2. Run `edgeDiscQueryCode.rename detEdEmbed`
  have hfit_ed : Fits w (detEdAddr n m + edSpace n m) := hfit.of_le (by lia)
  obtain ⟨yEd, hyEd, _, _, _, _, _, hyEd_occ, hyEd_ok, hyEd_cov, hyEd_inj, hyEd_rep, hmodEd⟩ :=
    edgeDiscQueryCode_spec hA.isWheeler
      (by simpa only [Data.comap_mem, hs₁_mem] using hInv.ed) I hfit_ed
      (x := s₁.comap detEdEmbed) s₁N s₁M s₁Eb s₁I s₁J
  let s₂ := yEd.extend detEdEmbed s₁
  have hs₂ : ExecWithin w (edgeDiscQueryCode.rename detEdEmbed) s₁ s₂ (560 * occ + 380) :=
    hyEd.rename detEdEmbed_injective
  have hs₂_r : ∀ reg : Fin 84, reg.val < 28 → s₂.regs reg = s₁.regs reg := fun reg hreg ↦ by
    dsimp only [s₂]; rw [Data.extend_regs_of_notMem]
    rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [detEdEmbed] at this; omega
  have hs₂_mem_ge : ∀ addr ≥ detFinPrefAddr n m, s₂.mem addr = s.mem addr := fun addr ha ↦ by
    change yEd.mem addr = s.mem addr
    rw [hmodEd addr (by simp only [Block.mem_footprint, Block.Owns] at ha ⊢; lia),
      Data.comap_mem, hs₁_mem]
  have s₂EdOcc : s₂.regs dEdOcc = occ := by
    dsimp only [s₂, dEdOcc]
    exact (Data.extend_regs_of_eq detEdEmbed_injective yEd s₁ _ _ rfl).trans hyEd_occ
  -- 3. Post-query setup (`dOcc ← dEdOcc; dK ← #0`)
  obtain ⟨s₃, hs₃, hs₃_mem, hs₃_r, s₃Occ, s₃K⟩ := detBfsPostQuery_spec (w := w) s₂EdOcc
  have hs₃_ge : ∀ addr ≥ detFinPrefAddr n m, s₃.mem addr = s.mem addr :=
    fun addr ha ↦ (congrFun hs₃_mem addr).trans (hs₂_mem_ge addr ha)
  have hs₃_lt_dyn : ∀ addr < detDynAddr n m, s₃.mem addr = yEd.mem addr := fun addr _ ↦
    congrFun hs₃_mem addr
  have hs₃_rs (reg : Fin 84) (h : reg.val < 21) : s₃.regs reg = s.regs reg :=
    (hs₃_r reg h).trans ((hs₂_r reg (by omega)).trans (hs₁_r reg (by omega)))
  have hs₃_base : DetBaseRegs n m s₃ :=
    detBaseRegs_of_eq hInv.base (fun reg h _ _ _ _ _ ↦ hs₃_rs reg h)
  have s₃QH : s₃.regs dQHead = qHead := (hs₃_rs dQHead (by decide)).trans hQH_eq.symm
  have s₃QT : s₃.regs dQTail = qTail₀ := (hs₃_rs dQTail (by decide)).trans hQT_eq.symm
  have s₃MD : s₃.regs dMD = m₀ := (hs₃_rs dMD (by decide)).trans hMD_eq.symm
  -- 4. Inner loop (`ExecWithin.loop_count` over `k = 0 .. occ`)
  let InnerInv (k : ℕ) (t : Data 84) : Prop :=
    DetBaseRegs n m t ∧ t.regs dQHead = qHead ∧ t.regs dOcc = occ ∧ t.regs dMD = m₀ + k ∧
    k ≤ occ ∧ (∀ addr < detDynAddr n m, t.mem addr = s₃.mem addr) ∧
    ∃ qInt : ℕ → Interval n,
      qTail₀ ≤ t.regs dQTail ∧ (∀ id < qTail₀, qInt id = qInt₀ id) ∧
      DetQueueInv A w m (t.regs dQTail) qInt t.mem ∧
      DetEdgesInv A code m qHead (t.regs dQTail) m₀ qInt t.mem ∧
      (∀ j < k,
        let r := yEd.mem (edQAddr (detEdAddr n m) n m + j)
        let vId := t.mem (detOutEAddr n m + 3 * (m₀ + j) + 1)
        t.mem (detOutEAddr n m + 3 * (m₀ + j)) = qHead ∧ vId < t.regs dQTail ∧
        t.mem (detOutEAddr n m + 3 * (m₀ + j) + 2) = yEd.mem (edOrigAddr (detEdAddr n m) n m + r) ∧
        ∃ a : α, code a = yEd.mem (edOrigAddr (detEdAddr n m) n m + r) ∧
          (qInt vId).toSet = A.stepSet I.toSet a)
  have hQ_s₃ : DetQueueInv A w m qTail₀ qInt₀ s₃.mem := by
    have hge : ∀ addr ≥ detDynAddr n m, s₃.mem addr = s.mem addr := fun addr ha ↦
      hs₃_ge addr (by lia)
    exact ⟨hQ₀.pos, hQ₀.le_nD, hQ₀.start_eq, hQ₀.reach, hQ₀.inj,
      fun id hid ↦ (hge _ (by lia)).trans (hQ₀.vlo id hid),
      fun id hid ↦ (hge _ (by lia)).trans
        (hQ₀.vhi id hid),
      fun id hid ↦ (hge _ (by lia)).trans (hQ₀.vid id hid),
      ⟨fun q hq ↦ by
       rw [hge _ (Nat.le_add_right _ _)]; exact hQ₀.dyn.words_fit q hq,
       fun j hj ↦ by
       rw [hge _ (Nat.le_add_right _ _)]; exact hQ₀.dyn.bit_iff j hj,
       fun j hj1 hj2 ↦ by rw [hge _ (Nat.le_add_right _ _)]; exact hQ₀.dyn.pad_zero j hj1 hj2⟩⟩
  have hE_s₃ : DetEdgesInv A code m qHead qTail₀ m₀ qInt₀ s₃.mem := by
    have hge : ∀ addr ≥ detOutEAddr n m, s₃.mem addr = s.mem addr := fun addr ha ↦
      hs₃_ge addr (by lia)
    exact ⟨hE₀.count_eq,
      fun e he ↦ by
        rw [hge _ (by omega), hge _ (by omega), hge _ (by omega)]; exact hE₀.valid e he,
      fun e₁ e₂ h1 h2 c0 c1 c2 ↦ by
        rw [hge _ (by omega), hge _ (by omega)] at c0
        rw [hge _ (by omega), hge _ (by omega)] at c1
        rw [hge _ (by omega), hge _ (by omega)] at c2
        exact hE₀.nodup e₁ e₂ h1 h2 c0 c1 c2,
      fun uId hu a ha ↦ by
        obtain ⟨e, he, vId, hv, e0, e1, e2, hst⟩ := hE₀.complete uId hu a ha
        exact ⟨e, he, vId, hv, (hge _ (by omega)).trans e0, (hge _ (by omega)).trans e1,
          (hge _ (by omega)).trans e2, hst⟩⟩
  obtain ⟨s₄, hs₄, hInv₄, _⟩ := ExecWithin.loop_count (w := w) (index := dK) (limit := dOcc)
    (N := occ) (T := 54) (body := detInnerEdgeCode) (x := s₃) InnerInv (fun _ ht ↦ ht.2.2.1) (by
    intro t ht hk_lt
    obtain ⟨hBt, hQHt, hOcct, hMDt, _, hpre_t, qInt, hqT_ge, hqInt_0, hQt, hEt, hCur⟩ := ht
    set k := t.regs dK with hk_eq
    set r := yEd.mem (edQAddr (detEdAddr n m) n m + k)
    obtain ⟨hr_sig, a, ha_orig, hlo_le, hhi_lt, hstep⟩ := hyEd_ok k hk_lt
    have hr_lt_m : r < m := lt_of_lt_of_le hr_sig hyEd_rep.csr.sigma_le
    let J : Interval n :=
      ⟨⟨yEd.mem (edEloAddr (detEdAddr n m) n m + r), lt_of_le_of_lt hlo_le hhi_lt⟩,
       ⟨yEd.mem (edEhiAddr (detEdAddr n m) n m + r), hhi_lt⟩, hlo_le⟩
    have hJstep : J.toSet = A.stepSet (qInt qHead).toSet a := by
      rw [hqInt_0 qHead hlt]
      ext v; rw [Interval.mem_toSet, Interval.mem_iff, Fin.le_def, Fin.le_def]; exact (hstep v).symm
    have hmem_ed : ∀ addr < detFinPrefAddr n m, t.mem addr = yEd.mem addr := fun addr ha ↦
      (hpre_t addr (by lia)).trans
        (hs₃_lt_dyn addr (by lia))
    have hmQ : t.mem (edQAddr (detEdAddr n m) n m + k) = r :=
      hmem_ed _ (by lia)
    have hmLo : t.mem (edEloAddr (detEdAddr n m) n m + r) = J.lo.val :=
      hmem_ed _ (by lia)
    have hmHi : t.mem (edEhiAddr (detEdAddr n m) n m + r) = J.hi.val :=
      hmem_ed _ (by lia)
    have hmOrig : t.mem (edOrigAddr (detEdAddr n m) n m + r) = code a :=
      (hmem_ed _ (by lia)).trans ha_orig.symm
    obtain ⟨t', qTail', qInt', dstId, ht', hBt', t'QH, t'QT, t'MD, t'Occ, t'K, hqT_le', hdst_lt,
        hqInt_ext, hqInt_dst, hQt', ht'_pre, ht'_out, ht'e0, ht'e1, ht'e2⟩ :=
      detInnerEdgeCode_spec hA hfit hw (by omega) hk_lt hocc_le_m (by omega)
        hBt hQHt rfl hMDt hOcct hk_eq.symm hQt r hr_lt_m a J hJstep hmQ hmLo hmHi hmOrig
    have ho0 : ∀ e < m₀ + k, t'.mem (detOutEAddr n m + 3 * e) = t.mem (detOutEAddr n m + 3 * e) :=
      fun e he ↦ by simpa only [Nat.add_zero] using ht'_out e he 0 (by omega)
    have ho1 : ∀ e < m₀ + k,
        t'.mem (detOutEAddr n m + 3 * e + 1) = t.mem (detOutEAddr n m + 3 * e + 1) :=
      fun e he ↦ ht'_out e he 1 (by omega)
    have ho2 : ∀ e < m₀ + k,
        t'.mem (detOutEAddr n m + 3 * e + 2) = t.mem (detOutEAddr n m + 3 * e + 2) :=
      fun e he ↦ ht'_out e he 2 (by omega)
    change t'.mem (detOutEAddr n m + 3 * (m₀ + k)) = qHead at ht'e0
    change t'.mem (detOutEAddr n m + 3 * (m₀ + k) + 1) = dstId at ht'e1
    change t'.mem (detOutEAddr n m + 3 * (m₀ + k) + 2) = code a at ht'e2
    refine ⟨t', ht', ⟨hBt', t'QH, t'Occ, t'MD, by omega,
      fun addr ha ↦ (ht'_pre addr ha).trans (hpre_t addr ha),
      qInt', by omega, fun id hid ↦ (hqInt_ext id (by omega)).trans (hqInt_0 id hid),
      t'QT ▸ hQt', ?_, ?_⟩, t'K⟩
    · refine ⟨by
          rw [hEt.count_eq]
          exact Finset.sum_congr rfl fun id hid ↦ by
            rw [hqInt_ext id (by have := Finset.mem_range.1 hid; omega)],
        fun e he ↦ by
          rw [ho0 e (by omega), ho1 e (by omega), ho2 e (by omega)]
          obtain ⟨hu, hv, a', ha', hst⟩ := hEt.valid e he
          exact ⟨hu, by omega, a', ha', by rw [hqInt_ext _ hv, hqInt_ext _ (by omega)]; exact hst⟩,
        fun e₁ e₂ h1 h2 c0 c1 c2 ↦ by
          rw [ho0 e₁ (by omega), ho0 e₂ (by omega)] at c0
          rw [ho1 e₁ (by omega), ho1 e₂ (by omega)] at c1
          rw [ho2 e₁ (by omega), ho2 e₂ (by omega)] at c2
          exact hEt.nodup e₁ e₂ h1 h2 c0 c1 c2,
        fun uId hu a' ha' ↦ by
          have ha'' : a' ∈ intervalOutLabels A (qInt uId) := by
            rwa [hqInt_ext uId (by omega)] at ha'
          obtain ⟨e, he, vId, hv, e0, e1, e2, hst⟩ := hEt.complete uId hu a' ha''
          refine ⟨e, he, vId, by
            omega, (ho0 e (by omega)).trans e0,
            (ho1 e (by omega)).trans e1, (ho2 e (by omega)).trans e2, ?_⟩
          rw [hqInt_ext vId hv, hqInt_ext uId (by omega)]; exact hst⟩
    · intro j hj
      by_cases hjk : j = k
      · subst hjk
        refine ⟨ht'e0, by rw [ht'e1, t'QT]; exact hdst_lt, ht'e2.trans ha_orig, a, ha_orig, ?_⟩
        rw [ht'e1, hqInt_dst, hJstep, hqInt_0 qHead hlt]
      · have hj_lt : j < k := by
          omega
        obtain ⟨he0, hv, he2, a', ha', hst⟩ := hCur j hj_lt
        rw [ho0 (m₀ + j) (by omega), ho1 (m₀ + j) (by omega), ho2 (m₀ + j) (by omega)]
        refine ⟨he0, by omega, he2, a', ha', ?_⟩
        rw [hqInt_ext _ hv]; exact hst)
    (by rw [s₃K]; exact Nat.zero_le _)
    ⟨hs₃_base, s₃QH, s₃Occ, by
      rw [s₃K, Nat.add_zero]; exact s₃MD, by rw [s₃K]; exact Nat.zero_le _,
      fun _ _ ↦ rfl, qInt₀, by rw [s₃QT], fun _ _ ↦ rfl, s₃QT ▸ hQ_s₃, s₃QT ▸ hE_s₃,
      fun _ h ↦ by rw [s₃K] at h; omega⟩
  -- 5. Increment `dQHead ← dQHead + dOne`
  obtain ⟨hB₄, s₄QH, _, s₄MD, _, hs₄_pre, qInt₄, hqT₄_ge, hqInt₄_0, hQ₄, hE₄, hCur₄⟩ := hInv₄
  have hfit_qH1 : Fits w (qHead + 1) := hfit.of_le (by lia)
  obtain ⟨y, hy, hy_r, hyQH, hy_mem⟩ :
      ∃ z, ExecWithin (B := .standard) w (ram[ dQHead ← dQHead + dOne ]) s₄ z 1 ∧
        (∀ reg : Fin 84, reg ≠ dQHead → z.regs reg = s₄.regs reg) ∧
        z.regs dQHead = qHead + 1 ∧ z.mem = s₄.mem := by
      refine WP.exists_execWithin (by
      wram_exec [s₄QH, hB₄.2.2.2.2.2.2.2.2.2.2.1]
      exact ⟨fun reg hne ↦ by wram_simp [hne], by wram_simp, rfl⟩)
  -- Assemble `DetBFSInv` for `y`
  have hB_y : DetBaseRegs n m y :=
    detBaseRegs_of_eq hB₄ (fun reg _ _ hne _ _ _ ↦ hy_r reg hne)
  have hyQT : y.regs dQTail = s₄.regs dQTail := hy_r dQTail (by decide)
  have hyMD : y.regs dMD = m₀ + occ := (hy_r dMD (by decide)).trans s₄MD
  have hy_ed_eq : ∀ a, (Block.mk (detEdAddr n m) (edSpace n m)).Owns a → y.mem a = yEd.mem a :=
    fun a ha ↦ by
      simp only [Block.Owns] at ha
      rw [hy_mem, hs₄_pre a (by lia),
        hs₃_lt_dyn a (by lia)]
  have hy_ed : EdgeDiscRep A code m (detEdAddr n m) y.mem :=
    edgeDiscRep_of_eq_block hyEd_rep hy_ed_eq
  have hy_fp : ∀ k ≤ n, y.mem (detFinPrefAddr n m + k) = detAcceptRank A k := fun k hk ↦ by
    rw [hy_mem, hs₄_pre _ (by lia), hs₃_ge _ (by lia)]
    exact hInv.finPref k hk
  have hE_y : DetEdgesInv A code m (qHead + 1) (s₄.regs dQTail) (m₀ + occ) qInt₄ s₄.mem := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.sum_range_succ, ← hE₄.count_eq, hqInt₄_0 qHead hlt]
    · intro e he
      by_cases he0 : e < m₀
      · obtain ⟨hu, hv, a, ha, hst⟩ := hE₄.valid e he0
        exact ⟨by omega, hv, a, ha, hst⟩
      · set j := e - m₀
        have hj : j < occ := by omega
        have heq : m₀ + j = e := by omega
        obtain ⟨h0, hv, h2, a, ha, hst⟩ := hCur₄ j hj
        rw [heq] at h0 hv h2 hst
        refine ⟨by rw [h0]; omega, hv, a, ha.trans h2.symm, ?_⟩
        rw [h0, hqInt₄_0 qHead hlt]; exact hst
    · intro e₁ e₂ h1 h2 c0 c1 c2
      by_cases p1 : e₁ < m₀ <;> by_cases p2 : e₂ < m₀
      · exact hE₄.nodup e₁ e₂ p1 p2 c0 c1 c2
      · have hu1 := (hE₄.valid e₁ p1).1; have h02 := (hCur₄ (e₂ - m₀) (by omega)).1
        rw [show m₀ + (e₂ - m₀) = e₂ by omega] at h02; omega
      · have hu2 := (hE₄.valid e₂ p2).1; have h01 := (hCur₄ (e₁ - m₀) (by omega)).1
        rw [show m₀ + (e₁ - m₀) = e₁ by omega] at h01; omega
      · set j₁ := e₁ - m₀; set j₂ := e₂ - m₀
        have h21 := (hCur₄ j₁ (by omega)).2.2.1; have h22 := (hCur₄ j₂ (by omega)).2.2.1
        rw [show m₀ + j₁ = e₁ by omega] at h21; rw [show m₀ + j₂ = e₂ by omega] at h22
        rw [h21, h22] at c2
        have hr_eq : yEd.mem (edQAddr (detEdAddr n m) n m + j₁) =
            yEd.mem (edQAddr (detEdAddr n m) n m + j₂) := by
          rcases lt_trichotomy (yEd.mem (edQAddr (detEdAddr n m) n m + j₁))
              (yEd.mem (edQAddr (detEdAddr n m) n m + j₂)) with hlt' | heq' | hgt'
          · exact absurd c2
              (ne_of_lt (hyEd_rep.csr.orig_strict _ _ hlt' (hyEd_ok j₂ (by omega)).1))
          · exact heq'
          · exact absurd c2.symm
              (ne_of_lt (hyEd_rep.csr.orig_strict _ _ hgt' (hyEd_ok j₁ (by omega)).1))
        have := hyEd_inj j₁ j₂ (by omega) (by omega) hr_eq; omega
    · intro uId hu a ha
      by_cases hu_lt : uId < qHead
      · obtain ⟨e, he, vId, hv, e0, e1, e2, hst⟩ := hE₄.complete uId hu_lt a ha
        exact ⟨e, by omega, vId, hv, e0, e1, e2, hst⟩
      · have hu_eq : uId = qHead := by
          omega
        subst hu_eq
        rw [hqInt₄_0 qHead hlt] at ha
        obtain ⟨j, hj, hj_code⟩ := hyEd_cov a ha
        obtain ⟨h0, hv, h2, a', ha', hst⟩ := hCur₄ j hj
        have ha_eq : a' = a := code.injective (ha'.trans hj_code)
        subst ha_eq
        refine ⟨m₀ + j, by omega, _, hv, h0, rfl, h2.trans hj_code, ?_⟩
        rw [hqInt₄_0 qHead hlt]; exact hst
  have hchain := hs₁.seq (hs₂.seq (hs₃.seq (hs₄.seq hy)))
  rw [s₃K, Nat.sub_zero] at hchain
  refine ⟨y, occ, hchain.mono (by omega),
    ⟨hB_y, by
      omega, hy_ed, hy_fp, qInt₄, by rw [hyQT, hy_mem]; exact hQ₄,
      by rw [hyQH, hyQT, hyMD, hy_mem]; exact hE_y⟩,
    hyQH, hyMD, by rw [hyMD]; exact hm_sum_le⟩

/-- Complete Phase 2 outer BFS loop via potential `Φ(s) = 400 * (nD - qHead) + 620 * (mD - dMD)`.
Terminates in `≤ 400 * nD + 620 * mD + 2` instructions with `qHead = qTail = detNumVertices A`
and `dMD = (wheelerDet A).numEdges`. -/
private theorem detBfsLoop_spec {w : ℕ} {A : Automaton (Fin n) α} {code : α ↪o ℕ}
    (hA : A.IsWheelerNFA)
    (hfit : Fits w (detMaxWord n A.numEdges (detNumVertices A) (wheelerDet A).numEdges))
    (hw : 0 < w) {s₀ : Data 84} (hInv₀ : DetBFSInv A code w A.numEdges s₀)
    (hH₀ : s₀.regs dQHead = 0) (hMD₀ : s₀.regs dMD = 0) :
    let m := A.numEdges
    let nD := detNumVertices A
    let mD := (wheelerDet A).numEdges
    ∃ y, ExecWithin w (Code.loop (.lt dQHead dQTail) detBfsStepCode) s₀ y
        (400 * nD + 620 * mD + 2) ∧
      DetBFSInv A code w m y ∧ y.regs dQHead = nD ∧ y.regs dQTail = nD ∧ y.regs dMD = mD := by
  intro m nD mD
  let Φ : Data 84 → ℕ := fun t ↦ 400 * (nD - t.regs dQHead) + 620 * (mD - t.regs dMD)
  obtain ⟨y, hy, hInvy, hstop⟩ := ExecWithin.loop_potential (w := w) (cond := .lt dQHead dQTail)
    (body := detBfsStepCode) (fun t ↦ DetBFSInv A code w m t ∧ t.regs dMD ≤ mD) Φ (by
    intro x ⟨hxInv, hxMD⟩ hc
    obtain ⟨y', occ, hy', hy'Inv, hy'QH, hy'MD, hy'MD_le⟩ := detBfsStepCode_spec hA hfit hw hxInv hc
    obtain ⟨qInt, hQ, _⟩ := hxInv.state
    have hlt : x.regs dQHead < x.regs dQTail := by simpa only [Cond.holds_lt] using hc
    have hQH_lt : x.regs dQHead < nD := lt_of_lt_of_le hlt hQ.le_nD
    refine ⟨y', 616 * occ + 394, hy', ⟨hy'Inv, hy'MD_le⟩, ?_⟩
    dsimp only [Φ]
    rw [hy'QH, hy'MD]
    omega) ⟨hInv₀, by rw [hMD₀]; exact Nat.zero_le _⟩
  have hHT : y.regs dQHead = y.regs dQTail := by
    have hge : ¬ y.regs dQHead < y.regs dQTail := by simpa only [Cond.holds_lt] using hstop
    have hle := hInvy.1.head_le_tail
    omega
  obtain ⟨qInt, hQ, hE⟩ := hInvy.1.state
  -- BFS closure implies every reachable interval was discovered!
  have hS_eq : (Finset.range (y.regs dQTail)).image qInt = detReachFinset A := by
    refine reachableIntervals_eq_of_closed hA.isWheeler ?_ ?_ ?_
    · intro I hI
      obtain ⟨id, hid, rfl⟩ := Finset.mem_image.1 hI
      exact hQ.reach id (Finset.mem_range.1 hid)
    · exact Finset.mem_image.2 ⟨0, Finset.mem_range.2 hQ.pos, hQ.start_eq⟩
    · intro I hI a J hJstep
      obtain ⟨uId, huId, rfl⟩ := Finset.mem_image.1 hI
      have hu_lt : uId < y.regs dQHead := by rw [hHT]; exact Finset.mem_range.1 huId
      have ha_mem : a ∈ intervalOutLabels A (qInt uId) :=
        mem_intervalOutLabels.2 ⟨J.lo, hJstep ▸ lo_mem_toSet J⟩
      obtain ⟨_, _, vId, hvId, _, _, _, hstep⟩ := hE.complete uId hu_lt a ha_mem
      have hJeq : qInt vId = J := Interval.toSet_injective (hstep.trans hJstep.symm)
      exact Finset.mem_image.2 ⟨vId, Finset.mem_range.2 hvId, hJeq⟩
  have hinj : Set.InjOn qInt (Finset.range (y.regs dQTail) : Set ℕ) := fun i hi j hj h ↦ by
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj; exact hQ.inj i j hi hj h
  have hQT_eq : y.regs dQTail = nD := by
    calc
      y.regs dQTail = (Finset.range (y.regs dQTail)).card := (Finset.card_range _).symm
      _ = ((Finset.range (y.regs dQTail)).image qInt).card := (Finset.card_image_of_injOn hinj).symm
      _ = (detReachFinset A).card := by rw [hS_eq]
      _ = nD := (detNumVertices_eq_card A).symm
  have hMD_eq : y.regs dMD = mD := by
    rw [hE.count_eq, hHT, ← Finset.sum_image (f := fun I ↦ (intervalOutLabels A I).card) hinj,
      hS_eq, ← wheelerDet_numEdges_eq_sum hA.isWheeler]
  have hΦ₀ : Φ s₀ = 400 * nD + 620 * mD := by dsimp only [Φ]; rw [hH₀, hMD₀]; omega
  rw [hΦ₀] at hy
  exact ⟨y, hy, hInvy.1, hHT.trans hQT_eq, hQT_eq, hMD_eq⟩

end BFSLoop

/-! ### Theorem 1 (`thm:determinization`, `main.tex:119–121`, Section 4 & Appendix B) -/

section MainTheorem

variable {n : ℕ} {α : Type*} [LinearOrder α] [Fintype α]

/-- Construct the explicit `WDFAOutputDecoding` witness from the final memory of `wheelerDetCode`.
-/
private theorem detOutput_decodes {w : ℕ} {A : Automaton (Fin n) α} {code : α ↪o ℕ}
    {s₂ y : Data 84} (hInv₂ : DetBFSInv A code w A.numEdges s₂)
    (hH₂ : s₂.regs dQHead = detNumVertices A) (hT₂ : s₂.regs dQTail = detNumVertices A)
    (hMD₂ : s₂.regs dMD = (wheelerDet A).numEdges)
    (hyPtr : y.regs dOutPtr = detOutPtr n A.numEdges (wheelerDet A).numEdges)
    (hyLen : y.mem (detOutPtr n A.numEdges (wheelerDet A).numEdges) =
      2 + detNumVertices A + 3 * (wheelerDet A).numEdges)
    (hyND : y.mem (detOutPtr n A.numEdges (wheelerDet A).numEdges + 1) = detNumVertices A)
    (hyMD : y.mem (detOutPtr n A.numEdges (wheelerDet A).numEdges + 2) = (wheelerDet A).numEdges)
    (hyFin : ∀ id < detNumVertices A,
      y.mem (detOutPtr n A.numEdges (wheelerDet A).numEdges + 3 + id) =
        if detAcceptRank A (s₂.mem (detVLoAddr n A.numEdges + id)) <
          detAcceptRank A (s₂.mem (detVHiAddr n A.numEdges + id) + 1) then 1 else 0)
    (hyEdge : ∀ j < 3 * (wheelerDet A).numEdges,
      y.mem (detOutPtr n A.numEdges (wheelerDet A).numEdges + 3 + detNumVertices A + j) =
        s₂.mem (detOutEAddr n A.numEdges + j)) :
    WDFAOutputDecodes A code (outputList y.mem (y.regs dOutPtr)) := by
  classical
  set m := A.numEdges
  set nD := detNumVertices A
  set mD := (wheelerDet A).numEdges
  set ptr := detOutPtr n m mD
  set outList := outputList y.mem (y.regs dOutPtr)
  obtain ⟨qInt, hQ, hE⟩ := hInv₂.state
  rw [hT₂] at hQ hE; rw [hH₂, hMD₂] at hE
  have hlen : outList.length = 2 + nD + 3 * mD := by rw [length_outputList, hyPtr, hyLen]
  have hgetD : ∀ i < 2 + nD + 3 * mD, outList.getD i 0 = y.mem (ptr + 1 + i) := fun i hi ↦ by
    have hi' : i < outList.length := by rw [hlen]; exact hi
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
      getElem_outputList, hyPtr]
  have hf_inj : Function.Injective
      (fun i : Fin nD ↦ (⟨qInt i.val, hQ.reach i.val i.isLt⟩ : DetState A)) := fun i j heq ↦
    Fin.ext (hQ.inj i.val j.val i.isLt j.isLt (congrArg Subtype.val heq))
  have hcard_DS : Fintype.card (DetState A) = nD := by
    have h1 : Fintype.card (DetState A) = (detReachFinset A).card := by
      rw [Fintype.card_subtype]; rfl
    exact h1.trans (detNumVertices_eq_card A).symm
  let iso : Fin nD ≃ DetState A :=
    Equiv.ofBijective (fun i : Fin nD ↦ ⟨qInt i.val, hQ.reach i.val i.isLt⟩)
      ((Fintype.bijective_iff_injective_and_card _).2
        ⟨hf_inj, by rw [Fintype.card_fin, hcard_DS]⟩)
  let D_out : Automaton (Fin nD) α :=
    { edges := Finset.univ.filter fun e : Fin nD × Fin nD × α ↦
        (iso e.1, iso e.2.1, e.2.2) ∈ (wheelerDet A).edges
      start := ⟨0, hQ.pos⟩
      accept := Finset.univ.filter fun i : Fin nD ↦ iso i ∈ (wheelerDet A).accept }
  have hiso_start : iso D_out.start = (wheelerDet A).start :=
    Subtype.ext (show qInt 0 = ((wheelerDet A).start).1 by rw [hQ.start_eq, wheelerDet_start])
  have hiso_acc : ∀ i : Fin nD, i ∈ D_out.accept ↔ iso i ∈ (wheelerDet A).accept := fun i ↦ by
    simp [D_out]
  have hiso_edges : ∀ (i j : Fin nD) (a : α),
      (i, j, a) ∈ D_out.edges ↔ (iso i, iso j, a) ∈ (wheelerDet A).edges := fun i j a ↦ by
    simp [D_out]
  refine ⟨⟨nD, mD, rfl, rfl, hlen,
    (hgetD 0 (by omega)).trans hyND, (hgetD 1 (by omega)).trans hyMD,
    D_out, iso, rfl, hiso_start, ?_, hiso_acc, hiso_edges, ?_⟩⟩
  · intro i
    rw [hgetD (2 + i.val) (by omega), show ptr + 1 + (2 + i.val) = ptr + 3 + i.val by omega,
      hyFin i.val i.isLt, hQ.vlo i.val i.isLt, hQ.vhi i.val i.isLt]
    have hiff : detAcceptRank A (qInt i.val).lo.val < detAcceptRank A ((qInt i.val).hi.val + 1) ↔
        i ∈ D_out.accept := by rw [detAcceptRank_lt_iff, hiso_acc, mem_wheelerDet_accept]; rfl
    by_cases h : i ∈ D_out.accept
    · simp only [h, ↓reduceIte, hiff.2 h]
    · simp only [h, ↓reduceIte, show ¬ detAcceptRank A (qInt i.val).lo.val <
        detAcceptRank A ((qInt i.val).hi.val + 1) from fun hc ↦ h (hiff.1 hc)]
  · have hm_off (k off : ℕ) (hk : k < mD) (ho : off < 3) :
        initListMem outList (3 + nD + 3 * k + off) = s₂.mem (detOutEAddr n m + 3 * k + off) := by
      rw [initListMem_of_pos _ (by omega),
        show 3 + nD + 3 * k + off - 1 = 2 + nD + (3 * k + off) by omega,
        hgetD (2 + nD + (3 * k + off)) (by omega),
        show ptr + 1 + (2 + nD + (3 * k + off)) = ptr + 3 + nD + (3 * k + off) by omega,
        hyEdge (3 * k + off) (by omega)]
      congr 1; lia
    have hm0 (k : ℕ) (hk : k < mD) :
        initListMem outList (3 + nD + 3 * k) = s₂.mem (detOutEAddr n m + 3 * k) := by
      simpa only [Nat.add_zero] using hm_off k 0 hk (by lia)
    refine ⟨?_, ?_, ?_⟩
    · intro k hk
      obtain ⟨hu, hv, a, ha, hst⟩ := hE.valid k hk
      exact ⟨⟨s₂.mem (detOutEAddr n m + 3 * k), hu⟩, ⟨s₂.mem (detOutEAddr n m + 3 * k + 1), hv⟩, a,
        hm0 k hk, hm_off k 1 hk (by lia), (hm_off k 2 hk (by lia)).trans ha.symm,
        by rw [hiso_edges, mem_wheelerDet_edges]; exact hst⟩
    · intro k₁ k₂ h1 h2 c0 c1 c2
      rw [hm0 k₁ h1, hm0 k₂ h2] at c0
      rw [hm_off k₁ 1 h1 (by lia), hm_off k₂ 1 h2 (by lia)] at c1
      rw [hm_off k₁ 2 h1 (by lia), hm_off k₂ 2 h2 (by lia)] at c2
      exact hE.nodup k₁ k₂ h1 h2 c0 c1 c2
    · intro u v a hedge
      rw [hiso_edges, mem_wheelerDet_edges] at hedge
      have ha_out : a ∈ intervalOutLabels A (qInt u.val) :=
        mem_intervalOutLabels.2 ⟨(qInt v.val).lo, hedge ▸ lo_mem_toSet (qInt v.val)⟩
      obtain ⟨e, he, vId, hvId, e0, e1, e2, hst⟩ := hE.complete u.val u.isLt a ha_out
      have hv_eq : vId = v.val :=
        hQ.inj vId v.val hvId v.isLt (Interval.toSet_injective (hst.trans hedge.symm))
      subst hv_eq
      exact ⟨e, he, (hm0 e he).trans e0, (hm_off e 1 he (by omega)).trans e1,
        (hm_off e 2 he (by omega)).trans e2⟩

/-- **Theorem 1 (`thm:determinization`, `main.tex:119–121`, Section 4 & Appendix B)**: Given a
sorted Wheeler NFA `A` with `n` vertices and `m` edges (encoded as a flat list `input` via any
order embedding `code : α ↪o ℕ`), the fixed Word-RAM program `wheelerDetProgram` constructs its
Wheeler determinization `D` (including Appendix B accepting states) in `O(|A| + |D|)` worst-case
time (`≤ 673 * A.size + 641 * detSize A + 467` instructions). -/
theorem thm_determinization {w : ℕ} {A : Automaton (Fin n) α} {code : α ↪o ℕ} {input : List ℕ}
    (hA : A.IsWheelerNFA) (hIn : WNFAInputEncodes A code input)
    (hfit : Fits w (detMaxWord n A.numEdges (detNumVertices A) (wheelerDet A).numEdges)) :
    ∃ outList steps,
      ExecutesList w wheelerDetProgram (.init input) outList steps ∧
      steps ≤ 673 * A.size + 641 * detSize A + 467 ∧
      WDFAOutputDecodes A code outList := by
  set m := A.numEdges
  set nD := detNumVertices A
  set mD := (wheelerDet A).numEdges
  have hw : 0 < w := by
    by_contra h0; have hw0 : w = 0 := by omega
    subst hw0; have hlt : detMaxWord n m nD mD < 2 ^ 0 := hfit; lia
  have hfit_outE : Fits w (detOutEAddr n m) := hfit.of_le (by lia)
  -- Phase 1 (`O(|A|)`)
  obtain ⟨s₁, hs₁, hB₁, s₁H, s₁T, s₁MD, hEd₁, hFP₁, hDyn₁, hLo₁, hHi₁, hVid₁⟩ :=
    detInitPhaseCode_spec hA hIn hfit_outE
  have hInv₁ : DetBFSInv A code w m s₁ :=
    detInit_bfsInv hB₁ s₁H s₁T s₁MD hEd₁ hFP₁ hDyn₁ hLo₁ hHi₁ hVid₁
  -- Phase 2 (`O(|D|)`)
  obtain ⟨s₂, hs₂, hInv₂, s₂H, s₂T, s₂MD⟩ := detBfsLoop_spec hA hfit hw hInv₁ s₁H s₁MD
  -- Phase 4 (`O(|D|)`)
  have hv_lt : ∀ id < nD, s₂.mem (detVLoAddr n m + id) < n ∧ s₂.mem (detVHiAddr n m + id) < n := by
    obtain ⟨qInt, hQ, _⟩ := hInv₂.state
    rw [s₂T] at hQ
    intro id hid
    rw [hQ.vlo id hid, hQ.vhi id hid]
    exact ⟨(qInt id).lo.isLt, (qInt id).hi.isLt⟩
  obtain ⟨y, hy, hyPtr, hyLen, hyND, hyMD, hyFin, hyEdge⟩ :=
    detWriteOutCode_spec hfit (detNumVertices_le_two_mul hA) hInv₂.base s₂T s₂MD hInv₂.finPref hv_lt
  -- Combine into `ExecutesList` via `Exec.executesList`
  have htotal : ExecWithin w wheelerDetCode (.init input) y
      (46 * n + 673 * m + 416 * nD + 641 * mD + 466) :=
    (hs₁.seq (hs₂.seq hy)).mono (by omega)
  obtain ⟨tSteps, ht_le, ht_exec⟩ := htotal
  have hfit_out : Fits w (y.regs dOutPtr + (outputList y.mem (y.regs dOutPtr)).length) := by
    rw [length_outputList, hyPtr, hyLen]
    exact hfit.of_le (by lia)
  have hExecList : ExecutesList w wheelerDetProgram (.init input)
      (outputList y.mem (y.regs dOutPtr)) (tSteps + 1) :=
    ht_exec.executesList dOutPtr hfit_out
  have hbound : tSteps + 1 ≤ 673 * A.size + 641 * detSize A + 467 := by
    rw [Automaton.size_eq, Automaton.numVertices_eq, Fintype.card_fin, detSize_eq]
    omega
  exact ⟨outputList y.mem (y.regs dOutPtr), tSteps + 1, hExecList, hbound,
    detOutput_decodes hInv₂ s₂H s₂T s₂MD hyPtr hyLen hyND hyMD hyFin hyEdge⟩

/-- **Worst-case `O(n_A * σ)` determinization bound (`main.tex:210`)**: combining Theorem 1 with
`wheeler_card_edges_le` and `wheelerDet_size_le` yields `O(n_A * σ)` time in terms of vertex count
and alphabet size. -/
theorem thm_determinization_time_n_sigma {w : ℕ} {A : Automaton (Fin n) α} {code : α ↪o ℕ}
    {input : List ℕ} (hA : A.IsWheelerNFA) (hIn : WNFAInputEncodes A code input)
    (hfit : Fits w (detMaxWord n A.numEdges (detNumVertices A) (wheelerDet A).numEdges)) :
    ∃ outList steps,
      ExecutesList w wheelerDetProgram (.init input) outList steps ∧
      steps ≤ 1955 * A.numVertices * (Fintype.card α + 2) + 467 ∧
      WDFAOutputDecodes A code outList := by
  obtain ⟨outList, steps, hexec, hle, hdec⟩ := thm_determinization hA hIn hfit
  have hAsize : A.size ≤ A.numVertices * (Fintype.card α + 2) := by
    rw [Automaton.size_eq]
    have hE := Automaton.wheeler_card_edges_le hA.isWheeler
    have : A.numVertices + A.numVertices * (Fintype.card α + 1) =
        A.numVertices * (Fintype.card α + 2) := by ring
    omega
  have hDsize : detSize A ≤ 2 * A.numVertices * (Fintype.card α + 2) := wheelerDet_size_le hA
  refine ⟨outList, steps, hexec, ?_, hdec⟩
  calc
    steps ≤ 673 * A.size + 641 * detSize A + 467 := hle
    _ ≤ 673 * (A.numVertices * (Fintype.card α + 2)) +
        641 * (2 * A.numVertices * (Fintype.card α + 2)) + 467 := by omega
    _ = 1955 * A.numVertices * (Fintype.card α + 2) + 467 := by ring

/-- **Linear-time determinization for constant-size alphabets (`main.tex:210`)**: when
`Fintype.card α ≤ C`, Wheeler determinization runs in `O(n_A)` time. -/
theorem thm_determinization_linear_const_alphabet {w C : ℕ} {A : Automaton (Fin n) α}
    {code : α ↪o ℕ} {input : List ℕ} (hA : A.IsWheelerNFA) (hIn : WNFAInputEncodes A code input)
    (hC : Fintype.card α ≤ C)
    (hfit : Fits w (detMaxWord n A.numEdges (detNumVertices A) (wheelerDet A).numEdges)) :
    ∃ outList steps,
      ExecutesList w wheelerDetProgram (.init input) outList steps ∧
      steps ≤ 1955 * (C + 2) * A.numVertices + 467 ∧
      WDFAOutputDecodes A code outList := by
  obtain ⟨outList, steps, hexec, hle, hdec⟩ := thm_determinization_time_n_sigma hA hIn hfit
  refine ⟨outList, steps, hexec, ?_, hdec⟩
  have hmul : 1955 * A.numVertices * (Fintype.card α + 2) ≤ 1955 * (C + 2) * A.numVertices := by
        calc 1955 * A.numVertices * (Fintype.card α + 2)
        ≤ 1955 * A.numVertices * (C + 2) := Nat.mul_le_mul_left _ (by omega)
      _ = 1955 * (C + 2) * A.numVertices := by ring
  omega

/-! ### Joint non-vacuity witness for Theorem 1 (`thm_determinization`) -/

/-- Concrete non-vacuity witness for **Theorem 1** on the nondeterministic 4-vertex, 4-edge
Wheeler NFA `0 -0-> 1`, `0 -0-> 2`, `1 -1-> 3`, `2 -1-> 3` with `start = 0` and `accept = {3}`:
`wheelerDetProgram` executes at word width `w = 10` in `≤ 673 * 8 + 641 * 5 + 467` instructions
and produces an output list decoding to a 3-state, 2-edge Wheeler DFA accepting `[0, 1]` with
`D_out.language = A.language`. -/
theorem thm_determinization_witness :
    let A : Automaton (Fin 4) (Fin 2) :=
      { edges := {(0, 1, 0), (0, 2, 0), (1, 3, 1), (2, 3, 1)}
        start := 0
        accept := {3} }
    let code : Fin 2 ↪o ℕ := ⟨Fin.valEmbedding, Fin.le_def.symm⟩
    let edgeList : List (Fin 4 × Fin 4 × Fin 2) :=
      [(0, 1, 0), (0, 2, 0), (1, 3, 1), (2, 3, 1)]
    let input := encodeWNFA A code edgeList
    A.IsWheelerNFA ∧
    ∃ outList steps,
      ExecutesList 10 wheelerDetProgram (.init input) outList steps ∧
      steps ≤ 673 * A.size + 641 * detSize A + 467 ∧
      ∃ dec : WDFAOutputDecoding A code outList,
        dec.nD = 3 ∧ dec.mD = 2 ∧ dec.D_out.language = A.language ∧
        [0, 1] ∈ dec.D_out.language := by
  intro A code edgeList input
  obtain ⟨_, _, hA, _, _, _⟩ := lemma_edge_discovery_witness
  have hIn : WNFAInputEncodes A code input :=
    encodeWNFA_spec A code edgeList (by decide) (fun e ↦ by simp [A, edgeList])
  let I₀ : Interval 4 := ⟨0, 0, by decide⟩
  let I₁ : Interval 4 := ⟨1, 2, by decide⟩
  let I₂ : Interval 4 := ⟨3, 3, by decide⟩
  have hS0 : A.stepSet I₀.toSet 0 = I₁.toSet := by
      ext v; rw [Automaton.mem_stepSet_iff]; fin_cases v <;>
      simp [A, I₀, I₁, Interval.mem_toSet, Interval.mem_iff]
  have hS0_1 : A.stepSet I₀.toSet 1 = ∅ := by
      ext v; rw [Automaton.mem_stepSet_iff]; fin_cases v <;>
      simp [A, I₀, Interval.mem_toSet, Interval.mem_iff]
  have hS1_0 : A.stepSet I₁.toSet 0 = ∅ := by
      ext v; rw [Automaton.mem_stepSet_iff]; fin_cases v <;>
      simp [A, I₁, Interval.mem_toSet, Interval.mem_iff]
  have hS1_1 : A.stepSet I₁.toSet 1 = I₂.toSet := by
      ext v; rw [Automaton.mem_stepSet_iff]; fin_cases v <;>
      (simp only [A, I₁, I₂, Interval.mem_toSet, Interval.mem_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]; decide)
  have hS2_0 : A.stepSet I₂.toSet 0 = ∅ := by
      ext v; rw [Automaton.mem_stepSet_iff]; fin_cases v <;>
      simp [A, I₂, Interval.mem_toSet, Interval.mem_iff]
  have hS2_1 : A.stepSet I₂.toSet 1 = ∅ := by
      ext v; rw [Automaton.mem_stepSet_iff]; fin_cases v <;>
      (simp only [A, I₂, Interval.mem_toSet, Interval.mem_iff, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, Set.mem_empty_iff_false]; decide)
  have hI0_set : I₀.toSet = {A.start} := Interval.toSet_singleton 0
  have hR_eq : ({I₀, I₁, I₂} : Finset (Interval 4)) = detReachFinset A := by
    have hI0_eq : Interval.singleton A.start = I₀ :=
      Interval.ext (by simp [I₀, A]) (by simp [I₀, A])
    refine reachableIntervals_eq_of_closed hA.isWheeler ?_ (by rw [hI0_eq]; simp) ?_
    · intro I hI
      simp only [Finset.mem_insert, Finset.mem_singleton] at hI
      rw [A.mem_reachableIntervals_iff]
      rcases hI with rfl | rfl | rfl
      · exact ⟨[], hI0_set.trans (Automaton.reachSet_nil A).symm⟩
      · exact ⟨[0], by
            rw [show ([0] : List (Fin 2)) = [] ++ [0] from rfl, Automaton.reachSet_snoc,
            Automaton.reachSet_nil, ← hI0_set]; exact hS0.symm⟩
      · exact ⟨[0, 1], by
            rw [show ([0, 1] : List (Fin 2)) = [0] ++ [1] from rfl, Automaton.reachSet_snoc,
            show ([0] : List (Fin 2)) = [] ++ [0] from rfl, Automaton.reachSet_snoc,
            Automaton.reachSet_nil, ← hI0_set, hS0]; exact hS1_1.symm⟩
    · intro I hI a J hJ
      have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hI
      rcases hI with rfl | rfl | rfl <;> rcases ha with rfl | rfl
      · simp [Interval.toSet_injective (hJ.trans hS0)]
      · exact absurd (hJ ▸ lo_mem_toSet J) (by rw [hS0_1]; exact Set.notMem_empty _)
      · exact absurd (hJ ▸ lo_mem_toSet J) (by rw [hS1_0]; exact Set.notMem_empty _)
      · simp [Interval.toSet_injective (hJ.trans hS1_1)]
      · exact absurd (hJ ▸ lo_mem_toSet J) (by rw [hS2_0]; exact Set.notMem_empty _)
      · exact absurd (hJ ▸ lo_mem_toSet J) (by rw [hS2_1]; exact Set.notMem_empty _)
  have h01 : I₀ ≠ I₁ := fun h ↦ by have := congrArg Interval.lo h; simp [I₀, I₁] at this
  have h02 : I₀ ≠ I₂ := fun h ↦ by have := congrArg Interval.lo h; simp [I₀, I₂] at this
  have h12 : I₁ ≠ I₂ := fun h ↦ by have := congrArg Interval.lo h; simp [I₁, I₂] at this
  have h0_not : I₀ ∉ ({I₁, I₂} : Finset (Interval 4)) := by simp [h01, h02]
  have h1_not : I₁ ∉ ({I₂} : Finset (Interval 4)) := by simp [h12]
  have hnD3 : detNumVertices A = 3 := by
      rw [detNumVertices_eq_card, ← hR_eq, Finset.card_insert_of_notMem h0_not,
      Finset.card_insert_of_notMem h1_not, Finset.card_singleton]
  have hmD2 : (wheelerDet A).numEdges = 2 := by
    rw [wheelerDet_numEdges_eq_sum hA.isWheeler, ← hR_eq, Finset.sum_insert h0_not,
      Finset.sum_insert h1_not, Finset.sum_singleton]
    have hL0 : intervalOutLabels A I₀ = {0} := by
      ext a; rw [mem_intervalOutLabels]; have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      rcases ha with rfl | rfl
      · exact ⟨fun _ ↦ by simp, fun _ ↦ by rw [hS0]; exact ⟨I₁.lo, lo_mem_toSet I₁⟩⟩
      · simp [hS0_1]
    have hL1 : intervalOutLabels A I₁ = {1} := by
      ext a; rw [mem_intervalOutLabels]; have ha : a = 0 ∨ a = 1 := by fin_cases a <;> simp
      rcases ha with rfl | rfl
      · simp [hS1_0]
      · exact ⟨fun _ ↦ by simp, fun _ ↦ by rw [hS1_1]; exact ⟨I₂.lo, lo_mem_toSet I₂⟩⟩
    have hL2 : intervalOutLabels A I₂ = ∅ := by
      ext a; rw [mem_intervalOutLabels]; fin_cases a <;> simp [hS2_0, hS2_1]
    rw [hL0, hL1, hL2]; decide
  have hmA4 : A.numEdges = 4 := by rw [Automaton.numEdges_eq]; decide
  have hfit : Fits 10 (detMaxWord 4 A.numEdges (detNumVertices A) (wheelerDet A).numEdges) := by
    rw [hmA4, hnD3, hmD2]; exact show 13 * 4 + 38 * 4 + 3 + 6 * 2 + 40 < 2 ^ 10 by decide
  obtain ⟨outList, steps, hexec, hle, ⟨dec⟩⟩ := thm_determinization hA hIn hfit
  have hlang : dec.D_out.language = A.language := dec.language_eq hA.isWheeler
  have hmem01 : [0, 1] ∈ dec.D_out.language := by
    rw [hlang, Automaton.mem_language_iff]
    refine ⟨3, (Automaton.mem_reachSet_iff_mtr _ _ _).2 ?_, by simp [A]⟩
    exact Cslib.LTS.MTr.cons_iff.2 ⟨1, by
      simp [A],
      Cslib.LTS.MTr.cons_iff.2 ⟨3, by simp [A], Cslib.LTS.MTr.refl⟩⟩
  exact ⟨hA, outList, steps, hexec, hle, dec, dec.nD_eq.trans hnD3, dec.mD_eq.trans hmD2,
    hlang, hmem01⟩

end MainTheorem

end Papers.arxiv_2607_01007
