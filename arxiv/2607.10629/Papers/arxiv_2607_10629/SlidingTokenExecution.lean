module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, "Independent Set
   Reconfiguration via Dilworth Decompositions", arXiv:2607.10629 (v2),
   https://arxiv.org/abs/2607.10629v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_10629.SlidingTokenCanonical

/-!
# Section 4 (Part 6): Pass Execution Sequences, Two-Blockers, and Exact v2 Lemmas

Formalizes new and refined Section 4 claims from **arXiv:2607.10629v2** (`st.tex`):
`lem:transfer-weight` (`64-66`), `claim:two-blockers` (`70-75`), `cor:fixed-pass` (`96`),
`cor:pass-weight` (`98`), `lem:forced-exposure` (`106`), and `claim:exp-A` (`109`).
-/

@[expose] public section

namespace Papers.arxiv_2607_10629

open SimpleGraph Finset

theorem card_of_slidingTokenStep_seq {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : ℕ → Finset V} {r : ℕ} (hsteps : ∀ a < r, SlidingTokenStep G (S a) (S (a + 1)))
    {a : ℕ} (ha : a ≤ r) : (S a).card = (S 0).card := by
  induction a; · rfl
  case succ a ih => rw [← (hsteps a (Nat.lt_of_succ_le ha)).card_eq]; exact ih (by omega)

private theorem slidingTokenStep_pred {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {S : ℕ → Finset V} {r h : ℕ} (hsteps : ∀ a < r, SlidingTokenStep G (S a) (S (a + 1)))
    (hpos : 0 < h) (hle : h ≤ r) : SlidingTokenStep G (S (h - 1)) (S h) := by
  have := hsteps (h - 1) (Nat.lt_of_lt_of_le (Nat.sub_lt hpos Nat.one_pos) hle)
  rwa [Nat.sub_add_cancel hpos] at this

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace Dilworth2Decomposition

variable (D : Dilworth2Decomposition G)

/-! ## 1. Exact Transfer-Weight Maximality (`lem:transfer-weight`, `st.tex:64-66`) -/

/-- **Transfer-Weight Maximality (`lem:transfer-weight`, $A \to B$)**. -/
theorem configWeight_le_transferSlideAToBST {I : Finset V} (_hI : G.IsIndepSet (I : Set V))
    (hA : 0 < D.countA I) {u : V}
    (hu : u ∈ reachableDestST G I (D.tokenAt I (D.countA I - 1)
      (lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I))) ∩ D.setB) :
    let hm := lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)
    let rA := D.tokenAt I (D.countA I - 1) hm
    D.configWeight (insert u (I.erase rA)) ≤ D.configWeight (D.transferSlideAToBST I) ∧
      (D.configWeight (insert u (I.erase rA)) = D.configWeight (D.transferSlideAToBST I) ↔
        u = D.leftmostB (reachableDestST G I rA) rA) := by
  set rA := D.tokenAt I (D.countA I - 1)
    (lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I))
  rcases Finset.mem_inter.mp hu with ⟨huM, huB⟩
  rcases D.leftmostB_spec (d := rA) huM huB with ⟨hvM, hvB, hv_le⟩
  have hslide := D.transferSlideAToBST_of_can ⟨hA, ⟨u, hu⟩⟩
  refine ⟨hslide ▸ D.configWeight_insert_erase_le_of_leB (Finset.mem_inter.mpr ⟨hvM, hvB⟩) hu
    (hv_le u huM huB), ⟨fun heq ↦ ?_, fun h ↦ by rw [h, hslide]⟩⟩
  have hset := D.configWeight_inj heq; rw [hslide] at hset
  exact (Finset.mem_insert.mp (hset ▸ Finset.mem_insert_self u _)).resolve_right
    (notMem_erase_of_mem_reachableDestST huM)

/-- **Transfer-Weight Maximality (`lem:transfer-weight`, $B \to A$)**. -/
theorem configWeight_le_transferSlideBToAST {I : Finset V} (_hI : G.IsIndepSet (I : Set V))
    (hB : D.countA I < I.card) {u : V}
    (hu : u ∈ reachableDestST G I (D.tokenAt I (D.countA I) hB) ∩ D.setA) :
    let rB := D.tokenAt I (D.countA I) hB
    D.configWeight (insert u (I.erase rB)) ≤ D.configWeight (D.transferSlideBToAST I) ∧
      (D.configWeight (insert u (I.erase rB)) = D.configWeight (D.transferSlideBToAST I) ↔
        u = D.leftmostA (reachableDestST G I rB) rB) := by
  set rB := D.tokenAt I (D.countA I) hB
  rcases Finset.mem_inter.mp hu with ⟨huM, huA⟩
  rcases D.leftmostA_spec (d := rB) huM huA with ⟨hvM, hvA, hv_le⟩
  have hslide := D.transferSlideBToAST_of_can ⟨hB, ⟨u, hu⟩⟩
  refine ⟨hslide ▸ D.configWeight_insert_erase_le_of_leA (Finset.mem_inter.mpr ⟨hvM, hvA⟩) hu
    (hv_le u huM huA), ⟨fun heq ↦ ?_, fun h ↦ by rw [h, hslide]⟩⟩
  have hset := D.configWeight_inj heq; rw [hslide] at hset
  exact (Finset.mem_insert.mp (hset ▸ Finset.mem_insert_self u _)).resolve_right
    (notMem_erase_of_mem_reachableDestST huM)

/-! ## 2. Two-Blockers Inclusion (`claim:two-blockers`, `st.tex:70-75`) -/

private theorem reachableDestST_subset_of_blockers {I I' : Finset V}
    (hI' : G.IsIndepSet (I' : Set V)) {v : V} (hvI' : v ∈ I')
    {X Y : Finset V} {leX leY : V → V → Prop} (hXY : ∀ u, u ∈ X ∨ u ∈ Y) (hvX : v ∈ X)
    (hdisj : ∀ y ∈ Y, y ∉ X) (hdomX : ∀ {a b}, a ∈ X → b ∈ X → leX a b → Dominates G a b)
    (hdomY : ∀ {a b}, a ∈ Y → b ∈ Y → leY a b → Dominates G a b)
    (htrX : ∀ {a b c}, leX a b → leX b c → leX a c) (htrY : ∀ {a b c}, leY a b → leY b c → leY a c)
    (hX : (I'.erase v ∩ X) = ∅ ∨ ∃ l ∈ I.erase v ∩ X, ∃ l' ∈ I'.erase v ∩ X,
      (∀ x ∈ I'.erase v ∩ X, leX x l') ∧ leX l' l)
    (hY : (I' ∩ Y) = ∅ ∨ ∃ r ∈ I ∩ Y, ∃ r' ∈ I' ∩ Y, (∀ y ∈ I' ∩ Y, leY y r') ∧ leY r' r) :
    reachableDestST G I v ⊆ reachableDestST G I' v := by
  refine reachableDestST_subset_of_forall_exists_dominates hI' hvI' fun u hu ↦ ?_
  rcases hXY u with huX | huY
  · have hm := Finset.mem_inter.mpr ⟨hu, huX⟩
    rcases hX with hemp | ⟨l, hl, _, _, hmax, hll'⟩; · exact absurd (hemp ▸ hm) (by simp)
    exact ⟨l, (Finset.mem_inter.mp hl).1,
      hdomX huX (Finset.mem_inter.mp hl).2 (htrX (hmax u hm) hll')⟩
  · have hm := Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hu).2, huY⟩
    rcases hY with hemp | ⟨r, hr, _, _, hmax, hrr'⟩; · exact absurd (hemp ▸ hm) (by simp)
    rcases Finset.mem_inter.mp hr with ⟨hrI, hrY⟩
    exact ⟨r, Finset.mem_erase.mpr ⟨fun h ↦ hdisj r hrY (h ▸ hvX), hrI⟩,
      hdomY huY hrY (htrY (hmax u hm) hrr')⟩

/-- **General Two-Blockers Inclusion (Chain $A$, `st.tex:70-75`)**, including boundary cases. -/
theorem reachableDestST_subset_of_two_blockers_A {I I' : Finset V}
    (_hI : G.IsIndepSet (I : Set V)) (hI' : G.IsIndepSet (I' : Set V)) {v : V}
    (hvI : D.IsRightmostA I v) (hvI' : D.IsRightmostA I' v)
    (hA : (I'.erase v ∩ D.setA) = ∅ ∨ ∃ l ∈ I.erase v ∩ D.setA, ∃ l' ∈ I'.erase v ∩ D.setA,
      (∀ x ∈ I'.erase v ∩ D.setA, D.leA x l') ∧ D.leA l' l)
    (hB : (I' ∩ D.setB) = ∅ ∨ ∃ r ∈ I ∩ D.setB, ∃ r' ∈ I' ∩ D.setB,
      (∀ y ∈ I' ∩ D.setB, D.leB y r') ∧ D.leB r' r) :
    reachableDestST G I v ⊆ reachableDestST G I' v :=
  reachableDestST_subset_of_blockers hI' (Finset.mem_inter.mp hvI'.1).1 D.mem_setA_or_mem_setB
    (Finset.mem_inter.mp hvI.1).2 (fun _ ↦ D.not_mem_setA_of_mem_setB) D.dominates_of_leA
    D.dominates_of_leB D.leA_trans D.leB_trans hA hB

/-- **Exact Lemma 8 (`claim:two-blockers`, Chain $A$, `st.tex:70-72`)**. -/
theorem two_blockers_A {I I' : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI' : G.IsIndepSet (I' : Set V)) (_hA : 2 ≤ D.countA I) (_hA' : 2 ≤ D.countA I')
    (_hB : 1 ≤ D.countB I) (_hB' : 1 ≤ D.countB I') {v l l' r r' : V}
    (hvI : D.IsRightmostA I v) (hvI' : D.IsRightmostA I' v) (hlI : D.IsRightmostA (I.erase v) l)
    (hrI : D.IsRightmostB I r) (hlI' : D.IsRightmostA (I'.erase v) l') (hrI' : D.IsRightmostB I' r')
    (hleA : D.leA l' l) (hleB : D.leB r' r) :
    reachableDestST G I v ⊆ reachableDestST G I' v :=
  D.reachableDestST_subset_of_two_blockers_A hI hI' hvI hvI'
    (Or.inr ⟨l, hlI.1, l', hlI'.1, fun _ hx ↦ hlI'.2 _ hx, hleA⟩)
    (Or.inr ⟨r, hrI.1, r', hrI'.1, fun _ hy ↦ hrI'.2 _ hy, hleB⟩)

/-- **General Two-Blockers Inclusion (Chain $B$, `st.tex:70-75`)**, including boundary cases. -/
theorem reachableDestST_subset_of_two_blockers_B {I I' : Finset V}
    (_hI : G.IsIndepSet (I : Set V)) (hI' : G.IsIndepSet (I' : Set V)) {v : V}
    (hvI : D.IsRightmostB I v) (hvI' : D.IsRightmostB I' v)
    (hB : (I'.erase v ∩ D.setB) = ∅ ∨ ∃ l ∈ I.erase v ∩ D.setB, ∃ l' ∈ I'.erase v ∩ D.setB,
      (∀ x ∈ I'.erase v ∩ D.setB, D.leB x l') ∧ D.leB l' l)
    (hA : (I' ∩ D.setA) = ∅ ∨ ∃ r ∈ I ∩ D.setA, ∃ r' ∈ I' ∩ D.setA,
      (∀ y ∈ I' ∩ D.setA, D.leA y r') ∧ D.leA r' r) :
    reachableDestST G I v ⊆ reachableDestST G I' v :=
  reachableDestST_subset_of_blockers hI' (Finset.mem_inter.mp hvI'.1).1
    (fun u ↦ (D.mem_setA_or_mem_setB u).symm) (Finset.mem_inter.mp hvI.1).2
    (fun _ ↦ D.not_mem_setB_of_mem_setA) D.dominates_of_leB D.dominates_of_leA
    D.leB_trans D.leA_trans hB hA

/-- **Exact Lemma 8 (`claim:two-blockers`, Chain $B$, `st.tex:70-72`)**. -/
theorem two_blockers_B {I I' : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hI' : G.IsIndepSet (I' : Set V)) (_hB : 2 ≤ D.countB I) (_hB' : 2 ≤ D.countB I')
    (_hA : 1 ≤ D.countA I) (_hA' : 1 ≤ D.countA I') {v l l' r r' : V}
    (hvI : D.IsRightmostB I v) (hvI' : D.IsRightmostB I' v) (hlI : D.IsRightmostB (I.erase v) l)
    (hrI : D.IsRightmostA I r) (hlI' : D.IsRightmostB (I'.erase v) l') (hrI' : D.IsRightmostA I' r')
    (hleB : D.leB l' l) (hleA : D.leA r' r) :
    reachableDestST G I v ⊆ reachableDestST G I' v :=
  D.reachableDestST_subset_of_two_blockers_B hI hI' hvI hvI'
    (Or.inr ⟨l, hlI.1, l', hlI'.1, fun _ hx ↦ hlI'.2 _ hx, hleB⟩)
    (Or.inr ⟨r, hrI.1, r', hrI'.1, fun _ hy ↦ hrI'.2 _ hy, hleA⟩)

/-! ## 3. Exact Pass-Weight Corollary (`cor:pass-weight`, `st.tex:98`) -/

/-- **Exact Corollary 4 (`cor:pass-weight`, `st.tex:98`)**. -/
theorem configWeight_passST_ge_and_eq_iff {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.configWeight I ≤ D.configWeight (D.passST I) ∧
      (D.configWeight (D.passST I) = D.configWeight I ↔ D.passST I = I) :=
  ⟨D.configWeight_le_configWeight_passST hI, ⟨fun h ↦ D.configWeight_inj h, fun h ↦ by rw [h]⟩⟩

/-! ## 4. Pass Execution Sequence (`st.tex:58`) & Exact `cor:fixed-pass` (`st.tex:96`) -/

/-- Execution sequence of the $A \to B$ half-pass starting from $S$. -/
noncomputable def halfPassAToBExecSeq : ℕ → Finset V → List (Finset V)
  | 0, S => [S]
  | fuel + 1, S => if D.CanTransferAToBST S then
      S :: D.transferSlideAToBST S :: halfPassAToBExecSeq fuel (D.transferAToBST S) else [S]

/-- Execution sequence of the $B \to A$ half-pass starting from $S$. -/
noncomputable def halfPassBToAExecSeq : ℕ → Finset V → List (Finset V)
  | 0, S => [S]
  | fuel + 1, S => if D.CanTransferBToAST S then
      S :: D.transferSlideBToAST S :: halfPassBToAExecSeq fuel (D.transferBToAST S) else [S]

/-- Full execution sequence of a pass from `I` (`st.tex:58`), ending at `D.passST I`. -/
noncomputable def passExecutionSeq (I : Finset V) : List (Finset V) :=
  I :: D.halfPassAToBExecSeq I.card (D.leftNormaliseST I) ++
    (D.halfPassBToAExecSeq I.card (D.halfPassAToB I)).tail

private theorem mem_halfPassAToBExecSeq_self (fuel : ℕ) (S : Finset V) :
    S ∈ D.halfPassAToBExecSeq fuel S := by
  cases fuel; · simp [halfPassAToBExecSeq]
  · rw [halfPassAToBExecSeq.eq_2]; split_ifs <;> simp

private theorem getLast?_cons_ne {α : Type*} (a : α) {l : List α} (hl : l ≠ []) :
    (a :: l).getLast? = l.getLast? := by cases l <;> [contradiction; rfl]

private theorem getLast?_halfPassAToBExecSeq (fuel : ℕ) (S : Finset V) :
    (D.halfPassAToBExecSeq fuel S).getLast? = some (D.halfPassAToBLoop fuel S) := by
  induction fuel generalizing S; · rfl
  case succ fuel ih =>
    rw [halfPassAToBExecSeq.eq_2, halfPassAToBLoop_succ]
    split_ifs <;> [skip; rfl]
    rw [getLast?_cons_ne _ (List.cons_ne_nil _ _), getLast?_cons_ne _
      (List.ne_nil_of_mem (D.mem_halfPassAToBExecSeq_self fuel _))]; exact ih _

private theorem head?_getLast?_halfPassBToAExecSeq (fuel : ℕ) (S : Finset V) :
    (D.halfPassBToAExecSeq fuel S).head? = some S ∧
      (D.halfPassBToAExecSeq fuel S).getLast? = some (D.halfPassBToALoop fuel S) := by
  induction fuel generalizing S; · exact ⟨rfl, rfl⟩
  case succ fuel ih =>
    rw [halfPassBToAExecSeq.eq_2, halfPassBToALoop_succ]; split_ifs <;> [skip; exact ⟨rfl, rfl⟩]
    refine ⟨rfl, ?_⟩; rw [getLast?_cons_ne _ (List.cons_ne_nil _ _), getLast?_cons_ne _
      (by intro h; have := (ih (D.transferBToAST S)).1; rw [h] at this; contradiction)]
    exact (ih _).2

theorem head?_passExecutionSeq (I : Finset V) : (D.passExecutionSeq I).head? = some I := rfl

theorem getLast?_passExecutionSeq (I : Finset V) :
    (D.passExecutionSeq I).getLast? = some (D.passST I) := by
  unfold passExecutionSeq; rw [passST_def]
  rcases D.head?_getLast?_halfPassBToAExecSeq I.card (D.halfPassAToB I) with ⟨hBh, hBl⟩
  cases hBeq : D.halfPassBToAExecSeq I.card (D.halfPassAToB I)
  · simp [hBeq] at hBh
  case cons _ bt =>
    cases bt
    · simp only [hBeq, List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hBh hBl
      rw [List.tail_cons, List.append_nil, getLast?_cons_ne _ (List.ne_nil_of_mem
        (D.mem_halfPassAToBExecSeq_self _ _)), D.getLast?_halfPassAToBExecSeq, ← halfPassAToB_def]
      exact congrArg some (hBh.symm.trans hBl)
    · rw [List.tail_cons, List.getLast?_append_of_ne_nil _ (by simp)]
      rw [hBeq] at hBl; simpa [getLast?_cons_ne] using hBl

theorem leftNormaliseST_mem_passExecutionSeq (I : Finset V) :
    D.leftNormaliseST I ∈ D.passExecutionSeq I := List.mem_cons_of_mem I
  (List.mem_append_left _ (D.mem_halfPassAToBExecSeq_self I.card (D.leftNormaliseST I)))

theorem iterTransferAToBST_mem_passExecutionSeq {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {s : ℕ} (hs : s ≤ D.countA I - D.countA (D.halfPassAToB I)) :
    D.iterTransferAToBST s (D.leftNormaliseST I) ∈ D.passExecutionSeq I := by
  have him : ∀ s fuel {S : Finset V}, G.IsIndepSet (S : Set V) →
      s ≤ D.countA S - D.countA (D.halfPassAToBLoop fuel S) →
      D.iterTransferAToBST s S ∈ D.halfPassAToBExecSeq fuel S := by
    intro s; induction s; · intro fuel S _ _; exact D.mem_halfPassAToBExecSeq_self fuel S
    case succ s ih =>
      intro fuel S hS hs'; cases fuel; · rw [halfPassAToBLoop_zero] at hs'; omega
      case succ fuel =>
        have hcan : D.CanTransferAToBST S := by
          by_contra hc; rw [halfPassAToBLoop_succ] at hs'; simp only [hc, ↓reduceIte] at hs'; omega
        rw [halfPassAToBLoop_succ] at hs'; rw [halfPassAToBExecSeq.eq_2]
        simp only [hcan, ↓reduceIte] at hs' ⊢
        refine List.mem_cons_of_mem S (List.mem_cons_of_mem _ (ih fuel
          (D.isIndepSet_transferAToBST hS) ?_))
        rw [D.countA_transferAToBST_of_can hS hcan]; have := hcan.1; omega
  exact List.mem_cons_of_mem I (List.mem_append_left _ (him s I.card
    (D.isIndepSet_leftNormaliseST hI) (by rwa [D.countA_leftNormaliseST, ← D.halfPassAToB_def])))

private theorem props_of_mem_passExecutionSeq {I Δ : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hΔ : Δ ∈ D.passExecutionSeq I) :
    G.IsIndepSet (Δ : Set V) ∧ Δ.card = I.card ∧ SlidingTokenReachable G I Δ := by
  have hA : ∀ f {S : Finset V}, G.IsIndepSet (S : Set V) → Δ ∈ D.halfPassAToBExecSeq f S →
      G.IsIndepSet (Δ : Set V) ∧ Δ.card = S.card ∧ SlidingTokenReachable G S Δ := by
    intro f; induction f; · intro S hS h; exact (List.mem_singleton.mp h).symm ▸ ⟨hS, rfl, .refl hS⟩
    case succ f ih =>
      intro S hS h; rw [halfPassAToBExecSeq.eq_2] at h
      split_ifs at h with hc <;> [skip; exact (List.mem_singleton.mp h).symm ▸ ⟨hS, rfl, .refl hS⟩]
      rcases List.mem_cons.mp h with rfl | h; · exact ⟨hS, rfl, .refl hS⟩
      rcases List.mem_cons.mp h with rfl | h
      · let p := D.transferSlideAToBST_props hS hc; exact ⟨p.1, p.2.2.1, p.2.1⟩
      · let ⟨r1, r2, r3⟩ := ih (D.isIndepSet_transferAToBST hS) h; exact ⟨r1, r2.trans
          (D.card_transferAToBST _ hS), (D.slidingTokenReachable_transferAToBST hS).trans r3⟩
  have hB : ∀ f {S : Finset V}, G.IsIndepSet (S : Set V) → Δ ∈ D.halfPassBToAExecSeq f S →
      G.IsIndepSet (Δ : Set V) ∧ Δ.card = S.card ∧ SlidingTokenReachable G S Δ := by
    intro f; induction f; · intro S hS h; exact (List.mem_singleton.mp h).symm ▸ ⟨hS, rfl, .refl hS⟩
    case succ f ih =>
      intro S hS h; rw [halfPassBToAExecSeq.eq_2] at h
      split_ifs at h with hc <;> [skip; exact (List.mem_singleton.mp h).symm ▸ ⟨hS, rfl, .refl hS⟩]
      rcases List.mem_cons.mp h with rfl | h; · exact ⟨hS, rfl, .refl hS⟩
      rcases List.mem_cons.mp h with rfl | h
      · let p := D.transferSlideBToAST_props hS hc; exact ⟨p.1, p.2.2.1, p.2.1⟩
      · let ⟨r1, r2, r3⟩ := ih (D.isIndepSet_transferBToAST hS) h; exact ⟨r1, r2.trans
          (D.card_transferBToAST _ hS), (D.slidingTokenReachable_transferBToAST hS).trans r3⟩
  unfold passExecutionSeq at hΔ; rcases List.mem_cons.mp hΔ with rfl | hΔ
  · exact ⟨hI, rfl, .refl hI⟩
  rcases List.mem_append.mp hΔ with h | h
  · let ⟨r1, r2, r3⟩ := hA I.card (D.isIndepSet_leftNormaliseST hI) h; exact ⟨r1, r2.trans
      (D.card_leftNormaliseST I), (D.slidingTokenReachable_leftNormaliseST hI).trans r3⟩
  · let ⟨r1, r2, r3⟩ := hB I.card (D.isIndepSet_halfPassAToB hI) (List.mem_of_mem_tail h); exact
      ⟨r1, r2.trans (D.card_halfPassAToB hI), (D.slidingTokenReachable_halfPassAToB hI).trans r3⟩

theorem card_of_mem_passExecutionSeq {I Δ : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hΔ : Δ ∈ D.passExecutionSeq I) : Δ.card = I.card :=
  (D.props_of_mem_passExecutionSeq hI hΔ).2.1

theorem isIndepSet_of_mem_passExecutionSeq {I Δ : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hΔ : Δ ∈ D.passExecutionSeq I) : G.IsIndepSet (Δ : Set V) :=
  (D.props_of_mem_passExecutionSeq hI hΔ).1

private theorem tokenAt_halfPassAToBExecSeq_ge {fuel : ℕ} {S Δ : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hΔ : Δ ∈ D.halfPassAToBExecSeq fuel S)
    {i : ℕ} (hiS : i < S.card) (hiΔ : i < Δ.card) (hi_ge : D.countA S ≤ i) :
    D.tokenAt Δ i hiΔ = D.tokenAt S i hiS := by
  induction fuel generalizing S
  case succ fuel ih =>
    rw [halfPassAToBExecSeq.eq_2] at hΔ
    split_ifs at hΔ with hcan <;> [skip; (rcases List.mem_singleton.mp hΔ with rfl; rfl)]
    rcases List.mem_cons.mp hΔ with rfl | hΔ; · rfl
    rcases List.mem_cons.mp hΔ with rfl | hΔ
    · exact (D.transferSlideAToBST_props hS hcan).2.2.2.2.2 i hiS hiΔ (by have := hcan.1; omega)
    · have hiS' := (D.card_transferAToBST S hS).symm ▸ hiS
      exact (ih (D.isIndepSet_transferAToBST hS) hΔ hiS'
        (by rw [D.countA_transferAToBST_of_can hS hcan]; omega)).trans
        ((D.transferAToBST_props hS hcan).2.1 i hiS hiS' (by have := hcan.1; omega)
          (by have := hcan.1; omega))
  · rcases List.mem_singleton.mp hΔ with rfl; rfl

private theorem halfPassAToBExecSeq_leA {fuel : ℕ} {S Δ : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hΔ : Δ ∈ D.halfPassAToBExecSeq fuel S)
    {i : ℕ} (hiS : i < S.card) (hiΔ : i < Δ.card) (hiΔA : D.tokenAt Δ i hiΔ ∈ D.setA) :
    i < D.countA S ∧ D.leA (D.tokenAt Δ i hiΔ) (D.tokenAt S i hiS) := by
  induction fuel generalizing S
  case succ fuel ih =>
    rw [halfPassAToBExecSeq.eq_2] at hΔ; split_ifs at hΔ with hcan
    · rcases List.mem_cons.mp hΔ with rfl | hΔ
      · exact ⟨(D.tokenAt_mem_setA_iff hiΔ).mp hiΔA, D.leA_refl _⟩
      rcases List.mem_cons.mp hΔ with rfl | hΔ
      · have hSl := D.transferSlideAToBST_props hS hcan
        have := (D.tokenAt_mem_setA_iff hiΔ).mp hiΔA; rw [hSl.2.2.2.1] at this
        rw [hSl.2.2.2.2.2 i hiS hiΔ (by omega)]; exact ⟨by omega, D.leA_refl _⟩
      · have hiS' := (D.card_transferAToBST S hS).symm ▸ hiS
        rcases ih (D.isIndepSet_transferAToBST hS) hΔ hiS' with ⟨hiA', hle'⟩
        have hstep := (D.transferAToBST_props hS hcan).2.2 i hiS hiS' hiA'
        rw [D.countA_transferAToBST_of_can hS hcan] at hiA'; exact ⟨by omega, hle'.trans hstep⟩
    · rcases List.mem_singleton.mp hΔ with rfl
      exact ⟨(D.tokenAt_mem_setA_iff hiΔ).mp hiΔA, D.leA_refl _⟩
  · rcases List.mem_singleton.mp hΔ with rfl
    exact ⟨(D.tokenAt_mem_setA_iff hiΔ).mp hiΔA, D.leA_refl _⟩

private theorem halfPassBToAExecSeq_leB {fuel : ℕ} {S Δ : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hΔ : Δ ∈ D.halfPassBToAExecSeq fuel S)
    {i : ℕ} (hiS : i < S.card) (hiΔ : i < Δ.card) (hiΔB : D.tokenAt Δ i hiΔ ∈ D.setB) :
    D.countA S ≤ i ∧ D.leB (D.tokenAt Δ i hiΔ) (D.tokenAt S i hiS) := by
  induction fuel generalizing S
  case succ fuel ih =>
    rw [halfPassBToAExecSeq.eq_2] at hΔ; split_ifs at hΔ with hcan
    · rcases List.mem_cons.mp hΔ with rfl | hΔ
      · exact ⟨(D.tokenAt_mem_setB_iff hiΔ).mp hiΔB, D.leB_refl _⟩
      rcases List.mem_cons.mp hΔ with rfl | hΔ
      · have hSl := D.transferSlideBToAST_props hS hcan
        have := (D.tokenAt_mem_setB_iff hiΔ).mp hiΔB; rw [hSl.2.2.2.1] at this
        refine ⟨by omega, ?_⟩; rw [hSl.2.2.2.2.2 i hiS hiΔ (by omega)]; exact D.leB_refl _
      · have hiS' := (D.card_transferBToAST S hS).symm ▸ hiS
        rcases ih (D.isIndepSet_transferBToAST hS) hΔ hiS' with ⟨hi_ge', hle'⟩
        rw [D.countA_transferBToAST_of_can hS hcan] at hi_ge'
        refine ⟨by omega, hle'.trans ?_⟩; have hpr := D.transferBToAST_props hS hcan
        by_cases hisucc : i = D.countA S + 1
        · subst hisucc; exact (hpr.2.2 hiS hiS'
            (by rw [(D.transferSlideBToAST_props hS hcan).2.2.1]; exact hiS)).1
        · rw [hpr.2.1 i hiS hiS' (by omega) hisucc]
    · rcases List.mem_singleton.mp hΔ with rfl
      exact ⟨(D.tokenAt_mem_setB_iff hiΔ).mp hiΔB, D.leB_refl _⟩
  · rcases List.mem_singleton.mp hΔ with rfl
    exact ⟨(D.tokenAt_mem_setB_iff hiΔ).mp hiΔB, D.leB_refl _⟩

private theorem halfPass_exec_fixed_A (fuel : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (hnorm : D.leftNormaliseST S = S) (hret : ∀ j (hjS : j < S.card) (hjT : j <
      (D.iterTransferBToAST (D.countA S - D.countA (D.halfPassAToBLoop fuel S))
        (D.halfPassAToBLoop fuel S)).card), j < D.countA S → D.tokenAt (D.iterTransferBToAST
        (D.countA S - D.countA (D.halfPassAToBLoop fuel S)) (D.halfPassAToBLoop fuel S)) j hjT =
        D.tokenAt S j hjS) : ∀ q < D.countA S - D.countA (D.halfPassAToBLoop fuel S),
      let R := D.iterTransferBToAST q (D.halfPassAToBLoop fuel S)
      D.CanTransferBToAST R ∧ ∀ Δ, (Δ = D.transferSlideBToAST R ∨ Δ = D.iterTransferBToAST
        (q + 1) (D.halfPassAToBLoop fuel S)) → ∀ i (hiS : i < S.card) (hiΔ : i < Δ.card),
        D.tokenAt Δ i hiΔ ∈ D.setA →
          i < D.countA S ∧ D.leA (D.tokenAt Δ i hiΔ) (D.tokenAt S i hiS) := by
  induction fuel generalizing S; · intro q hq; rw [halfPassAToBLoop_zero] at hq; omega
  case succ fuel ih =>
    by_cases hcan : D.CanTransferAToBST S
    · let S' := D.transferAToBST S; have hS' := D.isIndepSet_transferAToBST hS
      have hS'_card := D.card_transferAToBST S hS; have hstepA := D.transferAToBST_props hS hcan
      have hS'_norm := D.leftNormaliseST_transferAToBST hcan
      have hS'_cA := D.countA_transferAToBST_of_can hS hcan
      have hloop_eq : D.halfPassAToBLoop (fuel + 1) S = D.halfPassAToBLoop fuel S' := by
        rw [halfPassAToBLoop_succ]; simp only [hcan, ↓reduceIte]; rfl
      let S_mid := D.halfPassAToBLoop fuel S'; let d' := D.countA S' - D.countA S_mid
      let T' := D.iterTransferBToAST d' S_mid; let T := D.transferBToAST T'
      let R := D.iterTransferBToAST (D.countA S -
        D.countA (D.halfPassAToBLoop (fuel + 1) S)) (D.halfPassAToBLoop (fuel + 1) S)
      have hstack' := D.wellParenthesized_stack_return fuel hS' hS'_norm
      have hd_eq : D.countA S - D.countA (D.halfPassAToBLoop (fuel + 1) S) = d' + 1 := by
        have h2 := D.countA_halfPassAToBLoop_le fuel hS'
        rw [hloop_eq]; dsimp only [d', S_mid, S'] at h2 ⊢; have := hcan.1
        rw [D.countA_transferAToBST_of_can hS hcan] at h2 ⊢; omega
      let m := D.countA S - 1
      have hm_S := lt_of_lt_of_le (Nat.sub_lt hcan.1 Nat.one_pos) (D.countA_le_card S)
      have hm_T' : m < T'.card := hstack'.2.1.symm ▸ hS'_card.symm ▸ hm_S
      have hBT' : D.countA T' < T'.card := by rw [hstack'.2.2.1, hS'_cA]; exact hm_T'
      have hBS' : D.countA S' < S'.card := by rw [hS'_cA]; exact hS'_card.symm ▸ hm_S
      have hBT'_S' : D.countA S' < T'.card := by rw [hS'_cA]; exact hm_T'
      have hrA_in_T' : D.tokenAt S m hm_S ∈
          reachableDestST G T' (D.tokenAt T' (D.countA T') hBT') := by
        refine ((hstepA.1 hm_S (hS'_card.symm ▸ hm_S)).2.2.1.trans ?_)
          (self_mem_reachableDestST hS (D.tokenAt_mem hm_S))
        rw [← D.tokenAt_congr rfl hS'_cA hBS' (hS'_card.symm ▸ hm_S), D.tokenAt_congr rfl
          (hstack'.2.2.1.trans hS'_cA) hBT' hm_T', ← D.tokenAt_congr rfl hS'_cA hBT'_S' hm_T']
        exact (hstack'.2.2.2.2.2.2.2.1 hBS' hBT'_S').2.1
      have hrA_A := (D.tokenAt_mem_setA_iff hm_S).mpr (Nat.sub_lt hcan.1 Nat.one_pos)
      have hcanB_T' : D.CanTransferBToAST T' :=
        ⟨hBT', ⟨_, Finset.mem_inter.mpr ⟨hrA_in_T', hrA_A⟩⟩⟩
      have hT_eq : R = T := by
        dsimp only [R]; rw [hd_eq, hloop_eq]; exact D.iterTransferBToAST_succ' d' S_mid
      have hS'_eq_S : ∀ j (hjS : j < S.card) (hjS' : j < S'.card) (hjT' : j < T'.card),
          j < D.countA S' → D.tokenAt T' j hjT' = D.tokenAt S j hjS ∧
            D.tokenAt S' j hjS' = D.tokenAt S j hjS := fun j hjS hjS' hjT' hjA ↦ by
        have hjA_S : j < D.countA S := by rw [hS'_cA] at hjA; omega
        have hjT : j < T.card := (D.card_transferBToAST T' hstack'.1).symm ▸ hjT'
        have hj_ret : j < R.card := by rw [hT_eq]; exact hjT
        have hT'_S := (D.tokenAt_transferBToAST_of_lt_countA hstack'.1 (by rwa [hstack'.2.2.1])
          hjT' hjT).symm.trans ((D.tokenAt_congr hT_eq rfl hj_ret hjT).symm.trans
            (hret j hjS hj_ret hjA_S))
        exact ⟨hT'_S, D.leA_antisymm ((D.tokenAt_mem_setA_iff hjS').mpr hjA)
          ((D.tokenAt_mem_setA_iff hjS).mpr hjA_S) (hstepA.2.2 j hjS hjS' hjA)
          (hT'_S ▸ hstack'.2.2.2.2.2.1 j hjS' hjT' hjA)⟩
      have hih := ih hS' hS'_norm fun j hjS' hjT' hjA ↦
        have h := hS'_eq_S j (hS'_card ▸ hjS') hjS' hjT' hjA; h.1.trans h.2.symm
      intro q hq; rw [hd_eq] at hq; by_cases hq_lt : q < d'
      · rcases hih q hq_lt with ⟨hcanB_q, hΔ_q⟩; rw [hloop_eq]
        refine ⟨hcanB_q, fun Δ hΔ i hiS hiΔ hi_A ↦ ?_⟩
        rcases hΔ_q Δ hΔ i (hS'_card.symm ▸ hiS) hiΔ hi_A with ⟨hiA', hle'⟩
        exact ⟨by rw [hS'_cA] at hiA'; omega, hle'.trans (hstepA.2.2 i hiS _ hiA')⟩
      · obtain rfl : q = d' := by omega
        rw [hloop_eq]; refine ⟨hcanB_T', fun Δ hΔ i hiS hiΔ hi_A ↦ ?_⟩
        rcases hΔ with rfl | rfl
        · have hSl := D.transferSlideBToAST_props hstack'.1 hcanB_T'
          have := (D.tokenAt_mem_setA_iff hiΔ).mp hi_A
          rw [hSl.2.2.2.1, hstack'.2.2.1, hS'_cA] at this; refine ⟨by omega, ?_⟩
          by_cases him : i = m
          · subst him; have hSl_B : D.countA T' < (D.transferSlideBToAST T').card := by
              rw [hstack'.2.2.1, hS'_cA]; exact hiΔ
            have h2 := (hSl.2.2.2.2.1 hBT' hSl_B).2.2.2.2 (D.tokenAt S m hiS) hrA_in_T' hrA_A
            rwa [D.tokenAt_congr rfl (hstack'.2.2.1.trans hS'_cA) hSl_B hiΔ] at h2
          · have hiT' : i < T'.card := hstack'.2.1.symm ▸ (hS'_card.symm ▸ hiS)
            rw [hSl.2.2.2.2.2 i hiT' hiΔ (by rw [hstack'.2.2.1, hS'_cA]; exact him), (hS'_eq_S i hiS
              (hS'_card.symm ▸ hiS) hiT' (by rw [hS'_cA]; omega)).1]; exact D.leA_refl _
        · have hn : D.iterTransferBToAST (d' + 1) S_mid = T := D.iterTransferBToAST_succ' d' S_mid
          have hiT : i < T.card := hn ▸ hiΔ; have hi_ret : i < R.card := hT_eq ▸ hiT
          have hcA := (D.tokenAt_mem_setA_iff hiΔ).mp hi_A
          rw [hn, D.countA_transferBToAST_of_can hstack'.1 hcanB_T', hstack'.2.2.1, hS'_cA] at hcA
          refine ⟨by omega, ?_⟩; rw [D.tokenAt_congr hn rfl hiΔ hiT, ← D.tokenAt_congr hT_eq rfl
            hi_ret hiT, hret i hiS hi_ret (by omega)]; exact D.leA_refl _
    · intro q hq; rw [halfPassAToBLoop_succ] at hq; simp only [hcan, ↓reduceIte] at hq; omega

private theorem mem_halfPassBToAExecSeq_split {d fuel : ℕ} {S Δ : Finset V}
    (hd : d ≤ fuel) (hcan : ∀ q < d, D.CanTransferBToAST (D.iterTransferBToAST q S))
    (hstop : ¬ D.CanTransferBToAST (D.iterTransferBToAST d S))
    (hΔ : Δ ∈ D.halfPassBToAExecSeq fuel S) :
    Δ = S ∨ ∃ q < d, Δ = D.transferSlideBToAST (D.iterTransferBToAST q S) ∨
      Δ = D.iterTransferBToAST (q + 1) S := by
  induction d generalizing fuel S
  · rw [iterTransferBToAST_zero] at hstop; cases fuel; · exact Or.inl (List.mem_singleton.mp hΔ)
    rw [halfPassBToAExecSeq.eq_2] at hΔ; simp only [hstop, ↓reduceIte] at hΔ
    exact Or.inl (List.mem_singleton.mp hΔ)
  case succ d ih =>
    rcases fuel with _ | fuel; · omega
    have h0 := hcan 0 (Nat.succ_pos d); rw [iterTransferBToAST_zero] at h0
    rw [halfPassBToAExecSeq.eq_2] at hΔ; simp only [h0, ↓reduceIte] at hΔ
    exact (List.mem_cons.mp hΔ).elim (fun e ↦ Or.inl (e ▸ rfl)) fun h ↦ (List.mem_cons.mp h).elim
      (fun e ↦ Or.inr ⟨0, Nat.succ_pos d, Or.inl e⟩) fun h ↦ (ih (Nat.le_of_succ_le_succ hd)
        (fun q hq ↦ hcan (q + 1) (Nat.succ_lt_succ hq)) hstop h).elim
        (fun e ↦ Or.inr ⟨0, Nat.succ_pos d, Or.inr e⟩)
        fun ⟨q, hq, hc⟩ ↦ Or.inr ⟨q + 1, Nat.succ_lt_succ hq, hc⟩

/-- **Exact Fixed-Pass Corollary (`cor:fixed-pass`, `st.tex:96`)**. -/
theorem fixed_pass_execution {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hfix : D.passST I = I) :
    D.leftNormaliseST I = I ∧
      ∀ Δ ∈ D.passExecutionSeq I, ∀ (i : ℕ) (hiI : i < I.card) (hiΔ : i < Δ.card),
        (D.tokenAt I i hiI ∈ D.setA → D.tokenAt Δ i hiΔ ∈ D.setA →
          D.tokenAt Δ i hiΔ = D.tokenAt I i hiI) ∧
        (D.tokenAt I i hiI ∈ D.setB → D.tokenAt Δ i hiΔ ∈ D.setB →
          D.tokenAt Δ i hiΔ = D.tokenAt I i hiI) := by
  have hnorm : D.leftNormaliseST I = I := hfix ▸ D.leftNormaliseST_passST I
  refine ⟨hnorm, ?_⟩; set S_mid := D.halfPassAToBLoop I.card I
  have hS_mid_eq : D.halfPassAToB I = S_mid :=
    (D.halfPassAToB_def I).trans (congrArg (D.halfPassAToBLoop I.card) hnorm)
  have hstack := D.wellParenthesized_stack_return I.card hI hnorm
  set d := D.countA I - D.countA S_mid; set T := D.iterTransferBToAST d S_mid
  have hd_le : d ≤ I.card := (Nat.sub_le _ _).trans (D.countA_le_card I)
  have hpass_T : D.passST I = D.halfPassBToALoop (I.card - d) T := by
    rw [passST_def, hS_mid_eq]; exact hstack.2.2.2.2.1 I.card hd_le
  have hT_eq_I : T = I := D.configWeight_inj (le_antisymm
    (D.configWeight_le_of_forall_weightRank_le hstack.2.1 fun m hmT ↦ by
      have hr := D.weightRank_le_tokenAt_halfPassBToALoop (I.card - d) hstack.1 hmT
        (by rw [← hpass_T, hfix]; exact hstack.2.1 ▸ hmT)
      rwa [D.tokenAt_congr (hpass_T.symm.trans hfix) rfl _ (hstack.2.1 ▸ hmT)] at hr)
    (D.configWeight_le_of_forall_weightRank_le hstack.2.1.symm fun m hm ↦ by
      rcases lt_trichotomy m (D.countA I) with hlt | rfl | hgt
      · exact D.weightRank_le_iff_cases.mpr ⟨fun _ ↦ ⟨(D.tokenAt_mem_setA_iff
            (hstack.2.1.symm ▸ hm)).mpr (by rwa [hstack.2.2.1]), hstack.2.2.2.2.2.1 m hm _ hlt⟩,
          fun hB ↦ absurd hB (D.not_mem_setB_of_mem_setA ((D.tokenAt_mem_setA_iff hm).mpr hlt))⟩
      · exact D.weightRank_le_iff_cases.mpr ⟨fun hA ↦ absurd hA (D.not_mem_setA_of_mem_setB
            ((D.tokenAt_mem_setB_iff hm).mpr le_rfl)), fun _ ↦ Or.inr ⟨(D.tokenAt_mem_setB_iff
            _).mpr (by rw [hstack.2.2.1]), (hstack.2.2.2.2.2.2.2.1 hm _).1⟩⟩
      · rw [hstack.2.2.2.2.2.2.2.2 m hm _ hgt]))
  have hfixedA := D.halfPass_exec_fixed_A I.card hI hnorm
    fun j hjI hjT _ ↦ D.tokenAt_congr hT_eq_I rfl hjT hjI
  have hstop : ¬ D.CanTransferBToAST T := by
    rw [hT_eq_I, ← hfix]; exact D.not_canTransferBToAST_passST hI
  have hS_mid_mem := List.mem_of_getLast? (D.getLast?_halfPassAToBExecSeq I.card I)
  intro Δ hΔ i hiI hiΔ
  have hrank := (D.fixedRefInvariant_of_nonImprovingReachable
    (D.nonImprovingReachable_of_slidingTokenReachable_of_passST_eq
      (D.props_of_mem_passExecutionSeq hI hΔ).2.2 hfix)).2.2.1 i hiΔ hiI
  unfold passExecutionSeq at hΔ; rcases List.mem_cons.mp hΔ with rfl | hΔ
  · exact ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  rcases List.mem_append.mp hΔ with hA | hB
  · rw [hnorm] at hA
    exact ⟨fun hiIA hΔA ↦ D.leA_antisymm hΔA hiIA (D.halfPassAToBExecSeq_leA hI hA hiI hiΔ hΔA).2
      ((D.weightRank_le_iff_cases.mp hrank).1 hΔA).2, fun hiIB _ ↦ D.tokenAt_halfPassAToBExecSeq_ge
      hI hA hiI hiΔ ((D.tokenAt_mem_setB_iff hiI).mp hiIB)⟩
  · refine ⟨fun hiIA hΔA ↦ D.leA_antisymm hΔA hiIA ?_
        ((D.weightRank_le_iff_cases.mp hrank).1 hΔA).2,
      fun hiIB hΔB ↦ D.leB_antisymm hΔB hiIB ?_ (((D.weightRank_le_iff_cases.mp hrank).2
        hΔB).elim (fun hA ↦ absurd hA (D.not_mem_setA_of_mem_setB hiIB)) fun h ↦ h.2)⟩
    · rcases D.mem_halfPassBToAExecSeq_split hd_le (fun q hq ↦ (hfixedA q hq).1) hstop
          (hS_mid_eq ▸ List.mem_of_mem_tail hB) with rfl | ⟨q, hq, hcase⟩
      · exact (D.halfPassAToBExecSeq_leA hI hS_mid_mem hiI hiΔ hΔA).2
      · exact ((hfixedA q hq).2 Δ hcase i hiI hiΔ hΔA).2
    · have hi_mid : i < S_mid.card := (hS_mid_eq ▸ D.card_halfPassAToB hI).symm ▸ hiI
      exact (D.tokenAt_halfPassAToBExecSeq_ge hI hS_mid_mem hiI hi_mid
        ((D.tokenAt_mem_setB_iff hiI).mp hiIB)) ▸
        (D.halfPassBToAExecSeq_leB (hS_mid_eq ▸ D.isIndepSet_halfPassAToB hI)
          (hS_mid_eq ▸ List.mem_of_mem_tail hB) hi_mid hiΔ hΔB).2

/-! ## 5. `claim:exp-A` (`st.tex:109`) & `lem:forced-exposure` (`st.tex:106`) -/

/-- A configuration $I'$ is *$I$-improving* (`st.tex:60`) if some token has strictly greater
weight $w$ in $I'$ than in $I$. -/
def IsImprovingRelativeTo (I I' : Finset V) (hcard : I.card = I'.card) : Prop :=
  ∃ (i : ℕ) (hi : i < I.card),
    D.vertexWeight (D.tokenAt I i hi) < D.vertexWeight (D.tokenAt I' i (hcard ▸ hi))

private theorem nonImprovingReachable_of_seq {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {S : ℕ → Finset V} {r h : ℕ} (hS0 : S 0 = I)
    (hsteps : ∀ a < r, SlidingTokenStep G (S a) (S (a + 1))) (hle : h ≤ r)
    (hnonimp : ∀ (a : ℕ) (ha : a < h), ¬ D.IsImprovingRelativeTo I (S a) (by rw [← hS0]; exact
      (card_of_slidingTokenStep_seq hsteps (le_trans (Nat.le_of_lt ha) hle)).symm)) :
    ∀ a < h, D.NonImprovingReachable I (S a) := by
  intro a; induction a; · intro _; exact hS0.symm ▸ .refl hI
  case succ a ih => intro ha; refine .step (ih (Nat.lt_of_succ_lt ha)) (hsteps a
    (Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt ha) hle)) fun i _ hiI ↦ (Nat.pow_le_pow_iff_right
      (by omega : 1 < 2)).mp (not_lt.mp fun hlt ↦ hnonimp (a + 1) ha ⟨i, hiI, hlt⟩)

private theorem moved_token_boundary_of_step {I X Y : Finset V}
    (hX : D.NonImprovingReachable I X) (hstep : SlidingTokenStep G X Y) {t : ℕ} (htX : t < X.card)
    (hm : ∃ v ∉ X, G.Adj (D.tokenAt X t htX) v ∧ Y = insert v (X.erase (D.tokenAt X t htX))) :
    (t + 1 = D.countA X ∨ t = D.countA X) ∧ (D.tokenAt X t htX ∈ D.setA → t + 1 = D.countA X) ∧
      (D.tokenAt X t htX ∈ D.setB → t = D.countA X) := by
  rcases hm with ⟨v, hvX, hadj, hY⟩; have hinv := D.fixedRefInvariant_of_nonImprovingReachable hX
  have hvM : v ∈ reachableDestST G X (D.tokenAt X t htX) := mem_reachableDestST.mpr ⟨hinv.1,
    D.tokenAt_mem htX, .single ⟨hadj, (Finset.insert_erase (D.tokenAt_mem htX)).symm ▸ hinv.1,
      hY ▸ hstep.2.1⟩⟩
  have hvu : v ≠ D.tokenAt X t htX := fun h ↦ hvX (h ▸ D.tokenAt_mem htX)
  rcases D.mem_setA_or_mem_setB (D.tokenAt X t htX) with huA | huB
  · have hpos := (Nat.zero_le _).trans_lt ((D.tokenAt_mem_setA_iff htX).mp huA)
    have hA : t + 1 = D.countA X := by
      have := (D.tokenAt_inj htX _).mp (D.isRightmostA_unique
        (D.isRightmostA_of_mem_reachableDestST_ne huA hvM hvu) (D.isRightmostA_tokenAt hpos)); omega
    exact ⟨Or.inl hA, fun _ ↦ hA, fun hb ↦ absurd hb (D.not_mem_setB_of_mem_setA huA)⟩
  · have hB : t = D.countA X := (D.tokenAt_inj htX _).mp (D.isRightmostB_unique
      (D.isRightmostB_of_mem_reachableDestST_ne huB hvM hvu)
      (D.isRightmostB_tokenAt (lt_of_le_of_lt ((D.tokenAt_mem_setB_iff htX).mp huB) htX)))
    exact ⟨Or.inr hB, fun ha ↦ absurd ha (D.not_mem_setA_of_mem_setB huB), fun _ ↦ hB⟩

/-- **Exact Claim 1 (`claim:exp-A`, `st.tex:109`)**. -/
theorem claim_exp_A {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {S : ℕ → Finset V} {r h t : ℕ} (hS0 : S 0 = I)
    (hsteps : ∀ a < r, SlidingTokenStep G (S a) (S (a + 1))) (hpos : 0 < h) (hle : h ≤ r)
    (hnonimp : ∀ (a : ℕ) (ha : a < h), ¬ D.IsImprovingRelativeTo I (S a) (by rw [← hS0]; exact
      (card_of_slidingTokenStep_seq hsteps (le_trans (Nat.le_of_lt ha) hle)).symm))
    (htA : t < D.countA I) (ht_moved : ∃ v ∉ S (h - 1),
      let htX : t < (S (h - 1)).card := by
        rw [card_of_slidingTokenStep_seq hsteps (Nat.le_trans (Nat.sub_le h 1) hle), hS0]
        exact lt_of_lt_of_le htA (D.countA_le_card I)
      G.Adj (D.tokenAt (S (h - 1)) t htX) v ∧
        S h = insert v ((S (h - 1)).erase (D.tokenAt (S (h - 1)) t htX))) :
    ∀ s ≤ D.countA I - 1 - t, let D_s := D.iterTransferAToBST s (D.leftNormaliseST I)
      D.countA D_s = D.countA I - s ∧
      ∀ (p : ℕ), p < I.card → ∀ (hps : p < D_s.card) (a : ℕ), a < h → ∀ (hpa : p < (S a).card),
        D.countA I - s ≤ p → D.tokenAt (S a) p hpa ∈ D.setB →
          D.leB (D.tokenAt D_s p hps) (D.tokenAt (S a) p hpa) := by
  have hnon := D.nonImprovingReachable_of_seq hI hS0 hsteps hle hnonimp
  have hX := hnon (h - 1) (Nat.sub_lt hpos Nat.one_pos)
  have hlow : D.countA (D.halfPassAToB I) ≤ t + 1 := by
    have := (D.moved_token_boundary_of_step hX (slidingTokenStep_pred hsteps hpos hle) _ ht_moved).1
    have := (D.fixedRefInvariant_of_nonImprovingReachable hX).2.2.2.1; omega
  set S₀ := D.leftNormaliseST I; have hS₀ := D.isIndepSet_leftNormaliseST hI; intro s hs
  have hs_le : s ≤ D.countA S₀ - D.countA (D.halfPassAToBLoop I.card S₀) := by
    rw [D.countA_leftNormaliseST, ← D.halfPassAToB_def]; omega
  have hprops := D.tokenAt_iterTransferAToBST_props I.card hS₀ (D.leftNormaliseST_idem I) hs_le
  refine ⟨by rw [(D.halfPassAToBLoop_split I.card hS₀ (D.leftNormaliseST_idem I) hs_le).2.2.2.1,
    D.countA_leftNormaliseST], fun p hpI hps a ha hpa hp_ge hpB ↦ ?_⟩
  have hpS₀ : p < S₀.card := (D.card_leftNormaliseST I).symm ▸ hpI
  by_cases hp_lt : p < D.countA I
  · have hc : D.iterTransferAToBST (D.countA I - 1 - p) S₀ = D.iterTransferAToBST
        (D.countA S₀ - 1 - p) S₀ := by rw [D.countA_leftNormaliseST]
    have hp_qp : p < (D.iterTransferAToBST (D.countA S₀ - 1 - p) S₀).card :=
      (D.card_iterTransferAToBST _ hS₀).symm ▸ hpS₀
    have hmem := (D.fixedRefInvariant_of_nonImprovingReachable (hnon a ha)).2.2.2.2.2.1
      p hpa (hc.symm ▸ hp_qp) (by omega) hp_lt
    rw [D.tokenAt_congr hc rfl (hc.symm ▸ hp_qp) hp_qp, hc] at hmem
    exact hprops.2.2 p hpS₀ hps hp_qp ((D.countA_leftNormaliseST I).symm ▸ hp_ge)
      ((D.countA_leftNormaliseST I).symm ▸ hp_lt) (D.tokenAt (S a) p hpa) hmem hpB
  · rw [hprops.1 p hpS₀ hps ((D.countA_leftNormaliseST I).symm ▸ Nat.le_of_not_lt hp_lt)]
    refine D.leB_trans (v := D.tokenAt I p hpI) ?_ (((D.weightRank_le_iff_cases.mp
      ((D.fixedRefInvariant_of_nonImprovingReachable (hnon a ha)).2.2.1 p hpa hpI)).2 hpB).elim
        (fun hA ↦ absurd hA (D.not_mem_setA_of_mem_setB ((D.tokenAt_mem_setB_iff hpI).mpr
          (Nat.le_of_not_lt hp_lt)))) fun h ↦ h.2)
    by_cases hpeq : p = D.countA I; · subst hpeq; exact (D.tokenAt_leftNormaliseST_chainB hI hpI).1
    rw [D.tokenAt_leftNormaliseST_ne I hpI (Or.inl (by omega)) hpeq]; exact D.leB_refl _

/-- **Exact Lemma 11 (`lem:forced-exposure`, `st.tex:106`)**. -/
theorem forced_exposure_of_reconfig_seq {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {S : ℕ → Finset V} {r h t : ℕ} (hS0 : S 0 = I)
    (hsteps : ∀ a < r, SlidingTokenStep G (S a) (S (a + 1))) (hpos : 0 < h) (hle : h ≤ r)
    (hnonimp : ∀ (a : ℕ) (ha : a < h), ¬ D.IsImprovingRelativeTo I (S a) (by rw [← hS0]; exact
      (card_of_slidingTokenStep_seq hsteps (le_trans (Nat.le_of_lt ha) hle)).symm))
    (htI : t < I.card) (ht_moved : ∃ v ∉ S (h - 1),
      let htX : t < (S (h - 1)).card := by
        rw [card_of_slidingTokenStep_seq hsteps (Nat.le_trans (Nat.sub_le h 1) hle), hS0]
        exact htI
      G.Adj (D.tokenAt (S (h - 1)) t htX) v ∧
        S h = insert v ((S (h - 1)).erase (D.tokenAt (S (h - 1)) t htX))) :
    ∃ Δ ∈ D.passExecutionSeq I, ∃ htΔ : t < Δ.card,
      (D.tokenAt I t htI ∈ D.setA → D.IsRightmostA Δ (D.tokenAt Δ t htΔ)) ∧
      (D.tokenAt I t htI ∈ D.setB → D.IsRightmostB Δ (D.tokenAt Δ t htΔ)) := by
  have hX := D.nonImprovingReachable_of_seq hI hS0 hsteps hle hnonimp (h - 1) (by omega)
  have htX : t < (S (h - 1)).card := by
    rw [card_of_slidingTokenStep_seq hsteps (Nat.le_trans (Nat.sub_le h 1) hle), hS0]; exact htI
  have hbdry := D.moved_token_boundary_of_step hX (slidingTokenStep_pred hsteps hpos hle)
    htX ht_moved
  have hinv := D.fixedRefInvariant_of_nonImprovingReachable hX
  by_cases htA : t < D.countA I
  · set Δ := D.iterTransferAToBST (D.countA I - 1 - t) (D.leftNormaliseST I)
    have htΔ : t < Δ.card := (D.card_iterTransferAToBST _
      (D.isIndepSet_leftNormaliseST hI)).symm ▸ ((D.card_leftNormaliseST I).symm ▸ htI)
    have hexp := D.forced_exposure_chainA_of_nonImprovingReachable hX htX htA hbdry.1 htΔ
    exact ⟨Δ, D.iterTransferAToBST_mem_passExecutionSeq hI (by have := hexp.1; omega), htΔ,
      fun _ ↦ hexp.2.2.2.1, fun hb ↦ absurd ((D.tokenAt_mem_setA_iff htI).mpr htA)
        (D.not_mem_setA_of_mem_setB hb)⟩
  · have htB := (D.tokenAt_mem_setB_iff htI).mpr (Nat.le_of_not_lt htA)
    have := hbdry.2.2 (D.mem_setB_iff_not_mem_setA.mpr fun hXA ↦ D.not_mem_setA_of_mem_setB htB
      ((D.weightRank_le_iff_cases.mp (hinv.2.2.1 t htX htI)).1 hXA).1)
    have ht_eq : t = D.countA I := by have := hinv.2.2.2.2.1; omega
    exact ⟨I, List.mem_cons_self, htI, fun ha ↦ absurd ha (D.not_mem_setA_of_mem_setB htB),
      fun _ ↦ (D.tokenAt_congr rfl ht_eq htI (ht_eq ▸ htI)).symm ▸
        D.isRightmostB_tokenAt (ht_eq ▸ htI)⟩

/-- Minimal `I`-improving step (`lem:forced-exposure`, `st.tex:106`). -/
theorem forced_exposure_of_canonical_seq {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hne : I ≠ D.canonicalST I) {S : ℕ → Finset V} {r : ℕ}
    (hS0 : S 0 = I) (hSr : S r = D.canonicalST I)
    (hsteps : ∀ a < r, SlidingTokenStep G (S a) (S (a + 1))) :
    ∃ (h t : ℕ) (hle : h ≤ r) (htI : t < I.card), 0 < h ∧
      (∀ (a : ℕ) (ha : a < h), ¬ D.IsImprovingRelativeTo I (S a) (by rw [← hS0]; exact
        (card_of_slidingTokenStep_seq hsteps (le_trans (Nat.le_of_lt ha) hle)).symm)) ∧
      D.IsImprovingRelativeTo I (S h) (by rw [← hS0]; exact
        (card_of_slidingTokenStep_seq hsteps hle).symm) ∧
      (∃ (v : V) (_ : v ∉ S (h - 1))
        (htX : t < (S (h - 1)).card), G.Adj (D.tokenAt (S (h - 1)) t htX) v ∧
          S h = insert v ((S (h - 1)).erase (D.tokenAt (S (h - 1)) t htX))) ∧
      ∃ Δ ∈ D.passExecutionSeq I, ∃ htΔ : t < Δ.card,
        (D.tokenAt I t htI ∈ D.setA → D.IsRightmostA Δ (D.tokenAt Δ t htΔ)) ∧
        (D.tokenAt I t htI ∈ D.setB → D.IsRightmostB Δ (D.tokenAt Δ t htΔ)) := by classical
  have hr_card : I.card = (S r).card := hS0 ▸ (card_of_slidingTokenStep_seq hsteps le_rfl).symm
  obtain ⟨i₀, hi₀, _⟩ := D.exists_weightRank_lt_of_configWeight_lt (hSr ▸ hr_card) (lt_of_le_of_ne
    (D.self_configWeight_le_configWeight_canonicalST I) (fun h ↦ hne (D.configWeight_inj h)))
  have hex : ∃ a : ℕ, ∃ ha : a ≤ r, D.IsImprovingRelativeTo I (S a) (by rw [← hS0]; exact
      (card_of_slidingTokenStep_seq hsteps ha).symm) := ⟨r, le_rfl, ⟨i₀, hi₀,
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mpr (by rwa [D.tokenAt_congr hSr rfl
      (hr_card ▸ hi₀) ((hSr ▸ hr_card) ▸ hi₀)])⟩⟩
  let h := Nat.find hex; rcases Nat.find_spec hex with ⟨hle, himp⟩
  have hnonimp : ∀ (a : ℕ) (ha : a < h), ¬ D.IsImprovingRelativeTo I (S a) (by rw [← hS0]; exact
      (card_of_slidingTokenStep_seq hsteps (le_trans (Nat.le_of_lt ha) hle)).symm) :=
    fun a ha ⟨_, hi, hlt⟩ ↦ Nat.find_min hex ha ⟨le_trans (Nat.le_of_lt ha) hle, ⟨_, hi, hlt⟩⟩
  have hpos : 0 < h := by
    by_contra h0; have hSh : S h = I := hS0 ▸ congrArg S (by omega)
    rcases himp with ⟨i, hi, hlt⟩; exact Nat.lt_irrefl _ (D.tokenAt_congr hSh rfl _ hi ▸ hlt)
  rcases (slidingTokenStep_pred hsteps hpos hle).2.2 with ⟨u, huX, v, hvX, hadj, hSh_eq⟩
  rcases D.mem_iff_exists_tokenAt.mp huX with ⟨t, htX, rfl⟩
  have htI : t < I.card := by rwa [card_of_slidingTokenStep_seq hsteps (by omega), hS0] at htX
  exact ⟨h, t, hle, htI, hpos, hnonimp, himp, ⟨v, hvX, htX, hadj, hSh_eq⟩,
    D.forced_exposure_of_reconfig_seq hI hS0 hsteps hpos hle hnonimp htI ⟨v, hvX, hadj, hSh_eq⟩⟩

end Dilworth2Decomposition

end Papers.arxiv_2607_10629

end
