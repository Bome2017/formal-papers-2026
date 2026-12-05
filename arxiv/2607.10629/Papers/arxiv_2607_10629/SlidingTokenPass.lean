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

public import Papers.arxiv_2607_10629.SlidingTokenLeftNorm

/-!
# Section 4 (Part 3): Greedy Inter-Chain Half-Passes, Full Pass, and Pass Monotonicity

Formalizes Section 4 of **arXiv:2607.10629v2** in Lean with standard Lean axioms:

1. **Greedy transfers (`transferAToBST`, `transferBToAST`)**: Slide the rightmost token of $A$
   (resp. $B$) to the leftmost reachable vertex of $B$ (resp. $A$), then `leftNormaliseST`.
2. **Half-passes & full pass (`halfPassAToB`, `halfPassBToA`, `passST`)**: Iterated $A \to B$
   transfers followed by iterated $B \to A$ transfers.
3. **LIFO stack matching (`wellParenthesized_stack_return`)**: Each $A \to B$ token returns to
   $A$ (LIFO) at or left of its initial vertex before $B \to A$ moves initial $B$-tokens.
4. **Lemma 9 & Corollary 4**: `pass_monotonicity`, `weightRank_le_passST`, and
   `configWeight_le_configWeight_passST`.

## Source correspondence

- `st.tex:9, 25-30, 58` — `transferAToBST`, `transferBToAST`, `halfPassAToB`, `halfPassBToA`,
  `passST`.
- `st.tex:77-92` — Lemma 9 (`\label{lem:pass-monotonicity}`, `pass_monotonicity`).
- `st.tex:98` — Corollary 4 (`\label{cor:pass-weight}`, `configWeight_le_configWeight_passST`,
  `configWeight_lt_configWeight_passST_of_ne`).
-/

@[expose] public section

namespace Papers.arxiv_2607_10629

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

namespace Dilworth2Decomposition

variable (D : Dilworth2Decomposition G)

/-!
## 1. Greedy $A \to B$ Transfer Followed by Left-Normalisation
-/

/-- The rightmost token of chain $A$ (at index $\nabla_I(A) - 1$) can be transferred to chain $B$
if $\nabla_I(A) > 0$ and its reachable destination set $M_I(r_A)$ intersects $B$. -/
def CanTransferAToBST (I : Finset V) : Prop :=
  ∃ hA : 0 < D.countA I,
    ((reachableDestST G I (D.tokenAt I (D.countA I - 1)
      (lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)))) ∩ D.setB).Nonempty

noncomputable instance instDecidableCanTransferAToBST (I : Finset V) :
    Decidable (D.CanTransferAToBST I) :=
  Classical.dec _

/-- Single-token slide transferring the rightmost token of $A$ to the leftmost reachable vertex of
$B$ (before left-normalisation). -/
noncomputable def transferSlideAToBST (I : Finset V) : Finset V :=
  if h : D.CanTransferAToBST I then
    let hm : D.countA I - 1 < I.card :=
      lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) (D.countA_le_card I)
    let rA := D.tokenAt I (D.countA I - 1) hm
    let v := D.leftmostB (reachableDestST G I rA) rA
    insert v (I.erase rA)
  else I

/-- One greedy $A \to B$ transfer step: transfer the rightmost token of $A$ to the leftmost
reachable vertex of $B$, then left-normalise both chains. -/
noncomputable def transferAToBST (I : Finset V) : Finset V :=
  if D.CanTransferAToBST I then D.leftNormaliseST (D.transferSlideAToBST I) else I

theorem transferSlideAToBST_of_not_can {I : Finset V} (h : ¬ D.CanTransferAToBST I) :
    D.transferSlideAToBST I = I := by unfold transferSlideAToBST; simp only [h, ↓reduceDIte]

theorem transferAToBST_of_not_can {I : Finset V} (h : ¬ D.CanTransferAToBST I) :
    D.transferAToBST I = I := by unfold transferAToBST; simp only [h, ↓reduceIte]

theorem transferAToBST_of_can {I : Finset V} (h : D.CanTransferAToBST I) :
    D.transferAToBST I = D.leftNormaliseST (D.transferSlideAToBST I) := by
  unfold transferAToBST; simp only [h, ↓reduceIte]

theorem canTransferAToBST_iff (I : Finset V) :
    D.CanTransferAToBST I ↔
      ∃ hA : 0 < D.countA I, ((reachableDestST G I (D.tokenAt I (D.countA I - 1)
        (lt_of_lt_of_le (Nat.sub_lt hA Nat.one_pos) (D.countA_le_card I)))) ∩ D.setB).Nonempty :=
  Iff.rfl

theorem transferSlideAToBST_of_can {I : Finset V} (h : D.CanTransferAToBST I) :
    let rA := D.tokenAt I (D.countA I - 1)
      (lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) (D.countA_le_card I))
    D.transferSlideAToBST I = insert (D.leftmostB (reachableDestST G I rA) rA) (I.erase rA) := by
  unfold transferSlideAToBST; simp only [h, ↓reduceDIte]

theorem transferSlideAToBST_props {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (h : D.CanTransferAToBST I) :
    let T := D.transferSlideAToBST I
    G.IsIndepSet (T : Set V) ∧ SlidingTokenReachable G I T ∧
      T.card = I.card ∧ D.countA T = D.countA I - 1 ∧
      (∀ (hm : D.countA I - 1 < I.card) (hmT : D.countA I - 1 < T.card),
        let rA := D.tokenAt I (D.countA I - 1) hm
        let v := D.tokenAt T (D.countA I - 1) hmT
        v ∈ D.setB ∧ v ∈ reachableDestST G I rA ∧
          rA ∈ reachableDestST G T v ∧
          reachableDestST G T v = reachableDestST G I rA ∧
          (∀ w ∈ reachableDestST G I rA, w ∈ D.setB → D.leB v w)) ∧
      (∀ i (hi : i < I.card) (hiT : i < T.card), i ≠ D.countA I - 1 →
        D.tokenAt T i hiT = D.tokenAt I i hi) := by
  have hm₀ : D.countA I - 1 < I.card :=
    lt_of_lt_of_le (Nat.sub_lt h.1 Nat.one_pos) (D.countA_le_card I)
  set rA := D.tokenAt I (D.countA I - 1) hm₀
  set v₀ := D.leftmostB (reachableDestST G I rA) rA
  have hrA_mem : rA ∈ I := D.tokenAt_mem hm₀
  have hrA_A : rA ∈ D.setA := (D.tokenAt_mem_setA_iff hm₀).mpr (Nat.sub_lt h.1 Nat.one_pos)
  rcases h.2 with ⟨w₀, hw₀⟩
  rcases Finset.mem_inter.mp hw₀ with ⟨hw₀M, hw₀B⟩
  rcases D.leftmostB_spec (d := rA) hw₀M hw₀B with ⟨hv₀_reach, hv₀_B, hv₀_min⟩
  have hT_eq : D.transferSlideAToBST I = insert v₀ (I.erase rA) := by
    unfold transferSlideAToBST; simp only [h, ↓reduceDIte]; rfl
  have hReach : SlidingTokenReachable G I (D.transferSlideAToBST I) := by
    rw [hT_eq]; exact slidingTokenReachable_of_mem_reachableDestST hv₀_reach
  have hInd : G.IsIndepSet ((D.transferSlideAToBST I : Finset V) : Set V) :=
    hReach.isIndepSet_right
  have hCard : (D.transferSlideAToBST I).card = I.card := by
    rw [hT_eq]; exact card_insert_erase_of_mem_reachableDestST hv₀_reach
  have hCountA : D.countA (D.transferSlideAToBST I) = D.countA I - 1 := by
    rw [hT_eq]
    exact D.countA_insert_erase_of_mem_setA_of_mem_setB hrA_mem hrA_A hv₀_B
  refine ⟨hInd, hReach, hCard, hCountA, ?_, ?_⟩
  · intro hm hmT
    have htok_self : D.tokenAt (D.transferSlideAToBST I) (D.countA I - 1) hmT = v₀ := by
      have hcongr := D.tokenAt_congr hT_eq rfl hmT
        (by rw [card_insert_erase_of_mem_reachableDestST hv₀_reach]; exact hm₀)
      rw [hcongr]
      exact D.tokenAt_insert_erase_self hm₀ hv₀_reach _
    have hreach_eq : reachableDestST G (D.transferSlideAToBST I)
        (D.tokenAt (D.transferSlideAToBST I) (D.countA I - 1) hmT) =
        reachableDestST G I rA := by
      rw [htok_self, hT_eq]
      exact reachableDestST_insert_erase hv₀_reach
    refine ⟨?_, ?_, ?_, hreach_eq, ?_⟩
    · rw [htok_self]; exact hv₀_B
    · rw [htok_self]; exact hv₀_reach
    · rw [hreach_eq]; exact self_mem_reachableDestST hI hrA_mem
    · intro w hw hwB; rw [htok_self]; exact hv₀_min w hw hwB
  · intro i hi hiT hne
    have hcongr := D.tokenAt_congr hT_eq rfl hiT
      (by rw [card_insert_erase_of_mem_reachableDestST hv₀_reach]; exact hi)
    rw [hcongr]
    exact D.tokenAt_insert_erase_ne hm₀ hi hne hv₀_reach _

@[simp]
theorem card_transferAToBST (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    (D.transferAToBST I).card = I.card := by
  by_cases h : D.CanTransferAToBST I
  · rw [D.transferAToBST_of_can h, D.card_leftNormaliseST]
    exact (D.transferSlideAToBST_props hI h).2.2.1
  · rw [D.transferAToBST_of_not_can h]

theorem isIndepSet_transferAToBST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.transferAToBST I : Finset V) : Set V) := by
  by_cases h : D.CanTransferAToBST I
  · rw [D.transferAToBST_of_can h]
    exact D.isIndepSet_leftNormaliseST (D.transferSlideAToBST_props hI h).1
  · rw [D.transferAToBST_of_not_can h]; exact hI

theorem slidingTokenReachable_transferAToBST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.transferAToBST I) := by
  by_cases h : D.CanTransferAToBST I
  · rw [D.transferAToBST_of_can h]
    have hprops := D.transferSlideAToBST_props hI h
    exact hprops.2.1.trans (D.slidingTokenReachable_leftNormaliseST hprops.1)
  · rw [D.transferAToBST_of_not_can h]; exact SlidingTokenReachable.refl hI

theorem countA_transferAToBST_of_can {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (h : D.CanTransferAToBST I) :
    D.countA (D.transferAToBST I) = D.countA I - 1 := by
  rw [D.transferAToBST_of_can h, D.countA_leftNormaliseST]
  exact (D.transferSlideAToBST_props hI h).2.2.2.1

theorem leftNormaliseST_transferAToBST {I : Finset V} (h : D.CanTransferAToBST I) :
    D.leftNormaliseST (D.transferAToBST I) = D.transferAToBST I := by
  rw [D.transferAToBST_of_can h, D.leftNormaliseST_idem]

/-- Main structural properties of a single greedy $A \to B$ transfer step `D.transferAToBST I`
when `D.CanTransferAToBST I` holds. -/
theorem transferAToBST_props {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (h : D.CanTransferAToBST I) :
    let m := D.countA I - 1
    let S' := D.transferAToBST I
    (∀ (hm : m < I.card) (hm' : m < S'.card),
      let rA := D.tokenAt I m hm
      let uB := D.tokenAt S' m hm'
      uB ∈ D.setB ∧ rA ∈ reachableDestST G S' uB ∧
        reachableDestST G I rA ⊆ reachableDestST G S' uB ∧
        (∀ w ∈ reachableDestST G S' uB, w ∈ D.setB → D.leB uB w) ∧
        (∀ w ∈ reachableDestST G I rA, w ∈ D.setB → D.leB uB w)) ∧
    (∀ i (hi : i < I.card) (hi' : i < S'.card),
      i + 1 ≠ m → i ≠ m → D.tokenAt S' i hi' = D.tokenAt I i hi) ∧
    (∀ i (hi : i < I.card) (hi' : i < S'.card),
      i < D.countA S' → D.leA (D.tokenAt S' i hi') (D.tokenAt I i hi)) := by
  set m := D.countA I - 1
  set T := D.transferSlideAToBST I
  have hT := D.transferSlideAToBST_props hI h
  have hT_ind : G.IsIndepSet (T : Set V) := hT.1
  have hT_card : T.card = I.card := hT.2.2.1
  have hT_countA : D.countA T = m := hT.2.2.2.1
  have hS'_eq : D.transferAToBST I = D.leftNormaliseST T := D.transferAToBST_of_can h
  have hne : ∀ i (hi : i < I.card) (hi' : i < (D.transferAToBST I).card),
      i + 1 ≠ m → i ≠ m →
      D.tokenAt (D.transferAToBST I) i hi' = D.tokenAt I i hi := by
    intro i hi hi' hi1 him
    have hiT : i < T.card := by rw [hT_card]; exact hi
    have h1 : D.tokenAt (D.transferAToBST I) i hi' =
        D.tokenAt (D.leftNormaliseST T) i (by rw [D.card_leftNormaliseST]; exact hiT) :=
      D.tokenAt_congr hS'_eq rfl _ _
    have hneA : i ≠ D.countA T - 1 ∨ D.countA T = 0 := by rw [hT_countA]; omega
    rw [h1, D.tokenAt_leftNormaliseST_ne T hiT hneA (by rwa [hT_countA])]
    exact hT.2.2.2.2.2 i hi hiT him
  refine ⟨?_, hne, ?_⟩
  · intro hm hm'
    have hmT : m < T.card := by rw [hT_card]; exact hm
    have hBT : D.countA T < T.card := by rw [hT_countA]; exact hmT
    have hnormB := D.tokenAt_leftNormaliseST_chainB hT_ind hBT
    have hTm := hT.2.2.2.2.1 hm hmT
    have htok_uB : D.tokenAt (D.transferAToBST I) m hm' =
        D.tokenAt (D.leftNormaliseST T) (D.countA T)
          (by rw [D.card_leftNormaliseST]; exact hBT) :=
      D.tokenAt_congr hS'_eq hT_countA.symm _ _
    have htok_v : D.tokenAt T (D.countA T) hBT = D.tokenAt T m hmT :=
      D.tokenAt_congr rfl hT_countA _ _
    have huB_B : D.tokenAt (D.transferAToBST I) m hm' ∈ D.setB := by
      rw [D.tokenAt_mem_setB_iff hm', D.countA_transferAToBST_of_can hI h]
    have hsub : reachableDestST G I (D.tokenAt I m hm) ⊆
        reachableDestST G (D.transferAToBST I) (D.tokenAt (D.transferAToBST I) m hm') := by
      rw [← hTm.2.2.2.1, ← htok_v, htok_uB, hS'_eq]
      exact hnormB.2.2.1
    have hminS' : ∀ w ∈ reachableDestST G (D.transferAToBST I)
        (D.tokenAt (D.transferAToBST I) m hm'), w ∈ D.setB →
        D.leB (D.tokenAt (D.transferAToBST I) m hm') w := by
      intro w hw hwB
      rw [htok_uB] at hw ⊢
      rw [hS'_eq] at hw
      exact hnormB.2.2.2 w hw hwB
    exact ⟨huB_B, hsub (self_mem_reachableDestST hI (D.tokenAt_mem hm)),
      hsub, hminS', fun w hw hwB ↦ hminS' w (hsub hw) hwB⟩
  · intro i hi hi' hiA
    have hi_m : i < m := by rwa [D.countA_transferAToBST_of_can hI h] at hiA
    by_cases hi1 : i + 1 = m
    · have hm_pos : 0 < D.countA T := by rw [hT_countA]; omega
      have hnormA := D.tokenAt_leftNormaliseST_chainA hT_ind hm_pos
      have hi_eq : i = D.countA T - 1 := by rw [hT_countA]; omega
      have hiT : i < T.card := by rw [hT_card]; exact hi
      have htok1 : D.tokenAt (D.transferAToBST I) i hi' =
          D.tokenAt (D.leftNormaliseST T) (D.countA T - 1)
            (by rw [D.card_leftNormaliseST, ← hi_eq]; exact hiT) :=
        D.tokenAt_congr hS'_eq hi_eq _ _
      have htok2 : D.tokenAt T (D.countA T - 1) (by rw [← hi_eq]; exact hiT) =
          D.tokenAt I i hi := by
        rw [D.tokenAt_congr rfl hi_eq.symm _ hiT]
        exact hT.2.2.2.2.2 i hi hiT (by omega)
      rw [htok1, ← htok2]
      exact hnormA.1
    · rw [hne i hi hi' hi1 (by omega)]
      exact D.leA_refl _

/-!
## 2. Greedy $B \to A$ Transfer Followed by Left-Normalisation
-/

/-- The rightmost token of chain $B$ (at index $\nabla_I(A)$) can be transferred to chain $A$
if $\nabla_I(A) < |I|$ and its reachable destination set $M_I(r_B)$ intersects $A$. -/
def CanTransferBToAST (I : Finset V) : Prop :=
  ∃ hB : D.countA I < I.card,
    ((reachableDestST G I (D.tokenAt I (D.countA I) hB)) ∩ D.setA).Nonempty

noncomputable instance instDecidableCanTransferBToAST (I : Finset V) :
    Decidable (D.CanTransferBToAST I) :=
  Classical.dec _

/-- Single-token slide transferring the rightmost token of $B$ to the leftmost reachable vertex of
$A$ (before left-normalisation). -/
noncomputable def transferSlideBToAST (I : Finset V) : Finset V :=
  if h : D.CanTransferBToAST I then
    let rB := D.tokenAt I (D.countA I) h.1
    let v := D.leftmostA (reachableDestST G I rB) rB
    insert v (I.erase rB)
  else I

/-- One greedy $B \to A$ transfer step: transfer the rightmost token of $B$ to the leftmost
reachable vertex of $A$, then left-normalise both chains. -/
noncomputable def transferBToAST (I : Finset V) : Finset V :=
  if D.CanTransferBToAST I then D.leftNormaliseST (D.transferSlideBToAST I) else I

theorem transferSlideBToAST_of_not_can {I : Finset V} (h : ¬ D.CanTransferBToAST I) :
    D.transferSlideBToAST I = I := by unfold transferSlideBToAST; simp only [h, ↓reduceDIte]

theorem transferBToAST_of_not_can {I : Finset V} (h : ¬ D.CanTransferBToAST I) :
    D.transferBToAST I = I := by unfold transferBToAST; simp only [h, ↓reduceIte]

theorem transferBToAST_of_can {I : Finset V} (h : D.CanTransferBToAST I) :
    D.transferBToAST I = D.leftNormaliseST (D.transferSlideBToAST I) := by
  unfold transferBToAST; simp only [h, ↓reduceIte]

theorem canTransferBToAST_iff (I : Finset V) :
    D.CanTransferBToAST I ↔
      ∃ hB : D.countA I < I.card,
        ((reachableDestST G I (D.tokenAt I (D.countA I) hB)) ∩ D.setA).Nonempty := Iff.rfl

theorem transferSlideBToAST_of_can {I : Finset V} (h : D.CanTransferBToAST I) :
    let rB := D.tokenAt I (D.countA I) h.1
    D.transferSlideBToAST I = insert (D.leftmostA (reachableDestST G I rB) rB) (I.erase rB) := by
  unfold transferSlideBToAST; simp only [h, ↓reduceDIte]

theorem transferSlideBToAST_props {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (h : D.CanTransferBToAST I) :
    let T := D.transferSlideBToAST I
    G.IsIndepSet (T : Set V) ∧ SlidingTokenReachable G I T ∧
      T.card = I.card ∧ D.countA T = D.countA I + 1 ∧
      (∀ (hm : D.countA I < I.card) (hmT : D.countA I < T.card),
        let rB := D.tokenAt I (D.countA I) hm
        let v := D.tokenAt T (D.countA I) hmT
        v ∈ D.setA ∧ v ∈ reachableDestST G I rB ∧
          rB ∈ reachableDestST G T v ∧
          reachableDestST G T v = reachableDestST G I rB ∧
          (∀ w ∈ reachableDestST G I rB, w ∈ D.setA → D.leA v w)) ∧
      (∀ i (hi : i < I.card) (hiT : i < T.card), i ≠ D.countA I →
        D.tokenAt T i hiT = D.tokenAt I i hi) := by
  set rB := D.tokenAt I (D.countA I) h.1
  set v₀ := D.leftmostA (reachableDestST G I rB) rB
  have hrB_mem : rB ∈ I := D.tokenAt_mem h.1
  have hrB_B : rB ∈ D.setB := (D.tokenAt_mem_setB_iff h.1).mpr (le_refl _)
  rcases h.2 with ⟨w₀, hw₀⟩
  rcases Finset.mem_inter.mp hw₀ with ⟨hw₀M, hw₀A⟩
  rcases D.leftmostA_spec (d := rB) hw₀M hw₀A with ⟨hv₀_reach, hv₀_A, hv₀_min⟩
  have hT_eq : D.transferSlideBToAST I = insert v₀ (I.erase rB) := by
    unfold transferSlideBToAST; simp only [h, ↓reduceDIte]; rfl
  have hReach : SlidingTokenReachable G I (D.transferSlideBToAST I) := by
    rw [hT_eq]; exact slidingTokenReachable_of_mem_reachableDestST hv₀_reach
  have hInd : G.IsIndepSet ((D.transferSlideBToAST I : Finset V) : Set V) :=
    hReach.isIndepSet_right
  have hCard : (D.transferSlideBToAST I).card = I.card := by
    rw [hT_eq]; exact card_insert_erase_of_mem_reachableDestST hv₀_reach
  have hv₀_not : v₀ ∉ I.erase rB :=
    notMem_erase_of_mem_reachableDestST hv₀_reach
  have hCountA : D.countA (D.transferSlideBToAST I) = D.countA I + 1 := by
    rw [hT_eq]
    exact D.countA_insert_erase_of_mem_setB_of_mem_setA hrB_B hv₀_not hv₀_A
  refine ⟨hInd, hReach, hCard, hCountA, ?_, ?_⟩
  · intro hm hmT
    have htok_self : D.tokenAt (D.transferSlideBToAST I) (D.countA I) hmT = v₀ := by
      have hcongr := D.tokenAt_congr hT_eq rfl hmT
        (by rw [card_insert_erase_of_mem_reachableDestST hv₀_reach]; exact h.1)
      rw [hcongr]
      exact D.tokenAt_insert_erase_self h.1 hv₀_reach _
    have hreach_eq : reachableDestST G (D.transferSlideBToAST I)
        (D.tokenAt (D.transferSlideBToAST I) (D.countA I) hmT) =
        reachableDestST G I rB := by
      rw [htok_self, hT_eq]
      exact reachableDestST_insert_erase hv₀_reach
    refine ⟨?_, ?_, ?_, hreach_eq, ?_⟩
    · rw [htok_self]; exact hv₀_A
    · rw [htok_self]; exact hv₀_reach
    · rw [hreach_eq]; exact self_mem_reachableDestST hI hrB_mem
    · intro w hw hwA; rw [htok_self]; exact hv₀_min w hw hwA
  · intro i hi hiT hne
    have hcongr := D.tokenAt_congr hT_eq rfl hiT
      (by rw [card_insert_erase_of_mem_reachableDestST hv₀_reach]; exact hi)
    rw [hcongr]
    exact D.tokenAt_insert_erase_ne h.1 hi hne hv₀_reach _

@[simp]
theorem card_transferBToAST (I : Finset V) (hI : G.IsIndepSet (I : Set V)) :
    (D.transferBToAST I).card = I.card := by
  by_cases h : D.CanTransferBToAST I
  · rw [D.transferBToAST_of_can h, D.card_leftNormaliseST]
    exact (D.transferSlideBToAST_props hI h).2.2.1
  · rw [D.transferBToAST_of_not_can h]

theorem isIndepSet_transferBToAST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.transferBToAST I : Finset V) : Set V) := by
  by_cases h : D.CanTransferBToAST I
  · rw [D.transferBToAST_of_can h]
    exact D.isIndepSet_leftNormaliseST (D.transferSlideBToAST_props hI h).1
  · rw [D.transferBToAST_of_not_can h]; exact hI

theorem slidingTokenReachable_transferBToAST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.transferBToAST I) := by
  by_cases h : D.CanTransferBToAST I
  · rw [D.transferBToAST_of_can h]
    have hprops := D.transferSlideBToAST_props hI h
    exact hprops.2.1.trans (D.slidingTokenReachable_leftNormaliseST hprops.1)
  · rw [D.transferBToAST_of_not_can h]; exact SlidingTokenReachable.refl hI

theorem countA_transferBToAST_of_can {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (h : D.CanTransferBToAST I) :
    D.countA (D.transferBToAST I) = D.countA I + 1 := by
  rw [D.transferBToAST_of_can h, D.countA_leftNormaliseST]
  exact (D.transferSlideBToAST_props hI h).2.2.2.1

theorem leftNormaliseST_transferBToAST {I : Finset V} (h : D.CanTransferBToAST I) :
    D.leftNormaliseST (D.transferBToAST I) = D.transferBToAST I := by
  rw [D.transferBToAST_of_can h, D.leftNormaliseST_idem]

/-- Main structural properties of a single greedy $B \to A$ transfer step `D.transferBToAST I`
when `D.CanTransferBToAST I` holds. -/
theorem transferBToAST_props {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (h : D.CanTransferBToAST I) :
    let m := D.countA I
    let S' := D.transferBToAST I
    (∀ (hm : m < I.card) (hm' : m < S'.card),
      let rB := D.tokenAt I m hm
      let uA := D.tokenAt S' m hm'
      uA ∈ D.setA ∧ rB ∈ reachableDestST G S' uA ∧
        reachableDestST G I rB ⊆ reachableDestST G S' uA ∧
        (∀ w ∈ reachableDestST G S' uA, w ∈ D.setA → D.leA uA w) ∧
        (∀ w ∈ reachableDestST G I rB, w ∈ D.setA → D.leA uA w)) ∧
    (∀ i (hi : i < I.card) (hi' : i < S'.card),
      i ≠ m → i ≠ m + 1 → D.tokenAt S' i hi' = D.tokenAt I i hi) ∧
    (∀ (hsucc : m + 1 < I.card) (hsucc' : m + 1 < S'.card)
        (hsuccT : m + 1 < (D.transferSlideBToAST I).card),
      D.leB (D.tokenAt S' (m + 1) hsucc') (D.tokenAt I (m + 1) hsucc) ∧
        reachableDestST G (D.transferSlideBToAST I)
          (D.tokenAt (D.transferSlideBToAST I) (m + 1) hsuccT) ⊆
        reachableDestST G S' (D.tokenAt S' (m + 1) hsucc') ∧
        (∀ w ∈ reachableDestST G S' (D.tokenAt S' (m + 1) hsucc'), w ∈ D.setB →
          D.leB (D.tokenAt S' (m + 1) hsucc') w)) := by
  set m := D.countA I
  set T := D.transferSlideBToAST I
  have hT := D.transferSlideBToAST_props hI h
  have hT_ind : G.IsIndepSet (T : Set V) := hT.1
  have hT_card : T.card = I.card := hT.2.2.1
  have hT_countA : D.countA T = m + 1 := hT.2.2.2.1
  have hAT : 0 < D.countA T := by rw [hT_countA]; exact Nat.succ_pos m
  have hS'_eq : D.transferBToAST I = D.leftNormaliseST T := D.transferBToAST_of_can h
  have hnormA := D.tokenAt_leftNormaliseST_chainA hT_ind hAT
  have hne : ∀ i (hi : i < I.card) (hi' : i < (D.transferBToAST I).card),
      i ≠ m → i ≠ m + 1 →
      D.tokenAt (D.transferBToAST I) i hi' = D.tokenAt I i hi := by
    intro i hi hi' him hisucc
    have hiT : i < T.card := by rw [hT_card]; exact hi
    have h1 : D.tokenAt (D.transferBToAST I) i hi' =
        D.tokenAt (D.leftNormaliseST T) i (by rw [D.card_leftNormaliseST]; exact hiT) :=
      D.tokenAt_congr hS'_eq rfl _ _
    have hneA : i ≠ D.countA T - 1 ∨ D.countA T = 0 := by
      left; rw [hT_countA, Nat.add_sub_cancel]; exact him
    rw [h1, D.tokenAt_leftNormaliseST_ne T hiT hneA (by rw [hT_countA]; exact hisucc)]
    exact hT.2.2.2.2.2 i hi hiT him
  refine ⟨?_, hne, ?_⟩
  · intro hm hm'
    have hmT : m < T.card := by rw [hT_card]; exact hm
    have hTm := hT.2.2.2.2.1 hm hmT
    have htok_uA : D.tokenAt (D.transferBToAST I) m hm' =
        D.tokenAt (D.leftNormaliseST T) (D.countA T - 1)
          (by rw [D.card_leftNormaliseST, hT_countA, Nat.add_sub_cancel]; exact hmT) :=
      D.tokenAt_congr hS'_eq (by rw [hT_countA, Nat.add_sub_cancel]) _ _
    have htok_v : D.tokenAt T (D.countA T - 1)
        (by rw [hT_countA, Nat.add_sub_cancel]; exact hmT) = D.tokenAt T m hmT :=
      D.tokenAt_congr rfl (by rw [hT_countA, Nat.add_sub_cancel]) _ _
    have huA_A : D.tokenAt (D.transferBToAST I) m hm' ∈ D.setA := by
      rw [D.tokenAt_mem_setA_iff hm', D.countA_transferBToAST_of_can hI h]
      exact Nat.lt_succ_self m
    have hsub : reachableDestST G I (D.tokenAt I m hm) ⊆
        reachableDestST G (D.transferBToAST I) (D.tokenAt (D.transferBToAST I) m hm') := by
      rw [← hTm.2.2.2.1, ← htok_v, htok_uA, hS'_eq]
      exact hnormA.2.2.1
    have hminS' : ∀ w ∈ reachableDestST G (D.transferBToAST I)
        (D.tokenAt (D.transferBToAST I) m hm'), w ∈ D.setA →
        D.leA (D.tokenAt (D.transferBToAST I) m hm') w := by
      intro w hw hwA
      rw [htok_uA] at hw ⊢
      rw [hS'_eq] at hw
      exact hnormA.2.2.2 w hw hwA
    exact ⟨huA_A, hsub (self_mem_reachableDestST hI (D.tokenAt_mem hm)),
      hsub, hminS', fun w hw hwA ↦ hminS' w (hsub hw) hwA⟩
  · intro hsucc hsucc' hsuccT
    have hBT : D.countA T < T.card := by rw [hT_countA]; exact hsuccT
    have hnormB := D.tokenAt_leftNormaliseST_chainB hT_ind hBT
    have htok1 : D.tokenAt (D.transferBToAST I) (m + 1) hsucc' =
        D.tokenAt (D.leftNormaliseST T) (D.countA T)
          (by rw [D.card_leftNormaliseST]; exact hBT) :=
      D.tokenAt_congr hS'_eq hT_countA.symm _ _
    have htok2 : D.tokenAt T (D.countA T) hBT = D.tokenAt T (m + 1) hsuccT :=
      D.tokenAt_congr rfl hT_countA _ _
    have htok3 : D.tokenAt T (m + 1) hsuccT = D.tokenAt I (m + 1) hsucc :=
      hT.2.2.2.2.2 (m + 1) hsucc hsuccT (Nat.succ_ne_self m)
    refine ⟨?_, ?_, ?_⟩
    · rw [htok1, ← htok3, ← htok2]; exact hnormB.1
    · rw [htok1, hS'_eq, ← htok2]; exact hnormB.2.2.1
    · intro w hw hwB
      rw [htok1] at hw ⊢
      rw [hS'_eq] at hw
      exact hnormB.2.2.2 w hw hwB

/-- A greedy $B \to A$ transfer step leaves every token already in chain $A$ ($i < \nabla_I(A)$)
at its exact vertex, and weakly increases `D.weightRank` for every token $i < |I|$. -/
theorem tokenAt_transferBToAST_of_lt_countA {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {i : ℕ} (hiA : i < D.countA I) (hi : i < I.card)
    (hi' : i < (D.transferBToAST I).card) :
    D.tokenAt (D.transferBToAST I) i hi' = D.tokenAt I i hi := by
  by_cases h : D.CanTransferBToAST I
  · exact (D.transferBToAST_props hI h).2.1 i hi hi' (ne_of_lt hiA) (by omega)
  · exact D.tokenAt_congr (D.transferBToAST_of_not_can h) rfl hi' hi

theorem weightRank_le_tokenAt_transferBToAST {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {i : ℕ} (hi : i < I.card) (hi' : i < (D.transferBToAST I).card) :
    D.weightRank (D.tokenAt I i hi) ≤ D.weightRank (D.tokenAt (D.transferBToAST I) i hi') := by
  by_cases h : D.CanTransferBToAST I
  · have hprops := D.transferBToAST_props hI h
    set m := D.countA I
    by_cases him : i = m
    · subst him
      have hrB_B : D.tokenAt I (D.countA I) hi ∈ D.setB :=
        (D.tokenAt_mem_setB_iff hi).mpr (le_refl _)
      have huA_A : D.tokenAt (D.transferBToAST I) (D.countA I) hi' ∈ D.setA :=
        (hprops.1 hi hi').1
      exact le_of_lt (D.weightRank_lt_iff_cases.mpr (Or.inr (Or.inr ⟨hrB_B, huA_A⟩)))
    · by_cases hisucc : i = m + 1
      · subst hisucc
        have hsuccT : m + 1 < (D.transferSlideBToAST I).card := by
          rw [(D.transferSlideBToAST_props hI h).2.2.1]; exact hi
        have hleB := (hprops.2.2 hi hi' hsuccT).1
        have h2B : D.tokenAt (D.transferBToAST I) (m + 1) hi' ∈ D.setB := by
          rw [D.tokenAt_mem_setB_iff hi', D.countA_transferBToAST_of_can hI h]
        refine D.weightRank_le_iff_cases.mpr ⟨fun h1A ↦ ?_, fun _ ↦ Or.inr ⟨h2B, hleB⟩⟩
        have hlt := (D.tokenAt_mem_setA_iff hi).mp h1A
        omega
      · rw [hprops.2.1 i hi hi' him hisucc]
  · rw [D.tokenAt_congr (D.transferBToAST_of_not_can h) rfl hi' hi]

/-!
## 3. Iterated Transfers, Half-Passes, and Full Pass
-/

/-- Execute $q$ consecutive greedy $A \to B$ transfer steps starting from $S$. -/
noncomputable def iterTransferAToBST : ℕ → Finset V → Finset V
  | 0, S => S
  | q + 1, S => iterTransferAToBST q (D.transferAToBST S)

/-- Execute $q$ consecutive greedy $B \to A$ transfer steps starting from $S$. -/
noncomputable def iterTransferBToAST : ℕ → Finset V → Finset V
  | 0, S => S
  | q + 1, S => iterTransferBToAST q (D.transferBToAST S)

/-- Bounded loop executing greedy $A \to B$ transfers until no transfer is available. -/
noncomputable def halfPassAToBLoop : ℕ → Finset V → Finset V
  | 0, S => S
  | fuel + 1, S =>
    if D.CanTransferAToBST S then
      halfPassAToBLoop fuel (D.transferAToBST S)
    else S

/-- Bounded loop executing greedy $B \to A$ transfers until no transfer is available. -/
noncomputable def halfPassBToALoop : ℕ → Finset V → Finset V
  | 0, S => S
  | fuel + 1, S =>
    if D.CanTransferBToAST S then
      halfPassBToALoop fuel (D.transferBToAST S)
    else S

/-- The $A \to B$ half-pass: first left-normalise both chains, then repeatedly transfer the
rightmost token of $A$ to the leftmost reachable vertex of $B$ (left-normalising after each
transfer) until no such transfer is possible. -/
noncomputable def halfPassAToB (I : Finset V) : Finset V :=
  D.halfPassAToBLoop I.card (D.leftNormaliseST I)

/-- The $B \to A$ half-pass: first left-normalise both chains, then repeatedly transfer the
rightmost token of $B$ to the leftmost reachable vertex of $A$ (left-normalising after each
transfer) until no such transfer is possible. -/
noncomputable def halfPassBToA (I : Finset V) : Finset V :=
  D.halfPassBToALoop I.card (D.leftNormaliseST I)

/-- One complete pass of the Sliding Token canonicalisation procedure: an $A \to B$ half-pass
followed by a $B \to A$ half-pass. -/
noncomputable def passST (I : Finset V) : Finset V :=
  D.halfPassBToALoop I.card (D.halfPassAToB I)

theorem halfPassAToB_def (I : Finset V) :
    D.halfPassAToB I = D.halfPassAToBLoop I.card (D.leftNormaliseST I) := rfl

theorem halfPassBToA_def (I : Finset V) :
    D.halfPassBToA I = D.halfPassBToALoop I.card (D.leftNormaliseST I) := rfl

theorem passST_def (I : Finset V) :
    D.passST I = D.halfPassBToALoop I.card (D.halfPassAToB I) := rfl

@[simp] theorem iterTransferAToBST_zero (S : Finset V) : D.iterTransferAToBST 0 S = S := rfl

@[simp] theorem iterTransferAToBST_succ (q : ℕ) (S : Finset V) :
    D.iterTransferAToBST (q + 1) S = D.iterTransferAToBST q (D.transferAToBST S) := rfl

theorem iterTransferAToBST_succ' (q : ℕ) (S : Finset V) :
    D.iterTransferAToBST (q + 1) S = D.transferAToBST (D.iterTransferAToBST q S) := by
  induction q generalizing S with
  | zero => rfl
  | succ q ih => exact ih (D.transferAToBST S)

@[simp] theorem iterTransferBToAST_zero (S : Finset V) : D.iterTransferBToAST 0 S = S := rfl

@[simp] theorem iterTransferBToAST_succ (q : ℕ) (S : Finset V) :
    D.iterTransferBToAST (q + 1) S = D.iterTransferBToAST q (D.transferBToAST S) := rfl

theorem iterTransferBToAST_succ' (q : ℕ) (S : Finset V) :
    D.iterTransferBToAST (q + 1) S = D.transferBToAST (D.iterTransferBToAST q S) := by
  induction q generalizing S with
  | zero => rfl
  | succ q ih => exact ih (D.transferBToAST S)

@[simp] theorem halfPassAToBLoop_zero (S : Finset V) : D.halfPassAToBLoop 0 S = S := rfl

theorem halfPassAToBLoop_succ (fuel : ℕ) (S : Finset V) :
    D.halfPassAToBLoop (fuel + 1) S =
      if D.CanTransferAToBST S then
        D.halfPassAToBLoop fuel (D.transferAToBST S)
      else S := rfl

@[simp] theorem halfPassBToALoop_zero (S : Finset V) : D.halfPassBToALoop 0 S = S := rfl

theorem halfPassBToALoop_succ (fuel : ℕ) (S : Finset V) :
    D.halfPassBToALoop (fuel + 1) S =
      if D.CanTransferBToAST S then
        D.halfPassBToALoop fuel (D.transferBToAST S)
      else S := rfl

@[simp]
theorem card_iterTransferAToBST (q : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (D.iterTransferAToBST q S).card = S.card := by
  induction q generalizing S with
  | zero => rfl
  | succ q ih =>
    rw [iterTransferAToBST_succ, ih (D.isIndepSet_transferAToBST hS),
      D.card_transferAToBST S hS]

theorem isIndepSet_iterTransferAToBST (q : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.IsIndepSet ((D.iterTransferAToBST q S : Finset V) : Set V) := by
  induction q generalizing S with
  | zero => exact hS
  | succ q ih => exact ih (D.isIndepSet_transferAToBST hS)

theorem slidingTokenReachable_iterTransferAToBST (q : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    SlidingTokenReachable G S (D.iterTransferAToBST q S) := by
  induction q generalizing S with
  | zero => exact SlidingTokenReachable.refl hS
  | succ q ih =>
    exact (D.slidingTokenReachable_transferAToBST hS).trans
      (ih (D.isIndepSet_transferAToBST hS))

@[simp]
theorem card_iterTransferBToAST (q : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (D.iterTransferBToAST q S).card = S.card := by
  induction q generalizing S with
  | zero => rfl
  | succ q ih =>
    rw [iterTransferBToAST_succ, ih (D.isIndepSet_transferBToAST hS),
      D.card_transferBToAST S hS]

theorem isIndepSet_iterTransferBToAST (q : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.IsIndepSet ((D.iterTransferBToAST q S : Finset V) : Set V) := by
  induction q generalizing S with
  | zero => exact hS
  | succ q ih => exact ih (D.isIndepSet_transferBToAST hS)

theorem slidingTokenReachable_iterTransferBToAST (q : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    SlidingTokenReachable G S (D.iterTransferBToAST q S) := by
  induction q generalizing S with
  | zero => exact SlidingTokenReachable.refl hS
  | succ q ih =>
    exact (D.slidingTokenReachable_transferBToAST hS).trans
      (ih (D.isIndepSet_transferBToAST hS))

@[simp]
theorem card_halfPassAToBLoop (fuel : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (D.halfPassAToBLoop fuel S).card = S.card := by
  induction fuel generalizing S with
  | zero => rfl
  | succ fuel ih =>
    rw [halfPassAToBLoop_succ]
    split_ifs with h
    · rw [ih (D.isIndepSet_transferAToBST hS), D.card_transferAToBST S hS]
    · rfl

theorem isIndepSet_halfPassAToBLoop (fuel : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.IsIndepSet ((D.halfPassAToBLoop fuel S : Finset V) : Set V) := by
  induction fuel generalizing S with
  | zero => exact hS
  | succ fuel ih =>
    rw [halfPassAToBLoop_succ]
    split_ifs with h
    · exact ih (D.isIndepSet_transferAToBST hS)
    · exact hS

theorem slidingTokenReachable_halfPassAToBLoop (fuel : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    SlidingTokenReachable G S (D.halfPassAToBLoop fuel S) := by
  induction fuel generalizing S with
  | zero => exact SlidingTokenReachable.refl hS
  | succ fuel ih =>
    rw [halfPassAToBLoop_succ]
    split_ifs with h
    · exact (D.slidingTokenReachable_transferAToBST hS).trans
        (ih (D.isIndepSet_transferAToBST hS))
    · exact SlidingTokenReachable.refl hS

theorem leftNormaliseST_halfPassAToBLoop (fuel : ℕ) {S : Finset V}
    (hnorm : D.leftNormaliseST S = S) :
    D.leftNormaliseST (D.halfPassAToBLoop fuel S) = D.halfPassAToBLoop fuel S := by
  induction fuel generalizing S with
  | zero => exact hnorm
  | succ fuel ih =>
    rw [halfPassAToBLoop_succ]
    split_ifs with h
    · exact ih (D.leftNormaliseST_transferAToBST h)
    · exact hnorm

theorem countA_halfPassAToBLoop_le (fuel : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    D.countA (D.halfPassAToBLoop fuel S) ≤ D.countA S := by
  induction fuel generalizing S with
  | zero => exact le_refl _
  | succ fuel ih =>
    rw [halfPassAToBLoop_succ]
    split_ifs with h
    · exact (ih (D.isIndepSet_transferAToBST hS)).trans
        (by rw [D.countA_transferAToBST_of_can hS h]; exact Nat.sub_le _ _)
    · exact le_refl _

theorem not_canTransferAToBST_halfPassAToBLoop (fuel : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hfuel : D.countA S ≤ fuel) :
    ¬ D.CanTransferAToBST (D.halfPassAToBLoop fuel S) := by
  induction fuel generalizing S with
  | zero =>
    rw [halfPassAToBLoop_zero]
    intro hcan
    have hpos := hcan.1
    omega
  | succ fuel ih =>
    rw [halfPassAToBLoop_succ]
    split_ifs with h
    · refine ih (D.isIndepSet_transferAToBST hS) ?_
      rw [D.countA_transferAToBST_of_can hS h]
      have hpos := h.1
      omega
    · exact h

@[simp]
theorem card_halfPassBToALoop (fuel : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    (D.halfPassBToALoop fuel S).card = S.card := by
  induction fuel generalizing S with
  | zero => rfl
  | succ fuel ih =>
    rw [halfPassBToALoop_succ]
    split_ifs with h
    · rw [ih (D.isIndepSet_transferBToAST hS), D.card_transferBToAST S hS]
    · rfl

theorem isIndepSet_halfPassBToALoop (fuel : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    G.IsIndepSet ((D.halfPassBToALoop fuel S : Finset V) : Set V) := by
  induction fuel generalizing S with
  | zero => exact hS
  | succ fuel ih =>
    rw [halfPassBToALoop_succ]
    split_ifs with h
    · exact ih (D.isIndepSet_transferBToAST hS)
    · exact hS

theorem slidingTokenReachable_halfPassBToALoop (fuel : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) :
    SlidingTokenReachable G S (D.halfPassBToALoop fuel S) := by
  induction fuel generalizing S with
  | zero => exact SlidingTokenReachable.refl hS
  | succ fuel ih =>
    rw [halfPassBToALoop_succ]
    split_ifs with h
    · exact (D.slidingTokenReachable_transferBToAST hS).trans
        (ih (D.isIndepSet_transferBToAST hS))
    · exact SlidingTokenReachable.refl hS

theorem leftNormaliseST_halfPassBToALoop (fuel : ℕ) {S : Finset V}
    (hnorm : D.leftNormaliseST S = S) :
    D.leftNormaliseST (D.halfPassBToALoop fuel S) = D.halfPassBToALoop fuel S := by
  induction fuel generalizing S with
  | zero => exact hnorm
  | succ fuel ih =>
    rw [halfPassBToALoop_succ]
    split_ifs with h
    · exact ih (D.leftNormaliseST_transferBToAST h)
    · exact hnorm

theorem le_countA_halfPassBToALoop (fuel : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V)) :
    D.countA S ≤ D.countA (D.halfPassBToALoop fuel S) := by
  induction fuel generalizing S with
  | zero => exact le_refl _
  | succ fuel ih =>
    rw [halfPassBToALoop_succ]
    split_ifs with h
    · exact (Nat.le_add_right _ 1).trans
        (D.countA_transferBToAST_of_can hS h ▸ ih (D.isIndepSet_transferBToAST hS))
    · exact le_refl _

theorem not_canTransferBToAST_halfPassBToALoop (fuel : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hfuel : S.card - D.countA S ≤ fuel) :
    ¬ D.CanTransferBToAST (D.halfPassBToALoop fuel S) := by
  induction fuel generalizing S with
  | zero =>
    rw [halfPassBToALoop_zero]
    intro hcan
    have hlt := hcan.1
    omega
  | succ fuel ih =>
    rw [halfPassBToALoop_succ]
    split_ifs with h
    · refine ih (D.isIndepSet_transferBToAST hS) ?_
      rw [D.card_transferBToAST S hS, D.countA_transferBToAST_of_can hS h]
      have hlt := h.1
      omega
    · exact h

theorem tokenAt_halfPassBToALoop_of_lt_countA (fuel : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) {i : ℕ} (hiA : i < D.countA S) (hi : i < S.card)
    (hi' : i < (D.halfPassBToALoop fuel S).card) :
    D.tokenAt (D.halfPassBToALoop fuel S) i hi' = D.tokenAt S i hi := by
  induction fuel generalizing S with
  | zero => rfl
  | succ fuel ih =>
    by_cases h : D.CanTransferBToAST S
    · have hstep : D.halfPassBToALoop (fuel + 1) S =
          D.halfPassBToALoop fuel (D.transferBToAST S) := by
        rw [halfPassBToALoop_succ]; simp only [h, ↓reduceIte]
      have hiA' : i < D.countA (D.transferBToAST S) := by
        rw [D.countA_transferBToAST_of_can hS h]; omega
      have hi1 : i < (D.transferBToAST S).card := by
        rw [D.card_transferBToAST S hS]; exact hi
      have hi2 : i < (D.halfPassBToALoop fuel (D.transferBToAST S)).card := by
        rw [D.card_halfPassBToALoop fuel (D.isIndepSet_transferBToAST hS)]; exact hi1
      rw [D.tokenAt_congr hstep rfl hi' hi2,
        ih (D.isIndepSet_transferBToAST hS) hiA' hi1 hi2,
        D.tokenAt_transferBToAST_of_lt_countA hS hiA hi hi1]
    · have hstep : D.halfPassBToALoop (fuel + 1) S = S := by
        rw [halfPassBToALoop_succ]; simp only [h, ↓reduceIte]
      exact D.tokenAt_congr hstep rfl hi' hi

theorem weightRank_le_tokenAt_halfPassBToALoop (fuel : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) {i : ℕ} (hi : i < S.card)
    (hi' : i < (D.halfPassBToALoop fuel S).card) :
    D.weightRank (D.tokenAt S i hi) ≤
      D.weightRank (D.tokenAt (D.halfPassBToALoop fuel S) i hi') := by
  induction fuel generalizing S with
  | zero => exact le_refl _
  | succ fuel ih =>
    by_cases h : D.CanTransferBToAST S
    · have hstep : D.halfPassBToALoop (fuel + 1) S =
          D.halfPassBToALoop fuel (D.transferBToAST S) := by
        rw [halfPassBToALoop_succ]; simp only [h, ↓reduceIte]
      have hi1 : i < (D.transferBToAST S).card := by
        rw [D.card_transferBToAST S hS]; exact hi
      have hi2 : i < (D.halfPassBToALoop fuel (D.transferBToAST S)).card := by
        rw [D.card_halfPassBToALoop fuel (D.isIndepSet_transferBToAST hS)]; exact hi1
      rw [D.tokenAt_congr hstep rfl hi' hi2]
      exact (D.weightRank_le_tokenAt_transferBToAST hS hi hi1).trans
        (ih (D.isIndepSet_transferBToAST hS) hi1 hi2)
    · have hstep : D.halfPassBToALoop (fuel + 1) S = S := by
        rw [halfPassBToALoop_succ]; simp only [h, ↓reduceIte]
      rw [D.tokenAt_congr hstep rfl hi' hi]

@[simp]
theorem card_halfPassAToB {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (D.halfPassAToB I).card = I.card := by
  unfold halfPassAToB
  rw [D.card_halfPassAToBLoop _ (D.isIndepSet_leftNormaliseST hI), D.card_leftNormaliseST]

theorem isIndepSet_halfPassAToB {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.halfPassAToB I : Finset V) : Set V) :=
  D.isIndepSet_halfPassAToBLoop _ (D.isIndepSet_leftNormaliseST hI)

theorem slidingTokenReachable_halfPassAToB {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.halfPassAToB I) :=
  (D.slidingTokenReachable_leftNormaliseST hI).trans
    (D.slidingTokenReachable_halfPassAToBLoop _ (D.isIndepSet_leftNormaliseST hI))

theorem leftNormaliseST_halfPassAToB (I : Finset V) :
    D.leftNormaliseST (D.halfPassAToB I) = D.halfPassAToB I :=
  D.leftNormaliseST_halfPassAToBLoop _ (D.leftNormaliseST_idem I)

theorem countA_halfPassAToB_le {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.countA (D.halfPassAToB I) ≤ D.countA I := by
  have h := D.countA_halfPassAToBLoop_le I.card (D.isIndepSet_leftNormaliseST hI)
  rwa [D.countA_leftNormaliseST] at h

theorem not_canTransferAToBST_halfPassAToB {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ¬ D.CanTransferAToBST (D.halfPassAToB I) := by
  refine D.not_canTransferAToBST_halfPassAToBLoop I.card (D.isIndepSet_leftNormaliseST hI) ?_
  rw [D.countA_leftNormaliseST]
  exact D.countA_le_card I

@[simp]
theorem card_passST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (D.passST I).card = I.card := by
  unfold passST
  rw [D.card_halfPassBToALoop _ (D.isIndepSet_halfPassAToB hI), D.card_halfPassAToB hI]

theorem isIndepSet_passST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.passST I : Finset V) : Set V) :=
  D.isIndepSet_halfPassBToALoop _ (D.isIndepSet_halfPassAToB hI)

theorem slidingTokenReachable_passST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.passST I) :=
  (D.slidingTokenReachable_halfPassAToB hI).trans
    (D.slidingTokenReachable_halfPassBToALoop _ (D.isIndepSet_halfPassAToB hI))

theorem leftNormaliseST_passST (I : Finset V) :
    D.leftNormaliseST (D.passST I) = D.passST I :=
  D.leftNormaliseST_halfPassBToALoop _ (D.leftNormaliseST_halfPassAToB I)

theorem not_canTransferBToAST_passST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    ¬ D.CanTransferBToAST (D.passST I) := by
  refine D.not_canTransferBToAST_halfPassBToALoop I.card (D.isIndepSet_halfPassAToB hI) ?_
  rw [D.card_halfPassAToB hI]
  exact Nat.sub_le _ _

/-!
## 4. LIFO Stack Return (`wellParenthesized_stack_return`)
-/

/-- When `D.halfPassAToBLoop fuel S = S` on a left-normalised independent set $S$, the 0-step
stack return `T = S` satisfies all properties of `wellParenthesized_stack_return`. -/
private theorem wellParenthesized_stack_return_of_eq (fuel : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hnorm : D.leftNormaliseST S = S)
    (hloop_eq : D.halfPassAToBLoop fuel S = S) :
    let S_mid := D.halfPassAToBLoop fuel S
    let d := D.countA S - D.countA S_mid
    let T := D.iterTransferBToAST d S_mid
    G.IsIndepSet (T : Set V) ∧ T.card = S.card ∧
      D.countA T = D.countA S ∧ D.leftNormaliseST T = T ∧
      (∀ fuel₂, d ≤ fuel₂ →
        D.halfPassBToALoop fuel₂ S_mid = D.halfPassBToALoop (fuel₂ - d) T) ∧
      (∀ i (hi : i < S.card) (hiT : i < T.card),
        i < D.countA S → D.leA (D.tokenAt T i hiT) (D.tokenAt S i hi)) ∧
      (∀ q ≤ d, D.countA S - 1 - q < S.card → ∀ (hmT : D.countA S - 1 - q < T.card)
          (hm_q : D.countA S - 1 - q < (D.iterTransferAToBST q S).card),
        q < D.countA S →
        ∀ w ∈ reachableDestST G (D.iterTransferAToBST q S)
            (D.tokenAt (D.iterTransferAToBST q S) (D.countA S - 1 - q) hm_q),
          w ∈ D.setA → D.leA (D.tokenAt T (D.countA S - 1 - q) hmT) w) ∧
      (∀ (hB : D.countA S < S.card) (hBT : D.countA S < T.card),
        D.leB (D.tokenAt T (D.countA S) hBT) (D.tokenAt S (D.countA S) hB) ∧
          reachableDestST G S (D.tokenAt S (D.countA S) hB) ⊆
            reachableDestST G T (D.tokenAt T (D.countA S) hBT) ∧
          (∀ w ∈ reachableDestST G T (D.tokenAt T (D.countA S) hBT), w ∈ D.setB →
            D.leB (D.tokenAt T (D.countA S) hBT) w)) ∧
      (∀ i (hi : i < S.card) (hiT : i < T.card),
        D.countA S < i → D.tokenAt T i hiT = D.tokenAt S i hi) := by
  have hd : D.countA S - D.countA (D.halfPassAToBLoop fuel S) = 0 := by
    rw [hloop_eq, Nat.sub_self]
  have hT_eq : D.iterTransferBToAST
      (D.countA S - D.countA (D.halfPassAToBLoop fuel S))
      (D.halfPassAToBLoop fuel S) = S := by
    rw [hd, hloop_eq]; rfl
  refine ⟨by rw [hT_eq]; exact hS, by rw [hT_eq], by rw [hT_eq],
    by rw [hT_eq]; exact hnorm, ?_, ?_, ?_, ?_, ?_⟩
  · intro fuel₂ _
    rw [hT_eq, hd, Nat.sub_zero, hloop_eq]
  · intro i hi hiT _
    rw [D.tokenAt_congr hT_eq rfl hiT hi]
    exact D.leA_refl _
  · intro q hq hm hmT hm_q hlt w hw hwA
    rw [hd] at hq
    have hq0 : q = 0 := Nat.eq_zero_of_le_zero hq
    subst hq0
    have hA : 0 < D.countA S := hlt
    have hnormA := D.tokenAt_leftNormaliseST_chainA hS hA
    have hSq_eq : D.iterTransferAToBST 0 S = D.leftNormaliseST S := hnorm.symm
    have htokT : D.tokenAt
        (D.iterTransferBToAST (D.countA S - D.countA (D.halfPassAToBLoop fuel S))
          (D.halfPassAToBLoop fuel S)) (D.countA S - 1 - 0) hmT =
        D.tokenAt (D.leftNormaliseST S) (D.countA S - 1)
          (by rw [D.card_leftNormaliseST]; exact hm) :=
      D.tokenAt_congr (hT_eq.trans hnorm.symm) (by omega) _ _
    have htokSq : D.tokenAt (D.iterTransferAToBST 0 S) (D.countA S - 1 - 0) hm_q =
        D.tokenAt (D.leftNormaliseST S) (D.countA S - 1)
          (by rw [D.card_leftNormaliseST]; exact hm) :=
      D.tokenAt_congr hSq_eq (by omega) _ _
    rw [htokT]
    rw [htokSq, hSq_eq] at hw
    exact hnormA.2.2.2 w hw hwA
  · intro hB hBT
    have hnormB := D.tokenAt_leftNormaliseST_chainB hS hB
    have hT_norm_eq : D.iterTransferBToAST
        (D.countA S - D.countA (D.halfPassAToBLoop fuel S))
        (D.halfPassAToBLoop fuel S) = D.leftNormaliseST S :=
      hT_eq.trans hnorm.symm
    refine ⟨?_, ?_, ?_⟩
    · rw [D.tokenAt_congr hT_eq rfl hBT hB]; exact D.leB_refl _
    · rw [D.tokenAt_congr hT_eq rfl hBT hB]
      intro w hw; rwa [hT_eq]
    · intro w hw hwB
      have htok : D.tokenAt
          (D.iterTransferBToAST (D.countA S - D.countA (D.halfPassAToBLoop fuel S))
            (D.halfPassAToBLoop fuel S)) (D.countA S) hBT =
          D.tokenAt (D.leftNormaliseST S) (D.countA S)
            (by rw [D.card_leftNormaliseST]; exact hB) :=
        D.tokenAt_congr hT_norm_eq rfl _ _
      rw [htok] at hw ⊢
      rw [hT_norm_eq] at hw
      exact hnormB.2.2.2 w hw hwB
  · intro i hi hiT _
    exact D.tokenAt_congr hT_eq rfl hiT hi

/-- **LIFO Stack Matching Theorem (`wellParenthesized_stack_return`)**:
When the $A \to B$ half-pass starting from a left-normalised independent set $S$ performs
$d = \nabla_S(A) - \nabla_{S_{\mathrm{mid}}}(A)$ transfers to reach
$S_{\mathrm{mid}} = \mathrm{halfPassAToBLoop}\, \mathrm{fuel}\, S$, the first $d$ steps of the
$B \to A$ half-pass from $S_{\mathrm{mid}}$ are all valid $B \to A$ transfers that pop the $d$
transferred tokens back to $A$ in reverse (LIFO) order, reaching
$T = \mathrm{iterTransferBToAST}\, d\, S_{\mathrm{mid}}$. -/
theorem wellParenthesized_stack_return (fuel : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hnorm : D.leftNormaliseST S = S) :
    let S_mid := D.halfPassAToBLoop fuel S
    let d := D.countA S - D.countA S_mid
    let T := D.iterTransferBToAST d S_mid
    G.IsIndepSet (T : Set V) ∧ T.card = S.card ∧
      D.countA T = D.countA S ∧ D.leftNormaliseST T = T ∧
      (∀ fuel₂, d ≤ fuel₂ →
        D.halfPassBToALoop fuel₂ S_mid = D.halfPassBToALoop (fuel₂ - d) T) ∧
      (∀ i (hi : i < S.card) (hiT : i < T.card),
        i < D.countA S → D.leA (D.tokenAt T i hiT) (D.tokenAt S i hi)) ∧
      (∀ q ≤ d, D.countA S - 1 - q < S.card → ∀ (hmT : D.countA S - 1 - q < T.card)
          (hm_q : D.countA S - 1 - q < (D.iterTransferAToBST q S).card),
        q < D.countA S →
        ∀ w ∈ reachableDestST G (D.iterTransferAToBST q S)
            (D.tokenAt (D.iterTransferAToBST q S) (D.countA S - 1 - q) hm_q),
          w ∈ D.setA → D.leA (D.tokenAt T (D.countA S - 1 - q) hmT) w) ∧
      (∀ (hB : D.countA S < S.card) (hBT : D.countA S < T.card),
        D.leB (D.tokenAt T (D.countA S) hBT) (D.tokenAt S (D.countA S) hB) ∧
          reachableDestST G S (D.tokenAt S (D.countA S) hB) ⊆
            reachableDestST G T (D.tokenAt T (D.countA S) hBT) ∧
          (∀ w ∈ reachableDestST G T (D.tokenAt T (D.countA S) hBT), w ∈ D.setB →
            D.leB (D.tokenAt T (D.countA S) hBT) w)) ∧
      (∀ i (hi : i < S.card) (hiT : i < T.card),
        D.countA S < i → D.tokenAt T i hiT = D.tokenAt S i hi) := by
  induction fuel generalizing S with
  | zero => exact D.wellParenthesized_stack_return_of_eq 0 hS hnorm rfl
  | succ fuel ih =>
    by_cases hcan : D.CanTransferAToBST S
    · have hloop_eq : D.halfPassAToBLoop (fuel + 1) S =
          D.halfPassAToBLoop fuel (D.transferAToBST S) := by
        rw [halfPassAToBLoop_succ]; simp only [hcan, ↓reduceIte]
      set S' := D.transferAToBST S
      have hS'_ind : G.IsIndepSet (S' : Set V) := D.isIndepSet_transferAToBST hS
      have hS'_norm : D.leftNormaliseST S' = S' := D.leftNormaliseST_transferAToBST hcan
      have hS'_card : S'.card = S.card := D.card_transferAToBST S hS
      have hS'_countA : D.countA S' = D.countA S - 1 := D.countA_transferAToBST_of_can hS hcan
      have hstepA := D.transferAToBST_props hS hcan
      have hih := ih hS'_ind hS'_norm
      set S_mid := D.halfPassAToBLoop fuel S'
      set d' := D.countA S' - D.countA S_mid
      set T' := D.iterTransferBToAST d' S_mid
      have hT'_ind : G.IsIndepSet (T' : Set V) := hih.1
      have hT'_card : T'.card = S.card := hih.2.1.trans hS'_card
      have hT'_countA : D.countA T' = D.countA S' := hih.2.2.1
      have hle_mid : D.countA S_mid ≤ D.countA S' := D.countA_halfPassAToBLoop_le fuel hS'_ind
      have hd_eq : D.countA S - D.countA (D.halfPassAToBLoop (fuel + 1) S) = d' + 1 := by
        rw [hloop_eq]
        have hpos := hcan.1
        omega
      set m := D.countA S - 1
      have hm_S : m < S.card :=
        lt_of_lt_of_le (Nat.sub_lt hcan.1 Nat.one_pos) (D.countA_le_card S)
      have hm_S' : m < S'.card := by rw [hS'_card]; exact hm_S
      have hm_T' : m < T'.card := by rw [hT'_card]; exact hm_S
      have hm_eq_countA_S' : D.countA S' = m := hS'_countA
      have hm_eq_countA_T' : D.countA T' = m := hT'_countA.trans hS'_countA
      have hBT' : D.countA T' < T'.card := by rw [hm_eq_countA_T']; exact hm_T'
      have hBS' : D.countA S' < S'.card := by rw [hm_eq_countA_S']; exact hm_S'
      have hBT'_S' : D.countA S' < T'.card := by rw [hm_eq_countA_S']; exact hm_T'
      have hih_B := hih.2.2.2.2.2.2.2.1 hBS' hBT'_S'
      have htok_S'_m : D.tokenAt S' (D.countA S') hBS' = D.tokenAt S' m hm_S' :=
        D.tokenAt_congr rfl hm_eq_countA_S' _ _
      have htok_T'_m : D.tokenAt T' (D.countA S') hBT'_S' = D.tokenAt T' m hm_T' :=
        D.tokenAt_congr rfl hm_eq_countA_S' _ _
      have htok_T'_countA : D.tokenAt T' (D.countA T') hBT' = D.tokenAt T' m hm_T' :=
        D.tokenAt_congr rfl hm_eq_countA_T' _ _
      have hsub_S_T' : reachableDestST G S (D.tokenAt S m hm_S) ⊆
          reachableDestST G T' (D.tokenAt T' (D.countA T') hBT') := by
        refine (hstepA.1 hm_S hm_S').2.2.1.trans ?_
        rw [← htok_S'_m, htok_T'_countA, ← htok_T'_m]
        exact hih_B.2.1
      have hrA_in_T' : D.tokenAt S m hm_S ∈
          reachableDestST G T' (D.tokenAt T' (D.countA T') hBT') :=
        hsub_S_T' (self_mem_reachableDestST hS (D.tokenAt_mem hm_S))
      have hrA_A : D.tokenAt S m hm_S ∈ D.setA :=
        (D.tokenAt_mem_setA_iff hm_S).mpr (Nat.sub_lt hcan.1 Nat.one_pos)
      have hcanB_T' : D.CanTransferBToAST T' :=
        ⟨hBT', ⟨D.tokenAt S m hm_S, Finset.mem_inter.mpr ⟨hrA_in_T', hrA_A⟩⟩⟩
      have hstepB := D.transferBToAST_props hT'_ind hcanB_T'
      set T := D.transferBToAST T'
      have hT_eq : D.iterTransferBToAST
          (D.countA S - D.countA (D.halfPassAToBLoop (fuel + 1) S))
          (D.halfPassAToBLoop (fuel + 1) S) = T := by
        rw [hd_eq, hloop_eq, D.iterTransferBToAST_succ' d' S_mid]
      have hT_ind : G.IsIndepSet (T : Set V) := D.isIndepSet_transferBToAST hT'_ind
      have hT_card : T.card = S.card := (D.card_transferBToAST T' hT'_ind).trans hT'_card
      have hT_countA : D.countA T = D.countA S := by
        rw [D.countA_transferBToAST_of_can hT'_ind hcanB_T', hm_eq_countA_T']
        have hpos := hcan.1
        omega
      have hT_norm : D.leftNormaliseST T = T := D.leftNormaliseST_transferBToAST hcanB_T'
      have hBT'_T : D.countA T' < T.card := by
        rw [D.card_transferBToAST T' hT'_ind]; exact hBT'
      have hleA_T : ∀ i (hi : i < S.card) (hiT : i < T.card),
          i < D.countA S → D.leA (D.tokenAt T i hiT) (D.tokenAt S i hi) := by
        intro i hi hiT hiA
        have hiT' : i < T'.card := by rw [hT'_card]; exact hi
        have hiS' : i < S'.card := by rw [hS'_card]; exact hi
        by_cases him : i = m
        · subst him
          have htok_T_m : D.tokenAt T m hiT = D.tokenAt T (D.countA T') hBT'_T :=
            D.tokenAt_congr rfl hm_eq_countA_T'.symm _ _
          rw [htok_T_m]
          exact (hstepB.1 hBT' hBT'_T).2.2.2.2 (D.tokenAt S m hi) hrA_in_T' hrA_A
        · have hi_lt_m : i < D.countA T' := by rw [hm_eq_countA_T']; omega
          rw [D.tokenAt_transferBToAST_of_lt_countA hT'_ind hi_lt_m hiT' hiT]
          have hi_lt_S' : i < D.countA S' := by rw [hm_eq_countA_S']; omega
          exact D.leA_trans (hih.2.2.2.2.2.1 i hiS' hiT' hi_lt_S')
            (hstepA.2.2 i hi hiS' hi_lt_S')
      refine ⟨by rw [hT_eq]; exact hT_ind, by rw [hT_eq]; exact hT_card,
        by rw [hT_eq]; exact hT_countA, by rw [hT_eq]; exact hT_norm, ?_, ?_, ?_, ?_, ?_⟩
      · intro fuel₂ hfuel₂
        rw [hT_eq]
        rw [hd_eq] at hfuel₂ ⊢
        rw [hloop_eq, hih.2.2.2.2.1 fuel₂ (by omega)]
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : fuel₂ - d' ≠ 0) with ⟨k, hk⟩
        have hsub_eq : fuel₂ - (d' + 1) = k := by omega
        rw [hk, hsub_eq, halfPassBToALoop_succ]
        split_ifs with h
        · rfl
        · exact absurd hcanB_T' h
      · intro i hi hiT hiA
        rw [D.tokenAt_congr hT_eq rfl hiT (by rw [hT_card]; exact hi)]
        exact hleA_T i hi _ hiA
      · intro q hq hm_qS hm_qT hm_q hlt_q w hw hwA
        rw [hd_eq] at hq
        cases q with
        | zero =>
          have hm₀_eq : D.countA S - 1 - 0 = m := Nat.sub_zero _
          have htok_Sq : D.tokenAt (D.iterTransferAToBST 0 S) (D.countA S - 1 - 0) hm_q =
              D.tokenAt S m hm_S :=
            D.tokenAt_congr rfl hm₀_eq _ _
          rw [htok_Sq] at hw
          have htok_T : D.tokenAt
              (D.iterTransferBToAST (D.countA S - D.countA (D.halfPassAToBLoop (fuel + 1) S))
                (D.halfPassAToBLoop (fuel + 1) S)) (D.countA S - 1 - 0) hm_qT =
              D.tokenAt T (D.countA T') hBT'_T :=
            D.tokenAt_congr hT_eq (hm₀_eq.trans hm_eq_countA_T'.symm) _ _
          rw [htok_T]
          exact (hstepB.1 hBT' hBT'_T).2.2.2.2 w (hsub_S_T' hw) hwA
        | succ q =>
          have hq' : q ≤ d' := Nat.le_of_succ_le_succ hq
          have hm₀_eq : D.countA S - 1 - (q + 1) = D.countA S' - 1 - q := by
            rw [hS'_countA]; omega
          have hm_S'q : D.countA S' - 1 - q < S'.card := by
            rw [hS'_card, ← hm₀_eq]; exact hm_qS
          have hm_T'q : D.countA S' - 1 - q < T'.card := by
            rw [hT'_card, ← hm₀_eq]; exact hm_qS
          have hm_iter_q : D.countA S' - 1 - q < (D.iterTransferAToBST q S').card := by
            rw [D.card_iterTransferAToBST q hS'_ind]; exact hm_S'q
          have hlt_S' : q < D.countA S' := by rw [hS'_countA]; omega
          have htok_Sq : D.tokenAt (D.iterTransferAToBST (q + 1) S)
              (D.countA S - 1 - (q + 1)) hm_q =
              D.tokenAt (D.iterTransferAToBST q S') (D.countA S' - 1 - q) hm_iter_q :=
            D.tokenAt_congr rfl hm₀_eq _ _
          rw [htok_Sq] at hw
          have hle_T' := hih.2.2.2.2.2.2.1 q hq' hm_S'q hm_T'q hm_iter_q hlt_S' w hw hwA
          have hlt_T' : D.countA S - 1 - (q + 1) < D.countA T' := by
            rw [hm_eq_countA_T', ← hS'_countA]; omega
          have hm₀_T' : D.countA S - 1 - (q + 1) < T'.card := by
            rw [hm₀_eq]; exact hm_T'q
          have hm₀_T : D.countA S - 1 - (q + 1) < T.card := by
            rw [D.card_transferBToAST T' hT'_ind]; exact hm₀_T'
          have htok_T : D.tokenAt
              (D.iterTransferBToAST (D.countA S - D.countA (D.halfPassAToBLoop (fuel + 1) S))
                (D.halfPassAToBLoop (fuel + 1) S)) (D.countA S - 1 - (q + 1)) hm_qT =
              D.tokenAt T' (D.countA S' - 1 - q) hm_T'q := by
            rw [D.tokenAt_congr hT_eq rfl hm_qT hm₀_T,
              D.tokenAt_transferBToAST_of_lt_countA hT'_ind hlt_T' hm₀_T' hm₀_T,
              D.tokenAt_congr rfl hm₀_eq hm₀_T' hm_T'q]
          rw [htok_T]
          exact hle_T'
      · intro hB hBT_goal
        have hBT : D.countA S < T.card := by rw [hT_card]; exact hB
        have hBT'_succ : D.countA T' + 1 < T'.card := by
          rw [hm_eq_countA_T', hT'_card]
          have hpos := hcan.1
          omega
        have hBT_succ : D.countA T' + 1 < T.card := by
          rw [D.card_transferBToAST T' hT'_ind]; exact hBT'_succ
        have hcountA_eq_succ : D.countA S = D.countA T' + 1 := by
          rw [hm_eq_countA_T']
          have hpos := hcan.1
          omega
        set T_slide := D.transferSlideBToAST T'
        have hTslide := D.transferSlideBToAST_props hT'_ind hcanB_T'
        have hTslide_card : T_slide.card = S.card := hTslide.2.2.1.trans hT'_card
        have hBTslide : D.countA T' + 1 < T_slide.card := by
          rw [hTslide.2.2.1]; exact hBT'_succ
        have hsucc_B := hstepB.2.2 hBT'_succ hBT_succ hBTslide
        have htok_T_B : D.tokenAt
            (D.iterTransferBToAST (D.countA S - D.countA (D.halfPassAToBLoop (fuel + 1) S))
              (D.halfPassAToBLoop (fuel + 1) S)) (D.countA S) hBT_goal =
            D.tokenAt T (D.countA T' + 1) hBT_succ :=
          D.tokenAt_congr hT_eq hcountA_eq_succ _ _
        have htok_T'_B : D.tokenAt T' (D.countA T' + 1) hBT'_succ =
            D.tokenAt S (D.countA S) hB := by
          have h1 : D.tokenAt T' (D.countA T' + 1) hBT'_succ =
              D.tokenAt T' (D.countA S) (by rw [hT'_card]; exact hB) :=
            D.tokenAt_congr rfl hcountA_eq_succ.symm _ _
          rw [h1, hih.2.2.2.2.2.2.2.2 (D.countA S) (by rw [hS'_card]; exact hB) _
            (by rw [hm_eq_countA_S']; omega)]
          exact hstepA.2.1 (D.countA S) hB _ (by omega) (by omega)
        have htok_Tslide_B : D.tokenAt T_slide (D.countA T' + 1) hBTslide =
            D.tokenAt S (D.countA S) hB := by
          rw [hTslide.2.2.2.2.2 (D.countA T' + 1) hBT'_succ hBTslide (Nat.succ_ne_self _)]
          exact htok_T'_B
        have hsub_S_Tslide : reachableDestST G S (D.tokenAt S (D.countA S) hB) ⊆
            reachableDestST G T_slide (D.tokenAt T_slide (D.countA T' + 1) hBTslide) := by
          rw [htok_Tslide_B]
          refine reachableDestST_subset_of_forall_exists_dominates hTslide.1
            (by rw [← htok_Tslide_B]; exact D.tokenAt_mem hBTslide) ?_
          intro y hy
          rcases Finset.mem_erase.mp hy with ⟨hy_ne, hy_mem⟩
          rcases D.mem_iff_exists_tokenAt.mp hy_mem with ⟨j, hj, rfl⟩
          have hj_ne : j ≠ D.countA S := by
            intro hjeq
            apply hy_ne
            rw [← htok_Tslide_B]
            exact D.tokenAt_congr rfl (hjeq.trans hcountA_eq_succ) hj hBTslide
          have hjS : j < S.card := by rwa [← hTslide_card]
          refine ⟨D.tokenAt S j hjS, Finset.mem_erase.mpr ⟨?_, D.tokenAt_mem hjS⟩, ?_⟩
          · intro htok_eq
            exact hj_ne ((D.tokenAt_inj hjS hB).mp htok_eq)
          · rcases lt_trichotomy j (D.countA S) with hj_lt | hj_eq | hj_gt
            · by_cases hjm : j = D.countA T'
              · have hBT'_Tslide : D.countA T' < T_slide.card := by
                  rw [hTslide.2.2.1]; exact hBT'
                have hTslide_m := hTslide.2.2.2.2.1 hBT' hBT'_Tslide
                have htok_j : D.tokenAt T_slide j hj =
                    D.tokenAt T_slide (D.countA T') hBT'_Tslide :=
                  D.tokenAt_congr rfl hjm _ _
                have htok_S_j : D.tokenAt S j hjS = D.tokenAt S m hm_S :=
                  D.tokenAt_congr rfl (hjm.trans hm_eq_countA_T') _ _
                rw [htok_j, htok_S_j]
                exact D.dominates_of_leA hTslide_m.1 hrA_A
                  (hTslide_m.2.2.2.2 _ hrA_in_T' hrA_A)
              · have hjT' : j < T'.card := by rw [hT'_card]; exact hjS
                have hj_lt_T' : j < D.countA T' := by rw [hm_eq_countA_T']; omega
                have hj_lt_S' : j < D.countA S' := by rw [hm_eq_countA_S']; omega
                have hjS' : j < S'.card := by rw [hS'_card]; exact hjS
                rw [hTslide.2.2.2.2.2 j hjT' hj hjm]
                exact D.dominates_of_leA
                  ((D.tokenAt_mem_setA_iff hjT').mpr hj_lt_T')
                  ((D.tokenAt_mem_setA_iff hjS).mpr hj_lt)
                  (D.leA_trans (hih.2.2.2.2.2.1 j hjS' hjT' hj_lt_S')
                    (hstepA.2.2 j hjS hjS' hj_lt_S'))
            · exact absurd hj_eq hj_ne
            · have hjT' : j < T'.card := by rw [hT'_card]; exact hjS
              have hjS' : j < S'.card := by rw [hS'_card]; exact hjS
              have hjm : j ≠ D.countA T' := by rw [hm_eq_countA_T']; omega
              rw [hTslide.2.2.2.2.2 j hjT' hj hjm,
                hih.2.2.2.2.2.2.2.2 j hjS' hjT' (by rw [hm_eq_countA_S']; omega),
                hstepA.2.1 j hjS hjS' (by omega) (by omega)]
        refine ⟨?_, ?_, ?_⟩
        · rw [htok_T_B, ← htok_T'_B]
          exact hsucc_B.1
        · rw [htok_T_B, hT_eq]
          exact hsub_S_Tslide.trans hsucc_B.2.1
        · intro w hw hwB
          rw [htok_T_B] at hw ⊢
          rw [hT_eq] at hw
          exact hsucc_B.2.2 w hw hwB
      · intro i hi hiT hgt
        have hiT' : i < T'.card := by rw [hT'_card]; exact hi
        have hiS' : i < S'.card := by rw [hS'_card]; exact hi
        have h1 : D.tokenAt
            (D.iterTransferBToAST (D.countA S - D.countA (D.halfPassAToBLoop (fuel + 1) S))
              (D.halfPassAToBLoop (fuel + 1) S)) i hiT =
            D.tokenAt T i (by rw [D.card_transferBToAST T' hT'_ind]; exact hiT') :=
          D.tokenAt_congr hT_eq rfl _ _
        rw [h1, hstepB.2.1 i hiT' _ (by rw [hm_eq_countA_T']; omega)
          (by rw [hm_eq_countA_T']; omega)]
        rw [hih.2.2.2.2.2.2.2.2 i hiS' hiT' (by rw [hm_eq_countA_S']; omega)]
        exact hstepA.2.1 i hi hiS' (by omega) (by omega)
    · refine D.wellParenthesized_stack_return_of_eq (fuel + 1) hS hnorm ?_
      rw [halfPassAToBLoop_succ]
      simp only [hcan, ↓reduceIte]

/-!
## 5. Lemma 9 (`lem:pass-monotonicity`) and Corollary 4 (`cor:pass-weight`)
-/

/-- The number of tokens in chain $A$ never decreases after one complete pass `D.passST I`. -/
theorem countA_le_countA_passST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.countA I ≤ D.countA (D.passST I) := by
  set S₀ := D.leftNormaliseST I
  have hS₀ : G.IsIndepSet (S₀ : Set V) := D.isIndepSet_leftNormaliseST hI
  have hnorm₀ : D.leftNormaliseST S₀ = S₀ := D.leftNormaliseST_idem I
  have hstack := D.wellParenthesized_stack_return I.card hS₀ hnorm₀
  set S_mid := D.halfPassAToB I
  set d := D.countA S₀ - D.countA S_mid
  set T := D.iterTransferBToAST d S_mid
  have hd_le : d ≤ I.card := by
    dsimp only [d]; rw [D.countA_leftNormaliseST]
    exact (Nat.sub_le _ _).trans (D.countA_le_card I)
  have hpass_eq : D.passST I = D.halfPassBToALoop (I.card - d) T :=
    hstack.2.2.2.2.1 I.card hd_le
  rw [hpass_eq, ← D.countA_leftNormaliseST I, ← hstack.2.2.1]
  exact D.le_countA_halfPassBToALoop (I.card - d) hstack.1

/-- **Pass Monotonicity Theorem**:
After applying one pass $I' = D.\mathrm{passST}\, I$ to an independent set $I$, for every token
index $m < |I|$ locating $u = D.\mathrm{tokenAt}\, I\, m$ in $I$ and
$v = D.\mathrm{tokenAt}\, I'\, m$ in $I'$:
- If $u \in A$ ($m < \nabla_I(A)$), then $v \in A$ and $v \preceq_A u$.
- If $u \in B$ ($\nabla_I(A) \le m$), then either $v \in A$, or $v \in B$ and $v \preceq_B u$. -/
theorem pass_monotonicity {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {m : ℕ} (hm : m < I.card) (hm' : m < (D.passST I).card) :
    let u := D.tokenAt I m hm
    let v := D.tokenAt (D.passST I) m hm'
    (u ∈ D.setA → v ∈ D.setA ∧ D.leA v u) ∧
      (u ∈ D.setB → v ∈ D.setA ∨ (v ∈ D.setB ∧ D.leB v u)) := by
  set S₀ := D.leftNormaliseST I
  have hS₀ : G.IsIndepSet (S₀ : Set V) := D.isIndepSet_leftNormaliseST hI
  have hnorm₀ : D.leftNormaliseST S₀ = S₀ := D.leftNormaliseST_idem I
  have hstack := D.wellParenthesized_stack_return I.card hS₀ hnorm₀
  set S_mid := D.halfPassAToB I
  set d := D.countA S₀ - D.countA S_mid
  set T := D.iterTransferBToAST d S_mid
  have hT_ind : G.IsIndepSet (T : Set V) := hstack.1
  have hT_card : T.card = I.card := hstack.2.1.trans (D.card_leftNormaliseST I)
  have hT_countA : D.countA T = D.countA I :=
    hstack.2.2.1.trans (D.countA_leftNormaliseST I)
  have hd_le : d ≤ I.card := by
    dsimp only [d]; rw [D.countA_leftNormaliseST]
    exact (Nat.sub_le _ _).trans (D.countA_le_card I)
  have hpass_eq : D.passST I = D.halfPassBToALoop (I.card - d) T :=
    hstack.2.2.2.2.1 I.card hd_le
  have hm_S₀ : m < S₀.card := by rw [D.card_leftNormaliseST]; exact hm
  have hm_T : m < T.card := by rw [hT_card]; exact hm
  have hle_S₀_I : ∀ i (hi : i < I.card) (hi0 : i < S₀.card),
      (i < D.countA I → D.leA (D.tokenAt S₀ i hi0) (D.tokenAt I i hi)) ∧
      (i = D.countA I → D.leB (D.tokenAt S₀ i hi0) (D.tokenAt I i hi)) ∧
      (D.countA I < i → D.tokenAt S₀ i hi0 = D.tokenAt I i hi) := by
    intro i hi hi0
    refine ⟨?_, ?_, ?_⟩
    · intro hiA
      by_cases hi1 : i + 1 = D.countA I
      · have hA : 0 < D.countA I := by omega
        have hnormA := D.tokenAt_leftNormaliseST_chainA hI hA
        have htok0 : D.tokenAt S₀ i hi0 =
            D.tokenAt S₀ (D.countA I - 1)
              (by rw [D.card_leftNormaliseST, ← hi1]; exact hi) :=
          D.tokenAt_congr rfl (by omega) _ _
        have htokI : D.tokenAt I i hi =
            D.tokenAt I (D.countA I - 1) (by rw [← hi1]; exact hi) :=
          D.tokenAt_congr rfl (by omega) _ _
        rw [htok0, htokI]
        exact hnormA.1
      · rw [D.tokenAt_leftNormaliseST_ne I hi (Or.inl (by omega)) (by omega)]
        exact D.leA_refl _
    · intro hiB_eq
      have hB : D.countA I < I.card := by omega
      have hnormB := D.tokenAt_leftNormaliseST_chainB hI hB
      have htok0 : D.tokenAt S₀ i hi0 =
          D.tokenAt S₀ (D.countA I) (by rw [D.card_leftNormaliseST]; exact hB) :=
        D.tokenAt_congr rfl hiB_eq _ _
      have htokI : D.tokenAt I i hi = D.tokenAt I (D.countA I) hB :=
        D.tokenAt_congr rfl hiB_eq _ _
      rw [htok0, htokI]
      exact hnormB.1
    · intro hi_gt
      exact D.tokenAt_leftNormaliseST_ne I hi (Or.inl (by omega)) (by omega)
  refine ⟨?_, ?_⟩
  · intro huA
    have hm_lt_A : m < D.countA I := (D.tokenAt_mem_setA_iff hm).mp huA
    have hm_lt_T : m < D.countA T := by rwa [hT_countA]
    have htok_pass : D.tokenAt (D.passST I) m hm' = D.tokenAt T m hm_T := by
      have h1 : D.tokenAt (D.passST I) m hm' =
          D.tokenAt (D.halfPassBToALoop (I.card - d) T) m
            (by rw [D.card_halfPassBToALoop _ hT_ind]; exact hm_T) :=
        D.tokenAt_congr hpass_eq rfl _ _
      rw [h1]
      exact D.tokenAt_halfPassBToALoop_of_lt_countA (I.card - d) hT_ind hm_lt_T hm_T _
    have hT_A : D.tokenAt T m hm_T ∈ D.setA :=
      (D.tokenAt_mem_setA_iff hm_T).mpr hm_lt_T
    have hle_T_S₀ : D.leA (D.tokenAt T m hm_T) (D.tokenAt S₀ m hm_S₀) :=
      hstack.2.2.2.2.2.1 m hm_S₀ hm_T (by rwa [D.countA_leftNormaliseST])
    have hle_S₀ : D.leA (D.tokenAt S₀ m hm_S₀) (D.tokenAt I m hm) :=
      (hle_S₀_I m hm hm_S₀).1 hm_lt_A
    rw [htok_pass]
    exact ⟨hT_A, D.leA_trans hle_T_S₀ hle_S₀⟩
  · intro huB
    have hm_ge_A : D.countA I ≤ m := (D.tokenAt_mem_setB_iff hm).mp huB
    have hle_T_I : D.leB (D.tokenAt T m hm_T) (D.tokenAt I m hm) := by
      by_cases hm_eq : m = D.countA I
      · have hB : D.countA S₀ < S₀.card := by
          rw [D.countA_leftNormaliseST, D.card_leftNormaliseST]
          omega
        have hBT : D.countA S₀ < T.card := by
          rw [D.countA_leftNormaliseST, hT_card]
          omega
        have hle1 : D.leB (D.tokenAt T (D.countA S₀) hBT) (D.tokenAt S₀ (D.countA S₀) hB) :=
          (hstack.2.2.2.2.2.2.2.1 hB hBT).1
        have htokT : D.tokenAt T m hm_T = D.tokenAt T (D.countA S₀) hBT :=
          D.tokenAt_congr rfl (hm_eq.trans (D.countA_leftNormaliseST I).symm) _ _
        have htokS₀ : D.tokenAt S₀ m hm_S₀ = D.tokenAt S₀ (D.countA S₀) hB :=
          D.tokenAt_congr rfl (hm_eq.trans (D.countA_leftNormaliseST I).symm) _ _
        rw [htokT]
        rw [← htokS₀] at hle1
        exact D.leB_trans hle1 ((hle_S₀_I m hm hm_S₀).2.1 hm_eq)
      · have hm_gt : D.countA I < m := lt_of_le_of_ne hm_ge_A (Ne.symm hm_eq)
        have h1 : D.tokenAt T m hm_T = D.tokenAt S₀ m hm_S₀ :=
          hstack.2.2.2.2.2.2.2.2 m hm_S₀ hm_T (by rwa [D.countA_leftNormaliseST])
        have h2 : D.tokenAt S₀ m hm_S₀ = D.tokenAt I m hm :=
          (hle_S₀_I m hm hm_S₀).2.2 hm_gt
        rw [h1, h2]
        exact D.leB_refl _
    have hrank_le : D.weightRank (D.tokenAt T m hm_T) ≤
        D.weightRank (D.tokenAt (D.passST I) m hm') := by
      have h1 : D.tokenAt (D.passST I) m hm' =
          D.tokenAt (D.halfPassBToALoop (I.card - d) T) m
            (by rw [D.card_halfPassBToALoop _ hT_ind]; exact hm_T) :=
        D.tokenAt_congr hpass_eq rfl _ _
      rw [h1]
      exact D.weightRank_le_tokenAt_halfPassBToALoop (I.card - d) hT_ind hm_T _
    have hT_B : D.tokenAt T m hm_T ∈ D.setB :=
      (D.tokenAt_mem_setB_iff hm_T).mpr (by rwa [hT_countA])
    rcases (D.weightRank_le_iff_cases.mp hrank_le).2 hT_B with hvA | ⟨hvB, hleB⟩
    · exact Or.inl hvA
    · exact Or.inr ⟨hvB, D.leB_trans hleB hle_T_I⟩

/-- Every token's `D.weightRank` weakly increases after one pass `D.passST I`. -/
theorem weightRank_le_passST {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    {m : ℕ} (hm : m < I.card) (hm' : m < (D.passST I).card) :
    D.weightRank (D.tokenAt I m hm) ≤ D.weightRank (D.tokenAt (D.passST I) m hm') :=
  D.weightRank_le_iff_cases.mpr (D.pass_monotonicity hI hm hm')

/-- **Pass Configuration-Weight Monotonicity**:
One pass of the algorithm never decreases the configuration weight:
$W(D.\mathrm{passST}\, I) \ge W(I)$. -/
theorem configWeight_le_configWeight_passST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.configWeight I ≤ D.configWeight (D.passST I) :=
  D.configWeight_le_of_forall_weightRank_le (D.card_passST hI).symm
    (fun _ hm ↦ D.weightRank_le_passST hI hm _)

/-- The additive rank potential $\Phi(I)$ weakly increases after one pass `D.passST I`. -/
theorem rankPotential_le_rankPotential_passST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.rankPotential I ≤ D.rankPotential (D.passST I) :=
  D.rankPotential_le_of_forall_weightRank_le (D.card_passST hI).symm
    (fun _ hm ↦ D.weightRank_le_passST hI hm _)

/-- Every non-terminal pass (`D.passST I ≠ I`) strictly increases the additive rank potential
$\Phi(I) < \Phi(D.\mathrm{passST}\, I)$. -/
theorem rankPotential_lt_rankPotential_passST_of_ne {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hne : D.passST I ≠ I) :
    D.rankPotential I < D.rankPotential (D.passST I) :=
  D.rankPotential_lt_of_forall_weightRank_le_of_ne (D.card_passST hI).symm hne.symm
    (fun _ hm ↦ D.weightRank_le_passST hI hm _)

/-- Every non-terminal pass (`D.passST I ≠ I`) strictly increases the configuration weight
$W(I) < W(D.\mathrm{passST}\, I)$. -/
theorem configWeight_lt_configWeight_passST_of_ne {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hne : D.passST I ≠ I) :
    D.configWeight I < D.configWeight (D.passST I) :=
  D.configWeight_lt_of_forall_weightRank_le_of_ne (D.card_passST hI).symm hne.symm
    (fun _ hm ↦ D.weightRank_le_passST hI hm _)

end Dilworth2Decomposition

end Papers.arxiv_2607_10629
