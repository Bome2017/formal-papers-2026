module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharareh Alipour, Ermiya Farokhnejad,
   "Distributed Dominating Set With Optimal Rounds and Message Size in Bounded Arboricity
   Graphs", arXiv:2606.15411, https://arxiv.org/abs/2606.15411. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_15411.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Lockstep 4-Round Simulation, Correctness, and Partition Properties

This module proves that the 1-bit synchronous port-numbered protocol `mdsProtocol Δ β`
faithfully implements the abstract voting iterations `iterSet`, establishes correctness
(Section 2.2: the output after `4 * ⌈log_β(Δ + 1)⌉` rounds is a dominating set), and proves
the disjointness and partition properties of `S_i`, `C_i`, `D_i`, `D_i'`, and `D_i''`
(Section 2.3) from `arXiv:2606.15411`.

## Main results

- `mdsProtocol_state_four_mul` and `mdsOutput_eq_iterSet`: exact 4-round lockstep simulation
  linking `PortProtocol.run` to `iterSet`.
- `mdsOutput_isDominatingSet`: correctness of the distributed algorithm after
  `4 * ⌈log_β(Δ + 1)⌉` rounds.
- `pairwise_disjoint_addedSet`, `card_iterSet_eq_sum_addedSet`,
  `pairwise_disjoint_newlyDominated`, `biUnion_newlyDominated_eq_univ`: partition properties
  of `S = ⋃ S_i` and `V = ⋃ C_i`.
- `biUnion_optPart_eq`, `optLocalUnion_disjoint_optCrossUnion`,
  `optLocalUnion_union_optCrossUnion`, `optLocal_subset_newlyDominated`: partition properties
  of any dominating set `D⋆ = D' ⊔ D''`.
-/

public section

namespace Papers.arxiv_2606_15411

open Cslib.Distributed.LocalGraph

/-! ### Abstract voting properties -/

section VoteProps

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable {N : PortNumbering G} {Δ : ℕ} {β : ℝ} {S : Finset V} {i : ℕ}

/-- Only undominated vertices cast a vote. -/
theorem vote_notMem_closedNeighborhood {u v : V}
    (h : vote G N Δ β S i u = some v) : u ∉ closedNeighborhood G S := by
  intro hu
  rw [vote_of_mem_closedNeighborhood G hu] at h
  cases h

/-- A vertex votes only for a vertex in its closed neighborhood `N^+(u)`. -/
theorem vote_mem_closedNeighborFinset {u v : V}
    (h : vote G N Δ β S i u = some v) : v ∈ closedNeighborFinset G u := by
  have hdom : u ∉ closedNeighborhood G S := vote_notMem_closedNeighborhood h
  cases hcand : isCandidate G Δ β S i u with
  | true =>
    rw [vote_of_isCandidate G hdom hcand] at h
    injection h with huv
    subst huv
    exact self_mem_closedNeighborFinset G u
  | false =>
    rw [vote_of_not_isCandidate G hdom hcand] at h
    cases hft : firstTruePort (fun p : Fin (G.degree u) ↦
        isCandidate G Δ β S i ((N.port u).symm p).1) with
    | none => simp [hft] at h
    | some p =>
      simp only [hft] at h
      split_ifs at h with hp
      injection h with huv
      subst huv
      exact mem_closedNeighborFinset.mpr (Or.inr ((N.port u).symm ⟨p, hp⟩).2)

/-- Every voted vertex satisfies the candidacy threshold `deg_S(v) ≥ (Δ + 1) / β^i`. -/
theorem vote_threshold {u v : V}
    (h : vote G N Δ β S i u = some v) :
    ((Δ : ℝ) + 1) / β ^ i ≤ (residualDeg G S v : ℝ) := by
  have hdom : u ∉ closedNeighborhood G S := vote_notMem_closedNeighborhood h
  cases hcand : isCandidate G Δ β S i u with
  | true =>
    rw [vote_of_isCandidate G hdom hcand] at h
    injection h with huv
    subst huv
    exact (isCandidate_eq_true G).mp hcand
  | false =>
    rw [vote_of_not_isCandidate G hdom hcand] at h
    cases hft : firstTruePort (fun p : Fin (G.degree u) ↦
        isCandidate G Δ β S i ((N.port u).symm p).1) with
    | none => simp [hft] at h
    | some p =>
      simp only [hft] at h
      split_ifs at h with hp
      injection h with huv
      subst huv
      obtain ⟨_, hspec⟩ := firstTruePort_eq_some_spec hft
      exact (isCandidate_eq_true G).mp hspec

/-- If an undominated vertex `u` has at least one candidate in `N^+(u)`, then `u` casts a vote. -/
theorem vote_isSome_of_candidate {u : V}
    (hdom : u ∉ closedNeighborhood G S)
    (hcand : ∃ v ∈ closedNeighborFinset G u,
      ((Δ : ℝ) + 1) / β ^ i ≤ (residualDeg G S v : ℝ)) :
    ∃ w, vote G N Δ β S i u = some w := by
  cases hself : isCandidate G Δ β S i u with
  | true =>
    exact ⟨u, vote_of_isCandidate G hdom hself⟩
  | false =>
    rw [vote_of_not_isCandidate G hdom hself]
    cases hft : firstTruePort (fun p : Fin (G.degree u) ↦
        isCandidate G Δ β S i ((N.port u).symm p).1) with
    | some p =>
      obtain ⟨hp, _⟩ := firstTruePort_eq_some_spec hft
      exact ⟨((N.port u).symm ⟨p, hp⟩).1, by simp [hp]⟩
    | none =>
      exfalso
      have hnone := firstTruePort_eq_none_iff.mp hft
      obtain ⟨v, hv, hvthr⟩ := hcand
      have hvcand : isCandidate G Δ β S i v = true := (isCandidate_eq_true G).mpr hvthr
      rcases mem_closedNeighborFinset.mp hv with rfl | huv
      · rw [hself] at hvcand
        exact Bool.noConfusion hvcand
      · let p : Fin (G.degree u) := N.port u ⟨v, huv⟩
        have hfalse := hnone p
        have hsymm : ((N.port u).symm p).1 = v := by simp [p]
        rw [hsymm, hvcand] at hfalse
        exact Bool.noConfusion hfalse

end VoteProps

/-! ### 4-round lockstep simulation of `mdsProtocol` -/

section Simulation

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
variable (N : PortNumbering G) (Δ : ℕ) (β : ℝ)

/-- Invariant at the start of iteration `k` (after `4 * k` synchronous 1-bit rounds). -/
def IterInvariant (k : ℕ) : Prop :=
  ∀ u : V,
    let st := (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k) u
    (st.inSet = true ↔ u ∈ iterSet G N Δ β k) ∧
    (st.dom = true ↔ u ∈ closedNeighborhood G (iterSet G N Δ β k)) ∧
    (∀ p : Fin (G.degree u),
      st.nbrDom p.1 = true ↔
        ((N.port u).symm p).1 ∈ closedNeighborhood G (iterSet G N Δ β k))

omit [Fintype V] in
private theorem localResidualDeg_eq_residualDeg {S : Finset V} {u : V} {st : NodeState}
    (hdom : st.dom = true ↔ u ∈ closedNeighborhood G S)
    (hnbr : ∀ p : Fin (G.degree u),
      st.nbrDom p.1 = true ↔ ((N.port u).symm p).1 ∈ closedNeighborhood G S) :
    localResidualDeg (G.degree u) st = residualDeg G S u := by
  rw [localResidualDeg_eq, residualDeg_eq]
  have hnbr_card :
      (Finset.univ.filter fun p : Fin (G.degree u) ↦ !st.nbrDom p.1).card =
        (G.neighborFinset u \ closedNeighborhood G S).card := by
    refine Finset.card_bij
      (fun p _ ↦ ((N.port u).symm p).1)
      ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset]
      refine ⟨((N.port u).symm p).2, fun hmem ↦ ?_⟩
      have htrue : st.nbrDom p.1 = true := (hnbr p).mpr hmem
      simp [htrue] at hp
    · intro p₁ _ p₂ _ heq
      have hsub : (N.port u).symm p₁ = (N.port u).symm p₂ := Subtype.ext heq
      exact (N.port u).symm.injective hsub
    · intro w hw
      rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset] at hw
      refine ⟨N.port u ⟨w, hw.1⟩, ?_, by simp⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      cases hval : st.nbrDom (N.port u ⟨w, hw.1⟩).1 with
      | false => rfl
      | true =>
        exfalso
        have hmem := (hnbr (N.port u ⟨w, hw.1⟩)).mp hval
        simp only [Equiv.symm_apply_apply] at hmem
        exact hw.2 hmem
  rw [hnbr_card]
  have hsplit :
      closedNeighborFinset G u \ closedNeighborhood G S =
        if u ∈ closedNeighborhood G S then
          G.neighborFinset u \ closedNeighborhood G S
        else
          insert u (G.neighborFinset u \ closedNeighborhood G S) := by
    ext w
    split_ifs with hu
    · simp only [Finset.mem_sdiff, mem_closedNeighborFinset, SimpleGraph.mem_neighborFinset]
      constructor
      · intro ⟨h1, h2⟩
        rcases h1 with rfl | hadj
        · exact (h2 hu).elim
        · exact ⟨hadj, h2⟩
      · intro ⟨hadj, h2⟩
        exact ⟨Or.inr hadj, h2⟩
    · simp only [Finset.mem_sdiff, Finset.mem_insert, mem_closedNeighborFinset,
        SimpleGraph.mem_neighborFinset]
      constructor
      · intro ⟨h1, h2⟩
        rcases h1 with rfl | hadj
        · exact Or.inl rfl
        · exact Or.inr ⟨hadj, h2⟩
      · intro h1
        rcases h1 with rfl | ⟨hadj, h2⟩
        · exact ⟨Or.inl rfl, hu⟩
        · exact ⟨Or.inr hadj, h2⟩
  rw [hsplit]
  by_cases hu : u ∈ closedNeighborhood G S
  · have hst : st.dom = true := hdom.mpr hu
    simp [hu, hst]
  · have hst : st.dom = false := by
      cases hval : st.dom with
      | false => rfl
      | true => exact (hu (hdom.mp hval)).elim
    have hnotmem : u ∉ G.neighborFinset u \ closedNeighborhood G S := by
      simp
    simp [hu, hst, Finset.card_insert_of_notMem hnotmem, Nat.add_comm]

omit [Fintype V] in
private theorem localIsCandidate_eq_isCandidate {S : Finset V} {i : ℕ} {u : V} {st : NodeState}
    (hdom : st.dom = true ↔ u ∈ closedNeighborhood G S)
    (hnbr : ∀ p : Fin (G.degree u),
      st.nbrDom p.1 = true ↔ ((N.port u).symm p).1 ∈ closedNeighborhood G S) :
    localIsCandidate Δ β i (G.degree u) st = isCandidate G Δ β S i u := by
  apply Bool.eq_iff_iff.mpr
  rw [localIsCandidate_eq_true, isCandidate_eq_true,
    localResidualDeg_eq_residualDeg G N hdom hnbr]

/-- Lockstep 4-round simulation theorem: after `4 * k` synchronous 1-bit rounds, every node's
local state matches `iterSet G N Δ β k` and its closed neighborhood. -/
theorem mdsProtocol_state_four_mul (k : ℕ) : IterInvariant G N Δ β k := by
  induction k with
  | zero =>
    intro u
    change _ ∧ _ ∧ _
    rw [Nat.mul_zero, PortProtocol.state_zero, mdsProtocol_init]
    simp
  | succ k ih =>
    let S_k := iterSet G N Δ β k
    have hcand_all : ∀ w : V,
        localIsCandidate Δ β (k + 1) (G.degree w)
          ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k) w) =
          isCandidate G Δ β S_k (k + 1) w := fun w ↦
      localIsCandidate_eq_isCandidate G N Δ β (ih w).2.1 (ih w).2.2
    -- Step 1: state after round `4 * k` (`4 * k + 1`)
    have hst1 : ∀ u : V,
        let st1 := (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 1) u
        (st1.inSet = true ↔ u ∈ S_k) ∧
        (st1.dom = true ↔ u ∈ closedNeighborhood G S_k) ∧
        (st1.voteSelf = true ↔ vote G N Δ β S_k (k + 1) u = some u) ∧
        (∀ (v : V) (huv : G.Adj u v),
          st1.votePort = some (N.port u ⟨v, huv⟩).1 ↔
            vote G N Δ β S_k (k + 1) u = some v) := by
      intro u
      have hu := ih u
      have hinc :
          (fun i : Fin (G.degree u) ↦
            let w := (N.port u).symm i
            (mdsProtocol Δ β).send (4 * k) (G.degree w.1)
              ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k) w.1)
              (N.port w.1 ⟨u, w.2.symm⟩)) =
            (fun i : Fin (G.degree u) ↦
              isCandidate G Δ β S_k (k + 1) ((N.port u).symm i).1) := by
        funext i
        dsimp only
        rw [mdsProtocol_send_mod0, hcand_all]
      have hst1_eq :
          (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 1) u =
            (let st0 := (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k) u
             if st0.dom then
               { st0 with votePort := none, voteSelf := false }
             else if isCandidate G Δ β S_k (k + 1) u then
               { st0 with votePort := none, voteSelf := true }
             else
               { st0 with
                   votePort := firstTruePort (fun i : Fin (G.degree u) ↦
                     isCandidate G Δ β S_k (k + 1) ((N.port u).symm i).1)
                   voteSelf := false }) := by
        rw [PortProtocol.state_succ, hinc, mdsProtocol_recv_mod0, hcand_all u]
      dsimp only
      rw [hst1_eq]
      by_cases hdom : u ∈ closedNeighborhood G S_k
      · have hdomT : ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k) u).dom = true :=
          hu.2.1.mpr hdom
        simp only [hdomT, ↓reduceIte]
        refine ⟨hu.1, iff_of_true trivial hdom, ?_, ?_⟩
        · rw [vote_of_mem_closedNeighborhood G hdom]
          simp
        · intro v huv
          rw [vote_of_mem_closedNeighborhood G hdom]
          simp
      · have hdomF : ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k) u).dom = false := by
          cases hval : ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k) u).dom with
          | false => rfl
          | true => exact (hdom (hu.2.1.mp hval)).elim
        simp only [hdomF, Bool.false_eq_true, ↓reduceIte]
        cases hcand : isCandidate G Δ β S_k (k + 1) u with
        | true =>
          simp only [↓reduceIte]
          refine ⟨hu.1, iff_of_false Bool.noConfusion hdom, ?_, ?_⟩
          · rw [vote_of_isCandidate G hdom hcand]
            simp
          · intro v huv
            rw [vote_of_isCandidate G hdom hcand]
            have hne : u ≠ v := G.ne_of_adj huv
            simp [hne]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨hu.1, iff_of_false id hdom, ?_, ?_⟩
          · simp only [false_iff]
            intro hvu
            rw [vote_of_not_isCandidate G hdom hcand] at hvu
            cases hft : firstTruePort (fun i : Fin (G.degree u) ↦
                isCandidate G Δ β S_k (k + 1) ((N.port u).symm i).1) with
            | none => simp [hft] at hvu
            | some p =>
              simp only [hft] at hvu
              split_ifs at hvu with hp
              injection hvu with heq
              exact G.ne_of_adj ((N.port u).symm ⟨p, hp⟩).2 heq.symm
          · intro v huv
            rw [vote_of_not_isCandidate G hdom hcand]
            cases hft : firstTruePort (fun i : Fin (G.degree u) ↦
                isCandidate G Δ β S_k (k + 1) ((N.port u).symm i).1) with
            | none => simp
            | some p =>
              obtain ⟨hp, _⟩ := firstTruePort_eq_some_spec hft
              simp only [hp, ↓reduceDIte, Option.some.injEq]
              constructor
              · intro heq
                have hfin : (⟨p, hp⟩ : Fin (G.degree u)) = N.port u ⟨v, huv⟩ :=
                  Fin.ext heq
                rw [hfin]
                simp
              · intro heq
                have hsub : (N.port u).symm ⟨p, hp⟩ = ⟨v, huv⟩ := Subtype.ext heq
                have hfin : (⟨p, hp⟩ : Fin (G.degree u)) = N.port u ⟨v, huv⟩ :=
                  (N.port u).symm_apply_eq.mp hsub
                exact congrArg Fin.val hfin
    -- Step 2: state after round `4 * k + 1` (`4 * k + 2`)
    have hst2 : ∀ v : V,
        let st2 := (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 2) v
        (st2.inSet = true ↔ v ∈ iterSet G N Δ β (k + 1)) ∧
        (st2.dom = true ↔
          v ∈ closedNeighborhood G S_k ∨ v ∈ addedSet G N Δ β (k + 1)) := by
      intro v
      have hinc2 :
          (fun i : Fin (G.degree v) ↦
            let w := (N.port v).symm i
            (mdsProtocol Δ β).send (4 * k + 1) (G.degree w.1)
              ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 1) w.1)
              (N.port w.1 ⟨v, w.2.symm⟩)) =
            (fun i : Fin (G.degree v) ↦
              let w := (N.port v).symm i
              ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 1) w.1).votePort ==
                some (N.port w.1 ⟨v, w.2.symm⟩).1) := by
        funext i
        dsimp only
        rw [mdsProtocol_send_mod1]
      have hst2_eq :
          (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 2) v =
            let st1 := (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 1) v
            let voted := st1.voteSelf || anyTruePort (fun i : Fin (G.degree v) ↦
              let w := (N.port v).symm i
              ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 1) w.1).votePort ==
                some (N.port w.1 ⟨v, w.2.symm⟩).1)
            { st1 with
                inSet := st1.inSet || voted
                dom := st1.dom || voted
                votePort := none
                voteSelf := false } := by
        rw [show 4 * k + 2 = (4 * k + 1) + 1 from rfl, PortProtocol.state_succ, hinc2,
          mdsProtocol_recv_mod1]
      have hvoted :
          (((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 1) v).voteSelf ||
            anyTruePort (fun i : Fin (G.degree v) ↦
              let w := (N.port v).symm i
              ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 1) w.1).votePort ==
                some (N.port w.1 ⟨v, w.2.symm⟩).1)) = true ↔
          v ∈ addedSet G N Δ β (k + 1) := by
        rw [Bool.or_eq_true, anyTruePort_eq_true, mem_addedSet_succ]
        simp only [beq_iff_eq]
        constructor
        · rintro (hself | ⟨i, hi⟩)
          · exact ⟨v, (hst1 v).2.2.1.mp hself⟩
          · let w := (N.port v).symm i
            exact ⟨w.1, ((hst1 w.1).2.2.2 v w.2.symm).mp hi⟩
        · rintro ⟨u, hu⟩
          have hmem := vote_mem_closedNeighborFinset hu
          rcases mem_closedNeighborFinset.mp hmem with rfl | huv
          · exact Or.inl ((hst1 v).2.2.1.mpr hu)
          · let uNbr : G.neighborSet v := ⟨u, huv.symm⟩
            refine Or.inr ⟨N.port v uNbr, ?_⟩
            generalize hw : (N.port v).symm (N.port v uNbr) = w
            have hw' : w = uNbr := hw.symm.trans ((N.port v).symm_apply_apply uNbr)
            subst hw'
            exact ((hst1 u).2.2.2 v huv).mpr hu
      dsimp only
      rw [hst2_eq]
      constructor
      · simp only [Bool.or_eq_true, (hst1 v).1, hvoted, iterSet_succ, Finset.mem_union]
        rfl
      · simp only [Bool.or_eq_true, (hst1 v).2.1, hvoted]
    -- Step 3: state after round `4 * k + 2` (`4 * k + 3`)
    have hst3 : ∀ u : V,
        let st3 := (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 3) u
        (st3.inSet = true ↔ u ∈ iterSet G N Δ β (k + 1)) ∧
        (st3.dom = true ↔ u ∈ closedNeighborhood G (iterSet G N Δ β (k + 1))) := by
      intro u
      have hinc3 :
          (fun i : Fin (G.degree u) ↦
            let w := (N.port u).symm i
            (mdsProtocol Δ β).send (4 * k + 2) (G.degree w.1)
              ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 2) w.1)
              (N.port w.1 ⟨u, w.2.symm⟩)) =
            (fun i : Fin (G.degree u) ↦
              ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 2)
                ((N.port u).symm i).1).inSet) := by
        funext i
        dsimp only
        rw [mdsProtocol_send_mod2]
      have hst3_eq :
          (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 3) u =
            let st2 := (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 2) u
            { st2 with
                dom := st2.dom || anyTruePort (fun i : Fin (G.degree u) ↦
                  ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 2)
                    ((N.port u).symm i).1).inSet) } := by
        rw [show 4 * k + 3 = (4 * k + 2) + 1 from rfl, PortProtocol.state_succ, hinc3,
          mdsProtocol_recv_mod2]
      dsimp only
      rw [hst3_eq]
      refine ⟨(hst2 u).1, ?_⟩
      simp only [Bool.or_eq_true, (hst2 u).2, anyTruePort_eq_true]
      constructor
      · rintro ((huSk | huAdd) | ⟨p, hp⟩)
        · exact closedNeighborhood_mono G (by simp [iterSet_succ, S_k]) huSk
        · exact subset_closedNeighborhood G _ (by simp [iterSet_succ, huAdd])
        · have hw : ((N.port u).symm p).1 ∈ iterSet G N Δ β (k + 1) := (hst2 _).1.mp hp
          exact mem_closedNeighborhood.mpr
            ⟨((N.port u).symm p).1, hw,
              mem_closedNeighborFinset.mpr (Or.inr ((N.port u).symm p).2.symm)⟩
      · intro hmem
        obtain ⟨w, hw, huw⟩ := mem_closedNeighborhood.mp hmem
        rcases mem_closedNeighborFinset.mp huw with rfl | hwu
        · rw [iterSet_succ, Finset.mem_union] at hw
          rcases hw with hwSk | hwAdd
          · exact Or.inl (Or.inl (subset_closedNeighborhood G S_k hwSk))
          · exact Or.inl (Or.inr hwAdd)
        · refine Or.inr ⟨N.port u ⟨w, hwu.symm⟩, ?_⟩
          have hsymm : ((N.port u).symm (N.port u ⟨w, hwu.symm⟩)).1 = w := by simp
          rw [hsymm]
          exact (hst2 w).1.mpr hw
    -- Step 4: state after round `4 * k + 3` (`4 * (k + 1)`)
    intro u
    have hinc4 :
        (fun i : Fin (G.degree u) ↦
          let w := (N.port u).symm i
          (mdsProtocol Δ β).send (4 * k + 3) (G.degree w.1)
            ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 3) w.1)
            (N.port w.1 ⟨u, w.2.symm⟩)) =
          (fun i : Fin (G.degree u) ↦
            ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 3)
              ((N.port u).symm i).1).dom) := by
      funext i
      dsimp only
      rw [mdsProtocol_send_mod3]
    have hst4_eq :
        (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * (k + 1)) u =
          let st3 := (mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 3) u
          { st3 with
              nbrDom := fun p ↦ if h : p < G.degree u then
                ((mdsProtocol Δ β).state N (fun _ ↦ ()) (4 * k + 3)
                  ((N.port u).symm ⟨p, h⟩).1).dom else false } := by
      rw [show 4 * (k + 1) = (4 * k + 3) + 1 from by omega, PortProtocol.state_succ, hinc4,
        mdsProtocol_recv_mod3]
    dsimp only
    rw [hst4_eq]
    refine ⟨(hst3 u).1, (hst3 u).2, ?_⟩
    intro p
    simp only [p.2, ↓reduceDIte]
    exact (hst3 ((N.port u).symm p).1).2

/-- The output of `mdsProtocol Δ β` after `numRounds Δ β` rounds equals
`iterSet G N Δ β (numIters Δ β)`. -/
theorem mdsOutput_eq_iterSet :
    mdsOutput G N Δ β = iterSet G N Δ β (numIters Δ β) := by
  ext u
  rw [mem_mdsOutput, PortProtocol.run, mdsProtocol_output, numRounds_eq]
  exact (mdsProtocol_state_four_mul G N Δ β (numIters Δ β) u).1

end Simulation

/-! ### Correctness and structural partition lemmas -/

section Partitions

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]
variable {N : PortNumbering G} {Δ : ℕ} {β : ℝ}

/-- Monotonicity of `iterSet` in the iteration index. -/
theorem iterSet_mono {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    iterSet G N Δ β k₁ ⊆ iterSet G N Δ β k₂ := by
  induction h with
  | refl => exact Finset.Subset.rfl
  | step _ ih =>
    rw [iterSet_succ]
    exact ih.trans Finset.subset_union_left

/-- `addedSet (k + 1)` is a subset of `iterSet (k + 1)`. -/
theorem addedSet_subset_iterSet (k : ℕ) :
    addedSet G N Δ β (k + 1) ⊆ iterSet G N Δ β (k + 1) := by
  rw [iterSet_succ]
  exact Finset.subset_union_right

/-- No vertex already in `iterSet k` can be voted for again in iteration `k + 1`. -/
theorem addedSet_disjoint_iterSet (hβ : 0 < β) (k : ℕ) :
    Disjoint (addedSet G N Δ β (k + 1)) (iterSet G N Δ β k) := by
  rw [Finset.disjoint_left]
  intro v hvAdd hvPrev
  obtain ⟨u, hu⟩ := (mem_addedSet_succ G).mp hvAdd
  have hthr := vote_threshold hu
  have hzero : residualDeg G (iterSet G N Δ β k) v = 0 := by
    rw [residualDeg_eq, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
    intro w hw
    exact mem_closedNeighborhood.mpr ⟨v, hvPrev, hw⟩
  rw [hzero] at hthr
  have hpos : (0 : ℝ) < ((Δ : ℝ) + 1) / β ^ (k + 1) := by positivity
  linarith

/-- The iteration sets `S_i` (`addedSet`) are pairwise disjoint. -/
theorem pairwise_disjoint_addedSet (hβ : 0 < β) :
    Pairwise fun i j ↦ Disjoint (addedSet G N Δ β i) (addedSet G N Δ β j) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  cases j with
  | zero => omega
  | succ j' =>
    cases i with
    | zero => simp
    | succ i' =>
      have hle : i' + 1 ≤ j' := by omega
      have hsub : addedSet G N Δ β (i' + 1) ⊆ iterSet G N Δ β j' :=
        (addedSet_subset_iterSet i').trans (iterSet_mono hle)
      exact (addedSet_disjoint_iterSet hβ j').symm.mono_left hsub

/-- Cardinality of `iterSet m` equals `∑_{i=1}^m |S_i|`. -/
theorem card_iterSet_eq_sum_addedSet (hβ : 0 < β) (m : ℕ) :
    (iterSet G N Δ β m).card = ∑ i ∈ Finset.Icc 1 m, (addedSet G N Δ β i).card := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iterSet_succ, Finset.card_union_of_disjoint (addedSet_disjoint_iterSet hβ m).symm, ih]
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), Nat.add_comm]

/-- Closed neighborhood of `iterSet m` equals `⋃_{i=1}^m C_i`. -/
theorem closedNeighborhood_iterSet_eq_biUnion_newlyDominated (m : ℕ) :
    closedNeighborhood G (iterSet G N Δ β m) =
      (Finset.Icc 1 m).biUnion (newlyDominated G N Δ β) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [iterSet_succ, closedNeighborhood_union, hIcc, Finset.biUnion_insert, ← ih,
      newlyDominated_succ]
    ext v
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto

/-- The sets `C_i` (`newlyDominated`) are pairwise disjoint. -/
theorem pairwise_disjoint_newlyDominated :
    Pairwise fun i j ↦ Disjoint (newlyDominated G N Δ β i) (newlyDominated G N Δ β j) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  cases j with
  | zero => omega
  | succ j' =>
    cases i with
    | zero => simp
    | succ i' =>
      rw [Finset.disjoint_left]
      intro v hvi hvj
      have hv_prev : v ∈ closedNeighborhood G (iterSet G N Δ β j') := by
        rw [closedNeighborhood_iterSet_eq_biUnion_newlyDominated]
        exact Finset.mem_biUnion.mpr ⟨i' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hvi⟩
      rw [newlyDominated_succ] at hvj
      exact (Finset.mem_sdiff.mp hvj).2 hv_prev

/-- Correctness (Section 2.2): after `ℓ = ⌈log_β(Δ + 1)⌉` iterations, `iterSet` dominates `G`. -/
theorem iterSet_isDominatingSet (hΔ : 1 ≤ Δ) (hβ : 1 < β) :
    G.IsDominatingSet (iterSet G N Δ β (numIters Δ β) : Set V) := by
  rw [isDominatingSet_iff_closedNeighborhood_eq_univ, Finset.eq_univ_iff_forall]
  intro u
  have hℓ : 1 ≤ numIters Δ β := one_le_numIters hΔ hβ
  obtain ⟨k, hk⟩ : ∃ k, numIters Δ β = k + 1 := ⟨numIters Δ β - 1, by omega⟩
  rw [hk]
  by_cases hdom : u ∈ closedNeighborhood G (iterSet G N Δ β k)
  · exact closedNeighborhood_mono G (iterSet_mono (Nat.le_succ k)) hdom
  · have hdeg : 1 ≤ residualDeg G (iterSet G N Δ β k) u := by
      rw [residualDeg_eq]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_sdiff.mpr ⟨self_mem_closedNeighborFinset G u, hdom⟩⟩
    have hthr : ((Δ : ℝ) + 1) / β ^ (k + 1) ≤ (residualDeg G (iterSet G N Δ β k) u : ℝ) := by
      have hle1 : ((Δ : ℝ) + 1) / β ^ (k + 1) ≤ 1 := by
        rw [← hk]
        exact threshold_numIters_le_one hβ
      have h1le : (1 : ℝ) ≤ (residualDeg G (iterSet G N Δ β k) u : ℝ) := by exact_mod_cast hdeg
      linarith
    obtain ⟨w, hw⟩ := vote_isSome_of_candidate hdom ⟨u, self_mem_closedNeighborFinset G u, hthr⟩
    have hw_add : w ∈ addedSet G N Δ β (k + 1) := (mem_addedSet_succ G).mpr ⟨u, hw⟩
    exact mem_closedNeighborhood.mpr
      ⟨w, addedSet_subset_iterSet k hw_add,
        mem_closedNeighborFinset_comm.mp (vote_mem_closedNeighborFinset hw)⟩

omit [DecidableEq V] in
/-- Correctness of the distributed 1-bit protocol `mdsProtocol Δ β` (Section 2.2): after
`4 * ⌈log_β(Δ + 1)⌉` rounds, its output is a dominating set of `G`. -/
theorem mdsOutput_isDominatingSet (hΔ : 1 ≤ Δ) (hβ : 1 < β) :
    G.IsDominatingSet (mdsOutput G N Δ β : Set V) := by
  classical
  rw [mdsOutput_eq_iterSet]
  exact iterSet_isDominatingSet hΔ hβ

/-- The sets `C_1, …, C_ℓ` cover all vertices `V`. -/
theorem biUnion_newlyDominated_eq_univ (hΔ : 1 ≤ Δ) (hβ : 1 < β) :
    (Finset.Icc 1 (numIters Δ β)).biUnion (newlyDominated G N Δ β) = Finset.univ := by
  rw [← closedNeighborhood_iterSet_eq_biUnion_newlyDominated]
  exact isDominatingSet_iff_closedNeighborhood_eq_univ.mp (iterSet_isDominatingSet hΔ hβ)

/-- The partition pieces `D_i` of `D⋆` are pairwise disjoint. -/
theorem pairwise_disjoint_optPart (Dstar : Finset V) :
    Pairwise fun i j ↦ Disjoint (optPart G N Δ β Dstar i) (optPart G N Δ β Dstar j) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact ((mem_optPart G).mp hvj).2.2 i hlt ((mem_optPart G).mp hvi).2.1

/-- `D_1, …, D_ℓ` partition `D⋆`. -/
theorem biUnion_optPart_eq (hΔ : 1 ≤ Δ) (hβ : 1 < β) (Dstar : Finset V) :
    (Finset.Icc 1 (numIters Δ β)).biUnion (optPart G N Δ β Dstar) = Dstar := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_Icc, mem_optPart]
  constructor
  · rintro ⟨_, _, hvD, _, _⟩
    exact hvD
  · intro hvD
    have hcov : v ∈ (Finset.Icc 1 (numIters Δ β)).biUnion (newlyDominated G N Δ β) := by
      rw [biUnion_newlyDominated_eq_univ hΔ hβ]
      exact Finset.mem_univ v
    obtain ⟨k, hkIcc, hvk⟩ := Finset.mem_biUnion.mp hcov
    have hex : ∃ i, v ∈ closedNeighborhood G (newlyDominated G N Δ β i) :=
      ⟨k, subset_closedNeighborhood G _ hvk⟩
    let i := Nat.find hex
    have hi_spec : v ∈ closedNeighborhood G (newlyDominated G N Δ β i) := Nat.find_spec hex
    have hi_min : ∀ r < i, v ∉ closedNeighborhood G (newlyDominated G N Δ β r) :=
      fun r hr ↦ Nat.find_min hex hr
    have hi_le : i ≤ k := Nat.find_min' hex (subset_closedNeighborhood G _ hvk)
    have hi_ne0 : i ≠ 0 := by
      intro h0
      rw [h0, newlyDominated_zero, closedNeighborhood_empty] at hi_spec
      exact Finset.notMem_empty v hi_spec
    exact ⟨i, ⟨by omega, le_trans hi_le (Finset.mem_Icc.mp hkIcc).2⟩, hvD, hi_spec, hi_min⟩

/-- `D_i'` and `D_i''` are disjoint. -/
theorem optLocal_disjoint_optCross (Dstar : Finset V) (i : ℕ) :
    Disjoint (optLocal G N Δ β Dstar i) (optCross G N Δ β Dstar i) := by
  rw [optCross_eq_sdiff]
  exact disjoint_sdiff_self_right

/-- `D_i' ∪ D_i'' = D_i`. -/
theorem optLocal_union_optCross (Dstar : Finset V) (i : ℕ) :
    optLocal G N Δ β Dstar i ∪ optCross G N Δ β Dstar i = optPart G N Δ β Dstar i := by
  rw [optCross_eq_sdiff]
  exact Finset.union_sdiff_of_subset (optLocal_subset_optPart G N Δ β Dstar i)

/-- The sets `D_j'` are pairwise disjoint across `j`. -/
theorem pairwise_disjoint_optLocal (Dstar : Finset V) :
    Pairwise fun i j ↦ Disjoint (optLocal G N Δ β Dstar i) (optLocal G N Δ β Dstar j) := by
  intro i j hij
  exact (pairwise_disjoint_optPart Dstar hij).mono
    (optLocal_subset_optPart G N Δ β Dstar i) (optLocal_subset_optPart G N Δ β Dstar j)

/-- The sets `D_i''` are pairwise disjoint across `i`. -/
theorem pairwise_disjoint_optCross (Dstar : Finset V) :
    Pairwise fun i j ↦ Disjoint (optCross G N Δ β Dstar i) (optCross G N Δ β Dstar j) := by
  intro i j hij
  rw [optCross_eq_sdiff, optCross_eq_sdiff]
  exact (pairwise_disjoint_optPart Dstar hij).mono Finset.sdiff_subset Finset.sdiff_subset

/-- `D'` and `D''` are disjoint. -/
theorem optLocalUnion_disjoint_optCrossUnion (Dstar : Finset V) :
    Disjoint (optLocalUnion G N Δ β Dstar) (optCrossUnion G N Δ β Dstar) := by
  rw [optLocalUnion_eq, optCrossUnion_eq, Finset.disjoint_biUnion_left]
  intro i _
  rw [Finset.disjoint_biUnion_right]
  intro j _
  by_cases hij : i = j
  · subst hij
    exact optLocal_disjoint_optCross Dstar i
  · rw [optCross_eq_sdiff]
    exact (pairwise_disjoint_optPart Dstar hij).mono
      (optLocal_subset_optPart G N Δ β Dstar i) Finset.sdiff_subset

/-- `D' ∪ D'' = D⋆`. -/
theorem optLocalUnion_union_optCrossUnion (hΔ : 1 ≤ Δ) (hβ : 1 < β) (Dstar : Finset V) :
    optLocalUnion G N Δ β Dstar ∪ optCrossUnion G N Δ β Dstar = Dstar := by
  rw [optLocalUnion_eq, optCrossUnion_eq, ← Finset.biUnion_union]
  calc (Finset.Icc 1 (numIters Δ β)).biUnion
        (fun i ↦ optLocal G N Δ β Dstar i ∪ optCross G N Δ β Dstar i)
      = (Finset.Icc 1 (numIters Δ β)).biUnion (optPart G N Δ β Dstar) :=
        Finset.biUnion_congr rfl fun i _ ↦ optLocal_union_optCross Dstar i
    _ = Dstar := biUnion_optPart_eq hΔ hβ Dstar

/-- Cardinality of `D'` equals `∑_{j=1}^ℓ |D_j'|`. -/
theorem card_optLocalUnion (Dstar : Finset V) :
    (optLocalUnion G N Δ β Dstar).card =
      ∑ j ∈ Finset.Icc 1 (numIters Δ β), (optLocal G N Δ β Dstar j).card := by
  rw [optLocalUnion_eq]
  exact Finset.card_biUnion fun i _ j _ hij ↦ pairwise_disjoint_optLocal Dstar hij

/-- Cardinality of `D''` equals `∑_{i=1}^ℓ |D_i''|`. -/
theorem card_optCrossUnion (Dstar : Finset V) :
    (optCrossUnion G N Δ β Dstar).card =
      ∑ i ∈ Finset.Icc 1 (numIters Δ β), (optCross G N Δ β Dstar i).card := by
  rw [optCrossUnion_eq]
  exact Finset.card_biUnion fun i _ j _ hij ↦ pairwise_disjoint_optCross Dstar hij

/-- At the last index `i = ℓ`, `D_ℓ'' = ∅`. -/
theorem optCross_numIters_eq_empty (Dstar : Finset V) :
    optCross G N Δ β Dstar (numIters Δ β) = ∅ := by
  ext v
  simp only [mem_optCross, Finset.notMem_empty, iff_false]
  rintro ⟨_, j, hj1, hj2, _⟩
  omega

/-- Every `v ∈ D_j'` lies in `C_j` itself. -/
theorem optLocal_subset_newlyDominated (hΔ : 1 ≤ Δ) (hβ : 1 < β) (Dstar : Finset V)
    {j : ℕ} :
    optLocal G N Δ β Dstar j ⊆ newlyDominated G N Δ β j := by
  intro v hv
  obtain ⟨hpart, hnext⟩ := (mem_optLocal G).mp hv
  obtain ⟨_, _, hprev⟩ := (mem_optPart G).mp hpart
  have hcov : v ∈ (Finset.Icc 1 (numIters Δ β)).biUnion (newlyDominated G N Δ β) := by
    rw [biUnion_newlyDominated_eq_univ hΔ hβ]
    exact Finset.mem_univ v
  obtain ⟨k, hkIcc, hvk⟩ := Finset.mem_biUnion.mp hcov
  have hk_ne_lt : ¬ k < j := fun hlt ↦ hprev k hlt (subset_closedNeighborhood G _ hvk)
  have hk_ne_gt : ¬ j < k := fun hgt ↦
    hnext k hgt (Finset.mem_Icc.mp hkIcc).2 (subset_closedNeighborhood G _ hvk)
  have hkj : k = j := by omega
  rwa [← hkj]

end Partitions

end Papers.arxiv_2606_15411
