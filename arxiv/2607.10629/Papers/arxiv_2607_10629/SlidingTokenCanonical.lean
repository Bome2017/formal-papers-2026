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

public import Papers.arxiv_2607_10629.SlidingTokenPass

/-!
# Section 4 (Part 4): Forced Exposure, Forced Transfer, Theorem 5 (`thm:can`), and Theorem 3

This module completes the core correctness proof of Section 4 of `arXiv:2607.10629v2` in Lean
with standard Lean axioms (computable BFS/decision live in `SlidingTokenAlgorithm.lean`):

1. **Prefix Trajectory of `iterTransferAToBST` and Exposure-to-Pass Bounds**:
   - `halfPassAToBLoop_split`, `tokenAt_iterTransferAToBST_props`
   - `tokenAt_self_mem_reachableDestST_iterTransferAToBST`,
     `leA_passST_of_mem_reachableDestST_iterTransferAToBST`
   - `not_mem_setB_of_mem_reachableDestST_halfPassAToB`,
     `weightRank_le_passST_of_mem_reachableDestST_leftNormaliseST_countA`
2. **Fixed-Reference Invariant and Non-Improving Reconfiguration Paths**:
   - `FixedRefInvariant`, `NonImprovingReachable`, `fixedRefInvariant_step`,
     `fixedRefInvariant_of_nonImprovingReachable`
   - `reachableDestST_subset_iterTransferAToBST_of_fixedRefInvariant`,
     `reachableDestST_subset_leftNormaliseST_of_fixedRefInvariant`
3. **Lemma 11 (`lem:forced-exposure`), Claim 1 (`claim:exp-A`), and Forced Transfer**:
   - `forced_exposure_chainA_of_nonImprovingReachable`,
     `forced_exposure_chainB_of_nonImprovingReachable`
   - `forced_transfer_of_nonImprovingReachable`,
     `weightRank_le_passST_of_nonImprovingReachable_step`
4. **Theorem 5 (`thm:can`) and Polynomial Pass Bound $O(kn)$**:
   - `nonImprovingReachable_of_slidingTokenReachable_of_passST_eq`, `eq_canonicalST_of_passST_eq`
   - `rankPotential_le_card_mul`, `canonicalAlgLoopST`, `canonicalAlgST`
   - `canonicalAlgST_eq_canonicalST` (**Theorem 5 `thm:can`**),
     `slidingTokenReachable_iff_canonicalAlgST_eq`
5. **Theorem 3 (`thm:st`) and Figure 1 Sliding Token Benchmark**:
   - `decideSlidingToken`, `decideSlidingToken_eq_true_iff`,
     `exists_decideSlidingToken_of_isDilworth2Graph`
   - `exists_decideSlidingToken_of_isThresholdSignedGraph` (**Theorem 3 `thm:st`**)
   - `slidingTokenReachable_figIntroGraph_pair`

## Source correspondence

- `st.tex:106-116` — Lemma 11 and Claim 1.
- `st.tex:118-126` — Theorem 5 (`\label{thm:can}`, `canonicalAlgST_eq_canonicalST`, and Case 2
  `forced_transfer_of_nonImprovingReachable`).
- `st.tex:130-134`, `intro.tex:81-84` — $O(kn)$ pass bound and Theorem 3 (`\label{thm:st}`,
  `exists_decideSlidingToken_of_isThresholdSignedGraph`).
-/

@[expose] public section

namespace Papers.arxiv_2607_10629

open SimpleGraph

variable {V : Type*}

namespace Dilworth2Decomposition

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  (D : Dilworth2Decomposition G)

/-!
## 1. Prefix Trajectory of `iterTransferAToBST` and Exposure-to-Pass Bounds
-/

/-- Along the $A \to B$ half-pass from a left-normalised configuration $S$, for any
$q \le \nabla_S(A) - \nabla_{\mathrm{halfPassAToBLoop}}(A)$, the $q$-th prefix configuration
$S_q = \mathrm{iterTransferAToBST}\, q\, S$ has $\nabla_{S_q}(A) = \nabla_S(A) - q$, is
left-normalised, and continues to `halfPassAToBLoop`. -/
theorem halfPassAToBLoop_split (fuel : ℕ) {S : Finset V} (hS : G.IsIndepSet (S : Set V))
    (hnorm : D.leftNormaliseST S = S) {q : ℕ}
    (hq : q ≤ D.countA S - D.countA (D.halfPassAToBLoop fuel S)) :
    let S_q := D.iterTransferAToBST q S
    G.IsIndepSet (S_q : Set V) ∧ S_q.card = S.card ∧
      D.leftNormaliseST S_q = S_q ∧
      D.countA S_q = D.countA S - q ∧
      D.halfPassAToBLoop fuel S = D.halfPassAToBLoop (fuel - q) S_q ∧
      (q < D.countA S - D.countA (D.halfPassAToBLoop fuel S) → D.CanTransferAToBST S_q) := by
  induction q generalizing fuel S with
  | zero =>
    refine ⟨hS, rfl, hnorm, Nat.sub_zero _, rfl, ?_⟩
    intro hlt
    cases fuel with
    | zero =>
      rw [halfPassAToBLoop_zero] at hlt
      omega
    | succ fuel =>
      by_contra hncan
      change ¬ D.CanTransferAToBST S at hncan
      rw [halfPassAToBLoop_succ] at hlt
      simp only [hncan, ↓reduceIte] at hlt
      omega
  | succ q ih =>
    cases fuel with
    | zero =>
      rw [halfPassAToBLoop_zero] at hq
      omega
    | succ fuel =>
      have hcan : D.CanTransferAToBST S := by
        by_contra hncan
        rw [halfPassAToBLoop_succ] at hq
        simp only [hncan, ↓reduceIte] at hq
        omega
      have hloop_eq : D.halfPassAToBLoop (fuel + 1) S =
          D.halfPassAToBLoop fuel (D.transferAToBST S) := by
        rw [halfPassAToBLoop_succ]; simp only [hcan, ↓reduceIte]
      have hcount_S' : D.countA (D.transferAToBST S) = D.countA S - 1 :=
        D.countA_transferAToBST_of_can hS hcan
      have hle_mid := D.countA_halfPassAToBLoop_le fuel (D.isIndepSet_transferAToBST hS)
      have hq' : q ≤ D.countA (D.transferAToBST S) -
          D.countA (D.halfPassAToBLoop fuel (D.transferAToBST S)) := by
        rw [hloop_eq] at hq
        rw [hcount_S']
        omega
      have hih := ih fuel (D.isIndepSet_transferAToBST hS)
        (D.leftNormaliseST_transferAToBST hcan) hq'
      refine ⟨hih.1, ?_, hih.2.2.1, ?_, ?_, ?_⟩
      · rw [iterTransferAToBST_succ, hih.2.1, D.card_transferAToBST S hS]
      · rw [iterTransferAToBST_succ, hih.2.2.2.1, hcount_S']
        omega
      · rw [iterTransferAToBST_succ, hloop_eq, Nat.succ_sub_succ]
        exact hih.2.2.2.2.1
      · intro hlt
        rw [hloop_eq] at hlt
        refine hih.2.2.2.2.2 ?_
        rw [hcount_S']
        omega

/-- Token position invariance along `iterTransferAToBST q S`:
- Tokens $i > \nabla_S(A) - 1$ (already in chain $B$) never move.
- Tokens $i < \nabla_S(A) - q - 1$ (not yet adjacent to the transfer boundary) never move.
- Tokens $i$ with $\nabla_S(A) - q \le i < \nabla_S(A)$ (already transferred to $B$ at step
  $q_i = \nabla_S(A) - 1 - i < q$) remain fixed after step $q_i + 1$, at the leftmost vertex in
  $B$ of $M_{S_{q_i}}(D.\mathrm{tokenAt}\, S_{q_i}\, i)$. -/
theorem tokenAt_iterTransferAToBST_props (fuel : ℕ) {S : Finset V}
    (hS : G.IsIndepSet (S : Set V)) (hnorm : D.leftNormaliseST S = S) {q : ℕ}
    (hq : q ≤ D.countA S - D.countA (D.halfPassAToBLoop fuel S)) :
    let S_q := D.iterTransferAToBST q S
    (∀ i (hi : i < S.card) (hiq : i < S_q.card),
      D.countA S ≤ i → D.tokenAt S_q i hiq = D.tokenAt S i hi) ∧
    (∀ i (hi : i < S.card) (hiq : i < S_q.card),
      i + 1 < D.countA S - q → D.tokenAt S_q i hiq = D.tokenAt S i hi) ∧
    (∀ i (_hi : i < S.card) (hiq : i < S_q.card)
        (hi_qi : i < (D.iterTransferAToBST (D.countA S - 1 - i) S).card),
      D.countA S - q ≤ i → i < D.countA S →
      ∀ w ∈ reachableDestST G (D.iterTransferAToBST (D.countA S - 1 - i) S)
          (D.tokenAt (D.iterTransferAToBST (D.countA S - 1 - i) S) i hi_qi),
        w ∈ D.setB → D.leB (D.tokenAt S_q i hiq) w) := by
  induction q with
  | zero =>
    refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, ?_⟩
    intro i _ _ _ h1 h2
    omega
  | succ q ih =>
    have hq_le : q ≤ D.countA S - D.countA (D.halfPassAToBLoop fuel S) :=
      le_of_lt (Nat.lt_of_succ_le hq)
    have hq_lt : q < D.countA S - D.countA (D.halfPassAToBLoop fuel S) :=
      Nat.lt_of_succ_le hq
    have hih := ih hq_le
    have hsplit := D.halfPassAToBLoop_split fuel hS hnorm hq_le
    set S_q := D.iterTransferAToBST q S
    have hSq_ind : G.IsIndepSet (S_q : Set V) := hsplit.1
    have hSq_card : S_q.card = S.card := hsplit.2.1
    have hSq_countA : D.countA S_q = D.countA S - q := hsplit.2.2.2.1
    have hSq_can : D.CanTransferAToBST S_q := hsplit.2.2.2.2.2 hq_lt
    have hstep := D.transferAToBST_props hSq_ind hSq_can
    have hnext_eq : D.iterTransferAToBST (q + 1) S = D.transferAToBST S_q :=
      D.iterTransferAToBST_succ' q S
    set m := D.countA S_q - 1
    have hm_eq : m = D.countA S - 1 - q := by omega
    refine ⟨?_, ?_, ?_⟩
    · intro i hi hiq1 hge
      have hiq : i < S_q.card := by rw [hSq_card]; exact hi
      have h1 : D.tokenAt (D.iterTransferAToBST (q + 1) S) i hiq1 =
          D.tokenAt (D.transferAToBST S_q) i
            (by rw [D.card_transferAToBST S_q hSq_ind]; exact hiq) :=
        D.tokenAt_congr hnext_eq rfl _ _
      rw [h1, hstep.2.1 i hiq _ (by omega) (by omega)]
      exact hih.1 i hi hiq hge
    · intro i hi hiq1 hlt
      have hiq : i < S_q.card := by rw [hSq_card]; exact hi
      have h1 : D.tokenAt (D.iterTransferAToBST (q + 1) S) i hiq1 =
          D.tokenAt (D.transferAToBST S_q) i
            (by rw [D.card_transferAToBST S_q hSq_ind]; exact hiq) :=
        D.tokenAt_congr hnext_eq rfl _ _
      rw [h1, hstep.2.1 i hiq _ (by omega) (by omega)]
      exact hih.2.1 i hi hiq (by omega)
    · intro i hi hiq1 hi_qi hge hlt w hw hwB
      have hiq : i < S_q.card := by rw [hSq_card]; exact hi
      have h1 : D.tokenAt (D.iterTransferAToBST (q + 1) S) i hiq1 =
          D.tokenAt (D.transferAToBST S_q) i
            (by rw [D.card_transferAToBST S_q hSq_ind]; exact hiq) :=
        D.tokenAt_congr hnext_eq rfl _ _
      by_cases him : i = m
      · have hqi_eq : D.countA S - 1 - i = q := by omega
        have hSqi_eq : D.iterTransferAToBST (D.countA S - 1 - i) S = S_q := by
          dsimp only [S_q]; rw [hqi_eq]
        have hm_Sq : m < S_q.card := by rw [← him]; exact hiq
        have hm_Sq' : m < (D.transferAToBST S_q).card := by
          rw [D.card_transferAToBST S_q hSq_ind]; exact hm_Sq
        have htok_qi : D.tokenAt (D.iterTransferAToBST (D.countA S - 1 - i) S) i hi_qi =
            D.tokenAt S_q m hm_Sq :=
          D.tokenAt_congr hSqi_eq him _ _
        rw [htok_qi, hSqi_eq] at hw
        have htok_next : D.tokenAt (D.iterTransferAToBST (q + 1) S) i hiq1 =
            D.tokenAt (D.transferAToBST S_q) m hm_Sq' :=
          D.tokenAt_congr hnext_eq him _ _
        rw [htok_next]
        exact (hstep.1 hm_Sq hm_Sq').2.2.2.2 w hw hwB
      · have hge' : D.countA S - q ≤ i := by omega
        have htok_eq : D.tokenAt (D.iterTransferAToBST (q + 1) S) i hiq1 =
            D.tokenAt S_q i hiq := by
          rw [h1]
          exact hstep.2.1 i hiq _ (by omega) him
        rw [htok_eq]
        exact hih.2.2 i hi hiq hi_qi hge' hlt w hw hwB

/-- For every active-$A$ token index $i < \nabla_I(A)$ with
$\nabla_{\mathrm{halfPassAToB}\, I}(A) \le i + 1$, its initial position `D.tokenAt I i hi` in $I$
belongs to the reference reachable set $M_{G_i}(D.\mathrm{tokenAt}\, G_i\, i)$ at step
$q = \nabla_I(A) - 1 - i$, where $G_i = \mathrm{iterTransferAToBST}\, q\,
(D.\mathrm{leftNormaliseST}\, I)$. -/
theorem tokenAt_self_mem_reachableDestST_iterTransferAToBST {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {i : ℕ} (hi : i < I.card)
    (hi_low : D.countA (D.halfPassAToB I) ≤ i + 1) (hi_lt : i < D.countA I)
    (hiG : i < (D.iterTransferAToBST (D.countA I - 1 - i) (D.leftNormaliseST I)).card) :
    D.tokenAt I i hi ∈
      reachableDestST G (D.iterTransferAToBST (D.countA I - 1 - i) (D.leftNormaliseST I))
        (D.tokenAt (D.iterTransferAToBST (D.countA I - 1 - i) (D.leftNormaliseST I)) i hiG) := by
  set S₀ := D.leftNormaliseST I
  have hS₀ : G.IsIndepSet (S₀ : Set V) := D.isIndepSet_leftNormaliseST hI
  have hnorm₀ : D.leftNormaliseST S₀ = S₀ := D.leftNormaliseST_idem I
  set q := D.countA I - 1 - i
  have hq_le : q ≤ D.countA S₀ - D.countA (D.halfPassAToBLoop I.card S₀) := by
    rw [D.countA_leftNormaliseST]
    change D.countA I - 1 - i ≤ D.countA I - D.countA (D.halfPassAToB I)
    omega
  cases hq_eq : q with
  | zero =>
    have hi_eq : i = D.countA I - 1 := by omega
    have hA : 0 < D.countA I := by omega
    have hnormA := D.tokenAt_leftNormaliseST_chainA hI hA
    have hm_I : D.countA I - 1 < I.card := by omega
    have hm_S₀ : D.countA I - 1 < S₀.card := by rw [D.card_leftNormaliseST]; exact hm_I
    have hG_eq : D.iterTransferAToBST (D.countA I - 1 - i) S₀ = S₀ := by
      change D.iterTransferAToBST q S₀ = S₀
      rw [hq_eq]; rfl
    have htokG : D.tokenAt (D.iterTransferAToBST (D.countA I - 1 - i) S₀) i hiG =
        D.tokenAt S₀ (D.countA I - 1) hm_S₀ :=
      D.tokenAt_congr hG_eq hi_eq _ _
    have htokI : D.tokenAt I i hi = D.tokenAt I (D.countA I - 1) hm_I :=
      D.tokenAt_congr rfl hi_eq _ _
    rw [htokG, hG_eq, htokI]
    exact hnormA.2.1
  | succ q' =>
    have hq'_lt : q' < D.countA S₀ - D.countA (D.halfPassAToBLoop I.card S₀) := by
      omega
    have hq'_le : q' ≤ D.countA S₀ - D.countA (D.halfPassAToBLoop I.card S₀) :=
      le_of_lt hq'_lt
    have hsplit := D.halfPassAToBLoop_split I.card hS₀ hnorm₀ hq'_le
    have hprops := D.tokenAt_iterTransferAToBST_props I.card hS₀ hnorm₀ hq'_le
    set S_q' := D.iterTransferAToBST q' S₀
    have hSq'_ind : G.IsIndepSet (S_q' : Set V) := hsplit.1
    have hSq'_card : S_q'.card = I.card := hsplit.2.1.trans (D.card_leftNormaliseST I)
    have hSq'_countA : D.countA S_q' = D.countA I - q' := by
      rw [hsplit.2.2.2.1, D.countA_leftNormaliseST]
    have hSq'_can : D.CanTransferAToBST S_q' := hsplit.2.2.2.2.2 hq'_lt
    have hi_S₀ : i < S₀.card := by rw [D.card_leftNormaliseST]; exact hi
    have hi_Sq' : i < S_q'.card := by rw [hSq'_card]; exact hi
    have hi_lt_S₀_q' : i + 1 < D.countA S₀ - q' := by
      rw [D.countA_leftNormaliseST]; omega
    have htok_Sq' : D.tokenAt S_q' i hi_Sq' = D.tokenAt I i hi := by
      rw [hprops.2.1 i hi_S₀ hi_Sq' hi_lt_S₀_q']
      exact D.tokenAt_leftNormaliseST_ne I hi (Or.inl (by omega)) (by omega)
    set S_slide := D.transferSlideAToBST S_q'
    have hslide := D.transferSlideAToBST_props hSq'_ind hSq'_can
    have hi_slide : i < S_slide.card := by rw [hslide.2.2.1]; exact hi_Sq'
    have hi_ne_m' : i ≠ D.countA S_q' - 1 := by omega
    have htok_slide : D.tokenAt S_slide i hi_slide = D.tokenAt I i hi := by
      rw [hslide.2.2.2.2.2 i hi_Sq' hi_slide hi_ne_m', htok_Sq']
    have hA_slide : 0 < D.countA S_slide := by
      rw [hslide.2.2.2.1]; omega
    have hnormA_slide := D.tokenAt_leftNormaliseST_chainA hslide.1 hA_slide
    have hi_eq_slide : i = D.countA S_slide - 1 := by
      rw [hslide.2.2.2.1]; omega
    have hG_eq : D.iterTransferAToBST (D.countA I - 1 - i) S₀ = D.leftNormaliseST S_slide := by
      change D.iterTransferAToBST q S₀ = D.leftNormaliseST S_slide
      rw [hq_eq, D.iterTransferAToBST_succ' q' S₀]
      exact D.transferAToBST_of_can hSq'_can
    have hm_slide : D.countA S_slide - 1 < S_slide.card := by
      rw [← hi_eq_slide]; exact hi_slide
    have hm_norm : D.countA S_slide - 1 < (D.leftNormaliseST S_slide).card := by
      rw [D.card_leftNormaliseST]; exact hm_slide
    have htokG : D.tokenAt (D.iterTransferAToBST (D.countA I - 1 - i) S₀) i hiG =
        D.tokenAt (D.leftNormaliseST S_slide) (D.countA S_slide - 1) hm_norm :=
      D.tokenAt_congr hG_eq hi_eq_slide _ _
    have htok_slide' : D.tokenAt S_slide (D.countA S_slide - 1) hm_slide = D.tokenAt I i hi := by
      rw [← D.tokenAt_congr rfl hi_eq_slide hi_slide hm_slide, htok_slide]
    rw [htokG, hG_eq, ← htok_slide']
    exact hnormA_slide.2.1

/-- **Exposure-to-Pass Bound for Chain-$A$ Reference Configurations**:
For any $q \le \nabla_I(A) - \nabla_{\mathrm{halfPassAToB}\, I}(A)$ with
$m = \nabla_I(A) - 1 - q$ (so $\nabla_{\mathrm{halfPassAToB}\, I}(A) \le m + 1 \le \nabla_I(A)$)
and $S_q = \mathrm{iterTransferAToBST}\, q\, (D.\mathrm{leftNormaliseST}\, I)$, every reachable
destination $w \in M_{S_q}(D.\mathrm{tokenAt}\, S_q\, m) \cap A$ satisfies
$D.\mathrm{tokenAt}\, (D.\mathrm{passST}\, I)\, m \preceq_A w$. -/
theorem leA_passST_of_mem_reachableDestST_iterTransferAToBST {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) {q : ℕ}
    (hq : q ≤ D.countA I - D.countA (D.halfPassAToB I))
    (hq_lt : q < D.countA I)
    (hm_q : D.countA I - 1 - q < (D.iterTransferAToBST q (D.leftNormaliseST I)).card)
    (hm_pass : D.countA I - 1 - q < (D.passST I).card) :
    ∀ w ∈ reachableDestST G (D.iterTransferAToBST q (D.leftNormaliseST I))
        (D.tokenAt (D.iterTransferAToBST q (D.leftNormaliseST I)) (D.countA I - 1 - q) hm_q),
      w ∈ D.setA →
      D.tokenAt (D.passST I) (D.countA I - 1 - q) hm_pass ∈ D.setA ∧
        D.leA (D.tokenAt (D.passST I) (D.countA I - 1 - q) hm_pass) w ∧
        D.weightRank w ≤ D.weightRank (D.tokenAt (D.passST I) (D.countA I - 1 - q) hm_pass) := by
  set m := D.countA I - 1 - q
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
  have hm_lt : m < D.countA I := by dsimp only [m]; omega
  have hm : m < I.card := lt_of_lt_of_le hm_lt (D.countA_le_card I)
  have hm_S₀ : D.countA S₀ - 1 - q < S₀.card := by
    rw [D.countA_leftNormaliseST, D.card_leftNormaliseST]; exact hm
  have hm_T : D.countA S₀ - 1 - q < T.card := by
    rw [D.countA_leftNormaliseST, hT_card]; exact hm
  have hm_Sq₀ : D.countA S₀ - 1 - q < (D.iterTransferAToBST q S₀).card := by
    rw [D.countA_leftNormaliseST]; exact hm_q
  have hq_d : q ≤ d := by dsimp only [d]; rwa [D.countA_leftNormaliseST]
  have hq_lt' : q < D.countA S₀ := by rwa [D.countA_leftNormaliseST]
  have hstack_q := hstack.2.2.2.2.2.2.1 q hq_d hm_S₀ hm_T hm_Sq₀ hq_lt'
  have hm_T' : m < T.card := by rw [hT_card]; exact hm
  have hm_lt_T : m < D.countA T := by rwa [hT_countA]
  have htok_pass : D.tokenAt (D.passST I) m hm_pass =
      D.tokenAt T (D.countA S₀ - 1 - q) hm_T := by
    have h1 : D.tokenAt (D.passST I) m hm_pass =
        D.tokenAt (D.halfPassBToALoop (I.card - d) T) m
          (by rw [D.card_halfPassBToALoop _ hT_ind]; exact hm_T') :=
      D.tokenAt_congr hpass_eq rfl _ _
    rw [h1, D.tokenAt_halfPassBToALoop_of_lt_countA (I.card - d) hT_ind hm_lt_T hm_T' _]
    exact D.tokenAt_congr rfl (by dsimp only [m]; rw [D.countA_leftNormaliseST]) _ _
  have hvA : D.tokenAt (D.passST I) m hm_pass ∈ D.setA := by
    rw [D.tokenAt_mem_setA_iff hm_pass]
    exact lt_of_lt_of_le hm_lt (D.countA_le_countA_passST hI)
  intro w hw hwA
  have htok_Sq : D.tokenAt (D.iterTransferAToBST q S₀) m hm_q =
      D.tokenAt (D.iterTransferAToBST q S₀) (D.countA S₀ - 1 - q) hm_Sq₀ :=
    D.tokenAt_congr rfl (by dsimp only [m]; rw [D.countA_leftNormaliseST]) _ _
  rw [htok_Sq] at hw
  have hle : D.leA (D.tokenAt (D.passST I) m hm_pass) w := by
    rw [htok_pass]
    exact hstack_q w hw hwA
  refine ⟨hvA, hle, D.weightRank_le_iff_cases.mpr ⟨fun _ ↦ ⟨hvA, hle⟩, fun hwB ↦ ?_⟩⟩
  exact absurd hwB (D.not_mem_setB_of_mem_setA hwA)

/-- At the termination of the $A \to B$ half-pass `D.halfPassAToB I`, if
$\nabla_{\mathrm{halfPassAToB}\, I}(A) > 0$, the rightmost token of $A$ (at index
$m = \nabla_{\mathrm{halfPassAToB}\, I}(A) - 1$) cannot reach any vertex in $B$. -/
theorem not_mem_setB_of_mem_reachableDestST_halfPassAToB {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hA : 0 < D.countA (D.halfPassAToB I))
    (hm : D.countA (D.halfPassAToB I) - 1 < (D.halfPassAToB I).card) :
    ∀ w ∈ reachableDestST G (D.halfPassAToB I)
        (D.tokenAt (D.halfPassAToB I) (D.countA (D.halfPassAToB I) - 1) hm),
      w ∉ D.setB := by
  intro w hw hwB
  apply D.not_canTransferAToBST_halfPassAToB hI
  exact ⟨hA, ⟨w, Finset.mem_inter.mpr ⟨hw, hwB⟩⟩⟩

/-- **Exposure-to-Pass Bound for the Initial Rightmost Token of Chain $B$**:
When $\nabla_I(A) < |I|$ and $S_0 = D.\mathrm{leftNormaliseST}\, I$, every reachable destination
$w \in M_{S_0}(D.\mathrm{tokenAt}\, S_0\, (\nabla_I(A)))$ (whether in $A$ or in $B$) satisfies
$\mathrm{weightRank}(w) \le \mathrm{weightRank}(D.\mathrm{tokenAt}\, (D.\mathrm{passST}\, I)\,
(\nabla_I(A)))$, and if $w \in A$ then $D.\mathrm{tokenAt}\, (D.\mathrm{passST}\, I)\,
(\nabla_I(A)) \in A$ with $D.\mathrm{leA}\,(D.\mathrm{tokenAt}\, (D.\mathrm{passST}\, I)\,
(\nabla_I(A)))\, w$. -/
theorem weightRank_le_passST_of_mem_reachableDestST_leftNormaliseST_countA {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) (hB : D.countA I < I.card)
    (hcA₀ : D.countA I < (D.leftNormaliseST I).card)
    (hcA_pass : D.countA I < (D.passST I).card) :
    ∀ w ∈ reachableDestST G (D.leftNormaliseST I)
        (D.tokenAt (D.leftNormaliseST I) (D.countA I) hcA₀),
      D.weightRank w ≤ D.weightRank (D.tokenAt (D.passST I) (D.countA I) hcA_pass) ∧
        (w ∈ D.setA →
          D.tokenAt (D.passST I) (D.countA I) hcA_pass ∈ D.setA ∧
            D.leA (D.tokenAt (D.passST I) (D.countA I) hcA_pass) w) := by
  set cA := D.countA I
  set S₀ := D.leftNormaliseST I
  have hS₀ : G.IsIndepSet (S₀ : Set V) := D.isIndepSet_leftNormaliseST hI
  have hnorm₀ : D.leftNormaliseST S₀ = S₀ := D.leftNormaliseST_idem I
  have hstack := D.wellParenthesized_stack_return I.card hS₀ hnorm₀
  set S_mid := D.halfPassAToB I
  set d := D.countA S₀ - D.countA S_mid
  set T := D.iterTransferBToAST d S_mid
  have hT_ind : G.IsIndepSet (T : Set V) := hstack.1
  have hT_card : T.card = I.card := hstack.2.1.trans (D.card_leftNormaliseST I)
  have hT_countA : D.countA T = cA :=
    hstack.2.2.1.trans (D.countA_leftNormaliseST I)
  have hd_le : d ≤ I.card := by
    dsimp only [d]; rw [D.countA_leftNormaliseST]
    exact (Nat.sub_le _ _).trans (D.countA_le_card I)
  have hpass_eq : D.passST I = D.halfPassBToALoop (I.card - d) T :=
    hstack.2.2.2.2.1 I.card hd_le
  have hBS₀ : D.countA S₀ < S₀.card := by
    rw [D.countA_leftNormaliseST, D.card_leftNormaliseST]; exact hB
  have hBS₀_T : D.countA S₀ < T.card := by
    rw [D.countA_leftNormaliseST, hT_card]; exact hB
  have hstack_B := hstack.2.2.2.2.2.2.2.1 hBS₀ hBS₀_T
  have hcA_T : cA < T.card := by rw [hT_card]; exact hB
  have htok_S₀ : D.tokenAt S₀ (D.countA S₀) hBS₀ = D.tokenAt S₀ cA hcA₀ :=
    D.tokenAt_congr rfl (D.countA_leftNormaliseST I) _ _
  have htok_T : D.tokenAt T (D.countA S₀) hBS₀_T = D.tokenAt T cA hcA_T :=
    D.tokenAt_congr rfl (D.countA_leftNormaliseST I) _ _
  intro w hw
  have hw_T : w ∈ reachableDestST G T (D.tokenAt T cA hcA_T) := by
    rw [← htok_T]
    refine hstack_B.2.1 ?_
    rwa [htok_S₀]
  rcases D.mem_setA_or_mem_setB w with hwA | hwB
  · have hBT : D.countA T < T.card := by rw [hT_countA]; exact hcA_T
    have htok_T' : D.tokenAt T (D.countA T) hBT = D.tokenAt T cA hcA_T :=
      D.tokenAt_congr rfl hT_countA _ _
    have hcanB : D.CanTransferBToAST T :=
      ⟨hBT, ⟨w, Finset.mem_inter.mpr ⟨by rwa [htok_T'], hwA⟩⟩⟩
    have hfuel_pos : 0 < I.card - d := by
      have h1 : D.countA I < I.card := hB
      have h2 : d ≤ D.countA I := by
        dsimp only [d]; rw [D.countA_leftNormaliseST]; exact Nat.sub_le _ _
      omega
    rcases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hfuel_pos) with ⟨k, hk⟩
    have hpass_step : D.passST I = D.halfPassBToALoop k (D.transferBToAST T) := by
      rw [hpass_eq, hk, halfPassBToALoop_succ]
      simp only [hcanB, ↓reduceIte]
    have hstepB := D.transferBToAST_props hT_ind hcanB
    have hcA_T1 : cA < (D.transferBToAST T).card := by
      rw [D.card_transferBToAST T hT_ind]; exact hcA_T
    have hBT_T1 : D.countA T < (D.transferBToAST T).card := by
      rw [hT_countA]; exact hcA_T1
    have htok1 : D.tokenAt (D.transferBToAST T) cA hcA_T1 =
        D.tokenAt (D.transferBToAST T) (D.countA T) hBT_T1 :=
      D.tokenAt_congr rfl hT_countA.symm _ _
    have hleA_T1 : D.leA (D.tokenAt (D.transferBToAST T) cA hcA_T1) w := by
      rw [htok1]
      exact (hstepB.1 hBT hBT_T1).2.2.2.2 w (by rwa [htok_T']) hwA
    have huA_A : D.tokenAt (D.transferBToAST T) cA hcA_T1 ∈ D.setA := by
      rw [htok1]
      exact (hstepB.1 hBT hBT_T1).1
    have hlt_T1 : cA < D.countA (D.transferBToAST T) := by
      rw [D.countA_transferBToAST_of_can hT_ind hcanB, hT_countA]
      exact Nat.lt_succ_self cA
    have htok_pass : D.tokenAt (D.passST I) cA hcA_pass =
        D.tokenAt (D.transferBToAST T) cA hcA_T1 := by
      have h1 : D.tokenAt (D.passST I) cA hcA_pass =
          D.tokenAt (D.halfPassBToALoop k (D.transferBToAST T)) cA
            (by rw [D.card_halfPassBToALoop k
              (D.isIndepSet_transferBToAST hT_ind)]; exact hcA_T1) :=
        D.tokenAt_congr hpass_step rfl _ _
      rw [h1]
      exact D.tokenAt_halfPassBToALoop_of_lt_countA k
        (D.isIndepSet_transferBToAST hT_ind) hlt_T1 hcA_T1 _
    rw [htok_pass]
    refine ⟨D.weightRank_le_iff_cases.mpr ⟨fun _ ↦ ⟨huA_A, hleA_T1⟩, fun hwB ↦ ?_⟩,
      fun _ ↦ ⟨huA_A, hleA_T1⟩⟩
    exact absurd hwB (D.not_mem_setB_of_mem_setA hwA)
  · have hleB_T : D.leB (D.tokenAt T cA hcA_T) w := by
      rw [← htok_T] at hw_T ⊢
      exact hstack_B.2.2 w hw_T hwB
    have hT_B : D.tokenAt T cA hcA_T ∈ D.setB :=
      (D.tokenAt_mem_setB_iff hcA_T).mpr (le_of_eq hT_countA)
    have hrank1 : D.weightRank w ≤ D.weightRank (D.tokenAt T cA hcA_T) :=
      D.weightRank_le_iff_cases.mpr ⟨fun hwA ↦ absurd hwA (D.not_mem_setA_of_mem_setB hwB),
        fun _ ↦ Or.inr ⟨hT_B, hleB_T⟩⟩
    have hrank2 : D.weightRank (D.tokenAt T cA hcA_T) ≤
        D.weightRank (D.tokenAt (D.passST I) cA hcA_pass) := by
      have h1 : D.tokenAt (D.passST I) cA hcA_pass =
          D.tokenAt (D.halfPassBToALoop (I.card - d) T) cA
            (by rw [D.card_halfPassBToALoop _ hT_ind]; exact hcA_T) :=
        D.tokenAt_congr hpass_eq rfl _ _
      rw [h1]
      exact D.weightRank_le_tokenAt_halfPassBToALoop (I.card - d) hT_ind hcA_T _
    exact ⟨hrank1.trans hrank2, fun hwA ↦ absurd hwA (D.not_mem_setA_of_mem_setB hwB)⟩

/-!
## 2. Fixed-Reference Invariant and Non-Improving Reconfiguration Paths
-/

/-- If every token in $Y$ has `weightRank` at most its `weightRank` in $I_0$ (with
$|Y| = |I_0|$), then $\nabla_Y(A) \le \nabla_{I_0}(A)$. -/
theorem countA_le_of_forall_weightRank_le {I₀ Y : Finset V} (hcard : Y.card = I₀.card)
    (hrank : ∀ i (hiY : i < Y.card) (hi0 : i < I₀.card),
      D.weightRank (D.tokenAt Y i hiY) ≤ D.weightRank (D.tokenAt I₀ i hi0)) :
    D.countA Y ≤ D.countA I₀ := by
  by_contra hlt
  have hlt' : D.countA I₀ < D.countA Y := Nat.lt_of_not_ge hlt
  have hiY : D.countA I₀ < Y.card := lt_of_lt_of_le hlt' (D.countA_le_card Y)
  have hi0 : D.countA I₀ < I₀.card := by rwa [← hcard]
  have hY_A : D.tokenAt Y (D.countA I₀) hiY ∈ D.setA :=
    (D.tokenAt_mem_setA_iff hiY).mpr hlt'
  have h0_B : D.tokenAt I₀ (D.countA I₀) hi0 ∈ D.setB :=
    (D.tokenAt_mem_setB_iff hi0).mpr (le_refl _)
  have hle := hrank (D.countA I₀) hiY hi0
  rcases (D.weightRank_le_iff_cases.mp hle).1 hY_A with ⟨h0_A, _⟩
  exact D.not_mem_setA_of_mem_setB h0_B h0_A

/-- **Fixed-Reference Invariant (`FixedRefInvariant`)** for non-improving reconfiguration paths
starting from an independent set $I_0$:
1. $X$ is an independent set with $|X| = |I_0|$.
2. Every token $i < |I_0|$ in $X$ has `weightRank` at most its initial `weightRank` in $I_0$.
3. The chain-$A$ token count satisfies
   $\nabla_{\mathrm{halfPassAToB}\, I_0}(A) \le \nabla_X(A) \le \nabla_{I_0}(A)$.
4. Every active-$A$ token $i$ with $\nabla_{\mathrm{halfPassAToB}\, I_0}(A) \le i + 1$ and
   $i < \nabla_{I_0}(A)$ lies in the reference reachable set
   $M_{G_i}(D.\mathrm{tokenAt}\, G_i\, i)$ where
   $G_i = D.\mathrm{iterTransferAToBST}\, (\nabla_{I_0}(A) - 1 - i)\,
   (D.\mathrm{leftNormaliseST}\, I_0)$.
5. If $\nabla_{I_0}(A) < |I_0|$, the token at index $\nabla_{I_0}(A)$ in $X$ lies in the
   reference reachable set $M_{S_0}(D.\mathrm{tokenAt}\, S_0\, (\nabla_{I_0}(A)))$ where
   $S_0 = D.\mathrm{leftNormaliseST}\, I_0$. -/
def FixedRefInvariant (I₀ X : Finset V) : Prop :=
  G.IsIndepSet (X : Set V) ∧ X.card = I₀.card ∧
    (∀ i (hiX : i < X.card) (hi0 : i < I₀.card),
      D.weightRank (D.tokenAt X i hiX) ≤ D.weightRank (D.tokenAt I₀ i hi0)) ∧
    D.countA (D.halfPassAToB I₀) ≤ D.countA X ∧ D.countA X ≤ D.countA I₀ ∧
    (∀ i (hiX : i < X.card)
        (hiG : i < (D.iterTransferAToBST (D.countA I₀ - 1 - i) (D.leftNormaliseST I₀)).card),
      D.countA (D.halfPassAToB I₀) ≤ i + 1 → i < D.countA I₀ →
      D.tokenAt X i hiX ∈
        reachableDestST G (D.iterTransferAToBST (D.countA I₀ - 1 - i) (D.leftNormaliseST I₀))
          (D.tokenAt (D.iterTransferAToBST (D.countA I₀ - 1 - i) (D.leftNormaliseST I₀)) i hiG)) ∧
    (∀ (hiX : D.countA I₀ < X.card) (hiS0 : D.countA I₀ < (D.leftNormaliseST I₀).card),
      D.tokenAt X (D.countA I₀) hiX ∈
        reachableDestST G (D.leftNormaliseST I₀)
          (D.tokenAt (D.leftNormaliseST I₀) (D.countA I₀) hiS0))

/-- The initial configuration $I_0$ satisfies `D.FixedRefInvariant I₀ I₀`. -/
theorem fixedRefInvariant_refl {I₀ : Finset V} (hI₀ : G.IsIndepSet (I₀ : Set V)) :
    D.FixedRefInvariant I₀ I₀ := by
  refine ⟨hI₀, rfl, fun _ _ _ ↦ le_refl _, D.countA_halfPassAToB_le hI₀, le_refl _, ?_, ?_⟩
  · intro i hi0 hiG hlow hlt
    exact D.tokenAt_self_mem_reachableDestST_iterTransferAToBST hI₀ hi0 hlow hlt hiG
  · intro hi0 hiS0
    exact (D.tokenAt_leftNormaliseST_chainB hI₀ hi0).2.1

/-- **Reachable-Set Inclusion for Active-$A$ Boundary Tokens**:
If $X$ satisfies `D.FixedRefInvariant I₀ X` (with $I_0$ independent) and $m < \nabla_{I_0}(A)$ is
a boundary token index of $X$ ($m + 1 = \nabla_X(A)$ or $m = \nabla_X(A)$), then
$$M_X(D.\mathrm{tokenAt}\, X\, m) \subseteq M_{G_m}(D.\mathrm{tokenAt}\, G_m\, m)$$
where $G_m = D.\mathrm{iterTransferAToBST}\, (\nabla_{I_0}(A) - 1 - m)\,
(D.\mathrm{leftNormaliseST}\, I_0)$. -/
theorem reachableDestST_subset_iterTransferAToBST_of_fixedRefInvariant {I₀ X : Finset V}
    (hI₀ : G.IsIndepSet (I₀ : Set V)) (hinv : D.FixedRefInvariant I₀ X)
    {m : ℕ} (hmX : m < X.card) (hm_lt : m < D.countA I₀)
    (hm_bdry : m + 1 = D.countA X ∨ m = D.countA X)
    (hmG : m < (D.iterTransferAToBST (D.countA I₀ - 1 - m) (D.leftNormaliseST I₀)).card) :
    reachableDestST G X (D.tokenAt X m hmX) ⊆
      reachableDestST G (D.iterTransferAToBST (D.countA I₀ - 1 - m) (D.leftNormaliseST I₀))
        (D.tokenAt (D.iterTransferAToBST (D.countA I₀ - 1 - m) (D.leftNormaliseST I₀)) m hmG) := by
  rcases hinv with ⟨hX_ind, hX_card, hX_rank, hX_low, hX_high, hX_actA, hX_firstB⟩
  set S₀ := D.leftNormaliseST I₀
  have hS₀ : G.IsIndepSet (S₀ : Set V) := D.isIndepSet_leftNormaliseST hI₀
  have hnorm₀ : D.leftNormaliseST S₀ = S₀ := D.leftNormaliseST_idem I₀
  set q := D.countA I₀ - 1 - m
  have hm_low : D.countA (D.halfPassAToB I₀) ≤ m + 1 := by omega
  have hq_le : q ≤ D.countA S₀ - D.countA (D.halfPassAToBLoop I₀.card S₀) := by
    rw [D.countA_leftNormaliseST]
    change D.countA I₀ - 1 - m ≤ D.countA I₀ - D.countA (D.halfPassAToB I₀)
    omega
  have hsplit := D.halfPassAToBLoop_split I₀.card hS₀ hnorm₀ hq_le
  have hprops := D.tokenAt_iterTransferAToBST_props I₀.card hS₀ hnorm₀ hq_le
  set G_m := D.iterTransferAToBST q S₀
  have hGm_card : G_m.card = I₀.card := hsplit.2.1.trans (D.card_leftNormaliseST I₀)
  have hxm_in_Gm : D.tokenAt X m hmX ∈ reachableDestST G G_m (D.tokenAt G_m m hmG) :=
    hX_actA m hmX hmG hm_low hm_lt
  set G_m' := insert (D.tokenAt X m hmX) (G_m.erase (D.tokenAt G_m m hmG))
  have hGm'_eq : reachableDestST G G_m' (D.tokenAt X m hmX) =
      reachableDestST G G_m (D.tokenAt G_m m hmG) :=
    reachableDestST_insert_erase hxm_in_Gm
  rw [← hGm'_eq]
  refine reachableDestST_subset_of_forall_exists_dominates
    (isIndepSet_insert_erase_of_mem_reachableDestST hxm_in_Gm)
    (Finset.mem_insert_self _ _) ?_
  intro u hu
  have hu_er : u ∈ G_m.erase (D.tokenAt G_m m hmG) := by
    have hsub : G_m'.erase (D.tokenAt X m hmX) ⊆ G_m.erase (D.tokenAt G_m m hmG) :=
      Finset.erase_insert_subset _ _
    exact hsub hu
  rcases Finset.mem_erase.mp hu_er with ⟨hu_ne, hu_mem⟩
  rcases D.mem_iff_exists_tokenAt.mp hu_mem with ⟨j, hjG, rfl⟩
  have hjm : j ≠ m := by
    intro hjeq
    exact hu_ne (D.tokenAt_congr rfl hjeq hjG hmG)
  have hj0 : j < I₀.card := by rwa [← hGm_card]
  have hjX : j < X.card := by rwa [hX_card]
  have hjS₀ : j < S₀.card := by rw [D.card_leftNormaliseST]; exact hj0
  refine ⟨D.tokenAt X j hjX, Finset.mem_erase.mpr ⟨?_, D.tokenAt_mem hjX⟩, ?_⟩
  · intro htok_eq
    exact hjm ((D.tokenAt_inj hjX hmX).mp htok_eq)
  · rcases lt_trichotomy j m with hj_lt | hj_eq | hj_gt
    · have hj_lt_q : j + 1 < D.countA S₀ - q := by
        rw [D.countA_leftNormaliseST]; omega
      have htokG : D.tokenAt G_m j hjG = D.tokenAt I₀ j hj0 := by
        rw [hprops.2.1 j hjS₀ hjG hj_lt_q]
        exact D.tokenAt_leftNormaliseST_ne I₀ hj0 (Or.inl (by omega)) (by omega)
      have hj_lt_X : j < D.countA X := by omega
      have hX_A : D.tokenAt X j hjX ∈ D.setA := (D.tokenAt_mem_setA_iff hjX).mpr hj_lt_X
      have h0_A : D.tokenAt I₀ j hj0 ∈ D.setA :=
        (D.tokenAt_mem_setA_iff hj0).mpr (lt_trans hj_lt hm_lt)
      have hleA : D.leA (D.tokenAt I₀ j hj0) (D.tokenAt X j hjX) :=
        ((D.weightRank_le_iff_cases.mp (hX_rank j hjX hj0)).1 hX_A).2
      rw [htokG]
      exact D.dominates_of_leA h0_A hX_A hleA
    · exact absurd hj_eq hjm
    · have hj_ge_X : D.countA X ≤ j := by omega
      have hX_B : D.tokenAt X j hjX ∈ D.setB := (D.tokenAt_mem_setB_iff hjX).mpr hj_ge_X
      rcases lt_trichotomy j (D.countA I₀) with hj_lt_A | hj_eq_A | hj_gt_A
      · have hj_ge_q : D.countA S₀ - q ≤ j := by
          rw [D.countA_leftNormaliseST]; omega
        have hj_lt_S₀ : j < D.countA S₀ := by
          rw [D.countA_leftNormaliseST]; exact hj_lt_A
        have hj_qj : j < (D.iterTransferAToBST (D.countA I₀ - 1 - j) S₀).card := by
          rw [D.card_iterTransferAToBST _ hS₀]; exact hjS₀
        have hj_qj' : j < (D.iterTransferAToBST (D.countA S₀ - 1 - j) S₀).card := by
          rw [D.countA_leftNormaliseST]; exact hj_qj
        have hxj_mem := hX_actA j hjX hj_qj (by omega) hj_lt_A
        have htok_qj : D.tokenAt (D.iterTransferAToBST (D.countA S₀ - 1 - j) S₀) j hj_qj' =
            D.tokenAt (D.iterTransferAToBST (D.countA I₀ - 1 - j) S₀) j hj_qj :=
          D.tokenAt_congr (by rw [D.countA_leftNormaliseST]) rfl _ _
        have hxj_mem' : D.tokenAt X j hjX ∈
            reachableDestST G (D.iterTransferAToBST (D.countA S₀ - 1 - j) S₀)
              (D.tokenAt (D.iterTransferAToBST (D.countA S₀ - 1 - j) S₀) j hj_qj') := by
          rw [htok_qj, D.countA_leftNormaliseST]
          exact hxj_mem
        have hleB : D.leB (D.tokenAt G_m j hjG) (D.tokenAt X j hjX) :=
          hprops.2.2 j hjS₀ hjG hj_qj' hj_ge_q hj_lt_S₀ (D.tokenAt X j hjX) hxj_mem' hX_B
        have hG_B : D.tokenAt G_m j hjG ∈ D.setB := by
          rw [D.tokenAt_mem_setB_iff hjG, hsplit.2.2.2.1]
          exact hj_ge_q
        exact D.dominates_of_leB hG_B hX_B hleB
      · have htokG : D.tokenAt G_m j hjG = D.tokenAt S₀ (D.countA I₀)
            (by rw [← hj_eq_A]; exact hjS₀) := by
          rw [hprops.1 j hjS₀ hjG (by rw [D.countA_leftNormaliseST]; omega)]
          exact D.tokenAt_congr rfl hj_eq_A _ _
        have hcA_X : D.countA I₀ < X.card := by rw [← hj_eq_A]; exact hjX
        have hcA_S₀ : D.countA I₀ < S₀.card := by rw [← hj_eq_A]; exact hjS₀
        have hcA_0 : D.countA I₀ < I₀.card := by rw [← hj_eq_A]; exact hj0
        have hnormB := D.tokenAt_leftNormaliseST_chainB hI₀ hcA_0
        have hxj_mem : D.tokenAt X j hjX ∈
            reachableDestST G S₀ (D.tokenAt S₀ (D.countA I₀) hcA_S₀) := by
          rw [D.tokenAt_congr rfl hj_eq_A hjX hcA_X]
          exact hX_firstB hcA_X hcA_S₀
        have hleB : D.leB (D.tokenAt S₀ (D.countA I₀) hcA_S₀) (D.tokenAt X j hjX) :=
          hnormB.2.2.2 (D.tokenAt X j hjX) hxj_mem hX_B
        have hS₀_B : D.tokenAt S₀ (D.countA I₀) hcA_S₀ ∈ D.setB :=
          (D.tokenAt_mem_setB_iff hcA_S₀).mpr (by rw [D.countA_leftNormaliseST])
        rw [htokG]
        exact D.dominates_of_leB hS₀_B hX_B hleB
      · have htokG : D.tokenAt G_m j hjG = D.tokenAt I₀ j hj0 := by
          rw [hprops.1 j hjS₀ hjG (by rw [D.countA_leftNormaliseST]; omega)]
          exact D.tokenAt_leftNormaliseST_ne I₀ hj0 (Or.inl (by omega)) (by omega)
        have h0_B : D.tokenAt I₀ j hj0 ∈ D.setB :=
          (D.tokenAt_mem_setB_iff hj0).mpr (le_of_lt hj_gt_A)
        rcases (D.weightRank_le_iff_cases.mp (hX_rank j hjX hj0)).2 hX_B with h0_A | ⟨_, hleB⟩
        · exact absurd h0_A (D.not_mem_setA_of_mem_setB h0_B)
        · rw [htokG]
          exact D.dominates_of_leB h0_B hX_B hleB

/-- **Reachable-Set Inclusion for the Initial Rightmost-$B$ Token**:
If $X$ satisfies `D.FixedRefInvariant I₀ X` (with $I_0$ independent) and
$\nabla_X(A) = \nabla_{I_0}(A) < |X|$, then for $m = \nabla_{I_0}(A)$,
$$M_X(D.\mathrm{tokenAt}\, X\, m) \subseteq M_{S_0}(D.\mathrm{tokenAt}\, S_0\, m)$$
where $S_0 = D.\mathrm{leftNormaliseST}\, I_0$. -/
theorem reachableDestST_subset_leftNormaliseST_of_fixedRefInvariant {I₀ X : Finset V}
    (hI₀ : G.IsIndepSet (I₀ : Set V)) (hinv : D.FixedRefInvariant I₀ X)
    (hcount_eq : D.countA X = D.countA I₀)
    (hmX : D.countA I₀ < X.card) (hmS0 : D.countA I₀ < (D.leftNormaliseST I₀).card) :
    reachableDestST G X (D.tokenAt X (D.countA I₀) hmX) ⊆
      reachableDestST G (D.leftNormaliseST I₀)
        (D.tokenAt (D.leftNormaliseST I₀) (D.countA I₀) hmS0) := by
  rcases hinv with ⟨hX_ind, hX_card, hX_rank, _, _, _, hX_firstB⟩
  set S₀ := D.leftNormaliseST I₀
  set m := D.countA I₀
  have hxm_in_S₀ : D.tokenAt X m hmX ∈ reachableDestST G S₀ (D.tokenAt S₀ m hmS0) :=
    hX_firstB hmX hmS0
  set S₀' := insert (D.tokenAt X m hmX) (S₀.erase (D.tokenAt S₀ m hmS0))
  have hS₀'_eq : reachableDestST G S₀' (D.tokenAt X m hmX) =
      reachableDestST G S₀ (D.tokenAt S₀ m hmS0) :=
    reachableDestST_insert_erase hxm_in_S₀
  rw [← hS₀'_eq]
  refine reachableDestST_subset_of_forall_exists_dominates
    (isIndepSet_insert_erase_of_mem_reachableDestST hxm_in_S₀)
    (Finset.mem_insert_self _ _) ?_
  intro u hu
  have hu_er : u ∈ S₀.erase (D.tokenAt S₀ m hmS0) :=
    (Finset.erase_insert_subset _ _) hu
  rcases Finset.mem_erase.mp hu_er with ⟨hu_ne, hu_mem⟩
  rcases D.mem_iff_exists_tokenAt.mp hu_mem with ⟨j, hjS₀, rfl⟩
  have hjm : j ≠ m := by
    intro hjeq
    exact hu_ne (D.tokenAt_congr rfl hjeq hjS₀ hmS0)
  have hj0 : j < I₀.card := by rwa [D.card_leftNormaliseST] at hjS₀
  have hjX : j < X.card := by rwa [hX_card]
  refine ⟨D.tokenAt X j hjX, Finset.mem_erase.mpr ⟨?_, D.tokenAt_mem hjX⟩, ?_⟩
  · intro htok_eq
    exact hjm ((D.tokenAt_inj hjX hmX).mp htok_eq)
  · rcases lt_trichotomy j m with hj_lt | hj_eq | hj_gt
    · have hj_lt_X : j < D.countA X := by rwa [hcount_eq]
      have hX_A : D.tokenAt X j hjX ∈ D.setA := (D.tokenAt_mem_setA_iff hjX).mpr hj_lt_X
      have hS₀_A : D.tokenAt S₀ j hjS₀ ∈ D.setA :=
        (D.tokenAt_mem_setA_iff hjS₀).mpr (by rwa [D.countA_leftNormaliseST])
      have hleA_0_X : D.leA (D.tokenAt I₀ j hj0) (D.tokenAt X j hjX) :=
        ((D.weightRank_le_iff_cases.mp (hX_rank j hjX hj0)).1 hX_A).2
      have hleA_S₀_0 : D.leA (D.tokenAt S₀ j hjS₀) (D.tokenAt I₀ j hj0) := by
        by_cases hj1 : j + 1 = m
        · have hA : 0 < m := by omega
          have hnormA := D.tokenAt_leftNormaliseST_chainA hI₀ hA
          have htokS₀ : D.tokenAt S₀ j hjS₀ =
              D.tokenAt S₀ (m - 1) (by rw [← hj1]; exact hjS₀) :=
            D.tokenAt_congr rfl (by omega) _ _
          have htok0 : D.tokenAt I₀ j hj0 =
              D.tokenAt I₀ (m - 1) (by rw [← hj1]; exact hj0) :=
            D.tokenAt_congr rfl (by omega) _ _
          rw [htokS₀, htok0]
          exact hnormA.1
        · rw [D.tokenAt_leftNormaliseST_ne I₀ hj0 (Or.inl (by omega)) (by omega)]
          exact D.leA_refl _
      exact D.dominates_of_leA hS₀_A hX_A (D.leA_trans hleA_S₀_0 hleA_0_X)
    · exact absurd hj_eq hjm
    · have htokS₀ : D.tokenAt S₀ j hjS₀ = D.tokenAt I₀ j hj0 :=
        D.tokenAt_leftNormaliseST_ne I₀ hj0 (Or.inl (by omega)) (by omega)
      have hj_ge_X : D.countA X ≤ j := by rw [hcount_eq]; exact le_of_lt hj_gt
      have hX_B : D.tokenAt X j hjX ∈ D.setB := (D.tokenAt_mem_setB_iff hjX).mpr hj_ge_X
      have h0_B : D.tokenAt I₀ j hj0 ∈ D.setB :=
        (D.tokenAt_mem_setB_iff hj0).mpr (le_of_lt hj_gt)
      rcases (D.weightRank_le_iff_cases.mp (hX_rank j hjX hj0)).2 hX_B with h0_A | ⟨_, hleB⟩
      · exact absurd h0_A (D.not_mem_setA_of_mem_setB h0_B)
      · rw [htokS₀]
        exact D.dominates_of_leB h0_B hX_B hleB

/-- **Single-Step Preservation of `FixedRefInvariant`**:
If $X$ satisfies `D.FixedRefInvariant I₀ X` (with $I_0$ independent), $X \to Y$ is a valid
Sliding Token step (`SlidingTokenStep G X Y`), and $Y$ is non-improving relative to $I_0$, then
$Y$ also satisfies `D.FixedRefInvariant I₀ Y`. -/
theorem fixedRefInvariant_step {I₀ X Y : Finset V} (hI₀ : G.IsIndepSet (I₀ : Set V))
    (hinv : D.FixedRefInvariant I₀ X) (hstep : SlidingTokenStep G X Y)
    (hY_rank : ∀ i (hiY : i < Y.card) (hi0 : i < I₀.card),
      D.weightRank (D.tokenAt Y i hiY) ≤ D.weightRank (D.tokenAt I₀ i hi0)) :
    D.FixedRefInvariant I₀ Y := by
  have hY_ind : G.IsIndepSet (Y : Set V) := hstep.2.1
  have hY_card : Y.card = I₀.card := hstep.card_eq.symm.trans hinv.2.1
  have hY_high : D.countA Y ≤ D.countA I₀ :=
    D.countA_le_of_forall_weightRank_le hY_card hY_rank
  rcases hstep.2.2 with ⟨u, huX, v, hvX, hadj, hY_eq⟩
  have hvu : v ≠ u := fun h ↦ hvX (h ▸ huX)
  have hv_mem : v ∈ reachableDestST G X u := by
    refine mem_reachableDestST.mpr
      ⟨hinv.1, huX, Relation.ReflTransGen.single ⟨hadj, ?_, hY_eq ▸ hY_ind⟩⟩
    rw [Finset.insert_erase huX]; exact hinv.1
  rcases D.mem_iff_exists_tokenAt.mp huX with ⟨m, hmX, rfl⟩
  have hmY : m < Y.card := by rw [← hstep.card_eq]; exact hmX
  have htokY_m : D.tokenAt Y m hmY = v := by
    have hm_ins : m < (insert v (X.erase (D.tokenAt X m hmX))).card := by
      rw [← hY_eq]; exact hmY
    rw [D.tokenAt_congr hY_eq rfl hmY hm_ins]
    exact D.tokenAt_insert_erase_self hmX hv_mem hm_ins
  have htokY_ne : ∀ i (hiX : i < X.card) (hiY : i < Y.card),
      i ≠ m → D.tokenAt Y i hiY = D.tokenAt X i hiX := by
    intro i hiX hiY hne
    have hi_ins : i < (insert v (X.erase (D.tokenAt X m hmX))).card := by
      rw [← hY_eq]; exact hiY
    rw [D.tokenAt_congr hY_eq rfl hiY hi_ins]
    exact D.tokenAt_insert_erase_ne hmX hiX hne hv_mem hi_ins
  have hm_bdry : (m + 1 = D.countA X ∧ D.tokenAt X m hmX ∈ D.setA) ∨
      (m = D.countA X ∧ D.tokenAt X m hmX ∈ D.setB) := by
    rcases D.mem_setA_or_mem_setB (D.tokenAt X m hmX) with huA | huB
    · have hrightA := D.isRightmostA_of_mem_reachableDestST_ne huA hv_mem hvu
      have hm_lt_A : m < D.countA X := (D.tokenAt_mem_setA_iff hmX).mp huA
      have hA_pos : 0 < D.countA X := lt_of_le_of_lt (Nat.zero_le _) hm_lt_A
      have hright_idx := D.isRightmostA_tokenAt (I := X) hA_pos
      have htok_eq := D.isRightmostA_unique hrightA hright_idx
      have hm_eq := (D.tokenAt_inj hmX _).mp htok_eq
      exact Or.inl ⟨by omega, huA⟩
    · have hrightB := D.isRightmostB_of_mem_reachableDestST_ne huB hv_mem hvu
      have hm_ge_A : D.countA X ≤ m := (D.tokenAt_mem_setB_iff hmX).mp huB
      have hB_lt : D.countA X < X.card := lt_of_le_of_lt hm_ge_A hmX
      have hright_idx := D.isRightmostB_tokenAt hB_lt
      have htok_eq := D.isRightmostB_unique hrightB hright_idx
      have hm_eq := (D.tokenAt_inj hmX _).mp htok_eq
      exact Or.inr ⟨hm_eq, huB⟩
  have hinv_low : D.countA (D.halfPassAToB I₀) ≤ D.countA X := hinv.2.2.2.1
  have hinv_high : D.countA X ≤ D.countA I₀ := hinv.2.2.2.2.1
  have hm_or : m + 1 = D.countA X ∨ m = D.countA X :=
    hm_bdry.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1)
  have hv_er : v ∉ X.erase (D.tokenAt X m hmX) :=
    fun hmem ↦ hvX (Finset.mem_of_mem_erase hmem)
  refine ⟨hY_ind, hY_card, hY_rank, ?_, hY_high, ?_, ?_⟩
  · rcases hm_bdry with ⟨hm1, huA⟩ | ⟨hm0, huB⟩
    · rcases D.mem_setA_or_mem_setB v with hvA | hvB
      · have hcount_eq : D.countA Y = D.countA X := by
          rw [hY_eq, D.countA_insert_erase_of_mem_setA_of_mem_setA
            (D.tokenAt_mem hmX) huA hv_er hvA]
        omega
      · have hcount_eq : D.countA Y = D.countA X - 1 := by
          rw [hY_eq, D.countA_insert_erase_of_mem_setA_of_mem_setB
            (D.tokenAt_mem hmX) huA hvB]
        by_cases hgt : D.countA (D.halfPassAToB I₀) < D.countA X
        · omega
        · have hmid_eq : D.countA X = D.countA (D.halfPassAToB I₀) := by omega
          have hm_lt : m < D.countA I₀ := by omega
          have hmG : m < (D.iterTransferAToBST (D.countA I₀ - 1 - m)
              (D.leftNormaliseST I₀)).card := by
            rw [D.card_iterTransferAToBST _ (D.isIndepSet_leftNormaliseST hI₀),
              D.card_leftNormaliseST, ← hinv.2.1]
            exact hmX
          have hsub := D.reachableDestST_subset_iterTransferAToBST_of_fixedRefInvariant
            hI₀ hinv hmX hm_lt hm_or hmG
          have hv_in_Gm := hsub hv_mem
          set S₀ := D.leftNormaliseST I₀
          have hS₀ : G.IsIndepSet (S₀ : Set V) := D.isIndepSet_leftNormaliseST hI₀
          have hnorm₀ : D.leftNormaliseST S₀ = S₀ := D.leftNormaliseST_idem I₀
          have hq_eq : D.countA I₀ - 1 - m =
              D.countA S₀ - D.countA (D.halfPassAToBLoop I₀.card S₀) := by
            rw [D.countA_leftNormaliseST]
            change D.countA I₀ - 1 - m = D.countA I₀ - D.countA (D.halfPassAToB I₀)
            omega
          have hsplit := D.halfPassAToBLoop_split I₀.card hS₀ hnorm₀
            (le_of_eq hq_eq)
          have hGm_eq_mid : D.iterTransferAToBST (D.countA I₀ - 1 - m) S₀ =
              D.halfPassAToB I₀ := by
            have hloop := hsplit.2.2.2.2.1
            change D.halfPassAToB I₀ =
              D.halfPassAToBLoop (I₀.card - (D.countA I₀ - 1 - m))
                (D.iterTransferAToBST (D.countA I₀ - 1 - m) S₀) at hloop
            rcases Nat.eq_zero_or_pos (I₀.card - (D.countA I₀ - 1 - m)) with hz | hpos
            · rw [hz, halfPassAToBLoop_zero] at hloop
              exact hloop.symm
            · rcases Nat.exists_eq_succ_of_ne_zero (ne_of_gt hpos) with ⟨k, hk⟩
              rw [hk, halfPassAToBLoop_succ] at hloop
              split_ifs at hloop with hcan
              · exfalso
                have hstep_count := D.countA_transferAToBST_of_can hsplit.1 hcan
                have hle_loop := D.countA_halfPassAToBLoop_le k
                  (D.isIndepSet_transferAToBST hsplit.1)
                rw [← hloop] at hle_loop
                have hcnt := hsplit.2.2.2.1
                rw [D.countA_leftNormaliseST] at hcnt
                omega
              · exact hloop.symm
          have hA_mid : 0 < D.countA (D.halfPassAToB I₀) := by omega
          have hm_mid : D.countA (D.halfPassAToB I₀) - 1 < (D.halfPassAToB I₀).card := by
            rw [D.card_halfPassAToB hI₀, ← hinv.2.1]; omega
          have htok_mid : D.tokenAt (D.iterTransferAToBST (D.countA I₀ - 1 - m) S₀) m hmG =
              D.tokenAt (D.halfPassAToB I₀) (D.countA (D.halfPassAToB I₀) - 1) hm_mid :=
            D.tokenAt_congr hGm_eq_mid (by omega) _ _
          rw [htok_mid, hGm_eq_mid] at hv_in_Gm
          exact absurd hvB
            (D.not_mem_setB_of_mem_reachableDestST_halfPassAToB hI₀ hA_mid hm_mid v hv_in_Gm)
    · rcases D.mem_setA_or_mem_setB v with hvA | hvB
      · have hcount_eq : D.countA Y = D.countA X + 1 := by
          rw [hY_eq, D.countA_insert_erase_of_mem_setB_of_mem_setA huB hv_er hvA]
        omega
      · have hcount_eq : D.countA Y = D.countA X := by
          rw [hY_eq, D.countA_insert_erase_of_mem_setB_of_mem_setB huB hvB]
        omega
  · intro i hiY hiG hi_low hi_lt
    have hiX : i < X.card := by rw [hinv.2.1, ← hY_card]; exact hiY
    by_cases him : i = m
    · subst him
      rw [htokY_m]
      exact D.reachableDestST_subset_iterTransferAToBST_of_fixedRefInvariant
        hI₀ hinv hiX hi_lt hm_or hiG hv_mem
    · rw [htokY_ne i hiX hiY him]
      exact hinv.2.2.2.2.2.1 i hiX hiG hi_low hi_lt
  · intro hiY hiS0
    have hiX : D.countA I₀ < X.card := by rw [hinv.2.1, ← hY_card]; exact hiY
    by_cases him : D.countA I₀ = m
    · have hcount_eq : D.countA X = D.countA I₀ := by omega
      have htokY_cA : D.tokenAt Y (D.countA I₀) hiY = v := by
        rw [D.tokenAt_congr rfl him hiY hmY, htokY_m]
      rw [htokY_cA]
      have htokX_cA : D.tokenAt X m hmX = D.tokenAt X (D.countA I₀) hiX :=
        D.tokenAt_congr rfl him.symm hmX hiX
      rw [htokX_cA] at hv_mem
      exact D.reachableDestST_subset_leftNormaliseST_of_fixedRefInvariant
        hI₀ hinv hcount_eq hiX hiS0 hv_mem
    · rw [htokY_ne (D.countA I₀) hiX hiY him]
      exact hinv.2.2.2.2.2.2 hiX hiS0

/-- Inductive predicate for reconfiguration sequences $I_0 \leadsto X$ in which every
configuration $Z$ along the path is non-improving relative to $I_0$
($\forall i,\, \mathrm{weightRank}(D.\mathrm{tokenAt}\, Z\, i) \le
\mathrm{weightRank}(D.\mathrm{tokenAt}\, I_0\, i)$). -/
inductive NonImprovingReachable (I₀ : Finset V) : Finset V → Prop
  | refl (hI₀ : G.IsIndepSet (I₀ : Set V)) : NonImprovingReachable I₀ I₀
  | step {X Y : Finset V} (hX : NonImprovingReachable I₀ X)
      (hstep : SlidingTokenStep G X Y)
      (hrank : ∀ i (hiY : i < Y.card) (hi0 : i < I₀.card),
        D.weightRank (D.tokenAt Y i hiY) ≤ D.weightRank (D.tokenAt I₀ i hi0)) :
      NonImprovingReachable I₀ Y

theorem NonImprovingReachable.isIndepSet_left {I₀ X : Finset V}
    (h : D.NonImprovingReachable I₀ X) : G.IsIndepSet (I₀ : Set V) := by
  induction h with
  | refl hI₀ => exact hI₀
  | step _ _ _ ih => exact ih

/-- Every configuration $X$ reachable from $I_0$ via a non-improving sequence satisfies
`D.FixedRefInvariant I₀ X`. -/
theorem fixedRefInvariant_of_nonImprovingReachable {I₀ X : Finset V}
    (h : D.NonImprovingReachable I₀ X) : D.FixedRefInvariant I₀ X := by
  induction h with
  | refl hI₀ => exact D.fixedRefInvariant_refl hI₀
  | step hX hstep hrank ih =>
    exact D.fixedRefInvariant_step hX.isIndepSet_left ih hstep hrank

/-!
## 3. Lemma 11 (`lem:forced-exposure`), Claim 1 (`claim:exp-A`), and Forced Transfer
-/

/-- **Forced Chain-$A$ Exposure Theorem**:
Along any non-improving reconfiguration sequence $I_0 \leadsto X$, if token $m < \nabla_{I_0}(A)$
is at the chain boundary in $X$ ($m + 1 = \nabla_X(A)$ or $m = \nabla_X(A)$), then the greedy
$A \to B$ half-pass starting from $I_0$ transfers all $q = \nabla_{I_0}(A) - 1 - m$ tokens
initially to the right of token $m$ in $A$ (since
$\nabla_{\mathrm{halfPassAToB}\, I_0}(A) \le m + 1$), exposing token $m$ as the rightmost token of
$A$ in $G_m = \mathrm{iterTransferAToBST}\, q\, (D.\mathrm{leftNormaliseST}\, I_0)$ with
$\nabla_{G_m}(A) = m + 1$ and $M_X(D.\mathrm{tokenAt}\, X\, m) \subseteq
M_{G_m}(D.\mathrm{tokenAt}\, G_m\, m)$. -/
theorem forced_exposure_chainA_of_nonImprovingReachable {I₀ X : Finset V}
    (h : D.NonImprovingReachable I₀ X) {m : ℕ} (hmX : m < X.card) (hm_lt : m < D.countA I₀)
    (hm_bdry : m + 1 = D.countA X ∨ m = D.countA X)
    (hmG : m < (D.iterTransferAToBST (D.countA I₀ - 1 - m) (D.leftNormaliseST I₀)).card) :
    let q := D.countA I₀ - 1 - m
    let G_m := D.iterTransferAToBST q (D.leftNormaliseST I₀)
    D.countA (D.halfPassAToB I₀) ≤ m + 1 ∧
      q ≤ D.countA I₀ - D.countA (D.halfPassAToB I₀) ∧
      D.countA G_m = m + 1 ∧
      D.IsRightmostA G_m (D.tokenAt G_m m hmG) ∧
      reachableDestST G X (D.tokenAt X m hmX) ⊆
        reachableDestST G G_m (D.tokenAt G_m m hmG) := by
  have hI₀ := h.isIndepSet_left
  have hinv := D.fixedRefInvariant_of_nonImprovingReachable h
  have hlow : D.countA (D.halfPassAToB I₀) ≤ m + 1 := by
    have := hinv.2.2.2.1; omega
  have hq : D.countA I₀ - 1 - m ≤ D.countA I₀ - D.countA (D.halfPassAToB I₀) := by omega
  set S₀ := D.leftNormaliseST I₀
  have hS₀ : G.IsIndepSet (S₀ : Set V) := D.isIndepSet_leftNormaliseST hI₀
  have hnorm₀ : D.leftNormaliseST S₀ = S₀ := D.leftNormaliseST_idem I₀
  have hq' : D.countA I₀ - 1 - m ≤ D.countA S₀ - D.countA (D.halfPassAToBLoop I₀.card S₀) := by
    rw [D.countA_leftNormaliseST]; exact hq
  have hsplit := D.halfPassAToBLoop_split I₀.card hS₀ hnorm₀ hq'
  have hcount_Gm : D.countA (D.iterTransferAToBST (D.countA I₀ - 1 - m) S₀) = m + 1 := by
    rw [hsplit.2.2.2.1, D.countA_leftNormaliseST]; omega
  have hright : D.IsRightmostA (D.iterTransferAToBST (D.countA I₀ - 1 - m) S₀)
      (D.tokenAt (D.iterTransferAToBST (D.countA I₀ - 1 - m) S₀) m hmG) := by
    have hpos : 0 < D.countA (D.iterTransferAToBST (D.countA I₀ - 1 - m) S₀) := by omega
    have hm_eq : m = D.countA (D.iterTransferAToBST (D.countA I₀ - 1 - m) S₀) - 1 := by omega
    have h1 := D.isRightmostA_tokenAt hpos
    rwa [← D.tokenAt_congr rfl hm_eq hmG _] at h1
  exact ⟨hlow, hq, hcount_Gm, hright,
    D.reachableDestST_subset_iterTransferAToBST_of_fixedRefInvariant
      hI₀ hinv hmX hm_lt hm_bdry hmG⟩

/-- **Forced Chain-$B$ Exposure Theorem**:
Along any non-improving reconfiguration sequence $I_0 \leadsto X$, if token $m = \nabla_X(A)$ is
the rightmost token of $B$ in $X$ and $m = \nabla_{I_0}(A) < |X|$, then token $m$ is exposed as the
rightmost token of $B$ in $S_0 = D.\mathrm{leftNormaliseST}\, I_0$ with
$M_X(D.\mathrm{tokenAt}\, X\, m) \subseteq M_{S_0}(D.\mathrm{tokenAt}\, S_0\, m)$. -/
theorem forced_exposure_chainB_of_nonImprovingReachable {I₀ X : Finset V}
    (h : D.NonImprovingReachable I₀ X) (hcount_eq : D.countA X = D.countA I₀)
    (hmX : D.countA I₀ < X.card) (hmS0 : D.countA I₀ < (D.leftNormaliseST I₀).card) :
    let S₀ := D.leftNormaliseST I₀
    D.IsRightmostB S₀ (D.tokenAt S₀ (D.countA I₀) hmS0) ∧
      reachableDestST G X (D.tokenAt X (D.countA I₀) hmX) ⊆
        reachableDestST G S₀ (D.tokenAt S₀ (D.countA I₀) hmS0) := by
  have hI₀ := h.isIndepSet_left
  have hinv := D.fixedRefInvariant_of_nonImprovingReachable h
  have hB : D.countA (D.leftNormaliseST I₀) < (D.leftNormaliseST I₀).card := by
    rwa [D.countA_leftNormaliseST]
  have hright := D.isRightmostB_tokenAt hB
  rw [D.tokenAt_congr rfl (D.countA_leftNormaliseST I₀) hB hmS0] at hright
  exact ⟨hright,
    D.reachableDestST_subset_leftNormaliseST_of_fixedRefInvariant
      hI₀ hinv hcount_eq hmX hmS0⟩

/-- **Forced $B \to A$ Transfer Theorem**:
If $I_0 \leadsto X$ is a non-improving reconfiguration sequence and a single-token slide step from
$X$ transfers token $m = \nabla_X(A)$ (the rightmost token of $B$ in $X$) to a destination
$w \in M_X(D.\mathrm{tokenAt}\, X\, m) \cap A$, then the pass `D.passST I₀` starting from $I_0$
transfers token $m$ into chain $A$ at a vertex at least as far left as $w$:
$D.\mathrm{tokenAt}\, (D.\mathrm{passST}\, I_0)\, m \in A$ and
$D.\mathrm{tokenAt}\, (D.\mathrm{passST}\, I_0)\, m \preceq_A w$. -/
theorem forced_transfer_of_nonImprovingReachable {I₀ X : Finset V}
    (h : D.NonImprovingReachable I₀ X)
    (hmX : D.countA X < X.card) (hmP : D.countA X < (D.passST I₀).card)
    {w : V} (hw : w ∈ reachableDestST G X (D.tokenAt X (D.countA X) hmX))
    (hwA : w ∈ D.setA) :
    D.tokenAt (D.passST I₀) (D.countA X) hmP ∈ D.setA ∧
      D.leA (D.tokenAt (D.passST I₀) (D.countA X) hmP) w ∧
      D.weightRank w ≤ D.weightRank (D.tokenAt (D.passST I₀) (D.countA X) hmP) := by
  have hI₀ := h.isIndepSet_left
  have hinv := D.fixedRefInvariant_of_nonImprovingReachable h
  have hlow := hinv.2.2.2.1
  have hhigh := hinv.2.2.2.2.1
  rcases lt_or_eq_of_le hhigh with hlt | heq
  · set q := D.countA I₀ - 1 - D.countA X
    have hq_le : q ≤ D.countA I₀ - D.countA (D.halfPassAToB I₀) := by omega
    have hq_lt : q < D.countA I₀ := by omega
    have hm_eq : D.countA I₀ - 1 - q = D.countA X := by omega
    have hmG : D.countA X <
        (D.iterTransferAToBST q (D.leftNormaliseST I₀)).card := by
      rw [D.card_iterTransferAToBST _ (D.isIndepSet_leftNormaliseST hI₀),
        D.card_leftNormaliseST, ← hinv.2.1]
      exact hmX
    have hsub := D.reachableDestST_subset_iterTransferAToBST_of_fixedRefInvariant
      hI₀ hinv hmX hlt (Or.inr rfl) hmG
    have hw_Gm := hsub hw
    have hm_q : D.countA I₀ - 1 - q <
        (D.iterTransferAToBST q (D.leftNormaliseST I₀)).card := hm_eq.symm ▸ hmG
    have hm_pass : D.countA I₀ - 1 - q < (D.passST I₀).card := hm_eq.symm ▸ hmP
    have htok_Gm : D.tokenAt (D.iterTransferAToBST q (D.leftNormaliseST I₀))
        (D.countA I₀ - 1 - q) hm_q =
        D.tokenAt (D.iterTransferAToBST q (D.leftNormaliseST I₀)) (D.countA X) hmG :=
      D.tokenAt_congr rfl hm_eq _ _
    have hpass := D.leA_passST_of_mem_reachableDestST_iterTransferAToBST
      hI₀ hq_le hq_lt hm_q hm_pass w (by rwa [htok_Gm]) hwA
    have htok_pass : D.tokenAt (D.passST I₀) (D.countA I₀ - 1 - q) hm_pass =
        D.tokenAt (D.passST I₀) (D.countA X) hmP :=
      D.tokenAt_congr rfl hm_eq _ _
    rwa [htok_pass] at hpass
  · have hcA_X : D.countA I₀ < X.card := heq ▸ hmX
    have hcA_0 : D.countA I₀ < I₀.card := by rwa [← hinv.2.1]
    have hcA_S₀ : D.countA I₀ < (D.leftNormaliseST I₀).card := by
      rw [D.card_leftNormaliseST]; exact hcA_0
    have hcA_P : D.countA I₀ < (D.passST I₀).card := heq ▸ hmP
    have hsub := D.reachableDestST_subset_leftNormaliseST_of_fixedRefInvariant
      hI₀ hinv heq hcA_X hcA_S₀
    have htokX : D.tokenAt X (D.countA X) hmX = D.tokenAt X (D.countA I₀) hcA_X :=
      D.tokenAt_congr rfl heq _ _
    have hw_S₀ : w ∈ reachableDestST G (D.leftNormaliseST I₀)
        (D.tokenAt (D.leftNormaliseST I₀) (D.countA I₀) hcA_S₀) :=
      hsub (htokX ▸ hw)
    have hpass := D.weightRank_le_passST_of_mem_reachableDestST_leftNormaliseST_countA
      hI₀ hcA_0 hcA_S₀ hcA_P w hw_S₀
    have htokP : D.tokenAt (D.passST I₀) (D.countA I₀) hcA_P =
        D.tokenAt (D.passST I₀) (D.countA X) hmP :=
      D.tokenAt_congr rfl heq.symm _ _
    rw [htokP] at hpass
    exact ⟨(hpass.2 hwA).1, (hpass.2 hwA).2, hpass.1⟩

/-- **Master One-Step Pass Bound (`weightRank_le_passST_of_nonImprovingReachable_step`)**:
If $I_0 \leadsto X$ is a non-improving reconfiguration sequence and $X \to Y$ is ANY single-token
slide step (`SlidingTokenStep G X Y`), then every token index $i < |Y|$ in $Y$ is bounded in
`weightRank` by its position after one pass `D.passST I₀`:
$$\mathrm{weightRank}(D.\mathrm{tokenAt}\, Y\, i) \le
  \mathrm{weightRank}(D.\mathrm{tokenAt}\, (D.\mathrm{passST}\, I_0)\, i).$$ -/
theorem weightRank_le_passST_of_nonImprovingReachable_step {I₀ X Y : Finset V}
    (h : D.NonImprovingReachable I₀ X) (hstep : SlidingTokenStep G X Y)
    {i : ℕ} (hiY : i < Y.card) (hiP : i < (D.passST I₀).card) :
    D.weightRank (D.tokenAt Y i hiY) ≤ D.weightRank (D.tokenAt (D.passST I₀) i hiP) := by
  have hI₀ := h.isIndepSet_left
  have hinv := D.fixedRefInvariant_of_nonImprovingReachable h
  have hY_ind : G.IsIndepSet (Y : Set V) := hstep.2.1
  rcases hstep.2.2 with ⟨u, huX, v, hvX, hadj, hY_eq⟩
  have hvu : v ≠ u := fun h ↦ hvX (h ▸ huX)
  have hv_mem : v ∈ reachableDestST G X u := by
    refine mem_reachableDestST.mpr
      ⟨hinv.1, huX, Relation.ReflTransGen.single ⟨hadj, ?_, hY_eq ▸ hY_ind⟩⟩
    rw [Finset.insert_erase huX]; exact hinv.1
  rcases D.mem_iff_exists_tokenAt.mp huX with ⟨m, hmX, rfl⟩
  have hiX : i < X.card := by rw [hstep.card_eq]; exact hiY
  have hi0 : i < I₀.card := by rw [← hinv.2.1]; exact hiX
  by_cases him : i = m
  · subst him
    have htokY_m : D.tokenAt Y i hiY = v := by
      have hi_ins : i < (insert v (X.erase (D.tokenAt X i hmX))).card := by
        rw [← hY_eq]; exact hiY
      rw [D.tokenAt_congr hY_eq rfl hiY hi_ins]
      exact D.tokenAt_insert_erase_self hmX hv_mem hi_ins
    rw [htokY_m]
    have hm_or : i + 1 = D.countA X ∨ i = D.countA X := by
      rcases D.mem_setA_or_mem_setB (D.tokenAt X i hmX) with huA | huB
      · have hrightA := D.isRightmostA_of_mem_reachableDestST_ne huA hv_mem hvu
        have hm_lt_A : i < D.countA X := (D.tokenAt_mem_setA_iff hmX).mp huA
        have hA_pos : 0 < D.countA X := lt_of_le_of_lt (Nat.zero_le _) hm_lt_A
        have hright_idx := D.isRightmostA_tokenAt (I := X) hA_pos
        have htok_eq := D.isRightmostA_unique hrightA hright_idx
        have hm_eq := (D.tokenAt_inj hmX _).mp htok_eq
        exact Or.inl (by omega)
      · have hrightB := D.isRightmostB_of_mem_reachableDestST_ne huB hv_mem hvu
        have hm_ge_A : D.countA X ≤ i := (D.tokenAt_mem_setB_iff hmX).mp huB
        have hB_lt : D.countA X < X.card := lt_of_le_of_lt hm_ge_A hmX
        have hright_idx := D.isRightmostB_tokenAt hB_lt
        have htok_eq := D.isRightmostB_unique hrightB hright_idx
        have hm_eq := (D.tokenAt_inj hmX _).mp htok_eq
        exact Or.inr hm_eq
    have hlow := hinv.2.2.2.1
    have hhigh := hinv.2.2.2.2.1
    rcases lt_or_eq_of_le (by omega : i ≤ D.countA I₀) with hi_lt | hi_eq
    · set q := D.countA I₀ - 1 - i
      have hq_le : q ≤ D.countA I₀ - D.countA (D.halfPassAToB I₀) := by omega
      have hq_lt : q < D.countA I₀ := by omega
      have hi_eq_q : D.countA I₀ - 1 - q = i := by omega
      have hiG : i < (D.iterTransferAToBST q (D.leftNormaliseST I₀)).card := by
        rw [D.card_iterTransferAToBST _ (D.isIndepSet_leftNormaliseST hI₀),
          D.card_leftNormaliseST]
        exact hi0
      have hsub := D.reachableDestST_subset_iterTransferAToBST_of_fixedRefInvariant
        hI₀ hinv hmX hi_lt hm_or hiG
      have hv_Gm := hsub hv_mem
      rcases D.mem_setA_or_mem_setB v with hvA | hvB
      · have hm_q : D.countA I₀ - 1 - q <
            (D.iterTransferAToBST q (D.leftNormaliseST I₀)).card := hi_eq_q.symm ▸ hiG
        have hm_pass : D.countA I₀ - 1 - q < (D.passST I₀).card := hi_eq_q.symm ▸ hiP
        have htok_Gm : D.tokenAt (D.iterTransferAToBST q (D.leftNormaliseST I₀))
            (D.countA I₀ - 1 - q) hm_q =
            D.tokenAt (D.iterTransferAToBST q (D.leftNormaliseST I₀)) i hiG :=
          D.tokenAt_congr rfl hi_eq_q _ _
        have hpass := D.leA_passST_of_mem_reachableDestST_iterTransferAToBST
          hI₀ hq_le hq_lt hm_q hm_pass v (by rwa [htok_Gm]) hvA
        have htok_pass : D.tokenAt (D.passST I₀) (D.countA I₀ - 1 - q) hm_pass =
            D.tokenAt (D.passST I₀) i hiP :=
          D.tokenAt_congr rfl hi_eq_q _ _
        rw [← htok_pass]
        exact hpass.2.2
      · have hi_lt_P : i < D.countA (D.passST I₀) :=
          lt_of_lt_of_le hi_lt (D.countA_le_countA_passST hI₀)
        have hP_A : D.tokenAt (D.passST I₀) i hiP ∈ D.setA :=
          (D.tokenAt_mem_setA_iff hiP).mpr hi_lt_P
        exact D.weightRank_le_iff_cases.mpr
          ⟨fun hvA ↦ absurd hvA (D.not_mem_setA_of_mem_setB hvB),
           fun _ ↦ Or.inl hP_A⟩
    · have hcount_eq : D.countA X = D.countA I₀ := by omega
      have hcA_X : D.countA I₀ < X.card := hi_eq ▸ hmX
      have hcA_S₀ : D.countA I₀ < (D.leftNormaliseST I₀).card := by
        rw [D.card_leftNormaliseST]; exact hi_eq ▸ hi0
      have hcA_P : D.countA I₀ < (D.passST I₀).card := hi_eq ▸ hiP
      have hsub := D.reachableDestST_subset_leftNormaliseST_of_fixedRefInvariant
        hI₀ hinv hcount_eq hcA_X hcA_S₀
      have htokX : D.tokenAt X i hmX = D.tokenAt X (D.countA I₀) hcA_X :=
        D.tokenAt_congr rfl hi_eq _ _
      have hv_S₀ := hsub (htokX ▸ hv_mem)
      have hpass := D.weightRank_le_passST_of_mem_reachableDestST_leftNormaliseST_countA
        hI₀ (hi_eq ▸ hi0) hcA_S₀ hcA_P v hv_S₀
      have htokP : D.tokenAt (D.passST I₀) (D.countA I₀) hcA_P =
          D.tokenAt (D.passST I₀) i hiP :=
        D.tokenAt_congr rfl hi_eq.symm _ _
      rw [← htokP]
      exact hpass.1
  · have htokY : D.tokenAt Y i hiY = D.tokenAt X i hiX := by
      have hi_ins : i < (insert v (X.erase (D.tokenAt X m hmX))).card := by
        rw [← hY_eq]; exact hiY
      rw [D.tokenAt_congr hY_eq rfl hiY hi_ins]
      exact D.tokenAt_insert_erase_ne hmX hiX him hv_mem hi_ins
    rw [htokY]
    exact (hinv.2.2.1 i hiX hi0).trans (D.weightRank_le_passST hI₀ hi0 hiP)

/-!
## 4. Theorem 5 (`thm:can`) and the $O(kn)$ Pass Bound
-/

/-- If `D.passST I₀ = I₀`, then every configuration $Y$ reachable from $I_0$ in the Sliding Token
reconfiguration graph is non-improving relative to $I_0$ (`D.NonImprovingReachable I₀ Y`). -/
theorem nonImprovingReachable_of_slidingTokenReachable_of_passST_eq {I₀ Y : Finset V}
    (hreach : SlidingTokenReachable G I₀ Y) (hfix : D.passST I₀ = I₀) :
    D.NonImprovingReachable I₀ Y := by
  rcases hreach with ⟨hI₀, hrel⟩
  have hgen : ∀ A B : Finset V, Relation.ReflTransGen (SlidingTokenStep G) A B →
      A = I₀ → D.NonImprovingReachable I₀ B := by
    intro A B hAB
    induction hAB with
    | refl =>
      intro hA
      subst hA
      exact NonImprovingReachable.refl hI₀
    | tail _ hstep ih =>
      intro hA
      have hX := ih hA
      refine NonImprovingReachable.step hX hstep ?_
      intro i hiY hi0
      have hiP : i < (D.passST I₀).card := by rw [hfix]; exact hi0
      have hbound := D.weightRank_le_passST_of_nonImprovingReachable_step hX hstep hiY hiP
      rwa [D.tokenAt_congr hfix rfl hiP hi0] at hbound
  exact hgen I₀ Y hrel rfl

/-- **Fixed-Point Characterization of `canonicalST`**:
For any independent set $I$, if a complete pass `D.passST I` leaves $I$ unchanged
(`D.passST I = I`), then $I$ is the unique maximum-weight canonical representative
`D.canonicalST I` of its reconfiguration component. -/
theorem eq_canonicalST_of_passST_eq {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hfix : D.passST I = I) :
    I = D.canonicalST I := by
  have hreach := D.slidingTokenReachable_canonicalST hI
  have hnonimp := D.nonImprovingReachable_of_slidingTokenReachable_of_passST_eq hreach hfix
  have hinv := D.fixedRefInvariant_of_nonImprovingReachable hnonimp
  have hW_le : D.configWeight (D.canonicalST I) ≤ D.configWeight I :=
    D.configWeight_le_of_forall_weightRank_le hinv.2.1 (fun i hiC ↦ hinv.2.2.1 i hiC _)
  have hW_ge : D.configWeight I ≤ D.configWeight (D.canonicalST I) :=
    D.self_configWeight_le_configWeight_canonicalST I
  exact D.configWeight_inj (le_antisymm hW_ge hW_le)

/-- Every pass on an independent set $I \ne D.\mathrm{canonicalST}\, I$ strictly increases both
the configuration weight $W(I)$ and the additive rank potential $\Phi(I)$. -/
theorem passST_ne_self_of_ne_canonicalST {I : Finset V} (hI : G.IsIndepSet (I : Set V))
    (hne : I ≠ D.canonicalST I) :
    D.passST I ≠ I ∧ D.configWeight I < D.configWeight (D.passST I) ∧
      D.rankPotential I < D.rankPotential (D.passST I) := by
  have hpass_ne : D.passST I ≠ I := fun hfix ↦ hne (D.eq_canonicalST_of_passST_eq hI hfix)
  exact ⟨hpass_ne, D.configWeight_lt_configWeight_passST_of_ne hI hpass_ne,
    D.rankPotential_lt_rankPotential_passST_of_ne hI hpass_ne⟩

/-- For every configuration $I$, the additive rank potential $\Phi(I)$ is at most
$|I| \cdot |V|$. -/
theorem rankPotential_le_card_mul (I : Finset V) :
    D.rankPotential I ≤ I.card * Fintype.card V :=
  D.rankPotential_le_card_mul_card_univ I

/-- Bounded-fuel loop of `Canonical` (`passST` repeated until a pass produces no change). -/
noncomputable def canonicalAlgLoopST : ℕ → Finset V → Finset V
  | 0, I => I
  | fuel + 1, I =>
    if D.passST I = I then I else canonicalAlgLoopST fuel (D.passST I)

@[simp]
theorem canonicalAlgLoopST_zero (I : Finset V) :
    D.canonicalAlgLoopST 0 I = I := rfl

theorem canonicalAlgLoopST_succ (fuel : ℕ) (I : Finset V) :
    D.canonicalAlgLoopST (fuel + 1) I =
      if D.passST I = I then I else D.canonicalAlgLoopST fuel (D.passST I) := rfl

/-- The algorithmic `Canonical` procedure for Sliding Token reconfiguration, running at most
$k \cdot |V| = O(kn)$ passes of `passST`. -/
noncomputable def canonicalAlgST (I : Finset V) : Finset V :=
  D.canonicalAlgLoopST (I.card * Fintype.card V) I

theorem isIndepSet_canonicalAlgLoopST (fuel : ℕ) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.canonicalAlgLoopST fuel I : Finset V) : Set V) := by
  induction fuel generalizing I with
  | zero => exact hI
  | succ fuel ih =>
    rw [canonicalAlgLoopST_succ]
    split_ifs with h
    · exact hI
    · exact ih (D.isIndepSet_passST hI)

@[simp]
theorem card_canonicalAlgLoopST (fuel : ℕ) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    (D.canonicalAlgLoopST fuel I).card = I.card := by
  induction fuel generalizing I with
  | zero => rfl
  | succ fuel ih =>
    rw [canonicalAlgLoopST_succ]
    split_ifs with h
    · rfl
    · rw [ih (D.isIndepSet_passST hI), D.card_passST hI]

theorem slidingTokenReachable_canonicalAlgLoopST (fuel : ℕ) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.canonicalAlgLoopST fuel I) := by
  induction fuel generalizing I with
  | zero => exact SlidingTokenReachable.refl hI
  | succ fuel ih =>
    rw [canonicalAlgLoopST_succ]
    split_ifs with h
    · exact SlidingTokenReachable.refl hI
    · exact (D.slidingTokenReachable_passST hI).trans (ih (D.isIndepSet_passST hI))

theorem passST_canonicalAlgLoopST_eq_self (fuel : ℕ) {I : Finset V}
    (hI : G.IsIndepSet (I : Set V))
    (hfuel : I.card * Fintype.card V - D.rankPotential I ≤ fuel) :
    D.passST (D.canonicalAlgLoopST fuel I) = D.canonicalAlgLoopST fuel I := by
  induction fuel generalizing I with
  | zero =>
    rw [canonicalAlgLoopST_zero]
    by_contra hne
    have hlt := D.rankPotential_lt_rankPotential_passST_of_ne hI hne
    have hmax := D.rankPotential_le_card_mul (D.passST I)
    rw [D.card_passST hI] at hmax
    omega
  | succ fuel ih =>
    rw [canonicalAlgLoopST_succ]
    split_ifs with h
    · exact h
    · refine ih (D.isIndepSet_passST hI) ?_
      rw [D.card_passST hI]
      have hlt := D.rankPotential_lt_rankPotential_passST_of_ne hI h
      omega

theorem isIndepSet_canonicalAlgST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    G.IsIndepSet ((D.canonicalAlgST I : Finset V) : Set V) :=
  D.isIndepSet_canonicalAlgLoopST _ hI

@[simp]
theorem card_canonicalAlgST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    (D.canonicalAlgST I).card = I.card :=
  D.card_canonicalAlgLoopST _ hI

theorem slidingTokenReachable_canonicalAlgST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    SlidingTokenReachable G I (D.canonicalAlgST I) :=
  D.slidingTokenReachable_canonicalAlgLoopST _ hI

theorem passST_canonicalAlgST_eq_self {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.passST (D.canonicalAlgST I) = D.canonicalAlgST I :=
  D.passST_canonicalAlgLoopST_eq_self (I.card * Fintype.card V) hI (Nat.sub_le _ _)

/-- **Correctness of the $O(kn)$-Pass `Canonical` Algorithm (`canonicalAlgST_eq_canonicalST`)**:
For every independent set $I$, the `Canonical` algorithm `D.canonicalAlgST I` terminates within
at most $k \cdot |V| = O(kn)$ passes and returns the unique maximum-weight canonical configuration
$\mathrm{can}(I) = D.\mathrm{canonicalST}\, I$. -/
theorem canonicalAlgST_eq_canonicalST {I : Finset V} (hI : G.IsIndepSet (I : Set V)) :
    D.canonicalAlgST I = D.canonicalST I := by
  have hreach := D.slidingTokenReachable_canonicalAlgST hI
  have hcan_eq : D.canonicalST (D.canonicalAlgST I) = D.canonicalST I :=
    (D.canonicalST_eq_of_slidingTokenReachable hreach).symm
  rw [← hcan_eq]
  exact D.eq_canonicalST_of_passST_eq
    (D.isIndepSet_canonicalAlgST hI) (D.passST_canonicalAlgST_eq_self hI)

/-- Two independent sets $I$ and $J$ are reachable under Sliding Token if and only if they
are independent sets and `D.canonicalAlgST I = D.canonicalAlgST J`. -/
theorem slidingTokenReachable_iff_canonicalAlgST_eq {I J : Finset V} :
    SlidingTokenReachable G I J ↔
      G.IsIndepSet (I : Set V) ∧ G.IsIndepSet (J : Set V) ∧
        D.canonicalAlgST I = D.canonicalAlgST J := by
  refine ⟨fun h ↦ ⟨h.isIndepSet_left, h.isIndepSet_right, ?_⟩, fun ⟨hI, hJ, heq⟩ ↦ ?_⟩
  · rw [D.canonicalAlgST_eq_canonicalST h.isIndepSet_left,
      D.canonicalAlgST_eq_canonicalST h.isIndepSet_right]
    exact D.canonicalST_eq_of_slidingTokenReachable h
  · rw [D.canonicalAlgST_eq_canonicalST hI, D.canonicalAlgST_eq_canonicalST hJ] at heq
    exact (D.slidingTokenReachable_iff_canonicalST_eq hI hJ).mpr heq

/-!
## 5. Theorem 3 (`thm:st`): Sliding Token Decision Procedure and Figure 1 Benchmark
-/

/-- Boolean decision procedure for Sliding Token reconfiguration on a graph equipped
with a Dilworth-2 decomposition $D$, computing `D.canonicalAlgST I` and `D.canonicalAlgST J` in at
most $O(kn)$ passes and comparing them for equality. -/
noncomputable def decideSlidingToken (I J : Finset V) : Bool :=
  have := Classical.dec (G.IsIndepSet (I : Set V))
  have := Classical.dec (G.IsIndepSet (J : Set V))
  decide (G.IsIndepSet (I : Set V)) &&
    decide (G.IsIndepSet (J : Set V)) &&
    decide (D.canonicalAlgST I = D.canonicalAlgST J)

/-- Correctness of `decideSlidingToken`: returns `true` if and only if $I$ and $J$ are reachable
under Sliding Token (`SlidingTokenReachable G I J`). -/
theorem decideSlidingToken_eq_true_iff {I J : Finset V} :
    D.decideSlidingToken I J = true ↔ SlidingTokenReachable G I J := by
  classical
  unfold decideSlidingToken
  simp only [Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  exact D.slidingTokenReachable_iff_canonicalAlgST_eq.symm

end Dilworth2Decomposition

/-- **Polynomial-Time Sliding Token Decision Theorem on Dilworth-2 Graphs**:
On every Dilworth-2 graph $G$, Sliding Token reconfiguration is decidable via the $O(kn)$-pass
canonical-configuration algorithm `Dilworth2Decomposition.decideSlidingToken`. -/
theorem exists_decideSlidingToken_of_isDilworth2Graph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsDilworth2Graph G) :
    ∃ D : Dilworth2Decomposition G, ∀ I J : Finset V,
      (D.decideSlidingToken I J = true ↔ SlidingTokenReachable G I J) ∧
        (G.IsIndepSet (I : Set V) → D.canonicalAlgST I = D.canonicalST I) := by
  rcases nonempty_dilworth2Decomposition_iff.mpr (isDilworth2Graph_iff.mp hG) with ⟨D⟩
  exact ⟨D, fun I J ↦
    ⟨D.decideSlidingToken_eq_true_iff, fun hI ↦ D.canonicalAlgST_eq_canonicalST hI⟩⟩

/-- **Polynomial-Time Sliding Token Decision Theorem on Threshold Signed Graphs**:
On every threshold signed graph $G$, Sliding Token reconfiguration is decided via the $O(kn)$-pass
canonical-configuration algorithm `Dilworth2Decomposition.decideSlidingToken` (see
`SlidingTokenAlgorithm.lean` for the computable `[DecidableRel G.Adj]` implementation
`decideSlidingTokenComp`). -/
theorem exists_decideSlidingToken_of_isThresholdSignedGraph [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : IsThresholdSignedGraph G) :
    ∃ D : Dilworth2Decomposition G, ∀ I J : Finset V,
      (D.decideSlidingToken I J = true ↔ SlidingTokenReachable G I J) ∧
        (G.IsIndepSet (I : Set V) → D.canonicalAlgST I = D.canonicalST I) :=
  exists_decideSlidingToken_of_isDilworth2Graph hG.isDilworth2Graph

/-!
## 6. Concrete Sliding Token Benchmark on the 12-Vertex Figure 1 Graph
-/

private theorem figIntroGraph_adj_iff' (u v : Fin 12) :
    figIntroGraph.Adj u v ↔ u ≠ v ∧
      (|figIntroWeights u + figIntroWeights v| ≥ 9 / 2 ∨
        |figIntroWeights u - figIntroWeights v| ≥ 5) := Iff.rfl

private theorem figIntroWeights_eq' :
    figIntroWeights =
      ![4 / 5, 8 / 5, 21 / 10, 27 / 10, 16 / 5, 4,
        -3 / 5, -6 / 5, -9 / 5, -12 / 5, -16 / 5, -4] := rfl

/-- On the 12-vertex Figure 1 graph `figIntroGraph`, the 2-token configuration `{2, 6}` (with one
token in chain $A$ and one token in chain $B$) reconfigures under Sliding Token to the canonical
all-in-$A$ configuration `{0, 1}` via the 4-step sequence
`{2, 6} → {5, 6} → {0, 6} → {0, 11} → {0, 1}`, and `figIntroDecomposition.decideSlidingToken`
certifies `{2, 6} ↔ {0, 1}`. -/
theorem slidingTokenReachable_figIntroGraph_pair :
    SlidingTokenReachable figIntroGraph ({2, 6} : Finset (Fin 12)) ({0, 1} : Finset (Fin 12)) ∧
      figIntroDecomposition.canonicalAlgST ({2, 6} : Finset (Fin 12)) =
        figIntroDecomposition.canonicalAlgST ({0, 1} : Finset (Fin 12)) ∧
      figIntroDecomposition.decideSlidingToken ({2, 6} : Finset (Fin 12))
        ({0, 1} : Finset (Fin 12)) = true := by
  have hind26 : figIntroGraph.IsIndepSet (({2, 6} : Finset (Fin 12)) : Set (Fin 12)) := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [figIntroGraph_adj_iff', figIntroWeights_eq'] at huv ⊢ <;> norm_num
  have hind56 : figIntroGraph.IsIndepSet (({5, 6} : Finset (Fin 12)) : Set (Fin 12)) := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [figIntroGraph_adj_iff', figIntroWeights_eq'] at huv ⊢ <;> norm_num
  have hind06 : figIntroGraph.IsIndepSet (({0, 6} : Finset (Fin 12)) : Set (Fin 12)) := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [figIntroGraph_adj_iff', figIntroWeights_eq'] at huv ⊢ <;> norm_num
  have hind011 : figIntroGraph.IsIndepSet (({0, 11} : Finset (Fin 12)) : Set (Fin 12)) := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [figIntroGraph_adj_iff', figIntroWeights_eq'] at huv ⊢ <;> norm_num
  have hind01 : figIntroGraph.IsIndepSet (({0, 1} : Finset (Fin 12)) : Set (Fin 12)) := by
    intro u hu v hv huv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
      simp [figIntroGraph_adj_iff', figIntroWeights_eq'] at huv ⊢ <;> norm_num
  have h1 : SlidingTokenStep figIntroGraph {2, 6} {5, 6} :=
    ⟨hind26, hind56, 2, by decide, 5, by decide,
      by simp [figIntroGraph_adj_iff', figIntroWeights_eq']; norm_num, by decide⟩
  have h2 : SlidingTokenStep figIntroGraph {5, 6} {0, 6} :=
    ⟨hind56, hind06, 5, by decide, 0, by decide,
      by simp [figIntroGraph_adj_iff', figIntroWeights_eq']; norm_num, by decide⟩
  have h3 : SlidingTokenStep figIntroGraph {0, 6} {0, 11} :=
    ⟨hind06, hind011, 6, by decide, 11, by decide,
      by simp [figIntroGraph_adj_iff', figIntroWeights_eq']; norm_num, by decide⟩
  have h4 : SlidingTokenStep figIntroGraph {0, 11} {0, 1} :=
    ⟨hind011, hind01, 11, by decide, 1, by decide,
      by simp [figIntroGraph_adj_iff', figIntroWeights_eq']; norm_num, by decide⟩
  have hreach : SlidingTokenReachable figIntroGraph {2, 6} {0, 1} :=
    h1.slidingTokenReachable.trans
      (h2.slidingTokenReachable.trans
        (h3.slidingTokenReachable.trans h4.slidingTokenReachable))
  exact ⟨hreach,
    (figIntroDecomposition.slidingTokenReachable_iff_canonicalAlgST_eq.mp hreach).2.2,
    figIntroDecomposition.decideSlidingToken_eq_true_iff.mpr hreach⟩

end Papers.arxiv_2607_10629
