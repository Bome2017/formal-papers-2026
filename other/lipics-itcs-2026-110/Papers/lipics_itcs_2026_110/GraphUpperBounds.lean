module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaikumar Radhakrishnan, Chaitanya Reddy, and
   Rakesh Venkat, "Optimal Two－Round Communication Lower Bound for Graph Connectivity via Pointer
   Chasing", lipics-itcs-2026-110, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.110. Original
   paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_itcs_2026_110.Problems

/-!
# One-Round Upper Bounds for Graph Connectivity and Hamiltonian Cycle

This module formalizes the deterministic 1-round `O(n log n)` communication upper bounds for
`GraphConn` (`Conn_n`) and `HamCycle(n)`.
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Communication

private theorem oneSided_ecomplexityRoundsFrom_le_det {X Y Z : Type*} (first : Player) (r : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε) (f : X → Y → Z) {p : OneSidedProtocol X Y Z}
    (hp : p.run = f) (hr : p.roundsStartingWith first ≤ r) :
    OneSidedPublicCoin.ecomplexityRoundsFrom first r ε f ≤ p.depth := by
  classical
  let μ : OneSidedPublicCoin X Y Z := PMF.pure p
  have hsol : μ.Solves ε f := by
    intro x y
    have hp_eq : f x y = p.run x y := (congrFun (congrFun hp x) y).symm
    have hmem : p ∉ {q : OneSidedProtocol X Y Z | f x y ≠ q.run x y} := by
      simp [hp_eq]
    have herr0 : μ.errorProb f x y = 0 := by
      rw [OneSidedPublicCoin.errorProb_eq]
      unfold Cslib.Probability.PMF.errorProb
      simp only [μ, PMF.toOuterMeasure_pure_apply, hmem, ↓reduceIte, ENNReal.toReal_zero]
    exact herr0.le.trans hε
  have hrm : ∀ q ∈ μ.support, q.roundsStartingWith first ≤ r := by
    intro q hq
    rw [PMF.mem_support_pure_iff] at hq
    rwa [hq]
  have hdepth : μ.depth ≤ p.depth := by
    refine Cslib.Probability.PMF.maxCost_le_iff.mpr fun q hq => ?_
    rw [PMF.mem_support_pure_iff] at hq
    rw [hq]
  exact (OneSidedPublicCoin.ecomplexityRoundsFrom_le_depth hsol hrm).trans hdepth

section OneRoundGraph

private noncomputable def compRep {n : ℕ} (g : SimpleGraph (Fin n)) (v : Fin n) : Fin n := by
  classical
  exact ((Finset.univ.filter fun u : Fin n => g.Reachable u v).min'
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, SimpleGraph.Reachable.refl v⟩⟩)

private theorem compRep_reachable {n : ℕ} (g : SimpleGraph (Fin n)) (v : Fin n) :
    g.Reachable (compRep g v) v := by
  classical
  have hmem : compRep g v ∈ Finset.univ.filter fun u : Fin n => g.Reachable u v :=
    Finset.min'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

private theorem compRep_eq_iff {n : ℕ} (g : SimpleGraph (Fin n)) (u v : Fin n) :
    compRep g u = compRep g v ↔ g.Reachable u v := by
  classical
  constructor
  · intro h
    exact (compRep_reachable g u).symm.trans (h ▸ compRep_reachable g v)
  · intro huv
    have hfilt : Finset.univ.filter (fun w : Fin n => g.Reachable w u) =
        Finset.univ.filter (fun w : Fin n => g.Reachable w v) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.trans huv, fun h => h.trans huv.symm⟩
    simp only [compRep, hfilt]

private noncomputable def oneSidedAliceSendBits {X Y Z : Type*} :
    (d : ℕ) → (X → Fin (2 ^ d)) → (Fin (2 ^ d) → OneSidedProtocol X Y Z) →
      OneSidedProtocol X Y Z
  | 0, _, cont => cont ⟨0, by norm_num⟩
  | d + 1, f, cont =>
      .alice (fun x => decide ((f x).1 % 2 = 1))
        (oneSidedAliceSendBits d (fun x => ⟨(f x).1 / 2, by omega⟩)
          (fun hi => cont ⟨2 * hi.1, by have := hi.isLt; have := Nat.pow_succ 2 d; omega⟩))
        (oneSidedAliceSendBits d (fun x => ⟨(f x).1 / 2, by omega⟩)
          (fun hi => cont ⟨2 * hi.1 + 1, by have := hi.isLt; have := Nat.pow_succ 2 d; omega⟩))

private theorem oneSidedAliceSendBits_run {X Y Z : Type*} (d : ℕ) (f : X → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → OneSidedProtocol X Y Z) (x : X) (y : Y) :
    (oneSidedAliceSendBits d f cont).run x y = (cont (f x)).run x y := by
  induction d with
  | zero =>
      simp only [oneSidedAliceSendBits]
      have h0 : f x = ⟨0, by norm_num⟩ := Fin.ext (by have := (f x).isLt; norm_num at this; omega)
      rw [h0]
  | succ d ih =>
      simp only [oneSidedAliceSendBits]
      by_cases hpar : (f x).1 % 2 = 1
      · have hdec : decide ((f x).1 % 2 = 1) = true := decide_eq_true hpar
        rw [OneSidedProtocol.run_alice, hdec, Bool.cond_true, ih]
        refine congrArg (fun v => (cont v).run x y) (Fin.ext ?_)
        dsimp; omega
      · have hdec : decide ((f x).1 % 2 = 1) = false := decide_eq_false hpar
        rw [OneSidedProtocol.run_alice, hdec, Bool.cond_false, ih]
        refine congrArg (fun v => (cont v).run x y) (Fin.ext ?_)
        dsimp; omega

private theorem oneSidedAliceSendBits_depth_le {X Y Z : Type*} (d : ℕ) (f : X → Fin (2 ^ d))
    (cont : Fin (2 ^ d) → OneSidedProtocol X Y Z) (D : ℕ) (hD : ∀ u, (cont u).depth ≤ D) :
    (oneSidedAliceSendBits d f cont).depth ≤ d + D := by
  induction d with
  | zero => simp [oneSidedAliceSendBits, hD]
  | succ d ih =>
      simp only [oneSidedAliceSendBits, OneSidedProtocol.depth_alice]
      have h0 := ih (fun x => ⟨(f x).1 / 2, by omega⟩)
        (fun hi => cont ⟨2 * hi.1, by have := hi.isLt; have := Nat.pow_succ 2 d; omega⟩)
        (fun _ => hD _)
      have h1 := ih (fun x => ⟨(f x).1 / 2, by omega⟩)
        (fun hi => cont ⟨2 * hi.1 + 1, by have := hi.isLt; have := Nat.pow_succ 2 d; omega⟩)
        (fun _ => hD _)
      omega

private theorem oneSidedAliceSendBits_rounds_alice_le {X Y Z : Type*} (d : ℕ)
    (f : X → Fin (2 ^ d)) (cont : Fin (2 ^ d) → OneSidedProtocol X Y Z) (r : ℕ) (hr1 : 1 ≤ r)
    (hr : ∀ u, (cont u).roundsStartingWith .alice ≤ r) :
    (oneSidedAliceSendBits d f cont).roundsStartingWith .alice ≤ r := by
  induction d with
  | zero => exact hr _
  | succ d ih =>
      simp only [oneSidedAliceSendBits, OneSidedProtocol.roundsStartingWith_alice_alice]
      have h0 := ih (fun x => ⟨(f x).1 / 2, by omega⟩)
        (fun hi => cont ⟨2 * hi.1, by have := hi.isLt; have := Nat.pow_succ 2 d; omega⟩)
        (fun _ => hr _)
      have h1 := ih (fun x => ⟨(f x).1 / 2, by omega⟩)
        (fun hi => cont ⟨2 * hi.1 + 1, by have := hi.isLt; have := Nat.pow_succ 2 d; omega⟩)
        (fun _ => hr _)
      omega

private noncomputable def oneSidedAliceSendVec {X Y Z : Type*} :
    (k : ℕ) → (d : ℕ) → (X → Fin k → Fin (2 ^ d)) →
      ((Fin k → Fin (2 ^ d)) → OneSidedProtocol X Y Z) → OneSidedProtocol X Y Z
  | 0, _, _, cont => cont Fin.elim0
  | k + 1, d, f, cont =>
      oneSidedAliceSendBits d (fun x => f x 0) fun head =>
        oneSidedAliceSendVec k d (fun x j => f x j.succ) fun tail =>
          cont (Fin.cons head tail)

private theorem oneSidedAliceSendVec_run {X Y Z : Type*} (k d : ℕ)
    (f : X → Fin k → Fin (2 ^ d)) (cont : (Fin k → Fin (2 ^ d)) → OneSidedProtocol X Y Z)
    (x : X) (y : Y) :
    (oneSidedAliceSendVec k d f cont).run x y = (cont (f x)).run x y := by
  induction k with
  | zero =>
      simp only [oneSidedAliceSendVec]
      have h0 : f x = Fin.elim0 := funext fun j => j.elim0
      rw [h0]
  | succ k ih =>
      simp only [oneSidedAliceSendVec, oneSidedAliceSendBits_run, ih]
      refine congrArg (fun v => (cont v).run x y) ?_
      funext j
      exact Fin.cases rfl (fun _ => rfl) j

private theorem oneSidedAliceSendVec_depth_le {X Y Z : Type*} (k d : ℕ)
    (f : X → Fin k → Fin (2 ^ d)) (cont : (Fin k → Fin (2 ^ d)) → OneSidedProtocol X Y Z)
    (D : ℕ) (hD : ∀ v, (cont v).depth ≤ D) :
    (oneSidedAliceSendVec k d f cont).depth ≤ k * d + D := by
  induction k with
  | zero => simp [oneSidedAliceSendVec, hD]
  | succ k ih =>
      simp only [oneSidedAliceSendVec]
      refine (oneSidedAliceSendBits_depth_le d _ _ (k * d + D) fun _ =>
        ih _ _ (fun _ => hD _)).trans_eq (by ring)

private theorem oneSidedAliceSendVec_rounds_alice_le {X Y Z : Type*} (k d : ℕ)
    (f : X → Fin k → Fin (2 ^ d)) (cont : (Fin k → Fin (2 ^ d)) → OneSidedProtocol X Y Z)
    (r : ℕ) (hr1 : 1 ≤ r) (hr : ∀ v, (cont v).roundsStartingWith .alice ≤ r) :
    (oneSidedAliceSendVec k d f cont).roundsStartingWith .alice ≤ r := by
  induction k with
  | zero => exact hr _
  | succ k ih =>
      exact oneSidedAliceSendBits_rounds_alice_le d _ _ r hr1 fun _ => ih _ _ fun _ => hr _

private noncomputable def graphConnOneRoundProt (n : ℕ) :
    OneSidedProtocol (SimpleGraph (Fin n)) (SimpleGraph (Fin n)) Bool :=
  let d := Nat.clog 2 n
  oneSidedAliceSendVec n d
    (fun gA v => ⟨(compRep gA v).1, lt_of_lt_of_le (compRep gA v).isLt
      (Nat.le_pow_clog (by norm_num) n)⟩)
    fun rep => .bobOut fun gB =>
      @decide ((SimpleGraph.fromRel (fun u v : Fin n => rep u = rep v) ⊔ gB).Connected)
        (Classical.propDecidable _)

private theorem graphConnOneRoundProt_run (n : ℕ) (gA gB : SimpleGraph (Fin n)) :
    (graphConnOneRoundProt n).run gA gB = graphConnFun n gA gB := by
  classical
  simp only [graphConnOneRoundProt, oneSidedAliceSendVec_run, OneSidedProtocol.run_bobOut]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, graphConnFun_eq_true_iff]
  rcases n with _ | n
  · exact iff_of_false (fun h => Fin.elim0 h.nonempty.some) (fun h => Fin.elim0 h.nonempty.some)
  · have : Nonempty (Fin (n + 1)) := ⟨0⟩
    have heq : (fun u v : Fin (n + 1) =>
        (⟨(compRep gA u).1, lt_of_lt_of_le (compRep gA u).isLt
            (Nat.le_pow_clog (by norm_num) (n + 1))⟩ : Fin (2 ^ Nat.clog 2 (n + 1))) =
          ⟨(compRep gA v).1, lt_of_lt_of_le (compRep gA v).isLt
            (Nat.le_pow_clog (by norm_num) (n + 1))⟩) =
        (fun u v : Fin (n + 1) => gA.Reachable u v) := by
      funext u v
      simp only [Fin.ext_iff, ← compRep_eq_iff gA u v]
    rw [heq]
    let H := SimpleGraph.fromRel (fun u v : Fin (n + 1) => gA.Reachable u v) ⊔ gB
    constructor
    · intro h
      refine ⟨fun u v => ?_⟩
      obtain ⟨w⟩ := h.preconnected u v
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
          have hreach : (gA ⊔ gB).Reachable a b := by
            simp only [SimpleGraph.sup_adj, SimpleGraph.fromRel_adj] at hab
            rcases hab with ⟨_, hr | hr⟩ | hb
            · exact hr.mono le_sup_left
            · exact hr.symm.mono le_sup_left
            · exact hb.reachable.mono le_sup_right
          exact hreach.trans ih
    · intro h
      refine ⟨fun u v => ?_⟩
      obtain ⟨w⟩ := h.preconnected u v
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a b c hab _ ih =>
          have hreach : H.Reachable a b := by
            simp only [SimpleGraph.sup_adj] at hab
            rcases hab with ha | hb
            · exact (SimpleGraph.Adj.reachable (by
                simp only [H, SimpleGraph.sup_adj, SimpleGraph.fromRel_adj]
                exact Or.inl ⟨ha.ne, Or.inl ha.reachable⟩))
            · exact (SimpleGraph.Adj.reachable (by
                simp only [H, SimpleGraph.sup_adj]
                exact Or.inr hb))
          exact hreach.trans ih

/-- **1-round deterministic `O(n log n)` upper bound for `Conn_n`**: Alice sends the connected
component representative of each vertex in `n * Nat.clog 2 n` bits, and Bob determines
connectivity. -/
theorem graphConn_one_round_upper (n : ℕ) :
    OneSidedPublicCoin.ecomplexityRoundsFrom .alice 1 0 (graphConnFun n) ≤
      ((n * Nat.clog 2 n : ℕ) : ℕ∞) := by
  have hp : (graphConnOneRoundProt n).run = graphConnFun n := by
    funext gA gB; exact graphConnOneRoundProt_run n gA gB
  have hr : (graphConnOneRoundProt n).roundsStartingWith .alice ≤ 1 :=
    oneSidedAliceSendVec_rounds_alice_le _ _ _ _ 1 le_rfl fun _ => by simp
  have hd : (graphConnOneRoundProt n).depth ≤ n * Nat.clog 2 n :=
    (oneSidedAliceSendVec_depth_le _ _ _ _ 0 fun _ => by simp).trans_eq (add_zero _)
  exact (oneSided_ecomplexityRoundsFrom_le_det .alice 1 le_rfl (graphConnFun n) hp hr).trans
    (by exact_mod_cast hd)

private noncomputable def hamCycleOneRoundProt (n : ℕ) :
    OneSidedProtocol (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) Bool :=
  let d := Nat.clog 2 n
  oneSidedAliceSendVec n d
    (fun σA i => ⟨(σA i).1, lt_of_lt_of_le (σA i).isLt (Nat.le_pow_clog (by norm_num) n)⟩)
    fun aVec => .bobOut fun σB => by
      classical
      exact decide (∀ x y : Fin n, ∃ t : ℕ,
        (((σB : Fin n → Fin n) ∘ fun i =>
          if h : (aVec i).1 < n then ⟨(aVec i).1, h⟩ else i)^[t]) x = y)

private theorem hamCycleOneRoundProt_run (n : ℕ) (σA σB : Equiv.Perm (Fin n)) :
    (hamCycleOneRoundProt n).run σA σB = hamCycleFun n σA σB := by
  classical
  simp only [hamCycleOneRoundProt, oneSidedAliceSendVec_run, OneSidedProtocol.run_bobOut]
  rw [Bool.eq_iff_iff, decide_eq_true_eq, hamCycleFun_eq_true_iff]
  have hfun : (fun i : Fin n => if h : (σA i).1 < n then ⟨(σA i).1, h⟩ else i) =
      (σA : Fin n → Fin n) := by
    funext i
    simp [Fin.eta]
  simp only [hfun]
  have hcomp : ∀ t : ℕ, ∀ x : Fin n,
      ((((σB : Fin n → Fin n) ∘ (σA : Fin n → Fin n))^[t]) x) = ((σB * σA) ^ t) x := by
    intro t x
    induction t generalizing x with
    | zero => simp
    | succ t ih =>
        rw [Function.iterate_succ_apply, pow_succ, Equiv.Perm.mul_apply]
        exact ih (σB (σA x))
  constructor
  · intro h x y
    obtain ⟨t, ht⟩ := h x y
    refine ⟨t, ?_⟩
    simpa [← hcomp t x] using ht
  · intro h x y
    obtain ⟨t, ht⟩ := h x y
    refine ⟨t, ?_⟩
    simpa [hcomp t x] using ht

/-- **1-round deterministic `O(n log n)` upper bound for `HamCycle(n)`**: Alice sends `σA` in
`n * Nat.clog 2 n` bits and Bob decides whether `σB * σA` forms a single Hamiltonian cycle. -/
theorem hamCycle_one_round_upper (n : ℕ) :
    OneSidedPublicCoin.ecomplexityRoundsFrom .alice 1 0 (hamCycleFun n) ≤
      ((n * Nat.clog 2 n : ℕ) : ℕ∞) := by
  have hp : (hamCycleOneRoundProt n).run = hamCycleFun n := by
    funext σA σB; exact hamCycleOneRoundProt_run n σA σB
  have hr : (hamCycleOneRoundProt n).roundsStartingWith .alice ≤ 1 :=
    oneSidedAliceSendVec_rounds_alice_le _ _ _ _ 1 le_rfl fun _ => by simp
  have hd : (hamCycleOneRoundProt n).depth ≤ n * Nat.clog 2 n :=
    (oneSidedAliceSendVec_depth_le _ _ _ _ 0 fun _ => by simp).trans_eq (add_zero _)
  exact (oneSided_ecomplexityRoundsFrom_le_det .alice 1 le_rfl (hamCycleFun n) hp hr).trans
    (by exact_mod_cast hd)

end OneRoundGraph

end Papers.lipics_itcs_2026_110
