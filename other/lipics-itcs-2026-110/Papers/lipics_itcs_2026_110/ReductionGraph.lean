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

import Mathlib.Data.Fintype.Sum

/-!
# Graph Connectivity Reductions and Padding

This module formalizes:
- `hamCycle_le_graphConn`: `HamCycle(N)` reduces to `Conn_{2N}` with zero communication.
- `hamCycle_pad_le` and `graphConn_pad_le`: padding `HamCycle(N)` and `Conn_N` to larger vertex
  counts `M ≥ N`.
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Communication

/-! ### Reduction from `HamCycle(N)` to `Conn_{2N}` -/

section HamToConn

/-- Canonical equivalence `Fin N ⊕ Fin N ≃ Fin (2 * N)`. -/
@[expose] def bipEquiv (N : ℕ) : Fin N ⊕ Fin N ≃ Fin (2 * N) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Alice's edges in `Conn_{2N}` from `σA : Perm (Fin N)`: connect `inl i` to `inr (σA i)`. -/
@[expose] def hamToConnAlice (N : ℕ) (σA : Equiv.Perm (Fin N)) :
    SimpleGraph (Fin (2 * N)) :=
  SimpleGraph.fromRel fun u v =>
    match (bipEquiv N).symm u, (bipEquiv N).symm v with
    | .inl i, .inr j => σA i = j
    | .inr j, .inl i => σA i = j
    | _, _ => False

/-- Bob's edges in `Conn_{2N}` from `σB : Perm (Fin N)`: connect `inr j` to `inl (σB j)`. -/
@[expose] def hamToConnBob (N : ℕ) (σB : Equiv.Perm (Fin N)) :
    SimpleGraph (Fin (2 * N)) :=
  SimpleGraph.fromRel fun u v =>
    match (bipEquiv N).symm u, (bipEquiv N).symm v with
    | .inl i, .inr j => σB j = i
    | .inr j, .inl i => σB j = i
    | _, _ => False

private theorem hamToConn_adj_iff (N : ℕ) (σA σB : Equiv.Perm (Fin N))
    (u v : Fin (2 * N)) :
    (hamToConnAlice N σA ⊔ hamToConnBob N σB).Adj u v ↔
      match (bipEquiv N).symm u, (bipEquiv N).symm v with
      | .inl i, .inr j => σA i = j ∨ σB j = i
      | .inr j, .inl i => σA i = j ∨ σB j = i
      | _, _ => False := by
  simp only [SimpleGraph.sup_adj, hamToConnAlice, hamToConnBob, SimpleGraph.fromRel_adj, ne_eq]
  cases hu : (bipEquiv N).symm u <;> cases hv : (bipEquiv N).symm v
  · simp
  · have hne : u ≠ v := fun heq => by
      have := congrArg (bipEquiv N).symm heq
      simp [hu, hv] at this
    simp [hne]
  · have hne : u ≠ v := fun heq => by
      have := congrArg (bipEquiv N).symm heq
      simp [hu, hv] at this
    simp [hne]
  · simp

private theorem hamToConn_reachable_step (N : ℕ) (σA σB : Equiv.Perm (Fin N)) (x : Fin N) :
    (hamToConnAlice N σA ⊔ hamToConnBob N σB).Reachable
      (bipEquiv N (.inl x)) (bipEquiv N (.inl ((σB * σA) x))) := by
  have h1 : (hamToConnAlice N σA ⊔ hamToConnBob N σB).Adj
      (bipEquiv N (.inl x)) (bipEquiv N (.inr (σA x))) := by
    rw [hamToConn_adj_iff]
    simp
  have h2 : (hamToConnAlice N σA ⊔ hamToConnBob N σB).Adj
      (bipEquiv N (.inr (σA x))) (bipEquiv N (.inl (σB (σA x)))) := by
    rw [hamToConn_adj_iff]
    simp
  exact h1.reachable.trans h2.reachable

private theorem hamToConn_reachable_pow (N : ℕ) (σA σB : Equiv.Perm (Fin N))
    (x : Fin N) (t : ℕ) :
    (hamToConnAlice N σA ⊔ hamToConnBob N σB).Reachable
      (bipEquiv N (.inl x)) (bipEquiv N (.inl (((σB * σA) ^ t) x))) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
      rw [pow_succ, Equiv.Perm.mul_apply]
      exact (hamToConn_reachable_step N σA σB x).trans (ih ((σB * σA) x))

private theorem perm_exists_pow_inv {α : Type*} [Finite α] (τ : Equiv.Perm α) (x : α) :
    ∃ t : ℕ, (τ ^ t) (τ x) = x := by
  let := Fintype.ofFinite α
  have hfin : ∃ m : ℕ, 0 < m ∧ τ ^ m = 1 :=
    ⟨orderOf τ, orderOf_pos τ, pow_orderOf_eq_one τ⟩
  obtain ⟨m, hm, hm1⟩ := hfin
  refine ⟨m - 1, ?_⟩
  have hpow : (τ ^ (m - 1)) (τ x) = (τ ^ m) x := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hm]
  rw [hpow, hm1, Equiv.Perm.one_apply]

private theorem hamToConn_walk_orbit (N : ℕ) (σA σB : Equiv.Perm (Fin N))
    {u v : Fin (2 * N)} (w : (hamToConnAlice N σA ⊔ hamToConnBob N σB).Walk u v) :
    ∃ t : ℕ, match (bipEquiv N).symm u, (bipEquiv N).symm v with
      | .inl x, .inl y => ((σB * σA) ^ t) x = y
      | .inl x, .inr j => σA (((σB * σA) ^ t) x) = j
      | .inr i, .inl y => ((σB * σA) ^ t) (σB i) = y
      | .inr i, .inr j => σA (((σB * σA) ^ t) (σB i)) = j := by
  induction w with
  | nil =>
      cases hu : (bipEquiv N).symm _ with
      | inl x => exact ⟨0, by simp⟩
      | inr i =>
          obtain ⟨t, ht⟩ := perm_exists_pow_inv (σB * σA) (σA⁻¹ i)
          refine ⟨t, ?_⟩
          simpa using congrArg σA ht
  | @cons u w v hadj rest ih =>
      rw [hamToConn_adj_iff] at hadj
      rcases ih with ⟨t, ht⟩
      cases hu : (bipEquiv N).symm u with
      | inl x =>
          cases hw : (bipEquiv N).symm w with
          | inl z => simp [hu, hw] at hadj
          | inr k =>
              rw [hu, hw] at hadj
              rcases hadj with hA | hB
              · cases hv : (bipEquiv N).symm v with
                | inl y =>
                    rw [hw, hv] at ht
                    refine ⟨t + 1, ?_⟩
                    dsimp only
                    simp only [pow_succ, Equiv.Perm.mul_apply, hA]
                    exact ht
                | inr j =>
                    rw [hw, hv] at ht
                    refine ⟨t + 1, ?_⟩
                    dsimp only
                    simp only [pow_succ, Equiv.Perm.mul_apply, hA]
                    exact ht
              · cases hv : (bipEquiv N).symm v with
                | inl y =>
                    rw [hw, hv] at ht
                    exact ⟨t, by simpa [hB] using ht⟩
                | inr j =>
                    rw [hw, hv] at ht
                    exact ⟨t, by simpa [hB] using ht⟩
      | inr i =>
          cases hw : (bipEquiv N).symm w with
          | inr k => simp [hu, hw] at hadj
          | inl z =>
              rw [hu, hw] at hadj
              rcases hadj with hA | hB
              · obtain ⟨s, hs⟩ := perm_exists_pow_inv (σB * σA) z
                have hs' : ((σB * σA) ^ s) (σB i) = z := by
                  have hstep : (σB * σA) z = σB i := by
                    simp [Equiv.Perm.mul_apply, hA]
                  rw [← hstep]
                  exact hs
                cases hv : (bipEquiv N).symm v with
                | inl y =>
                    rw [hw, hv] at ht
                    refine ⟨t + s, ?_⟩
                    dsimp only
                    rw [pow_add, Equiv.Perm.mul_apply, hs', ht]
                | inr j =>
                    rw [hw, hv] at ht
                    refine ⟨t + s, ?_⟩
                    dsimp only
                    rw [pow_add, Equiv.Perm.mul_apply, hs', ht]
              · cases hv : (bipEquiv N).symm v with
                | inl y =>
                    rw [hw, hv] at ht
                    exact ⟨t, by simpa [hB] using ht⟩
                | inr j =>
                    rw [hw, hv] at ht
                    exact ⟨t, by simpa [hB] using ht⟩

theorem graphConn_hamToConn_iff (N : ℕ) (hN : 0 < N) (σA σB : Equiv.Perm (Fin N)) :
    graphConnFun (2 * N) (hamToConnAlice N σA) (hamToConnBob N σB) = hamCycleFun N σA σB := by
  rw [Bool.eq_iff_iff, graphConnFun_eq_true_iff, hamCycleFun_eq_true_iff]
  constructor
  · intro h x y
    have hreach := h (bipEquiv N (.inl x)) (bipEquiv N (.inl y))
    obtain ⟨w⟩ := hreach
    obtain ⟨t, ht⟩ := hamToConn_walk_orbit N σA σB w
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at ht
    exact ⟨t, ht⟩
  · intro h
    have : Nonempty (Fin (2 * N)) := ⟨bipEquiv N (.inl ⟨0, hN⟩)⟩
    refine ⟨fun u v => ?_⟩
    have reach_to_inl : ∀ z : Fin (2 * N), ∃ x : Fin N,
        (hamToConnAlice N σA ⊔ hamToConnBob N σB).Reachable (bipEquiv N (.inl x)) z := by
      intro z
      cases hz : (bipEquiv N).symm z with
      | inl x =>
          have : z = bipEquiv N (.inl x) := by
            rw [← hz, Equiv.apply_symm_apply]
          rw [this]
          exact ⟨x, SimpleGraph.Reachable.refl _⟩
      | inr j =>
          have : z = bipEquiv N (.inr j) := by
            rw [← hz, Equiv.apply_symm_apply]
          rw [this]
          have hadj : (hamToConnAlice N σA ⊔ hamToConnBob N σB).Adj
              (bipEquiv N (.inl (σA⁻¹ j))) (bipEquiv N (.inr j)) := by
            rw [hamToConn_adj_iff]
            simp
          exact ⟨σA⁻¹ j, hadj.reachable⟩
    obtain ⟨x, hx⟩ := reach_to_inl u
    obtain ⟨y, hy⟩ := reach_to_inl v
    obtain ⟨t, ht⟩ := h x y
    have hxy : (hamToConnAlice N σA ⊔ hamToConnBob N σB).Reachable
        (bipEquiv N (.inl x)) (bipEquiv N (.inl y)) := by
      rw [← ht]
      exact hamToConn_reachable_pow N σA σB x t
    exact hx.symm.trans (hxy.trans hy)

/-- `HamCycle(N)` reduces to `Conn_{2N}` with zero extra communication or rounds. -/
theorem hamCycle_le_graphConn (N : ℕ) (hN : 0 < N) (r : ℕ) (ε : ℝ) :
    OneSidedPublicCoin.ecomplexityRounds r ε (hamCycleFun N) ≤
      OneSidedPublicCoin.ecomplexityRounds r ε (graphConnFun (2 * N)) := by
  have hfun : hamCycleFun N =
      fun σA σB => graphConnFun (2 * N) (hamToConnAlice N σA) (hamToConnBob N σB) := by
    funext σA σB
    exact (graphConn_hamToConn_iff N hN σA σB).symm
  rw [hfun]
  exact OneSidedPublicCoin.ecomplexityRounds_comap_le r ε _ _ _

end HamToConn

/-! ### Padding Reductions for `HamCycle` and `GraphConn` -/

section Padding

/-- Pad `σA : Perm (Fin N)` to `Perm (Fin M)` for `N ≤ M` (identity on the extra vertices). -/
@[expose] def padHamAlice (N M : ℕ) (hNM : N ≤ M) (σA : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin M) :=
  let e : Fin N ⊕ Fin (M - N) ≃ Fin M :=
    (Equiv.sumCongr (Equiv.refl (Fin N)) (Equiv.refl (Fin (M - N)))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  e.symm.trans ((Equiv.sumCongr σA (Equiv.refl (Fin (M - N)))).trans e)

/-- Auxiliary permutation on `Fin N ⊕ Fin (M - N)` splicing the padded vertices immediately after
vertex `0 : Fin N` when `M > N`. -/
@[expose] def padHamBobAux (N M : ℕ) (hN : 0 < N) (hdiff : M - N ≠ 0)
    (σB : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N ⊕ Fin (M - N)) :=
  let b0 : Fin N := ⟨0, hN⟩
  { toFun := fun
      | .inl j => if j = b0 then .inr ⟨0, Nat.pos_of_ne_zero hdiff⟩ else .inl (σB j)
      | .inr r => if hr : r.val + 1 < M - N then .inr ⟨r.val + 1, hr⟩ else .inl (σB b0)
    invFun := fun
      | .inl i => if i = σB b0 then .inr ⟨M - N - 1, Nat.sub_lt (Nat.pos_of_ne_zero hdiff)
          zero_lt_one⟩ else .inl (σB.symm i)
      | .inr r => if hr : r.val = 0 then .inl b0 else .inr ⟨r.val - 1, by omega⟩
    left_inv := fun x => by
      rcases x with j | r
      · by_cases hj : j = b0
        · subst hj; simp
        · have hne : σB j ≠ σB b0 := fun h => hj (σB.injective h)
          simp [hj, hne]
      · by_cases hr : r.val + 1 < M - N
        · simp [hr]
        · have hlast : r.val = M - N - 1 := by omega
          have hnot : ¬ (M - N - 1 + 1 < M - N) := by omega
          simp [hnot, hlast, Fin.ext_iff]
    right_inv := fun y => by
      rcases y with i | r
      · by_cases hi : i = σB b0
        · subst hi
          have hnot : ¬ (M - N - 1 + 1 < M - N) := by omega
          simp [hnot]
        · have hne : σB.symm i ≠ b0 := fun h => hi (by rw [← h, σB.apply_symm_apply])
          simp [hi, hne]
      · by_cases hr : r.val = 0
        · simp [hr, Fin.ext_iff]
        · have hlt : r.val - 1 + 1 < M - N := by omega
          simp [hr, Nat.sub_add_cancel (Nat.pos_of_ne_zero hr)] }

/-- Pad `σB : Perm (Fin N)` to `Perm (Fin M)` for `N ≤ M` (`N ≥ 1`), splicing extra vertices
right after `0 : Fin N`. -/
@[expose] def padHamBob (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) (σB : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin M) :=
  let e : Fin N ⊕ Fin (M - N) ≃ Fin M :=
    (Equiv.sumCongr (Equiv.refl (Fin N)) (Equiv.refl (Fin (M - N)))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let τ : Equiv.Perm (Fin N ⊕ Fin (M - N)) :=
    if hdiff : M - N = 0 then
      Equiv.sumCongr σB (Equiv.refl (Fin (M - N)))
    else
      padHamBobAux N M hN hdiff σB
  e.symm.trans (τ.trans e)

theorem hamCycle_pad_iff (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) (σA σB : Equiv.Perm (Fin N)) :
    hamCycleFun M (padHamAlice N M hNM σA) (padHamBob N M hN hNM σB) =
      hamCycleFun N σA σB := by
  classical
  let e : Fin N ⊕ Fin (M - N) ≃ Fin M :=
    (Equiv.sumCongr (Equiv.refl (Fin N)) (Equiv.refl (Fin (M - N)))).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  let b0 : Fin N := ⟨0, hN⟩
  have hprod_conj : ∀ (τ₁ τ₂ : Equiv.Perm (Fin N ⊕ Fin (M - N))),
      (e.symm.trans (τ₂.trans e)) * (e.symm.trans (τ₁.trans e)) =
        e.symm.trans ((τ₂ * τ₁).trans e) := by
    intro τ₁ τ₂
    ext x
    simp
  have hpow_conj : ∀ (τ : Equiv.Perm (Fin N ⊕ Fin (M - N))) (t : ℕ) (x : Fin M),
      ((e.symm.trans (τ.trans e)) ^ t) x = e ((τ ^ t) (e.symm x)) := by
    intro τ t x
    induction t with
    | zero => simp
    | succ t ih => simp [pow_succ', Equiv.Perm.mul_apply, ih]
  by_cases hdiff : M - N = 0
  · rw [Bool.eq_iff_iff, hamCycleFun_eq_true_iff, hamCycleFun_eq_true_iff]
    have hτ : padHamBob N M hN hNM σB =
        e.symm.trans ((Equiv.sumCongr σB (Equiv.refl (Fin (M - N)))).trans e) := by
      simp [padHamBob, hdiff, e]
    have hA : padHamAlice N M hNM σA =
        e.symm.trans ((Equiv.sumCongr σA (Equiv.refl (Fin (M - N)))).trans e) := rfl
    rw [hτ, hA, hprod_conj]
    constructor
    · intro h x y
      obtain ⟨t, ht⟩ := h (e (.inl x)) (e (.inl y))
      refine ⟨t, ?_⟩
      rw [hpow_conj] at ht
      have ht' := e.injective ht
      rw [Equiv.symm_apply_apply] at ht'
      have hpow : ∀ s, ((Equiv.sumCongr σB (Equiv.refl (Fin (M - N))) *
          Equiv.sumCongr σA (Equiv.refl (Fin (M - N)))) ^ s) (.inl x) =
          .inl (((σB * σA) ^ s) x) := by
        intro s
        induction s with
        | zero => rfl
        | succ s ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
            rfl
      rw [hpow] at ht'
      exact Sum.inl.inj ht'
    · intro h x y
      have hx : ∃ x₀, e.symm x = .inl x₀ := by
        cases h0 : e.symm x with
        | inl x0 => exact ⟨x0, rfl⟩
        | inr r => exact Fin.elim0 (r.cast hdiff)
      have hy : ∃ y₀, e.symm y = .inl y₀ := by
        cases h0 : e.symm y with
        | inl y0 => exact ⟨y0, rfl⟩
        | inr r => exact Fin.elim0 (r.cast hdiff)
      obtain ⟨x₀, hx0⟩ := hx
      obtain ⟨y₀, hy0⟩ := hy
      obtain ⟨t, ht⟩ := h x₀ y₀
      refine ⟨t, ?_⟩
      rw [hpow_conj, hx0]
      have hpow : ∀ s, ((Equiv.sumCongr σB (Equiv.refl (Fin (M - N))) *
          Equiv.sumCongr σA (Equiv.refl (Fin (M - N)))) ^ s) (.inl x₀) =
          .inl (((σB * σA) ^ s) x₀) := by
        intro s
        induction s with
        | zero => rfl
        | succ s ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
            rfl
      rw [hpow, ht, ← hy0, Equiv.apply_symm_apply]
  · set τB : Equiv.Perm (Fin N ⊕ Fin (M - N)) := padHamBobAux N M hN hdiff σB
    set τA : Equiv.Perm (Fin N ⊕ Fin (M - N)) :=
      Equiv.sumCongr σA (Equiv.refl (Fin (M - N)))
    have hcomp : padHamBob N M hN hNM σB * padHamAlice N M hNM σA =
        e.symm.trans ((τB * τA).trans e) := by
      have hB : padHamBob N M hN hNM σB = e.symm.trans (τB.trans e) := by
        simp [padHamBob, hdiff, τB, e]
      have hA : padHamAlice N M hNM σA = e.symm.trans (τA.trans e) := rfl
      rw [hB, hA, hprod_conj]
    rw [Bool.eq_iff_iff, hamCycleFun_eq_true_iff, hamCycleFun_eq_true_iff]
    have hstep_inl : ∀ i : Fin N,
        ∃ d : ℕ, 0 < d ∧ ((τB * τA) ^ d) (.inl i) = .inl ((σB * σA) i) ∧
          (∀ r : Fin (M - N), σA i = b0 → ∃ d' : ℕ, ((τB * τA) ^ d') (.inl i) = .inr r) := by
      intro i
      by_cases hi : σA i = b0
      · refine ⟨M - N + 1, by omega, ?_, ?_⟩
        · have hchain : ∀ m (_hm : m ≤ M - N),
              ((τB * τA) ^ m) (.inr ⟨0, Nat.pos_of_ne_zero hdiff⟩) =
                if hlt : m < M - N then .inr ⟨m, hlt⟩ else .inl (σB b0) := by
            intro m _hm
            induction m with
            | zero => simp [Nat.pos_of_ne_zero hdiff]
            | succ m ih =>
                have hm' : m < M - N := by omega
                have ihm := ih (le_of_lt hm')
                rw [dite_eq_left_of_eq_true (eq_true hm')] at ihm
                rw [pow_succ', Equiv.Perm.mul_apply, ihm]
                change τB (τA (.inr ⟨m, hm'⟩)) = _
                have hτA : τA (.inr ⟨m, hm'⟩) = .inr ⟨m, hm'⟩ := rfl
                rw [hτA]
                by_cases hlt : m + 1 < M - N
                · simp [τB, padHamBobAux, hlt]
                · simp [τB, padHamBobAux, b0, hlt]
          have h1 : (τB * τA) (.inl i) = .inr ⟨0, Nat.pos_of_ne_zero hdiff⟩ := by
            change τB (τA (.inl i)) = _
            have hτA : τA (.inl i) = .inl (σA i) := rfl
            rw [hτA, hi]
            simp [τB, padHamBobAux, b0]
          rw [pow_add, pow_one, Equiv.Perm.mul_apply, h1]
          have hchain' := hchain (M - N) le_rfl
          simp only [lt_self_iff_false, dite_false] at hchain'
          simpa [Equiv.Perm.mul_apply, hi] using hchain'
        · intro r _
          have hchain : ∀ m (hm : m < M - N),
              ((τB * τA) ^ (m + 1)) (.inl i) = .inr ⟨m, hm⟩ := by
            intro m hm
            induction m with
            | zero =>
                simp only [zero_add, pow_one, Equiv.Perm.mul_apply]
                have hτA : τA (.inl i) = .inl (σA i) := rfl
                rw [hτA, hi]
                simp [τB, padHamBobAux, b0]
            | succ m ih =>
                have ihm := ih (by omega)
                rw [pow_succ', Equiv.Perm.mul_apply, ihm]
                change τB (τA (.inr ⟨m, by omega⟩)) = _
                have hτA : τA (.inr ⟨m, by omega⟩) = .inr ⟨m, by omega⟩ := rfl
                rw [hτA]
                simp [τB, padHamBobAux, hm]
          exact ⟨r.val + 1, hchain r.val r.isLt⟩
      · refine ⟨1, zero_lt_one, ?_, fun _ h => absurd h hi⟩
        simp [τA, τB, padHamBobAux, b0, hi]
    constructor
    · intro h x y
      have hinl : ∀ t (x₀ : Fin N),
          (∃ x' : Fin N, ((τB * τA) ^ t) (.inl x₀) = .inl x' ∧
            ∃ k : ℕ, ((σB * σA) ^ k) x₀ = x') ∨
          (∃ r : Fin (M - N), ((τB * τA) ^ t) (.inl x₀) = .inr r ∧
            ∃ k : ℕ, ((σB * σA) ^ k) x₀ = σA⁻¹ b0) := by
        intro t x₀
        induction t with
        | zero => exact Or.inl ⟨x₀, rfl, 0, rfl⟩
        | succ t ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih with ⟨x', hx', k, hk⟩ | ⟨r, hr, k, hk⟩
            · rw [hx']
              by_cases hbx : σA x' = b0
              · right
                refine ⟨⟨0, Nat.pos_of_ne_zero hdiff⟩, ?_, k, hk.trans ?_⟩
                · change τB (τA (.inl x')) = _
                  have hτA : τA (.inl x') = .inl (σA x') := rfl
                  rw [hτA, hbx]; simp [τB, padHamBobAux, b0]
                · rw [← hbx]; exact (σA.symm_apply_apply x').symm
              · left
                refine ⟨(σB * σA) x', ?_, k + 1, ?_⟩
                · simp [τA, τB, padHamBobAux, b0, hbx]
                · simp [pow_succ', Equiv.Perm.mul_apply, hk]
            · rw [hr]
              by_cases hr1 : r.val + 1 < M - N
              · right
                refine ⟨⟨r.val + 1, hr1⟩, ?_, k, hk⟩
                change τB (τA (.inr r)) = _
                have hτA : τA (.inr r) = .inr r := rfl
                rw [hτA]; simp [τB, padHamBobAux, hr1]
              · left
                refine ⟨σB b0, ?_, k + 1, ?_⟩
                · change τB (τA (.inr r)) = _
                  have hτA : τA (.inr r) = .inr r := rfl
                  rw [hτA]; simp [τB, padHamBobAux, b0, hr1]
                · simp [pow_succ', Equiv.Perm.mul_apply, hk]
      obtain ⟨t, ht⟩ := h (e (.inl x)) (e (.inl y))
      rw [hcomp, hpow_conj] at ht
      have ht' := e.injective ht
      rw [Equiv.symm_apply_apply] at ht'
      rcases hinl t x with ⟨x', hx', k, hk⟩ | ⟨r, hr, _⟩
      · rw [hx'] at ht'
        have := Sum.inl.inj ht'
        exact ⟨k, hk.trans this⟩
      · rw [hr] at ht'
        cases ht'
    · intro h x y
      have hx_reach_inl : ∀ z : Fin N ⊕ Fin (M - N),
          ∃ i : Fin N, ∃ t : ℕ, ((τB * τA) ^ t) z = .inl i := by
        intro z
        cases z with
        | inl i => exact ⟨i, 0, rfl⟩
        | inr r =>
            have hrem : ∀ m (hm : m < M - N),
                ((τB * τA) ^ (M - N - m)) (.inr ⟨m, hm⟩) = .inl (σB b0) := by
              intro m hm
              have hk : ∀ d, d ≤ M - N - m →
                  ((τB * τA) ^ d) (.inr ⟨m, hm⟩) =
                    if hlt : m + d < M - N then .inr ⟨m + d, hlt⟩ else .inl (σB b0) := by
                intro d hd
                induction d with
                | zero => simp [hm]
                | succ d ih =>
                    have hlt : m + d < M - N := by omega
                    have ihd := ih (by omega)
                    rw [dite_eq_left_of_eq_true (eq_true hlt)] at ihd
                    rw [pow_succ', Equiv.Perm.mul_apply, ihd]
                    change τB (τA (.inr ⟨m + d, hlt⟩)) = _
                    have hτA : τA (.inr ⟨m + d, hlt⟩) = .inr ⟨m + d, hlt⟩ := rfl
                    rw [hτA]
                    by_cases hlt2 : m + d + 1 < M - N
                    · have hlt2' : m + (d + 1) < M - N := by omega
                      simp [τB, padHamBobAux, hlt2', Nat.add_assoc]
                    · have hlt2' : ¬ (m + (d + 1) < M - N) := by omega
                      simp [τB, padHamBobAux, b0, hlt2, hlt2']
              have hres := hk (M - N - m) le_rfl
              have hnot : ¬ (m + (M - N - m) < M - N) := by omega
              simpa [hnot] using hres
            exact ⟨σB b0, M - N - r.val, hrem r.val r.isLt⟩
      have hinl_reach_inl : ∀ i j : Fin N, ∃ t : ℕ, ((τB * τA) ^ t) (.inl i) = .inl j := by
        intro i j
        have hstep_pow : ∀ k (x₀ : Fin N),
            ∃ t : ℕ, ((τB * τA) ^ t) (.inl x₀) = .inl (((σB * σA) ^ k) x₀) := by
          intro k x₀
          induction k with
          | zero => exact ⟨0, rfl⟩
          | succ k ih =>
              obtain ⟨t₁, ht₁⟩ := ih
              obtain ⟨d, _, hd, _⟩ := hstep_inl (((σB * σA) ^ k) x₀)
              refine ⟨d + t₁, ?_⟩
              rw [pow_add, Equiv.Perm.mul_apply, ht₁, hd]
              simp [pow_succ', Equiv.Perm.mul_apply]
        obtain ⟨k, hk⟩ := h i j
        obtain ⟨t, ht⟩ := hstep_pow k i
        exact ⟨t, by simpa [hk] using ht⟩
      have hinl_reach_any : ∀ (i : Fin N) (z : Fin N ⊕ Fin (M - N)),
          ∃ t : ℕ, ((τB * τA) ^ t) (.inl i) = z := by
        intro i z
        cases z with
        | inl j => exact hinl_reach_inl i j
        | inr r =>
            obtain ⟨t₁, ht₁⟩ := hinl_reach_inl i (σA⁻¹ b0)
            obtain ⟨_, _, _, hr⟩ := hstep_inl (σA⁻¹ b0)
            obtain ⟨t₂, ht₂⟩ := hr r (σA.apply_symm_apply b0)
            refine ⟨t₂ + t₁, ?_⟩
            rw [pow_add, Equiv.Perm.mul_apply, ht₁, ht₂]
      obtain ⟨i, t₁, ht₁⟩ := hx_reach_inl (e.symm x)
      obtain ⟨t₂, ht₂⟩ := hinl_reach_any i (e.symm y)
      refine ⟨t₂ + t₁, ?_⟩
      rw [hcomp, hpow_conj, pow_add, Equiv.Perm.mul_apply, ht₁, ht₂, Equiv.apply_symm_apply]

theorem hamCycle_pad_le (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) (r : ℕ) (ε : ℝ) :
    OneSidedPublicCoin.ecomplexityRounds r ε (hamCycleFun N) ≤
      OneSidedPublicCoin.ecomplexityRounds r ε (hamCycleFun M) := by
  have hfun : hamCycleFun N =
      fun σA σB => hamCycleFun M (padHamAlice N M hNM σA) (padHamBob N M hN hNM σB) := by
    funext σA σB
    exact (hamCycle_pad_iff N M hN hNM σA σB).symm
  rw [hfun]
  exact OneSidedPublicCoin.ecomplexityRounds_comap_le r ε _ _ _

/-- Pad Alice's graph `gA` on `Fin N` to `Fin M`. -/
@[expose] def padGraphAlice (N M : ℕ) (gA : SimpleGraph (Fin N)) :
    SimpleGraph (Fin M) :=
  SimpleGraph.fromRel fun u v =>
    if hu : u.val < N then
      if hv : v.val < N then gA.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else False
    else False

/-- Pad Bob's graph `gB` on `Fin N` to `Fin M`, connecting every extra vertex to vertex `0`. -/
@[expose] def padGraphBob (N M : ℕ) (gB : SimpleGraph (Fin N)) :
    SimpleGraph (Fin M) :=
  SimpleGraph.fromRel fun u v =>
    if hu : u.val < N then
      if hv : v.val < N then gB.Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩
      else u.val = 0
    else
      if _hv : v.val < N then v.val = 0
      else False

theorem graphConn_pad_iff (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M)
    (gA gB : SimpleGraph (Fin N)) :
    graphConnFun M (padGraphAlice N M gA) (padGraphBob N M gB) =
      graphConnFun N gA gB := by
  classical
  rw [Bool.eq_iff_iff, graphConnFun_eq_true_iff, graphConnFun_eq_true_iff]
  have hadj_lt : ∀ (u v : Fin M) (hu : u.val < N) (hv : v.val < N),
      (padGraphAlice N M gA ⊔ padGraphBob N M gB).Adj u v ↔
        (gA ⊔ gB).Adj ⟨u.val, hu⟩ ⟨v.val, hv⟩ := by
    intro u v hu hv
    simp only [SimpleGraph.sup_adj, padGraphAlice, padGraphBob, SimpleGraph.fromRel_adj, ne_eq]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · rcases h with h | h
        · simp only [hu, hv, dite_true] at h; left; exact h
        · simp only [hu, hv, dite_true] at h; left; exact h.symm
      · rcases h with h | h
        · simp only [hu, hv, dite_true] at h; right; exact h
        · simp only [hu, hv, dite_true] at h; right; exact h.symm
    · intro h
      have hne : u ≠ v := by
        intro heq; subst heq; exact (gA ⊔ gB).loopless.irrefl _ h
      rcases h with h | h
      · left; exact ⟨hne, Or.inl (by simp [hu, hv, h])⟩
      · right; exact ⟨hne, Or.inl (by simp [hu, hv, h])⟩
  have hadj_extra : ∀ (u : Fin M) (hu : ¬ u.val < N),
      (padGraphAlice N M gA ⊔ padGraphBob N M gB).Adj
        ⟨0, lt_of_lt_of_le hN hNM⟩ u := by
    intro u hu
    simp only [SimpleGraph.sup_adj, padGraphBob, SimpleGraph.fromRel_adj, ne_eq]
    right
    refine ⟨?_, Or.inl (by simp [hN, hu])⟩
    intro heq
    have : u.val = 0 := by simpa using congrArg Fin.val heq.symm
    omega
  constructor
  · intro h
    have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    refine ⟨fun x y => ?_⟩
    let proj : Fin M → Fin N := fun u => if hu : u.val < N then ⟨u.val, hu⟩ else ⟨0, hN⟩
    have hadj_proj : ∀ {u v : Fin M},
        (padGraphAlice N M gA ⊔ padGraphBob N M gB).Adj u v →
          (gA ⊔ gB).Reachable (proj u) (proj v) := by
      intro u v huv
      by_cases hu : u.val < N
      · by_cases hv : v.val < N
        · simpa [proj, hu, hv] using ((hadj_lt u v hu hv).mp huv).reachable
        · have hu0 : u.val = 0 := by
            simp only [SimpleGraph.sup_adj, padGraphAlice, padGraphBob,
              SimpleGraph.fromRel_adj] at huv
            rcases huv with ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩
            · simp only [hu, hv, dite_true, dite_false] at h1
            · simp only [hu, hv, dite_true, dite_false] at h1
            · simp only [hu, hv, dite_true, dite_false] at h1; exact h1
            · simp only [hu, hv, dite_true, dite_false] at h1; exact h1
          have hp : proj u = proj v := by simp [proj, hv, hu0]
          rw [hp]
      · by_cases hv : v.val < N
        · have hv0 : v.val = 0 := by
            simp only [SimpleGraph.sup_adj, padGraphAlice, padGraphBob,
              SimpleGraph.fromRel_adj] at huv
            rcases huv with ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩
            · simp only [hu, hv, dite_true, dite_false] at h1
            · simp only [hu, hv, dite_true, dite_false] at h1
            · simp only [hu, hv, dite_true, dite_false] at h1; exact h1
            · simp only [hu, hv, dite_true, dite_false] at h1; exact h1
          have hp : proj u = proj v := by simp [proj, hu, hv0]
          rw [hp]
        · have hp : proj u = proj v := by simp [proj, hu, hv]
          rw [hp]
    have hreach := h ⟨x.val, lt_of_lt_of_le x.isLt hNM⟩
      ⟨y.val, lt_of_lt_of_le y.isLt hNM⟩
    obtain ⟨w⟩ := hreach
    have hwalk : ∀ {a b : Fin M}
        (w : (padGraphAlice N M gA ⊔ padGraphBob N M gB).Walk a b),
        (gA ⊔ gB).Reachable (proj a) (proj b) := by
      intro a b w
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons a c b hadj _ ih => exact (hadj_proj hadj).trans ih
    have hxy := hwalk w
    simpa [proj, x.isLt, y.isLt] using hxy
  · intro h
    have : Nonempty (Fin M) := ⟨⟨0, lt_of_lt_of_le hN hNM⟩⟩
    refine ⟨fun u v => ?_⟩
    have hlt_reach : ∀ {x y : Fin N}, (gA ⊔ gB).Reachable x y →
        (padGraphAlice N M gA ⊔ padGraphBob N M gB).Reachable
          ⟨x.val, lt_of_lt_of_le x.isLt hNM⟩ ⟨y.val, lt_of_lt_of_le y.isLt hNM⟩ := by
      intro x y hxy
      obtain ⟨w⟩ := hxy
      induction w with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons x z y hxz rest ih =>
          have h1 : (padGraphAlice N M gA ⊔ padGraphBob N M gB).Adj
              ⟨x.val, lt_of_lt_of_le x.isLt hNM⟩ ⟨z.val, lt_of_lt_of_le z.isLt hNM⟩ :=
            (hadj_lt _ _ _ _).mpr hxz
          exact h1.reachable.trans ih
    have h0_to_any : ∀ z : Fin M,
        (padGraphAlice N M gA ⊔ padGraphBob N M gB).Reachable
          ⟨0, lt_of_lt_of_le hN hNM⟩ z := by
      intro z
      by_cases hz : z.val < N
      · exact hlt_reach (h ⟨0, hN⟩ ⟨z.val, hz⟩)
      · exact (hadj_extra z hz).reachable
    exact (h0_to_any u).symm.trans (h0_to_any v)

theorem graphConn_pad_le (N M : ℕ) (hN : 0 < N) (hNM : N ≤ M) (r : ℕ) (ε : ℝ) :
    OneSidedPublicCoin.ecomplexityRounds r ε (graphConnFun N) ≤
      OneSidedPublicCoin.ecomplexityRounds r ε (graphConnFun M) := by
  have hfun : graphConnFun N =
      fun gA gB => graphConnFun M (padGraphAlice N M gA) (padGraphBob N M gB) := by
    funext gA gB
    exact (graphConn_pad_iff N M hN hNM gA gB).symm
  rw [hfun]
  exact OneSidedPublicCoin.ecomplexityRounds_comap_le r ε _ _ _

end Padding

end Papers.lipics_itcs_2026_110
