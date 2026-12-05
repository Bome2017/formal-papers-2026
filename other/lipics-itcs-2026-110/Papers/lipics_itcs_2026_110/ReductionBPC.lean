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

public import Papers.lipics_itcs_2026_110.ReductionGraph

import Mathlib.Tactic.FinCases

/-!
# Pointer Chasing to Hamiltonian Cycle Reduction (`Theorem 7`, `Claim 8`, `Observation 20`)

This module formalizes Section 3 and Appendix C of the paper:
- `observation20`: `Observation 20` (path length `2k + 1` in `G̃'`, generalized to arbitrary
  `k ≥ 1` and layered permutations).
- `claim8_num_orbits`: `Claim 8` (in the unmodified graph `G̃'`, `v_k mod 2 = 0` yields `4`
  orbits and `v_k mod 2 = 1` yields `2` orbits).
- `theorem7_iff`, `bpc_oneSided_le_hamCycle`, `bpc7_three_round_le_hamCycle_two_round`, and
  `bpc7_three_round_le_graphConn_two_round`: `Theorem 7` (`bPC(n, k)` reduces to
  `HamCycle(2 + 2n(k + 1))` for any `4 ∣ n`, `4 ≤ n`, `1 ≤ k`, and to `Conn_{32n+4}` for
  `k = 7`).
-/

public section

namespace Papers.lipics_itcs_2026_110

open Cslib.Communication

section BPCtoHamCycle

/-- Vertex type of `G'` and `G̃'`: 2 special vertices `Sum.inl false` (`A₀^α`/`B₀^α`),
`Sum.inl true` (`A₀^β`/`B₀^β`), and `k + 1` blocks of `2n` copied vertices `Sum.inr (t, s, ℓ)`. -/
abbrev RedVtx (n k : ℕ) : Type := Bool ⊕ (Fin (k + 1) × Bool × Fin n)

/-- Equivalence between `Bool` and `Fin 2`. -/
@[expose] def boolEquivFinTwo : Bool ≃ Fin 2 where
  toFun b := if b then 1 else 0
  invFun i := i.val ≠ 0
  left_inv b := by cases b <;> decide
  right_inv i := by fin_cases i <;> decide

/-- Equivalence between `RedVtx n k` and `Fin (2 + 2 * n * (k + 1))`. -/
@[expose] def redVtxEquiv (n k : ℕ) : RedVtx n k ≃ Fin (2 + 2 * n * (k + 1)) :=
  (Equiv.sumCongr boolEquivFinTwo
    (((Equiv.refl (Fin (k + 1))).prodCongr
      ((boolEquivFinTwo.prodCongr (Equiv.refl (Fin n))).trans finProdFinEquiv)).trans
      finProdFinEquiv)).trans
    (finSumFinEquiv.trans (finCongr (by ring)))

/-- Alice's permutation on `RedVtx n k` for layered pointer chasing `(fA, fB)`. -/
@[expose] def redAlice (n k : ℕ) (_hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) : Equiv.Perm (RedVtx n k) where
  toFun := fun
    | .inl s => .inl s
    | .inr (t, s, ℓ) =>
        if hkpar : k % 2 = 0 then
          if ht1 : t.val < k / 2 then
            .inr (t, s, fA ⟨t.val, by omega⟩ ℓ)
          else if ht2 : t.val = k / 2 then
            .inr (t, s ^^ vertexParity ℓ, ℓ)
          else
            .inr (t, s, (fA ⟨k - t.val, by omega⟩)⁻¹ ℓ)
        else
          if ht1 : t.val < k / 2 then
            .inr (t, s, fA ⟨t.val, by omega⟩ ℓ)
          else if ht2 : t.val = k / 2 then
            let u := fA ⟨t.val, by omega⟩ ℓ
            .inr (t, s ^^ vertexParity u, u)
          else
            .inr (t, s, (fA ⟨k - t.val, by omega⟩)⁻¹ ℓ)
  invFun := fun
    | .inl s => .inl s
    | .inr (t, s, ℓ) =>
        if hkpar : k % 2 = 0 then
          if ht1 : t.val < k / 2 then
            .inr (t, s, (fA ⟨t.val, by omega⟩)⁻¹ ℓ)
          else if ht2 : t.val = k / 2 then
            .inr (t, s ^^ vertexParity ℓ, ℓ)
          else
            .inr (t, s, fA ⟨k - t.val, by omega⟩ ℓ)
        else
          if ht1 : t.val < k / 2 then
            .inr (t, s, (fA ⟨t.val, by omega⟩)⁻¹ ℓ)
          else if ht2 : t.val = k / 2 then
            .inr (t, s ^^ vertexParity ℓ, (fA ⟨t.val, by omega⟩)⁻¹ ℓ)
          else
            .inr (t, s, fA ⟨k - t.val, by omega⟩ ℓ)
  left_inv := fun x => by
    rcases x with s | ⟨t, s, ℓ⟩
    · rfl
    · dsimp only
      by_cases hkpar : k % 2 = 0
      · by_cases ht1 : t.val < k / 2
        · simp [hkpar, ht1]
        · simp only [hkpar, ht1, dite_true, dite_false]
          by_cases ht2 : t.val = k / 2
          · simp [ht2]
          · simp [ht1, ht2]
      · by_cases ht1 : t.val < k / 2
        · simp [hkpar, ht1]
        · simp only [hkpar, ht1, dite_false]
          by_cases ht2 : t.val = k / 2
          · simp [ht2]
          · simp [ht1, ht2]
  right_inv := fun x => by
    rcases x with s | ⟨t, s, ℓ⟩
    · rfl
    · dsimp only
      by_cases hkpar : k % 2 = 0
      · by_cases ht1 : t.val < k / 2
        · simp [hkpar, ht1]
        · simp only [hkpar, ht1, dite_true, dite_false]
          by_cases ht2 : t.val = k / 2
          · simp [ht2]
          · simp [ht1, ht2]
      · by_cases ht1 : t.val < k / 2
        · simp [hkpar, ht1]
        · simp only [hkpar, ht1, dite_false]
          by_cases ht2 : t.val = k / 2
          · simp [ht2]
          · simp [ht1, ht2]

/-- The back-permutation on `Fin n` with fixed point `v₀ = 1` (vertex `2` in `[n]`):
`1` maps to `1`, and `[n] \ {1}` forms a single `(n - 1)`-cycle
`0 → 2 → 3 → ... → (n - 1) → 0`. -/
@[expose] def backCycle (n : ℕ) (hn : 4 ≤ n) : Equiv.Perm (Fin n) where
  toFun ℓ :=
    if ℓ.val = 0 then ⟨2, by omega⟩
    else if ℓ.val = 1 then ⟨1, by omega⟩
    else if h : ℓ.val + 1 < n then ⟨ℓ.val + 1, h⟩
    else ⟨0, by omega⟩
  invFun ℓ :=
    if ℓ.val = 0 then ⟨n - 1, by omega⟩
    else if ℓ.val = 1 then ⟨1, by omega⟩
    else if ℓ.val = 2 then ⟨0, by omega⟩
    else ⟨ℓ.val - 1, by omega⟩
  left_inv ℓ := by
    have hℓ := ℓ.isLt
    ext
    dsimp only
    by_cases h0 : ℓ.val = 0
    · simp [h0]
    · by_cases h1 : ℓ.val = 1
      · simp [h1]
      · by_cases hlt : ℓ.val + 1 < n
        · have hne2 : ℓ.val + 1 ≠ 2 := by omega
          have hne0 : ℓ.val + 1 ≠ 0 := by omega
          have hne1 : ℓ.val + 1 ≠ 1 := by omega
          simp [h0, h1, hlt, hne2]
        · simp [h0, h1, hlt]; omega
  right_inv ℓ := by
    have hℓ := ℓ.isLt
    ext
    dsimp only
    by_cases h0 : ℓ.val = 0
    · have hne0 : n - 1 ≠ 0 := by omega
      have hne1 : n - 1 ≠ 1 := by omega
      have hnot : ¬ (n - 1 + 1 < n) := by omega
      simp [h0, hne0, hne1, hnot]
    · by_cases h1 : ℓ.val = 1
      · simp [h1]
      · by_cases h2 : ℓ.val = 2
        · simp [h2]
        · have hm0 : ℓ.val - 1 ≠ 0 := by omega
          have hm1 : ℓ.val - 1 ≠ 1 := by omega
          have hlt : ℓ.val - 1 + 1 < n := by omega
          simp [h0, h1, h2, hm0, hm1, hlt]; omega

/-- Bob's **unmodified** permutation on `RedVtx n k` (for `Claim 8` on `G̃'`). -/
@[expose] def redBobUnmodified (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) : Equiv.Perm (RedVtx n k) where
  toFun := fun
    | .inl s => .inr (⟨0, by omega⟩, s, ⟨1, by omega⟩)
    | .inr (t, s, ℓ) =>
        if hlast : t.val = k then
          if ℓ.val = 1 then .inl s
          else .inr (⟨0, by omega⟩, s, backCycle n hn ℓ)
        else if hkpar : k % 2 = 0 then
          if ht1 : t.val < k / 2 then
            .inr (⟨t.val + 1, by omega⟩, s, fB ⟨t.val, by omega⟩ ℓ)
          else
            .inr (⟨t.val + 1, by omega⟩, s, (fB ⟨k - 1 - t.val, by omega⟩)⁻¹ ℓ)
        else
          if ht1 : t.val < k / 2 then
            .inr (⟨t.val + 1, by omega⟩, s, fB ⟨t.val, by omega⟩ ℓ)
          else if ht2 : t.val = k / 2 then
            .inr (⟨t.val + 1, by omega⟩, s, ℓ)
          else
            .inr (⟨t.val + 1, by omega⟩, s, (fB ⟨k - 1 - t.val, by omega⟩)⁻¹ ℓ)
  invFun := fun
    | .inl s => .inr (⟨k, by omega⟩, s, ⟨1, by omega⟩)
    | .inr (t, s, ℓ) =>
        if ht0 : t.val = 0 then
          if ℓ.val = 1 then .inl s
          else .inr (⟨k, by omega⟩, s, (backCycle n hn)⁻¹ ℓ)
        else if hkpar : k % 2 = 0 then
          if ht1 : t.val - 1 < k / 2 then
            .inr (⟨t.val - 1, by omega⟩, s, (fB ⟨t.val - 1, by omega⟩)⁻¹ ℓ)
          else
            .inr (⟨t.val - 1, by omega⟩, s, fB ⟨k - t.val, by omega⟩ ℓ)
        else
          if ht1 : t.val - 1 < k / 2 then
            .inr (⟨t.val - 1, by omega⟩, s, (fB ⟨t.val - 1, by omega⟩)⁻¹ ℓ)
          else if ht2 : t.val - 1 = k / 2 then
            .inr (⟨t.val - 1, by omega⟩, s, ℓ)
          else
            .inr (⟨t.val - 1, by omega⟩, s, fB ⟨k - t.val, by omega⟩ ℓ)
  left_inv := fun x => by
    rcases x with s | ⟨t, s, ℓ⟩
    · simp
    · have ht_lt := t.isLt
      dsimp only
      by_cases hlast : t.val = k
      · by_cases h1 : ℓ.val = 1
        · simp [hlast, h1, Fin.ext_iff]
        · have hne1 : (backCycle n hn ℓ).val ≠ 1 := by
            intro heq
            have hbc : backCycle n hn ℓ = ⟨1, by omega⟩ := Fin.ext heq
            have hbc1 : backCycle n hn ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
              ext; simp [backCycle]
            have := (backCycle n hn).injective (hbc.trans hbc1.symm)
            exact h1 (by simpa using congrArg Fin.val this)
          simp [hlast, h1, hne1, Fin.ext_iff]
      · have hne0 : t.val + 1 ≠ 0 := by omega
        have hsub : t.val + 1 - 1 = t.val := by omega
        by_cases hkpar : k % 2 = 0
        · by_cases ht1 : t.val < k / 2
          · simp [hlast, hkpar, ht1, hsub]
          · have hsubk : k - (t.val + 1) = k - 1 - t.val := by omega
            simp [hlast, hkpar, ht1, hsub, hsubk]
        · by_cases ht1 : t.val < k / 2
          · simp [hlast, hkpar, ht1, hsub]
          · simp only [hlast, hkpar, ht1, dite_false]
            by_cases ht2 : t.val = k / 2
            · simp [ht2, Fin.ext_iff]
            · have hsubk : k - (t.val + 1) = k - 1 - t.val := by omega
              simp [ht1, ht2, hsub, hsubk]
  right_inv := fun x => by
    rcases x with s | ⟨t, s, ℓ⟩
    · simp
    · have ht_lt := t.isLt
      dsimp only
      by_cases ht0 : t.val = 0
      · by_cases h1 : ℓ.val = 1
        · simp [ht0, h1, Fin.ext_iff]
        · have hne1 : ((backCycle n hn)⁻¹ ℓ).val ≠ 1 := by
            intro heq
            have hbc : (backCycle n hn)⁻¹ ℓ = ⟨1, by omega⟩ := Fin.ext heq
            have hbc1 : backCycle n hn ⟨1, by omega⟩ = ⟨1, by omega⟩ := by
              ext; simp [backCycle]
            have := congrArg (backCycle n hn) hbc
            have hinv_id : backCycle n hn ((backCycle n hn)⁻¹ ℓ) = ℓ := by simp
            rw [hinv_id, hbc1] at this
            exact h1 (congrArg Fin.val this)
          simp only [ht0, h1, dite_true, ite_false]
          simp only [hne1, ite_false]
          exact congrArg Sum.inr (Prod.ext (Fin.ext ht0.symm) (Prod.ext rfl (by simp)))
      · have hnek : t.val - 1 ≠ k := by omega
        have hadd : t.val - 1 + 1 = t.val := by omega
        by_cases hkpar : k % 2 = 0
        · by_cases ht1 : t.val - 1 < k / 2
          · simp [ht0, hnek, hkpar, ht1, hadd]
          · have hsubk : k - 1 - (t.val - 1) = k - t.val := by omega
            simp [ht0, hnek, hkpar, ht1, hadd, hsubk]
        · by_cases ht1 : t.val - 1 < k / 2
          · simp [ht0, hnek, hkpar, ht1, hadd]
          · simp only [ht0, hkpar, ht1, dite_false]
            by_cases ht2 : t.val - 1 = k / 2
            · have hdiv_ne : k / 2 ≠ k := Nat.ne_of_lt (Nat.div_lt_self hk (by decide))
              simp [ht2, hdiv_ne, Fin.ext_iff]; omega
            · have hsubk : k - 1 - (t.val - 1) = k - t.val := by omega
              simp [hnek, ht1, ht2, hadd, hsubk]

/-- Bob's **modified** permutation on `RedVtx n k` (for `Theorem 7` on `G'`). -/
@[expose] def redBob (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) : Equiv.Perm (RedVtx n k) :=
  Equiv.swap (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩))
    (.inr (⟨0, by omega⟩, false, ⟨1, by omega⟩)) *
    redBobUnmodified n k hn hk fB

private theorem redAlice_inr_gt (n k : ℕ) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n)) (t : Fin (k + 1)) (ht : k / 2 < t.val)
    (s : Bool) (ℓ : Fin n) :
    redAlice n k hk fA (.inr (t, s, ℓ)) =
      .inr (t, s, (fA ⟨k - t.val, by omega⟩)⁻¹ ℓ) := by
  have h1 : ¬ t.val < k / 2 := by omega
  have h2 : t.val ≠ k / 2 := by omega
  by_cases he : k % 2 = 0 <;> simp [redAlice, he, h1, h2]

private theorem redBobUnmodified_inr_ge_even (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (he : k % 2 = 0) (fB : Fin (k / 2) → Equiv.Perm (Fin n))
    (t : Fin (k + 1)) (ht1 : k / 2 ≤ t.val) (ht2 : t.val < k) (s : Bool) (ℓ : Fin n) :
    redBobUnmodified n k hn hk fB (.inr (t, s, ℓ)) =
      .inr (⟨t.val + 1, by omega⟩, s, (fB ⟨k - 1 - t.val, by omega⟩)⁻¹ ℓ) := by
  have h1 : t.val ≠ k := by omega
  have h2 : ¬ t.val < k / 2 := by omega
  simp [redBobUnmodified, h1, he, h2]

private theorem redBobUnmodified_inr_gt_odd (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (he : k % 2 ≠ 0) (fB : Fin (k / 2) → Equiv.Perm (Fin n))
    (t : Fin (k + 1)) (ht1 : k / 2 < t.val) (ht2 : t.val < k) (s : Bool) (ℓ : Fin n) :
    redBobUnmodified n k hn hk fB (.inr (t, s, ℓ)) =
      .inr (⟨t.val + 1, by omega⟩, s, (fB ⟨k - 1 - t.val, by omega⟩)⁻¹ ℓ) := by
  have h1 : t.val ≠ k := by omega
  have h2 : ¬ t.val < k / 2 := by omega
  have h3 : t.val ≠ k / 2 := by omega
  simp [redBobUnmodified, h1, he, h2, h3]

private theorem chaseStep_lt_succ (n k : ℕ) (v₀ : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (t : ℕ) (ht : t < k) :
    chaseStep n k v₀ fA fB (t + 1) =
      if hpar : t % 2 = 0 then
        fA ⟨t / 2, by omega⟩ (chaseStep n k v₀ fA fB t)
      else
        fB ⟨t / 2, by omega⟩ (chaseStep n k v₀ fA fB t) := by
  simp [chaseStep_succ, ht]

private theorem chaseStep_even_inv (n k : ℕ) (i : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (j : ℕ) (hj : 2 * j < k) :
    (fA ⟨j, by omega⟩)⁻¹ (chaseStep n k i fA fB (2 * j + 1)) = chaseStep n k i fA fB (2 * j) := by
  rw [chaseStep_lt_succ _ _ _ _ _ _ hj]
  simp [show (2 * j) % 2 = 0 by omega, show (2 * j) / 2 = j by omega]

private theorem chaseStep_odd_inv (n k : ℕ) (i : Fin n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (j : ℕ) (hj : 2 * j + 1 < k) :
    (fB ⟨j, by omega⟩)⁻¹ (chaseStep n k i fA fB (2 * j + 2)) =
      chaseStep n k i fA fB (2 * j + 1) := by
  rw [show 2 * j + 2 = (2 * j + 1) + 1 by ring, chaseStep_lt_succ _ _ _ _ _ _ hj]
  simp [show (2 * j + 1) % 2 = 1 by omega, show (2 * j + 1) / 2 = j by omega]

/-- Shared forward-and-backward trace along blocks `0 .. k` for any Bob permutation agreeing
with `redBobUnmodified` on blocks `0 .. k - 1`. -/
private theorem trace_to_block_k (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n))
    (τB : Equiv.Perm (RedVtx n k))
    (hB : ∀ t : Fin (k + 1), t.val < k → ∀ s ℓ,
      τB (.inr (t, s, ℓ)) = redBobUnmodified n k hn hk fB (.inr (t, s, ℓ)))
    (s : Bool) (i : Fin n) :
    redAlice n k hk fA (((τB * redAlice n k hk fA) ^ k)
      (.inr (⟨0, by omega⟩, s, i))) =
        .inr (⟨k, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB), i) := by
  have hstep_A_lt : ∀ (t : Fin (k + 1)) (ht : t.val < k / 2) (s₀ : Bool) (x : Fin n),
      redAlice n k hk fA (.inr (t, s₀, x)) = .inr (t, s₀, fA ⟨t.val, by omega⟩ x) := by
    intro t ht s₀ x
    by_cases he : k % 2 = 0 <;> simp [redAlice, he, ht]
  have hstep_B_lt : ∀ (t : Fin (k + 1)) (ht : t.val < k / 2) (s₀ : Bool) (x : Fin n),
      τB (.inr (t, s₀, x)) = .inr (⟨t.val + 1, by omega⟩, s₀, fB ⟨t.val, by omega⟩ x) := by
    intro t ht s₀ x
    have htk : t.val < k := by omega
    rw [hB t htk]
    by_cases he : k % 2 = 0 <;> simp [redBobUnmodified, Nat.ne_of_lt htk, he, ht]
  have hfwd : ∀ t (ht : t ≤ k / 2),
      ((τB * redAlice n k hk fA) ^ t) (.inr (⟨0, by omega⟩, s, i)) =
        .inr (⟨t, by omega⟩, s, chaseStep n k i fA fB (2 * t)) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        have ht' : t < k / 2 := by omega
        have iht := ih (le_of_lt ht')
        conv_lhs =>
          rw [pow_succ', Equiv.Perm.mul_apply, iht, Equiv.Perm.mul_apply,
            hstep_A_lt ⟨t, by omega⟩ ht', hstep_B_lt ⟨t, by omega⟩ ht']
        have hc1 : chaseStep n k i fA fB (2 * t + 1) =
            fA ⟨t, by omega⟩ (chaseStep n k i fA fB (2 * t)) := by
          rw [chaseStep_lt_succ _ _ _ _ _ _ (by omega)]
          simp [show (2 * t) % 2 = 0 by omega, show (2 * t) / 2 = t by omega]
        have hc2 : chaseStep n k i fA fB (2 * (t + 1)) =
            fB ⟨t, by omega⟩ (chaseStep n k i fA fB (2 * t + 1)) := by
          rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring,
            chaseStep_lt_succ _ _ _ _ _ _ (by omega)]
          simp [show (2 * t + 1) % 2 = 1 by omega, show (2 * t + 1) / 2 = t by omega]
        rw [hc2, hc1]
  have hmid := hfwd (k / 2) le_rfl
  have hk_div_lt : k / 2 < k := Nat.div_lt_self hk (by decide)
  by_cases heven : k % 2 = 0
  · have h2m : 2 * (k / 2) = k := by omega
    have hm_pos : 1 ≤ k / 2 := by omega
    rw [h2m] at hmid
    have hcrit : ((τB * redAlice n k hk fA) ^ (k / 2 + 1)) (.inr (⟨0, by omega⟩, s, i)) =
        .inr (⟨k / 2 + 1, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
          chaseStep n k i fA fB (k - 1)) := by
      rw [pow_succ', Equiv.Perm.mul_apply, hmid, Equiv.Perm.mul_apply]
      have hA : redAlice n k hk fA (.inr (⟨k / 2, by omega⟩, s, chaseStep n k i fA fB k)) =
          .inr (⟨k / 2, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
            chaseStep n k i fA fB k) := by
        simp [redAlice, heven, pcFun_eq_chaseStep]
      rw [hA, hB ⟨k / 2, by omega⟩ hk_div_lt,
        redBobUnmodified_inr_ge_even n k hn hk heven fB ⟨k / 2, by omega⟩ le_rfl hk_div_lt]
      have hinv := chaseStep_odd_inv n k i fA fB (k / 2 - 1) (by omega)
      have hsub1 : k - 1 - k / 2 = k / 2 - 1 := by omega
      have hsub2 : 2 * (k / 2 - 1) + 2 = k := by omega
      have hsub3 : 2 * (k / 2 - 1) + 1 = k - 1 := by omega
      rw [congrArg (chaseStep n k i fA fB) hsub2, congrArg (chaseStep n k i fA fB) hsub3] at hinv
      simp [hsub1, hinv]
    have hbwd : ∀ d (hd : 1 ≤ d) (hd2 : d ≤ k / 2),
        ((τB * redAlice n k hk fA) ^ (k / 2 + d)) (.inr (⟨0, by omega⟩, s, i)) =
          .inr (⟨k / 2 + d, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
            chaseStep n k i fA fB (k + 1 - 2 * d)) := by
      intro d hd hd2
      induction d with
      | zero => omega
      | succ d ih =>
          by_cases hd0 : d = 0
          · subst hd0; simpa using hcrit
          · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
            have ihd := ih hd1 (by omega)
            conv_lhs =>
              rw [show k / 2 + (d + 1) = (k / 2 + d) + 1 by ring, pow_succ',
                Equiv.Perm.mul_apply, ihd, Equiv.Perm.mul_apply]
            have hkdl : k / 2 + d < k := by omega
            have hA : redAlice n k hk fA (.inr (⟨k / 2 + d, by omega⟩,
                s ^^ vertexParity (pcFun n k i fA fB),
                chaseStep n k i fA fB (k + 1 - 2 * d))) =
                .inr (⟨k / 2 + d, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
                  chaseStep n k i fA fB (k - 2 * d)) := by
              rw [redAlice_inr_gt n k hk fA ⟨k / 2 + d, by omega⟩ (by dsimp; omega)]
              have hinv := chaseStep_even_inv n k i fA fB (k / 2 - d) (by omega)
              have h1 : k - (k / 2 + d) = k / 2 - d := by omega
              have h2 : 2 * (k / 2 - d) + 1 = k + 1 - 2 * d := by omega
              have h3 : 2 * (k / 2 - d) = k - 2 * d := by omega
              rw [congrArg (chaseStep n k i fA fB) h2,
                congrArg (chaseStep n k i fA fB) h3] at hinv
              simp [h1, hinv]
            rw [hA, hB ⟨k / 2 + d, by omega⟩ hkdl,
              redBobUnmodified_inr_ge_even n k hn hk heven fB ⟨k / 2 + d, by omega⟩
                (by dsimp; omega) hkdl]
            have hinv := chaseStep_odd_inv n k i fA fB (k / 2 - d - 1) (by omega)
            have h1 : k - 1 - (k / 2 + d) = k / 2 - d - 1 := by omega
            have h2 : 2 * (k / 2 - d - 1) + 2 = k - 2 * d := by omega
            have h3 : 2 * (k / 2 - d - 1) + 1 = k + 1 - 2 * (d + 1) := by omega
            rw [congrArg (chaseStep n k i fA fB) h2,
              congrArg (chaseStep n k i fA fB) h3] at hinv
            simp [h1, hinv]; omega
    have hk_eq := hbwd (k / 2) hm_pos le_rfl
    have hk1 : k / 2 + k / 2 = k := by omega
    have hk2 : k + 1 - 2 * (k / 2) = 1 := by omega
    have hk_eq' : ((τB * redAlice n k hk fA) ^ k) (.inr (⟨0, by omega⟩, s, i)) =
        .inr (⟨k, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
          chaseStep n k i fA fB 1) := by
      simp only [hk1, hk2] at hk_eq
      exact hk_eq
    rw [hk_eq', redAlice_inr_gt n k hk fA ⟨k, by omega⟩ (by dsimp; omega)]
    have hc1 : chaseStep n k i fA fB 1 = fA ⟨0, by omega⟩ i := by
      rw [chaseStep_lt_succ _ _ _ _ _ _ hk]
      simp
    simp [hc1]
  · have h2m : 2 * (k / 2) = k - 1 := by omega
    have hmid' : ((τB * redAlice n k hk fA) ^ (k / 2)) (.inr (⟨0, by omega⟩, s, i)) =
        .inr (⟨k / 2, by omega⟩, s, chaseStep n k i fA fB (k - 1)) := by
      simpa [h2m] using hmid
    have hcrit : ((τB * redAlice n k hk fA) ^ (k / 2 + 1)) (.inr (⟨0, by omega⟩, s, i)) =
        .inr (⟨k / 2 + 1, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
          chaseStep n k i fA fB k) := by
      rw [pow_succ', Equiv.Perm.mul_apply, hmid', Equiv.Perm.mul_apply]
      have hA : redAlice n k hk fA (.inr (⟨k / 2, by omega⟩, s,
          chaseStep n k i fA fB (k - 1))) =
          .inr (⟨k / 2, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
            chaseStep n k i fA fB k) := by
        simp only [redAlice, heven, dite_false]
        have hc : chaseStep n k i fA fB ((k - 1) + 1) =
            fA ⟨k / 2, by omega⟩ (chaseStep n k i fA fB (k - 1)) := by
          rw [chaseStep_lt_succ _ _ _ _ _ _ (by omega)]
          simp [show (k - 1) % 2 = 0 by omega, show (k - 1) / 2 = k / 2 by omega]
        have hc' : chaseStep n k i fA fB k =
            fA ⟨k / 2, by omega⟩ (chaseStep n k i fA fB (k - 1)) := by
          simpa [show (k - 1) + 1 = k by omega] using hc
        simp [pcFun_eq_chaseStep, hc']
      rw [hA, hB ⟨k / 2, by omega⟩ hk_div_lt]
      have hne : k / 2 ≠ k := by omega
      simp [redBobUnmodified, hne, heven]
    have hbwd : ∀ d (hd : 1 ≤ d) (hd2 : d ≤ k / 2 + 1),
        ((τB * redAlice n k hk fA) ^ (k / 2 + d)) (.inr (⟨0, by omega⟩, s, i)) =
          .inr (⟨k / 2 + d, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
            chaseStep n k i fA fB (k + 2 - 2 * d)) := by
      intro d hd hd2
      induction d with
      | zero => omega
      | succ d ih =>
          by_cases hd0 : d = 0
          · subst hd0; simpa using hcrit
          · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
            have ihd := ih hd1 (by omega)
            conv_lhs =>
              rw [show k / 2 + (d + 1) = (k / 2 + d) + 1 by ring, pow_succ',
                Equiv.Perm.mul_apply, ihd, Equiv.Perm.mul_apply]
            have hkdl : k / 2 + d < k := by omega
            have hA : redAlice n k hk fA (.inr (⟨k / 2 + d, by omega⟩,
                s ^^ vertexParity (pcFun n k i fA fB),
                chaseStep n k i fA fB (k + 2 - 2 * d))) =
                .inr (⟨k / 2 + d, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
                  chaseStep n k i fA fB (k + 1 - 2 * d)) := by
              rw [redAlice_inr_gt n k hk fA ⟨k / 2 + d, by omega⟩ (by dsimp; omega)]
              have hinv := chaseStep_even_inv n k i fA fB (k / 2 + 1 - d) (by omega)
              have h1 : k - (k / 2 + d) = k / 2 + 1 - d := by omega
              have h2 : 2 * (k / 2 + 1 - d) + 1 = k + 2 - 2 * d := by omega
              have h3 : 2 * (k / 2 + 1 - d) = k + 1 - 2 * d := by omega
              rw [congrArg (chaseStep n k i fA fB) h2,
                congrArg (chaseStep n k i fA fB) h3] at hinv
              simp [h1, hinv]
            rw [hA, hB ⟨k / 2 + d, by omega⟩ hkdl,
              redBobUnmodified_inr_gt_odd n k hn hk heven fB ⟨k / 2 + d, by omega⟩
                (by dsimp; omega) hkdl]
            have hinv := chaseStep_odd_inv n k i fA fB (k / 2 - d) (by omega)
            have h1 : k - 1 - (k / 2 + d) = k / 2 - d := by omega
            have h2 : 2 * (k / 2 - d) + 2 = k + 1 - 2 * d := by omega
            have h3 : 2 * (k / 2 - d) + 1 = k + 2 - 2 * (d + 1) := by omega
            rw [congrArg (chaseStep n k i fA fB) h2,
              congrArg (chaseStep n k i fA fB) h3] at hinv
            simp [h1, hinv]; omega
    have hk_eq := hbwd (k / 2 + 1) (by omega) le_rfl
    have hk1 : k / 2 + (k / 2 + 1) = k := by omega
    have hk2 : k + 2 - 2 * (k / 2 + 1) = 1 := by omega
    have hk_eq' : ((τB * redAlice n k hk fA) ^ k) (.inr (⟨0, by omega⟩, s, i)) =
        .inr (⟨k, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB),
          chaseStep n k i fA fB 1) := by
      simp only [hk1, hk2] at hk_eq
      exact hk_eq
    rw [hk_eq', redAlice_inr_gt n k hk fA ⟨k, by omega⟩ (by dsimp; omega)]
    have hc1 : chaseStep n k i fA fB 1 = fA ⟨0, by omega⟩ i := by
      rw [chaseStep_lt_succ _ _ _ _ _ _ hk]
      simp
    simp [hc1]

/-- **Observation 20**: in the unmodified graph `G̃'`, starting at `A_{1, i}^s` (`inr (0, s, i)`),
following `2k + 1` edges lands at `B_{k+1, i}^{s ^^ parity(v_k(i))}`. -/
theorem observation20 (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) :
    redAlice n k hk fA (((redBobUnmodified n k hn hk fB * redAlice n k hk fA) ^ k)
      (.inr (⟨0, by omega⟩, s, i))) =
        .inr (⟨k, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB), i) :=
  trace_to_block_k n k hn hk fA fB (redBobUnmodified n k hn hk fB)
    (fun _ _ _ _ => rfl) s i

private theorem redBobUnmodified_block_lt (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (t : Fin (k + 1)) (ht : t.val < k)
    (s : Bool) (ℓ : Fin n) :
    ∃ ℓ', redBobUnmodified n k hn hk fB (.inr (t, s, ℓ)) =
      .inr (⟨t.val + 1, by omega⟩, s, ℓ') := by
  have hne : t.val ≠ k := Nat.ne_of_lt ht
  dsimp only [redBobUnmodified, Equiv.coe_fn_mk]
  split_ifs
  · exact absurd ‹_› hne
  · exact absurd ‹_› hne
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

private theorem redBob_agree_lt (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (t : Fin (k + 1)) (ht : t.val < k)
    (s : Bool) (ℓ : Fin n) :
    redBob n k hn hk fB (.inr (t, s, ℓ)) = redBobUnmodified n k hn hk fB (.inr (t, s, ℓ)) := by
  obtain ⟨ℓ', hℓ'⟩ := redBobUnmodified_block_lt n k hn hk fB t ht s ℓ
  simp only [redBob, Equiv.Perm.mul_apply]
  rw [hℓ']
  apply Equiv.swap_apply_of_ne_of_ne <;>
    · intro h
      have hv := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj h)).1
      simp only at hv
      omega

/-- In `G'`, starting at `A_{1, i}^s`, following `2k + 1` edges lands at
`B_{k+1, i}^{s ^^ parity(v_k(i))}`. -/
private theorem trace_to_block_k_modified (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) :
    redAlice n k hk fA (((redBob n k hn hk fB * redAlice n k hk fA) ^ k)
      (.inr (⟨0, by omega⟩, s, i))) =
        .inr (⟨k, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB), i) :=
  trace_to_block_k n k hn hk fA fB (redBob n k hn hk fB)
    (redBob_agree_lt n k hn hk fB) s i

/-- `pcFun n k · fA fB` is a bijection on `Fin n`. -/
private theorem pcFun_bijective (n k : ℕ)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :
    Function.Bijective (fun i => pcFun n k i fA fB) := by
  have hstep : ∀ t, Function.Bijective (fun i => chaseStep n k i fA fB t) := by
    intro t
    induction t with
    | zero => exact Function.bijective_id
    | succ t ih =>
        by_cases ht : t < k
        · by_cases hpar : t % 2 = 0
          · have hfun : (fun i => chaseStep n k i fA fB (t + 1)) =
                (fA ⟨t / 2, by omega⟩) ∘ (fun i => chaseStep n k i fA fB t) := by
              funext i
              rw [chaseStep_lt_succ _ _ _ _ _ _ ht]
              simp [hpar]
            rw [hfun]
            exact (fA ⟨t / 2, by omega⟩).bijective.comp ih
          · have hfun : (fun i => chaseStep n k i fA fB (t + 1)) =
                (fB ⟨t / 2, by omega⟩) ∘ (fun i => chaseStep n k i fA fB t) := by
              funext i
              rw [chaseStep_lt_succ _ _ _ _ _ _ ht]
              simp [hpar]
            rw [hfun]
            exact (fB ⟨t / 2, by omega⟩).bijective.comp ih
        · have hfun : (fun i => chaseStep n k i fA fB (t + 1)) =
              (fun i => chaseStep n k i fA fB t) := by
            funext i; simp [chaseStep_succ, ht]
          rw [hfun]
          exact ih
  exact hstep k

private theorem card_vertexParity_even (n : ℕ) (h4 : 4 ∣ n) :
    Even (Finset.univ.filter (fun i : Fin n => vertexParity i = true)).card := by
  obtain ⟨m, rfl⟩ := h4
  have hcard : (Finset.univ.filter (fun i : Fin (4 * m) => vertexParity i = true)).card =
      2 * m := by
    let emb : Fin (2 * m) ↪ Fin (4 * m) :=
      ⟨fun j => ⟨2 * j.val, by omega⟩, fun j₁ j₂ h => by
        have hv := congrArg Fin.val h
        dsimp at hv
        exact Fin.ext (by omega)⟩
    have heq : Finset.univ.filter (fun i : Fin (4 * m) => vertexParity i = true) =
        (Finset.univ : Finset (Fin (2 * m))).map emb := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, vertexParity_eq, decide_eq_true_eq,
        Finset.mem_map]
      constructor
      · intro hmod
        refine ⟨⟨x / 2, by omega⟩, Fin.ext ?_⟩
        change 2 * (x / 2) = x
        omega
      · rintro ⟨j, hj⟩
        have hv : (emb j).val = x := congrArg Fin.val hj
        change 2 * j.val = x at hv
        omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  rw [hcard]
  exact ⟨m, by ring⟩

private def xorPrefix (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | m + 1 => xorPrefix f m ^^ f m

private theorem xorPrefix_eq_decide_card (f : ℕ → Bool) (m : ℕ) :
    xorPrefix f m =
      decide (((Finset.range m).filter (fun t => f t = true)).card % 2 = 1) := by
  induction m with
  | zero => simp [xorPrefix]
  | succ m ih =>
      rw [xorPrefix, ih, Finset.range_add_one, Finset.filter_insert]
      by_cases hf : f m = true
      · have hnm : m ∉ (Finset.range m).filter (fun t => f t = true) := by simp
        simp only [hf, ite_true, Finset.card_insert_of_notMem hnm]
        rcases Nat.mod_two_eq_zero_or_one
            (((Finset.range m).filter (fun t => f t = true)).card) with h0 | h1
        · simp [h0, Nat.add_mod]
        · simp [h1, Nat.add_mod]
      · simp [hf]

private theorem pow_block_lt (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n))
    (τB : Equiv.Perm (RedVtx n k))
    (hB : ∀ t : Fin (k + 1), t.val < k → ∀ s ℓ,
      τB (.inr (t, s, ℓ)) = redBobUnmodified n k hn hk fB (.inr (t, s, ℓ)))
    (r : ℕ) (hr : r ≤ k) (s : Bool) (i : Fin n) :
    ∃ s' i', ((τB * redAlice n k hk fA) ^ r) (.inr (⟨0, by omega⟩, s, i)) =
      .inr (⟨r, by omega⟩, s', i') := by
  induction r with
  | zero => exact ⟨s, i, rfl⟩
  | succ r ih =>
      obtain ⟨s', i', ihr⟩ := ih (by omega)
      rw [pow_succ', Equiv.Perm.mul_apply, ihr, Equiv.Perm.mul_apply]
      have hA : ∃ s'' i'', redAlice n k hk fA (.inr (⟨r, by omega⟩, s', i')) =
          .inr (⟨r, by omega⟩, s'', i'') := by
        dsimp only [redAlice, Equiv.coe_fn_mk]
        split_ifs <;> exact ⟨_, _, rfl⟩
      obtain ⟨s'', i'', hA⟩ := hA
      rw [hA, hB ⟨r, by omega⟩ (by dsimp; omega)]
      obtain ⟨ℓ', hℓ'⟩ := redBobUnmodified_block_lt n k hn hk fB ⟨r, by omega⟩
        (by dsimp; omega) s'' i''
      exact ⟨s'', ℓ', hℓ'⟩

private theorem pow_k_add_one_unmodified (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) :
    ((redBobUnmodified n k hn hk fB * redAlice n k hk fA) ^ (k + 1))
      (.inr (⟨0, by omega⟩, s, i)) =
        if i.val = 1 then .inl (s ^^ vertexParity (pcFun n k i fA fB))
        else .inr (⟨0, by omega⟩, s ^^ vertexParity (pcFun n k i fA fB), backCycle n hn i) := by
  rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, observation20]
  by_cases hi : i.val = 1 <;> simp [redBobUnmodified, hi]

private theorem pow_k_add_one_modified (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (s : Bool) (i : Fin n) :
    ((redBob n k hn hk fB * redAlice n k hk fA) ^ (k + 1))
      (.inr (⟨0, by omega⟩, s, i)) =
        let s' := s ^^ vertexParity (pcFun n k i fA fB)
        if i.val = 1 then .inl s'
        else if s' = false ∧ i.val = n - 1 then .inr (⟨0, by omega⟩, false, ⟨1, by omega⟩)
        else .inr (⟨0, by omega⟩, s', backCycle n hn i) := by
  rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, trace_to_block_k_modified]
  set s' := s ^^ vertexParity (pcFun n k i fA fB)
  simp only [redBob, Equiv.Perm.mul_apply]
  have hlast : ∀ (b : Bool) (ℓ : Fin n),
      redBobUnmodified n k hn hk fB (.inr (⟨k, by omega⟩, b, ℓ)) =
        if ℓ.val = 1 then .inl b else .inr (⟨0, by omega⟩, b, backCycle n hn ℓ) := by
    intro b ℓ; dsimp only [redBobUnmodified, Equiv.coe_fn_mk]; simp
  rw [hlast]
  by_cases hi1 : i.val = 1
  · simp only [hi1, ite_true]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  · simp only [hi1, ite_false]
    by_cases hs : s' = false
    · by_cases hin : i.val = n - 1
      · have hbc : backCycle n hn i = ⟨0, by omega⟩ := by
          have hn0 : i.val ≠ 0 := by omega
          have hn1 : i.val ≠ 1 := by omega
          have hnlt : ¬ i.val + 1 < n := by omega
          ext; simp [backCycle, hn0, hn1, hnlt]
        simp only [hs, hin, and_self, ite_true, hbc]
        exact Equiv.swap_apply_left _ _
      · have hbc0 : backCycle n hn i ≠ ⟨0, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; have hi_lt := i.isLt
          by_cases hi0 : i.val = 0
          · simp [backCycle, hi0] at hv
          · have hilt : i.val + 1 < n := by omega
            simp [backCycle, hi0, hi1, hilt] at hv
        have hbc1 : backCycle n hn i ≠ ⟨1, by omega⟩ := by
          intro h; have hv := congrArg Fin.val h; have hi_lt := i.isLt
          by_cases hi0 : i.val = 0
          · simp [backCycle, hi0] at hv
          · have hilt : i.val + 1 < n := by omega
            simp [backCycle, hi0, hi1, hilt] at hv
        simp only [hs, hin, and_false, ite_false]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun h => hbc0 (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2)
          (fun h => hbc1 (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).2)
    · have hs' : ¬ (s' = false ∧ i.val = n - 1) := fun h => hs h.1
      simp only [hs', ite_false]
      exact Equiv.swap_apply_of_ne_of_ne
        (fun h => hs (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1)
        (fun h => hs (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj h)).2).1)

private theorem pow_k_add_one_modified_one (n k : ℕ) (hn : 4 ≤ n) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) (s : Bool) :
    ((redBob n k hn hk fB * redAlice n k hk fA) ^ (k + 1))
      (.inr (⟨0, by omega⟩, s, ⟨1, by omega⟩)) =
        .inl (s ^^ vertexParity (pcFun n k ⟨1, by omega⟩ fA fB)) := by
  rw [pow_k_add_one_modified]; simp

/-- Cycle sequence on `Fin n \ {1}` under `backCycle n hn`: `0 → 2 → 3 → ... → (n - 1) → 0`. -/
private def cycleElt (n : ℕ) (hn : 4 ≤ n) (j : ℕ) : Fin n :=
  if hm : j % (n - 1) = 0 then ⟨0, by omega⟩
  else ⟨j % (n - 1) + 1, by have := Nat.mod_lt j (by omega : 0 < n - 1); omega⟩

private theorem cycleElt_zero (n : ℕ) (hn : 4 ≤ n) : cycleElt n hn 0 = ⟨0, by omega⟩ := by
  simp [cycleElt]

private theorem cycleElt_ne_one (n : ℕ) (hn : 4 ≤ n) (j : ℕ) :
    (cycleElt n hn j).val ≠ 1 := by
  simp only [cycleElt, apply_dite Fin.val]
  have hmod_lt := Nat.mod_lt j (by omega : 0 < n - 1)
  split_ifs <;> omega

private theorem cycleElt_succ (n : ℕ) (hn : 4 ≤ n) (j : ℕ) :
    backCycle n hn (cycleElt n hn j) = cycleElt n hn (j + 1) := by
  ext
  simp only [cycleElt, backCycle, apply_dite Fin.val]
  have hmod_lt : j % (n - 1) < n - 1 := Nat.mod_lt _ (by omega)
  have h1mod : 1 % (n - 1) = 1 := Nat.mod_eq_of_lt (by omega)
  by_cases h0 : j % (n - 1) = 0
  · have h1 : (j + 1) % (n - 1) = 1 := by
      rw [Nat.add_mod, h0, Nat.zero_add, h1mod, h1mod]
    simp [h0, h1]
  · by_cases hlast : j % (n - 1) = n - 2
    · have h1 : (j + 1) % (n - 1) = 0 := by
        rw [Nat.add_mod, hlast, h1mod, show n - 2 + 1 = n - 1 by omega, Nat.mod_self]
      have hnot : ¬ (j % (n - 1) + 1 + 1 < n) := by omega
      simp [h0, h1, hnot]
    · have h1 : (j + 1) % (n - 1) = j % (n - 1) + 1 := by
        rw [Nat.add_mod, h1mod, Nat.mod_eq_of_lt (by omega)]
      have hlt : j % (n - 1) + 1 + 1 < n := by omega
      simp [h0, h1, hlt]

private theorem cycleElt_surj (n : ℕ) (hn : 4 ≤ n) (ℓ : Fin n) (hℓ : ℓ.val ≠ 1) :
    ∃ j < n - 1, cycleElt n hn j = ℓ := by
  by_cases h0 : ℓ.val = 0
  · exact ⟨0, by omega, by ext; simp [cycleElt, h0]⟩
  · refine ⟨ℓ.val - 1, by omega, ?_⟩
    have hm : (ℓ.val - 1) % (n - 1) = ℓ.val - 1 := Nat.mod_eq_of_lt (by omega)
    have hne : ℓ.val - 1 ≠ 0 := by omega
    ext
    simp [cycleElt, hm, hne]
    omega

private theorem cycleElt_injOn (n : ℕ) (hn : 4 ≤ n) :
    Set.InjOn (cycleElt n hn) {j : ℕ | j < n - 1} := by
  intro j₁ hj₁ j₂ hj₂ heq
  have := congrArg Fin.val heq
  have hm1 : j₁ % (n - 1) = j₁ := Nat.mod_eq_of_lt hj₁
  have hm2 : j₂ % (n - 1) = j₂ := Nat.mod_eq_of_lt hj₂
  simp only [cycleElt, hm1, hm2, apply_dite Fin.val] at this
  split_ifs at this <;> omega

private theorem xor_cycleElt_all (n k : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :
    let p : Fin n → Bool := fun i => vertexParity (pcFun n k i fA fB)
    xorPrefix (fun j => p (cycleElt n hn j)) (n - 1) = p ⟨1, by omega⟩ := by
  intro p
  rw [xorPrefix_eq_decide_card]
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective (fun i => pcFun n k i fA fB)
    (pcFun_bijective n k fA fB)
  have hπ : ∀ i, π i = pcFun n k i fA fB := fun _ => rfl
  have heven_all : Even (Finset.univ.filter (fun i : Fin n => p i = true)).card := by
    have hbij : (Finset.univ.filter (fun i : Fin n => p i = true)).card =
        (Finset.univ.filter (fun i : Fin n => vertexParity i = true)).card := by
      refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
      · intro i hi
        simpa [p, π] using hi
      · intro i₁ _ i₂ _ h
        exact π.injective h
      · intro j hj
        have hinv : π (π⁻¹ j) = j := by rw [Equiv.Perm.inv_def]; exact π.apply_symm_apply j
        refine ⟨π⁻¹ j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hinv⟩
        dsimp only [p]
        rw [← hπ, hinv]
        exact (Finset.mem_filter.mp hj).2
    rw [hbij]
    exact card_vertexParity_even n h4
  let v1 : Fin n := ⟨1, by omega⟩
  have hcard_eq : ((Finset.range (n - 1)).filter (fun j => p (cycleElt n hn j) = true)).card =
      ((Finset.univ.erase v1).filter (fun i : Fin n => p i = true)).card := by
    refine Finset.card_bij (fun j _ => cycleElt n hn j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, hj.2⟩
      intro heq
      exact cycleElt_ne_one n hn j (congrArg Fin.val heq)
    · intro j₁ hj₁ j₂ hj₂ heq
      exact cycleElt_injOn n hn
        (Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1) heq
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hi
      have hne : i.val ≠ 1 := fun hv => hi.1 (Fin.ext hv)
      obtain ⟨j, hj, hcj⟩ := cycleElt_surj n hn i hne
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, by rw [hcj]; exact hi.2⟩, hcj⟩
  rw [hcard_eq]
  let S := Finset.univ.filter (fun i : Fin n => p i = true)
  have hS_split : ((Finset.univ.erase v1).filter (fun i : Fin n => p i = true)) =
      S.erase v1 := by
    ext i
    simp only [S, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true]
    tauto
  rw [hS_split]
  obtain ⟨m, hm⟩ := heven_all
  change (Finset.univ.filter (fun i : Fin n => p i = true)).card = m + m at hm
  change S.card = m + m at hm
  by_cases hp1 : p v1 = true
  · have hmem : v1 ∈ S := by simp [S, hp1]
    have hcard : (S.erase v1).card + 1 = S.card := Finset.card_erase_add_one hmem
    have hmod : (S.erase v1).card % 2 = 1 := by omega
    change p v1 = true at hp1
    simp [v1, hp1, hmod]
  · have hnmem : v1 ∉ S := by simp [S, hp1]
    have hcard : (S.erase v1).card = S.card := by rw [Finset.erase_eq_of_notMem hnmem]
    have hmod : (S.erase v1).card % 2 = 0 := by omega
    have hp1f : p v1 = false := Bool.eq_false_iff.mpr hp1
    simp [v1, hp1f, hmod]

/-- **Claim 8** (number of cycles / orbits in `G̃'`): `τU` partitions `RedVtx n k` into `2` orbits
when `bpcFun = true` and `4` orbits when `bpcFun = false`. -/
theorem claim8_num_orbits (n k : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :
    let τU := redBobUnmodified n k hn hk fB * redAlice n k hk fA
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers τU) (RedVtx n k)) =
      if bpcFun n k ⟨1, by omega⟩ fA fB then 2 else 4 := by
  classical
  intro τU
  set p : Fin n → Bool := fun i => vertexParity (pcFun n k i fA fB)
  have hU_block : ∀ r (hr : r ≤ k) (s : Bool) (i : Fin n),
      ∃ s' i', (τU ^ r) (.inr (⟨0, by omega⟩, s, i)) =
        .inr (⟨r, by omega⟩, s', i') :=
    pow_block_lt n k hn hk fA fB (redBobUnmodified n k hn hk fB) (fun _ _ _ _ => rfl)
  have hU_inl : ∀ s, τU (.inl s) = .inr (⟨0, by omega⟩, s, ⟨1, by omega⟩) := by
    intro s; simp [τU, redAlice, redBobUnmodified]
  let sSeq : Bool → ℕ → Bool := fun s₀ j =>
    s₀ ^^ xorPrefix (fun t => p (cycleElt n hn t)) j
  have hsSeq_succ : ∀ s₀ j, sSeq s₀ (j + 1) = (sSeq s₀ j ^^ p (cycleElt n hn j)) := by
    intro s₀ j
    dsimp only [sSeq, xorPrefix]
    rw [Bool.xor_assoc]
  have hsSeq_period : ∀ s₀, sSeq s₀ (n - 1) = (s₀ ^^ p ⟨1, by omega⟩) := by
    intro s₀
    simp only [sSeq]
    rw [xor_cycleElt_all n k hn h4 fA fB]
  have hU_walk : ∀ s₀ j,
      (τU ^ ((k + 1) * j)) (.inr (⟨0, by omega⟩, s₀, ⟨0, by omega⟩)) =
        .inr (⟨0, by omega⟩, sSeq s₀ j, cycleElt n hn j) := by
    intro s₀ j
    induction j with
    | zero => simp [sSeq, xorPrefix, cycleElt_zero]
    | succ j ih =>
        rw [Nat.mul_add, Nat.mul_one, add_comm, pow_add, Equiv.Perm.mul_apply, ih,
          pow_k_add_one_unmodified]
        simp [cycleElt_ne_one n hn j, cycleElt_succ, hsSeq_succ, p]
  have hsurj_block : ∀ (t : Fin (k + 1)) (s' : Bool) (ℓ' : Fin n),
      ∃ s₀ i₀, (τU ^ t.val) (.inr (⟨0, by omega⟩, s₀, i₀)) = .inr (t, s', ℓ') := by
    intro t
    let f : Bool × Fin n → Bool × Fin n := fun q =>
      match (τU ^ t.val) (.inr (⟨0, by omega⟩, q.1, q.2)) with
      | .inr (_, s₁, ℓ₁) => (s₁, ℓ₁)
      | .inl _ => (false, ⟨0, by omega⟩)
    have hf_eq : ∀ q : Bool × Fin n,
        (τU ^ t.val) (.inr (⟨0, by omega⟩, q.1, q.2)) = .inr (t, (f q).1, (f q).2) := by
      intro q
      obtain ⟨s₁, ℓ₁, hq⟩ := hU_block t.val (Nat.le_of_lt_succ t.isLt) q.1 q.2
      have ht_eq : (⟨t.val, by omega⟩ : Fin (k + 1)) = t := Fin.ext rfl
      rw [ht_eq] at hq
      dsimp only [f]
      rw [hq]
    have hfinj : Function.Injective f := by
      intro q₁ q₂ heq
      have h1 := hf_eq q₁
      have h2 := hf_eq q₂
      rw [heq, ← h2] at h1
      have h3 := Prod.mk.inj (Prod.mk.inj (Sum.inr.inj ((τU ^ t.val).injective h1))).2
      exact Prod.ext h3.1 h3.2
    have hfbij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
    intro s' ℓ'
    obtain ⟨q, hq⟩ := hfbij.surjective (s', ℓ')
    refine ⟨q.1, q.2, ?_⟩
    rw [hf_eq q, hq]
  have hU_step_inl : ∀ s, (τU ^ (k + 2)) (.inl s) = .inl (s ^^ p ⟨1, by omega⟩) := by
    intro s
    rw [show k + 2 = (k + 1) + 1 by ring, pow_add, pow_one, Equiv.Perm.mul_apply, hU_inl,
      pow_k_add_one_unmodified]
    simp [p]
  have horb_inl_to_inr : ∀ s (r : ℕ), r ≤ k →
      (τU ^ (r + 1)) (.inl s) = (τU ^ r) (.inr (⟨0, by omega⟩, s, ⟨1, by omega⟩)) := by
    intro s r _
    rw [pow_add, pow_one, Equiv.Perm.mul_apply, hU_inl]
  have hmem_orbit_pow : ∀ (a b : RedVtx n k) (m : ℕ),
      (τU ^ m) a = b →
      (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τU) (RedVtx n k)) b =
       Quotient.mk (MulAction.orbitRel (Subgroup.zpowers τU) (RedVtx n k)) a) := by
    intro a b m hm
    apply Quotient.sound
    refine ⟨⟨τU ^ m, m, zpow_natCast τU m⟩, hm⟩
  let Q := MulAction.orbitRel.Quotient (Subgroup.zpowers τU) (RedVtx n k)
  let mk : RedVtx n k → Q := Quotient.mk _
  have hm_pow_block0 : ∀ (s' : Bool) (i' : Fin n),
      (i'.val = 1 →
        mk (.inr (⟨0, by omega⟩, s', i')) = mk (.inl s')) ∧
      (∀ hne : i'.val ≠ 1,
        (∃ s₀, mk (.inr (⟨0, by omega⟩, s', i')) = mk (.inr (⟨0, by omega⟩, s₀, ⟨0, by omega⟩)) ∧
          (p ⟨1, by omega⟩ = false → s₀ = (s' ^^
            xorPrefix (fun t => p (cycleElt n hn t))
              (Classical.choose (cycleElt_surj n hn i' hne)))))) := by
    intro s' i'
    constructor
    · intro hi1
      rw [show i' = ⟨1, by omega⟩ from Fin.ext hi1, ← hU_inl s']
      exact hmem_orbit_pow _ _ 1 (by simp)
    · intro hne
      let j := Classical.choose (cycleElt_surj n hn i' hne)
      have hj : j < n - 1 ∧ cycleElt n hn j = i' :=
        Classical.choose_spec (cycleElt_surj n hn i' hne)
      let s₀ := s' ^^ xorPrefix (fun t => p (cycleElt n hn t)) j
      refine ⟨s₀, ?_, fun _ => rfl⟩
      have hwalk := hU_walk s₀ j
      have hs_eq : sSeq s₀ j = s' := by
        dsimp [sSeq, s₀]; rw [Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      rw [hs_eq, hj.2] at hwalk
      exact hmem_orbit_pow _ _ ((k + 1) * j) hwalk
  have horb_inl_char : ∀ (s₀ : Bool) (t : ℕ),
      ∃ s', (τU ^ t) (.inl s₀) = .inl s' ∨
        (∃ r ≤ k, (τU ^ t) (.inl s₀) = (τU ^ r) (.inr (⟨0, by omega⟩, s', ⟨1, by omega⟩))) := by
    intro s₀ t
    have hq_all : ∀ q : ℕ, ∃ s', (τU ^ ((k + 2) * q)) (.inl s₀) = .inl s' ∧
        (p ⟨1, by omega⟩ = false → s' = s₀) := by
      intro q
      induction q with
      | zero => exact ⟨s₀, rfl, fun _ => rfl⟩
      | succ q ih =>
          obtain ⟨s', hs', hfalse⟩ := ih
          refine ⟨s' ^^ p ⟨1, by omega⟩, ?_, fun hp => by simp [hp, hfalse hp]⟩
          rw [Nat.mul_add, Nat.mul_one, add_comm, pow_add, Equiv.Perm.mul_apply, hs',
            hU_step_inl]
    obtain ⟨q, r, hdiv, hr⟩ : ∃ q r, t = (k + 2) * q + r ∧ r < k + 2 :=
      ⟨t / (k + 2), t % (k + 2), (Nat.div_add_mod t (k + 2)).symm, Nat.mod_lt t (by omega)⟩
    obtain ⟨s', hqs', _⟩ := hq_all q
    refine ⟨s', ?_⟩
    rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hqs']
    by_cases hr0 : r = 0
    · subst hr0; left; rfl
    · right; refine ⟨r - 1, by omega, ?_⟩
      rw [show r = (r - 1) + 1 by omega]; exact horb_inl_to_inr s' (r - 1) (by omega)
  have hpow_z_to_nat : ∀ (τ : Equiv.Perm (RedVtx n k)) (z : ℤ) (a b : RedVtx n k),
      (τ ^ z) a = b → ∃ m : ℕ, (τ ^ m) a = b := by
    intro τ z a b hact
    let M : ℕ := orderOf τ
    have hM : 0 < M := orderOf_pos τ
    have hM1 : τ ^ M = 1 := pow_orderOf_eq_one τ
    let q : ℤ := z % (M : ℤ)
    have hq0 : 0 ≤ q := Int.emod_nonneg z (by exact_mod_cast hM.ne')
    refine ⟨q.toNat, ?_⟩
    have h1 : (q.toNat : ℤ) = q := Int.toNat_of_nonneg hq0
    have hdiv : z = (M : ℤ) * (z / (M : ℤ)) + q := (Int.mul_ediv_add_emod z M).symm
    have heq : τ ^ q.toNat = τ ^ z := by
      rw [← zpow_natCast, h1]
      conv_rhs => rw [hdiv, zpow_add, zpow_mul, zpow_natCast, hM1, one_zpow, one_mul]
    rw [heq]; exact hact
  have hneq_inl_inr : ∀ s₀ s₁,
      mk (.inl s₀) ≠ mk (.inr (⟨0, by omega⟩, s₁, ⟨0, by omega⟩)) := by
    intro s₀ s₁ heq
    obtain ⟨⟨g, z, rfl⟩, hact⟩ := Quotient.exact heq.symm
    change (τU ^ z) (.inl s₀) = .inr (⟨0, by omega⟩, s₁, ⟨0, by omega⟩) at hact
    obtain ⟨m, hm⟩ := hpow_z_to_nat τU z (.inl s₀) (.inr (⟨0, by omega⟩, s₁, ⟨0, by omega⟩)) hact
    obtain ⟨s', hm'⟩ := horb_inl_char s₀ m
    rcases hm' with hm' | ⟨r, hrk, hm'⟩
    · rw [hm] at hm'; cases hm'
    · obtain ⟨s'', i'', hblk⟩ := hU_block r hrk s' ⟨1, by omega⟩
      have hre : .inr (⟨0, by omega⟩, s₁, ⟨0, by omega⟩) =
          (τU ^ r) (.inr (⟨0, by omega⟩, s', ⟨1, by omega⟩)) := hm.symm.trans hm'
      rw [hblk] at hre
      have hr0' : r = 0 := by
        have hv := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj hre)).1
        exact hv.symm
      subst hr0'
      simp only [pow_zero, Equiv.Perm.coe_one, id_eq] at hm'
      rw [hm] at hm'
      have hi01 : (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ :=
        (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hm')).2).2
      have hv := congrArg Fin.val hi01; dsimp only at hv; omega
  by_cases hp1 : p ⟨1, by omega⟩ = true
  · have hbpc : bpcFun n k ⟨1, by omega⟩ fA fB = true := hp1
    simp only [hbpc, ite_true]
    have hinl_eq : mk (.inl true) = mk (.inl false) := by
      have h1 := hU_step_inl false; rw [hp1, Bool.false_xor] at h1
      exact hmem_orbit_pow _ _ (k + 2) h1
    have hinr_eq : mk (.inr (⟨0, by omega⟩, true, ⟨0, by omega⟩)) =
        mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩)) := by
      have h1 := hU_walk false (n - 1)
      rw [hsSeq_period, hp1, Bool.false_xor] at h1
      have hc : cycleElt n hn (n - 1) = ⟨0, by omega⟩ := by ext; simp [cycleElt]
      rw [hc] at h1; exact hmem_orbit_pow _ _ ((k + 1) * (n - 1)) h1
    have hcover : ∀ v : RedVtx n k,
        mk v = mk (.inl false) ∨ mk v = mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩)) := by
      intro v
      rcases v with s | ⟨t, s, ℓ⟩
      · left; cases s <;> [rfl; exact hinl_eq]
      · obtain ⟨s₀, i₀, h0⟩ := hsurj_block t s ℓ
        have hq : mk (.inr (t, s, ℓ)) = mk (.inr (⟨0, by omega⟩, s₀, i₀)) :=
          hmem_orbit_pow _ _ t.val h0
        rw [hq]
        by_cases hi1 : i₀.val = 1
        · left; rw [(hm_pow_block0 s₀ i₀).1 hi1]; cases s₀ <;> [rfl; exact hinl_eq]
        · right; obtain ⟨s₁, hs₁, _⟩ := (hm_pow_block0 s₀ i₀).2 hi1
          rw [hs₁]; cases s₁ <;> [rfl; exact hinr_eq]
    have hneq : mk (.inl false) ≠ mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩)) :=
      hneq_inl_inr false false
    let f2 : Q → Bool := fun q => if q = mk (.inl false) then true else false
    have hf2t : f2 (mk (.inl false)) = true := by simp [f2]
    have hf2f : f2 (mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩))) = false := by
      dsimp only [f2]
      exact ite_eq_right (fun hc => absurd hc (by
        change mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩)) ≠ mk (.inl false)
        exact hneq.symm))
    let e : Q ≃ Bool :=
      { toFun := f2
        invFun := fun
          | true => mk (.inl false)
          | false => mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩))
        left_inv := fun q => by
          induction q using Quotient.inductionOn with
          | h v =>
              change (match f2 (mk v) with
                | true => mk (.inl false)
                | false => mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩))) = mk v
              rcases hcover v with h | h <;> rw [h]
              · rw [hf2t]
              · rw [hf2f]
        right_inv := fun b => by cases b <;> [exact hf2f; exact hf2t] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  · have hp1f : p ⟨1, by omega⟩ = false := Bool.eq_false_iff.mpr hp1
    have hbpc : bpcFun n k ⟨1, by omega⟩ fA fB = false := hp1f
    simp only [hbpc, Bool.false_eq_true, ite_false]
    have horb_inl_false : ∀ (s₀ : Bool) (t : ℕ),
        ∃ r, (τU ^ t) (.inl s₀) = .inl s₀ ∨
          (r ≤ k ∧ (τU ^ t) (.inl s₀) = (τU ^ r) (.inr (⟨0, by omega⟩, s₀, ⟨1, by omega⟩))) := by
      intro s₀ t
      have hq_all : ∀ q : ℕ, (τU ^ ((k + 2) * q)) (.inl s₀) = .inl s₀ := by
        intro q
        induction q with
        | zero => rfl
        | succ q ih =>
            rw [Nat.mul_add, Nat.mul_one, add_comm, pow_add, Equiv.Perm.mul_apply, ih,
              hU_step_inl, hp1f, Bool.xor_false]
      obtain ⟨q, r, hdiv, hr⟩ : ∃ q r, t = (k + 2) * q + r ∧ r < k + 2 :=
        ⟨t / (k + 2), t % (k + 2), (Nat.div_add_mod t (k + 2)).symm, Nat.mod_lt t (by omega)⟩
      rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hq_all q]
      by_cases hr0 : r = 0
      · subst hr0; exact ⟨0, Or.inl rfl⟩
      · refine ⟨r - 1, Or.inr ⟨by omega, ?_⟩⟩
        rw [show r = (r - 1) + 1 by omega]; exact horb_inl_to_inr s₀ (r - 1) (by omega)
    have hneq_inl : mk (.inl false) ≠ mk (.inl true) := by
      intro heq
      obtain ⟨⟨g, z, rfl⟩, hact⟩ := Quotient.exact heq.symm
      change (τU ^ z) (.inl false) = .inl true at hact
      obtain ⟨m, hm⟩ := hpow_z_to_nat τU z (.inl false) (.inl true) hact
      obtain ⟨r, hm'⟩ := horb_inl_false false m
      rcases hm' with hm' | ⟨_, hm'⟩
      · rw [hm] at hm'; cases hm'
      · rw [hm] at hm'
        obtain ⟨s'', i'', hblk⟩ := hU_block r (by omega) false ⟨1, by omega⟩
        rw [hblk] at hm'; cases hm'
    have hneq_inr : mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩)) ≠
        mk (.inr (⟨0, by omega⟩, true, ⟨0, by omega⟩)) := by
      intro heq
      obtain ⟨⟨g, z, rfl⟩, hact⟩ := Quotient.exact heq.symm
      change (τU ^ z) (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩)) =
        .inr (⟨0, by omega⟩, true, ⟨0, by omega⟩) at hact
      obtain ⟨m, hm⟩ := hpow_z_to_nat τU z (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩))
        (.inr (⟨0, by omega⟩, true, ⟨0, by omega⟩)) hact
      obtain ⟨q, r, hdiv, hr⟩ : ∃ q r, m = (k + 1) * q + r ∧ r < k + 1 :=
        ⟨m / (k + 1), m % (k + 1), (Nat.div_add_mod m (k + 1)).symm, Nat.mod_lt m (by omega)⟩
      rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hU_walk] at hm
      have hs_period : ∀ j, sSeq false (j + (n - 1)) = sSeq false j := by
        intro j
        induction j with
        | zero => simp [hsSeq_period, hp1f, sSeq, xorPrefix]
        | succ j ih =>
            rw [Nat.add_assoc, Nat.add_comm 1 (n - 1), ← Nat.add_assoc, hsSeq_succ,
              hsSeq_succ, ih]
            have hc : cycleElt n hn (j + (n - 1)) = cycleElt n hn j := by simp [cycleElt]
            rw [hc]
      have hs_mod : ∀ j, sSeq false j = sSeq false (j % (n - 1)) := by
        intro j
        have hdiv' : j = j % (n - 1) + (n - 1) * (j / (n - 1)) := by
          rw [add_comm]; exact (Nat.div_add_mod j (n - 1)).symm
        conv_lhs => rw [hdiv']
        induction (j / (n - 1)) with
        | zero => simp
        | succ t ih => rw [Nat.mul_add, Nat.mul_one, ← add_assoc, hs_period, ih]
      obtain ⟨s'', i'', hblk⟩ := hU_block r (by omega) (sSeq false q) (cycleElt n hn q)
      have hm_blk := hblk.symm.trans hm
      have hr0 : r = 0 := congrArg Fin.val (Prod.mk.inj (Sum.inr.inj hm_blk)).1
      subst hr0
      rw [pow_zero, Equiv.Perm.coe_one, id_eq] at hm
      have hc0 : cycleElt n hn q = ⟨0, by omega⟩ :=
        (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hm)).2).2
      have hqm : q % (n - 1) = 0 := by
        dsimp [cycleElt] at hc0
        split_ifs at hc0 with hmod
        · exact hmod
        · have hv := congrArg Fin.val hc0
          dsimp only at hv
          have hmod_lt := Nat.mod_lt q (by omega : 0 < n - 1)
          omega
      have hs_false : sSeq false q = false := by rw [hs_mod, hqm]; rfl
      have hs_eq : sSeq false q = true := (Prod.mk.inj (Prod.mk.inj (Sum.inr.inj hm)).2).1
      rw [hs_false] at hs_eq; cases hs_eq
    have hcover : ∀ v : RedVtx n k,
        mk v = mk (.inl false) ∨ mk v = mk (.inl true) ∨
        mk v = mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩)) ∨
        mk v = mk (.inr (⟨0, by omega⟩, true, ⟨0, by omega⟩)) := by
      intro v
      rcases v with s | ⟨t, s, ℓ⟩
      · cases s <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
      · obtain ⟨s₀, i₀, h0⟩ := hsurj_block t s ℓ
        have hq : mk (.inr (t, s, ℓ)) = mk (.inr (⟨0, by omega⟩, s₀, i₀)) :=
          hmem_orbit_pow _ _ t.val h0
        rw [hq]
        by_cases hi1 : i₀.val = 1
        · rw [(hm_pow_block0 s₀ i₀).1 hi1]
          cases s₀ <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
        · obtain ⟨s₁, hs₁, _⟩ := (hm_pow_block0 s₀ i₀).2 hi1; rw [hs₁]
          cases s₁ <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
    let q0 := mk (.inl false); let q1 := mk (.inl true)
    let q2 := mk (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩))
    let q3 := mk (.inr (⟨0, by omega⟩, true, ⟨0, by omega⟩))
    have h01 : q0 ≠ q1 := hneq_inl
    have h02 : q0 ≠ q2 := hneq_inl_inr false false
    have h03 : q0 ≠ q3 := hneq_inl_inr false true
    have h12 : q1 ≠ q2 := hneq_inl_inr true false
    have h13 : q1 ≠ q3 := hneq_inl_inr true true
    have h23 : q2 ≠ q3 := hneq_inr
    let f4 : Q → Fin 4 := fun q =>
      if q = q0 then 0 else if q = q1 then 1 else if q = q2 then 2 else 3
    have hf0 : f4 q0 = 0 := by simp [f4]
    have hf1 : f4 q1 = 1 := by simp [f4, h01.symm]
    have hf2 : f4 q2 = 2 := by simp [f4, h02.symm, h12.symm]
    have hf3 : f4 q3 = 3 := by simp [f4, h03.symm, h13.symm, h23.symm]
    let e : Q ≃ Fin 4 :=
      { toFun := f4
        invFun := fun | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3
        left_inv := fun q => by
          induction q using Quotient.inductionOn with
          | h v =>
              change (match f4 (mk v) with | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3) = mk v
              rcases hcover v with h | h | h | h <;> rw [h]
              · rw [hf0]
              · rw [hf1]
              · rw [hf2]
              · rw [hf3]
        right_inv := fun i => by fin_cases i <;> [exact hf0; exact hf1; exact hf2; exact hf3] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- **Theorem 7** (correctness of the reduction on `G'`): the conjugated permutations on
`Fin (2 + 2 * n * (k + 1))` form a Hamiltonian cycle iff `bpcFun n k ⟨1, _⟩ fA fB = true`. -/
theorem theorem7_iff (n k : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (hk : 1 ≤ k)
    (fA : Fin ((k + 1) / 2) → Equiv.Perm (Fin n))
    (fB : Fin (k / 2) → Equiv.Perm (Fin n)) :
    let e := redVtxEquiv n k
    let σA' := e.symm.trans ((redAlice n k hk fA).trans e)
    let σB' := e.symm.trans ((redBob n k hn hk fB).trans e)
    hamCycleFun (2 + 2 * n * (k + 1)) σA' σB' = bpcFun n k ⟨1, by omega⟩ fA fB := by
  classical
  intro e σA' σB'
  let τ := redBob n k hn hk fB * redAlice n k hk fA
  have hcomp : σB' * σA' = e.symm.trans (τ.trans e) := by ext x; simp [σA', σB', τ]
  have hpow_conj : ∀ (t : ℕ) (x : Fin (2 + 2 * n * (k + 1))),
      ((σB' * σA') ^ t) x = e ((τ ^ t) (e.symm x)) := by
    intro t x
    induction t with
    | zero => simp
    | succ t ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hcomp]; simp [pow_succ']
  have hham_iff : hamCycleFun (2 + 2 * n * (k + 1)) σA' σB' = true ↔
      ∀ u v : RedVtx n k, ∃ t : ℕ, (τ ^ t) u = v := by
    rw [hamCycleFun_eq_true_iff]
    constructor
    · intro h u v
      obtain ⟨t, ht⟩ := h (e u) (e v)
      rw [hpow_conj, Equiv.symm_apply_apply] at ht
      exact ⟨t, e.injective ht⟩
    · intro h x y
      obtain ⟨t, ht⟩ := h (e.symm x) (e.symm y)
      exact ⟨t, by rw [hpow_conj, ht, Equiv.apply_symm_apply]⟩
  set p : Fin n → Bool := fun i => vertexParity (pcFun n k i fA fB)
  have hblock : ∀ r (hr : r ≤ k) (s : Bool) (i : Fin n),
      ∃ s' i', (τ ^ r) (.inr (⟨0, by omega⟩, s, i)) = .inr (⟨r, by omega⟩, s', i') :=
    pow_block_lt n k hn hk fA fB (redBob n k hn hk fB) (redBob_agree_lt n k hn hk fB)
  have hτ_inl_false : τ (.inl false) = .inr (⟨0, by omega⟩, false, ⟨0, by omega⟩) := by
    simp [τ, redAlice, redBob, redBobUnmodified]
  have hτ_inl_true : τ (.inl true) = .inr (⟨0, by omega⟩, true, ⟨1, by omega⟩) := by
    have hU : (redBobUnmodified n k hn hk fB * redAlice n k hk fA) (.inl true) =
        .inr (⟨0, by omega⟩, true, ⟨1, by omega⟩) := by simp [redAlice, redBobUnmodified]
    have hassoc : τ (.inl true) =
        (Equiv.swap (.inr (⟨0, by omega⟩, false, ⟨0, by omega⟩))
          (.inr (⟨0, by omega⟩, false, ⟨1, by omega⟩)))
          ((redBobUnmodified n k hn hk fB * redAlice n k hk fA) (.inl true)) := by
      simp only [τ, redBob, mul_assoc, Equiv.Perm.mul_apply]
    rw [hassoc, hU]
    exact Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
  by_cases hp1 : p ⟨1, by omega⟩ = true
  · have hbpc : bpcFun n k ⟨1, by omega⟩ fA fB = true := hp1
    rw [hbpc, hham_iff]
    let v₀ : RedVtx n k := .inr (⟨0, by omega⟩, false, ⟨0, by omega⟩)
    let sSeq : ℕ → Bool := fun j => xorPrefix (fun t => p (cycleElt n hn t)) j
    have hsSeq_succ : ∀ j, sSeq (j + 1) = (sSeq j ^^ p (cycleElt n hn j)) := fun _ => rfl
    have hsSeq_period : sSeq (n - 1) = true := by
      change xorPrefix (fun t => p (cycleElt n hn t)) (n - 1) = true
      rw [xor_cycleElt_all n k hn h4 fA fB]
      exact hp1
    have hsSeq_shift : ∀ j, sSeq (j + (n - 1)) = !sSeq j := by
      intro j
      induction j with
      | zero => simp [hsSeq_period, sSeq, xorPrefix]
      | succ j ih =>
          rw [Nat.add_assoc, Nat.add_comm 1 (n - 1), ← Nat.add_assoc, hsSeq_succ, hsSeq_succ, ih]
          have hc : cycleElt n hn (j + (n - 1)) = cycleElt n hn j := by simp [cycleElt]
          rw [hc]
          cases sSeq j <;> cases p (cycleElt n hn j) <;> rfl
    have hwalk : ∀ j ≤ 2 * (n - 1) - 1,
        (τ ^ ((k + 1) * j)) v₀ = .inr (⟨0, by omega⟩, sSeq j, cycleElt n hn j) := by
      intro j hj
      induction j with
      | zero => simp [v₀, sSeq, xorPrefix, cycleElt_zero]
      | succ j ih =>
          have ihj := ih (by omega)
          rw [Nat.mul_add, Nat.mul_one, add_comm, pow_add, Equiv.Perm.mul_apply, ihj,
            pow_k_add_one_modified]
          dsimp only
          have hnot_last : ¬ ((sSeq j ^^ p (cycleElt n hn j)) = false ∧
              (cycleElt n hn j).val = n - 1) := by
            rintro ⟨hsf, hcn⟩
            have hj_mod : j % (n - 1) = n - 2 := by
              dsimp [cycleElt] at hcn
              split_ifs at hcn with hm
              · exact absurd hcn (by dsimp; omega)
              · have := Nat.mod_lt j (by omega : 0 < n - 1); dsimp at hcn; omega
            have hj_eq : j = n - 2 := by
              have hdiv := Nat.div_add_mod j (n - 1)
              rw [hj_mod] at hdiv
              by_cases hq : 1 ≤ j / (n - 1)
              · have hmul : n - 1 ≤ (n - 1) * (j / (n - 1)) := Nat.le_mul_of_pos_right _ hq
                omega
              · have : j / (n - 1) = 0 := Nat.lt_one_iff.mp (not_le.mp hq)
                rw [this, mul_zero, zero_add] at hdiv; exact hdiv.symm
            subst hj_eq
            have hs_true : (sSeq (n - 2) ^^ p (cycleElt n hn (n - 2))) = true := by
              rw [← hsSeq_succ, show n - 2 + 1 = n - 1 by omega, hsSeq_period]
            rw [hs_true] at hsf; cases hsf
          dsimp only [p] at hnot_last
          rw [ite_eq_right (fun h => absurd h (cycleElt_ne_one n hn j)),
            ite_eq_right (fun h => absurd h hnot_last), cycleElt_succ, hsSeq_succ]
    have hreach_0_all : ∀ (s : Bool) (i : Fin n),
        ∃ t : ℕ, (τ ^ t) v₀ = .inr (⟨0, by omega⟩, s, i) := by
      have h0_1false : ∃ t : ℕ, (τ ^ t) v₀ = .inr (⟨0, by omega⟩, false, ⟨1, by omega⟩) := by
        have hw := hwalk (2 * (n - 1) - 1) le_rfl
        refine ⟨(k + 1) * (2 * (n - 1)), ?_⟩
        rw [show 2 * (n - 1) = (2 * (n - 1) - 1) + 1 by omega, Nat.mul_add, Nat.mul_one,
          add_comm, pow_add, Equiv.Perm.mul_apply, hw, pow_k_add_one_modified]
        dsimp only
        have hlast_val : (cycleElt n hn (2 * (n - 1) - 1)).val = n - 1 := by
          have hm : (2 * (n - 1) - 1) % (n - 1) = n - 2 := by
            rw [show 2 * (n - 1) - 1 = (n - 1) + (n - 2) by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          have hne : n - 2 ≠ 0 := by omega
          simp [cycleElt, hm, hne]; omega
        have hs_false :
            (sSeq (2 * (n - 1) - 1) ^^ p (cycleElt n hn (2 * (n - 1) - 1))) = false := by
          rw [← hsSeq_succ, show 2 * (n - 1) - 1 + 1 = (n - 1) + (n - 1) by omega,
            hsSeq_shift, hsSeq_period]; rfl
        split_ifs with hc1 hc2
        · exact absurd hc1 (cycleElt_ne_one n hn _)
        · rfl
        · exact absurd ⟨hs_false, hlast_val⟩ hc2
      have h0_inl_true : ∃ t : ℕ, (τ ^ t) v₀ = .inl true := by
        obtain ⟨t, ht⟩ := h0_1false
        refine ⟨(k + 1) + t, ?_⟩
        rw [pow_add, Equiv.Perm.mul_apply, ht, pow_k_add_one_modified_one]
        simp [hp1, p]
      have h0_1true : ∃ t : ℕ, (τ ^ t) v₀ = .inr (⟨0, by omega⟩, true, ⟨1, by omega⟩) := by
        obtain ⟨t, ht⟩ := h0_inl_true
        exact ⟨t + 1, by rw [pow_succ', Equiv.Perm.mul_apply, ht, hτ_inl_true]⟩
      intro s i
      by_cases hi1 : i.val = 1
      · have hi_eq : i = ⟨1, by omega⟩ := Fin.ext hi1
        rw [hi_eq]; cases s <;> [exact h0_1false; exact h0_1true]
      · obtain ⟨j, hj, hcj⟩ := cycleElt_surj n hn i hi1
        by_cases hs : s = sSeq j
        · exact ⟨(k + 1) * j, by rw [hwalk j (by omega), hs, hcj]⟩
        · refine ⟨(k + 1) * (j + (n - 1)), ?_⟩
          have hc' : cycleElt n hn (j + (n - 1)) = i := by
            simpa [cycleElt, Nat.add_mod] using hcj
          have hs' : sSeq (j + (n - 1)) = s := by
            rw [hsSeq_shift]; cases s <;> cases hss : sSeq j <;> simp_all
          rw [hwalk (j + (n - 1)) (by omega), hs', hc']
    have hreach_all : ∀ v : RedVtx n k, ∃ t : ℕ, (τ ^ t) v₀ = v := by
      intro v
      rcases v with s | ⟨t, s, ℓ⟩
      · cases s
        · obtain ⟨t₁, ht₁⟩ := hreach_0_all true ⟨1, by omega⟩
          refine ⟨(k + 1) + t₁, ?_⟩
          rw [pow_add, Equiv.Perm.mul_apply, ht₁, pow_k_add_one_modified_one]
          simp [hp1, p]
        · obtain ⟨t₁, ht₁⟩ := hreach_0_all false ⟨1, by omega⟩
          refine ⟨(k + 1) + t₁, ?_⟩
          rw [pow_add, Equiv.Perm.mul_apply, ht₁, pow_k_add_one_modified_one]
          simp [hp1, p]
      · let f : Bool × Fin n → Bool × Fin n := fun q =>
          match (τ ^ t.val) (.inr (⟨0, by omega⟩, q.1, q.2)) with
          | .inr (_, s₁, ℓ₁) => (s₁, ℓ₁)
          | .inl _ => (false, ⟨0, by omega⟩)
        have hf_eq : ∀ q : Bool × Fin n,
            (τ ^ t.val) (.inr (⟨0, by omega⟩, q.1, q.2)) = .inr (t, (f q).1, (f q).2) := by
          intro q
          obtain ⟨s₁, ℓ₁, hq⟩ := hblock t.val (Nat.le_of_lt_succ t.isLt) q.1 q.2
          have ht_eq : (⟨t.val, by omega⟩ : Fin (k + 1)) = t := Fin.ext rfl
          rw [ht_eq] at hq; dsimp only [f]; rw [hq]
        have hfinj : Function.Injective f := by
          intro q₁ q₂ heq
          have h1 := hf_eq q₁; have h2 := hf_eq q₂
          rw [heq, ← h2] at h1
          have h3 := Prod.mk.inj (Prod.mk.inj (Sum.inr.inj ((τ ^ t.val).injective h1))).2
          exact Prod.ext h3.1 h3.2
        have hfbij : Function.Bijective f :=
          (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, rfl⟩
        obtain ⟨q, hq⟩ := hfbij.surjective (s, ℓ)
        obtain ⟨t₀, ht₀⟩ := hreach_0_all q.1 q.2
        exact ⟨t.val + t₀, by rw [pow_add, Equiv.Perm.mul_apply, ht₀, hf_eq q, hq]⟩
    intro u v
    obtain ⟨tu, htu⟩ := hreach_all u
    obtain ⟨tv, htv⟩ := hreach_all v
    let M : ℕ := orderOf τ
    have hM : 0 < M := orderOf_pos τ
    have hM1 : τ ^ M = 1 := pow_orderOf_eq_one τ
    let m := tv + (M - (tu % M))
    refine ⟨m, ?_⟩
    have htu_pow : (τ ^ tu) = τ ^ (tu % M) := by
      conv_lhs => rw [← Nat.div_add_mod tu M, add_comm, pow_add, pow_mul, hM1, one_pow, mul_one]
    have hm_add : (M - (tu % M)) + (tu % M) = M := Nat.sub_add_cancel (Nat.mod_lt tu hM).le
    calc (τ ^ m) u
        = (τ ^ tv) ((τ ^ (M - tu % M)) ((τ ^ tu) v₀)) := by
            rw [← htu, show m = tv + (M - tu % M) from rfl, pow_add, Equiv.Perm.mul_apply]
      _ = (τ ^ tv) ((τ ^ M) v₀) := by
            rw [htu_pow, ← Equiv.Perm.mul_apply (τ ^ (M - tu % M)), ← pow_add, hm_add]
      _ = v := by rw [hM1, Equiv.Perm.one_apply, htv]
  · have hp1f : p ⟨1, by omega⟩ = false := Bool.eq_false_iff.mpr hp1
    have hbpc : bpcFun n k ⟨1, by omega⟩ fA fB = false := hp1f
    rw [hbpc]
    by_contra hne
    have h := hham_iff.mp (Bool.eq_true_of_not_eq_false hne)
    obtain ⟨t, ht⟩ := h (.inl true) (.inl false)
    have hstep : (τ ^ (k + 2)) (.inl true) = .inl true := by
      rw [show k + 2 = (k + 1) + 1 by ring, pow_add, pow_one, Equiv.Perm.mul_apply,
        hτ_inl_true, pow_k_add_one_modified_one]
      simp [hp1f, p]
    have hq_all : ∀ q : ℕ, (τ ^ ((k + 2) * q)) (.inl true) = .inl true := by
      intro q; induction q with
      | zero => rfl
      | succ q ih =>
          rw [Nat.mul_add, Nat.mul_one, add_comm, pow_add, Equiv.Perm.mul_apply, ih, hstep]
    obtain ⟨q, r, hdiv, hr⟩ : ∃ q r, t = (k + 2) * q + r ∧ r < k + 2 :=
      ⟨t / (k + 2), t % (k + 2), (Nat.div_add_mod t (k + 2)).symm, Nat.mod_lt t (by omega)⟩
    rw [hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hq_all q] at ht
    by_cases hr0 : r = 0
    · subst hr0; simp at ht
    · have hr1 : r = (r - 1) + 1 := by omega
      rw [hr1, pow_add, pow_one, Equiv.Perm.mul_apply, hτ_inl_true] at ht
      obtain ⟨s', i', hblk⟩ := hblock (r - 1) (by omega) true ⟨1, by omega⟩
      rw [hblk] at ht; cases ht

/-- `bPC(n, k)` reduces to `HamCycle(2 + 2n(k + 1))` in the `OneSidedPublicCoin` model with
identical round count `r` and error `ε`. -/
theorem bpc_oneSided_le_hamCycle (n k : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (hk : 1 ≤ k)
    (r : ℕ) (ε : ℝ) :
    OneSidedPublicCoin.ecomplexityRounds r ε (bpcFun n k ⟨1, by omega⟩) ≤
      OneSidedPublicCoin.ecomplexityRounds r ε (hamCycleFun (2 + 2 * n * (k + 1))) := by
  let e := redVtxEquiv n k
  have hfun : bpcFun n k ⟨1, by omega⟩ = fun fA fB =>
      hamCycleFun (2 + 2 * n * (k + 1))
        (e.symm.trans ((redAlice n k hk fA).trans e))
        (e.symm.trans ((redBob n k hn hk fB).trans e)) := by
    funext fA fB; exact (theorem7_iff n k hn h4 hk fA fB).symm
  rw [hfun]; exact OneSidedPublicCoin.ecomplexityRounds_comap_le r ε _ _ _

/-- **Theorem 7** (general positive-round complexity reduction): for `4 ∣ n`, `4 ≤ n`, `1 ≤ k`,
and `1 ≤ r`, any `r`-round one-sided protocol for `HamCycle(2 + 2n(k + 1))` yields an
`(r + 1)`-round Bob-starting two-sided protocol for `bPC(n, k)` costing at most 1 extra bit. -/
theorem theorem7_reduction (n k : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (hk : 1 ≤ k)
    (r : ℕ) (hr : 1 ≤ r) (ε : ℝ) :
    pubEcomplexityRoundsFrom .bob (r + 1) ε (bpcFun n k ⟨1, by omega⟩) ≤
      OneSidedPublicCoin.ecomplexityRounds r ε (hamCycleFun (2 + 2 * n * (k + 1))) + 1 := by
  rw [oneSided_hamCycle_symm]
  refine (OneSidedPublicCoin.pubEcomplexityRoundsFrom_succ_le_oneSided .bob r hr ε
    (bpcFun n k ⟨1, by omega⟩)).trans ?_
  gcongr
  let e := redVtxEquiv n k
  have hfun : bpcFun n k ⟨1, by omega⟩ = fun fA fB =>
      hamCycleFun (2 + 2 * n * (k + 1))
        (e.symm.trans ((redAlice n k hk fA).trans e))
        (e.symm.trans ((redBob n k hn hk fB).trans e)) := by
    funext fA fB; exact (theorem7_iff n k hn h4 hk fA fB).symm
  rw [hfun]; exact OneSidedPublicCoin.ecomplexityRoundsFrom_comap_le .bob r ε _ _ _

/-- **Main reduction for `Theorem 1`**: 3-round Bob-starting public-coin complexity of
`bPC(n, 7)` is at most 1 plus the 2-round public-coin complexity of `HamCycle(16n + 2)`,
and hence at most 1 plus that of `Conn_{32n + 4}`. -/
theorem bpc7_three_round_le_hamCycle_two_round (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (ε : ℝ) :
    pubEcomplexityRoundsFrom .bob 3 ε (bpcFun n 7 ⟨1, by omega⟩) ≤
      OneSidedPublicCoin.ecomplexityRounds 2 ε (hamCycleFun (16 * n + 2)) + 1 := by
  have h := theorem7_reduction n 7 hn h4 (by omega) 2 (by omega) ε
  rw [show 2 + 2 * n * (7 + 1) = 16 * n + 2 by ring] at h; exact h

theorem bpc7_three_round_le_graphConn_two_round (n : ℕ) (hn : 4 ≤ n) (h4 : 4 ∣ n) (ε : ℝ) :
    pubEcomplexityRoundsFrom .bob 3 ε (bpcFun n 7 ⟨1, by omega⟩) ≤
      OneSidedPublicCoin.ecomplexityRounds 2 ε (graphConnFun (32 * n + 4)) + 1 := by
  refine (bpc7_three_round_le_hamCycle_two_round n hn h4 ε).trans ?_
  gcongr
  have h := hamCycle_le_graphConn (16 * n + 2) (by omega) 2 ε
  rw [show 2 * (16 * n + 2) = 32 * n + 4 by ring] at h; exact h

end BPCtoHamCycle

end Papers.lipics_itcs_2026_110
