module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Opler, "Inapproximability of
   Counting Permutation Patterns", arXiv:2601.05166, https://arxiv.org/abs/2601.05166. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith

/-!
# Beneš Network Permutation Routing

Vertex-disjoint permutation routing in `(2t + 1)`-layer Beneš networks `B_t` on `2^t` terminals,
used to prove the `f(k) * n^(o(k / log k))` ETH lower bound for `Partitioned Subgraph Isomorphism`
(`PSI`) in Section 3 (`thm:appm-hard`) of Michal Opler, "Inapproximability of Counting Permutation
Patterns" (`arXiv:2601.05166`).

## Main definitions

* `flipBit`, `benesBit`, `BenesStep`, `BenesRouting`: the `(2t + 1)`-layer Beneš network `B_t` on
  `2^t` inputs and outputs and vertex-disjoint permutation routings through `B_t`.
* `RoutingEntry`, `RoutingTable`, `ValidRoutingTable`, `encRoutingTable`: concrete finite table
  storing every permutation of `Fin (2^t)` paired with its vertex-disjoint Beneš routing.

## Main results

* `exists_benesRouting`: every permutation `π ∈ S_{2^t}` admits a vertex-disjoint routing in `B_t`
  (proved by induction on `t` via Hall's Marriage Theorem).
* `exists_validRoutingTable`: every `t ≥ 1` admits a complete valid `RoutingTable`.
-/

public section

namespace Papers.arxiv_2601_05166

open Turing.MultiTapeTM

/-! ### Bit flipping and Beneš network structure -/

/-- Flip the `b`-th binary digit of `u`. -/
@[expose] def flipBit (b u : ℕ) : ℕ :=
  if (u / 2 ^ b) % 2 = 0 then u + 2 ^ b else u - 2 ^ b

/-- When bit `b` of `u` is `0`, `flipBit b u = u + 2 ^ b`. -/
theorem flipBit_of_bit_zero {b u : ℕ} (h : (u / 2 ^ b) % 2 = 0) :
    flipBit b u = u + 2 ^ b := by
  simp [flipBit, h]

/-- When bit `b` of `u` is `1`, `flipBit b u = u - 2 ^ b`. -/
theorem flipBit_of_bit_one {b u : ℕ} (h : (u / 2 ^ b) % 2 ≠ 0) :
    flipBit b u = u - 2 ^ b := by
  simp [flipBit, h]

/-- `flipBit b u` is always distinct from `u`. -/
theorem flipBit_ne (b u : ℕ) : flipBit b u ≠ u := by
  unfold flipBit
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  split_ifs with h
  · omega
  · have hge : 2 ^ b ≤ u := by
      by_contra hlt
      have hd : u / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      simp [hd] at h
    omega

/-- `flipBit b` is an involution. -/
theorem flipBit_invol (b u : ℕ) : flipBit b (flipBit b u) = u := by
  unfold flipBit
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  split_ifs with h1 h2 h3
  · have : (u + 2 ^ b) / 2 ^ b = u / 2 ^ b + 1 := Nat.add_div_right u hpos
    omega
  · omega
  · have hge : 2 ^ b ≤ u := by
      by_contra hlt
      have hd : u / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      simp [hd] at h1
    omega
  · have hge : 2 ^ b ≤ u := by
      by_contra hlt
      have hd : u / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      simp [hd] at h1
    have hdiv : u / 2 ^ b = (u - 2 ^ b) / 2 ^ b + 1 := by
      have := Nat.add_div_right (u - 2 ^ b) hpos
      rw [Nat.sub_add_cancel hge] at this
      exact this
    omega

/-- `flipBit b u` stays below `2 ^ t` whenever `b < t` and `u < 2 ^ t`. -/
theorem flipBit_lt {b t u : ℕ} (hb : b < t) (hu : u < 2 ^ t) : flipBit b u < 2 ^ t := by
  unfold flipBit
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  split_ifs with h
  · have hpow : 2 ^ (b + 1) ∣ 2 ^ t := Nat.pow_dvd_pow 2 (by omega)
    obtain ⟨m, hm⟩ := hpow
    have hq : u / 2 ^ b < 2 * m := by
      have : (u / 2 ^ b) * 2 ^ b ≤ u := Nat.div_mul_le_self u (2 ^ b)
      have hmul : 2 ^ t = (2 * m) * 2 ^ b := by
        rw [hm, pow_succ]; ring
      nlinarith
    have heven : u / 2 ^ b + 2 ≤ 2 * m := by omega
    have hdivmod := Nat.div_add_mod u (2 ^ b)
    have hmod := Nat.mod_lt u hpos
    have hmul : 2 ^ t = (2 * m) * 2 ^ b := by rw [hm, pow_succ]; ring
    nlinarith
  · omega

/-- At the top bit `b = t`, `flipBit t u` swaps the two halves `[0, 2^t)` and `[2^t, 2^(t+1))`. -/
theorem flipBit_top_eq {t u : ℕ} (hu : u < 2 ^ (t + 1)) :
    flipBit t u = if u < 2 ^ t then u + 2 ^ t else u - 2 ^ t := by
  unfold flipBit
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have htwo : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  by_cases hlt : u < 2 ^ t
  · have hd : u / 2 ^ t = 0 := Nat.div_eq_of_lt hlt
    simp [hd, hlt]
  · have hd : u / 2 ^ t = 1 := by
      have h1 : 1 ≤ u / 2 ^ t := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : u / 2 ^ t < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    simp [hd, hlt]

/-- Shifting by `2 ^ t` commutes with `flipBit b` for `b < t`. -/
theorem flipBit_add_pow {b t u : ℕ} (hb : b < t) :
    flipBit b (u + 2 ^ t) = flipBit b u + 2 ^ t := by
  unfold flipBit
  have hpos : 0 < 2 ^ b := Nat.two_pow_pos b
  have hdvd : 2 ^ (b + 1) ∣ 2 ^ t := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨m, hm⟩ := hdvd
  have hpow : 2 ^ t = (2 * m) * 2 ^ b := by rw [hm, pow_succ]; ring
  have hdiv : (u + 2 ^ t) / 2 ^ b = u / 2 ^ b + 2 * m := by
    rw [hpow, Nat.add_mul_div_right _ _ hpos]
  have hmod : ((u + 2 ^ t) / 2 ^ b) % 2 = (u / 2 ^ b) % 2 := by
    rw [hdiv]; omega
  rw [hmod]
  split_ifs with h
  · omega
  · have hge : 2 ^ b ≤ u := by
      by_contra hlt
      have hd : u / 2 ^ b = 0 := Nat.div_eq_of_lt (by omega)
      simp [hd] at h
    omega

/-- The bit index flipped between layer `ℓ` and layer `ℓ + 1` in the Beneš network `B_t`. -/
@[expose] def benesBit (t ℓ : ℕ) : ℕ :=
  if ℓ < t then t - 1 - ℓ else ℓ - t

/-- In the first half (`ℓ < t`), `benesBit t ℓ = t - 1 - ℓ`. -/
theorem benesBit_of_lt {t ℓ : ℕ} (h : ℓ < t) : benesBit t ℓ = t - 1 - ℓ := by
  simp [benesBit, h]

/-- In the second half (`t ≤ ℓ`), `benesBit t ℓ = ℓ - t`. -/
theorem benesBit_of_le {t ℓ : ℕ} (h : t ≤ ℓ) : benesBit t ℓ = ℓ - t := by
  have hnot : ¬(ℓ < t) := by omega
  simp [benesBit, hnot]

/-- The bit index flipped at any layer `ℓ < 2t` of `B_t` is strictly less than `t`. -/
theorem benesBit_lt {t ℓ : ℕ} (hℓ : ℓ < 2 * t) : benesBit t ℓ < t := by
  unfold benesBit
  split_ifs <;> omega

/-- The first layer of `B_{t+1}` flips bit `t`. -/
theorem benesBit_succ_zero (t : ℕ) : benesBit (t + 1) 0 = t := by
  simp [benesBit]

/-- The middle layers of `B_{t+1}` flip the same bit indices as `B_t`. -/
theorem benesBit_succ_mid (t ℓ : ℕ) :
    benesBit (t + 1) (ℓ + 1) = benesBit t ℓ := by
  unfold benesBit
  split_ifs <;> omega

/-- The last layer of `B_{t+1}` flips bit `t`. -/
theorem benesBit_succ_last (t : ℕ) : benesBit (t + 1) (2 * t + 1) = t := by
  unfold benesBit
  have h : ¬(2 * t + 1 < t + 1) := by omega
  simp [h]
  omega

/-- Valid edge step from `(ℓ, u)` to `(ℓ + 1, v)` in the Beneš network `B_t`. -/
@[expose] def BenesStep (t ℓ u v : ℕ) : Prop :=
  v = u ∨ v = flipBit (benesBit t ℓ) u

/-- Staying on the same wire is always a valid `BenesStep`. -/
theorem BenesStep.refl (t ℓ u : ℕ) : BenesStep t ℓ u u := Or.inl rfl

/-- Flipping the layer's bit is always a valid `BenesStep`. -/
theorem BenesStep.flip (t ℓ u : ℕ) : BenesStep t ℓ u (flipBit (benesBit t ℓ) u) := Or.inr rfl

/-- A vertex-disjoint routing of a permutation `π : Equiv.Perm (Fin (2 ^ t))` through the
`(2t + 1)`-layer Beneš network `B_t`. -/
structure BenesRouting (t : ℕ) (π : Equiv.Perm (Fin (2 ^ t))) where
  /-- Wire position `pos x ℓ` of input `x` at layer `ℓ`. -/
  pos : Fin (2 ^ t) → Fin (2 * t + 1) → Fin (2 ^ t)
  /-- Each wire `x` begins at input vertex `(0, x)`. -/
  start_eq : ∀ x, pos x ⟨0, by omega⟩ = x
  /-- Each wire `x` ends at output vertex `(2t, π x)`. -/
  end_eq : ∀ x, pos x ⟨2 * t, by omega⟩ = π x
  /-- Consecutive layers follow edges of `B_t`. -/
  step_valid : ∀ x (ℓ : ℕ) (hℓ : ℓ < 2 * t),
    BenesStep t ℓ (pos x ⟨ℓ, by omega⟩).val (pos x ⟨ℓ + 1, by omega⟩).val
  /-- Distinct wires occupy distinct vertices at every layer. -/
  layer_inj : ∀ ℓ : Fin (2 * t + 1), Function.Injective (fun x => pos x ℓ)

private theorem eq_mod_or_add_pow {t a : ℕ} (ha : a < 2 ^ (t + 1)) :
    a = a % 2 ^ t ∨ a = a % 2 ^ t + 2 ^ t := by
  have htwo : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  rcases lt_or_ge a (2 ^ t) with hlt | hge
  · left; exact (Nat.mod_eq_of_lt hlt).symm
  · right
    have hsub : a - 2 ^ t < 2 ^ t := by omega
    have hmod : a % 2 ^ t = a - 2 ^ t := by
      have : a = (a - 2 ^ t) + 2 ^ t := by omega
      conv_lhs => rw [this]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
    omega

private theorem hall_split_half (t : ℕ) (π : Equiv.Perm (Fin (2 ^ (t + 1)))) :
    ∃ (pick other : Fin (2 ^ t) → Fin (2 ^ (t + 1))) (π₀ π₁ : Equiv.Perm (Fin (2 ^ t))),
      (∀ u, (pick u).val % 2 ^ t = u.val) ∧
      (∀ u, (other u).val % 2 ^ t = u.val) ∧
      (∀ u, pick u ≠ other u) ∧
      (∀ u, (π (pick u)).val % 2 ^ t = (π₀ u).val) ∧
      (∀ u, (π (other u)).val % 2 ^ t = (π₁ u).val) := by
  classical
  have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
  have htwo : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
  let lo (u : Fin (2 ^ t)) : Fin (2 ^ (t + 1)) := ⟨u.val, by omega⟩
  let hi (u : Fin (2 ^ t)) : Fin (2 ^ (t + 1)) := ⟨u.val + 2 ^ t, by omega⟩
  let outMod (x : Fin (2 ^ (t + 1))) : Fin (2 ^ t) := ⟨(π x).val % 2 ^ t, Nat.mod_lt _ hpos⟩
  let nbrs (u : Fin (2 ^ t)) : Finset (Fin (2 ^ t)) := {outMod (lo u), outMod (hi u)}
  have hhall : ∀ s : Finset (Fin (2 ^ t)), s.card ≤ (s.biUnion nbrs).card := by
    intro s
    let W : Finset (Fin (2 ^ (t + 1))) := s.biUnion fun u => {lo u, hi u}
    have hW_card : W.card = 2 * s.card := by
      rw [Finset.card_biUnion]
      · have hpair : ∀ u ∈ s, ({lo u, hi u} : Finset (Fin (2 ^ (t + 1)))).card = 2 := by
          intro u _
          rw [Finset.card_pair]
          intro h; have := congrArg Fin.val h; dsimp [lo, hi] at this; omega
        rw [Finset.sum_congr rfl hpair, Finset.sum_const, smul_eq_mul, mul_comm]
      · intro u _ v _ huv
        change Disjoint ({lo u, hi u} : Finset (Fin (2 ^ (t + 1)))) {lo v, hi v}
        rw [Finset.disjoint_left]
        intro x hxu hxv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxu hxv
        apply huv
        apply Fin.ext
        rcases hxu with rfl | rfl <;> rcases hxv with h | h <;>
          have hv := congrArg Fin.val h <;> dsimp [lo, hi] at hv <;> omega
    have hmaps : ∀ x ∈ W, outMod x ∈ s.biUnion nbrs := by
      intro x hx
      rw [Finset.mem_biUnion] at hx ⊢
      obtain ⟨u, hu, hxu⟩ := hx
      refine ⟨u, hu, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxu
      rcases hxu with rfl | rfl <;> simp [nbrs]
    have hfib : ∀ v ∈ s.biUnion nbrs, (W.filter fun x => outMod x = v).card ≤ 2 := by
      intro v _
      have hsub : W.filter (fun x => outMod x = v) ⊆ {π.symm (lo v), π.symm (hi v)} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        have hmod : (π x).val % 2 ^ t = v.val := congrArg Fin.val hx.2
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases eq_mod_or_add_pow (π x).isLt with h0 | h1
        · left
          apply π.injective
          rw [π.apply_symm_apply]
          apply Fin.ext; dsimp [lo]; omega
        · right
          apply π.injective
          rw [π.apply_symm_apply]
          apply Fin.ext; dsimp [hi]; omega
      exact (Finset.card_le_card hsub).trans Finset.card_le_two
    have hsum : W.card ≤ 2 * (s.biUnion nbrs).card := by
      calc W.card
          = ∑ v ∈ s.biUnion nbrs, (W.filter fun x => outMod x = v).card :=
            Finset.card_eq_sum_card_fiberwise hmaps
        _ ≤ ∑ _v ∈ s.biUnion nbrs, 2 := Finset.sum_le_sum hfib
        _ = 2 * (s.biUnion nbrs).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  obtain ⟨f, hf_inj, hf_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_exists_injective nbrs).mp hhall
  let π₀ : Equiv.Perm (Fin (2 ^ t)) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  let pick (u : Fin (2 ^ t)) : Fin (2 ^ (t + 1)) :=
    if outMod (lo u) = f u then lo u else hi u
  let other (u : Fin (2 ^ t)) : Fin (2 ^ (t + 1)) :=
    if outMod (lo u) = f u then hi u else lo u
  have hpick_mod (u : Fin (2 ^ t)) : (pick u).val % 2 ^ t = u.val := by
    dsimp [pick, lo, hi]
    split_ifs
    · exact Nat.mod_eq_of_lt u.isLt
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
  have hother_mod (u : Fin (2 ^ t)) : (other u).val % 2 ^ t = u.val := by
    dsimp [other, lo, hi]
    split_ifs
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
    · exact Nat.mod_eq_of_lt u.isLt
  have hne (u : Fin (2 ^ t)) : pick u ≠ other u := by
    dsimp [pick, other, lo, hi]
    split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
  have hpick_out (u : Fin (2 ^ t)) : outMod (pick u) = f u := by
    dsimp [pick]
    split_ifs with h
    · exact h
    · have hm := hf_mem u
      simp only [nbrs, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h1 | h2
      · exact (h h1.symm).elim
      · exact h2.symm
  have hother_inj : Function.Injective (fun u => outMod (other u)) := by
    intro u₁ u₂ heq
    set v := outMod (other u₁)
    have hu₀_ex : ∃ u₀, f u₀ = v := (Finite.injective_iff_bijective.mp hf_inj).2 v
    obtain ⟨u₀, hu₀⟩ := hu₀_ex
    have hpair_mem (x : Fin (2 ^ (t + 1))) (hx : outMod x = v) :
        x = π.symm (lo v) ∨ x = π.symm (hi v) := by
      have hmod : (π x).val % 2 ^ t = v.val := congrArg Fin.val hx
      rcases eq_mod_or_add_pow (π x).isLt with h0 | h1
      · left; apply π.injective; rw [π.apply_symm_apply]; apply Fin.ext; dsimp [lo]; omega
      · right; apply π.injective; rw [π.apply_symm_apply]; apply Fin.ext; dsimp [hi]; omega
    have hno_pick (u : Fin (2 ^ t)) : other u ≠ pick u₀ := by
      intro h
      have hmod : u.val = u₀.val := by
        rw [← hother_mod u, h, hpick_mod u₀]
      have hu : u = u₀ := Fin.ext hmod
      subst hu
      exact hne u h.symm
    have h0 := hpair_mem (pick u₀) (by rw [hpick_out, hu₀])
    have h1 := hpair_mem (other u₁) rfl
    have h2 := hpair_mem (other u₂) heq.symm
    have heq_other : other u₁ = other u₂ := by
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact (hno_pick u₁ (h1.trans h0.symm)).elim
      · exact (hno_pick u₁ (h1.trans h0.symm)).elim
      · exact (hno_pick u₂ (h2.trans h0.symm)).elim
      · exact h1.trans h2.symm
      · exact h1.trans h2.symm
      · exact (hno_pick u₂ (h2.trans h0.symm)).elim
      · exact (hno_pick u₁ (h1.trans h0.symm)).elim
      · exact (hno_pick u₁ (h1.trans h0.symm)).elim
    exact Fin.ext (by rw [← hother_mod u₁, heq_other, hother_mod u₂])
  let π₁ : Equiv.Perm (Fin (2 ^ t)) :=
    Equiv.ofBijective (fun u => outMod (other u)) (Finite.injective_iff_bijective.mp hother_inj)
  refine ⟨pick, other, π₀, π₁, hpick_mod, hother_mod, hne, ?_, ?_⟩
  · intro u; exact congrArg Fin.val (hpick_out u)
  · intro u; rfl

/-- **Beneš Routing Theorem**: every permutation `π ∈ S_{2^t}` admits a vertex-disjoint routing in
the `(2t + 1)`-layer Beneš network `B_t`. -/
theorem exists_benesRouting : ∀ (t : ℕ) (π : Equiv.Perm (Fin (2 ^ t))),
    Nonempty (BenesRouting t π)
  | 0, π => by
    refine ⟨{
      pos := fun _ _ => ⟨0, by omega⟩
      start_eq := fun x => Fin.ext (by have := x.isLt; omega)
      end_eq := fun x => Fin.ext (by have := (π x).isLt; omega)
      step_valid := fun _ _ hℓ => by omega
      layer_inj := fun _ x y _ => Fin.ext (by have := x.isLt; have := y.isLt; omega) }⟩
  | t + 1, π => by
    classical
    have hpos : 0 < 2 ^ t := Nat.two_pow_pos t
    have htwo : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
    obtain ⟨pick, other, π₀, π₁, hpick_mod, hother_mod, hne, hπ₀, hπ₁⟩ := hall_split_half t π
    obtain ⟨R₀⟩ := exists_benesRouting t π₀
    obtain ⟨R₁⟩ := exists_benesRouting t π₁
    let uOf (x : Fin (2 ^ (t + 1))) : Fin (2 ^ t) := ⟨x.val % 2 ^ t, Nat.mod_lt _ hpos⟩
    let isTop (x : Fin (2 ^ (t + 1))) : Bool := decide (x = pick (uOf x))
    have hother_of_false (x : Fin (2 ^ (t + 1))) (hx : isTop x = false) :
        x = other (uOf x) := by
      have hne_p : x ≠ pick (uOf x) := by simpa [isTop] using hx
      have hmod_x : x.val % 2 ^ t = (uOf x).val := rfl
      have hmod_p := hpick_mod (uOf x)
      have hmod_o := hother_mod (uOf x)
      have hne_po := hne (uOf x)
      apply Fin.ext
      have hne_pval : x.val ≠ (pick (uOf x)).val := fun h => hne_p (Fin.ext h)
      have hne_poval : (pick (uOf x)).val ≠ (other (uOf x)).val := fun h => hne_po (Fin.ext h)
      rcases eq_mod_or_add_pow x.isLt with hx1 | hx2 <;>
        rcases eq_mod_or_add_pow (pick (uOf x)).isLt with hp1 | hp2 <;>
        rcases eq_mod_or_add_pow (other (uOf x)).isLt with ho1 | ho2 <;> omega
    let posFn (x : Fin (2 ^ (t + 1))) (ℓ : Fin (2 * (t + 1) + 1)) : Fin (2 ^ (t + 1)) :=
      if h0 : ℓ.val = 0 then x
      else if hlast : ℓ.val = 2 * t + 2 then π x
      else
        let ℓ' : Fin (2 * t + 1) := ⟨ℓ.val - 1, by omega⟩
        if isTop x then
          ⟨(R₀.pos (uOf x) ℓ').val, by have := (R₀.pos (uOf x) ℓ').isLt; omega⟩
        else
          ⟨(R₁.pos (uOf x) ℓ').val + 2 ^ t, by have := (R₁.pos (uOf x) ℓ').isLt; omega⟩
    have hstep_mod (a b : ℕ) (ha : a < 2 ^ (t + 1)) (hb : b < 2 ^ (t + 1))
        (hmod : a % 2 ^ t = b % 2 ^ t) : b = a ∨ b = flipBit t a := by
      rw [flipBit_top_eq ha]
      rcases eq_mod_or_add_pow ha with ha1 | ha2 <;>
        rcases eq_mod_or_add_pow hb with hb1 | hb2 <;>
        split_ifs <;> have := Nat.mod_lt a hpos <;> omega
    refine ⟨⟨posFn, ?_, ?_, ?_, ?_⟩⟩
    · intro x; simp [posFn]
    · intro x
      have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
      simp [posFn, h2]
    · intro x ℓ hℓ
      by_cases h0 : ℓ = 0
      · subst h0
        rw [BenesStep, benesBit_succ_zero]
        have hpos0 : (posFn x ⟨0, by omega⟩).val = x.val := by simp [posFn]
        have hpos1 : (posFn x ⟨1, by omega⟩).val =
            if isTop x then (uOf x).val else (uOf x).val + 2 ^ t := by
          have h10 : ¬(1 = 0) := by omega
          have h1l : ¬(1 = 2 * t + 2) := by omega
          simp only [posFn, h10, h1l, ↓reduceDIte]
          split_ifs
          · have h0r := R₀.start_eq (uOf x)
            exact congrArg Fin.val h0r
          · have h0r := R₁.start_eq (uOf x)
            have := congrArg Fin.val h0r
            dsimp at this ⊢
            omega
        rw [hpos0, hpos1]
        refine hstep_mod x.val _ x.isLt ?_ ?_
        · split_ifs <;> have := (uOf x).isLt <;> omega
        · split_ifs
          · exact (Nat.mod_eq_of_lt (uOf x).isLt).symm
          · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (uOf x).isLt]
      · by_cases hlast : ℓ = 2 * t + 1
        · subst hlast
          rw [BenesStep, benesBit_succ_last]
          have hpos2 : (posFn x ⟨2 * t + 2, by omega⟩).val = (π x).val := by
            simp [posFn]
          have hpos1 : (posFn x ⟨2 * t + 1, by omega⟩).val =
              if isTop x then (π₀ (uOf x)).val else (π₁ (uOf x)).val + 2 ^ t := by
            have h10 : ¬(2 * t + 1 = 0) := by omega
            have h1l : ¬(2 * t + 1 = 2 * t + 2) := by omega
            simp only [posFn, h10, h1l, ↓reduceDIte]
            split_ifs
            · exact congrArg Fin.val (R₀.end_eq (uOf x))
            · have := congrArg Fin.val (R₁.end_eq (uOf x)); dsimp at this ⊢; omega
          rw [hpos1, hpos2]
          refine hstep_mod _ (π x).val ?_ (π x).isLt ?_
          · split_ifs <;> [have := (π₀ (uOf x)).isLt; have := (π₁ (uOf x)).isLt] <;> omega
          · cases htop : isTop x
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt (π₁ (uOf x)).isLt]
              have hxo := hother_of_false x htop
              rw [← hπ₁ (uOf x), ← hxo]
            · simp only [↓reduceIte]
              rw [Nat.mod_eq_of_lt (π₀ (uOf x)).isLt]
              have hxp : x = pick (uOf x) := by simpa [isTop] using htop
              rw [← hπ₀ (uOf x), ← hxp]
        · have hmid : ℓ - 1 < 2 * t := by omega
          have hℓ_eq : ℓ = (ℓ - 1) + 1 := by omega
          have hbit : benesBit (t + 1) ℓ = benesBit t (ℓ - 1) := by
            have := benesBit_succ_mid t (ℓ - 1)
            rwa [← hℓ_eq] at this
          rw [BenesStep, hbit]
          have ha0 : ¬(ℓ = 0) := h0
          have hal : ¬(ℓ = 2 * t + 2) := by omega
          have hb0 : ¬(ℓ + 1 = 0) := by omega
          have hbl : ¬(ℓ + 1 = 2 * t + 2) := by omega
          simp only [posFn, ha0, hal, hb0, hbl, ↓reduceDIte]
          have hsub2 : ℓ + 1 - 1 = (ℓ - 1) + 1 := by omega
          cases htop : isTop x
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hst := R₁.step_valid (uOf x) (ℓ - 1) hmid
            simp only [hsub2]
            rcases hst with hst | hst
            · left; omega
            · right
              rw [flipBit_add_pow (benesBit_lt hmid)]
              omega
          · simp only [↓reduceIte]
            have hst := R₀.step_valid (uOf x) (ℓ - 1) hmid
            simpa only [BenesStep, hsub2] using hst
    · intro ℓ x y hxy
      by_cases h0 : ℓ.val = 0
      · have h0' : ℓ = ⟨0, by omega⟩ := Fin.ext h0
        rw [h0'] at hxy
        simpa [posFn] using hxy
      · by_cases hlast : ℓ.val = 2 * t + 2
        · have hl' : ℓ = ⟨2 * t + 2, by omega⟩ := Fin.ext hlast
          rw [hl'] at hxy
          have hπxy : π x = π y := by simpa [posFn] using hxy
          exact π.injective hπxy
        · have hv := congrArg Fin.val hxy
          simp only [posFn, h0, hlast, ↓reduceDIte] at hv
          cases htx : isTop x <;> cases hty : isTop y
          · simp only [htx, hty, Bool.false_eq_true, ↓reduceIte] at hv
            have heq : R₁.pos (uOf x) ⟨ℓ.val - 1, by omega⟩ =
                R₁.pos (uOf y) ⟨ℓ.val - 1, by omega⟩ := Fin.ext (by omega)
            have hu : uOf x = uOf y := R₁.layer_inj ⟨ℓ.val - 1, by omega⟩ heq
            rw [hother_of_false x htx, hother_of_false y hty, hu]
          · simp only [htx, hty, Bool.false_eq_true, ↓reduceIte] at hv
            have := (R₀.pos (uOf y) ⟨ℓ.val - 1, by omega⟩).isLt
            omega
          · simp only [htx, hty, Bool.false_eq_true, ↓reduceIte] at hv
            have := (R₀.pos (uOf x) ⟨ℓ.val - 1, by omega⟩).isLt
            omega
          · simp only [htx, hty, ↓reduceIte] at hv
            have heq : R₀.pos (uOf x) ⟨ℓ.val - 1, by omega⟩ =
                R₀.pos (uOf y) ⟨ℓ.val - 1, by omega⟩ := Fin.ext hv
            have hu : uOf x = uOf y := R₀.layer_inj ⟨ℓ.val - 1, by omega⟩ heq
            have hx : x = pick (uOf x) := by simpa [isTop] using htx
            have hy : y = pick (uOf y) := by simpa [isTop] using hty
            rw [hx, hy, hu]

/-! ### Finite routing tables for fixed `t` -/

/-- One entry of a routing table: a permutation list `[π(0), ..., π(r-1)]` paired with its
routing matrix `routes[x][ℓ] = pos x ℓ`. -/
abbrev RoutingEntry : Type := List ℕ × List (List ℕ)

/-- A finite routing table `(t, entries)` for the Beneš network `B_t`. -/
abbrev RoutingTable : Type := ℕ × List RoutingEntry

/-- Encoding of a `RoutingEntry`. -/
@[expose] def encRoutingEntry : RoutingEntry ↪ List Bool :=
  encPair (encList encNat) (encList (encList encNat))

/-- Encoding of a `RoutingTable` with `t` in unary. -/
@[expose] def encRoutingTable : RoutingTable ↪ List Bool :=
  encPair encUnary (encList encRoutingEntry)

/-- Whether `e : RoutingEntry` encodes a valid vertex-disjoint Beneš routing for `t`. -/
@[expose] def ValidRoutingEntry (t : ℕ) (e : RoutingEntry) : Prop :=
  let r := 2 ^ t
  e.1.length = r ∧
  e.2.length = r ∧
  (∀ x < r, (e.2.getD x []).length = 2 * t + 1) ∧
  (∀ x < r, ∀ ℓ ≤ 2 * t, (e.2.getD x []).getD ℓ r < r) ∧
  (∀ x < r, (e.2.getD x []).getD 0 r = x) ∧
  (∀ x < r, (e.2.getD x []).getD (2 * t) r = e.1.getD x r) ∧
  (∀ x < r, ∀ ℓ < 2 * t,
    BenesStep t ℓ ((e.2.getD x []).getD ℓ r) ((e.2.getD x []).getD (ℓ + 1) r)) ∧
  (∀ ℓ ≤ 2 * t, ∀ x < r, ∀ y < r,
    (e.2.getD x []).getD ℓ r = (e.2.getD y []).getD ℓ r → x = y)

/-- A `RoutingTable` is valid if `1 ≤ t`, every entry is a valid Beneš routing, and every
permutation of `Fin (2 ^ t)` appears in the table. -/
@[expose] def ValidRoutingTable (tbl : RoutingTable) : Prop :=
  1 ≤ tbl.1 ∧
  (∀ e ∈ tbl.2, ValidRoutingEntry tbl.1 e) ∧
  ∀ π : Equiv.Perm (Fin (2 ^ tbl.1)),
    ∃ e ∈ tbl.2, e.1 = List.ofFn fun i : Fin (2 ^ tbl.1) => (π i).val

/-- Every `t ≥ 1` admits a complete valid `RoutingTable`. -/
theorem exists_validRoutingTable (t : ℕ) (ht : 1 ≤ t) :
    ∃ tbl : RoutingTable, tbl.1 = t ∧ ValidRoutingTable tbl := by
  classical
  let r := 2 ^ t
  let mkEntry (π : Equiv.Perm (Fin r)) : RoutingEntry :=
    let R := Classical.choice (exists_benesRouting t π)
    (List.ofFn (fun i : Fin r => (π i).val),
      List.ofFn (fun x : Fin r => List.ofFn (fun ℓ : Fin (2 * t + 1) => (R.pos x ℓ).val)))
  let entries : List RoutingEntry := (Finset.univ : Finset (Equiv.Perm (Fin r))).toList.map mkEntry
  refine ⟨(t, entries), rfl, ht, ?_, ?_⟩
  · intro e he
    simp only [entries, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at he
    obtain ⟨π, rfl⟩ := he
    set R := Classical.choice (exists_benesRouting t π)
    have hgetRow (x : ℕ) (hx : x < r) :
        (List.ofFn (fun x : Fin r =>
          List.ofFn (fun ℓ : Fin (2 * t + 1) => (R.pos x ℓ).val))).getD x [] =
          List.ofFn (fun ℓ : Fin (2 * t + 1) => (R.pos ⟨x, hx⟩ ℓ).val) := by
      rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_ofFn]
    have hgetCell (x : ℕ) (hx : x < r) (ℓ : ℕ) (hℓ : ℓ ≤ 2 * t) :
        ((List.ofFn (fun x : Fin r =>
          List.ofFn (fun ℓ : Fin (2 * t + 1) => (R.pos x ℓ).val))).getD x []).getD ℓ r =
          (R.pos ⟨x, hx⟩ ⟨ℓ, by omega⟩).val := by
      rw [hgetRow x hx, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
    refine ⟨by simp [mkEntry, r], by simp [mkEntry, r], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx; dsimp only [mkEntry]; rw [hgetRow x hx]; simp
    · intro x hx ℓ hℓ; dsimp only [mkEntry]; rw [hgetCell x hx ℓ hℓ]
      exact (R.pos ⟨x, hx⟩ ⟨ℓ, by omega⟩).isLt
    · intro x hx; dsimp only [mkEntry]; rw [hgetCell x hx 0 (by omega)]
      exact congrArg Fin.val (R.start_eq ⟨x, hx⟩)
    · intro x hx; dsimp only [mkEntry]; rw [hgetCell x hx (2 * t) le_rfl]
      rw [List.getD_eq_getElem _ _ (by simpa [r] using hx), List.getElem_ofFn]
      exact congrArg Fin.val (R.end_eq ⟨x, hx⟩)
    · intro x hx ℓ hℓ; dsimp only [mkEntry]
      rw [hgetCell x hx ℓ (by omega), hgetCell x hx (ℓ + 1) (by omega)]
      exact R.step_valid ⟨x, hx⟩ ℓ hℓ
    · intro ℓ hℓ x hx y hy heq; dsimp only [mkEntry] at heq
      rw [hgetCell x hx ℓ hℓ, hgetCell y hy ℓ hℓ] at heq
      exact congrArg Fin.val (R.layer_inj ⟨ℓ, by omega⟩ (Fin.ext heq))
  · intro π
    refine ⟨mkEntry π, ?_, rfl⟩
    simp only [entries, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
    exact ⟨π, rfl⟩

end Papers.arxiv_2601_05166
