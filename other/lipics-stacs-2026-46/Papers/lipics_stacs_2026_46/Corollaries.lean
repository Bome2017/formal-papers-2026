module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Goncharov, Alexander S. Kulikov, and
   Georgie Levtsov, "Smaller Circuits for Bit Addition", lipics-stacs-2026-46, DOI:
   https://doi.org/10.4230/LIPIcs.STACS.2026.46. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_stacs_2026_46.UpperBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Upper-Bound Corollaries and Tight Examples

Formalizes the special-case upper bounds from Sections 1, 2.3, 4, 5, and 6:
- `sumBits_size_le`: `size(SUM_n) ≤ 4.5n - 2 ⌈log_2(n+1)⌉`.
- `sumBits_five_size_le`: `size(SUM_5) ≤ 11`.
- `addBits_size_le`: `size(ADD_n) ≤ 5n - 3` for `n ≥ 1`.
- `multBits_size_le`: `size(MULT_n) ≤ 5.5n^2 - 4n` for `n = 0` or `n ≥ 2`.
- `addBitSig_size_le`: `size(BA_{n+1}^{0,0,1,...,n-1}) ≤ 2n`.
- `starSig_outCount` & `starSig_bound_eq`: Section 6 tight-example check for `s^*`.
-/

public section

namespace Papers.lipics_stacs_2026_46

open Cslib Cslib.Circuits

private theorem geom_sum_fin (m : ℕ) : ∑ i : Fin m, 2 ^ i.val + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last]
    simp only [Fin.val_castSucc]
    rw [pow_succ, Nat.mul_two]
    omega

private theorem strictMono_le_id {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f) (j : Fin m) :
    j.val ≤ f j := by
  suffices h : ∀ k : ℕ, ∀ hk : k < m, k ≤ f ⟨k, hk⟩ from h j.val j.isLt
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    have ihk := ih (by omega)
    have hlt : f ⟨k, by omega⟩ < f ⟨k + 1, hk⟩ := hf (by simp)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt ihk hlt)

private theorem strictMono_eq_val_of_lt {m : ℕ} {f : Fin m → ℕ} (hf : StrictMono f)
    (hlt : ∀ j : Fin m, f j < m) (j : Fin m) : f j = j.val := by
  suffices h : ∀ d : ℕ, ∀ k : ℕ, ∀ hk : k < m, m - k = d → f ⟨k, hk⟩ = k from
    h (m - j.val) j.val j.isLt rfl
  intro d
  induction d with
  | zero => intro k hk hd; omega
  | succ d ih =>
    intro k hk hd
    have hge := strictMono_le_id hf ⟨k, hk⟩
    have hlt_k := hlt ⟨k, hk⟩
    by_cases hlast : k + 1 = m
    · have h1 : f ⟨k, hk⟩ < m := hlt_k
      have h2 : k ≤ f ⟨k, hk⟩ := hge
      omega
    · have hk1 : k + 1 < m := by omega
      have ih1 := ih (k + 1) hk1 (by omega)
      have hmono : f ⟨k, hk⟩ < f ⟨k + 1, hk1⟩ := hf (by simp)
      rw [ih1] at hmono
      have h2 : k ≤ f ⟨k, hk⟩ := hge
      omega

private theorem snoc_testBit {k m : ℕ} (ys : Fin m → (BitString k → Bool))
    (carry : BitString k → Bool) (z : BitString k) (j : Fin (m + 1)) :
    (∑ i : Fin (m + 1),
        ((Fin.snoc ys carry : Fin (m + 1) → BitString k → Bool) i z).toNat * 2 ^ i.val).testBit
          j.val =
      (Fin.snoc ys carry : Fin (m + 1) → BitString k → Bool) j z := by
  let fn : Fin (m + 1) → BitString k → Bool := Fin.snoc ys carry
  change (∑ i : Fin (m + 1), (fn i z).toNat * 2 ^ i.val).testBit j.val = fn j z
  have hdvd : 2 ^ (j.val + 1) ∣
      ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => j.val < i.val),
        (fn i z).toNat * 2 ^ i.val :=
    Finset.dvd_sum fun i hi =>
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (Finset.mem_filter.mp hi).2) _
  obtain ⟨q, hq⟩ := hdvd
  let S := Finset.univ.filter (fun i : Fin (m + 1) => i.val < j.val)
  let T := Finset.univ.filter (fun i : Fin (m + 1) => j.val < i.val)
  have hlo : ∑ i ∈ S, (fn i z).toNat * 2 ^ i.val < 2 ^ j.val := by
    have hle_sum : ∑ i ∈ S, (fn i z).toNat * 2 ^ i.val ≤ ∑ i ∈ S, 2 ^ i.val :=
      Finset.sum_le_sum fun i _ => by cases fn i z <;> simp
    have himg : ∑ i ∈ S, 2 ^ i.val = ∑ a ∈ S.image Fin.val, 2 ^ a :=
      (Finset.sum_image fun _ _ _ _ h => Fin.ext h).symm
    have hsub : S.image Fin.val ⊆ Finset.range j.val := by
      intro a ha; rw [Finset.mem_image] at ha
      rcases ha with ⟨i, hi, rfl⟩
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hrng : ∑ a ∈ Finset.range j.val, 2 ^ a < 2 ^ j.val := by
      clear hle_sum himg hsub S T q hq
      induction j.val with
      | zero => simp
      | succ p ihp => rw [Finset.sum_range_succ, pow_succ, Nat.mul_two]; omega
    exact lt_of_le_of_lt (hle_sum.trans (himg ▸ Finset.sum_le_sum_of_subset hsub)) hrng
  have hdisj1 : Disjoint S T := Finset.disjoint_filter.mpr fun i _ h1 h2 => by omega
  have hdisj2 : Disjoint {j} (S ∪ T) := by
    rw [Finset.disjoint_singleton_left, Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    omega
  have huniv : Finset.univ = insert j (S ∪ T) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_filter,
      true_iff, S, T]
    rcases lt_trichotomy i.val j.val with h1 | h2 | h3
    · exact Or.inr (Or.inl ⟨trivial, h1⟩)
    · exact Or.inl (Fin.ext h2)
    · exact Or.inr (Or.inr ⟨trivial, h3⟩)
  have hsplit : ∑ i : Fin (m + 1), (fn i z).toNat * 2 ^ i.val =
      (∑ i ∈ S, (fn i z).toNat * 2 ^ i.val) +
      ((fn j z).toNat + 2 * q) * 2 ^ j.val := by
    rw [huniv, Finset.sum_insert (by simpa using hdisj2), Finset.sum_union hdisj1, hq, pow_succ]
    ring
  rw [hsplit]
  have hdiv_tb : ∀ w t : ℕ, w.testBit t = decide ((w / 2 ^ t) % 2 = 1) := by
    intro w t
    induction t generalizing w with
    | zero => simp [Nat.testBit_zero]
    | succ t iht => rw [Nat.testBit_succ, iht (w / 2), Nat.div_div_eq_div_mul, pow_succ']
  rw [hdiv_tb, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j.val), Nat.div_eq_of_lt hlo,
    Nat.zero_add, Nat.add_mul_mod_self_left]
  cases fn j z <;> rfl

/-! ### `SUM_n` and `SUM_5` -/

private theorem activePositions_zero_vec (n : ℕ) :
    activePositions (fun _ : Fin n => 0) = Finset.range (Nat.clog 2 (n + 1)) := by
  ext k
  rw [mem_activePositions_iff_sum_ge, Finset.mem_range]
  have hf : Finset.univ.filter (fun _ : Fin n => 0 ≤ k) = Finset.univ := by ext i; simp
  rw [hf]
  simp only [pow_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  constructor
  · intro hle
    by_contra hge
    have hge' : Nat.clog 2 (n + 1) ≤ k := Nat.le_of_not_lt hge
    have hpow : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by omega) (n + 1)
    have hpow2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hge'
    omega
  · intro hlt
    by_contra hlt2
    have hlt2' : n < 2 ^ k := Nat.lt_of_not_ge hlt2
    have hclog : Nat.clog 2 (n + 1) ≤ k := Nat.clog_le_of_le_pow (by omega)
    omega

private theorem outCount_zero_vec (n : ℕ) :
    outCount (fun _ : Fin n => 0) = Nat.clog 2 (n + 1) := by
  rw [outCount_eq, activePositions_zero_vec n, Finset.card_range]

private theorem outSig_zero_vec (n : ℕ) (j : Fin (outCount (fun _ : Fin n => 0))) :
    outSig (fun _ : Fin n => 0) j = j.val := by
  refine strictMono_eq_val_of_lt (strictMono_outSig _) (fun i => ?_) j
  have hm := outSig_mem_activePositions (fun _ : Fin n => 0) i
  rw [activePositions_zero_vec n, Finset.mem_range] at hm
  rw [outCount_zero_vec n]
  exact hm

theorem fullCircuitSize_sumBits_eq (n : ℕ) :
    fullCircuitSize (sumBits n) = fullCircuitSize (bitAdd (fun _ : Fin n => 0)) := by
  have hm := outCount_zero_vec n
  have hfn1 : sumBits n = (fun y => y ∘ Fin.cast hm.symm) ∘ bitAdd (fun _ : Fin n => 0) := by
    funext x j
    simp [Function.comp_apply, sumBits_apply, bitAdd_apply, weightedSum_eq, outSig_zero_vec]
  have hfn2 : bitAdd (fun _ : Fin n => 0) = (fun y => y ∘ Fin.cast hm) ∘ sumBits n := by
    funext x j
    simp [Function.comp_apply, sumBits_apply, bitAdd_apply, weightedSum_eq, outSig_zero_vec]
  have h1 : ecomplexity fullBoolInterpretation (sumBits n) ≤
      ecomplexity fullBoolInterpretation (bitAdd (fun _ : Fin n => 0)) := by
    have hle := ecomplexity_comp_le (I := fullBoolInterpretation)
      (bitAdd (fun _ : Fin n => 0)) (fun y => y ∘ Fin.cast hm.symm)
    simp only [ecomplexity_wiring, add_zero] at hle
    rwa [← hfn1] at hle
  have h2 : ecomplexity fullBoolInterpretation (bitAdd (fun _ : Fin n => 0)) ≤
      ecomplexity fullBoolInterpretation (sumBits n) := by
    have hle := ecomplexity_comp_le (I := fullBoolInterpretation)
      (sumBits n) (fun y => y ∘ Fin.cast hm)
    simp only [ecomplexity_wiring, add_zero] at hle
    rwa [← hfn2] at hle
  have heq := le_antisymm h1 h2
  rw [← natCast_complexity (I := fullBoolInterpretation),
    ← natCast_complexity (I := fullBoolInterpretation)] at heq
  exact_mod_cast heq

/-- Upper bound for `SUM_n` from Theorem 1: `size(SUM_n) ≤ 4.5n - 2 ⌈log_2(n+1)⌉`. -/
theorem sumBits_size_le (n : ℕ) :
    (fullCircuitSize (sumBits n) : ℝ) ≤ 4.5 * n - 2 * Nat.clog 2 (n + 1) := by
  rw [fullCircuitSize_sumBits_eq n, ← outCount_zero_vec n]
  exact bitAdd_size_le (fun _ : Fin n => 0)

/-- Optimal size 11 circuit for `SUM_5` (Section 1 & Figure 7). -/
theorem sumBits_five_size_le : fullCircuitSize (sumBits 5) ≤ 11 := by
  let x0 : BitString 5 → Bool := fun x => x 0
  let x1 : BitString 5 → Bool := fun x => x 1
  let x2 : BitString 5 → Bool := fun x => x 2
  let x3 : BitString 5 → Bool := fun x => x 3
  let x4 : BitString 5 → Bool := fun x => x 4
  let u1 : BitString 5 → Bool := fun x => xor (x0 x) (x1 x)
  let u2 : BitString 5 → Bool := fun x => xor (x3 x) (x4 x)
  have hx0 : x0 ∈ inputs 5 := ⟨0, rfl⟩
  have hx1 : x1 ∈ inputs 5 := ⟨1, rfl⟩
  have hx2 : x2 ∈ inputs 5 := ⟨2, rfl⟩
  have hx3 : x3 ∈ inputs 5 := ⟨3, rfl⟩
  have hx4 : x4 ∈ inputs 5 := ⟨4, rfl⟩
  have hxor1 : Synthesis fullBoolInterpretation (inputs 5) {u1} 1 :=
    Synthesis.full_op2 xor hx0 hx1
  have hxor2 : Synthesis fullBoolInterpretation (inputs 5 ∪ {u1}) {u2} 1 :=
    Synthesis.full_op2 xor (Or.inl hx3) (Or.inl hx4)
  have h12 := hxor1.comp hxor2
  let b0 : BitString 5 → Bool := fun x => mdfaSum (u1 x) (x2 x) (u2 x)
  let a1 : BitString 5 → Bool := fun x => mdfaCarryFst (x1 x) (u1 x) (x2 x)
  let ax : BitString 5 → Bool := fun x => mdfaCarryXor (x1 x) (u1 x) (x2 x) (x3 x) (u2 x)
  let avail2 := inputs 5 ∪ ({u1} ∪ {u2})
  have hmdfa : Synthesis fullBoolInterpretation avail2 {b0, a1, ax} 8 :=
    synthesis_mdfa (Or.inl hx1) (Or.inr (Or.inl rfl))
      (Or.inl hx2) (Or.inl hx3) (Or.inr (Or.inr rfl))
  have h123 := h12.comp hmdfa
  let c2 : BitString 5 → Bool := fun x => pairedCarry (a1 x) (ax x)
  have hpc : Synthesis fullBoolInterpretation (inputs 5 ∪ (({u1} ∪ {u2}) ∪ {b0, a1, ax}))
      {c2} 1 :=
    synthesis_pairedCarry (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hcomb := h123.comp hpc
  have hsyn : Synthesis fullBoolInterpretation (inputs 5)
      (Set.range fun j : Fin (Nat.clog 2 6) => fun x => sumBits 5 x j) 11 := by
    refine hcomb.mono Set.Subset.rfl ?_ (by omega)
    rintro _ ⟨j, rfl⟩
    have hclog : Nat.clog 2 6 = 3 := by decide
    have hfun : (fun x => sumBits 5 x j) =
        if j.val = 0 then b0 else if j.val = 1 then ax else c2 := by
      funext x
      have hw : (∑ i : Fin 5, (x i).toNat) =
          (b0 x).toNat + 2 * ((ax x).toNat + 2 * (c2 x).toNat) := by
        have hm := mdfa_arith (x 1) (xor (x 0) (x 1)) (x 2) (x 3) (xor (x 3) (x 4))
        have hx01 : (xor (x 1) (xor (x 0) (x 1))) = x 0 := by cases x 0 <;> cases x 1 <;> rfl
        have hx34 : (xor (x 3) (xor (x 3) (x 4))) = x 4 := by cases x 3 <;> cases x 4 <;> rfl
        have hsum5 : (∑ i : Fin 5, (x i).toNat) =
            (x 0).toNat + (x 1).toNat + (x 2).toNat + (x 3).toNat + (x 4).toNat := by
          simp [Fin.sum_univ_five]
        have hp : (a1 x).toNat + (xor (a1 x) (ax x)).toNat =
            (ax x).toNat + 2 * (c2 x).toNat := by
          dsimp only [c2]
          rw [pairedCarry_eq]
          cases a1 x <;> cases ax x <;> rfl
        rw [hsum5]
        dsimp only [b0, a1, ax, x0, x1, x2, x3, x4, u1, u2] at hm hp ⊢
        rw [hx01, hx34] at hm
        linarith
      have htb (b_0 b_1 b_2 : Bool) (k : ℕ) (hk : k < 3) :
          (b_0.toNat + 2 * (b_1.toNat + 2 * b_2.toNat)).testBit k =
            if k = 0 then b_0 else if k = 1 then b_1 else b_2 := by
        rcases k with _ | _ | _ | k
        · cases b_0 <;> cases b_1 <;> cases b_2 <;> rfl
        · cases b_0 <;> cases b_1 <;> cases b_2 <;> rfl
        · cases b_0 <;> cases b_1 <;> cases b_2 <;> rfl
        · omega
      simp only [sumBits_apply]
      rw [hw, htb (b0 x) (ax x) (c2 x) j.val (by omega)]
      split_ifs <;> rfl
    have hmem : (fun x => sumBits 5 x j) ∈
        (({u1} ∪ {u2} ∪ {b0, a1, ax} ∪ {c2}) : Set (BitString 5 → Bool)) := by
      rw [hfun]
      split_ifs
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inr rfl)))
      · exact Or.inr rfl
    exact hmem
  obtain ⟨c, hc, hsize⟩ := hsyn.exists_circuit_outputs
  exact (complexity_le_of_computes c hc).trans hsize

/-! ### `ADD_n`, `MULT_n`, `BA_{n+1}^{0,0,1,...,n-1}`, and Section 6 `s^*` -/

private theorem synthesis_rippleAdder {k : ℕ} (n : ℕ) (hn : 1 ≤ n)
    (x y : Fin n → (Fin k → Bool) → Bool)
    (havx : ∀ i, x i ∈ inputs k) (havy : ∀ i, y i ∈ inputs k) :
    ∃ (sumB : Fin n → (Fin k → Bool) → Bool) (carryB : (Fin k → Bool) → Bool),
      (∀ z, (∑ i : Fin n, (x i z).toNat * 2 ^ i.val) +
          (∑ i : Fin n, (y i z).toNat * 2 ^ i.val) =
        (∑ i : Fin n, (sumB i z).toNat * 2 ^ i.val) + (carryB z).toNat * 2 ^ n) ∧
      Synthesis fullBoolInterpretation (inputs k)
        (insert carryB (Set.range sumB)) (5 * n - 3) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · let sb : (Fin k → Bool) → Bool := fun z => haSum (x 0 z) (y 0 z)
      let cb : (Fin k → Bool) → Bool := fun z => haCarry (x 0 z) (y 0 z)
      have hha := synthesis_halfAdder (havx 0) (havy 0)
      refine ⟨fun _ => sb, cb, fun z => by
        have har := ha_arith (x 0 z) (y 0 z)
        simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero,
          Fin.val_zero, pow_zero, mul_one]
        have hp2 : (2 : ℕ) ^ (0 + 1) = 2 := by decide
        dsimp only [sb, cb]
        rw [hp2, har]
        ring, ?_⟩
      refine hha.mono Set.Subset.rfl ?_ (by simp)
      intro g hg
      rcases hg with rfl | ⟨_, rfl⟩
      · exact Or.inr rfl
      · exact Or.inl rfl
    · obtain ⟨sumP, carryP, harP, hsynP⟩ :=
        ih (by omega) (fun i => x i.castSucc) (fun i => y i.castSucc)
          (fun i => havx i.castSucc) (fun i => havy i.castSucc)
      let sl : (Fin k → Bool) → Bool := fun z => faSum (x (Fin.last (m + 1)) z)
        (y (Fin.last (m + 1)) z) (carryP z)
      let cl : (Fin k → Bool) → Bool := fun z => faCarry (x (Fin.last (m + 1)) z)
        (y (Fin.last (m + 1)) z) (carryP z)
      have hfa : Synthesis fullBoolInterpretation
          (inputs k ∪ insert carryP (Set.range sumP)) {sl, cl} 5 :=
        synthesis_fullAdder (Or.inl (havx _)) (Or.inl (havy _)) (Or.inr (Set.mem_insert _ _))
      have hcomp := hsynP.comp hfa
      let fnS : Fin (m + 2) → (Fin k → Bool) → Bool := Fin.snoc sumP sl
      refine ⟨fnS, cl, fun z => ?_, ?_⟩
      · have hs1 : ∑ i : Fin (m + 2), (x i z).toNat * 2 ^ i.val =
            (∑ i : Fin (m + 1), (x i.castSucc z).toNat * 2 ^ i.val) +
              (x (Fin.last (m + 1)) z).toNat * 2 ^ (m + 1) := by
          rw [Fin.sum_univ_castSucc]; rfl
        have hs2 : ∑ i : Fin (m + 2), (y i z).toNat * 2 ^ i.val =
            (∑ i : Fin (m + 1), (y i.castSucc z).toNat * 2 ^ i.val) +
              (y (Fin.last (m + 1)) z).toNat * 2 ^ (m + 1) := by
          rw [Fin.sum_univ_castSucc]; rfl
        have hs3 : ∑ i : Fin (m + 2), (fnS i z).toNat * 2 ^ i.val =
            (∑ i : Fin (m + 1), (sumP i z).toNat * 2 ^ i.val) +
              (sl z).toNat * 2 ^ (m + 1) := by
          rw [Fin.sum_univ_castSucc]
          simp only [fnS, Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
        have hfa_z := fa_arith (x (Fin.last (m + 1)) z) (y (Fin.last (m + 1)) z) (carryP z)
        have hp_z := harP z
        have hpow2 : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by rw [pow_succ]; ring
        have hmul : ((x (Fin.last (m + 1)) z).toNat + (y (Fin.last (m + 1)) z).toNat +
            (carryP z).toNat) * 2 ^ (m + 1) =
            ((sl z).toNat + 2 * (cl z).toNat) * 2 ^ (m + 1) := by
          dsimp only [sl, cl]
          rw [hfa_z]
        rw [hs1, hs2, hs3, hpow2]
        calc
          ∑ i : Fin (m + 1), (x i.castSucc z).toNat * 2 ^ i.val +
              (x (Fin.last (m + 1)) z).toNat * 2 ^ (m + 1) +
            (∑ i : Fin (m + 1), (y i.castSucc z).toNat * 2 ^ i.val +
              (y (Fin.last (m + 1)) z).toNat * 2 ^ (m + 1))
          _ = (∑ i : Fin (m + 1), (x i.castSucc z).toNat * 2 ^ i.val +
                ∑ i : Fin (m + 1), (y i.castSucc z).toNat * 2 ^ i.val) +
              ((x (Fin.last (m + 1)) z).toNat + (y (Fin.last (m + 1)) z).toNat) *
                2 ^ (m + 1) := by ring
          _ = (∑ i : Fin (m + 1), (sumP i z).toNat * 2 ^ i.val +
                (carryP z).toNat * 2 ^ (m + 1)) +
              ((x (Fin.last (m + 1)) z).toNat + (y (Fin.last (m + 1)) z).toNat) *
                2 ^ (m + 1) := by rw [hp_z]
          _ = ∑ i : Fin (m + 1), (sumP i z).toNat * 2 ^ i.val +
              ((x (Fin.last (m + 1)) z).toNat + (y (Fin.last (m + 1)) z).toNat +
                (carryP z).toNat) * 2 ^ (m + 1) := by ring
          _ = ∑ i : Fin (m + 1), (sumP i z).toNat * 2 ^ i.val +
              ((sl z).toNat + 2 * (cl z).toNat) * 2 ^ (m + 1) := by rw [hmul]
          _ = ∑ i : Fin (m + 1), (sumP i z).toNat * 2 ^ i.val + (sl z).toNat * 2 ^ (m + 1) +
              (cl z).toNat * (2 * 2 ^ (m + 1)) := by ring
      · refine hcomp.mono Set.Subset.rfl ?_ (by omega)
        intro g hg
        rcases hg with rfl | ⟨j, rfl⟩
        · exact Or.inr (Or.inr rfl)
        · cases j using Fin.lastCases with
          | last =>
            dsimp only [fnS]; rw [Fin.snoc_last]; exact Or.inr (Or.inl rfl)
          | cast j =>
            dsimp only [fnS]; rw [Fin.snoc_castSucc]; exact Or.inl (Or.inr ⟨j, rfl⟩)

/-- Upper bound for `ADD_n` via the ripple-carry adder (Section 1 & 5.1):
`size(ADD_n) ≤ 5n - 3` for `n ≥ 1`. -/
theorem addBits_size_le (n : ℕ) (hn : 1 ≤ n) :
    fullCircuitSize (addBits n) ≤ 5 * n - 3 := by
  obtain ⟨sumB, carryB, har, hsyn⟩ :=
    synthesis_rippleAdder n hn (fun i z => z (Fin.castAdd n i)) (fun i z => z (Fin.natAdd n i))
      (fun i => ⟨Fin.castAdd n i, rfl⟩) (fun i => ⟨Fin.natAdd n i, rfl⟩)
  have hsyn' : Synthesis fullBoolInterpretation (inputs (n + n))
      (Set.range fun j : Fin (n + 1) => fun z => addBits n z j) (5 * n - 3) := by
    refine hsyn.mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    let fnB : Fin (n + 1) → BitString (n + n) → Bool := Fin.snoc sumB carryB
    have hfun : (fun z => addBits n z j) = fnB j := by
      funext z
      simp only [addBits_apply, har z]
      have hw_sum : (∑ i : Fin n, (sumB i z).toNat * 2 ^ i.val) + (carryB z).toNat * 2 ^ n =
          ∑ i : Fin (n + 1), (fnB i z).toNat * 2 ^ i.val := by
        rw [Fin.sum_univ_castSucc]
        simp only [fnB, Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
      rw [hw_sum]
      exact snoc_testBit sumB carryB z j
    change (fun z => addBits n z j) ∈ insert carryB (Set.range sumB)
    rw [hfun]
    cases j using Fin.lastCases with
    | last => dsimp only [fnB]; rw [Fin.snoc_last]; exact Set.mem_insert _ _
    | cast j => dsimp only [fnB]; rw [Fin.snoc_castSucc]; exact Set.mem_insert_of_mem _ ⟨j, rfl⟩
  obtain ⟨c, hc, hsize⟩ := hsyn'.exists_circuit_outputs
  exact (complexity_le_of_computes c hc).trans hsize

private theorem activePositions_multProd (n : ℕ) (hn : 2 ≤ n) :
    let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
    let sProd : Fin (n * n) → ℕ := fun k => (e.symm k).1.val + (e.symm k).2.val
    activePositions sProd = Finset.range (2 * n) := by
  intro e sProd
  ext k
  rw [mem_activePositions_iff, Finset.mem_range]
  have hsum_pow : ∑ i : Fin (n * n), 2 ^ sProd i = (2 ^ n - 1) * (2 ^ n - 1) := by
    have heq := Fintype.sum_equiv e.symm (fun i : Fin (n * n) => 2 ^ sProd i)
      (fun ij : Fin n × Fin n => 2 ^ ij.1.val * 2 ^ ij.2.val)
      (fun i => by simp [sProd, pow_add])
    rw [heq, Fintype.sum_prod_type]
    dsimp only
    rw [← Finset.sum_mul_sum]
    have hg := geom_sum_fin n
    have hs : ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by omega
    rw [hs]
  constructor
  · rintro ⟨x, hx⟩
    by_contra hge
    have hge' : 2 * n ≤ k := Nat.le_of_not_lt hge
    have hws : weightedSum sProd x < 2 ^ (2 * n) := by
      have hle : weightedSum sProd x ≤ (2 ^ n - 1) * (2 ^ n - 1) :=
        (weightedSum_le_sum_pow sProd x).trans hsum_pow.le
      have hprod : (2 ^ n - 1) * (2 ^ n - 1) < 2 ^ (2 * n) := by
        obtain ⟨a, ha⟩ : ∃ a, 2 ^ n = a + 1 :=
          ⟨2 ^ n - 1, (Nat.sub_add_cancel (Nat.two_pow_pos n)).symm⟩
        rw [two_mul, pow_add]
        simp only [ha, Nat.add_sub_cancel]
        nlinarith
      omega
    have hlt_k : weightedSum sProd x < 2 ^ k :=
      hws.trans_le (Nat.pow_le_pow_right (by omega) hge')
    rw [Nat.testBit_eq_false_of_lt hlt_k] at hx
    cases hx
  · intro hk
    by_cases htop : k = 2 * n - 1
    · subst htop
      refine ⟨fun _ => true, ?_⟩
      have hval : weightedSum sProd (fun _ => true) = (2 ^ n - 1) * (2 ^ n - 1) := by
        rw [weightedSum_eq]
        simp only [Bool.toNat_true, one_mul]
        exact hsum_pow
      obtain ⟨a, ha⟩ : ∃ a, 2 ^ n = a + 1 :=
        ⟨2 ^ n - 1, (Nat.sub_add_cancel (Nat.two_pow_pos n)).symm⟩
      have hlo : 2 ^ (2 * n - 1) ≤ (2 ^ n - 1) * (2 ^ n - 1) := by
        have hpow4 : 4 ≤ 2 ^ n := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
        have ha3 : 3 ≤ a := by omega
        have hpow_rel : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
          rw [← pow_succ']; congr 1; omega
        have hpow_sq : 2 ^ (2 * n) = 2 ^ n * 2 ^ n := by rw [two_mul, pow_add]
        simp only [ha, Nat.add_sub_cancel] at hpow_sq ⊢
        nlinarith
      have hhi : (2 ^ n - 1) * (2 ^ n - 1) < 2 ^ ((2 * n - 1) + 1) := by
        have heq2n : (2 * n - 1) + 1 = 2 * n := by omega
        rw [heq2n, two_mul, pow_add]
        simp only [ha, Nat.add_sub_cancel]
        nlinarith
      have htb : ∀ w t : ℕ, 2 ^ t ≤ w → w < 2 ^ (t + 1) → w.testBit t = true := by
        intro w t hw1 hw2
        have hdiv : w / 2 ^ t = 1 := by
          rw [pow_succ, Nat.mul_two] at hw2
          exact Nat.div_eq_of_lt_le (by simpa using hw1) (by omega)
        have htbe : ∀ w' t', w'.testBit t' = (w' / 2 ^ t').testBit 0 := by
          intro w' t'
          induction t' generalizing w' with
          | zero => simp
          | succ t' iht => rw [Nat.testBit_succ, iht (w' / 2), Nat.div_div_eq_div_mul, pow_succ']
        rw [htbe, hdiv]; rfl
      exact htb _ _ (hval ▸ hlo) (hval ▸ hhi)
    · have hle : k ≤ 2 * n - 2 := by omega
      obtain ⟨i0, j0, hij⟩ : ∃ (i0 j0 : Fin n), i0.val + j0.val = k := by
        by_cases hkn : k < n
        · exact ⟨⟨k, hkn⟩, ⟨0, by omega⟩, by simp⟩
        · exact ⟨⟨n - 1, by omega⟩, ⟨k - (n - 1), by omega⟩, by simp; omega⟩
      let idx := e (i0, j0)
      refine ⟨fun p => decide (p = idx), ?_⟩
      have hws : weightedSum sProd (fun p => decide (p = idx)) = 2 ^ k := by
        rw [weightedSum_eq]
        rw [Finset.sum_eq_single idx]
        · simp [idx, sProd, hij]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ idx) h
      rw [hws]
      exact @Nat.testBit_two_pow_self k

/-- Upper bound for `MULT_n` via Theorem 1 on partial products (Section 1 & 5.2):
`size(MULT_n) ≤ 5.5 n^2 - 4 n` for `n = 0` or `n ≥ 2`. -/
theorem multBits_size_le (n : ℕ) (hn : n = 0 ∨ 2 ≤ n) :
    (fullCircuitSize (multBits n) : ℝ) ≤ 5.5 * n ^ 2 - 4 * n := by
  rcases hn with rfl | hn2
  · have hz : fullCircuitSize (multBits 0) = 0 := by
      let c : Circuit (fullSignature 2 Bool) 0 0 := Circuit.wiring _ Fin.elim0
      have hc : c.Computes fullBoolInterpretation (multBits 0) := by
        intro x; funext j; exact j.elim0
      exact Nat.eq_zero_of_le_zero ((complexity_le_of_computes c hc).trans (by simp [c]))
    simp only [hz, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_self, le_refl]
  · let e : Fin n × Fin n ≃ Fin (n * n) := finProdFinEquiv
    let sProd : Fin (n * n) → ℕ := fun k => (e.symm k).1.val + (e.symm k).2.val
    let prodIn : Fin (n * n) → BitString (n + n) → Bool := fun k x =>
      x (Fin.castAdd n (e.symm k).1) && x (Fin.natAdd n (e.symm k).2)
    have hstep1 : ∃ c1 : Circuit (fullSignature 2 Bool) (n + n) (n * n),
        c1.Computes fullBoolInterpretation (fun x k => prodIn k x) ∧ c1.size ≤ n * n := by
      have hsyn : Synthesis fullBoolInterpretation (inputs (n + n))
          (Set.range prodIn) (n * n) := by
        have hpart : ∀ (L : List (Fin (n * n))),
            Synthesis fullBoolInterpretation (inputs (n + n))
              {g | ∃ k ∈ L, prodIn k = g} L.length := by
          intro L
          induction L with
          | nil =>
            exact Synthesis.of_subset fun g hg => by rcases hg with ⟨k, hk, _⟩; simp at hk
          | cons k rest ih =>
            have hk : Synthesis fullBoolInterpretation (inputs (n + n)) {prodIn k} 1 :=
              Synthesis.full_op2 and ⟨Fin.castAdd n (e.symm k).1, rfl⟩
                ⟨Fin.natAdd n (e.symm k).2, rfl⟩
            have hcomp := hk.union ih
            refine hcomp.mono Set.Subset.rfl ?_ (by simp; omega)
            rintro g ⟨j, hj, rfl⟩
            rcases List.mem_cons.mp hj with rfl | hj'
            · exact Or.inl rfl
            · exact Or.inr ⟨j, hj', rfl⟩
        have hfin := hpart (List.finRange (n * n))
        simp only [List.length_finRange] at hfin
        refine hfin.mono Set.Subset.rfl ?_ le_rfl
        rintro _ ⟨k, rfl⟩
        exact ⟨k, List.mem_finRange k, rfl⟩
      obtain ⟨c1, hc1, hsz1⟩ := hsyn.exists_circuit_outputs
      exact ⟨c1, hc1, hsz1⟩
    obtain ⟨c1, hc1, hsz1⟩ := hstep1
    obtain ⟨c2, hc2, hsz2⟩ :=
      exists_computes_size_eq_complexity (I := fullBoolInterpretation) (f := bitAdd sProd)
    have hact : activePositions sProd = Finset.range (2 * n) := activePositions_multProd n hn2
    have hm_out : outCount sProd = n + n := by
      rw [outCount_eq, hact, Finset.card_range]; omega
    have hcomp_fn : (fun x j => (c2.eval fullBoolInterpretation
        (c1.eval fullBoolInterpretation x)) (Fin.cast hm_out.symm j)) = multBits n := by
      funext x j
      rw [hc1 x, hc2]
      have hs : outSig sProd (Fin.cast hm_out.symm j) = j.val := by
        have hsig_id : outSig sProd (Fin.cast hm_out.symm j) = (Fin.cast hm_out.symm j).val := by
          refine strictMono_eq_val_of_lt (strictMono_outSig sProd) (fun i => ?_) _
          have hm := outSig_mem_activePositions sProd i
          rw [hact, Finset.mem_range] at hm
          omega
        exact hsig_id
      have hprod_sum : (∑ i : Fin n, (x (Fin.castAdd n i)).toNat * 2 ^ i.val) *
          (∑ m : Fin n, (x (Fin.natAdd n m)).toNat * 2 ^ m.val) =
          weightedSum sProd (fun k => prodIn k x) := by
        rw [Finset.sum_mul_sum, weightedSum_eq]
        have heq := Fintype.sum_equiv e
          (fun ij : Fin n × Fin n =>
            (x (Fin.castAdd n ij.1)).toNat * 2 ^ ij.1.val *
              ((x (Fin.natAdd n ij.2)).toNat * 2 ^ ij.2.val))
          (fun k : Fin (n * n) => (prodIn k x).toNat * 2 ^ sProd k)
          (fun ij => by
            simp only [sProd, prodIn, e.symm_apply_apply, pow_add]
            cases x (Fin.castAdd n ij.1) <;> cases x (Fin.natAdd n ij.2) <;> simp)
        rw [Fintype.sum_prod_type] at heq
        exact heq
      simp only [bitAdd_apply, multBits_apply, hs, hprod_sum]
    let cOut : Circuit (fullSignature 2 Bool) (n + n) (n + n) :=
      ((Circuit.wiring (fullSignature 2 Bool) (Fin.cast hm_out.symm)).comp c2).comp c1
    have hcOut : cOut.Computes fullBoolInterpretation (multBits n) := by
      intro x
      ext j
      simpa [cOut] using congrFun (congrFun hcomp_fn x) j
    have hszOut : cOut.size ≤ fullCircuitSize (bitAdd sProd) + n * n := by
      have hc2 : c2.size = fullCircuitSize (bitAdd sProd) := hsz2
      simp only [cOut, Circuit.size_comp, Circuit.size_wiring]
      omega
    have hthm1 := bitAdd_size_mul_two_le sProd
    have hbound : 2 * fullCircuitSize (multBits n) ≤ 11 * (n * n) - 8 * n := by
      have hle : fullCircuitSize (multBits n) ≤ cOut.size := complexity_le_of_computes cOut hcOut
      have hmul : 2 * fullCircuitSize (bitAdd sProd) ≤ 9 * (n * n) - 4 * (n + n) := by
        simpa [hm_out] using hthm1
      have h9 : 8 * n ≤ 9 * (n * n) := by nlinarith
      have h11 : 8 * n ≤ 11 * (n * n) := by omega
      omega
    have hbound_r : (2 * fullCircuitSize (multBits n) : ℝ) ≤ 11 * (n : ℝ) ^ 2 - 8 * n := by
      have hge : 8 * n ≤ 11 * (n * n) := by nlinarith
      have hn' : 2 * fullCircuitSize (multBits n) + 8 * n ≤ 11 * (n * n) := by omega
      have hr : (2 * fullCircuitSize (multBits n) + 8 * n : ℝ) ≤ (11 * (n * n) : ℝ) := by
        exact_mod_cast hn'
      linarith [show (n : ℝ) ^ 2 = (n * n : ℝ) by ring]
    linarith

private theorem activePositions_addBitSig (n : ℕ) :
    activePositions (addBitSig n) = Finset.range (n + 1) := by
  ext k
  rw [mem_activePositions_iff_sum_ge, Finset.mem_range]
  have hsum_all : ∑ i : Fin (n + 1), 2 ^ addBitSig n i = 2 ^ n := by
    rw [Fin.sum_univ_succ]
    simp only [addBitSig_zero, addBitSig_succ, pow_zero]
    have hg := geom_sum_fin n
    omega
  constructor
  · intro hle
    by_contra hge
    have hge' : n + 1 ≤ k := Nat.le_of_not_lt hge
    have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => addBitSig n i ≤ k),
        2 ^ addBitSig n i ≤ ∑ i : Fin (n + 1), 2 ^ addBitSig n i :=
      Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    have hlt : 2 ^ n < 2 ^ k := Nat.pow_lt_pow_right (by omega) hge'
    omega
  · intro hlt
    by_cases hkn : k = n
    · rw [hkn]
      have hf : Finset.univ.filter (fun i : Fin (n + 1) => addBitSig n i ≤ n) = Finset.univ := by
        ext i
        rw [Finset.mem_filter, iff_true_intro (Finset.mem_univ i), true_and, iff_true]
        cases i using Fin.cases with
        | zero => simp [addBitSig_zero]
        | succ i =>
          simp only [addBitSig_succ]
          exact Nat.le_of_lt i.isLt
      rw [hf, hsum_all]
    · have hk_lt : k < n := by omega
      have hterm : addBitSig n (Fin.succ ⟨k, hk_lt⟩) = k := by
        simp only [addBitSig_succ]
      have hmem : Fin.succ ⟨k, hk_lt⟩ ∈
          Finset.univ.filter (fun i : Fin (n + 1) => addBitSig n i ≤ k) := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [hterm]⟩
      calc 2 ^ k = 2 ^ addBitSig n (Fin.succ ⟨k, hk_lt⟩) := by rw [hterm]
        _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => addBitSig n i ≤ k),
            2 ^ addBitSig n i :=
          Finset.single_le_sum (f := fun i => 2 ^ addBitSig n i) (fun _ _ => Nat.zero_le _) hmem

private theorem outCount_addBitSig (n : ℕ) : outCount (addBitSig n) = n + 1 := by
  rw [outCount_eq, activePositions_addBitSig n, Finset.card_range]

private theorem synthesis_ha_chain {k : ℕ} (m : ℕ) (avail : Set (BitString k → Bool))
    (t0 : BitString k → Bool) (xs : Fin m → BitString k → Bool)
    (ht0 : t0 ∈ avail) (hxs : ∀ i, xs i ∈ avail) :
    ∃ (ys : Fin m → BitString k → Bool) (carry : BitString k → Bool),
      (∀ z, (t0 z).toNat + ∑ i : Fin m, (xs i z).toNat * 2 ^ i.val =
        (∑ i : Fin m, (ys i z).toNat * 2 ^ i.val) + (carry z).toNat * 2 ^ m) ∧
      Synthesis fullBoolInterpretation avail (insert carry (Set.range ys)) (2 * m) := by
  induction m generalizing avail t0 with
  | zero =>
    exact ⟨Fin.elim0, t0, fun z => by simp,
      Synthesis.of_subset fun g hg => by
        rcases hg with rfl | ⟨i, rfl⟩
        · exact ht0
        · exact i.elim0⟩
  | succ m ih =>
    let y0 : BitString k → Bool := fun z => haSum (t0 z) (xs 0 z)
    let c1 : BitString k → Bool := fun z => haCarry (t0 z) (xs 0 z)
    have hha := synthesis_halfAdder ht0 (hxs 0)
    let avail' := avail ∪ {y0, c1}
    obtain ⟨ys', carry, har', hsyn'⟩ :=
      ih avail' c1 (fun i => xs i.succ) (by simp [avail', c1])
        (fun i => Or.inl (hxs i.succ))
    have hcomp := hha.comp hsyn'
    refine ⟨Fin.cons y0 ys', carry, fun z => ?_, ?_⟩
    · rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, pow_zero, mul_one]
      have har0 := ha_arith (t0 z) (xs 0 z)
      have har1 := har' z
      have hpow : ∀ (a : Fin m), 2 ^ a.succ.val = 2 * 2 ^ a.val := fun a => by
        rw [Fin.val_succ, pow_succ]; ring
      simp_rw [hpow]
      have hsum_eq1 : (∑ i : Fin m, (xs i.succ z).toNat * (2 * 2 ^ i.val)) =
          2 * ∑ i : Fin m, (xs i.succ z).toNat * 2 ^ i.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      have hsum_eq2 : (∑ i : Fin m, (ys' i z).toNat * (2 * 2 ^ i.val)) =
          2 * ∑ i : Fin m, (ys' i z).toNat * 2 ^ i.val := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_eq1, hsum_eq2, pow_succ]
      dsimp only [y0, c1] at har0 har1 ⊢
      linarith
    · refine hcomp.mono Set.Subset.rfl ?_ (by omega)
      intro g hg
      rcases hg with rfl | ⟨i, rfl⟩
      · exact Or.inr (Set.mem_insert _ _)
      · cases i using Fin.cases with
        | zero => exact Or.inl (Or.inl rfl)
        | succ i => exact Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

/-- Adding a single bit to an `n`-bit number costs at most `2n` gates (Section 4 & Figure 10). -/
theorem addBitSig_size_le (n : ℕ) : fullCircuitSize (bitAdd (addBitSig n)) ≤ 2 * n := by
  have hm : outCount (addBitSig n) = n + 1 := outCount_addBitSig n
  obtain ⟨ys, carry, har, hsyn⟩ :=
    synthesis_ha_chain n (inputs (n + 1)) (fun z => z 0) (fun i z => z i.succ)
      ⟨0, rfl⟩ (fun i => ⟨i.succ, rfl⟩)
  have hsyn' : Synthesis fullBoolInterpretation (inputs (n + 1))
      (Set.range fun j : Fin (outCount (addBitSig n)) => fun z => bitAdd (addBitSig n) z j)
      (2 * n) := by
    refine hsyn.mono Set.Subset.rfl ?_ le_rfl
    rintro _ ⟨j, rfl⟩
    have hj_sig : outSig (addBitSig n) j = j.val := by
      refine strictMono_eq_val_of_lt (strictMono_outSig (addBitSig n)) (fun i => ?_) j
      have hmem := outSig_mem_activePositions (addBitSig n) i
      rw [activePositions_addBitSig n, Finset.mem_range] at hmem
      rw [hm]
      exact hmem
    let j' : Fin (n + 1) := Fin.cast hm j
    have hj_val : j'.val = j.val := rfl
    let fnB : Fin (n + 1) → BitString (n + 1) → Bool := Fin.snoc ys carry
    have hfun : (fun z => bitAdd (addBitSig n) z j) = fnB j' := by
      funext z
      have hws : weightedSum (addBitSig n) z =
          ∑ i : Fin (n + 1), (fnB i z).toNat * 2 ^ i.val := by
        rw [weightedSum_eq, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [fnB, addBitSig_zero, addBitSig_succ, pow_zero, mul_one,
          Fin.val_castSucc, Fin.val_last, Fin.snoc_castSucc, Fin.snoc_last]
        exact har z
      simp only [bitAdd_apply, hj_sig, hws, ← hj_val]
      exact snoc_testBit ys carry z j'
    change (fun z => bitAdd (addBitSig n) z j) ∈ insert carry (Set.range ys)
    rw [hfun]
    cases j' using Fin.lastCases with
    | last => dsimp only [fnB]; rw [Fin.snoc_last]; exact Set.mem_insert _ _
    | cast i => dsimp only [fnB]; rw [Fin.snoc_castSucc]; exact Set.mem_insert_of_mem _ ⟨i, rfl⟩
  obtain ⟨c, hc, hsize⟩ := hsyn'.exists_circuit_outputs
  exact (complexity_le_of_computes c hc).trans hsize

/-- Section 6 tightness family `s^* = (0, 0, 0, 0, 1, 1, ..., k, k)` of length `n = 2k + 4`. -/
@[expose] def starSig (k : ℕ) : Fin (2 * k + 4) → ℕ := fun i =>
  if i.val < 4 then 0 else (i.val - 2) / 2

private theorem starSig_sum_all (k : ℕ) : ∑ i : Fin (2 * k + 4), 2 ^ starSig k i = 2 ^ (k + 2) := by
  induction k with
  | zero =>
    rw [Fin.sum_univ_four]
    simp [starSig]
  | succ m ihm =>
    have hsplit : ∑ i : Fin (2 * (m + 1) + 4), 2 ^ starSig (m + 1) i =
        (∑ i : Fin (2 * m + 4), 2 ^ starSig m i) + 2 ^ (m + 1) + 2 ^ (m + 1) := by
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hlast1 : starSig (m + 1) (Fin.last (2 * (m + 1) + 3)) = m + 1 := by
        simp only [starSig, Fin.val_last]; split_ifs <;> omega
      have hlast2 : starSig (m + 1) (Fin.last (2 * (m + 1) + 2)).castSucc = m + 1 := by
        simp only [starSig, Fin.val_castSucc, Fin.val_last]; split_ifs <;> omega
      have hcast : ∀ i : Fin (2 * m + 4),
          starSig (m + 1) ⟨i.val, by omega⟩ = starSig m i := fun i => by
        simp only [starSig]
      have hsum_eq : ∑ i : Fin (2 * (m + 1) + 2),
          2 ^ starSig (m + 1) i.castSucc.castSucc =
          ∑ i : Fin (2 * m + 4), 2 ^ starSig m i := by
        refine (Finset.sum_equiv (finCongr (by omega : 2 * m + 4 = 2 * (m + 1) + 2))
          (fun _ => by simp) (fun i _ => ?_)).symm
        exact congrArg (2 ^ ·) (hcast i).symm
      rw [hlast1, hlast2, hsum_eq]
    rw [hsplit, ihm, pow_succ, pow_succ]
    ring

theorem starSig_outCount (k : ℕ) : outCount (starSig k) = k + 3 := by
  have hact : activePositions (starSig k) = Finset.range (k + 3) := by
    ext t
    rw [mem_activePositions_iff_sum_ge, Finset.mem_range]
    constructor
    · intro hle
      by_contra hge
      have hge' : k + 3 ≤ t := Nat.le_of_not_lt hge
      have hsub : ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 4) => starSig k i ≤ t),
          2 ^ starSig k i ≤ ∑ i : Fin (2 * k + 4), 2 ^ starSig k i :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      have hlt : 2 ^ (k + 2) < 2 ^ t := Nat.pow_lt_pow_right (by omega) hge'
      have hs := starSig_sum_all k
      omega
    · intro hlt
      rcases t with _ | m
      · have hval0 : starSig k 0 = 0 := by simp [starSig]
        have h0 : (0 : Fin (2 * k + 4)) ∈
            Finset.univ.filter (fun i : Fin (2 * k + 4) => starSig k i ≤ 0) := by
          rw [Finset.mem_filter]
          exact ⟨Finset.mem_univ _, by rw [hval0]⟩
        calc 2 ^ 0 = 2 ^ starSig k 0 := by rw [hval0]
          _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 4) => starSig k i ≤ 0),
              2 ^ starSig k i :=
            Finset.single_le_sum (f := fun i => 2 ^ starSig k i) (fun _ _ => Nat.zero_le _) h0
      · by_cases htop : k + 1 ≤ m + 1
        · have hf : Finset.univ.filter (fun i : Fin (2 * k + 4) => starSig k i ≤ m + 1) =
              Finset.univ := by
            ext i
            rw [Finset.mem_filter, iff_true_intro (Finset.mem_univ i), true_and, iff_true]
            have hi := i.isLt
            simp only [starSig]
            split_ifs <;> omega
          rw [hf, starSig_sum_all k]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        · have hm1 : m + 1 ≤ k := by omega
          have hval : starSig k ⟨2 * (m + 1) + 2, by omega⟩ = m + 1 := by
            simp only [starSig]; split_ifs <;> omega
          have hmem : (⟨2 * (m + 1) + 2, by omega⟩ : Fin (2 * k + 4)) ∈
              Finset.univ.filter (fun i : Fin (2 * k + 4) => starSig k i ≤ m + 1) := by
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by rw [hval]⟩
          calc 2 ^ (m + 1) = 2 ^ starSig k ⟨2 * (m + 1) + 2, by omega⟩ := by rw [hval]
            _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * k + 4) => starSig k i ≤ m + 1),
                2 ^ starSig k i :=
              Finset.single_le_sum (f := fun i => 2 ^ starSig k i) (fun _ _ => Nat.zero_le _) hmem
  rw [outCount_eq, hact, Finset.card_range]

theorem starSig_bound_eq (k : ℕ) :
    (4.5 : ℝ) * (2 * k + 4 : ℕ) - 2 * outCount (starSig k) =
      3.5 * (2 * k + 4 : ℕ) - 2 := by
  rw [starSig_outCount k]
  push_cast
  ring

end Papers.lipics_stacs_2026_46
