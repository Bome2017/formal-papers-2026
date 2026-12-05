module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.UnprovabilityKOBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.BitLength
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Succinct Representation of Uniform Circuit Families (Section 5.1 Helper)

This module provides the roots, succinct 6-tuple encoding, direct-connectivity language `L'_{dc}`,
`UniformCircuitFamily`, and `lemma_succ_rep` (`unprovability.tex:7-21`), plus pure-`ℕ` asymptotic
fitting thresholds for tuple padding (`O(n^{1/(3k)}) ≤ ⌈n^{1/(2k)}⌉`) and advice packing
(`O(n^{1/2} log n) ≤ ⌊n^{2/3}⌋`).
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal
open FirstOrder FirstOrder.Language

/-! ### Integer Roots `⌊n^{1/r}⌋` and `⌈n^{1/r}⌉` -/

/-- Exact integer `⌊n^{1/r}⌋`: the largest `m ≤ n` with `m ^ r ≤ n`. -/
def floorRoot (r n : ℕ) : ℕ := Nat.findGreatest (fun m => m ^ r ≤ n) n

/-- Exact integer `⌈n^{1/r}⌉`: the least `m` with `n ≤ m ^ r` (for `r ≥ 1`, else `0`). -/
def ceilRoot (r n : ℕ) : ℕ :=
  if h : r = 0 then 0 else Nat.find (⟨n, Nat.le_self_pow h n⟩ : ∃ m, n ≤ m ^ r)

theorem floorRoot_le (r n : ℕ) : floorRoot r n ≤ n := Nat.findGreatest_le n

theorem floorRoot_pow_le {r n : ℕ} (hr : 1 ≤ r) : (floorRoot r n) ^ r ≤ n :=
  Nat.findGreatest_spec (P := fun m => m ^ r ≤ n) (m := 0) (Nat.zero_le n)
    (by rw [zero_pow (by omega)]; exact Nat.zero_le n)

theorem lt_succ_floorRoot_pow {r n : ℕ} (hr : 1 ≤ r) : n < (floorRoot r n + 1) ^ r := by
  by_contra hle
  push Not at hle
  by_cases hle_n : floorRoot r n + 1 ≤ n
  · have h := Nat.le_findGreatest (P := fun m => m ^ r ≤ n) hle_n hle
    change floorRoot r n + 1 ≤ floorRoot r n at h
    omega
  · have hge : n ≤ floorRoot r n := by omega
    have hpow : (n + 1) ^ r ≤ (floorRoot r n + 1) ^ r := Nat.pow_le_pow_left (by omega) r
    have hlt : n < (n + 1) ^ r :=
      lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by omega) (n + 1))
    omega

theorem floorRoot_le_of_lt_pow {r n m : ℕ} (h : n < (m + 1) ^ r) : floorRoot r n ≤ m := by
  by_cases hr : 1 ≤ r
  · by_contra hgt
    have h1 : m + 1 ≤ floorRoot r n := by omega
    have h2 : (m + 1) ^ r ≤ (floorRoot r n) ^ r := Nat.pow_le_pow_left h1 r
    have h3 := floorRoot_pow_le (n := n) hr
    omega
  · have hr0 : r = 0 := by omega
    subst hr0
    simp only [pow_zero] at h
    have hn0 : n = 0 := by omega
    subst hn0
    have := floorRoot_le 0 0
    omega

theorem floorRoot_zero (r : ℕ) : floorRoot r 0 = 0 := by
  have := floorRoot_le r 0; omega

theorem le_ceilRoot_pow {r n : ℕ} (hr : 1 ≤ r) : n ≤ (ceilRoot r n) ^ r := by
  have hne : r ≠ 0 := by omega
  simp only [ceilRoot, hne, ↓reduceDIte]
  exact Nat.find_spec (⟨n, Nat.le_self_pow hne n⟩ : ∃ m, n ≤ m ^ r)

theorem ceilRoot_le_of_le_pow {r n m : ℕ} (hr : 1 ≤ r) (h : n ≤ m ^ r) : ceilRoot r n ≤ m := by
  have hne : r ≠ 0 := by omega
  simp only [ceilRoot, hne, ↓reduceDIte]
  exact Nat.find_min' _ h

theorem ceilRoot_le {r n : ℕ} (hr : 1 ≤ r) : ceilRoot r n ≤ n :=
  ceilRoot_le_of_le_pow hr (Nat.le_self_pow (by omega) n)

theorem ceilRoot_zero {r : ℕ} (hr : 1 ≤ r) : ceilRoot r 0 = 0 := by
  have := ceilRoot_le (n := 0) hr; omega

theorem ceilRoot_pos_of_pos {r n : ℕ} (hr : 1 ≤ r) (hn : 1 ≤ n) : 1 ≤ ceilRoot r n := by
  by_contra h0
  have hzero : ceilRoot r n = 0 := by omega
  have hle := le_ceilRoot_pow (n := n) hr
  rw [hzero, zero_pow (by omega)] at hle
  omega

/-- Exact reduction `⌈n^{1/r}⌉ = if n = 0 then 0 else ⌊(n-1)^{1/r}⌋ + 1` for `r ≥ 1`. -/
theorem ceilRoot_eq_ite_floorRoot {r n : ℕ} (hr : 1 ≤ r) :
    ceilRoot r n = if n = 0 then 0 else floorRoot r (n - 1) + 1 := by
  split_ifs with hn
  · subst hn; exact ceilRoot_zero hr
  · have hpos : 1 ≤ n := by omega
    have hle : ceilRoot r n ≤ floorRoot r (n - 1) + 1 := by
      have hlt := lt_succ_floorRoot_pow (n := n - 1) hr
      exact ceilRoot_le_of_le_pow hr (by omega)
    have hge : floorRoot r (n - 1) + 1 ≤ ceilRoot r n := by
      by_contra hlt
      have hle' : ceilRoot r n ≤ floorRoot r (n - 1) := by omega
      have hpow1 : (ceilRoot r n) ^ r ≤ (floorRoot r (n - 1)) ^ r := Nat.pow_le_pow_left hle' r
      have hpow2 : (floorRoot r (n - 1)) ^ r ≤ n - 1 := floorRoot_pow_le hr
      have hpow3 : n ≤ (ceilRoot r n) ^ r := le_ceilRoot_pow hr
      omega
    omega

theorem ceilRoot_le_floorRoot_succ {r n : ℕ} (hr : 1 ≤ r) : ceilRoot r n ≤ floorRoot r n + 1 :=
  ceilRoot_le_of_le_pow hr (lt_succ_floorRoot_pow hr).le

private theorem floorRoot_foldl_eq (r : ℕ) (hr : 1 ≤ r) (x : List Bool) :
    (x.foldl (fun (st : ℕ × ℕ) _ =>
      let k := st.1 + 1
      if k ^ r ≤ x.length then (k, k) else (k, st.2)) (0, 0)).2 = floorRoot r x.length := by
  suffices ∀ (n : ℕ) (l : List Bool) (k b : ℕ), b ≤ k →
      (∀ j ≤ k, j ^ r ≤ n ↔ j ≤ b) →
      (l.foldl (fun (st : ℕ × ℕ) _ =>
        let k' := st.1 + 1
        if k' ^ r ≤ n then (k', k') else (k', st.2)) (k, b)).2 =
        Nat.findGreatest (fun m => m ^ r ≤ n) (k + l.length) by
    simpa [floorRoot] using this x.length x 0 0 le_rfl (by
      intro j hj
      have h0 : j = 0 := by omega
      subst h0
      simp [zero_pow (by omega : r ≠ 0)])
  intro n l
  induction l with
  | nil =>
    intro k b hbk hiff
    simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
    symm
    exact le_antisymm
      ((hiff _ (Nat.findGreatest_le k)).mp
        (Nat.findGreatest_spec (P := fun m => m ^ r ≤ n) (m := 0) (Nat.zero_le k)
          (by rw [zero_pow (by omega)]; exact Nat.zero_le n)))
      (Nat.le_findGreatest hbk ((hiff b hbk).mpr le_rfl))
  | cons _ tl ih =>
    intro k b hbk hiff
    simp only [List.foldl_cons, List.length_cons]
    have hstep : k + (tl.length + 1) = (k + 1) + tl.length := by omega
    rw [hstep]
    split_ifs with hpow
    · exact ih (k + 1) (k + 1) le_rfl fun j hj =>
        ⟨fun _ => hj, fun hj' => (Nat.pow_le_pow_left hj' r).trans hpow⟩
    · exact ih (k + 1) b (by omega) fun j hj => by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · exact ⟨fun h => absurd h hpow, fun h => by omega⟩
        · exact hiff j (by omega)

/-- Computing `floorRoot r x.length` in unary takes `O((x.length + 1)^2)` time and
`O(x.length + 1)` space for any fixed `r ≥ 1`. -/
theorem computableInO_floorRoot_unary {r : ℕ} (hr : 1 ≤ r) :
    ComputableInO (fun x : List Bool => floorRoot r x.length) encBits encUnary
      (fun x => (x.length + 1) ^ 2) (fun x => x.length + 1) := by
  have htest_poly : ComputableInPolyTime (fun p : ℕ × ℕ => decide ((p.1 + 1) ^ r ≤ p.2))
      (encPair encNat encNat) encBool := by
    have ha : ComputableInPolyTime (fun p : ℕ × ℕ => p.1 + 1) (encPair encNat encNat) encNat :=
      ComputableInPolyTime.binary_add.comp
        ((ComputableInPolyTime.fst encNat encNat).prod (.const 1))
    have hb := ComputableInPolyTime.snd encNat encNat
    have har : ComputableInPolyTime (fun p : ℕ × ℕ => (p.1 + 1) ^ r)
        (encPair encNat encNat) encNat :=
      ComputableInPolyTime.binary_pow.comp (ha.prod (.const (encOut := encUnary) r))
    exact ComputableInPolyTime.binary_le.comp (har.prod hb)
  obtain ⟨e, he⟩ := exists_computableInO_pow_of_polyTime htest_poly
  let step : ℕ → ℕ × ℕ → Bool → ℕ × ℕ := fun n st _ =>
    let k := st.1 + 1
    if k ^ r ≤ n then (k, k) else (k, st.2)
  have hstep : ComputableInO (fun q : (ℕ × (ℕ × ℕ)) × Bool => step q.1.1 q.1.2 q.2)
      (encPair (encPair encNat (encPair encNat encNat)) encBool) (encPair encNat encNat)
      (fun q => ((encNat q.1.2.1).length + (encNat q.1.1).length + (encNat q.1.2.2).length + 1) ^
          max e 2)
      (fun q => ((encNat q.1.2.1).length + (encNat q.1.1).length + (encNat q.1.2.2).length + 1) ^
          max e 2) := by
    have hpar := (ComputableInO.fst encNat (encPair encNat encNat)).comp_linear
      (ComputableInO.fst (encPair encNat (encPair encNat encNat)) encBool)
    have hst := (ComputableInO.snd encNat (encPair encNat encNat)).comp_linear
      (ComputableInO.fst (encPair encNat (encPair encNat encNat)) encBool)
    have hk := (ComputableInO.fst encNat encNat).comp_linear hst
    have hb := (ComputableInO.snd encNat encNat).comp_linear hst
    have hk1 := ComputableInO.natSucc.comp' hk
    have hcond := he.comp' (hk.prod hpar)
    have h := hcond.ite (hk1.prod hk1) (hk1.prod hb)
    refine (h.of_enc_eq fun q => by simp [step]).mono (64 * 2 ^ e + 64)
      (fun q => ?_) (fun q => ?_)
    all_goals
    · set S := (encNat q.1.2.1).length + (encNat q.1.1).length + (encNat q.1.2.2).length + 1
      have hS1 : 1 ≤ S := by omega
      have hpow1 : (2 * (encNat q.1.2.1).length + 1 + (encNat q.1.1).length + 1) ^ e ≤
          2 ^ e * S ^ max e 2 := by
        calc (2 * (encNat q.1.2.1).length + 1 + (encNat q.1.1).length + 1) ^ e
            ≤ (2 * S) ^ e := Nat.pow_le_pow_left (by omega) e
          _ = 2 ^ e * S ^ e := mul_pow 2 S e
          _ ≤ 2 ^ e * S ^ max e 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left e 2))
      have hpow2 : S ^ 2 ≤ S ^ max e 2 := Nat.pow_le_pow_right hS1 (le_max_right e 2)
      have hpowS : S ≤ S ^ 2 := by nlinarith
      have h2e : 1 ≤ 2 ^ e := Nat.one_le_two_pow
      have hM : (64 * 2 ^ e + 64) * (S ^ max e 2 + 1) =
          64 * (2 ^ e * S ^ max e 2) + 64 * 2 ^ e + 64 * S ^ max e 2 + 64 := by ring
      have hS_pow : 1 ≤ S ^ max e 2 := Nat.one_le_pow _ _ hS1
      have h2e_le : 2 ^ e ≤ 2 ^ e * S ^ max e 2 := Nat.le_mul_of_pos_right _ hS_pow
      have hsucc : (encNat (q.1.2.1 + 1)).length ≤ (encNat q.1.2.1).length + 1 := by
        simp only [encNat_apply, Nat.size_eq_bits_len]
        rw [Nat.size_le]
        have := Nat.lt_size_self q.1.2.1
        have := Nat.one_le_two_pow (n := q.1.2.1.size)
        rw [pow_succ]; omega
      have hsq_k : ((encNat q.1.2.1).length + 1) ^ 2 ≤ S ^ 2 := Nat.pow_le_pow_left (by omega) 2
      dsimp only [Function.comp_apply]
      simp only [length_encPair, encBool_apply, List.length_singleton]
      split_ifs <;> omega
  have hinv : ∀ (x : List Bool) (i : ℕ), i ≤ x.length →
      let st := (x.take i).foldl (step x.length) (0, 0)
      st.1 = i ∧ st.2 ≤ i := by
    intro x i hi
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons,
        List.foldl_nil]
      set st := (x.take i).foldl (step x.length) (0, 0)
      change (step x.length st x[i]).1 = i + 1 ∧ (step x.length st x[i]).2 ≤ i + 1
      dsimp only [step]
      rw [h1]
      split_ifs <;> exact ⟨rfl, by omega⟩
  obtain ⟨C2, hC2⟩ := exists_pow_length_encNat_le (max e 2)
  let K := 3 ^ max e 2 * C2 + 16
  have hfold := ComputableInO.foldlWith (encIn := encBits) (encP := encNat) (encA := encBool)
    (encL := encBits) (encB := encPair encNat encNat)
    (par := fun x : List Bool => x.length) (list := fun x => x) (init := fun _ => (0, 0))
    (step := step) ComputableInO.lengthNat ComputableInO.id' (.const (0, 0)) hstep
    (R := fun x => K * (x.length + 1))
    (Q := fun x => K * (x.length + 1))
    (B := fun x => 3 * (encNat x.length).length + 2)
    (fun x i hi => by
      obtain ⟨h1, h2⟩ := hinv x i hi.le
      have hn1 : (encNat ((x.take i).foldl (step x.length) (0, 0)).1).length ≤
          (encNat x.length).length := by
        rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi.le
      have hn2 : (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length ≤
          (encNat x.length).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      have hpow : ((encNat ((x.take i).foldl (step x.length) (0, 0)).1).length +
            (encNat x.length).length +
            (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length + 1) ^ max e 2 ≤
          3 ^ max e 2 * ((encNat x.length).length + 1) ^ max e 2 := by
        calc _ ≤ (3 * ((encNat x.length).length + 1)) ^ max e 2 :=
              Nat.pow_le_pow_left (by omega) _
          _ = _ := mul_pow 3 _ _
      have hcb := hC2 x.length
      have h3m := Nat.mul_le_mul_left (3 ^ max e 2) hcb
      simp only [K]; nlinarith)
    (fun x i hi => by
      obtain ⟨h1, h2⟩ := hinv x i hi.le
      have hn1 : (encNat ((x.take i).foldl (step x.length) (0, 0)).1).length ≤
          (encNat x.length).length := by
        rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi.le
      have hn2 : (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length ≤
          (encNat x.length).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      have hpow : ((encNat ((x.take i).foldl (step x.length) (0, 0)).1).length +
            (encNat x.length).length +
            (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length + 1) ^ max e 2 ≤
          3 ^ max e 2 * ((encNat x.length).length + 1) ^ max e 2 := by
        calc _ ≤ (3 * ((encNat x.length).length + 1)) ^ max e 2 :=
              Nat.pow_le_pow_left (by omega) _
          _ = _ := mul_pow 3 _ _
      have hcb := hC2 x.length
      have h3m := Nat.mul_le_mul_left (3 ^ max e 2) hcb
      simp only [K]; nlinarith)
    (fun x i hi => by
      obtain ⟨h1, h2⟩ := hinv x i hi
      have hn1 : (encNat ((x.take i).foldl (step x.length) (0, 0)).1).length ≤
          (encNat x.length).length := by
        rw [h1]; simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hi
      have hn2 : (encNat ((x.take i).foldl (step x.length) (0, 0)).2).length ≤
          (encNat x.length).length := by
        simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
      simp only [length_encPair]; omega)
  have hnat := ((ComputableInO.snd encNat encNat).comp_linear hfold).of_enc_eq
    (g := fun x : List Bool => floorRoot r x.length) fun x => by
      change encNat (floorRoot r x.length) = encNat ((x.foldl (step x.length) (0, 0)).2)
      congr 1
      exact (floorRoot_foldl_eq r hr x).symm
  have hun := ComputableInO.natToUnary.comp' hnat
  refine hun.mono (16 * K + 32) (fun x => ?_) (fun x => ?_)
  · have hl : (encNat x.length).length ≤ x.length := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have ha := floorRoot_le r x.length
    simp only [encBits_apply]; nlinarith
  · have hl : (encNat x.length).length ≤ x.length := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have ha := floorRoot_le r x.length
    simp only [encBits_apply]; nlinarith

/-- Computing `ceilRoot r x.length` in unary takes `O((x.length + 1)^2)` time and
`O(x.length + 1)` space for any fixed `r ≥ 1`. -/
theorem computableInO_ceilRoot_unary {r : ℕ} (hr : 1 ≤ r) :
    ComputableInO (fun x : List Bool => ceilRoot r x.length) encBits encUnary
      (fun x => (x.length + 1) ^ 2) (fun x => x.length + 1) := by
  have hzero' : ComputableInO (fun x : List Bool => decide (x.length = 0)) encBits encBool
      (fun x => x.length) (fun x => x.length) :=
    ((ComputableInDegree.unary_isZero).inO_one.comp_linear
      (ComputableInO.bitsLengthUnary' ComputableInO.id')).of_enc_eq fun _ => rfl
  have hdrop1 : ComputableInO (fun x : List Bool => x.drop 1) encBits encBits
      (fun x => x.length + 1) (fun x => x.length + 1) :=
    (computableInO_dropBits' ComputableInO.id' (.const (encMid := encUnary) 1)).mono 4
      (fun x => by simp only [encBits_apply]; omega)
      (fun x => by simp only [encBits_apply]; omega)
  have hfl := (computableInO_floorRoot_unary hr).comp' hdrop1
  have hsucc := ComputableInO.unarySucc'.comp_linear hfl
  have hite := (hzero'.ite (.const (encMid := encUnary) 0) hsucc).of_enc_eq
    (g := fun x : List Bool => ceilRoot r x.length) fun x => by
      congr 1
      simp only [Function.comp_apply, List.length_drop, decide_eq_true_eq,
        ceilRoot_eq_ite_floorRoot hr]
  refine hite.mono 64 (fun x => ?_) (fun x => ?_)
  · simp only [List.length_drop, encBits_apply]
    have hle : x.length - 1 + 1 ≤ x.length + 1 := by omega
    have hsq : (x.length - 1 + 1) ^ 2 ≤ (x.length + 1) ^ 2 := Nat.pow_le_pow_left hle 2
    have hlin : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
    have hfl_le : floorRoot r (x.length - 1) ≤ x.length - 1 := floorRoot_le r (x.length - 1)
    split_ifs <;> omega
  · simp only [List.length_drop, encBits_apply]
    have hfl_le : floorRoot r (x.length - 1) ≤ x.length - 1 := floorRoot_le r (x.length - 1)
    split_ifs <;> omega

theorem computableInPolyTime_floorRoot_unary {r : ℕ} (hr : 1 ≤ r) :
    ComputableInPolyTime (fun n : ℕ => floorRoot r n) encUnary encUnary :=
  ((computableInO_floorRoot_unary hr).computableInPolyTime
    ⟨fun n => (n + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
    ⟨fun n => n + 1, by fun_prop, fun _ => le_rfl⟩).comp
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl)
    |>.of_enc_eq fun n => by simp [encUnary_apply]

theorem computableInPolyTime_ceilRoot_unary {r : ℕ} (hr : 1 ≤ r) :
    ComputableInPolyTime (fun n : ℕ => ceilRoot r n) encUnary encUnary :=
  ((computableInO_ceilRoot_unary hr).computableInPolyTime
    ⟨fun n => (n + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
    ⟨fun n => n + 1, by fun_prop, fun _ => le_rfl⟩).comp
    (ComputableInPolyTime.of_eq (encIn := encUnary) (encOut := encBits) fun _ => rfl)
    |>.of_enc_eq fun n => by simp [encUnary_apply]

/-! ### Canonical Unary Numeral `1^(n)` (`unaryCode n = 2 ^ n - 1`) -/

/-- Canonical `ℕ` code for the unary numeral `1^(n)`: `2 ^ n - 1`, which has bit-length `n`. -/
def unaryCode (n : ℕ) : ℕ := 2 ^ n - 1

theorem unaryCode_size (n : ℕ) : (unaryCode n).size = n := by
  cases n with
  | zero => simp [unaryCode]
  | succ k =>
    unfold unaryCode
    have hle : (2 ^ (k + 1) - 1).size ≤ k + 1 :=
      Nat.size_le.mpr (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
    have hge : k + 1 ≤ (2 ^ (k + 1) - 1).size := by
      have hpow : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
        rw [pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      exact Nat.lt_size.mpr hpow
    omega

theorem computableInPolyTime_unaryCode : ComputableInPolyTime unaryCode encUnary encNat :=
  (ComputableInPolyTime.binary_sub.comp
    (ComputableInPolyTime.binary_two_pow.prod (.const 1))).of_enc_eq fun _ => rfl

/-- `PV_1` function symbol normalizing `u` to the canonical unary numeral `unaryCode |u|`. -/
def pvUnaryCode : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => unaryCode (v 0).size)
    (computableInPolyTime_unaryCode.comp
      (ComputableInPolyTime.binary_size.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)))

theorem pvUnaryCode_fn (u : ℕ) : pvUnaryCode.fn ![u] = unaryCode u.size :=
  pvFuncOfPlain_fn _ _ ![u]

/-! ### Succinct 6-Tuple Encoding (`unprovability.tex:15-21`) -/

/-- Unpadded body of the succinct 6-tuple `(i, Bin(n) 0 1^(r), u, v, w)`. -/
@[expose] def encTuple6Body (r i n u v w : ℕ) : List Bool :=
  frame (encNat i) ++
  frame (frame (encNat n) ++ List.replicate r true) ++
  frame (encNat u) ++
  frame (encNat v) ++
  frame (encNat w)

/-- Succinct 6-tuple `(i, Bin(n) 0 1^(r), u, v, w, 1^(t))` padded to length `m`. -/
@[expose] def encTuple6Core (m r i n u v w : ℕ) : List Bool :=
  let b := encTuple6Body r i n u v w
  b ++ List.replicate (m - b.length) true

/-- Succinct 6-tuple for `L'_{succ}` with `r = ⌊n^{1/(3k)}⌋` and target length `m = ⌈n^{1/(2k)}⌉`.
-/
@[expose] def encTuple6 (k i n u v w : ℕ) : List Bool :=
  encTuple6Core (ceilRoot (2 * k) n) (floorRoot (3 * k) n) i n u v w

/-- Total decoder recovering `(i, n, u, v, w)` from a succinct 6-tuple bit string. -/
def decTuple6 (z : List Bool) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  let i := decodeNatBits (unframe z)
  let z1 := dropFrame z
  let n := decodeNatBits (unframe (unframe z1))
  let z2 := dropFrame z1
  let u := decodeNatBits (unframe z2)
  let z3 := dropFrame z2
  let v := decodeNatBits (unframe z3)
  let z4 := dropFrame z3
  let w := decodeNatBits (unframe z4)
  (i, n, u, v, w)

theorem length_encTuple6Body (r i n u v w : ℕ) :
    (encTuple6Body r i n u v w).length =
      2 * (encNat i).length + 4 * (encNat n).length + 2 * r +
      2 * (encNat u).length + 2 * (encNat v).length + 2 * (encNat w).length + 7 := by
  simp only [encTuple6Body, List.length_append, length_frame, List.length_replicate]
  ring

theorem length_encTuple6Core {m r i n u v w : ℕ}
    (hfit : (encTuple6Body r i n u v w).length ≤ m) :
    (encTuple6Core m r i n u v w).length = m := by
  simp only [encTuple6Core, List.length_append, List.length_replicate]
  omega

theorem length_encTuple6Core_le (m r i n u v w : ℕ) :
    (encTuple6Core m r i n u v w).length ≤ m + (encTuple6Body r i n u v w).length := by
  simp only [encTuple6Core, List.length_append, List.length_replicate]
  omega

theorem decTuple6_encTuple6Core (m r i n u v w : ℕ) :
    decTuple6 (encTuple6Core m r i n u v w) = (i, n, u, v, w) := by
  simp only [decTuple6, encTuple6Core, encTuple6Body, List.append_assoc,
    unframe_frame_append, dropFrame_frame_append, decodeNatBits_encNat]

theorem decTuple6_encTuple6 (k i n u v w : ℕ) :
    decTuple6 (encTuple6 k i n u v w) = (i, n, u, v, w) :=
  decTuple6_encTuple6Core _ _ i n u v w

/-- Linear-time `ComputableInO` encoding of `encTuple6Core` given precomputed unary `(m, r)` and
binary `(i, n, u, v, w)`. -/
theorem computableInO_encTuple6Core :
    ComputableInO
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        encTuple6Core p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encNat encNat) (encPair encNat (encPair encNat encNat))))
      encBits
      (fun p => p.1.1 + p.1.2 + (encNat p.2.1.1).length + (encNat p.2.1.2).length +
        (encNat p.2.2.1).length + (encNat p.2.2.2.1).length + (encNat p.2.2.2.2).length + 1)
      (fun p => p.1.1 + p.1.2 + (encNat p.2.1.1).length + (encNat p.2.1.2).length +
        (encNat p.2.2.1).length + (encNat p.2.2.2.1).length + (encNat p.2.2.2.2).length + 1) := by
  let encIn := encPair (encPair encUnary encUnary)
    (encPair (encPair encNat encNat) (encPair encNat (encPair encNat encNat)))
  have hp1 := ComputableInO.fst (encPair encUnary encUnary)
    (encPair (encPair encNat encNat) (encPair encNat (encPair encNat encNat)))
  have hp2 := ComputableInO.snd (encPair encUnary encUnary)
    (encPair (encPair encNat encNat) (encPair encNat (encPair encNat encNat)))
  have hm := (ComputableInO.fst encUnary encUnary).comp_linear hp1
  have hr := (ComputableInO.snd encUnary encUnary).comp_linear hp1
  have hin := (ComputableInO.fst (encPair encNat encNat)
    (encPair encNat (encPair encNat encNat))).comp_linear hp2
  have huvw := (ComputableInO.snd (encPair encNat encNat)
    (encPair encNat (encPair encNat encNat))).comp_linear hp2
  have hi := (ComputableInO.fst encNat encNat).comp_linear hin
  have hn := (ComputableInO.snd encNat encNat).comp_linear hin
  have hu := (ComputableInO.fst encNat (encPair encNat encNat)).comp_linear huvw
  have hvw := (ComputableInO.snd encNat (encPair encNat encNat)).comp_linear huvw
  have hv := (ComputableInO.fst encNat encNat).comp_linear hvw
  have hw := (ComputableInO.snd encNat encNat).comp_linear hvw
  have hnatToBits : ComputableInO (fun k : ℕ => encNat k) encNat encBits
      (fun k => (encNat k).length) (fun k => (encNat k).length) :=
    ComputableInO.id'.of_enc_eq fun _ => rfl
  have hunToBits : ComputableInO (fun k : ℕ => List.replicate k true) encUnary encBits
      (fun k => (encUnary k).length) (fun k => (encUnary k).length) :=
    (ComputableInO.id' (encMid := encUnary)).of_enc_eq fun _ => rfl
  have hbi := ComputableInO.frame' (hnatToBits.comp_linear hi)
  have hbn_in := ComputableInO.bitsAppend'
    (ComputableInO.frame' (hnatToBits.comp_linear hn)) (hunToBits.comp_linear hr)
  have hbn := ComputableInO.frame' hbn_in
  have hbu := ComputableInO.frame' (hnatToBits.comp_linear hu)
  have hbv := ComputableInO.frame' (hnatToBits.comp_linear hv)
  have hbw := ComputableInO.frame' (hnatToBits.comp_linear hw)
  have hbody := ComputableInO.bitsAppend'
    (ComputableInO.bitsAppend'
      (ComputableInO.bitsAppend' (ComputableInO.bitsAppend' hbi hbn) hbu) hbv) hbw
  have hpad := computableInO_dropBits' (hunToBits.comp_linear hm)
    (ComputableInO.bitsLengthUnary' hbody)
  have hfull := ComputableInO.bitsAppend' hbody hpad
  have hfull' : ComputableInO
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        encTuple6Core p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      encIn encBits _ _ :=
    hfull.of_enc_eq fun p => by
      simp only [encTuple6Core, encTuple6Body, Function.comp_apply, encBits_apply,
        List.drop_replicate]
  refine hfull'.mono 512 (fun p => ?_) (fun p => ?_)
  all_goals
  · dsimp only [Function.comp_apply]
    simp only [length_encPair, encUnary_apply, List.length_replicate,
      List.length_append, length_frame]
    omega

theorem computableInPolyTime_encTuple6Core :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × (ℕ × ℕ) × (ℕ × ℕ × ℕ) =>
        encTuple6Core p.1.1 p.1.2 p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encPair (encPair encUnary encUnary)
        (encPair (encPair encNat encNat) (encPair encNat (encPair encNat encNat))))
      encBits :=
  computableInO_encTuple6Core.computableInPolyTime
    ⟨fun x => x + 1, by fun_prop, fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega⟩
    ⟨fun x => x + 1, by fun_prop, fun p => by
      simp only [length_encPair, encUnary_apply, List.length_replicate]; omega⟩

theorem computableInPolyTime_decTuple6 :
    ComputableInPolyTime decTuple6 encBits
      (encPair encNat (encPair encNat (encPair encNat (encPair encNat encNat)))) := by
  have hdecNat : ComputableInPolyTime decodeNatBits encBits encNat :=
    computableInO_decodeNatBits.computableInPolyTime
      ⟨fun x => (x + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
      ⟨fun x => x + 1, by fun_prop, fun _ => le_rfl⟩
  have hz0 : ComputableInPolyTime (fun z : List Bool => z) encBits encBits := .id'
  have hz1 := ComputableInPolyTime.dropFrame.comp hz0
  have hz2 := ComputableInPolyTime.dropFrame.comp hz1
  have hz3 := ComputableInPolyTime.dropFrame.comp hz2
  have hz4 := ComputableInPolyTime.dropFrame.comp hz3
  have hi := hdecNat.comp (ComputableInPolyTime.unframe.comp hz0)
  have hn := hdecNat.comp
    (ComputableInPolyTime.unframe.comp (ComputableInPolyTime.unframe.comp hz1))
  have hu := hdecNat.comp (ComputableInPolyTime.unframe.comp hz2)
  have hv := hdecNat.comp (ComputableInPolyTime.unframe.comp hz3)
  have hw := hdecNat.comp (ComputableInPolyTime.unframe.comp hz4)
  exact hi.prod (hn.prod (hu.prod (hv.prod hw)))

/-! ### Direct Connectivity Language `L'_{dc}` and `UniformCircuitFamily` -/

/-- Direct connectivity predicate on decoded gate list `gates` and output wire `out` for a circuit
on `n` inputs:
* `tag = 0`: `v = n + j`, gate `j` is `const false`, `u = 0`
* `tag = 1`: `v = n + j`, gate `j` is `const true`, `u = 0`
* `tag = 2`: `v = n + j`, gate `j` is `not [u]`
* `tag = 3` / `4`: `v = n + j`, gate `j` is `and [u₁, u₂]` with `u = u₁` / `u = u₂`
* `tag = 5` / `6`: `v = n + j`, gate `j` is `or [u₁, u₂]` with `u = u₁` / `u = u₂`
* `tag = 7`: output tuple `v = 0`, `u = out`. -/
@[expose] def circuitHasTuple (gates : List (Op × List ℕ)) (out n u v tag : ℕ) : Bool :=
  if tag = 7 then
    decide (v = 0) && decide (u = out)
  else if n ≤ v ∧ v - n < gates.length then
    let g := gates.getD (v - n) (.const false, [])
    match g.1 with
    | .const false => decide (tag = 0) && decide (u = 0)
    | .const true => decide (tag = 1) && decide (u = 0)
    | .not => decide (tag = 2) && decide (u = g.2.getD 0 0)
    | .and =>
        (decide (tag = 3) && decide (u = g.2.getD 0 0)) ||
        (decide (tag = 4) && decide (u = g.2.getD 1 0))
    | .or =>
        (decide (tag = 5) && decide (u = g.2.getD 0 0)) ||
        (decide (tag = 6) && decide (u = g.2.getD 1 0))
  else
    false

theorem circuitHasTuple_tag7 (gates : List (Op × List ℕ)) (out n u v : ℕ) :
    circuitHasTuple gates out n u v 7 = (decide (v = 0) && decide (u = out)) := by
  simp [circuitHasTuple]

theorem circuitHasTuple_gate {gates : List (Op × List ℕ)} {out n u j tag : ℕ}
    (htag : tag ≠ 7) (hj : j < gates.length) :
    circuitHasTuple gates out n u (n + j) tag =
      match gates[j].1 with
      | .const false => decide (tag = 0) && decide (u = 0)
      | .const true => decide (tag = 1) && decide (u = 0)
      | .not => decide (tag = 2) && decide (u = gates[j].2.getD 0 0)
      | .and =>
          (decide (tag = 3) && decide (u = gates[j].2.getD 0 0)) ||
          (decide (tag = 4) && decide (u = gates[j].2.getD 1 0))
      | .or =>
          (decide (tag = 5) && decide (u = gates[j].2.getD 0 0)) ||
          (decide (tag = 6) && decide (u = gates[j].2.getD 1 0)) := by
  have hsub : n + j - n = j := Nat.add_sub_cancel_left n j
  simp only [circuitHasTuple, htag, ↓reduceIte, Nat.le_add_right, hsub, hj, and_self,
    List.getD_eq_getElem _ _ hj]

/-- Direct connectivity check directly on an encoded De Morgan circuit `cBits`. -/
@[expose] def circuitCodeHasTuple (n : ℕ) (cBits : List Bool) (u v tag : ℕ) : Bool :=
  let codeBits := dropFrame cBits
  let gates := decodeGatesCapped codeBits.length codeBits.length (unframe codeBits)
  let out := decodeNatBits (unframe (dropFrame codeBits))
  circuitHasTuple gates out n u v tag

theorem circuitCodeHasTuple_encCircuit {n : ℕ} (C : Circuit Boolean.signature n 1) (u v tag : ℕ) :
    circuitCodeHasTuple n (encCircuit 1 ⟨n, C⟩) u v tag =
      circuitHasTuple C.code.1 (C.outputs 0).toNat n u v tag := by
  have hdrop : dropFrame (encCircuit 1 ⟨n, C⟩) = encCode C.code :=
    dropFrame_frame_append (encUnary n) (encCode C.code)
  have huf1 : unframe (encCode C.code) = encList encGate C.code.1 :=
    unframe_frame_append (encList encGate C.code.1) (encList encNat C.code.2)
  have hdf1 : dropFrame (encCode C.code) = encList encNat C.code.2 :=
    dropFrame_frame_append (encList encGate C.code.1) (encList encNat C.code.2)
  have hcode2 : C.code.2 = [(C.outputs 0).toNat] := by simp [Circuit.code]
  have huf2 : unframe (encList encNat C.code.2) = encNat (C.outputs 0).toNat := by
    rw [hcode2, encList_cons, encList_nil, List.append_nil]; exact unframe_frame _
  have hlen_encCode : (encCode C.code).length =
      2 * (encList encGate C.code.1).length + 1 + (encList encNat C.code.2).length :=
    length_encPair C.code
  have hlen_le : C.code.1.length ≤ (encCode C.code).length := by
    have h1 : C.code.1.length ≤ (encList encGate C.code.1).length := by
      suffices ∀ l : List (Op × List ℕ), l.length ≤ (encList encGate l).length from this _
      intro l; induction l with
      | nil => simp
      | cons g tl ih =>
        rw [encList_cons, List.length_append, length_frame, List.length_cons]; omega
    omega
  have hvalid := (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := n) (m := 1)
    (code := C.code)).mp (by rw [Circuit.ofCode_code]; rfl)
  have har : ∀ g ∈ C.code.1, g.2.length = Boolean.signature.Arity g.1 := by
    intro g hg; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg; exact (hvalid.1.getElem j hj).1
  have hw : ∀ g ∈ C.code.1, ∀ w ∈ g.2, (encNat w).length ≤ (encCode C.code).length := by
    intro g hg w hw
    have h1 : (encNat w).length ≤ (encList encNat g.2).length := by
      suffices ∀ l : List ℕ, w ∈ l → (encNat w).length ≤ (encList encNat l).length from this _ hw
      intro l hl; induction l with
      | nil => simp at hl
      | cons a tl ih =>
        rw [encList_cons, List.length_append, length_frame]
        rcases List.mem_cons.mp hl with rfl | hmem
        · omega
        · have := ih hmem; omega
    have h2 : (encList encNat g.2).length ≤ (encGate g).length := by
      have hgLen : (encGate g).length = 2 * (encOp g.1).length + 1 + (encList encNat g.2).length :=
        length_encPair g
      omega
    have h3 : (encGate g).length ≤ (encList encGate C.code.1).length := by
      suffices ∀ l : List (Op × List ℕ), g ∈ l →
          (encGate g).length ≤ (encList encGate l).length from this _ hg
      intro l hl; induction l with
      | nil => simp at hl
      | cons a tl ih =>
        rw [encList_cons, List.length_append, length_frame]
        rcases List.mem_cons.mp hl with rfl | hmem
        · omega
        · have := ih hmem; omega
    omega
  simp only [circuitCodeHasTuple, hdrop, huf1, hdf1, huf2, decodeNatBits_encNat,
    decodeGatesCapped_encList hlen_le har hw]

private theorem computableInPolyTime_boolAnd' :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2) (encPair encBool encBool) encBool :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_boolOr' :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 || p.2) (encPair encBool encBool) encBool :=
  ComputableInPolyTime.of_finite _

theorem computableInPolyTime_circuitCodeHasTuple :
    ComputableInPolyTime
      (fun p : (ℕ × List Bool) × (ℕ × ℕ × ℕ) =>
        circuitCodeHasTuple p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2)
      (encPair (encPair encUnary encBits) (encPair encNat (encPair encNat encNat))) encBool := by
  have hdecNat : ComputableInPolyTime decodeNatBits encBits encNat :=
    computableInO_decodeNatBits.computableInPolyTime
      ⟨fun x => (x + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
      ⟨fun x => x + 1, by fun_prop, fun _ => le_rfl⟩
  have hdecGates : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × List Bool => decodeGatesCapped p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encUnary) encBits) (encList encGate) :=
    computableInO_decodeGatesCapped.computableInPolyTime
      ⟨fun x => (x + 1) ^ 3, by fun_prop, fun p => by
        simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
        exact Nat.pow_le_pow_left (by omega) 3⟩
      ⟨fun x => (x + 1) ^ 2, by fun_prop, fun p => by
        simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply]
        have : p.1.1 + p.1.2 + p.2.length + 1 ≤
            2 * (2 * p.1.1 + 1 + p.1.2) + 1 + p.2.length + 1 := by omega
        nlinarith⟩
  have hunToNat : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInO.unaryToNat.computableInPolyTime
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
  have hp1 := ComputableInPolyTime.fst (encPair encUnary encBits)
    (encPair encNat (encPair encNat encNat))
  have hp2 := ComputableInPolyTime.snd (encPair encUnary encBits)
    (encPair encNat (encPair encNat encNat))
  have hnU := (ComputableInPolyTime.fst encUnary encBits).comp hp1
  have hnB := hunToNat.comp hnU
  have hcBits := (ComputableInPolyTime.snd encUnary encBits).comp hp1
  have hu := (ComputableInPolyTime.fst encNat (encPair encNat encNat)).comp hp2
  have hvt := (ComputableInPolyTime.snd encNat (encPair encNat encNat)).comp hp2
  have hv := (ComputableInPolyTime.fst encNat encNat).comp hvt
  have htag := (ComputableInPolyTime.snd encNat encNat).comp hvt
  have hcb := ComputableInPolyTime.dropFrame.comp hcBits
  have hlen := ComputableInPolyTime.length_bits.comp hcb
  have hgates := hdecGates.comp ((hlen.prod hlen).prod (ComputableInPolyTime.unframe.comp hcb))
  have hout := hdecNat.comp (ComputableInPolyTime.unframe.comp
    (ComputableInPolyTime.dropFrame.comp hcb))
  have hgLenU := (ComputableInPolyTime.length_list encGate).comp hgates
  have hgLenB := hunToNat.comp hgLenU
  have hcond7 := ComputableInPolyTime.decide_eq' htag (.const 7)
  have hbr7 := computableInPolyTime_boolAnd'.comp
    ((ComputableInPolyTime.decide_eq' hv (.const 0)).prod
      (ComputableInPolyTime.decide_eq' hu hout))
  have hdiffB := ComputableInPolyTime.binary_sub.comp (hv.prod hnB)
  have hrange := computableInPolyTime_boolAnd'.comp
    ((ComputableInPolyTime.binary_le.comp (hnB.prod hv)).prod
      (ComputableInPolyTime.binary_lt.comp (hdiffB.prod hgLenB)))
  have hdiffU := ComputableInPolyTime.binary_min_unary.comp (hgLenU.prod hdiffB)
  have hg := ComputableInPolyTime.listGetDWithInput hgates hdiffU (.const false, [])
  have hop := (ComputableInPolyTime.fst encOp (encList encNat)).comp hg
  have hargs := (ComputableInPolyTime.snd encOp (encList encNat)).comp hg
  have hw0 := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hargs
  have hw1 := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp
    ((ComputableInPolyTime.listTail encNat).comp hargs)
  have hbrF := computableInPolyTime_boolAnd'.comp
    ((ComputableInPolyTime.decide_eq' htag (.const 0)).prod
      (ComputableInPolyTime.decide_eq' hu (.const 0)))
  have hbrT := computableInPolyTime_boolAnd'.comp
    ((ComputableInPolyTime.decide_eq' htag (.const 1)).prod
      (ComputableInPolyTime.decide_eq' hu (.const 0)))
  have hbrN := computableInPolyTime_boolAnd'.comp
    ((ComputableInPolyTime.decide_eq' htag (.const 2)).prod
      (ComputableInPolyTime.decide_eq' hu hw0))
  have hbrA := computableInPolyTime_boolOr'.comp
    ((computableInPolyTime_boolAnd'.comp
      ((ComputableInPolyTime.decide_eq' htag (.const 3)).prod
        (ComputableInPolyTime.decide_eq' hu hw0))).prod
      (computableInPolyTime_boolAnd'.comp
        ((ComputableInPolyTime.decide_eq' htag (.const 4)).prod
          (ComputableInPolyTime.decide_eq' hu hw1))))
  have hbrO := computableInPolyTime_boolOr'.comp
    ((computableInPolyTime_boolAnd'.comp
      ((ComputableInPolyTime.decide_eq' htag (.const 5)).prod
        (ComputableInPolyTime.decide_eq' hu hw0))).prod
      (computableInPolyTime_boolAnd'.comp
        ((ComputableInPolyTime.decide_eq' htag (.const 6)).prod
          (ComputableInPolyTime.decide_eq' hu hw1))))
  have hmatch := ComputableInPolyTime.finite_cases (tagEncoding := encOp)
    (branch := fun op (p : (ℕ × List Bool) × (ℕ × ℕ × ℕ)) =>
      let cb := dropFrame p.1.2
      let gs := decodeGatesCapped cb.length cb.length (unframe cb)
      let g := gs.getD (min gs.length (p.2.2.1 - p.1.1)) (.const false, [])
      match op with
      | .const false => decide (p.2.2.2 = 0) && decide (p.2.1 = 0)
      | .const true => decide (p.2.2.2 = 1) && decide (p.2.1 = 0)
      | .not => decide (p.2.2.2 = 2) && decide (p.2.1 = g.2.headD 0)
      | .and =>
          (decide (p.2.2.2 = 3) && decide (p.2.1 = g.2.headD 0)) ||
          (decide (p.2.2.2 = 4) && decide (p.2.1 = g.2.tail.headD 0))
      | .or =>
          (decide (p.2.2.2 = 5) && decide (p.2.1 = g.2.headD 0)) ||
          (decide (p.2.2.2 = 6) && decide (p.2.1 = g.2.tail.headD 0)))
    hop fun op =>
      match op with
      | .const false => hbrF.of_enc_eq fun _ => rfl
      | .const true => hbrT.of_enc_eq fun _ => rfl
      | .not => hbrN.of_enc_eq fun _ => rfl
      | .and => hbrA.of_enc_eq fun _ => rfl
      | .or => hbrO.of_enc_eq fun _ => rfl
  have hinner := ComputableInPolyTime.ite' hrange hmatch (.const false)
  have hfull := ComputableInPolyTime.ite' hcond7 hbr7 hinner
  exact hfull.of_enc_eq fun p => by
    rcases p with ⟨⟨n, cBits⟩, ⟨u, v, tag⟩⟩
    simp only [circuitCodeHasTuple, circuitHasTuple, Function.comp_apply, encBool_apply,
      List.cons.injEq, and_true]
    by_cases ht7 : tag = 7
    · simp [ht7]
    · simp only [ht7, decide_false, Bool.false_eq_true, ↓reduceIte]
      set cb := dropFrame cBits
      set gs := decodeGatesCapped cb.length cb.length (unframe cb)
      by_cases hr : n ≤ v ∧ v - n < gs.length
      · have hmin : min gs.length (v - n) = v - n := Nat.min_eq_right hr.2.le
        simp only [hr, decide_true, Bool.and_self, ↓reduceIte, hmin]
        cases h1 : (gs.getD (v - n) (.const false, [])).1 with
        | const b => cases b <;> rfl
        | not =>
          cases (gs.getD (v - n) (.const false, [])).2 <;> rfl
        | and =>
          cases (gs.getD (v - n) (.const false, [])).2 with
          | nil => rfl
          | cons a tl => cases tl <;> rfl
        | or =>
          cases (gs.getD (v - n) (.const false, [])).2 with
          | nil => rfl
          | cons a tl => cases tl <;> rfl
      · have hcondF : (decide (n ≤ v) && decide (v - n < gs.length)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        simp [hr, hcondF]

/-- **Definition (`unprovability.tex:7-11`)**: A uniform sequence of `|p(1^(n))|`-size families of
circuits of size at most `c * n^k`, given by a binary `PV_1` symbol `circSym` taking
`(1^(n), i)` and producing the canonical circuit code `f_i(1^(n))`. -/
structure UniformCircuitFamily (c k : ℕ) (p : PVFunc 0 1) where
  hc : 1 ≤ c
  hk : 1 ≤ k
  /-- Binary `PV_1` symbol mapping `(1^(n), i)` to the canonical circuit code `f_i(1^(n))`. -/
  circSym : PVFunc 0 2
  hvalid : ∀ n i : ℕ, 1 ≤ n → i ≤ (p.fn ![unaryCode n]).size →
    isCircuitCodeOfSize n (c * n ^ k) (codeToBits0 (circSym.fn ![unaryCode n, i])) = true

/-- Decidable predicate for the succinct representation language `L'_{succ}` of a uniform circuit
family `F` (`unprovability.tex:15-21`). -/
@[expose] def succRepPred {c k : ℕ} {p : PVFunc 0 1} (F : UniformCircuitFamily c k p)
    (z : List Bool) : Bool :=
  let (i, n, u, v, tag) := decTuple6 z
  if n ≤ z.length ^ (2 * k) then
    let nU := min (z.length ^ (2 * k)) n
    decide (z.length = ceilRoot (2 * k) nU) &&
    decide (z = encTuple6 k i nU u v tag) &&
    decide (i ≤ (p.fn ![unaryCode nU]).size) &&
    circuitCodeHasTuple nU (codeToBits0 (F.circSym.fn ![unaryCode nU, i])) u v tag
  else
    false

private def succRepCheck12 (k : ℕ) (z : List Bool) (nU i u v tag : ℕ) : Bool :=
  decide (z.length = ceilRoot (2 * k) nU) && decide (z = encTuple6 k i nU u v tag)

private theorem computableInPolyTime_succRepCheck12 {k : ℕ} (hk : 1 ≤ k) :
    ComputableInPolyTime
      (fun q : (List Bool × ℕ) × (ℕ × ℕ × ℕ × ℕ) =>
        succRepCheck12 k q.1.1 q.1.2 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (encPair (encPair encBits encUnary) (encPair encNat (encPair encNat (encPair encNat encNat))))
      encBool := by
  have hunToNat : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInO.unaryToNat.computableInPolyTime
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
  have hp1 := ComputableInPolyTime.fst (encPair encBits encUnary)
    (encPair encNat (encPair encNat (encPair encNat encNat)))
  have hp2 := ComputableInPolyTime.snd (encPair encBits encUnary)
    (encPair encNat (encPair encNat (encPair encNat encNat)))
  have hz := (ComputableInPolyTime.fst encBits encUnary).comp hp1
  have hnU := (ComputableInPolyTime.snd encBits encUnary).comp hp1
  have hnB := hunToNat.comp hnU
  have hi := (ComputableInPolyTime.fst encNat (encPair encNat (encPair encNat encNat))).comp hp2
  have huvt := (ComputableInPolyTime.snd encNat (encPair encNat (encPair encNat encNat))).comp hp2
  have hceil := (computableInPolyTime_ceilRoot_unary (r := 2 * k) (by omega)).comp hnU
  have hfloor := (computableInPolyTime_floorRoot_unary (r := 3 * k) (by omega)).comp hnU
  have hreenc := computableInPolyTime_encTuple6Core.comp
    ((hceil.prod hfloor).prod ((hi.prod hnB).prod huvt))
  have hc1 := ComputableInPolyTime.decide_eq' (ComputableInPolyTime.length_bits.comp hz) hceil
  have hc2 := ComputableInPolyTime.decide_eq' hz hreenc
  exact (computableInPolyTime_boolAnd'.comp (hc1.prod hc2)).of_enc_eq fun _ => rfl

private def succRepCheck34 {c k : ℕ} {p : PVFunc 0 1} (F : UniformCircuitFamily c k p)
    (nU i u v tag : ℕ) : Bool :=
  decide (i ≤ (p.fn ![unaryCode nU]).size) &&
  circuitCodeHasTuple nU (codeToBits0 (F.circSym.fn ![unaryCode nU, i])) u v tag

private theorem computableInPolyTime_succRepCheck34 {c k : ℕ} {p : PVFunc 0 1}
    (F : UniformCircuitFamily c k p) :
    ComputableInPolyTime
      (fun q : ℕ × (ℕ × ℕ × ℕ × ℕ) =>
        succRepCheck34 F q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      (encPair encUnary (encPair encNat (encPair encNat (encPair encNat encNat)))) encBool := by
  have hunToNat : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInO.unaryToNat.computableInPolyTime
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
  have hnU := ComputableInPolyTime.fst encUnary
    (encPair encNat (encPair encNat (encPair encNat encNat)))
  have hp2 := ComputableInPolyTime.snd encUnary
    (encPair encNat (encPair encNat (encPair encNat encNat)))
  have hi := (ComputableInPolyTime.fst encNat (encPair encNat (encPair encNat encNat))).comp hp2
  have huvt := (ComputableInPolyTime.snd encNat (encPair encNat (encPair encNat encNat))).comp hp2
  have hunCode := computableInPolyTime_unaryCode.comp hnU
  have hpVal := (pvFunc0_computableInPolyTime p).comp
    (computableInPolyTime_finVec_mk (k := 1) (g := fun _ q => unaryCode q.1) fun _ =>
      hunCode.of_enc_eq fun _ => rfl)
  have hpLenB := hunToNat.comp (ComputableInPolyTime.binary_size.comp hpVal)
  have hcircCode := (pvFunc0_computableInPolyTime F.circSym).comp
    (computableInPolyTime_finVec_mk (k := 2) (g := fun j (q : ℕ × (ℕ × ℕ × ℕ × ℕ)) =>
      Fin.cases (unaryCode q.1) (fun _ => q.2.1) j) fun j => by
      cases j using Fin.cases with
      | zero => exact hunCode.of_enc_eq fun _ => rfl
      | succ _ => exact hi.of_enc_eq fun _ => rfl)
  have hcircBits := computableInPolyTime_codeToBits0.comp hcircCode
  have hc3 := ComputableInPolyTime.binary_le.comp (hi.prod hpLenB)
  have hc4 := computableInPolyTime_circuitCodeHasTuple.comp ((hnU.prod hcircBits).prod huvt)
  exact (computableInPolyTime_boolAnd'.comp (hc3.prod hc4)).of_enc_eq fun q => by
    have h1 : (fun _ : Fin 1 => unaryCode q.1) = ![unaryCode q.1] := by
      ext j; fin_cases j; rfl
    have h2 : (fun j : Fin 2 => Fin.cases (unaryCode q.1) (fun _ => q.2.1) j) =
        ![unaryCode q.1, q.2.1] := by
      ext j; fin_cases j <;> rfl
    simp only [succRepCheck34, Function.comp_apply, h1, h2]

theorem computableInPolyTime_succRepPred {c k : ℕ} {p : PVFunc 0 1}
    (F : UniformCircuitFamily c k p) :
    ComputableInPolyTime (succRepPred F) encBits encBool := by
  have hunToNat : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
    ComputableInO.unaryToNat.computableInPolyTime
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
      ⟨fun x => x, by fun_prop, fun n => by simp [encUnary_apply]⟩
  have hdec := computableInPolyTime_decTuple6
  have hi := (ComputableInPolyTime.fst encNat _).comp hdec
  have hr1 := (ComputableInPolyTime.snd encNat _).comp hdec
  have hn := (ComputableInPolyTime.fst encNat _).comp hr1
  have huvt := (ComputableInPolyTime.snd encNat _).comp hr1
  have hzLenPowU := (ComputableInPolyTime.unary_pow (2 * k)).comp ComputableInPolyTime.length_bits
  have hlePow := ComputableInPolyTime.binary_le.comp (hn.prod (hunToNat.comp hzLenPowU))
  have hnU := ComputableInPolyTime.binary_min_unary.comp (hzLenPowU.prod hn)
  have h12 := (computableInPolyTime_succRepCheck12 F.hk).comp
    ((ComputableInPolyTime.id'.prod hnU).prod (hi.prod huvt))
  have h34 := (computableInPolyTime_succRepCheck34 F).comp (hnU.prod (hi.prod huvt))
  have hbody := computableInPolyTime_boolAnd'.comp (h12.prod h34)
  exact (ComputableInPolyTime.ite' hlePow hbody (.const false)).of_enc_eq fun z => by
    simp only [succRepPred, succRepCheck12, succRepCheck34, Function.comp_apply,
      decide_eq_true_eq, Bool.and_assoc]

/-- **Lemma (`lemmasuccrep`, `unprovability.tex:15-21`)**: For every uniform circuit family `F`
of size `c * n^k` with `|p(1^(n))|` circuits, there is a unary `PV_1` symbol `fTilde` deciding
the succinct direct-connectivity language `L'_{succ}`. -/
def pvSuccRep {c k : ℕ} {p : PVFunc 0 1} (F : UniformCircuitFamily c k p) : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => if succRepPred F (codeToBits0 (v 0)) then 1 else 0)
    (ComputableInPolyTime.ite'
      ((computableInPolyTime_succRepPred F).comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)))
      (.const (encOut := encNat) 1) (.const (encOut := encNat) 0))

theorem pvSuccRep_fn {c k : ℕ} {p : PVFunc 0 1} (F : UniformCircuitFamily c k p) (x : ℕ) :
    (pvSuccRep F).fn ![x] = if succRepPred F (codeToBits0 x) then 1 else 0 :=
  pvFuncOfPlain_fn _ _ ![x]

theorem succRepPred_encTuple6 {c k : ℕ} {p : PVFunc 0 1} (F : UniformCircuitFamily c k p)
    {n i u v tag : ℕ}
    (hfit : (encTuple6Body (floorRoot (3 * k) n) i n u v tag).length ≤ ceilRoot (2 * k) n)
    (hi : i ≤ (p.fn ![unaryCode n]).size) :
    succRepPred F (encTuple6 k i n u v tag) =
      circuitCodeHasTuple n (codeToBits0 (F.circSym.fn ![unaryCode n, i])) u v tag := by
  have hlen : (encTuple6 k i n u v tag).length = ceilRoot (2 * k) n := length_encTuple6Core hfit
  have hle' : n ≤ ceilRoot (2 * k) n ^ (2 * k) := le_ceilRoot_pow (by have := F.hk; omega)
  have hmin' : min (ceilRoot (2 * k) n ^ (2 * k)) n = n := Nat.min_eq_right hle'
  dsimp only [succRepPred]
  rw [decTuple6_encTuple6]
  dsimp only
  rw [hlen]
  simp only [hle', ↓reduceIte, hmin', hi, decide_true, Bool.true_and]

theorem lemma_succ_rep {c k : ℕ} {p : PVFunc 0 1} (F : UniformCircuitFamily c k p) :
    ∃ fTilde : PVFunc 0 1,
      (∀ z : List Bool, fTilde.fn ![bitsToCode0 z] = 1 ↔ succRepPred F z = true) ∧
      (∀ n i u v tag : ℕ,
        (encTuple6Body (floorRoot (3 * k) n) i n u v tag).length ≤ ceilRoot (2 * k) n →
        i ≤ (p.fn ![unaryCode n]).size →
        (fTilde.fn ![bitsToCode0 (encTuple6 k i n u v tag)] = 1 ↔
          circuitCodeHasTuple n
            (codeToBits0 (F.circSym.fn ![unaryCode n, i])) u v tag = true)) := by
  refine ⟨pvSuccRep F, fun z => ?_, fun n i u v tag hfit hi => ?_⟩
  · rw [pvSuccRep_fn, codeToBits0_bitsToCode0]
    cases succRepPred F z <;> simp
  · rw [pvSuccRep_fn, codeToBits0_bitsToCode0, succRepPred_encTuple6 F hfit hi]
    cases circuitCodeHasTuple n (codeToBits0 (F.circSym.fn ![unaryCode n, i])) u v tag <;> simp

/-! ### Pure-`ℕ` Asymptotic Fitting Thresholds -/

/-- Upper bound on `(p.fn ![unaryCode n]).size` as `C * (n + 1) ^ d` for any `p : PVFunc 0 1`. -/
theorem exists_pvFunc_unaryCode_size_bound (p : PVFunc 0 1) :
    ∃ C d : ℕ, ∀ n : ℕ, (p.fn ![unaryCode n]).size ≤ C * (n + 1) ^ d := by
  have hcomp : ComputableInPolyTime (fun n : ℕ => p.fn ![unaryCode n]) encUnary encNat :=
    ((pvFunc0_computableInPolyTime p).comp
      (computableInPolyTime_finVec_mk fun _ : Fin 1 => computableInPolyTime_unaryCode)).of_enc_eq
      fun n => by
        congr 1; congr 1; ext j; fin_cases j; rfl
  obtain ⟨e, he⟩ := exists_computableInO_pow_of_polyTime hcomp
  obtain ⟨c, hc⟩ := he.length_le
  refine ⟨2 * c, e, fun n => ?_⟩
  have h1 := hc n
  simp only [encNat_apply, Nat.size_eq_bits_len, encUnary_apply, List.length_replicate] at h1
  have hpos : 1 ≤ (n + 1) ^ e := Nat.one_le_pow _ _ (Nat.succ_pos n)
  calc (p.fn ![unaryCode n]).size ≤ c * ((n + 1) ^ e + 1) := h1
    _ ≤ c * (2 * (n + 1) ^ e) := Nat.mul_le_mul_left c (by omega)
    _ = 2 * c * (n + 1) ^ e := by ring

/-- For any `c, k ≥ 1` and `p : PVFunc 0 1`, there is a threshold `N_fit ≥ 1` such that for every
`n ≥ N_fit`, `i ≤ (p.fn ![unaryCode n]).size`, `u, v ≤ n + c * n ^ k`, and `tag ≤ 7`, the 6-tuple
body fits inside length `ceilRoot (2 * k) n`. -/
theorem exists_tuple6_fit_threshold {c k : ℕ} (_hc : 1 ≤ c) (hk : 1 ≤ k) (p : PVFunc 0 1) :
    ∃ N_fit ≥ 1, ∀ n ≥ N_fit, ∀ i u v tag : ℕ,
      i ≤ (p.fn ![unaryCode n]).size → u ≤ n + c * n ^ k → v ≤ n + c * n ^ k → tag ≤ 7 →
      (encTuple6Body (floorRoot (3 * k) n) i n u v tag).length ≤ ceilRoot (2 * k) n := by
  obtain ⟨Cp, dp, hCp⟩ := exists_pvFunc_unaryCode_size_bound p
  let A : ℕ := 2 * dp + 4 * k + 10
  let B : ℕ := 2 * (Cp + 1).size + 4 * (c + 2).size + 35
  obtain ⟨CL, hCL⟩ := exists_pow_length_encNat_le (6 * k)
  let N_fit : ℕ := max 2 (4 ^ (6 * k) * ((A + B + 1) ^ (6 * k) * CL * 2 + 2))
  refine ⟨N_fit, le_trans (by omega) (le_max_left _ _), fun n hn i u v tag hi hu hv htag => ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have hnBig : 4 ^ (6 * k) * ((A + B + 1) ^ (6 * k) * CL * 2 + 2) ≤ n :=
    le_trans (le_max_right _ _) hn
  have hlen_i : (encNat i).length ≤ (Cp + 1).size + dp * (n + 1).size + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have h1 : i ≤ (Cp + 1) * (n + 1) ^ dp :=
      hi.trans ((hCp n).trans (Nat.mul_le_mul_right _ (Nat.le_succ Cp)))
    have h2 := Nat.size_pow_le (n + 1) dp
    have h3 : i.size ≤ (Cp + 1).size + ((n + 1) ^ dp).size :=
      (Nat.size_le_size h1).trans (Nat.size_mul_le _ _)
    omega
  have hlen_uv : ∀ w : ℕ, w ≤ n + c * n ^ k →
      (encNat w).length ≤ (c + 2).size + k * (n + 1).size + 1 := by
    intro w hw
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hnk : n ≤ (n + 1) ^ k := (Nat.le_succ n).trans (Nat.le_self_pow (by omega) _)
    have h1 : w ≤ (c + 2) * (n + 1) ^ k := by
      have hnk2 : n ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ n) k
      have : c * n ^ k ≤ c * (n + 1) ^ k := Nat.mul_le_mul_left c hnk2
      have hmul : (c + 2) * (n + 1) ^ k = c * (n + 1) ^ k + 2 * (n + 1) ^ k := by ring
      omega
    have h2 := Nat.size_pow_le (n + 1) k
    have h3 : w.size ≤ (c + 2).size + ((n + 1) ^ k).size :=
      (Nat.size_le_size h1).trans (Nat.size_mul_le _ _)
    omega
  have hlen_n : (encNat n).length ≤ (n + 1).size := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (Nat.le_succ n)
  have hlen_tag : (encNat tag).length ≤ 3 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact (Nat.size_le_size htag).trans (by decide)
  have hbody_le : (encTuple6Body (floorRoot (3 * k) n) i n u v tag).length ≤
      (A + B + 1) * ((encNat (n + 1)).length + 1) + 2 * floorRoot (3 * k) n := by
    rw [length_encTuple6Body]
    have hu' := hlen_uv u hu
    have hv' := hlen_uv v hv
    have hsz : (n + 1).size = (encNat (n + 1)).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
    rw [hsz] at hlen_i hu' hv' hlen_n
    have hAB : A * (encNat (n + 1)).length + B ≤
        (A + B + 1) * ((encNat (n + 1)).length + 1) := by
      have hexp : (A + B + 1) * ((encNat (n + 1)).length + 1) =
          A * (encNat (n + 1)).length + A + B * (encNat (n + 1)).length + B +
          (encNat (n + 1)).length + 1 := by ring
      omega
    have hAexp : A * (encNat (n + 1)).length =
        2 * (dp * (encNat (n + 1)).length) + 4 * (k * (encNat (n + 1)).length) +
        10 * (encNat (n + 1)).length := by simp only [A]; ring
    have hBdef : B = 2 * (Cp + 1).size + 4 * (c + 2).size + 35 := rfl
    omega
  -- Compare `(6 * k)`-th powers: LHS^(6k) ≤ n^3 ≤ (ceilRoot (2*k) n)^(6k).
  set L := (A + B + 1) * ((encNat (n + 1)).length + 1)
  set r := floorRoot (3 * k) n
  set m := ceilRoot (2 * k) n
  have hL_pow : L ^ (6 * k) ≤ (A + B + 1) ^ (6 * k) * CL * (n + 2) := by
    calc L ^ (6 * k) = (A + B + 1) ^ (6 * k) * ((encNat (n + 1)).length + 1) ^ (6 * k) :=
          mul_pow _ _ _
      _ ≤ (A + B + 1) ^ (6 * k) * (CL * (n + 2)) := Nat.mul_le_mul_left _ (hCL (n + 1))
      _ = _ := by ring
  have hr_pow : r ^ (6 * k) ≤ n ^ 2 := by
    have h1 : r ^ (3 * k) ≤ n := floorRoot_pow_le (by omega)
    calc r ^ (6 * k) = (r ^ (3 * k)) ^ 2 := by rw [← pow_mul]; congr 1; ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left h1 2
  have hsum_pow : (L + 2 * r) ^ (6 * k) ≤
      4 ^ (6 * k) * ((A + B + 1) ^ (6 * k) * CL * (n + 2) + n ^ 2) := by
    have hmax : L + 2 * r ≤ 4 * max L r := by
      have := le_max_left L r; have := le_max_right L r; omega
    calc (L + 2 * r) ^ (6 * k) ≤ (4 * max L r) ^ (6 * k) := Nat.pow_le_pow_left hmax _
      _ = 4 ^ (6 * k) * (max L r) ^ (6 * k) := mul_pow _ _ _
      _ ≤ 4 ^ (6 * k) * (L ^ (6 * k) + r ^ (6 * k)) := by
          apply Nat.mul_le_mul_left
          rcases le_total L r with h | h
          · rw [max_eq_right h]; exact Nat.le_add_left _ _
          · rw [max_eq_left h]; exact Nat.le_add_right _ _
      _ ≤ 4 ^ (6 * k) * ((A + B + 1) ^ (6 * k) * CL * (n + 2) + n ^ 2) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add hL_pow hr_pow)
  have hdom : 4 ^ (6 * k) * ((A + B + 1) ^ (6 * k) * CL * (n + 2) + n ^ 2) ≤ n ^ 3 := by
    have hn2_le : n + 2 ≤ 2 * n := by omega
    have h1 : (A + B + 1) ^ (6 * k) * CL * (n + 2) + n ^ 2 ≤
        ((A + B + 1) ^ (6 * k) * CL * 2 + 2) * n ^ 2 := by
      have ha : (A + B + 1) ^ (6 * k) * CL * (n + 2) ≤
          (A + B + 1) ^ (6 * k) * CL * (2 * n) := Nat.mul_le_mul_left _ hn2_le
      have hb : n ≤ n ^ 2 := Nat.le_self_pow (by omega) n
      have hc : (A + B + 1) ^ (6 * k) * CL * (2 * n) ≤
          (A + B + 1) ^ (6 * k) * CL * 2 * n ^ 2 := by
        calc _ = ((A + B + 1) ^ (6 * k) * CL * 2) * n := by ring
          _ ≤ ((A + B + 1) ^ (6 * k) * CL * 2) * n ^ 2 := Nat.mul_le_mul_left _ hb
      have hexp : ((A + B + 1) ^ (6 * k) * CL * 2 + 2) * n ^ 2 =
          (A + B + 1) ^ (6 * k) * CL * 2 * n ^ 2 + 2 * n ^ 2 := by ring
      omega
    calc 4 ^ (6 * k) * ((A + B + 1) ^ (6 * k) * CL * (n + 2) + n ^ 2)
        ≤ 4 ^ (6 * k) * (((A + B + 1) ^ (6 * k) * CL * 2 + 2) * n ^ 2) :=
          Nat.mul_le_mul_left _ h1
      _ = (4 ^ (6 * k) * ((A + B + 1) ^ (6 * k) * CL * 2 + 2)) * n ^ 2 := by ring
      _ ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hnBig
      _ = n ^ 3 := by ring
  have hm_pow : n ^ 3 ≤ m ^ (6 * k) := by
    have h1 : n ≤ m ^ (2 * k) := le_ceilRoot_pow (by omega)
    calc n ^ 3 ≤ (m ^ (2 * k)) ^ 3 := Nat.pow_le_pow_left h1 3
      _ = m ^ (6 * k) := by rw [← pow_mul]; congr 1; ring
  have hLm : L + 2 * r ≤ m := by
    by_contra hgt
    have hlt : m < L + 2 * r := by omega
    have hlt_pow : m ^ (6 * k) < (L + 2 * r) ^ (6 * k) := Nat.pow_lt_pow_left hlt (by omega)
    have hle_pow : (L + 2 * r) ^ (6 * k) ≤ m ^ (6 * k) := (hsum_pow.trans hdom).trans hm_pow
    omega
  exact hbody_le.trans hLm

/-- For any `c₂, k ≥ 1` and `p : PVFunc 0 1`, there is a threshold `N_adv ≥ 1` such that for every
`n ≥ N_adv`, `i ≤ (p.fn ![unaryCode n]).size`, and any circuit `D_m` on `m = ⌈n^{1/(2k)}⌉` inputs
of size `≤ c₂ * m ^ k`, the packed advice `frame (encNat i) ++ frame (encCircuit 1 ⟨m, D_m⟩)`
has length at most `advLen n = ⌊n^{2/3}⌋`. -/
theorem exists_advice_fit_threshold {c₂ k : ℕ} (hc₂ : 1 ≤ c₂) (hk : 1 ≤ k) (p : PVFunc 0 1) :
    ∃ N_adv ≥ 1, ∀ n ≥ N_adv, ∀ i : ℕ, i ≤ (p.fn ![unaryCode n]).size →
      ∀ D : Circuit Boolean.signature (ceilRoot (2 * k) n) 1,
        D.size ≤ c₂ * (ceilRoot (2 * k) n) ^ k →
        (frame (encNat i) ++ frame (encCircuit 1 ⟨ceilRoot (2 * k) n, D⟩)).length ≤ advLen n := by
  obtain ⟨Cp, dp, hCp⟩ := exists_pvFunc_unaryCode_size_bound p
  obtain ⟨CL, hCL⟩ := exists_pow_length_encNat_le 12
  let K0 : ℕ := 2 * dp + 2 * (Cp + 1).size + 128 * c₂ * (k + 1) + 64 * c₂ * (c₂ + 2).size + 300
  let N_adv : ℕ := max 4 (K0 ^ 12 * 2 ^ (12 * k + 12) * CL * 4 + 4)
  refine ⟨N_adv, le_trans (by omega) (le_max_left _ _), fun n hn i hi D hD => ?_⟩
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnBig : K0 ^ 12 * 2 ^ (12 * k + 12) * CL * 4 + 4 ≤ n := le_trans (le_max_right _ _) hn
  let m := ceilRoot (2 * k) n
  have hm_pos : 1 ≤ m := ceilRoot_pos_of_pos (by omega) (by omega)
  have hm_le_n : m ≤ n := ceilRoot_le (by omega)
  have hmk_ge_m : m ≤ m ^ k := Nat.le_self_pow (by omega) m
  have hlen_i : (encNat i).length ≤ (Cp + 1).size + dp * (n + 1).size + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have h1 : i ≤ (Cp + 1) * (n + 1) ^ dp :=
      hi.trans ((hCp n).trans (Nat.mul_le_mul_right _ (Nat.le_succ Cp)))
    have h2 := Nat.size_pow_le (n + 1) dp
    have h3 : i.size ≤ (Cp + 1).size + ((n + 1) ^ dp).size :=
      (Nat.size_le_size h1).trans (Nat.size_mul_le _ _)
    omega
  have hsz_ms : (m + c₂ * m ^ k).size ≤ (c₂ + 2).size + k * (n + 1).size + 1 := by
    have h1 : m + c₂ * m ^ k ≤ (c₂ + 2) * (n + 1) ^ k := by
      have hmk : m ^ k ≤ (n + 1) ^ k := Nat.pow_le_pow_left (hm_le_n.trans (Nat.le_succ n)) k
      have hm1 : m ≤ (n + 1) ^ k := hmk_ge_m.trans hmk
      have hcmk : c₂ * m ^ k ≤ c₂ * (n + 1) ^ k := Nat.mul_le_mul_left c₂ hmk
      have hexp : (c₂ + 2) * (n + 1) ^ k = c₂ * (n + 1) ^ k + 2 * (n + 1) ^ k := by ring
      omega
    have h2 := Nat.size_pow_le (n + 1) k
    have h3 : (m + c₂ * m ^ k).size ≤ (c₂ + 2).size + ((n + 1) ^ k).size :=
      (Nat.size_le_size h1).trans (Nat.size_mul_le _ _)
    omega
  have hcirc : (encCircuit 1 ⟨m, D⟩).length ≤
      2 * m + 2 + 2 * (c₂ * m ^ k * (8 * (m + c₂ * m ^ k).size + 33)) +
      2 * (m + c₂ * m ^ k).size + 4 := length_encCircuit_le_log D hD
  have hpack_le : (frame (encNat i) ++ frame (encCircuit 1 ⟨m, D⟩)).length ≤
      K0 * m ^ k * ((encNat (n + 1)).length + 1) := by
    rw [List.length_append, length_frame, length_frame]
    have hsz_eq : (n + 1).size = (encNat (n + 1)).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
    rw [hsz_eq] at hlen_i hsz_ms
    set L := (encNat (n + 1)).length + 1
    have hL1 : 1 ≤ L := Nat.succ_pos _
    have hmk1 : 1 ≤ m ^ k := Nat.one_le_pow _ _ hm_pos
    have h1 : 2 * (encNat i).length + 1 ≤ (2 * (Cp + 1).size + 2 * dp + 3) * L := by
      have hmul : (2 * (Cp + 1).size + 2 * dp + 3) * L =
          2 * ((Cp + 1).size * L) + 2 * (dp * (encNat (n + 1)).length) + 2 * dp + 3 * L := by
        simp only [L]; ring
      have hcp : (Cp + 1).size ≤ (Cp + 1).size * L := Nat.le_mul_of_pos_right _ hL1
      omega
    have h2 : 2 * (2 * m + 2 + 2 * (c₂ * m ^ k * (8 * (m + c₂ * m ^ k).size + 33)) +
        2 * (m + c₂ * m ^ k).size + 4) + 1 ≤
        (128 * c₂ * (k + 1) + 64 * c₂ * (c₂ + 2).size + 240) * m ^ k * L := by
      have hms_le : 8 * (m + c₂ * m ^ k).size + 33 ≤ (8 * (c₂ + 2).size + 8 * k + 41) * L := by
        have hmul : (8 * (c₂ + 2).size + 8 * k + 41) * L =
            8 * ((c₂ + 2).size * L) + 8 * (k * (encNat (n + 1)).length) + 8 * k + 41 * L := by
          simp only [L]; ring
        have hc2s : (c₂ + 2).size ≤ (c₂ + 2).size * L := Nat.le_mul_of_pos_right _ hL1
        omega
      have hterm1 : 4 * (c₂ * m ^ k * (8 * (m + c₂ * m ^ k).size + 33)) ≤
          (32 * c₂ * (c₂ + 2).size + 32 * c₂ * k + 164 * c₂) * m ^ k * L := by
        have hm := Nat.mul_le_mul_left (4 * (c₂ * m ^ k)) hms_le
        calc 4 * (c₂ * m ^ k * (8 * (m + c₂ * m ^ k).size + 33))
            = 4 * (c₂ * m ^ k) * (8 * (m + c₂ * m ^ k).size + 33) := by ring
          _ ≤ 4 * (c₂ * m ^ k) * ((8 * (c₂ + 2).size + 8 * k + 41) * L) := hm
          _ = (32 * c₂ * (c₂ + 2).size + 32 * c₂ * k + 164 * c₂) * m ^ k * L := by ring
      have hterm2 : 4 * (m + c₂ * m ^ k).size ≤ (4 * (c₂ + 2).size + 4 * k + 4) * m ^ k * L := by
        have ha : (c₂ + 2).size ≤ (c₂ + 2).size * m ^ k * L := by
          have : 1 ≤ m ^ k * L := Nat.mul_pos hmk1 hL1
          calc (c₂ + 2).size = (c₂ + 2).size * 1 := (mul_one _).symm
            _ ≤ (c₂ + 2).size * (m ^ k * L) := Nat.mul_le_mul_left _ this
            _ = _ := by ring
        have hb : k * (encNat (n + 1)).length ≤ k * m ^ k * L := by
          have h1' : (encNat (n + 1)).length ≤ L := Nat.le_succ _
          have h2' : L ≤ m ^ k * L := Nat.le_mul_of_pos_left _ hmk1
          calc k * (encNat (n + 1)).length ≤ k * (m ^ k * L) :=
                Nat.mul_le_mul_left k (h1'.trans h2')
            _ = _ := by ring
        have hc1 : 1 ≤ m ^ k * L := Nat.mul_pos hmk1 hL1
        have hmul : (4 * (c₂ + 2).size + 4 * k + 4) * m ^ k * L =
            4 * ((c₂ + 2).size * m ^ k * L) + 4 * (k * m ^ k * L) + 4 * (m ^ k * L) := by ring
        omega
      have hterm3 : 4 * m + 13 ≤ 17 * m ^ k * L := by
        have h1' : 1 ≤ m ^ k * L := Nat.mul_pos hmk1 hL1
        have h2' : m ≤ m ^ k * L := hmk_ge_m.trans (Nat.le_mul_of_pos_right _ hL1)
        have hmul : 17 * m ^ k * L = 4 * (m ^ k * L) + 13 * (m ^ k * L) := by ring
        omega
      have hsum : (32 * c₂ * (c₂ + 2).size + 32 * c₂ * k + 164 * c₂) +
          (4 * (c₂ + 2).size + 4 * k + 4) + 17 ≤
          128 * c₂ * (k + 1) + 64 * c₂ * (c₂ + 2).size + 240 := by
        have h2' : 4 * (c₂ + 2).size ≤ 4 * c₂ * (c₂ + 2).size := by
          have := Nat.mul_le_mul_right (c₂ + 2).size (show 4 ≤ 4 * c₂ by omega)
          simpa [Nat.mul_assoc] using this
        have h3' : 4 * k ≤ 4 * c₂ * k := by
          have := Nat.mul_le_mul_right k (show 4 ≤ 4 * c₂ by omega)
          simpa [Nat.mul_assoc] using this
        have hexp : 128 * c₂ * (k + 1) = 128 * c₂ * k + 128 * c₂ := by ring
        have hsz2 : 2 ≤ (c₂ + 2).size := by
          have h3 : (3 : ℕ).size = 2 := by decide
          exact h3 ▸ Nat.size_le_size (by omega)
        have hmul_sum : 32 * c₂ * (c₂ + 2).size + 4 * c₂ * (c₂ + 2).size +
            28 * c₂ * (c₂ + 2).size = 64 * c₂ * (c₂ + 2).size := by ring
        have h56 : 56 * c₂ ≤ 28 * c₂ * (c₂ + 2).size := by
          calc 56 * c₂ = 28 * c₂ * 2 := by ring
            _ ≤ 28 * c₂ * (c₂ + 2).size := Nat.mul_le_mul_left _ hsz2
        have h36k : 32 * c₂ * k + 4 * c₂ * k + 92 * c₂ * k = 128 * c₂ * k := by ring
        omega
      have htot := Nat.mul_le_mul_right (m ^ k * L) hsum
      have hlhs : ((32 * c₂ * (c₂ + 2).size + 32 * c₂ * k + 164 * c₂) +
          (4 * (c₂ + 2).size + 4 * k + 4) + 17) * (m ^ k * L) =
          (32 * c₂ * (c₂ + 2).size + 32 * c₂ * k + 164 * c₂) * m ^ k * L +
          (4 * (c₂ + 2).size + 4 * k + 4) * m ^ k * L + 17 * m ^ k * L := by ring
      have hrhs : (128 * c₂ * (k + 1) + 64 * c₂ * (c₂ + 2).size + 240) * (m ^ k * L) =
          (128 * c₂ * (k + 1) + 64 * c₂ * (c₂ + 2).size + 240) * m ^ k * L := by ring
      omega
    have h1' : (2 * (Cp + 1).size + 2 * dp + 3) * L ≤
        (2 * (Cp + 1).size + 2 * dp + 3) * m ^ k * L := by
      calc _ = (2 * (Cp + 1).size + 2 * dp + 3) * (1 * L) := by ring
        _ ≤ (2 * (Cp + 1).size + 2 * dp + 3) * (m ^ k * L) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hmk1)
        _ = _ := by ring
    have hK0 : (2 * (Cp + 1).size + 2 * dp + 3) * m ^ k * L +
        (128 * c₂ * (k + 1) + 64 * c₂ * (c₂ + 2).size + 240) * m ^ k * L ≤
        K0 * m ^ k * L := by
      have : (2 * (Cp + 1).size + 2 * dp + 3) +
          (128 * c₂ * (k + 1) + 64 * c₂ * (c₂ + 2).size + 240) ≤ K0 := by
        simp only [K0]; omega
      have hmul := Nat.mul_le_mul_right (m ^ k * L) this
      calc _ = ((2 * (Cp + 1).size + 2 * dp + 3) +
            (128 * c₂ * (k + 1) + 64 * c₂ * (c₂ + 2).size + 240)) * (m ^ k * L) := by ring
        _ ≤ K0 * (m ^ k * L) := hmul
        _ = K0 * m ^ k * L := by ring
    omega
  -- Raise both sides to the 12th power: LHS^12 < n^8 < (advLen n + 1)^12.
  set S := (frame (encNat i) ++ frame (encCircuit 1 ⟨m, D⟩)).length
  have hm_pow12 : (m ^ k) ^ 12 ≤ 2 ^ (12 * k + 12) * n ^ 6 := by
    have hfl : m ≤ floorRoot (2 * k) n + 1 := ceilRoot_le_floorRoot_succ (by omega)
    have hfl_pow : (floorRoot (2 * k) n) ^ (2 * k) ≤ n := floorRoot_pow_le (by omega)
    have hfl_ge1 : 1 ≤ floorRoot (2 * k) n := by
      by_contra h0
      have hz : floorRoot (2 * k) n = 0 := by omega
      have hlt := lt_succ_floorRoot_pow (r := 2 * k) (n := n) (by omega)
      rw [hz, zero_add, one_pow] at hlt; omega
    have hm_le2 : m ≤ 2 * floorRoot (2 * k) n := by omega
    calc (m ^ k) ^ 12 = m ^ (12 * k) := by rw [← pow_mul]; congr 1; ring
      _ ≤ (2 * floorRoot (2 * k) n) ^ (12 * k) := Nat.pow_le_pow_left hm_le2 _
      _ = 2 ^ (12 * k) * ((floorRoot (2 * k) n) ^ (2 * k)) ^ 6 := by
          rw [mul_pow, ← pow_mul]; congr 2; ring
      _ ≤ 2 ^ (12 * k) * n ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hfl_pow 6)
      _ ≤ 2 ^ (12 * k + 12) * n ^ 6 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hS12 : S ^ 12 < n ^ 8 := by
    have h1 : S ^ 12 ≤ (K0 * m ^ k * ((encNat (n + 1)).length + 1)) ^ 12 :=
      Nat.pow_le_pow_left hpack_le 12
    have h2 : (K0 * m ^ k * ((encNat (n + 1)).length + 1)) ^ 12 =
        K0 ^ 12 * (m ^ k) ^ 12 * ((encNat (n + 1)).length + 1) ^ 12 := by
      rw [mul_pow, mul_pow]
    have h3 : ((encNat (n + 1)).length + 1) ^ 12 ≤ CL * (n + 2) := hCL (n + 1)
    have hn2_le : n + 2 ≤ 2 * n := by omega
    have h4 : K0 ^ 12 * (m ^ k) ^ 12 * ((encNat (n + 1)).length + 1) ^ 12 ≤
        (K0 ^ 12 * 2 ^ (12 * k + 12) * CL * 2) * n ^ 7 := by
      calc K0 ^ 12 * (m ^ k) ^ 12 * ((encNat (n + 1)).length + 1) ^ 12
          ≤ K0 ^ 12 * (2 ^ (12 * k + 12) * n ^ 6) * (CL * (2 * n)) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ hm_pow12)
              (h3.trans (Nat.mul_le_mul_left CL hn2_le))
        _ = (K0 ^ 12 * 2 ^ (12 * k + 12) * CL * 2) * (n ^ 6 * n) := by ac_rfl
        _ = (K0 ^ 12 * 2 ^ (12 * k + 12) * CL * 2) * n ^ 7 := by rfl
    have h5 : (K0 ^ 12 * 2 ^ (12 * k + 12) * CL * 2) * n ^ 7 < n ^ 8 := by
      have hlt : K0 ^ 12 * 2 ^ (12 * k + 12) * CL * 2 < n := by omega
      calc _ < n * n ^ 7 := Nat.mul_lt_mul_of_pos_right hlt (Nat.pow_pos (by omega))
        _ = n ^ 8 := (pow_succ' n 7).symm
    exact lt_of_le_of_lt (h1.trans (h2.trans_le h4)) h5
  have hadv12 : n ^ 8 < (advLen n + 1) ^ 12 := by
    have h1 : n ^ 2 < (advLen n + 1) ^ 3 := lt_succ_advLen_cube (by omega)
    calc n ^ 8 = (n ^ 2) ^ 4 := by ring
      _ < ((advLen n + 1) ^ 3) ^ 4 := Nat.pow_lt_pow_left h1 (by omega)
      _ = (advLen n + 1) ^ 12 := by ring
  have hS_lt : S < advLen n + 1 := by
    by_contra hge
    have hle : advLen n + 1 ≤ S := by omega
    have hpow := Nat.pow_le_pow_left hle 12
    omega
  omega

end Papers.arxiv_2602_19934
