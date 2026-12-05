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

public import Papers.arxiv_2602_19934.UnprovabilityKORecBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.OLoops
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Circuit Reconstruction Stages and Parameter Bounds (Section 5.1)

This module proves the parameter bounds (`reconstructEval_par_bounds`) and explicit-degree
`ComputableInO` stage lemmas (`reconstructEval_outerStep`, `reconstructEval_stageB`,
`reconstructEval_stageC`, `reconstructEval_stageD`) used by `UnprovabilityKORec.lean` to certify
`reconstructEval` in `DTIME[(n + 1)^{3k+2}]/n^{2/3}`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM
open FirstOrder FirstOrder.Language

/-! ### `DTIME[(n + 1)^{3k+2}]/n^{2/3}` Stage Helpers for `reconstructEval` -/

/-- One step of the outer gate-reconstruction fold. -/
@[expose] def outerRecStep (pv : QueryPar × ℕ) (st : ℕ × List (Op × List ℕ)) (_ : Bool) :
    ℕ × List (Op × List ℕ) :=
  (st.1 + 1, st.2 ++ [reconstructGate pv.1 pv.2 (pv.1.2.1.2 + st.1)])

theorem outerRecStep_foldl_inv (par : QueryPar) (V t : ℕ) :
    (List.replicate t true).foldl (outerRecStep (par, V)) (0, []) =
      (t, (List.range t).map fun j => reconstructGate par V (par.2.1.2 + j)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.replicate_succ', List.foldl_append, ih, List.foldl_cons, List.foldl_nil,
      List.range_succ, List.map_append, List.map_singleton]
    rfl

theorem encList_encGate_len_le {l : List (Op × List ℕ)} {B : ℕ}
    (hl : ∀ g ∈ l, (encGate g).length ≤ B) :
    (encList encGate l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp
  | cons g tl ih =>
    rw [encList_cons, List.length_append, length_frame, List.length_cons]
    have hg := hl g (List.mem_cons_self ..)
    have htl := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    nlinarith

theorem length_encGate_reconstructGate_le (par : QueryPar) (V v : ℕ) :
    (encGate (reconstructGate par V v)).length ≤ 4 * (encNat V).length + 16 := by
  have hop : (encOp (reconstructGate par V v).1).length ≤ 4 := by
    cases (reconstructGate par V v).1 with | const b => cases b <;> decide | _ => decide
  have hw := reconstructGate_wire_le par V v
  have hlen_w : ∀ w ∈ (reconstructGate par V v).2, (encNat w).length ≤ (encNat V).length := by
    intro w hwm
    simp only [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le_size (hw w hwm)
  have har2 : (reconstructGate par V v).2.length ≤ 2 := reconstructGate_arity_le par V v
  have hargs : (encList encNat (reconstructGate par V v).2).length ≤
      2 * (2 * (encNat V).length + 1) := by
    cases hl : (reconstructGate par V v).2 with
    | nil => simp
    | cons a tl =>
      cases tl with
      | nil =>
        have ha := hlen_w a (by simp [hl])
        rw [encList_cons, encList_nil, List.append_nil, length_frame]; omega
      | cons b tl' =>
        cases tl' with
        | nil =>
          have ha := hlen_w a (by simp [hl])
          have hb := hlen_w b (by simp [hl])
          rw [encList_cons, encList_cons, encList_nil, List.append_nil, List.length_append,
            length_frame, length_frame]; omega
        | cons _ _ => simp [hl] at har2
  have hgLen : (encGate (reconstructGate par V v)).length =
      2 * (encOp (reconstructGate par V v).1).length + 1 +
        (encList encNat (reconstructGate par V v).2).length := length_encPair _
  omega

/-- Decoded query-parameter record `(m, r, i, n, dGates, dOut)` extracted from `(x, a)`. -/
@[expose] def parOfRec (c₂ k : ℕ) (p : List Bool × List Bool) : QueryPar :=
  let n := p.1.length
  let m := ceilRoot (2 * k) n
  let r := floorRoot (3 * k) n
  let s₂ := c₂ * m ^ k
  let W := (m + s₂).size
  let i := decodeNatBits ((unframe p.2).take m)
  let dCode := dropFrame (unframe (dropFrame p.2))
  let dGates := decodeGatesCapped s₂ W (unframe dCode)
  let dOut := decodeNatBits ((unframe (dropFrame dCode)).take W)
  ((m, r), (i, n), (dGates, dOut))

theorem reconstructEval_par_bounds {c₁ c₂ k e eLog Clog A M2 Kq : ℕ}
    (_hc₁ : 1 ≤ c₁) (hc₂ : 1 ≤ c₂) (hk : 1 ≤ k) (_he : 1 ≤ e)
    (heLog_ge3 : 3 ≤ eLog) (he_le_eLog : e ≤ eLog) (hClog : ∀ n, ((encNat n).length + 1) ^ eLog ≤
      Clog * (n + 1)) (hA_eq : A = (8 * (c₁ + c₂ + 2).size + 8 * k + 64) ^ eLog * Clog)
    (hA1 : 1 ≤ A) (hM2_eq : M2 = (c₂ + 2) ^ 2 * 2 ^ (2 * k) * A) (hM2_ge_A : A ≤ M2)
    (hKq_eq : Kq = 64 * M2) (p : List Bool × List Bool) :
    let n := p.1.length
    let N := p.1.length + p.2.length
    let m := ceilRoot (2 * k) n
    let s₁ := c₁ * n ^ k
    let s₂ := c₂ * m ^ k
    let V := n + s₁
    let W := (m + s₂).size
    let par := parOfRec c₂ k p
    let gMax := listMax (fun g => (encGate g).length) par.2.2.1
    let inpB := par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
      (encNat V).length + (encNat V).length + 4
    let Q := (par.2.2.1.length + 1) *
      (inpB + par.2.2.1.length + (gMax + 1) ^ e + (encList encGate par.2.2.1).length) +
      ((encNat par.2.2.2).length + 1) ^ e
    (Q ≤ Kq * (N + 1) ^ 2) ∧
    ((encQueryPar par).length ≤ Kq * (N + 1) ^ 2) ∧
    ((8 * W + 33) ^ eLog ≤ 2 * A * (N + 1)) ∧
    ((8 * (encNat V).length + 33) ^ eLog ≤ 2 * A * (N + 1)) ∧
    (s₂ ≤ c₂ * 2 ^ (2 * k) * (N + 1)) ∧
    ((s₂ + 1) * (N + s₂ + W + 1) ≤ Kq * (N + 1) ^ 2) := by
  set n := p.1.length
  set N := p.1.length + p.2.length
  set m := ceilRoot (2 * k) n
  set r := floorRoot (3 * k) n
  set s₁ := c₁ * n ^ k
  set s₂ := c₂ * m ^ k
  set V := n + s₁
  set W := (m + s₂).size
  set par := parOfRec c₂ k p
  set dGates := par.2.2.1
  set dOut := par.2.2.2
  have hmsq : m ^ (2 * k) ≤ 2 ^ (2 * k) * (n + 1) := by
    rcases Nat.eq_zero_or_pos n with hn0 | hpos
    · simp only [m]; rw [hn0, ceilRoot_zero (by omega), zero_pow (by omega)]; exact Nat.zero_le _
    · have hfl := ceilRoot_le_floorRoot_succ (r := 2 * k) (n := n) (by omega)
      have hfl_pow : (floorRoot (2 * k) n) ^ (2 * k) ≤ n := floorRoot_pow_le (by omega)
      have hfl_ge1 : 1 ≤ floorRoot (2 * k) n := by
        by_contra h0
        have hz : floorRoot (2 * k) n = 0 := by omega
        have hlt := lt_succ_floorRoot_pow (r := 2 * k) (n := n) (by omega)
        rw [hz, zero_add, one_pow] at hlt; omega
      calc m ^ (2 * k) ≤ (2 * floorRoot (2 * k) n) ^ (2 * k) := Nat.pow_le_pow_left (by omega) _
        _ = 2 ^ (2 * k) * (floorRoot (2 * k) n) ^ (2 * k) := mul_pow _ _ _
        _ ≤ 2 ^ (2 * k) * (n + 1) := Nat.mul_le_mul_left _ (hfl_pow.trans (Nat.le_succ n))
  have hm_le : m ≤ n := ceilRoot_le (by omega)
  have hr_le : r ≤ n := floorRoot_le (3 * k) n
  have hs2_sq : s₂ ^ 2 ≤ c₂ ^ 2 * 2 ^ (2 * k) * (N + 1) := by
    calc s₂ ^ 2 = c₂ ^ 2 * m ^ (2 * k) := by
          simp only [s₂]; rw [mul_pow, ← pow_mul]; congr 2; ring
      _ ≤ c₂ ^ 2 * (2 ^ (2 * k) * (n + 1)) := Nat.mul_le_mul_left _ hmsq
      _ ≤ c₂ ^ 2 * (2 ^ (2 * k) * (N + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have hs2_le : s₂ ≤ c₂ * 2 ^ (2 * k) * (N + 1) := by
    have hmk_le : m ^ k ≤ 2 ^ (2 * k) * (n + 1) :=
      (Nat.le_self_pow (n := 2) (by decide) (m ^ k)).trans
        (by rw [← pow_mul, show k * 2 = 2 * k by ring]; exact hmsq)
    calc s₂ = c₂ * m ^ k := rfl
      _ ≤ c₂ * (2 ^ (2 * k) * (n + 1)) := Nat.mul_le_mul_left c₂ hmk_le
      _ ≤ c₂ * (2 ^ (2 * k) * (N + 1)) :=
          Nat.mul_le_mul_left c₂ (Nat.mul_le_mul_left _ (by omega))
      _ = _ := by ring
  have hsz_N : (N + 1).size = (encNat (N + 1)).length := by
    rw [encNat_apply, Nat.size_eq_bits_len]
  have hW_le : W ≤ (c₁ + c₂ + 2).size + k * (encNat (N + 1)).length + 2 := by
    have h1 : m + s₂ ≤ (c₁ + c₂ + 2) * (N + 1) ^ k := by
      have hmk : m ^ k ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have hm1 : m ≤ (N + 1) ^ k := (by omega : m ≤ N + 1).trans (Nat.le_self_pow (by omega) _)
      have hcmk : c₂ * m ^ k ≤ c₂ * (N + 1) ^ k := Nat.mul_le_mul_left c₂ hmk
      have hexp : (c₁ + c₂ + 2) * (N + 1) ^ k =
          c₁ * (N + 1) ^ k + c₂ * (N + 1) ^ k + 2 * (N + 1) ^ k := by ring
      omega
    have h2 := Nat.size_pow_le (N + 1) k
    rw [hsz_N] at h2
    have h3 : W ≤ (c₁ + c₂ + 2).size + ((N + 1) ^ k).size :=
      (Nat.size_le_size h1).trans (Nat.size_mul_le _ _)
    omega
  have hV_len : (encNat V).length ≤ (c₁ + c₂ + 2).size + k * (encNat (N + 1)).length + 2 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have h1 : V ≤ (c₁ + c₂ + 2) * (N + 1) ^ k := by
      have hnk : n ^ k ≤ (N + 1) ^ k := Nat.pow_le_pow_left (by omega) k
      have hn1 : n ≤ (N + 1) ^ k := (by omega : n ≤ N + 1).trans (Nat.le_self_pow (by omega) _)
      have hcnk : c₁ * n ^ k ≤ c₁ * (N + 1) ^ k := Nat.mul_le_mul_left c₁ hnk
      have hexp : (c₁ + c₂ + 2) * (N + 1) ^ k =
          c₁ * (N + 1) ^ k + c₂ * (N + 1) ^ k + 2 * (N + 1) ^ k := by ring
      omega
    have h2 := Nat.size_pow_le (N + 1) k
    rw [hsz_N] at h2
    have h3 : V.size ≤ (c₁ + c₂ + 2).size + ((N + 1) ^ k).size :=
      (Nat.size_le_size h1).trans (Nat.size_mul_le _ _)
    omega
  have hlog_pow : ∀ u : ℕ, u ≤ (c₁ + c₂ + 2).size + k * (encNat (N + 1)).length + 2 →
      (8 * u + 33) ^ eLog ≤ 2 * A * (N + 1) := by
    intro u hu
    have h1 : 8 * u + 33 ≤
        (8 * (c₁ + c₂ + 2).size + 8 * k + 64) * ((encNat (N + 1)).length + 1) := by
      have hmul : (8 * (c₁ + c₂ + 2).size + 8 * k + 64) * ((encNat (N + 1)).length + 1) =
          8 * (c₁ + c₂ + 2).size * (encNat (N + 1)).length + 8 * (c₁ + c₂ + 2).size +
          8 * (k * (encNat (N + 1)).length) + 8 * k + 64 * (encNat (N + 1)).length + 64 := by ring
      omega
    have hN2 : N + 2 ≤ 2 * (N + 1) := by omega
    calc (8 * u + 33) ^ eLog
        ≤ ((8 * (c₁ + c₂ + 2).size + 8 * k + 64) * ((encNat (N + 1)).length + 1)) ^ eLog :=
          Nat.pow_le_pow_left h1 eLog
      _ = (8 * (c₁ + c₂ + 2).size + 8 * k + 64) ^ eLog *
            ((encNat (N + 1)).length + 1) ^ eLog := mul_pow _ _ _
      _ ≤ (8 * (c₁ + c₂ + 2).size + 8 * k + 64) ^ eLog * (Clog * (N + 2)) :=
          Nat.mul_le_mul_left _ (hClog (N + 1))
      _ = A * (N + 2) := by rw [hA_eq]; ring
      _ ≤ A * (2 * (N + 1)) := Nat.mul_le_mul_left A hN2
      _ = 2 * A * (N + 1) := by ring
  have hW_pow := hlog_pow W hW_le
  have hV_pow := hlog_pow (encNat V).length hV_len
  have hW_lin : 8 * W + 33 ≤ 2 * A * (N + 1) := (Nat.le_self_pow (by omega) _).trans hW_pow
  have hV_lin : 8 * (encNat V).length + 33 ≤ 2 * A * (N + 1) :=
    (Nat.le_self_pow (by omega) _).trans hV_pow
  have hdg_len : dGates.length ≤ s₂ := length_decodeGatesCapped_le _ _ _
  have hdg_wire : ∀ g ∈ dGates, (encGate g).length ≤ 4 * W + 16 :=
    length_encGate_mem_decodeGatesCapped_le s₂ W _
  have hgMax_le : listMax (fun g => (encGate g).length) dGates ≤ 4 * W + 16 :=
    listMax_le hdg_wire
  have hdg_enc : (encList encGate dGates).length ≤ s₂ * (8 * W + 33) :=
    length_encList_decodeGatesCapped_le s₂ W _
  have hi_len : (encNat par.2.1.1).length ≤ m :=
    (length_encNat_decodeNatBits_le _).trans (List.length_take_le _ _)
  have hdout_len : (encNat dOut).length ≤ W :=
    (length_encNat_decodeNatBits_le _).trans (List.length_take_le _ _)
  have hn_len : (encNat n).length ≤ n := by
    rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hgMax_pow : (listMax (fun g => (encGate g).length) dGates + 1) ^ e ≤ 2 * A * (N + 1) :=
    (Nat.pow_le_pow_left (by omega : listMax (fun g => (encGate g).length) dGates + 1 ≤
      8 * W + 33) e).trans
      ((Nat.pow_le_pow_right (by omega) he_le_eLog).trans hW_pow)
  have hdout_pow : ((encNat dOut).length + 1) ^ e ≤ 2 * A * (N + 1) :=
    (Nat.pow_le_pow_left (by omega : (encNat dOut).length + 1 ≤ 8 * W + 33) e).trans
      ((Nat.pow_le_pow_right (by omega) he_le_eLog).trans hW_pow)
  have hs2_plus1_sq : (s₂ + 1) ^ 2 ≤ 4 * (c₂ + 2) ^ 2 * 2 ^ (2 * k) * (N + 1) := by
    have h1 : (s₂ + 1) ^ 2 ≤ 2 * s₂ ^ 2 + 2 := by nlinarith
    have hc2_le : c₂ ^ 2 ≤ (c₂ + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : 2 * s₂ ^ 2 ≤ 2 * (c₂ + 2) ^ 2 * 2 ^ (2 * k) * (N + 1) := by
      calc 2 * s₂ ^ 2 ≤ 2 * (c₂ ^ 2 * 2 ^ (2 * k) * (N + 1)) := Nat.mul_le_mul_left 2 hs2_sq
        _ ≤ 2 * ((c₂ + 2) ^ 2 * 2 ^ (2 * k) * (N + 1)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc2_le))
        _ = _ := by ring
    have h3 : 2 ≤ 2 * (c₂ + 2) ^ 2 * 2 ^ (2 * k) * (N + 1) := by
      have hpos1 : 1 ≤ (c₂ + 2) ^ 2 * 2 ^ (2 * k) * (N + 1) :=
        Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) Nat.one_le_two_pow) (Nat.succ_pos N)
      linarith
    linarith
  have hs2_plus1_le : s₂ + 1 ≤ 2 * (c₂ + 2) * 2 ^ (2 * k) * (N + 1) := by
    have h1 : s₂ ≤ (c₂ + 2) * 2 ^ (2 * k) * (N + 1) :=
      hs2_le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    have h2 : 1 ≤ (c₂ + 2) * 2 ^ (2 * k) * (N + 1) :=
      Nat.mul_pos (Nat.mul_pos (by omega) Nat.one_le_two_pow) (Nat.succ_pos N)
    linarith
  have hM2_lin : (c₂ + 2) * 2 ^ (2 * k) * A ≤ M2 := by
    have h1 : c₂ + 2 ≤ (c₂ + 2) ^ 2 := Nat.le_self_pow (n := 2) (by decide) _
    rw [hM2_eq, Nat.mul_assoc, Nat.mul_assoc]
    exact Nat.mul_le_mul_right (2 ^ (2 * k) * A) h1
  have hN1_sq : N + 1 ≤ (N + 1) ^ 2 := Nat.le_self_pow (n := 2) (by decide) _
  have hs2_enc_prod : (s₂ + 1) * (encList encGate dGates).length ≤ 8 * M2 * (N + 1) ^ 2 := by
    calc (s₂ + 1) * (encList encGate dGates).length
        ≤ (s₂ + 1) * ((s₂ + 1) * (8 * W + 33)) :=
          Nat.mul_le_mul_left _ (hdg_enc.trans (Nat.mul_le_mul_right _ (Nat.le_succ s₂)))
      _ = (s₂ + 1) ^ 2 * (8 * W + 33) := by ring
      _ ≤ (4 * (c₂ + 2) ^ 2 * 2 ^ (2 * k) * (N + 1)) * (2 * A * (N + 1)) :=
          Nat.mul_le_mul hs2_plus1_sq hW_lin
      _ = 8 * M2 * (N + 1) ^ 2 := by rw [hM2_eq]; ring
  have hs2_sq_M2 : (s₂ + 1) * s₂ ≤ 4 * M2 * (N + 1) ^ 2 := by
    calc (s₂ + 1) * s₂ ≤ (s₂ + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_succ s₂)
      _ ≤ 4 * (c₂ + 2) ^ 2 * 2 ^ (2 * k) * (N + 1) := hs2_plus1_sq
      _ ≤ 4 * M2 * (N + 1) ^ 2 := by
          have h1 : 4 * (c₂ + 2) ^ 2 * 2 ^ (2 * k) ≤ 4 * M2 := by
            have := Nat.le_mul_of_pos_right ((c₂ + 2) ^ 2 * 2 ^ (2 * k)) hA1
            rw [hM2_eq]; linarith
          exact Nat.mul_le_mul h1 hN1_sq
  have hs2_inp_prod : (s₂ + 1) * (m + r + (encNat par.2.1.1).length + (encNat n).length +
      (encNat V).length + (encNat V).length + 4 +
      (listMax (fun g => (encGate g).length) dGates + 1) ^ e) ≤ 24 * M2 * (N + 1) ^ 2 := by
    have hinner : m + r + (encNat par.2.1.1).length + (encNat n).length +
        (encNat V).length + (encNat V).length + 4 +
        (listMax (fun g => (encGate g).length) dGates + 1) ^ e ≤ 12 * A * (N + 1) := by
      have hn_le_N : n ≤ N := Nat.le_add_right _ _
      have h1 : N + 1 ≤ A * (N + 1) := Nat.le_mul_of_pos_left _ hA1
      linarith
    calc _ ≤ (2 * (c₂ + 2) * 2 ^ (2 * k) * (N + 1)) * (12 * A * (N + 1)) :=
          Nat.mul_le_mul hs2_plus1_le hinner
      _ = 24 * ((c₂ + 2) * 2 ^ (2 * k) * A) * (N + 1) ^ 2 := by ring
      _ ≤ 24 * M2 * (N + 1) ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 24 hM2_lin)
  have hQ_le : (dGates.length + 1) *
      (m + r + (encNat par.2.1.1).length + (encNat n).length +
        (encNat V).length + (encNat V).length + 4 + dGates.length +
        (listMax (fun g => (encGate g).length) dGates + 1) ^ e +
        (encList encGate dGates).length) +
      ((encNat dOut).length + 1) ^ e ≤ Kq * (N + 1) ^ 2 := by
    set X := m + r + (encNat par.2.1.1).length + (encNat n).length +
      (encNat V).length + (encNat V).length + 4 +
      (listMax (fun g => (encGate g).length) dGates + 1) ^ e
    have hrearr : m + r + (encNat par.2.1.1).length + (encNat n).length +
        (encNat V).length + (encNat V).length + 4 + dGates.length +
        (listMax (fun g => (encGate g).length) dGates + 1) ^ e +
        (encList encGate dGates).length =
        X + dGates.length + (encList encGate dGates).length := by simp only [X]; omega
    have hstep1 : (dGates.length + 1) *
        (X + dGates.length + (encList encGate dGates).length) ≤
        (s₂ + 1) * X + (s₂ + 1) * s₂ + (s₂ + 1) * (encList encGate dGates).length := by
      have hm1 := Nat.mul_le_mul (Nat.add_le_add_right hdg_len 1)
        (by omega : X + dGates.length + (encList encGate dGates).length ≤
          X + s₂ + (encList encGate dGates).length)
      simpa only [Nat.mul_add] using hm1
    have hdo : ((encNat dOut).length + 1) ^ e ≤ 2 * M2 * (N + 1) ^ 2 :=
      hdout_pow.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM2_ge_A) hN1_sq)
    have h64 : Kq * (N + 1) ^ 2 = 64 * (M2 * (N + 1) ^ 2) := by rw [hKq_eq]; ring
    have ha1 : 24 * M2 * (N + 1) ^ 2 = 24 * (M2 * (N + 1) ^ 2) := Nat.mul_assoc 24 M2 _
    have ha2 : 4 * M2 * (N + 1) ^ 2 = 4 * (M2 * (N + 1) ^ 2) := Nat.mul_assoc 4 M2 _
    have ha3 : 8 * M2 * (N + 1) ^ 2 = 8 * (M2 * (N + 1) ^ 2) := Nat.mul_assoc 8 M2 _
    have ha4 : 2 * M2 * (N + 1) ^ 2 = 2 * (M2 * (N + 1) ^ 2) := Nat.mul_assoc 2 M2 _
    rw [hrearr, h64]
    omega
  have hparLen_le : (encQueryPar par).length ≤ Kq * (N + 1) ^ 2 := by
    have heq : (encQueryPar par).length =
        2 * (2 * m + 1 + r) + 1 +
        (2 * (2 * (encNat par.2.1.1).length + 1 + (encNat n).length) + 1 +
        (2 * (encList encGate dGates).length + 1 + (encNat dOut).length)) :=
      length_encQueryPar par
    have hdg_le2 : (encList encGate dGates).length ≤ 8 * M2 * (N + 1) ^ 2 :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos s₂)).trans hs2_enc_prod
    have hM2_N1 : N + 1 ≤ M2 * (N + 1) ^ 2 :=
      (Nat.le_mul_of_pos_left (N + 1) (le_trans hA1 hM2_ge_A)).trans
        (Nat.mul_le_mul_left M2 hN1_sq)
    have hW_M2 : W ≤ 2 * M2 * (N + 1) ^ 2 :=
      (by omega : W ≤ 8 * W + 33).trans
        (hW_lin.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hM2_ge_A) hN1_sq))
    have hn_le_N : n ≤ N := Nat.le_add_right _ _
    have h64 : Kq * (N + 1) ^ 2 = 64 * (M2 * (N + 1) ^ 2) := by rw [hKq_eq]; ring
    have ha8 : 8 * M2 * (N + 1) ^ 2 = 8 * (M2 * (N + 1) ^ 2) := Nat.mul_assoc 8 M2 _
    have ha2 : 2 * M2 * (N + 1) ^ 2 = 2 * (M2 * (N + 1) ^ 2) := Nat.mul_assoc 2 M2 _
    rw [h64]; omega
  have hdecG_prod : (s₂ + 1) * (N + s₂ + W + 1) ≤ Kq * (N + 1) ^ 2 := by
    have h1 : (s₂ + 1) * (N + W + 1) ≤ 8 * M2 * (N + 1) ^ 2 := by
      have hNW : N + W + 1 ≤ 4 * A * (N + 1) := by
        have hA_N : N + 1 ≤ A * (N + 1) := Nat.le_mul_of_pos_left _ hA1
        linarith
      calc (s₂ + 1) * (N + W + 1)
          ≤ (2 * (c₂ + 2) * 2 ^ (2 * k) * (N + 1)) * (4 * A * (N + 1)) :=
            Nat.mul_le_mul hs2_plus1_le hNW
        _ = 8 * ((c₂ + 2) * 2 ^ (2 * k) * A) * (N + 1) ^ 2 := by ring
        _ ≤ 8 * M2 * (N + 1) ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 hM2_lin)
    have hsplit : (s₂ + 1) * (N + s₂ + W + 1) = (s₂ + 1) * (N + W + 1) + (s₂ + 1) * s₂ := by ring
    have h64 : Kq * (N + 1) ^ 2 = 64 * (M2 * (N + 1) ^ 2) := by rw [hKq_eq]; ring
    have ha8 : 8 * M2 * (N + 1) ^ 2 = 8 * (M2 * (N + 1) ^ 2) := Nat.mul_assoc 8 M2 _
    have ha4 : 4 * M2 * (N + 1) ^ 2 = 4 * (M2 * (N + 1) ^ 2) := Nat.mul_assoc 4 M2 _
    rw [hsplit, h64]; omega
  exact ⟨hQ_le, hparLen_le, hW_pow, hV_pow, hs2_le, hdecG_prod⟩

private theorem outerStep_pair_sq (a b : ℕ) :
    (2 * a + 1 + b + 1) ^ 2 ≤ 8 * (a + 1) ^ 2 + 8 * (b + 1) ^ 2 := by
  have h1 : (2 * a + 1 + b + 1) ^ 2 = 4 * a ^ 2 + 4 * a * b + b ^ 2 + 8 * a + 4 * b + 4 := by ring
  have h2 : 8 * (a + 1) ^ 2 + 8 * (b + 1) ^ 2 =
      8 * a ^ 2 + 8 * b ^ 2 + 16 * a + 16 * b + 16 := by ring
  have hab : 2 * a * b ≤ a ^ 2 + b ^ 2 := by zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h4ab : 4 * a * b = 2 * (2 * a * b) := by ring
  omega

theorem reconstructEval_outerStep {eg : ℕ}
    (hgate : ComputableInO (fun p : (QueryPar × ℕ) × ℕ => reconstructGate p.1.1 p.1.2 p.2)
      (encPair (encPair encQueryPar encNat) encNat) encGate
      (fun p => (p.1.2 + 1) *
        (outerGateQ eg p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
          (encNat p.2).length + 1))
      (fun p => outerGateQ eg p.1.1 p.1.2 p.2 + p.1.2 + (encQueryPar p.1.1).length +
        (encNat p.2).length + 1)) :
    ComputableInO
      (fun q : ((QueryPar × ℕ) × (ℕ × List (Op × List ℕ))) × Bool =>
        outerRecStep q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encQueryPar encNat) (encPair encNat (encList encGate))) encBool)
      (encPair encNat (encList encGate))
      (fun q =>
        let par := q.1.1.1; let V := q.1.1.2; let j := q.1.2.1; let v := par.2.1.2 + j
        (V + 1) * (outerGateQ eg par V v + V + (encQueryPar par).length + (encNat v).length + 1) +
          (encList encGate q.1.2.2).length + ((encNat j).length + 1) ^ 2 +
          ((encNat par.2.1.2).length + 1) ^ 2 + 1)
      (fun q =>
        let par := q.1.1.1; let V := q.1.1.2; let j := q.1.2.1; let v := par.2.1.2 + j
        outerGateQ eg par V v + V + (encQueryPar par).length + (encNat v).length +
          (encList encGate q.1.2.2).length + ((encNat j).length + 1) ^ 2 +
          ((encNat par.2.1.2).length + 1) ^ 2 + 1) := by
  let encOuterP := encPair encQueryPar encNat
  let encOuterB := encPair encNat (encList encGate)
  have hq1 := ComputableInO.fst (encPair encOuterP encOuterB) encBool
  have hp := (ComputableInO.fst encOuterP encOuterB).comp_linear hq1
  have hst := (ComputableInO.snd encOuterP encOuterB).comp_linear hq1
  have hpar' := (ComputableInO.fst encQueryPar encNat).comp_linear hp
  have hn' := (ComputableInO.snd encNat encNat).comp_linear
    ((ComputableInO.fst (encPair encNat encNat) _).comp_linear
      ((ComputableInO.snd (encPair encUnary encUnary) _).comp_linear hpar'))
  have hj := (ComputableInO.fst encNat (encList encGate)).comp_linear hst
  have hgs := (ComputableInO.snd encNat (encList encGate)).comp_linear hst
  have hj1 := ComputableInO.natSucc.comp' hj
  have hv := ComputableInO.natAdd.comp' (hn'.prod hj)
  have hg := hgate.comp' (hp.prod hv)
  have hgs' := ComputableInO.listAppend' hgs (computableInO_singleGate.comp_linear hg)
  refine ((hj1.prod hgs').of_enc_eq fun _ => rfl).mono 64 (fun q => ?_) (fun q => ?_)
  all_goals
  · dsimp only [Function.comp_apply]
    set par := q.1.1.1; set V := q.1.1.2; set j := q.1.2.1; set v := par.2.1.2 + j
    have hv_len : (encNat v).length ≤ (encNat par.2.1.2).length + (encNat j).length + 1 := by
      simp only [encNat_apply, Nat.size_eq_bits_len, v]
      exact (Nat.size_add_le _ _).trans (by omega)
    have hsucc : (encNat (j + 1)).length ≤ (encNat j).length + 1 := by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      rw [Nat.size_le]
      have := Nat.lt_size_self j; have := Nat.one_le_two_pow (n := j.size); rw [pow_succ]; omega
    have hVlen : (encNat V).length ≤ V := by
      rw [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
    have hglen := length_encGate_reconstructGate_le par V v
    have hlin_j : (encNat j).length + 1 ≤ ((encNat j).length + 1) ^ 2 :=
      Nat.le_self_pow (by decide) _
    have hlin_n : (encNat par.2.1.2).length + 1 ≤ ((encNat par.2.1.2).length + 1) ^ 2 :=
      Nat.le_self_pow (by decide) _
    have hle_mul : outerGateQ eg par V v + V + (encQueryPar par).length + (encNat v).length + 1 ≤
        (V + 1) * (outerGateQ eg par V v + V + (encQueryPar par).length + (encNat v).length + 1) :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos V)
    have hlen_in1 : (encPair (encPair encOuterP encOuterB) encBool q).length =
        2 * (encPair encOuterP encOuterB q.1).length + 1 + 1 := by
      simpa only [encBool_apply, List.length_singleton] using
        length_encPair (enc₁ := encPair encOuterP encOuterB) (enc₂ := encBool) q
    have hlen_in2 : (encPair encOuterP encOuterB q.1).length =
        2 * (encOuterP q.1.1).length + 1 + (encOuterB q.1.2).length := length_encPair q.1
    have hlen_p : (encOuterP q.1.1).length = 2 * (encQueryPar par).length + 1 + (encNat V).length :=
      length_encPair q.1.1
    have hlen_b : (encOuterB q.1.2).length =
        2 * (encNat j).length + 1 + (encList encGate q.1.2.2).length := length_encPair q.1.2
    have hlen_pv : (encPair encOuterP encNat (q.1.1, v)).length =
        2 * (encOuterP q.1.1).length + 1 + (encNat v).length := length_encPair _
    have hlen_nj : (encPair encNat encNat (par.2.1.2, j)).length =
        2 * (encNat par.2.1.2).length + 1 + (encNat j).length := length_encPair _
    have hlen_j1 : (encList encGate [reconstructGate par V v]).length =
        2 * (encGate (reconstructGate par V v)).length + 1 := by
      rw [encList_cons, encList_nil, List.append_nil, length_frame]
    have hlen_sq : (((encPair encNat encNat) (par.2.1.2, j)).length + 1) ^ 2 ≤
        8 * ((encNat par.2.1.2).length + 1) ^ 2 + 8 * ((encNat j).length + 1) ^ 2 := by
      rw [hlen_nj]; exact outerStep_pair_sq _ _
    simp only [hlen_in1, hlen_in2, hlen_p, hlen_b]
    omega

theorem reconstructEval_stageC {c₁ c₂ k e e7 A Kq Ksetup : ℕ}
    (hc₁ : 1 ≤ c₁) (hk : 1 ≤ k) (he7_le : e7 ≤ e)
    (hg7 : ComputableInO
      (fun p : (QueryPar × ℕ) × ℕ => reconstructGate2 p.1.1 p.1.2 p.2 7)
      (encPair (encPair encQueryPar encNat) encNat) (encPair encNat encNat)
      (fun p =>
        let par := p.1.1; let V := p.1.2; let v := p.2
        let gMax := listMax (fun g => (encGate g).length) par.2.2.1
        let inpB := par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
          (encNat V).length + (encNat v).length + 4
        let Q := (par.2.2.1.length + 1) *
          (inpB + par.2.2.1.length + (gMax + 1) ^ e7 + (encList encGate par.2.2.1).length) +
          ((encNat par.2.2.2).length + 1) ^ e7
        (V + 1) * (Q + V + (encQueryPar par).length + (encNat v).length + 1))
      (fun p =>
        let par := p.1.1; let V := p.1.2; let v := p.2
        let gMax := listMax (fun g => (encGate g).length) par.2.2.1
        let inpB := par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
          (encNat V).length + (encNat v).length + 4
        let Q := (par.2.2.1.length + 1) *
          (inpB + par.2.2.1.length + (gMax + 1) ^ e7 + (encList encGate par.2.2.1).length) +
          ((encNat par.2.2.2).length + 1) ^ e7
        Q + V + (encQueryPar par).length + (encNat v).length + 1))
    (hpar : ComputableInO (parOfRec c₂ k) (encPair encBits encBits) encQueryPar
      (fun p => Ksetup * (p.1.length + p.2.length + 1) ^ 3)
      (fun p => Ksetup * (p.1.length + p.2.length + 1) ^ 3))
    (hVU : ComputableInO (fun p : List Bool × List Bool => p.1.length + c₁ * p.1.length ^ k)
      (encPair encBits encBits) encNat
      (fun p => (c₁ + 2 * A + 3) * (p.1.length + p.2.length + 1) ^ k)
      (fun p => (c₁ + 2 * A + 3) * (p.1.length + p.2.length + 1) ^ k))
    (hQ_all : ∀ p : List Bool × List Bool,
      let par := parOfRec c₂ k p; let V := p.1.length + c₁ * p.1.length ^ k
      let N := p.1.length + p.2.length
      (par.2.2.1.length + 1) *
        (par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
          (encNat V).length + (encNat V).length + 4 + par.2.2.1.length +
          (listMax (fun g => (encGate g).length) par.2.2.1 + 1) ^ e +
          (encList encGate par.2.2.1).length) +
        ((encNat par.2.2.2).length + 1) ^ e ≤ Kq * (N + 1) ^ 2)
    (hparLen_all : ∀ p : List Bool × List Bool,
      (encQueryPar (parOfRec c₂ k p)).length ≤ Kq * (p.1.length + p.2.length + 1) ^ 2)
    (hV_lin_all : ∀ p : List Bool × List Bool,
      8 * (encNat (p.1.length + c₁ * p.1.length ^ k)).length + 33 ≤
        2 * A * (p.1.length + p.2.length + 1)) :
    let Kout : ℕ := (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) + Ksetup + c₁ + 2 * A + 16
    ComputableInO
      (fun p : List Bool × List Bool =>
        reconstructOut (parOfRec c₂ k p) (p.1.length + c₁ * p.1.length ^ k))
      (encPair encBits encBits) encNat
      (fun p => Kout * (p.1.length + p.2.length + 1) ^ (2 * k + 1))
      (fun p => Kout * (p.1.length + p.2.length + 1) ^ (2 * k + 1)) := by
  intro Kout
  have hraw := (ComputableInO.snd encNat encNat).comp_linear
    (hg7.comp' ((hpar.prod hVU).prod (.const 0)))
  refine (hraw.of_enc_eq fun _ => rfl).mono 16 (fun p => ?_) (fun p => ?_)
  all_goals
  · dsimp only [Function.comp_apply]
    set n := p.1.length; set N := p.1.length + p.2.length; set V := n + c₁ * n ^ k
    set par := parOfRec c₂ k p
    have hQ_le := hQ_all p; have hparLen := hparLen_all p; have hV_lin := hV_lin_all p
    change (par.2.2.1.length + 1) *
        (par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
          (encNat V).length + (encNat V).length + 4 + par.2.2.1.length +
          (listMax (fun g => (encGate g).length) par.2.2.1 + 1) ^ e +
          (encList encGate par.2.2.1).length) +
        ((encNat par.2.2.2).length + 1) ^ e ≤ Kq * (N + 1) ^ 2 at hQ_le
    change (encQueryPar par).length ≤ Kq * (N + 1) ^ 2 at hparLen
    have hN1 := Nat.succ_pos N
    have hlen0 : (encNat 0).length = 0 := by decide
    have hQ7 : (par.2.2.1.length + 1) *
        (par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
          (encNat V).length + (encNat 0).length + 4 + par.2.2.1.length +
          (listMax (fun g => (encGate g).length) par.2.2.1 + 1) ^ e7 +
          (encList encGate par.2.2.1).length) +
        ((encNat par.2.2.2).length + 1) ^ e7 ≤ Kq * (N + 1) ^ 2 := by
      refine le_trans ?_ hQ_le
      apply Nat.add_le_add
      · apply Nat.mul_le_mul_left
        have := Nat.pow_le_pow_right
          (n := listMax (fun g => (encGate g).length) par.2.2.1 + 1) (Nat.succ_pos _) he7_le
        rw [hlen0]
        omega
      · exact Nat.pow_le_pow_right (Nat.succ_pos _) he7_le
    have hV_bnd : V + 1 ≤ (c₁ + 2) * (N + 1) ^ k := by
      have hn1 : n + 1 ≤ (N + 1) ^ k :=
        (by omega : n + 1 ≤ N + 1).trans (Nat.le_self_pow (by omega) _)
      have hcnk : c₁ * n ^ k ≤ c₁ * (N + 1) ^ k :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) k)
      have hexp : (c₁ + 2) * (N + 1) ^ k = c₁ * (N + 1) ^ k + 2 * (N + 1) ^ k := by ring
      omega
    have hpow2_k1 : (N + 1) ^ 2 ≤ (N + 1) ^ (k + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have hpowk_k1 : (N + 1) ^ k ≤ (N + 1) ^ (k + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have hpow1_k1 : N + 1 ≤ (N + 1) ^ (k + 1) := Nat.le_self_pow (by omega) (N + 1)
    have hpow_k1_2k1 : (N + 1) ^ (k + 1) ≤ (N + 1) ^ (2 * k + 1) :=
      Nat.pow_le_pow_right hN1 (by omega)
    have hpow3_2k1 : (N + 1) ^ 3 ≤ (N + 1) ^ (2 * k + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have h1_2k1 : 1 ≤ (N + 1) ^ (2 * k + 1) := Nat.one_le_pow _ _ hN1
    have hinner : (par.2.2.1.length + 1) *
        (par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
          (encNat V).length + (encNat 0).length + 4 + par.2.2.1.length +
          (listMax (fun g => (encGate g).length) par.2.2.1 + 1) ^ e7 +
          (encList encGate par.2.2.1).length) +
        ((encNat par.2.2.2).length + 1) ^ e7 + V + (encQueryPar par).length +
        (encNat 0).length + 1 ≤ (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (k + 1) := by
      have := Nat.mul_le_mul_left Kq hpow2_k1
      have := Nat.mul_le_mul_left (c₁ + 2) hpowk_k1
      have := Nat.one_le_pow (k + 1) _ hN1
      have : (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (k + 1) =
          Kq * (N + 1) ^ (k + 1) + Kq * (N + 1) ^ (k + 1) +
          (c₁ + 2) * (N + 1) ^ (k + 1) + 2 * A * (N + 1) ^ (k + 1) + 2 * (N + 1) ^ (k + 1) := by
        ring
      omega
    have hprod : (V + 1) * ((par.2.2.1.length + 1) *
        (par.1.1 + par.1.2 + (encNat par.2.1.1).length + (encNat par.2.1.2).length +
          (encNat V).length + (encNat 0).length + 4 + par.2.2.1.length +
          (listMax (fun g => (encGate g).length) par.2.2.1 + 1) ^ e7 +
          (encList encGate par.2.2.1).length) +
        ((encNat par.2.2.2).length + 1) ^ e7 + V + (encQueryPar par).length +
        (encNat 0).length + 1) ≤ (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (2 * k + 1) := by
      calc _ ≤ ((c₁ + 2) * (N + 1) ^ k) * ((2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (k + 1)) :=
            Nat.mul_le_mul hV_bnd hinner
        _ = (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * ((N + 1) ^ k * (N + 1) ^ (k + 1)) := by ring
        _ = (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (2 * k + 1) := by
            rw [← pow_add, show k + (k + 1) = 2 * k + 1 by ring]
    have hsetup1 := Nat.mul_le_mul_left Ksetup hpow3_2k1
    have hsetup2 := Nat.mul_le_mul_left (c₁ + 2 * A + 3) (hpowk_k1.trans hpow_k1_2k1)
    have hout_len : (encNat (reconstructGate2 par V 0 7).2).length ≤ (encNat V).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le_size (reconstructGate2_inv par 0 7 V).2.1
    have hV1_len : (encNat (reconstructGate2 par V 0 7).1).length ≤ (encNat V).length := by
      rw [(reconstructGate2_inv par 0 7 V).1]
    have hV_len_2k1 : (encNat V).length ≤ 2 * A * (N + 1) ^ (2 * k + 1) :=
      (by omega : (encNat V).length ≤ 8 * (encNat V).length + 33).trans
        (hV_lin.trans (Nat.mul_le_mul_left (2 * A) (hpow1_k1.trans hpow_k1_2k1)))
    have hpar_2k1 : (encQueryPar par).length ≤ Kq * (N + 1) ^ (2 * k + 1) :=
      hparLen.trans (Nat.mul_le_mul_left Kq (hpow2_k1.trans hpow_k1_2k1))
    have hK_mul : Kout * (N + 1) ^ (2 * k + 1) =
        (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (2 * k + 1) +
        Ksetup * (N + 1) ^ (2 * k + 1) + (c₁ + 2 * A + 3) * (N + 1) ^ (2 * k + 1) +
        13 * (N + 1) ^ (2 * k + 1) := by simp only [Kout]; ring
    have hinner_2k1 : (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (k + 1) ≤
        (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (2 * k + 1) :=
      Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by omega)) hpow_k1_2k1
    have h2A_le_inner : 2 * A * (N + 1) ^ (2 * k + 1) ≤
        (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (2 * k + 1) :=
      Nat.mul_le_mul_right _ (by
        have := Nat.le_mul_of_pos_left (2 * Kq + c₁ + 2 * A + 4) (by omega : 1 ≤ c₁ + 2); omega)
    have hKq_le_inner : Kq * (N + 1) ^ (2 * k + 1) ≤
        (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) * (N + 1) ^ (2 * k + 1) :=
      Nat.mul_le_mul_right _ (by
        have := Nat.le_mul_of_pos_left (2 * Kq + c₁ + 2 * A + 4) (by omega : 1 ≤ c₁ + 2); omega)
    have hlen_in : (encPair encBits encBits p).length = 2 * n + 1 + p.2.length := length_encPair p
    have hlen_pV : (encPair encQueryPar encNat (par, V)).length =
        2 * (encQueryPar par).length + 1 + (encNat V).length := length_encPair _
    have hlen_pV0 : (encPair (encPair encQueryPar encNat) encNat ((par, V), 0)).length =
        2 * (encPair encQueryPar encNat (par, V)).length + 1 + (encNat 0).length := length_encPair _
    have hlen_r : (encPair encNat encNat (reconstructGate2 par V 0 7)).length =
        2 * (encNat (reconstructGate2 par V 0 7).1).length + 1 +
          (encNat (reconstructGate2 par V 0 7).2).length := length_encPair _
    have hn_le_2k1 : n + p.2.length ≤ (N + 1) ^ (2 * k + 1) :=
      (by omega : n + p.2.length ≤ N + 1).trans (hpow1_k1.trans hpow_k1_2k1)
    simp only [hlen_in, hlen0] at hprod hinner ⊢
    omega

theorem reconstructEval_stageB {c₁ c₂ k eLog A Kq Ksetup Kstep KB : ℕ}
    (hc₁ : 1 ≤ c₁) (hk : 1 ≤ k) (_hA1 : 1 ≤ A) (heLog : 1 ≤ eLog)
    (hKstep : Kstep = (c₁ + 2) * (2 * Kq + c₁ + 2 * A + 4) + 2 * c₁ * A + 4 * A + 8)
    (hfold : ComputableInO
      (fun p : List Bool × List Bool =>
        (List.replicate (c₁ * p.1.length ^ k) true).foldl
          (outerRecStep (parOfRec c₂ k p, p.1.length + c₁ * p.1.length ^ k)) (0, []))
      (encPair encBits encBits) (encPair encNat (encList encGate))
      (fun p =>
        Ksetup * (p.1.length + p.2.length + 1) ^ 3 +
        (2 * A + 2) * (p.1.length + p.2.length + 1) +
        (c₁ + 2 * A + 2) * (p.1.length + p.2.length + 1) ^ k +
        (encPair encBits encBits p).length +
        ((List.replicate (c₁ * p.1.length ^ k) true).length + 1) *
          (Kstep * (p.1.length + p.2.length + 1) ^ (2 * k + 1) +
            KB * (p.1.length + p.2.length + 1) ^ (k + 1) +
            (encPair encQueryPar encNat
              (parOfRec c₂ k p, p.1.length + c₁ * p.1.length ^ k)).length +
            (encBits (List.replicate (c₁ * p.1.length ^ k) true)).length))
      (fun p =>
        Ksetup * (p.1.length + p.2.length + 1) ^ 3 +
        (2 * A + 2) * (p.1.length + p.2.length + 1) +
        (c₁ + 2 * A + 2) * (p.1.length + p.2.length + 1) ^ k +
        (encPair encBits encBits p).length +
        Kstep * (p.1.length + p.2.length + 1) ^ (2 * k + 1) +
        KB * (p.1.length + p.2.length + 1) ^ (k + 1) +
        (encPair encQueryPar encNat
          (parOfRec c₂ k p, p.1.length + c₁ * p.1.length ^ k)).length +
        (encBits (List.replicate (c₁ * p.1.length ^ k) true)).length))
    (hparLen_all : ∀ p : List Bool × List Bool,
      (encQueryPar (parOfRec c₂ k p)).length ≤ Kq * (p.1.length + p.2.length + 1) ^ 2)
    (hV_pow_all : ∀ p : List Bool × List Bool,
      (8 * (encNat (p.1.length + c₁ * p.1.length ^ k)).length + 33) ^ eLog ≤
        2 * A * (p.1.length + p.2.length + 1))
    (hgs_all : ∀ p : List Bool × List Bool,
      (encList encGate (reconstructGates (parOfRec c₂ k p)
        (c₁ * p.1.length ^ k) (p.1.length + c₁ * p.1.length ^ k))).length ≤
        2 * c₁ * A * (p.1.length + p.2.length + 1) ^ (k + 1)) :
    let Kouter := (c₁ + 2) * (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) + Ksetup + 4 * A + 16
    ComputableInO
      (fun p : List Bool × List Bool =>
        reconstructGates (parOfRec c₂ k p) (c₁ * p.1.length ^ k) (p.1.length + c₁ * p.1.length ^ k))
      (encPair encBits encBits) (encList encGate)
      (fun p => Kouter * (p.1.length + p.2.length + 1) ^ (3 * k + 1))
      (fun p => Kouter * (p.1.length + p.2.length + 1) ^ (3 * k + 1)) := by
  intro Kouter
  have hsnd := ((ComputableInO.snd encNat (encList encGate)).comp_linear hfold).of_enc_eq
    (g := fun p : List Bool × List Bool =>
      reconstructGates (parOfRec c₂ k p) (c₁ * p.1.length ^ k) (p.1.length + c₁ * p.1.length ^ k))
    fun p => by
      dsimp only [Function.comp_apply]
      rw [outerRecStep_foldl_inv, ← reconstructGates_eq_map]
  refine hsnd.mono 16 (fun p => ?_) (fun p => ?_)
  all_goals
  · set n := p.1.length; set N := p.1.length + p.2.length; set V := n + c₁ * n ^ k
    have hparLen' : (encQueryPar (parOfRec c₂ k p)).length ≤ Kq * (N + 1) ^ 2 := hparLen_all p
    have hN1 := Nat.succ_pos N
    have hV_lin : 8 * (encNat V).length + 33 ≤ 2 * A * (N + 1) :=
      (Nat.le_self_pow (by omega) _).trans (hV_pow_all p)
    have hpow2 : (N + 1) ^ 2 ≤ (N + 1) ^ (2 * k + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have hpow3 : (N + 1) ^ 3 ≤ (N + 1) ^ (3 * k + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have hpowk : (N + 1) ^ k ≤ (N + 1) ^ (2 * k + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have hpowk1 : (N + 1) ^ (k + 1) ≤ (N + 1) ^ (2 * k + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have hpow1 : N + 1 ≤ (N + 1) ^ (2 * k + 1) := Nat.le_self_pow (by omega) (N + 1)
    have hpow_2k1_3k1 : (N + 1) ^ (2 * k + 1) ≤ (N + 1) ^ (3 * k + 1) :=
      Nat.pow_le_pow_right hN1 (by omega)
    have h1_3k1 : 1 ≤ (N + 1) ^ (3 * k + 1) := Nat.one_le_pow _ _ hN1
    have h1_2k1 : 1 ≤ (N + 1) ^ (2 * k + 1) := Nat.one_le_pow _ _ hN1
    have hs1_1 : c₁ * n ^ k + 1 ≤ (c₁ + 2) * (N + 1) ^ k := by
      have h1 : 1 ≤ (N + 1) ^ k := Nat.one_le_pow _ _ hN1
      have hcnk : c₁ * n ^ k ≤ c₁ * (N + 1) ^ k :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) k)
      have hexp : (c₁ + 2) * (N + 1) ^ k = c₁ * (N + 1) ^ k + 2 * (N + 1) ^ k := by ring
      omega
    have hfactor : Kstep * (N + 1) ^ (2 * k + 1) + KB * (N + 1) ^ (k + 1) +
        (2 * (encQueryPar (parOfRec c₂ k p)).length + 1 + (encNat V).length) + c₁ * n ^ k ≤
        (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) * (N + 1) ^ (2 * k + 1) := by
      have h1 : KB * (N + 1) ^ (k + 1) ≤ KB * (N + 1) ^ (2 * k + 1) :=
        Nat.mul_le_mul_left KB hpowk1
      have h2 : 2 * (encQueryPar (parOfRec c₂ k p)).length ≤ 2 * Kq * (N + 1) ^ (2 * k + 1) :=
        (Nat.mul_le_mul_left 2 hparLen').trans (by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left (2 * Kq) hpow2)
      have h3 : (encNat V).length ≤ 2 * A * (N + 1) ^ (2 * k + 1) :=
        (by omega : (encNat V).length ≤ 8 * (encNat V).length + 33).trans
          (hV_lin.trans (Nat.mul_le_mul_left (2 * A) hpow1))
      have h4 : c₁ * n ^ k ≤ c₁ * (N + 1) ^ (2 * k + 1) :=
        (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) k)).trans
          (Nat.mul_le_mul_left c₁ hpowk)
      have h4A : 4 * A * (N + 1) ^ (2 * k + 1) = 2 * (2 * A * (N + 1) ^ (2 * k + 1)) := by ring
      have hexp : (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) * (N + 1) ^ (2 * k + 1) =
          Kstep * (N + 1) ^ (2 * k + 1) + KB * (N + 1) ^ (2 * k + 1) +
          2 * Kq * (N + 1) ^ (2 * k + 1) + 4 * A * (N + 1) ^ (2 * k + 1) +
          c₁ * (N + 1) ^ (2 * k + 1) + 8 * (N + 1) ^ (2 * k + 1) := by ring
      omega
    have hprod : (c₁ * n ^ k + 1) *
        (Kstep * (N + 1) ^ (2 * k + 1) + KB * (N + 1) ^ (k + 1) +
          (2 * (encQueryPar (parOfRec c₂ k p)).length + 1 + (encNat V).length) + c₁ * n ^ k) ≤
        (c₁ + 2) * (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) * (N + 1) ^ (3 * k + 1) := by
      calc _ ≤ ((c₁ + 2) * (N + 1) ^ k) *
            ((Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) * (N + 1) ^ (2 * k + 1)) :=
          Nat.mul_le_mul hs1_1 hfactor
        _ = (c₁ + 2) * (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) *
            ((N + 1) ^ k * (N + 1) ^ (2 * k + 1)) := by ring
        _ = (c₁ + 2) * (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) * (N + 1) ^ (3 * k + 1) := by
            rw [← pow_add, show k + (2 * k + 1) = 3 * k + 1 by ring]
    have hsetup1 : Ksetup * (N + 1) ^ 3 ≤ Ksetup * (N + 1) ^ (3 * k + 1) :=
      Nat.mul_le_mul_left Ksetup hpow3
    have hsetup2 : (2 * A + 2) * (N + 1) ≤ (2 * A + 2) * (N + 1) ^ (3 * k + 1) :=
      Nat.mul_le_mul_left _ (hpow1.trans hpow_2k1_3k1)
    have hsetup3 : (c₁ + 2 * A + 2) * (N + 1) ^ k ≤ (c₁ + 2 * A + 2) * (N + 1) ^ (3 * k + 1) :=
      Nat.mul_le_mul_left _ (hpowk.trans hpow_2k1_3k1)
    have hgs_len : (encList encGate
        (reconstructGates (parOfRec c₂ k p) (c₁ * n ^ k) V)).length ≤
        2 * c₁ * A * (N + 1) ^ (3 * k + 1) :=
      (hgs_all p).trans (Nat.mul_le_mul_left _ (hpowk1.trans hpow_2k1_3k1))
    have hK_mul : Kouter * (N + 1) ^ (3 * k + 1) =
        (c₁ + 2) * (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) * (N + 1) ^ (3 * k + 1) +
        Ksetup * (N + 1) ^ (3 * k + 1) + 4 * A * (N + 1) ^ (3 * k + 1) +
        16 * (N + 1) ^ (3 * k + 1) := by simp only [Kouter]; ring
    have hstep_le : (c₁ + 2) * (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) ≥
        Kstep + KB + 2 * Kq + 4 * A + c₁ + 8 := Nat.le_mul_of_pos_left _ (by omega)
    have hKstep_ge : 2 * c₁ * A ≤ Kstep := by rw [hKstep]; omega
    have hprod_ge : (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) * (N + 1) ^ (3 * k + 1) ≤
        (c₁ + 2) * (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) * (N + 1) ^ (3 * k + 1) :=
      Nat.mul_le_mul_right _ hstep_le
    have hsp_rhs : (Kstep + KB + 2 * Kq + 4 * A + c₁ + 8) * (N + 1) ^ (3 * k + 1) =
        Kstep * (N + 1) ^ (3 * k + 1) + KB * (N + 1) ^ (3 * k + 1) +
        2 * Kq * (N + 1) ^ (3 * k + 1) + 4 * A * (N + 1) ^ (3 * k + 1) +
        c₁ * (N + 1) ^ (3 * k + 1) + 8 * (N + 1) ^ (3 * k + 1) := by ring
    have := Nat.mul_le_mul_right ((N + 1) ^ (3 * k + 1)) hKstep_ge
    have := Nat.mul_le_mul_left Kstep hpow_2k1_3k1
    have := Nat.mul_le_mul_left KB (hpowk1.trans hpow_2k1_3k1)
    have := hparLen'.trans (Nat.mul_le_mul_left Kq (hpow2.trans hpow_2k1_3k1))
    have := (by omega : (encNat V).length ≤ 8 * (encNat V).length + 33).trans
      (hV_lin.trans (Nat.mul_le_mul_left (2 * A) (hpow1.trans hpow_2k1_3k1)))
    have := (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega : n ≤ N + 1) k)).trans
      (Nat.mul_le_mul_left c₁ (hpowk.trans hpow_2k1_3k1))
    have : 2 * A * (N + 1) ^ (3 * k + 1) + 2 * (N + 1) ^ (3 * k + 1) =
        (2 * A + 2) * (N + 1) ^ (3 * k + 1) := by ring
    have : c₁ * (N + 1) ^ (3 * k + 1) + 2 * A * (N + 1) ^ (3 * k + 1) +
        2 * (N + 1) ^ (3 * k + 1) = (c₁ + 2 * A + 2) * (N + 1) ^ (3 * k + 1) := by ring
    have hlen_in : (encPair encBits encBits p).length = 2 * n + 1 + p.2.length := length_encPair p
    have hlen_p : (encPair encQueryPar encNat (parOfRec c₂ k p, V)).length =
        2 * (encQueryPar (parOfRec c₂ k p)).length + 1 + (encNat V).length := length_encPair _
    have hlen_s1 : (encNat (c₁ * n ^ k)).length ≤ (encNat V).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size (by omega)
    have hlen_out : (encPair encNat (encList encGate) ((List.replicate (c₁ * n ^ k) true).foldl
        (outerRecStep (parOfRec c₂ k p, V)) (0, []))).length =
        2 * (encNat (c₁ * n ^ k)).length + 1 +
          (encList encGate (reconstructGates (parOfRec c₂ k p) (c₁ * n ^ k) V)).length := by
      rw [outerRecStep_foldl_inv, ← reconstructGates_eq_map]
      exact length_encPair _
    have hn_le_3k1 : n + p.2.length ≤ (N + 1) ^ (3 * k + 1) :=
      (by omega : n + p.2.length ≤ N + 1).trans (hpow1.trans hpow_2k1_3k1)
    have h2Kq_3k1 : 2 * Kq * (N + 1) ^ (3 * k + 1) = 2 * (Kq * (N + 1) ^ (3 * k + 1)) := by ring
    have h4A_3k1 : 4 * A * (N + 1) ^ (3 * k + 1) = 2 * (2 * A * (N + 1) ^ (3 * k + 1)) := by ring
    simp only [hlen_in, hlen_p, encBits_apply, List.length_replicate]
    omega

theorem reconstructEval_stageD {c₁ c₂ k ee eLog A Kouter Kout : ℕ}
    (_hc₁ : 1 ≤ c₁) (hk : 1 ≤ k) (hee : 1 ≤ ee) (hee_le : ee ≤ eLog) (_hA1 : 1 ≤ A)
    (heval : ComputableInO
      (fun p : (List Bool × List (Op × List ℕ)) × ℕ => Boolean.evalOutput p.1.1 p.1.2 p.2)
      (encPair (encPair encBits (encList encGate)) encNat) encBool
      (fun p => (p.1.2.length + 1) * (p.1.1.length + p.1.2.length +
        (listMax (fun g => (encGate g).length) p.1.2 + 1) ^ ee +
        (encList encGate p.1.2).length) + ((encNat p.2).length + 1) ^ ee)
      (fun p => p.1.1.length + p.1.2.length +
        (listMax (fun g => (encGate g).length) p.1.2 + 1) ^ ee +
        (encList encGate p.1.2).length + ((encNat p.2).length + 1) ^ ee))
    (hRecGates : ComputableInO
      (fun p : List Bool × List Bool =>
        reconstructGates (parOfRec c₂ k p) (c₁ * p.1.length ^ k) (p.1.length + c₁ * p.1.length ^ k))
      (encPair encBits encBits) (encList encGate)
      (fun p => Kouter * (p.1.length + p.2.length + 1) ^ (3 * k + 1))
      (fun p => Kouter * (p.1.length + p.2.length + 1) ^ (3 * k + 1)))
    (hRecOut : ComputableInO
      (fun p : List Bool × List Bool =>
        reconstructOut (parOfRec c₂ k p) (p.1.length + c₁ * p.1.length ^ k))
      (encPair encBits encBits) encNat
      (fun p => Kout * (p.1.length + p.2.length + 1) ^ (2 * k + 1))
      (fun p => Kout * (p.1.length + p.2.length + 1) ^ (2 * k + 1)))
    (hV_pow : ∀ p : List Bool × List Bool,
      (8 * (encNat (p.1.length + c₁ * p.1.length ^ k)).length + 33) ^ eLog ≤
        2 * A * (p.1.length + p.2.length + 1))
    (hgates_enc : ∀ p : List Bool × List Bool,
      (encList encGate (reconstructGates (parOfRec c₂ k p) (c₁ * p.1.length ^ k)
        (p.1.length + c₁ * p.1.length ^ k))).length ≤
        2 * c₁ * A * (p.1.length + p.2.length + 1) ^ (k + 1)) :
    ∃ C : ℕ,
      ComputableInO (fun p : List Bool × List Bool => reconstructEval c₁ c₂ k p.1 p.2)
        (encPair encBits encBits) encBool
        (fun p => C * (p.1.length + p.2.length + 1) ^ (3 * k + 2))
        (fun p => C * (p.1.length + p.2.length + 1) ^ (3 * k + 2)) := by
  have hx := ComputableInO.fst encBits encBits
  have hfinal_raw := heval.comp' ((hx.prod hRecGates).prod hRecOut)
  let Cfinal : ℕ := 64 * (Kouter + Kout + (c₁ + 2) * (c₁ + 2 * c₁ * A + 2 * A + 4) + 2 * A + 16)
  refine ⟨Cfinal, ?_⟩
  refine (hfinal_raw.of_enc_eq (g := fun p : List Bool × List Bool =>
    reconstructEval c₁ c₂ k p.1 p.2) fun _ => rfl).mono 64 (fun p => ?_) (fun p => ?_)
  all_goals
  · dsimp only [Function.comp_apply]
    set n := p.1.length; set N := p.1.length + p.2.length; set V := n + c₁ * n ^ k
    set gates := reconstructGates (parOfRec c₂ k p) (c₁ * n ^ k) V
    set out := reconstructOut (parOfRec c₂ k p) V
    have hV_pow_p := hV_pow p
    have hgates_enc_p := hgates_enc p
    change (encList encGate gates).length ≤ 2 * c₁ * A * (N + 1) ^ (k + 1) at hgates_enc_p
    have hN1 := Nat.succ_pos N
    have hgates_len : gates.length = c₁ * n ^ k := by
      simp only [gates, reconstructGates_eq_map, List.length_map, List.length_range]
    have hgMax_le : listMax (fun g => (encGate g).length) gates ≤ 4 * (encNat V).length + 16 := by
      refine listMax_le fun g hg => ?_
      simp only [gates, reconstructGates_eq_map, List.mem_map] at hg
      obtain ⟨j, _, rfl⟩ := hg
      exact length_encGate_reconstructGate_le (parOfRec c₂ k p) V (n + j)
    have hgMax_pow : (listMax (fun g => (encGate g).length) gates + 1) ^ ee ≤ 2 * A * (N + 1) :=
      (Nat.pow_le_pow_left (by omega : listMax (fun g => (encGate g).length) gates + 1 ≤
        8 * (encNat V).length + 33) ee).trans
        ((Nat.pow_le_pow_right (by omega) hee_le).trans hV_pow_p)
    have hout_le : out ≤ V := (reconstructGate2_inv (parOfRec c₂ k p) 0 7 V).2.1
    have hout_len : (encNat out).length ≤ (encNat V).length := by
      simp only [encNat_apply, Nat.size_eq_bits_len]; exact Nat.size_le_size hout_le
    have hout_pow : ((encNat out).length + 1) ^ ee ≤ 2 * A * (N + 1) :=
      (Nat.pow_le_pow_left (by omega : (encNat out).length + 1 ≤
        8 * (encNat V).length + 33) ee).trans
        ((Nat.pow_le_pow_right (by omega) hee_le).trans hV_pow_p)
    have hpow1_k1 : N + 1 ≤ (N + 1) ^ (k + 1) := Nat.le_self_pow (by omega) (N + 1)
    have hpowk_k1 : (N + 1) ^ k ≤ (N + 1) ^ (k + 1) := Nat.pow_le_pow_right hN1 (by omega)
    have hpow_2k1_3k2 : (N + 1) ^ (2 * k + 1) ≤ (N + 1) ^ (3 * k + 2) :=
      Nat.pow_le_pow_right hN1 (by omega)
    have hpow_3k1_3k2 : (N + 1) ^ (3 * k + 1) ≤ (N + 1) ^ (3 * k + 2) :=
      Nat.pow_le_pow_right hN1 (by omega)
    have hpow1_3k2 : N + 1 ≤ (N + 1) ^ (3 * k + 2) := Nat.le_self_pow (by omega) (N + 1)
    have h1_3k2 : 1 ≤ (N + 1) ^ (3 * k + 2) := Nat.one_le_pow _ _ hN1
    have hs1_1 : gates.length + 1 ≤ (c₁ + 2) * (N + 1) ^ k := by
      rw [hgates_len]
      have h1 : 1 ≤ (N + 1) ^ k := Nat.one_le_pow _ _ hN1
      have hcnk : c₁ * n ^ k ≤ c₁ * (N + 1) ^ k :=
        Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) k)
      have hexp : (c₁ + 2) * (N + 1) ^ k = c₁ * (N + 1) ^ k + 2 * (N + 1) ^ k := by ring
      omega
    have heval_in : n + gates.length + (listMax (fun g => (encGate g).length) gates + 1) ^ ee +
        (encList encGate gates).length ≤ (c₁ + 2 * c₁ * A + 2 * A + 4) * (N + 1) ^ (k + 1) := by
      rw [hgates_len]
      have h1 : c₁ * n ^ k ≤ c₁ * (N + 1) ^ (k + 1) :=
        (Nat.mul_le_mul_left c₁ (Nat.pow_le_pow_left (by omega) k)).trans
          (Nat.mul_le_mul_left c₁ hpowk_k1)
      have h2 : 2 * A * (N + 1) ≤ 2 * A * (N + 1) ^ (k + 1) := Nat.mul_le_mul_left _ hpow1_k1
      have hexp : (c₁ + 2 * c₁ * A + 2 * A + 4) * (N + 1) ^ (k + 1) =
          c₁ * (N + 1) ^ (k + 1) + 2 * c₁ * A * (N + 1) ^ (k + 1) +
          2 * A * (N + 1) ^ (k + 1) + 4 * (N + 1) ^ (k + 1) := by ring
      omega
    have heval_prod : (gates.length + 1) * (n + gates.length +
        (listMax (fun g => (encGate g).length) gates + 1) ^ ee +
        (encList encGate gates).length) ≤
        (c₁ + 2) * (c₁ + 2 * c₁ * A + 2 * A + 4) * (N + 1) ^ (3 * k + 2) := by
      calc _ ≤ ((c₁ + 2) * (N + 1) ^ k) *
            ((c₁ + 2 * c₁ * A + 2 * A + 4) * (N + 1) ^ (k + 1)) :=
          Nat.mul_le_mul hs1_1 heval_in
        _ = (c₁ + 2) * (c₁ + 2 * c₁ * A + 2 * A + 4) * ((N + 1) ^ k * (N + 1) ^ (k + 1)) := by ring
        _ = (c₁ + 2) * (c₁ + 2 * c₁ * A + 2 * A + 4) * (N + 1) ^ (2 * k + 1) := by
            rw [← pow_add, show k + (k + 1) = 2 * k + 1 by ring]
        _ ≤ _ := Nat.mul_le_mul_left _ hpow_2k1_3k2
    have hKouter_3k2 : Kouter * (N + 1) ^ (3 * k + 1) ≤ Kouter * (N + 1) ^ (3 * k + 2) :=
      Nat.mul_le_mul_left Kouter hpow_3k1_3k2
    have hKout_3k2 : Kout * (N + 1) ^ (2 * k + 1) ≤ Kout * (N + 1) ^ (3 * k + 2) :=
      Nat.mul_le_mul_left Kout hpow_2k1_3k2
    have hout_3k2 : ((encNat out).length + 1) ^ ee ≤ 2 * A * (N + 1) ^ (3 * k + 2) :=
      hout_pow.trans (Nat.mul_le_mul_left (2 * A) hpow1_3k2)
    have hC_exp : Cfinal * (N + 1) ^ (3 * k + 2) =
        64 * (Kouter * (N + 1) ^ (3 * k + 2) + Kout * (N + 1) ^ (3 * k + 2) +
          (c₁ + 2) * (c₁ + 2 * c₁ * A + 2 * A + 4) * (N + 1) ^ (3 * k + 2) +
          2 * A * (N + 1) ^ (3 * k + 2) + 16 * (N + 1) ^ (3 * k + 2)) := by
      simp only [Cfinal]; ring
    have hlen_in : (encPair encBits encBits p).length = 2 * n + 1 + p.2.length := length_encPair p
    have hlen_xg : (encPair encBits (encList encGate) (p.1, gates)).length =
        2 * n + 1 + (encList encGate gates).length := length_encPair _
    have hlen_xgo :
        (encPair (encPair encBits (encList encGate)) encNat ((p.1, gates), out)).length =
        2 * (encPair encBits (encList encGate) (p.1, gates)).length + 1 + (encNat out).length :=
      length_encPair _
    have hout_le_pow : (encNat out).length ≤ 2 * A * (N + 1) ^ (3 * k + 2) :=
      (by omega : (encNat out).length ≤ (encNat out).length + 1).trans
        ((Nat.le_self_pow (by omega : ee ≠ 0) _).trans hout_3k2)
    have hge_eval : n + gates.length +
        (listMax (fun g => (encGate g).length) gates + 1) ^ ee +
        (encList encGate gates).length ≤
        (c₁ + 2) * (c₁ + 2 * c₁ * A + 2 * A + 4) * (N + 1) ^ (3 * k + 2) :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos gates.length)).trans heval_prod
    have hgates_3k2 : (encList encGate gates).length ≤
        (c₁ + 2) * (c₁ + 2 * c₁ * A + 2 * A + 4) * (N + 1) ^ (3 * k + 2) :=
      (by omega : (encList encGate gates).length ≤ n + gates.length +
        (listMax (fun g => (encGate g).length) gates + 1) ^ ee +
        (encList encGate gates).length).trans hge_eval
    simp only [hlen_in]
    omega

end Papers.arxiv_2602_19934
