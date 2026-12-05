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

public import Papers.arxiv_2602_19934.UnprovabilityKOHelper
public import Papers.arxiv_2602_19934.WitnessingLINDProtocol
public import CslibFrontier.Computability.Complexity.Classes.Time.Verifier
public import CslibFrontier.Crypto.Primitives.PRG.NisanWigderson.MXCircuit
import CslibFrontier.Computability.Circuit.Boolean.ACC0.Simulation
import CslibFrontier.Computability.Circuit.Boolean.PolynomialTime
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Foundations for Pich--Santhanam Unprovability in `PV_1 + LLIND(sΣ^b_1)` (Section 5.2)

This module builds the foundations for Section 5.2 (`unprovability.tex:92-178`):

* `IsSubExpBound`: the sub-exponential running-time hypothesis `t(n) ≤ 2^{n^{1/q}}` for every
  `q ≥ 1` (`NSubExp = ⋂_{ε > 0} NTIME[2^{n^ε}]`), together with the Case-1 separation witness
  `nsubexp_vs_two_pow_little_o` showing that `2^{o(n)}` does not satisfy the scaling inequality
  `2^{n^{cε}} < 2^{n^δ}` at `unprovability.tex:131`.
* `deltaSizeBound`, `avgErrCount`, `isCoNondetCode`, `evalCoNondetCode`, and `PV_1` function
  symbols encoding co-nondeterministic circuits `D ∈ coNSIZE[2^{⌊n^{p/q}⌋}]` and average-case
  lower-bound sentences `lbSentence` and `lbSentenceOne` (`unprovability.tex:98-105`), plus
  `lbSentence_implies_one` and `nat_models_lbSentence_avg_bound`.
* `lemma_trace` (`Lemma \ref{lem:trace}`, `unprovability.tex:137-139`): exact finite-set tree
  walk and averaging lemma on Nisan--Wigderson designs.
* `IsSubstitutionBits` and `exists_nwCoNondetCircuit`: fixed-length, substitution-encoded
  De Morgan co-nondeterministic circuits `D_w(x) = ¬M(w | J_x(A))` built from
  `Cslib.Crypto.PRG.NisanWigderson.mxCircuit`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Cslib.Crypto.PRG.NisanWigderson
open Turing Turing.MultiTapeTM
open FirstOrder FirstOrder.Language

/-! ### Sub-Exponential Bounds (`NSubExp`) and `2^{o(n)}` Counterexample Witness -/

/-- Sub-exponential time bound `NSubExp = ⋂_{ε > 0} NTIME[2^{n^ε}]`: for every integer `q ≥ 1`,
`t n ≤ 2 ^ ⌊n^{1/q}⌋` for all sufficiently large `n`. -/
@[expose] def IsSubExpBound (t : ℕ → ℕ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → t n ≤ 2 ^ floorRoot q n

/-- The function `2^{⌊n / (|n| + 1)⌋}` grows as `2^{o(n)}` yet violates `NSubExp` scaling. -/
def superSubExpCounterex (n : ℕ) : ℕ :=
  2 ^ (n / (n.size + 1))

private theorem le_floorRoot_of_pow_le {q a n : ℕ} (hq : 1 ≤ q) (h : a ^ q ≤ n) :
    a ≤ floorRoot q n := by
  by_contra hlt
  have h1 : floorRoot q n + 1 ≤ a := by omega
  have h2 : (floorRoot q n + 1) ^ q ≤ a ^ q := Nat.pow_le_pow_left h1 q
  have h3 : n < (floorRoot q n + 1) ^ q := lt_succ_floorRoot_pow hq
  omega

private theorem sq_le_four_pow (r : ℕ) : r ^ 2 ≤ 4 ^ r := by
  induction r with
  | zero => simp
  | succ s ih =>
    have hsq : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
    have h4 : 4 ^ (s + 1) = 4 ^ s * 4 := pow_succ 4 s
    have h1 : 1 ≤ 4 ^ s := Nat.one_le_pow _ _ (by decide)
    have h2 : s ≤ 4 ^ s := s.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_left (by decide : 2 ≤ 4) s)
    omega

private theorem sq_le_sixteen_pow (d : ℕ) : d ^ 2 ≤ (2 ^ 4) ^ d :=
  (sq_le_four_pow d).trans (Nat.pow_le_pow_left (by decide : 4 ≤ 2 ^ 4) d)

theorem floorRoot_pow_self {q a : ℕ} (hq : 1 ≤ q) : floorRoot q (a ^ q) = a := by
  apply le_antisymm
  · apply floorRoot_le_of_lt_pow
    exact Nat.pow_lt_pow_left (Nat.lt_succ_self a) (by omega)
  · exact le_floorRoot_of_pow_le hq le_rfl

/-- **Case-1 witness (`unprovability.tex:96, 108, 131, 189`)**: `superSubExpCounterex n` lies in
`2^{o(n)}` (`n / (|n| + 1) = o(n)`), yet for every `c ≥ 4` and rational `p / q ∈ (0, 1)`,
`superSubExpCounterex (n^(c/2))` eventually exceeds `2^{⌈n^{p/q}⌉}` (showing that `NSubExp`,
not bare `2^{o(n)}`, is needed for the scaling step `unprovability.tex:131`). -/
theorem nsubexp_vs_two_pow_little_o :
    (∀ k : ℕ, 1 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → k * (n / (n.size + 1)) ≤ n) ∧
    (∀ c p q : ℕ, 4 ≤ c → 1 ≤ p → p < q →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        2 ^ ceilRoot q (n ^ p) < superSubExpCounterex (n ^ (c / 2))) := by
  constructor
  · intro k hk
    refine ⟨2 ^ k, fun n hn => ?_⟩
    have hsz : k ≤ n.size := by
      have h1 : (2 ^ k).size = k + 1 := Nat.size_pow
      have h2 := Nat.size_le_size hn
      omega
    calc k * (n / (n.size + 1))
        ≤ (n.size + 1) * (n / (n.size + 1)) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ n := Nat.mul_div_le n (n.size + 1)
  · intro c p q hc hp hpq
    let d := c / 2
    have hd : 2 ≤ d := by omega
    refine ⟨2 ^ (4 * d + 8), fun n hn => ?_⟩
    have hn_pos : 1 ≤ n := le_trans Nat.one_le_two_pow hn
    have h4_le_n : 4 ≤ n :=
      le_trans (by norm_num : 4 ≤ 2 ^ 2)
        (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hn)
    have hceil : ceilRoot q (n ^ p) ≤ n := by
      apply ceilRoot_le_of_le_pow (by omega)
      exact Nat.pow_le_pow_right hn_pos (by omega)
    have hnd_ge : n ^ 2 ≤ n ^ d := Nat.pow_le_pow_right hn_pos hd
    have hsz_nd : (n ^ d).size ≤ d * n.size + 1 := Nat.size_pow_le n d
    have h2_sz_le : 2 * (d * n.size + 2) ≤ n := by
      have hlog : ∀ m : ℕ, 4 * d + 8 ≤ m → 2 * (d * (m + 1) + 2) ≤ 2 ^ m := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          by_cases hm' : 4 * d + 8 ≤ m
          · have h1 := ih hm'
            have h2 : 2 * d ≤ 2 ^ m := (by omega : 2 * d ≤ m).trans Nat.lt_two_pow_self.le
            rw [pow_succ]; nlinarith
          · have hmeq : m + 1 = 4 * d + 8 := by omega
            have hpow : 2 ^ (4 * d + 8) = 256 * (2 ^ 4) ^ d := by
              rw [pow_add, pow_mul, mul_comm]; norm_num
            have hd2 : d ^ 2 ≤ (2 ^ 4) ^ d := sq_le_sixteen_pow d
            have hd1 : d ≤ (2 ^ 4) ^ d := d.lt_two_pow_self.le.trans
              (Nat.pow_le_pow_left (by decide : 2 ≤ 2 ^ 4) d)
            have hd0 : 1 ≤ (2 ^ 4) ^ d := Nat.one_le_pow _ _ (by decide)
            rw [hmeq]
            nlinarith
      have hge_sz : 4 * d + 9 ≤ n.size := by
        have h1 : (2 ^ (4 * d + 8)).size = 4 * d + 9 := Nat.size_pow
        have h2 := Nat.size_le_size hn
        omega
      have h1 := hlog (n.size - 1) (by omega)
      have h2 : 2 ^ (n.size - 1) ≤ n := by
        by_contra hlt
        have hsz' : n.size ≤ n.size - 1 := Nat.size_le.mpr (by omega)
        omega
      have h3 : n.size - 1 + 1 = n.size := by omega
      rw [h3] at h1
      omega
    have hdiv : n < n ^ d / ((n ^ d).size + 1) := by
      have hle : n + 1 ≤ n ^ d / ((n ^ d).size + 1) := by
        rw [Nat.le_div_iff_mul_le (Nat.succ_pos _)]
        have hmul1 : (n + 1) * ((n ^ d).size + 1) ≤ (n + 1) * (d * n.size + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        have hmul2 : (n + 1) * (d * n.size + 2) ≤ n ^ 2 := by
          have hsq : n ^ 2 = n * n := sq n
          nlinarith
        exact le_trans hmul1 (le_trans hmul2 hnd_ge)
      omega
    exact Nat.pow_lt_pow_right (by norm_num) (lt_of_le_of_lt hceil hdiv)

/-- Non-vacuity witness: `fun n => n + 1` satisfies `IsSubExpBound`. -/
theorem isSubExpBound_linear : IsSubExpBound (fun n => n + 1) := by
  intro q hq
  have hdiv : ∀ r : ℕ, 1 ≤ r → ∃ K : ℕ, ∀ x : ℕ, K ≤ x → x + 1 ≤ 2 ^ (x / r) := by
    intro r hr
    refine ⟨r * (2 * r + 8), fun x hx => ?_⟩
    set t := x / r
    have ht : 2 * r + 8 ≤ t := by rw [Nat.le_div_iff_mul_le (by omega)]; linarith
    have hx_le : x + 1 ≤ (t + 1) * r := by
      have hlt := Nat.lt_div_mul_add (a := x) (b := r) (by omega)
      have htr : t * r = x / r * r := rfl
      have hexp : (t + 1) * r = t * r + r := by ring
      omega
    have h2t : (t + 1) * r ≤ 2 ^ t := by
      have hstep' : ∀ u : ℕ, 2 * r + 8 ≤ u → (u + 1) * r ≤ 2 ^ u := by
        intro u hu
        induction u with
        | zero => omega
        | succ u ihu =>
          by_cases hu' : 2 * r + 8 ≤ u
          · have h1 := ihu hu'
            have h2 : r ≤ 2 ^ u := (by omega : r ≤ u).trans Nat.lt_two_pow_self.le
            rw [pow_succ]; nlinarith
          · have hueq : u + 1 = 2 * r + 8 := by omega
            rw [hueq]
            have hpow : 2 ^ (2 * r + 8) = 256 * 4 ^ r := by
              rw [pow_add, pow_mul, mul_comm]; norm_num
            have hr4 : r ^ 2 ≤ 4 ^ r := sq_le_four_pow r
            have hr1 : r ≤ 4 ^ r := r.lt_two_pow_self.le.trans
              (Nat.pow_le_pow_left (by decide : 2 ≤ 4) r)
            nlinarith
      exact hstep' t ht
    exact hx_le.trans h2t
  obtain ⟨K, hK⟩ := hdiv q hq
  refine ⟨2 ^ (K + 1), fun n hn => ?_⟩
  have hsz_ge : K + 2 ≤ n.size := by
    have h1 : (2 ^ (K + 1)).size = K + 2 := Nat.size_pow
    have h2 := Nat.size_le_size hn
    omega
  set m := n.size - 1
  have hm_ge : K ≤ m := by omega
  have h2m_le : 2 ^ m ≤ n := by
    by_contra hlt
    have hsz' : n.size ≤ m := Nat.size_le.mpr (by omega)
    omega
  have hns_pow : n.size ^ q ≤ n := by
    have h0 : m + 1 ≤ 2 ^ (m / q) := hK m hm_ge
    have h2 : (m + 1) ^ q ≤ 2 ^ m := by
      calc (m + 1) ^ q ≤ (2 ^ (m / q)) ^ q := Nat.pow_le_pow_left h0 q
        _ = 2 ^ (m / q * q) := (pow_mul 2 (m / q) q).symm
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self m q)
    have hns : n.size = m + 1 := by omega
    rw [hns]
    exact h2.trans h2m_le
  have hfl : n.size ≤ floorRoot q n := le_floorRoot_of_pow_le hq hns_pow
  have hlt : n < 2 ^ n.size := Nat.lt_size_self n
  exact (by omega : n + 1 ≤ 2 ^ n.size).trans (Nat.pow_le_pow_right (by norm_num) hfl)

/-! ### Exact Rational-Exponent Size Bound `s_δ(n) = 2 ^ ⌊n^{p/q}⌋` -/

/-- Exact integer size bound `2 ^ ⌊n^{p/q}⌋` for rational `δ = p / q ∈ (0, 1)`. -/
@[expose] def deltaSizeBound (p q n : ℕ) : ℕ :=
  2 ^ floorRoot q (n ^ p)

theorem deltaSizeBound_exact_pow {p q a : ℕ} (hq : 1 ≤ q) :
    deltaSizeBound p q (a ^ q) = 2 ^ (a ^ p) := by
  simp only [deltaSizeBound]
  rw [← pow_mul, mul_comm q p, pow_mul, floorRoot_pow_self hq]

theorem deltaSizeBound_of_pow_eq {p q n k : ℕ} (hq : 1 ≤ q) (h : n ^ p = k ^ q) :
    deltaSizeBound p q n = 2 ^ k := by
  simp only [deltaSizeBound, h, floorRoot_pow_self hq]

theorem deltaSizeBound_le_two_pow {p q n : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : 1 ≤ q) :
    deltaSizeBound p q n ≤ 2 ^ n := by
  apply Nat.pow_le_pow_right (by norm_num)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [zero_pow (by omega : p ≠ 0), floorRoot_zero]
  · exact floorRoot_le_of_lt_pow (lt_of_le_of_lt (Nat.pow_le_pow_right hn hpq)
      (Nat.pow_lt_pow_left (Nat.lt_succ_self n) (by omega)))

theorem four_le_deltaSizeBound {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hn : 2 ^ q ≤ n) :
    4 ≤ deltaSizeBound p q n := by
  have h2le : 2 ≤ floorRoot q (n ^ p) := by
    apply le_floorRoot_of_pow_le hq
    calc 2 ^ q ≤ n := hn
      _ ≤ n ^ p := Nat.le_self_pow (by omega) n
  exact le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) h2le)

/-- Extract `n` from a `LogLog` unary input `u` with `|u| = 2 ^ n`: `nOfU u = ||u|| - 1`. -/
@[expose] def nOfU (u : ℕ) : ℕ :=
  u.size.size - 1

theorem nOfU_unaryCode_two_pow (n : ℕ) : nOfU (unaryCode (2 ^ n)) = n := by
  simp only [nOfU, unaryCode_size, Nat.size_pow, Nat.add_sub_cancel]

/-- Decidable check that `|u| = 2 ^ (nOfU u)` (i.e., `u` represents `2^n` in unary). -/
@[expose] def isPowTwoLen (u : ℕ) : Bool :=
  decide (u.size = 2 ^ nOfU u)

theorem isPowTwoLen_unaryCode_two_pow (n : ℕ) : isPowTwoLen (unaryCode (2 ^ n)) = true := by
  simp [isPowTwoLen, nOfU_unaryCode_two_pow, unaryCode_size]

theorem isPowTwoLen_eq_true_iff (u : ℕ) : isPowTwoLen u = true ↔ u.size = 2 ^ nOfU u := by
  simp [isPowTwoLen]

/-- Average-case error count `2^n / 2 - 2^n / s_δ(n)` (`unprovability.tex:110`). -/
@[expose] def avgErrCount (p q n : ℕ) : ℕ :=
  2 ^ n / 2 - 2 ^ n / deltaSizeBound p q n

theorem one_le_avgErrCount {p q n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hn : max 2 (2 ^ q) ≤ n) :
    1 ≤ avgErrCount p q n := by
  have h4 : 4 ≤ deltaSizeBound p q n :=
    four_le_deltaSizeBound hp hq (le_trans (le_max_right _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
  have h2n : 4 ≤ 2 ^ n :=
    le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hn2)
  have hdiv : 2 ^ n / deltaSizeBound p q n ≤ 2 ^ n / 4 := Nat.div_le_div_left h4 (by omega)
  simp only [avgErrCount]
  omega

/-! ### Co-Nondeterministic Circuits `coNSIZE[s]` and `PV_1` Encodings -/

/-- Auxiliary (universal) witness input width `L = m - n` of a co-nondeterministic circuit encoded
as `encCircuit 1 ⟨n + L, C⟩`. -/
@[expose] def coNondetWitLen (n : ℕ) (dBits : List Bool) : ℕ :=
  (unframe dBits).length - n

/-- Decidable check that `dBits` encodes a valid co-nondeterministic De Morgan circuit on `n`
primary inputs of size `≤ s` and universal witness length `L ≤ s`. -/
@[expose] def isCoNondetCode (n s : ℕ) (dBits : List Bool) : Bool :=
  let m := (unframe dBits).length
  decide (n ≤ m) && decide (m - n ≤ s) && isCircuitCodeOfSize m s dBits

theorem isCoNondetCode_eq_true_iff {n s : ℕ} {dBits : List Bool} :
    isCoNondetCode n s dBits = true ↔
      ∃ L ≤ s, ∃ C : Circuit Boolean.signature (n + L) 1,
        C.size ≤ s ∧ dBits = encCircuit 1 ⟨n + L, C⟩ := by
  constructor
  · intro h
    simp only [isCoNondetCode, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hnm, hsub⟩, hcirc⟩
    obtain ⟨C, hsz, hdEq⟩ := isCircuitCodeOfSize_eq_true_iff.mp hcirc
    generalize hm : (unframe dBits).length = m at hnm hsub C hsz hdEq
    obtain ⟨L, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [Nat.add_sub_cancel_left] at hsub
    exact ⟨L, hsub, C, hsz, hdEq⟩
  · rintro ⟨L, hLs, C, hsz, rfl⟩
    have huf : unframe (encCircuit 1 ⟨n + L, C⟩) = encUnary (n + L) :=
      unframe_frame_append (encUnary (n + L)) (encCode C.code)
    have hlen : (unframe (encCircuit 1 ⟨n + L, C⟩)).length = n + L := by
      rw [huf, encUnary_apply, List.length_replicate]
    simp only [isCoNondetCode, hlen, Nat.add_sub_cancel_left, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨Nat.le_add_right n L, hLs⟩, isCircuitCodeOfSize_eq_true_iff.mpr ⟨C, hsz, rfl⟩⟩

/-- Evaluate a co-nondeterministic circuit `dBits` on input `x` and universal witness `z`. -/
@[expose] def evalCoNondetCode (dBits x z : List Bool) : Bool :=
  evalCircuitBits dBits (x ++ z)

theorem evalCoNondetCode_encCircuit {n L : ℕ} (C : Circuit Boolean.signature (n + L) 1)
    (x z : List Bool) (hx : x.length = n) (hz : z.length = L) :
    evalCoNondetCode (encCircuit 1 ⟨n + L, C⟩) x z =
      C.eval interpretation (Fin.append (fun i : Fin n => x[i.1]) (fun j : Fin L => z[j.1])) 0 := by
  rw [evalCoNondetCode, evalCircuitBits_encCircuit C (x ++ z) (by simp [hx, hz])]
  congr 1
  funext k
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp only [BitString.ofList, Fin.append_left, Fin.val_castAdd]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hx, hz]; omega),
      List.getElem_append_left (by omega)]
  · simp only [BitString.ofList, Fin.append_right, Fin.val_natAdd]
    rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hx, hz]; omega),
      List.getElem_append_right (by omega)]
    simp [hx]

theorem coNondetWitLen_encCircuit {n L : ℕ} (C : Circuit Boolean.signature (n + L) 1) :
    coNondetWitLen n (encCircuit 1 ⟨n + L, C⟩) = L := by
  have huf : unframe (encCircuit 1 ⟨n + L, C⟩) = encUnary (n + L) :=
    unframe_frame_append (encUnary (n + L)) (encCode C.code)
  simp [coNondetWitLen, huf, encUnary_apply]

/-! ### Prefix-Free Triples, Distinct Lists, and `PV_1` Function Symbols -/

/-- Prefix-free encoding of a triple `(x, y, z)` of bit strings. -/
@[expose] def pair3Bits (x y z : List Bool) : List Bool :=
  frame x ++ (frame y ++ z)

/-- First component projection for `pair3Bits`. -/
@[expose] def unpair3_1 (w : List Bool) : List Bool := unframe w
/-- Second component projection for `pair3Bits`. -/
@[expose] def unpair3_2 (w : List Bool) : List Bool := unframe (dropFrame w)
/-- Third component projection for `pair3Bits`. -/
@[expose] def unpair3_3 (w : List Bool) : List Bool := dropFrame (dropFrame w)

theorem unpair3_1_pair3 (x y z : List Bool) : unpair3_1 (pair3Bits x y z) = x :=
  unframe_frame_append x _

theorem unpair3_2_pair3 (x y z : List Bool) : unpair3_2 (pair3Bits x y z) = y := by
  simp only [unpair3_2, pair3Bits, dropFrame_frame_append, unframe_frame_append]

theorem unpair3_3_pair3 (x y z : List Bool) : unpair3_3 (pair3Bits x y z) = z := by
  simp only [unpair3_3, pair3Bits, dropFrame_frame_append]

theorem length_pair3Bits (x y z : List Bool) :
    (pair3Bits x y z).length = 2 * x.length + 1 + (2 * y.length + 1 + z.length) := by
  simp only [pair3Bits, List.length_append, length_frame]

/-- Decidable check that `xsBits` encodes a framed list of `m` triples `(x_i, y_i, z_i)` whose
primary inputs `x_i` all have length `n` and are pairwise distinct. -/
@[expose] def isDistinctTripleList (n m : ℕ) (xsBits : List Bool) : Bool :=
  let entries := unframeList xsBits
  let xs := entries.map unpair3_1
  decide (entries.length = m) &&
  xs.all (fun x => decide (x.length = n)) &&
  xs.all (fun x => decide (xs.count x = 1))

private theorem list_nodup_iff_all_count_eq_one {α : Type*} [BEq α] [LawfulBEq α] (l : List α) :
    l.Nodup ↔ ∀ x ∈ l, l.count x = 1 := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons, ih]
    constructor
    · rintro ⟨ha, hnd⟩ x hx
      rcases List.mem_cons.mp hx with rfl | hxtl
      · rw [List.count_cons_self, List.count_eq_zero.mpr ha]
      · have hne : x ≠ a := fun h => ha (h ▸ hxtl)
        rw [List.count_cons_of_ne (by simp [hne.symm]), hnd x hxtl]
    · intro h
      have ha1 := h a (List.mem_cons_self ..)
      rw [List.count_cons_self] at ha1
      have ha0 : a ∉ tl := List.count_eq_zero.mp (by omega)
      refine ⟨ha0, fun x hx => ?_⟩
      have hx1 := h x (List.mem_cons_of_mem _ hx)
      have hne : x ≠ a := fun he => ha0 (he ▸ hx)
      rwa [List.count_cons_of_ne (by simp [hne.symm])] at hx1

theorem isDistinctTripleList_eq_true_iff {n m : ℕ} {xsBits : List Bool} :
    isDistinctTripleList n m xsBits = true ↔
      let entries := unframeList xsBits
      let xs := entries.map unpair3_1
      entries.length = m ∧ (∀ x ∈ xs, x.length = n) ∧ xs.Nodup := by
  simp only [isDistinctTripleList, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    list_nodup_iff_all_count_eq_one, and_assoc]

private theorem computableInPolyTime_boolAndPS :
    ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2) (encPair encBool encBool) encBool :=
  ComputableInPolyTime.of_finite _

private theorem computableInPolyTime_unaryToNatPS :
    ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
  ComputableInPolyTime.unary_to_binary

private theorem computableInPolyTime_unframeListPS :
    ComputableInPolyTime unframeList encBits (encList encBits) :=
  computableInO_unframeList.computableInPolyTime
    ⟨fun x => (x + 1) ^ 2, by fun_prop, fun _ => le_rfl⟩
    ⟨fun x => x + 1, by fun_prop, fun _ => le_rfl⟩

/-- `PV_1` symbol computing `nOfU u = ||u|| - 1`. -/
def pvNOfU : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => nOfU (v 0)) (by
    have hu := computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0
    have hsz1 := ComputableInPolyTime.binary_size.comp hu
    have hsz2 := ComputableInPolyTime.binary_size.comp (computableInPolyTime_unaryToNatPS.comp hsz1)
    have hsub := ComputableInPolyTime.unary_sub.comp (hsz2.prod (.const 1))
    exact (computableInPolyTime_unaryToNatPS.comp hsub).of_enc_eq fun _ => rfl)

theorem pvNOfU_fn (u : ℕ) : pvNOfU.fn ![u] = nOfU u := pvFuncOfPlain_fn _ _ ![u]

/-- `PV_1` symbol computing `isPowTwoLen u` (`1` iff `|u| = 2 ^ nOfU u`). -/
def pvIsPowTwoLen : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => if isPowTwoLen (v 0) then 1 else 0) (by
    have hu := computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0
    have hsz1 := ComputableInPolyTime.binary_size.comp hu
    have hsz1B := computableInPolyTime_unaryToNatPS.comp hsz1
    have hsz2 := ComputableInPolyTime.binary_size.comp hsz1B
    have hnU := ComputableInPolyTime.unary_sub.comp (hsz2.prod (.const 1))
    have hpow := ComputableInPolyTime.binary_two_pow.comp hnU
    have heq := ComputableInPolyTime.decide_eq' hsz1B hpow
    exact (ComputableInPolyTime.ite' heq (.const (encOut := encNat) 1)
      (.const (encOut := encNat) 0)).of_enc_eq fun v => by
        dsimp only [Function.comp_apply, isPowTwoLen, nOfU]
        congr 1)

theorem pvIsPowTwoLen_fn (u : ℕ) :
    pvIsPowTwoLen.fn ![u] = if isPowTwoLen u then 1 else 0 := pvFuncOfPlain_fn _ _ ![u]

/-- Capped size bound `min (deltaSizeBound p q (nOfU u)) u.size`, equal to `deltaSizeBound p q n`
whenever `u = unaryCode (2 ^ n)` and `1 ≤ p ≤ q`. -/
@[expose] def deltaSizeCap (p q u : ℕ) : ℕ :=
  min (deltaSizeBound p q (nOfU u)) u.size

theorem deltaSizeCap_unaryCode_two_pow {p q n : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : 1 ≤ q) :
    deltaSizeCap p q (unaryCode (2 ^ n)) = deltaSizeBound p q n := by
  simp only [deltaSizeCap, nOfU_unaryCode_two_pow, unaryCode_size]
  exact Nat.min_eq_left (deltaSizeBound_le_two_pow hp hpq hq)

private theorem computableInPolyTime_min_bin_unary :
    ComputableInPolyTime (fun p : ℕ × ℕ => min p.1 p.2)
      (encPair encNat encUnary) encUnary := by
  have h1 := ComputableInPolyTime.fst encNat encUnary
  have h2 := ComputableInPolyTime.snd encNat encUnary
  let step : ℕ → ℕ × ℕ → Bool → ℕ × ℕ := fun cap st _ =>
    if st.1 < cap then (st.1 + 1, st.2 + 1) else (st.1, st.2)
  have hinv : ∀ (cap : ℕ) (l : List Bool),
      (l.foldl (step cap) (0, 0)).1 = min cap l.length ∧
      (l.foldl (step cap) (0, 0)).2 = min cap l.length := by
    intro cap l
    suffices ∀ k, k ≤ cap → (l.foldl (step cap) (k, k)).1 = min cap (k + l.length) ∧
        (l.foldl (step cap) (k, k)).2 = min cap (k + l.length) by
      simpa using this 0 (Nat.zero_le cap)
    induction l with
    | nil => intro k hk; simp only [List.foldl_nil, List.length_nil, Nat.add_zero]
             exact ⟨by omega, by omega⟩
    | cons _ tl ih =>
      intro k hk
      simp only [List.foldl_cons, step, List.length_cons]
      split_ifs with hlt
      · have h := ih (k + 1) (by omega)
        exact ⟨by rw [h.1]; omega, by rw [h.2]; omega⟩
      · have h := ih k hk
        exact ⟨by rw [h.1]; omega, by rw [h.2]; omega⟩
  have hstep : ComputableInPolyTime
      (fun r : (ℕ × (ℕ × ℕ)) × Bool => step r.1.1 r.1.2 r.2)
      (encPair (encPair encNat (encPair encNat encUnary)) encBool)
      (encPair encNat encUnary) := by
    have hr1 := ComputableInPolyTime.fst (encPair encNat (encPair encNat encUnary)) encBool
    have hcap := (ComputableInPolyTime.fst encNat (encPair encNat encUnary)).comp hr1
    have hst := (ComputableInPolyTime.snd encNat (encPair encNat encUnary)).comp hr1
    have hs1 := (ComputableInPolyTime.fst encNat encUnary).comp hst
    have hs2 := (ComputableInPolyTime.snd encNat encUnary).comp hst
    have hlt := ComputableInPolyTime.binary_lt.comp (hs1.prod hcap)
    have hs1' := ComputableInPolyTime.binary_add.comp (hs1.prod (.const 1))
    have hs2' := ComputableInPolyTime.unary_add.comp (hs2.prod (.const 1))
    exact (ComputableInPolyTime.ite' hlt (hs1'.prod hs2') (hs1.prod hs2)).of_enc_eq fun r => by
      simp only [Function.comp_apply, step, decide_eq_true_eq]
  have hrep : ComputableInPolyTime (fun q : ℕ × ℕ => List.replicate q.2 true)
      (encPair encNat encUnary) encBits :=
    ((ComputableInPolyTime.id' (encIn := encUnary)).of_enc_eq (encD := encBits)
      (g := fun n : ℕ => List.replicate n true) fun _ => rfl).comp h2
  have hfold := ComputableInPolyTime.foldlWith_of_bounded_growth
    (par := fun q : ℕ × ℕ => q.1) (list := fun q : ℕ × ℕ => List.replicate q.2 true)
    (init := fun _ => (0, 0)) (step := step) h1 hrep
    (.const (0, 0)) hstep (growth := fun _ => 4) (.const 4) (fun q st _ => by
      simp only [step, length_encPair, encUnary_apply, List.length_replicate]
      split_ifs
      · dsimp only
        have hsucc : (encNat (st.1 + 1)).length ≤ (encNat st.1).length + 1 := by
          simp only [encNat_apply, Nat.size_eq_bits_len]
          rw [Nat.size_le]
          have := Nat.lt_size_self st.1; have := Nat.one_le_two_pow (n := st.1.size)
          rw [pow_succ]; omega
        omega
      · dsimp only; omega)
  exact ((ComputableInPolyTime.snd encNat encUnary).comp hfold).of_enc_eq fun q => by
    simp only [Function.comp_apply]
    have h := (hinv q.1 (List.replicate q.2 true)).2
    rw [List.length_replicate] at h
    rw [h]

theorem computableInPolyTime_deltaSizeCap_unary {p q : ℕ} (hq : 1 ≤ q) :
    ComputableInPolyTime (fun u : ℕ => deltaSizeCap p q u) encNat encUnary := by
  have hsz1 := ComputableInPolyTime.binary_size
  have hsz1B := computableInPolyTime_unaryToNatPS.comp hsz1
  have hsz2 := ComputableInPolyTime.binary_size.comp hsz1B
  have hnU := ComputableInPolyTime.unary_sub.comp (hsz2.prod (.const 1))
  have hpowP := (ComputableInPolyTime.unary_pow p).comp hnU
  have hfl := (computableInPolyTime_floorRoot_unary hq).comp hpowP
  have hminE := ComputableInPolyTime.unary_min.comp (hfl.prod hsz2)
  have h2eB := ComputableInPolyTime.binary_two_pow.comp hminE
  exact (computableInPolyTime_min_bin_unary.comp (h2eB.prod hsz1)).of_enc_eq fun u => by
    simp only [Function.comp_apply, deltaSizeCap, deltaSizeBound, nOfU]
    congr 1
    by_cases hle : floorRoot q ((u.size.size - 1) ^ p) ≤ u.size.size
    · rw [Nat.min_eq_left hle]
    · have hgt : u.size.size ≤ floorRoot q ((u.size.size - 1) ^ p) := by omega
      rw [Nat.min_eq_right hgt]
      have h1 : u.size < 2 ^ u.size.size := Nat.lt_size_self u.size
      have h2 : 2 ^ u.size.size ≤ 2 ^ floorRoot q ((u.size.size - 1) ^ p) :=
        Nat.pow_le_pow_right (by norm_num) hgt
      omega

/-- `PV_1` symbol computing `deltaSizeCap p q u` (equals `deltaSizeBound p q n` when
`u = unaryCode (2^n)` and `1 ≤ p ≤ q`). -/
def pvDeltaSize (p q : ℕ) (hq : 1 ≤ q) : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => deltaSizeCap p q (v 0))
    (computableInPolyTime_unaryToNatPS.comp
      ((computableInPolyTime_deltaSizeCap_unary (p := p) hq).comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)))

theorem pvDeltaSize_fn {p q : ℕ} (hq : 1 ≤ q) (u : ℕ) :
    (pvDeltaSize p q hq).fn ![u] = deltaSizeCap p q u := pvFuncOfPlain_fn _ _ ![u]

/-- Capped average-case error count `u.size / 2 - u.size / deltaSizeCap p q u`. -/
@[expose] def avgErrCountOfU (p q u : ℕ) : ℕ :=
  u.size / 2 - u.size / deltaSizeCap p q u

theorem avgErrCountOfU_unaryCode_two_pow {p q n : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) (hq : 1 ≤ q) :
    avgErrCountOfU p q (unaryCode (2 ^ n)) = avgErrCount p q n := by
  simp [avgErrCountOfU, avgErrCount, unaryCode_size, deltaSizeCap_unaryCode_two_pow hp hpq hq]

/-- `PV_1` symbol computing `avgErrCountOfU p q u`. -/
def pvAvgErrCount (p q : ℕ) (hq : 1 ≤ q) : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => avgErrCountOfU p q (v 0)) (by
    have hu := computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0
    have hsz := ComputableInPolyTime.binary_size.comp hu
    have hs := (computableInPolyTime_deltaSizeCap_unary (p := p) hq).comp hu
    have h1 := computableInPolyTime_unary_div.comp (hsz.prod (.const 2))
    have h2 := computableInPolyTime_unary_div.comp (hsz.prod hs)
    have hsub := ComputableInPolyTime.unary_sub.comp (h1.prod h2)
    exact (computableInPolyTime_unaryToNatPS.comp hsub).of_enc_eq fun _ => rfl)

theorem pvAvgErrCount_fn {p q : ℕ} (hq : 1 ≤ q) (u : ℕ) :
    (pvAvgErrCount p q hq).fn ![u] = avgErrCountOfU p q u := pvFuncOfPlain_fn _ _ ![u]

/-- `PV_1` predicate `pvIsCoNondetCode p q hq ![u, D]` returning `1` iff `D` codes a valid
co-nondeterministic circuit on `nOfU u` primary inputs of size `≤ deltaSizeCap p q u`. -/
def pvIsCoNondetCode (p q : ℕ) (hq : 1 ≤ q) : PVFunc 0 2 :=
  pvFuncOfPlain
    (fun v => if isCoNondetCode (nOfU (v 0)) (deltaSizeCap p q (v 0)) (codeToBits0 (v 1)) then 1
      else 0)
    (by
      have hu := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0
      have hd := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1)
      have hsz1 := ComputableInPolyTime.binary_size.comp hu
      have hsz2 := ComputableInPolyTime.binary_size.comp
        (computableInPolyTime_unaryToNatPS.comp hsz1)
      have hnU := ComputableInPolyTime.unary_sub.comp (hsz2.prod (.const 1))
      have hsU := (computableInPolyTime_deltaSizeCap_unary (p := p) hq).comp hu
      have hmU := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.unframe.comp hd)
      have hc1 := ComputableInPolyTime.unary_le.comp (hnU.prod hmU)
      have hc2 := ComputableInPolyTime.unary_le.comp
        ((ComputableInPolyTime.unary_sub.comp (hmU.prod hnU)).prod hsU)
      have hc3 := computableInPolyTime_isCircuitCodeOfSize.comp ((hmU.prod hsU).prod hd)
      have hall := computableInPolyTime_boolAndPS.comp
        ((computableInPolyTime_boolAndPS.comp (hc1.prod hc2)).prod hc3)
      exact (ComputableInPolyTime.ite' hall (.const (encOut := encNat) 1)
        (.const (encOut := encNat) 0)).of_enc_eq fun v => by
          simp [isCoNondetCode, nOfU])

theorem pvIsCoNondetCode_fn {p q : ℕ} (hq : 1 ≤ q) (u D : ℕ) :
    (pvIsCoNondetCode p q hq).fn ![u, D] =
      if isCoNondetCode (nOfU u) (deltaSizeCap p q u) (codeToBits0 D) then 1 else 0 :=
  pvFuncOfPlain_fn _ _ ![u, D]

/-- `PV_1` function returning the universal witness length `coNondetWitLen (nOfU u) D`. -/
def pvCoNondetWitLen : PVFunc 0 2 :=
  pvFuncOfPlain (fun v => coNondetWitLen (nOfU (v 0)) (codeToBits0 (v 1))) (by
    have hu := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0
    have hd := computableInPolyTime_codeToBits0.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1)
    have hsz2 := ComputableInPolyTime.binary_size.comp
      (computableInPolyTime_unaryToNatPS.comp (ComputableInPolyTime.binary_size.comp hu))
    have hnU := ComputableInPolyTime.unary_sub.comp (hsz2.prod (.const 1))
    have hmU := ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.unframe.comp hd)
    exact (computableInPolyTime_unaryToNatPS.comp
      (ComputableInPolyTime.unary_sub.comp (hmU.prod hnU))).of_enc_eq fun _ => rfl)

theorem pvCoNondetWitLen_fn (u D : ℕ) :
    pvCoNondetWitLen.fn ![u, D] = coNondetWitLen (nOfU u) (codeToBits0 D) :=
  pvFuncOfPlain_fn _ _ ![u, D]

/-- `PV_1` evaluator `D(x, z)` for co-nondeterministic circuits (`1` for `true`, `0` for `false`).
-/
def pvEvalCoNondet : PVFunc 0 3 :=
  pvFuncOfPlain
    (fun v => if evalCoNondetCode (codeToBits0 (v 0)) (codeToBits0 (v 1)) (codeToBits0 (v 2))
      then 1 else 0)
    (by
      have hd := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 0)
      have hx := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 1)
      have hz := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 3) 0 2)
      have hxz := ComputableInPolyTime.bitsAppend hx hz
      have hev := computableInPolyTime_evalCircuitBits.comp (hd.prod hxz)
      exact (ComputableInPolyTime.ite' hev (.const (encOut := encNat) 1)
        (.const (encOut := encNat) 0)).of_enc_eq fun _ => rfl)

theorem pvEvalCoNondet_fn (D x z : ℕ) :
    pvEvalCoNondet.fn ![D, x, z] =
      if evalCoNondetCode (codeToBits0 D) (codeToBits0 x) (codeToBits0 z) then 1 else 0 :=
  pvFuncOfPlain_fn _ _ ![D, x, z]

/-- `PV_1` function symbol wrapping any polynomial-time verifier `V : List Bool × List Bool → Bool`.
-/
def pvVerifier (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool) : PVFunc 0 2 :=
  pvFuncOfPlain
    (fun v => if V (codeToBits0 (v 0), codeToBits0 (v 1)) then 1 else 0)
    (by
      have hx := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0)
      have hy := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1)
      exact (ComputableInPolyTime.ite' (hV.comp (hx.prod hy))
        (.const (encOut := encNat) 1) (.const (encOut := encNat) 0)).of_enc_eq fun _ => rfl)

theorem pvVerifier_fn (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool) (x y : ℕ) :
    (pvVerifier V hV).fn ![x, y] = if V (codeToBits0 x, codeToBits0 y) then 1 else 0 :=
  pvFuncOfPlain_fn _ _ ![x, y]

/-- `PV_1` triple-projection symbols inverting `bitsToCode0 (pair3Bits x y z)`. -/
def pvPair3First : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => bitsToCode0 (unpair3_1 (codeToBits0 (v 0))))
    (computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.unframe.comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0))))

/-- Second component projection of `pair3Bits` lifted to a `PV_1` function symbol. -/
def pvPair3Second : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => bitsToCode0 (unpair3_2 (codeToBits0 (v 0))))
    (computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.unframe.comp
        (ComputableInPolyTime.dropFrame.comp
          (computableInPolyTime_codeToBits0.comp
            (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)))))

/-- Third component projection of `pair3Bits` lifted to a `PV_1` function symbol. -/
def pvPair3Third : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => bitsToCode0 (unpair3_3 (codeToBits0 (v 0))))
    (computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.dropFrame.comp
        (ComputableInPolyTime.dropFrame.comp
          (computableInPolyTime_codeToBits0.comp
            (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)))))

theorem pvPair3First_fn (w : ℕ) :
    pvPair3First.fn ![w] = bitsToCode0 (unpair3_1 (codeToBits0 w)) := pvFuncOfPlain_fn _ _ ![w]

theorem pvPair3Second_fn (w : ℕ) :
    pvPair3Second.fn ![w] = bitsToCode0 (unpair3_2 (codeToBits0 w)) := pvFuncOfPlain_fn _ _ ![w]

theorem pvPair3Third_fn (w : ℕ) :
    pvPair3Third.fn ![w] = bitsToCode0 (unpair3_3 (codeToBits0 w)) := pvFuncOfPlain_fn _ _ ![w]

/-- `PV_1` counterexample bound `u ↦ 2 ^ (4 * |u| + 8)`, bounding
`bitsToCode0 (frame y' ++ frame z')` for all `|y'| ≤ |u| + 1` and `|z'| ≤ |u| + 1`. -/
def pvCounterexBound : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => 2 ^ (4 * (v 0).size + 8)) (by
    have hsz := ComputableInPolyTime.binary_size.comp
      (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)
    have h4 := ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_mul.comp
        ((ComputableInPolyTime.const (encOut := encUnary) 4).prod hsz)).prod
        (ComputableInPolyTime.const (encOut := encUnary) 8))
    exact (ComputableInPolyTime.binary_two_pow.comp h4).of_enc_eq fun _ => rfl)

theorem pvCounterexBound_fn (u : ℕ) : pvCounterexBound.fn ![u] = 2 ^ (4 * u.size + 8) :=
  pvFuncOfPlain_fn _ _ ![u]

/-- `PV_1` list accessor returning the `i`-th framed entry of `xs` (or `0` out of range). -/
def pvFramedGet : PVFunc 0 2 :=
  pvFuncOfPlain (fun v => bitsToCode0 ((unframeList (codeToBits0 (v 0))).getD (v 1) [])) (by
    have hxs := computableInPolyTime_unframeListPS.comp
      (computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0))
    have hi := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1
    have hlen := (ComputableInPolyTime.length_list encBits).comp hxs
    have hidx := computableInPolyTime_min_bin_unary.comp (hi.prod hlen)
    have hget := ComputableInPolyTime.listGetDWithInput hxs hidx []
    exact (computableInPolyTime_bitsToCode0.comp hget).of_enc_eq fun v => by
      simp only [Function.comp_apply]
      congr 1
      set l := unframeList (codeToBits0 (v 0))
      by_cases hlt : v 1 < l.length
      · rw [Nat.min_eq_left hlt.le]
      · rw [Nat.min_eq_right (by omega), List.getD_eq_default _ _ le_rfl,
          List.getD_eq_default _ _ (by omega)])

theorem pvFramedGet_fn (xs i : ℕ) :
    pvFramedGet.fn ![xs, i] = bitsToCode0 ((unframeList (codeToBits0 xs)).getD i []) :=
  pvFuncOfPlain_fn _ _ ![xs, i]

/-- `PV_1` predicate `pvIsDistinctTripleList p q hq ![u, xs]` returning `1` iff `xs` encodes a
list of `avgErrCountOfU p q u` triples with pairwise distinct `nOfU u`-bit first components. -/
def pvIsDistinctTripleList (p q : ℕ) (hq : 1 ≤ q) : PVFunc 0 2 :=
  pvFuncOfPlain
    (fun v => if isDistinctTripleList (nOfU (v 0)) (avgErrCountOfU p q (v 0)) (codeToBits0 (v 1))
      then 1 else 0)
    (by
      have hu := computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 0
      have hxs := computableInPolyTime_codeToBits0.comp
        (computableInPolyTime_finVec_apply (enc := encNat) (k := 2) 0 1)
      have hsz1 := ComputableInPolyTime.binary_size.comp hu
      have hsz2 := ComputableInPolyTime.binary_size.comp
        (computableInPolyTime_unaryToNatPS.comp hsz1)
      have hnU := ComputableInPolyTime.unary_sub.comp (hsz2.prod (.const 1))
      have hsU := (computableInPolyTime_deltaSizeCap_unary (p := p) hq).comp hu
      have hmU := ComputableInPolyTime.unary_sub.comp
        ((computableInPolyTime_unary_div.comp (hsz1.prod (.const 2))).prod
          (computableInPolyTime_unary_div.comp (hsz1.prod hsU)))
      have hent := computableInPolyTime_unframeListPS.comp hxs
      have hxsL := (ComputableInPolyTime.map ComputableInPolyTime.unframe).comp hent
      have hc1 := ComputableInPolyTime.decide_eq'
        ((ComputableInPolyTime.length_list encBits).comp hent) hmU
      have hlenPred : ComputableInPolyTime
          (fun r : (Fin 2 → ℕ) × List Bool => decide (r.2.length = nOfU (r.1 0)))
          (encPair (encFinVec encNat 2) encBits) encBool :=
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd _ encBits))
          (hnU.comp (ComputableInPolyTime.fst _ encBits))).of_enc_eq fun _ => rfl
      have hc2 := ComputableInPolyTime.allWithInput
        (test := fun (v : Fin 2 → ℕ) (x : List Bool) => decide (x.length = nOfU (v 0)))
        hxsL hlenPred
      have hcntPred : ComputableInPolyTime
          (fun r : (Fin 2 → ℕ) × List Bool =>
            decide (((unframeList (codeToBits0 (r.1 1))).map unpair3_1).count r.2 = 1))
          (encPair (encFinVec encNat 2) encBits) encBool :=
        (ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.countWithInput (hxsL.comp (ComputableInPolyTime.fst _ encBits))
            (ComputableInPolyTime.snd _ encBits))
          (.const 1)).of_enc_eq fun _ => rfl
      have hc3 := ComputableInPolyTime.allWithInput
        (test := fun (v : Fin 2 → ℕ) (x : List Bool) =>
          decide (((unframeList (codeToBits0 (v 1))).map unpair3_1).count x = 1))
        hxsL hcntPred
      have hall := computableInPolyTime_boolAndPS.comp
        ((computableInPolyTime_boolAndPS.comp (hc1.prod hc2)).prod hc3)
      exact (ComputableInPolyTime.ite' hall (.const (encOut := encNat) 1)
        (.const (encOut := encNat) 0)).of_enc_eq fun v => by
          dsimp only [Function.comp_apply]
          congr 1)

theorem pvIsDistinctTripleList_fn {p q : ℕ} (hq : 1 ≤ q) (u xs : ℕ) :
    (pvIsDistinctTripleList p q hq).fn ![u, xs] =
      if isDistinctTripleList (nOfU u) (avgErrCountOfU p q u) (codeToBits0 xs) then 1 else 0 :=
  pvFuncOfPlain_fn _ _ ![u, xs]

/-- `PV_1` pairing projections inverting `frame y' ++ frame z' ++ pad`. -/
def pvPair2First : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => bitsToCode0 (unframe (codeToBits0 (v 0))))
    (computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.unframe.comp
        (computableInPolyTime_codeToBits0.comp
          (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0))))

/-- Second component projection of a framed bit-string pair lifted to a `PV_1` function symbol. -/
def pvPair2Second : PVFunc 0 1 :=
  pvFuncOfPlain (fun v => bitsToCode0 (unframe (dropFrame (codeToBits0 (v 0)))))
    (computableInPolyTime_bitsToCode0.comp
      (ComputableInPolyTime.unframe.comp
        (ComputableInPolyTime.dropFrame.comp
          (computableInPolyTime_codeToBits0.comp
            (computableInPolyTime_finVec_apply (enc := encNat) (k := 1) 0 0)))))

theorem pvPair2First_fn (w : ℕ) :
    pvPair2First.fn ![w] = bitsToCode0 (unframe (codeToBits0 w)) := pvFuncOfPlain_fn _ _ ![w]

theorem pvPair2Second_fn (w : ℕ) :
    pvPair2Second.fn ![w] = bitsToCode0 (unframe (dropFrame (codeToBits0 w))) :=
  pvFuncOfPlain_fn _ _ ![w]

/-! ### Average-Case Lower-Bound Sentence `LB(M, 2^{n^δ}, 2^n/2 - 2^n/2^{n^δ}, n₀)` -/

/-- Quantifier-free error matrix `Error_{V, D}(x, y, z, y', z')` (`unprovability.tex:103`) on
terms `uT, dT, w3T, c2T` in `PVLang 0`. -/
def lbErrorMatrix {α : Type} {m : ℕ} (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    (p q : ℕ) (hq : 1 ≤ q) (uT dT w3T c2T : (PVLang 0).Term (α ⊕ Fin m)) :
    (PVLang 0).BoundedFormula α m :=
  let nT := pvFuncT pvId pvNOfU ![uT]
  let sT := pvFuncT pvId (pvDeltaSize p q hq) ![uT]
  let lT := pvFuncT pvId pvCoNondetWitLen ![uT, dT]
  let xT := pvFuncT pvId pvPair3First ![w3T]
  let yT := pvFuncT pvId pvPair3Second ![w3T]
  let zT := pvFuncT pvId pvPair3Third ![w3T]
  let y'T := pvFuncT pvId pvPair2First ![c2T]
  let z'T := pvFuncT pvId pvPair2Second ![c2T]
  let t0 : (PVLang 0).Term (α ⊕ Fin m) := pvZeroT pvId
  let t1 : (PVLang 0).Term (α ⊕ Fin m) := pvOneT pvId
  let xOk := pvFuncT pvId pvCodeBitsLen ![xT] =' nT
  let disj1 :=
    (pvFuncT pvId pvCodeBitsLen ![yT] =' sT) ⊓
    (pvFuncT pvId pvCodeBitsLen ![zT] =' lT) ⊓
    (pvFuncT pvId (pvVerifier V hV) ![xT, yT] =' t1) ⊓
    (pvFuncT pvId pvEvalCoNondet ![dT, xT, zT] =' t0)
  let disj2 :=
    ((pvFuncT pvId pvCodeBitsLen ![y'T] =' sT) ⟹
      (pvFuncT pvId (pvVerifier V hV) ![xT, y'T] =' t0)) ⊓
    ((pvFuncT pvId pvCodeBitsLen ![z'T] =' lT) ⟹
      (pvFuncT pvId pvEvalCoNondet ![dT, xT, z'T] =' t1))
  xOk ⊓ (disj1 ⊔ disj2)

theorem isQF_lbErrorMatrix {α : Type} {m : ℕ} (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    (p q : ℕ) (hq : 1 ≤ q) (uT dT w3T c2T : (PVLang 0).Term (α ⊕ Fin m)) :
    (lbErrorMatrix V hV p q hq uT dT w3T c2T).IsQF := by
  unfold lbErrorMatrix; dsimp only
  repeat' first
    | apply BoundedFormula.IsQF.inf
    | apply BoundedFormula.IsQF.sup
    | apply BoundedFormula.IsQF.imp
    | exact (BoundedFormula.IsAtomic.equal _ _).isQF

/-- The average-case circuit lower-bound sentence
`LB(M, 2^{n^{p/q}}, 2^n/2 - 2^n/2^{n^{p/q}}, n₀)` in `PVLang 0` (`unprovability.tex:98-105`). -/
def lbSentence (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    (p q : ℕ) (hq : 1 ≤ q) (n₀ : ℕ) : (PVLang 0).Sentence :=
  -- Bound variables: 0 = u, 1 = D, 2 = xs, 3 = i, 4 = c2.
  let u1 : (PVLang 0).Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 0)
  let d1 : (PVLang 0).Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 1)
  let prem : (PVLang 0).BoundedFormula Empty 2 :=
    (pvFuncT pvId pvIsPowTwoLen ![u1] =' pvOneT pvId) ⊓
    pvLe pvId (pvFuncT pvId (pvConstNat n₀) ![]) (pvFuncT pvId pvNOfU ![u1]) ⊓
    (pvFuncT pvId (pvIsCoNondetCode p q hq) ![u1, d1] =' pvOneT pvId)
  let u2 : (PVLang 0).Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 0)
  let xs2 : (PVLang 0).Term (Empty ⊕ Fin 3) := Term.var (Sum.inr 2)
  let listOk : (PVLang 0).BoundedFormula Empty 3 :=
    pvFuncT pvId (pvIsDistinctTripleList p q hq) ![u2, xs2] =' pvOneT pvId
  let u3 : (PVLang 0).Term (Empty ⊕ Fin 4) := Term.var (Sum.inr 0)
  let i3 : (PVLang 0).Term (Empty ⊕ Fin 4) := Term.var (Sum.inr 3)
  let iLt : (PVLang 0).BoundedFormula Empty 4 :=
    pvLt pvId i3 (pvFuncT pvId (pvAvgErrCount p q hq) ![u3])
  let u4 : (PVLang 0).Term (Empty ⊕ Fin 5) := Term.var (Sum.inr 0)
  let d4 : (PVLang 0).Term (Empty ⊕ Fin 5) := Term.var (Sum.inr 1)
  let xs4 : (PVLang 0).Term (Empty ⊕ Fin 5) := Term.var (Sum.inr 2)
  let i4 : (PVLang 0).Term (Empty ⊕ Fin 5) := Term.var (Sum.inr 3)
  let c4 : (PVLang 0).Term (Empty ⊕ Fin 5) := Term.var (Sum.inr 4)
  let cLe : (PVLang 0).BoundedFormula Empty 5 :=
    pvLe pvId c4 (pvFuncT pvId pvCounterexBound ![u4])
  let body : (PVLang 0).BoundedFormula Empty 5 :=
    cLe ⟹ lbErrorMatrix V hV p q hq u4 d4 (pvFuncT pvId pvFramedGet ![xs4, i4]) c4
  ∀' ∀' (prem ⟹ ∃' (listOk ⊓ ∀' (iLt ⟹ ∀' body)))

/-- The worst-case sentence `LB(M, 2^{n^{p/q}}, 1, n₁)` (`unprovability.tex:117`). -/
def lbSentenceOne (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    (p q : ℕ) (hq : 1 ≤ q) (n₁ : ℕ) : (PVLang 0).Sentence :=
  -- Bound variables: 0 = u, 1 = D, 2 = w3, 3 = c2.
  let u1 : (PVLang 0).Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 0)
  let d1 : (PVLang 0).Term (Empty ⊕ Fin 2) := Term.var (Sum.inr 1)
  let prem : (PVLang 0).BoundedFormula Empty 2 :=
    (pvFuncT pvId pvIsPowTwoLen ![u1] =' pvOneT pvId) ⊓
    pvLe pvId (pvFuncT pvId (pvConstNat n₁) ![]) (pvFuncT pvId pvNOfU ![u1]) ⊓
    (pvFuncT pvId (pvIsCoNondetCode p q hq) ![u1, d1] =' pvOneT pvId)
  let u3 : (PVLang 0).Term (Empty ⊕ Fin 4) := Term.var (Sum.inr 0)
  let d3 : (PVLang 0).Term (Empty ⊕ Fin 4) := Term.var (Sum.inr 1)
  let w3 : (PVLang 0).Term (Empty ⊕ Fin 4) := Term.var (Sum.inr 2)
  let c3 : (PVLang 0).Term (Empty ⊕ Fin 4) := Term.var (Sum.inr 3)
  let cLe : (PVLang 0).BoundedFormula Empty 4 :=
    pvLe pvId c3 (pvFuncT pvId pvCounterexBound ![u3])
  ∀' ∀' (prem ⟹ ∃' ∀' (cLe ⟹ lbErrorMatrix V hV p q hq u3 d3 w3 c3))

/-- Semantic unfolding of `lbSentenceOne` in any `(PVLang 0)`-structure `M`. -/
theorem realize_lbSentenceOne {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {p q : ℕ} (hq : 1 ≤ q) (n₁ : ℕ) {M : Type*} [(PVLang 0).Structure M] :
    M ⊨ lbSentenceOne V hV p q hq n₁ ↔
      ∀ u D : M,
        ((Structure.funMap (pvId.onFunction pvIsPowTwoLen) ![u] =
            Structure.funMap (pvId.onFunction (pvOne 0)) ![] ∧
          Structure.RelMap (pvId.onRelation PVRel.le)
            ![Structure.funMap (pvId.onFunction (pvConstNat n₁)) ![],
              Structure.funMap (pvId.onFunction pvNOfU) ![u] ]) ∧
         Structure.funMap (pvId.onFunction (pvIsCoNondetCode p q hq)) ![u, D] =
            Structure.funMap (pvId.onFunction (pvOne 0)) ![]) →
        ∃ w3 : M, ∀ c2 : M,
          Structure.RelMap (pvId.onRelation PVRel.le)
            ![c2, Structure.funMap (pvId.onFunction pvCounterexBound) ![u] ] →
          (lbErrorMatrix V hV p q hq
            (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
            (Term.var (Sum.inr 2)) (Term.var (Sum.inr 3))).Realize
            (@default (Empty → M) Unique.instInhabited)
            (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → M) u) D) w3) c2) := by
  simp only [Sentence.Realize, Formula.Realize, lbSentenceOne, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvOneT, realize_pvFuncT0,
    realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inr]
  constructor
  · intro h u D hprem
    obtain ⟨w3, hw3⟩ := h u D (by simpa [Fin.snoc] using hprem)
    exact ⟨w3, fun c2 hc2 => hw3 c2 (by simpa [Fin.snoc] using hc2)⟩
  · intro h u D hprem
    obtain ⟨w3, hw3⟩ := h u D (by simpa [Fin.snoc] using hprem)
    exact ⟨w3, fun c2 hc2 => hw3 c2 (by simpa [Fin.snoc] using hc2)⟩

/-- Helper: semantic unfolding of `lbErrorMatrix` in any structure `M`. -/
theorem realize_lbErrorMatrix_eq_iff {M : Type*} [(PVLang 0).Structure M]
    {α₁ α₂ : Type} {m₁ m₂ : ℕ}
    (V : List Bool × List Bool → Bool)
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    (p q : ℕ) (hq : 1 ≤ q)
    (uT₁ dT₁ wT₁ cT₁ : (PVLang 0).Term (α₁ ⊕ Fin m₁))
    (uT₂ dT₂ wT₂ cT₂ : (PVLang 0).Term (α₂ ⊕ Fin m₂))
    (v₁ : α₁ → M) (xs₁ : Fin m₁ → M) (v₂ : α₂ → M) (xs₂ : Fin m₂ → M)
    (hu : uT₁.realize (Sum.elim v₁ xs₁) = uT₂.realize (Sum.elim v₂ xs₂))
    (hd : dT₁.realize (Sum.elim v₁ xs₁) = dT₂.realize (Sum.elim v₂ xs₂))
    (hw : wT₁.realize (Sum.elim v₁ xs₁) = wT₂.realize (Sum.elim v₂ xs₂))
    (hc : cT₁.realize (Sum.elim v₁ xs₁) = cT₂.realize (Sum.elim v₂ xs₂)) :
    (lbErrorMatrix V hV p q hq uT₁ dT₁ wT₁ cT₁).Realize v₁ xs₁ ↔
      (lbErrorMatrix V hV p q hq uT₂ dT₂ wT₂ cT₂).Realize v₂ xs₂ := by
  simp only [lbErrorMatrix, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    realize_pvZeroT, realize_pvOneT, realize_pvFuncT1, realize_pvFuncT2, realize_pvFuncT3,
    hu, hd, hw, hc]

private theorem pv0_nat_rel_ps (a b : ℕ) :
    @Structure.RelMap (PVLang 0) ℕ (pvNatStructure 0) 2 (pvId.onRelation PVRel.le) ![a, b] ↔
      a ≤ b :=
  pvNatStructure_relMap_le (i := 0) ![a, b]

private theorem pv0_nat_fun_ps {k : ℕ} (f : PVFunc 0 k) (v : Fin k → ℕ) :
    @Structure.funMap (PVLang 0) ℕ (pvNatStructure 0) k (pvId.onFunction f) v = f.fn v :=
  pvNatStructure_funMap f v

/-- **Consequence 1 (`unprovability.tex:117`)**: In every model `M ⊨ PV_1`, the average-case lower
bound `lbSentence` implies the worst-case lower bound `lbSentenceOne` for
`n₁ = max n₀ (max 2 (2 ^ q))`. -/
theorem lbSentence_implies_one {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) (n₀ : ℕ)
    {M : Type*} [(PVLang 0).Structure M] [M ⊨ TPV 0]
    (hLB : M ⊨ lbSentence V hV p q (by omega) n₀) :
    M ⊨ lbSentenceOne V hV p q (by omega) (max n₀ (max 2 (2 ^ q))) := by
  have hq : 1 ≤ q := by omega
  let n₁ := max n₀ (max 2 (2 ^ q))
  have hle_n0 : ∀ u : M,
      Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvConstNat n₁)) ![],
          Structure.funMap (pvId.onFunction pvNOfU) ![u] ] →
      Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvConstNat n₀)) ![],
          Structure.funMap (pvId.onFunction pvNOfU) ![u] ] := by
    intro u h
    let fv0 : (PVLang 0).Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
    have hfact := pv0_fact (M := M)
      (pvLe pvId (pvFuncT pvId (pvConstNat n₁) ![]) (pvFuncT pvId pvNOfU ![fv0]) ⟹
        pvLe pvId (pvFuncT pvId (pvConstNat n₀) ![]) (pvFuncT pvId pvNOfU ![fv0]))
      ((BoundedFormula.IsAtomic.rel _ _).isQF.imp (BoundedFormula.IsAtomic.rel _ _).isQF)
      (fun v => by
        let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
        simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvFuncT0,
          realize_pvFuncT1, fv0, Term.realize, Sum.elim_inl, pv0_nat_rel_ps, pv0_nat_fun_ps,
          pvConstNat_fn, pvNOfU_fn]
        omega) ![u]
    simp only [Formula.Realize, BoundedFormula.realize_imp, realize_pvLe, realize_pvFuncT0,
      realize_pvFuncT1, fv0, Term.realize, Sum.elim_inl, Matrix.cons_val_zero] at hfact
    exact hfact h
  have hpos_m : ∀ u : M,
      Structure.funMap (pvId.onFunction pvIsPowTwoLen) ![u] =
        Structure.funMap (pvId.onFunction (pvOne 0)) ![] →
      Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvConstNat n₁)) ![],
          Structure.funMap (pvId.onFunction pvNOfU) ![u] ] →
      Structure.RelMap (pvId.onRelation PVRel.le)
        ![Structure.funMap (pvId.onFunction (pvZero 0)) ![],
          Structure.funMap (pvId.onFunction (pvAvgErrCount p q hq)) ![u] ] ∧
      Structure.funMap (pvId.onFunction (pvZero 0)) ![] ≠
        Structure.funMap (pvId.onFunction (pvAvgErrCount p q hq)) ![u] := by
    intro u hpow hge
    let fv0 : (PVLang 0).Term (Fin 1 ⊕ Fin 0) := Term.var (Sum.inl 0)
    have hfact := pv0_fact (M := M)
      (((pvFuncT pvId pvIsPowTwoLen ![fv0] =' pvOneT pvId) ⊓
        pvLe pvId (pvFuncT pvId (pvConstNat n₁) ![]) (pvFuncT pvId pvNOfU ![fv0])) ⟹
        pvLt pvId (pvZeroT pvId) (pvFuncT pvId (pvAvgErrCount p q hq) ![fv0]))
      ((((BoundedFormula.IsAtomic.equal _ _).isQF.inf (BoundedFormula.IsAtomic.rel _ _).isQF).imp
        ((BoundedFormula.IsAtomic.rel _ _).isQF.inf (BoundedFormula.IsAtomic.equal _ _).isQF.not)))
      (fun v => by
        let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
        simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
          BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
          realize_pvZeroT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1, fv0, Term.realize,
          Sum.elim_inl, pv0_nat_rel_ps, pv0_nat_fun_ps, pvZero_fn, pvOne_fn,
          pvConstNat_fn, pvNOfU_fn, pvIsPowTwoLen_fn, pvAvgErrCount_fn]
        rintro ⟨hp2, hge'⟩
        have h2eq : (v 0).size = 2 ^ nOfU (v 0) := by
          cases h : isPowTwoLen (v 0)
          · simp [h] at hp2
          · simpa [isPowTwoLen] using h
        have havg : avgErrCountOfU p q (v 0) = avgErrCount p q (nOfU (v 0)) := by
          simp only [avgErrCountOfU, avgErrCount, deltaSizeCap, h2eq]
          rw [Nat.min_eq_left (deltaSizeBound_le_two_pow hp (by omega) hq)]
        rw [havg]
        have h1 := one_le_avgErrCount (p := p) (q := q) hp hq (le_trans (le_max_right n₀ _) hge')
        omega) ![u]
    simp only [Formula.Realize, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
      BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
      realize_pvZeroT, realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1, fv0, Term.realize,
      Sum.elim_inl, Matrix.cons_val_zero] at hfact
    exact hfact ⟨hpow, hge⟩
  simp only [Sentence.Realize, Formula.Realize, lbSentence, lbSentenceOne,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt,
    realize_pvOneT, realize_pvFuncT0, realize_pvFuncT1, realize_pvFuncT2, Term.realize,
    Sum.elim_inr] at hLB ⊢
  intro u D ⟨⟨hpow, hge⟩, hD⟩
  have hge0 := hle_n0 u hge
  obtain ⟨xs, _, hall⟩ := hLB u D ⟨⟨hpow, hge0⟩, hD⟩
  let z0 : M := Structure.funMap (pvId.onFunction (pvZero 0)) ![]
  have hz0_lt := hpos_m u hpow hge
  refine ⟨Structure.funMap (pvId.onFunction pvFramedGet) ![xs, z0], fun c hc => ?_⟩
  have hinst := hall z0 (by simpa [z0, Fin.snoc] using hz0_lt) c (by simpa [Fin.snoc] using hc)
  exact (realize_lbErrorMatrix_eq_iff V hV p q hq _ _ _ _ _ _ _ _ _ _ _ _
    (by simp [Fin.snoc]) (by simp [Fin.snoc])
    (by simp [realize_pvFuncT2, Fin.snoc, z0]) (by simp [Fin.snoc])).mp hinst

/-- Semantic unfolding of `lbErrorMatrix` in the standard model `ℕ`. -/
theorem realize_nat_lbErrorMatrix {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {p q : ℕ} (hq : 1 ≤ q) {α : Type} {m : ℕ}
    (uT dT w3T c2T : (PVLang 0).Term (α ⊕ Fin m)) (v : α → ℕ) (xs : Fin m → ℕ) :
    let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
    let u := uT.realize (Sum.elim v xs)
    let D := dT.realize (Sum.elim v xs)
    let w3 := w3T.realize (Sum.elim v xs)
    let c2 := c2T.realize (Sum.elim v xs)
    let x := unpair3_1 (codeToBits0 w3)
    let y := unpair3_2 (codeToBits0 w3)
    let z := unpair3_3 (codeToBits0 w3)
    let y' := unframe (codeToBits0 c2)
    let z' := unframe (dropFrame (codeToBits0 c2))
    (lbErrorMatrix V hV p q hq uT dT w3T c2T).Realize v xs ↔
      x.length = nOfU u ∧
      ((y.length = deltaSizeCap p q u ∧ z.length = coNondetWitLen (nOfU u) (codeToBits0 D) ∧
          V (x, y) = true ∧ evalCoNondetCode (codeToBits0 D) x z = false) ∨
       ((y'.length = deltaSizeCap p q u → V (x, y') = false) ∧
        (z'.length = coNondetWitLen (nOfU u) (codeToBits0 D) →
          evalCoNondetCode (codeToBits0 D) x z' = true))) := by
  let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
  simp only [lbErrorMatrix, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual, realize_pvZeroT, realize_pvOneT,
    realize_pvFuncT1, realize_pvFuncT2, realize_pvFuncT3, pv0_nat_fun_ps, pvZero_fn, pvOne_fn,
    pvNOfU_fn, pvDeltaSize_fn, pvCoNondetWitLen_fn, pvPair3First_fn, pvPair3Second_fn,
    pvPair3Third_fn, pvPair2First_fn, pvPair2Second_fn, pvCodeBitsLen_fn, pvVerifier_fn,
    pvEvalCoNondet_fn, codeToBits0_bitsToCode0]
  constructor
  · rintro ⟨hx, hdisj⟩
    refine ⟨hx, hdisj.imp ?_ ?_⟩
    · rintro ⟨⟨⟨hy, hz⟩, hVy⟩, hDz⟩
      refine ⟨hy, hz, ?_, ?_⟩
      · cases h : V (unpair3_1 (codeToBits0 (w3T.realize (Sum.elim v xs))),
            unpair3_2 (codeToBits0 (w3T.realize (Sum.elim v xs)))) <;> simp_all
      · cases h : evalCoNondetCode (codeToBits0 (dT.realize (Sum.elim v xs)))
            (unpair3_1 (codeToBits0 (w3T.realize (Sum.elim v xs))))
            (unpair3_3 (codeToBits0 (w3T.realize (Sum.elim v xs)))) <;> simp_all
    · rintro ⟨hVy, hDz⟩
      refine ⟨fun hy => ?_, fun hz => ?_⟩
      · have h0 := hVy hy
        cases h : V (unpair3_1 (codeToBits0 (w3T.realize (Sum.elim v xs))),
            unframe (codeToBits0 (c2T.realize (Sum.elim v xs)))) <;> simp_all
      · have h1 := hDz hz
        cases h : evalCoNondetCode (codeToBits0 (dT.realize (Sum.elim v xs)))
            (unpair3_1 (codeToBits0 (w3T.realize (Sum.elim v xs))))
            (unframe (dropFrame (codeToBits0 (c2T.realize (Sum.elim v xs))))) <;> simp_all
  · rintro ⟨hx, hdisj⟩
    refine ⟨hx, hdisj.imp ?_ ?_⟩
    · rintro ⟨hy, hz, hVy, hDz⟩; simp [hy, hz, hVy, hDz]
    · rintro ⟨hVy, hDz⟩
      exact ⟨fun hy => by simp [hVy hy], fun hz => by simp [hDz hz]⟩

private theorem finSnoc2_0 {α : Type*} (z : Fin 0 → α) (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) z a) b 0 = a := rfl
private theorem finSnoc2_1 {α : Type*} (z : Fin 0 → α) (a b : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) z a) b 1 = b := rfl
private theorem finSnoc3_0 {α : Type*} (z : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) z a) b) c 0 = a := rfl
private theorem finSnoc3_2 {α : Type*} (z : Fin 0 → α) (a b c : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) z a) b) c 2 = c := rfl
private theorem finSnoc4_0 {α : Type*} (z : Fin 0 → α) (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) z a) b) c) d 0 = a := rfl
private theorem finSnoc4_3 {α : Type*} (z : Fin 0 → α) (a b c d : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) z a) b) c) d 3 = d := rfl
private theorem finSnoc5_0 {α : Type*} (z : Fin 0 → α) (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) z a) b) c) d) e
      0 = a := rfl
private theorem finSnoc5_1 {α : Type*} (z : Fin 0 → α) (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) z a) b) c) d) e
      1 = b := rfl
private theorem finSnoc5_2 {α : Type*} (z : Fin 0 → α) (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) z a) b) c) d) e
      2 = c := rfl
private theorem finSnoc5_3 {α : Type*} (z : Fin 0 → α) (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) z a) b) c) d) e
      3 = d := rfl
private theorem finSnoc5_4 {α : Type*} (z : Fin 0 → α) (a b c d e : α) :
    Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α)
      (Fin.snoc (α := fun _ => α) (Fin.snoc (α := fun _ => α) z a) b) c) d) e
      4 = e := rfl

private theorem unfold_nat_lbSentence {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {p q n₀ : ℕ} (hq : 1 ≤ q)
    (hNat : @Sentence.Realize (PVLang 0) ℕ (pvNatStructure 0) (lbSentence V hV p q hq n₀))
    {u D : ℕ} (hpow : isPowTwoLen u = true) (hge : n₀ ≤ nOfU u)
    (hD : isCoNondetCode (nOfU u) (deltaSizeCap p q u) (codeToBits0 D) = true) :
    ∃ xs : ℕ,
      isDistinctTripleList (nOfU u) (avgErrCountOfU p q u) (codeToBits0 xs) = true ∧
      ∀ i < avgErrCountOfU p q u, ∀ c ≤ 2 ^ (4 * u.size + 8),
        let w3 := (unframeList (codeToBits0 xs)).getD i []
        let x := unpair3_1 w3
        let y := unpair3_2 w3
        let z := unpair3_3 w3
        let y' := unframe (codeToBits0 c)
        let z' := unframe (dropFrame (codeToBits0 c))
        x.length = nOfU u ∧
        ((y.length = deltaSizeCap p q u ∧ z.length = coNondetWitLen (nOfU u) (codeToBits0 D) ∧
            V (x, y) = true ∧ evalCoNondetCode (codeToBits0 D) x z = false) ∨
         ((y'.length = deltaSizeCap p q u → V (x, y') = false) ∧
          (z'.length = coNondetWitLen (nOfU u) (codeToBits0 D) →
            evalCoNondetCode (codeToBits0 D) x z' = true))) := by
  let _ : (PVLang 0).Structure ℕ := pvNatStructure 0
  simp only [Sentence.Realize, Formula.Realize, lbSentence, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdEqual, realize_pvLe, realize_pvLt, realize_pvOneT, realize_pvFuncT0,
    realize_pvFuncT1, realize_pvFuncT2, Term.realize, Sum.elim_inr, pv0_nat_rel_ps, pv0_nat_fun_ps,
    pvOne_fn, pvConstNat_fn, pvNOfU_fn, pvIsPowTwoLen_fn, pvIsCoNondetCode_fn,
    pvIsDistinctTripleList_fn, pvAvgErrCount_fn, pvCounterexBound_fn,
    finSnoc2_0, finSnoc2_1, finSnoc3_0, finSnoc3_2, finSnoc4_0, finSnoc4_3,
    finSnoc5_0, finSnoc5_4] at hNat
  obtain ⟨xs, hxs_ok, hall⟩ := hNat u D ⟨⟨by simp [hpow], hge⟩, by simp [hD]⟩
  refine ⟨xs, ?_, fun i hi c hc => ?_⟩
  · cases h : isDistinctTripleList (nOfU u) (avgErrCountOfU p q u) (codeToBits0 xs) <;> simp_all
  · have hmat := hall i ⟨Nat.le_of_lt hi, Nat.ne_of_lt hi⟩ c hc
    have hiff := realize_nat_lbErrorMatrix (p := p) (m := 5) hV hq
      (Term.var (Sum.inr 0)) (Term.var (Sum.inr 1))
      (pvFuncT pvId pvFramedGet ![Term.var (Sum.inr 2), Term.var (Sum.inr 3)])
      (Term.var (Sum.inr 4)) (@default (Empty → ℕ) Unique.instInhabited)
      (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc (default : Fin 0 → ℕ) u) D) xs) i) c)
    simpa only [realize_pvFuncT2, Term.realize, Sum.elim_inr, pv0_nat_fun_ps, pvFramedGet_fn,
      codeToBits0_bitsToCode0, finSnoc5_0, finSnoc5_1, finSnoc5_2, finSnoc5_3, finSnoc5_4] using
      hiff.mp hmat

/-- **Consequence 2 (`unprovability.tex:118`)**: If `ℕ ⊨ lbSentence V hV p q hq n₀` and `V` is a
verifier for `A` at witness length `deltaSizeBound p q N`, then every deterministic De Morgan
circuit `𝒟` on `N ≥ max n₀ 1` inputs of size `≤ deltaSizeBound p q N` agrees with `A` on at most
`2 ^ N / 2 + 2 ^ N / deltaSizeBound p q N` inputs. -/
theorem nat_models_lbSentence_avg_bound {A : Set (List Bool)} [DecidablePred (· ∈ A)]
    {V : List Bool × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair encBits encBits) encBool)
    {p q n₀ N : ℕ} (hp : 1 ≤ p) (hpq : p < q) (hN0 : n₀ ≤ N) (hN1 : 1 ≤ N)
    (hVspec : ∀ x : List Bool, x.length = N →
      (x ∈ A ↔ ∃ y : List Bool, y.length = deltaSizeBound p q N ∧ V (x, y) = true))
    (hNat : @Sentence.Realize (PVLang 0) ℕ (pvNatStructure 0)
      (lbSentence V hV p q (by omega) n₀))
    (𝒟 : Circuit Boolean.signature N 1) (h𝒟sz : 𝒟.size ≤ deltaSizeBound p q N) :
    Finset.card (Finset.univ.filter fun y : Fin N → Bool =>
      𝒟.eval interpretation y 0 = decide (List.ofFn y ∈ A)) ≤
      2 ^ N / 2 + 2 ^ N / deltaSizeBound p q N := by
  have hq : 1 ≤ q := by omega
  let u := unaryCode (2 ^ N)
  let D := bitsToCode0 (encCircuit 1 ⟨N + 0, 𝒟⟩)
  have hu_n : nOfU u = N := nOfU_unaryCode_two_pow N
  have hu_pow : isPowTwoLen u = true := isPowTwoLen_unaryCode_two_pow N
  have hu_s : deltaSizeCap p q u = deltaSizeBound p q N :=
    deltaSizeCap_unaryCode_two_pow hp (by omega) hq
  have hu_m : avgErrCountOfU p q u = avgErrCount p q N :=
    avgErrCountOfU_unaryCode_two_pow hp (by omega) hq
  have hD_ok : isCoNondetCode (nOfU u) (deltaSizeCap p q u) (codeToBits0 D) = true := by
    rw [hu_n, hu_s, codeToBits0_bitsToCode0, isCoNondetCode_eq_true_iff]
    exact ⟨0, Nat.zero_le _, 𝒟, h𝒟sz, rfl⟩
  have hD_L : coNondetWitLen (nOfU u) (codeToBits0 D) = 0 := by
    rw [hu_n, codeToBits0_bitsToCode0]
    exact coNondetWitLen_encCircuit (n := N) (L := 0) 𝒟
  obtain ⟨xs, hdist0, hall⟩ := unfold_nat_lbSentence hV hq hNat hu_pow (by omega) hD_ok
  rw [hu_n, hu_m] at hdist0
  obtain ⟨hcard_ent, hlen_x, hnodup_x⟩ := isDistinctTripleList_eq_true_iff.mp hdist0
  set entries := unframeList (codeToBits0 xs)
  let toFin (i : Fin (avgErrCount p q N)) : Fin N → Bool :=
    let x := unpair3_1 (entries.getD i.1 [])
    fun j => x.getD j.1 false
  have htoFin_ofFn : ∀ i : Fin (avgErrCount p q N),
      List.ofFn (toFin i) = unpair3_1 (entries.getD i.1 []) := by
    intro i
    have hmem : unpair3_1 (entries.getD i.1 []) ∈ entries.map unpair3_1 := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact List.mem_map_of_mem (List.getElem_mem _)
    have hxlen := hlen_x _ hmem
    apply List.ext_getElem (by rw [List.length_ofFn, hxlen])
    intro j hj1 hj2
    simp only [List.getElem_ofFn, toFin]
    rw [List.getD_eq_getElem _ _ (by omega)]
  have htoFin_inj : Function.Injective toFin := by
    intro i j hij
    have hEq : unpair3_1 (entries.getD i.1 []) = unpair3_1 (entries.getD j.1 []) := by
      rw [← htoFin_ofFn i, ← htoFin_ofFn j, hij]
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hEq
    have hidx : (entries.map unpair3_1)[i.1]'(by simp [hcard_ent]) =
        (entries.map unpair3_1)[j.1]'(by simp [hcard_ent]) := by
      simpa [List.getElem_map] using hEq
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup_x).mp hidx)
  have htoFin_dis : ∀ i : Fin (avgErrCount p q N),
      𝒟.eval interpretation (toFin i) 0 ≠ decide (List.ofFn (toFin i) ∈ A) := by
    intro i
    set x := unpair3_1 (entries.getD i.1 [])
    have hx_eq : List.ofFn (toFin i) = x := htoFin_ofFn i
    have hx_len : x.length = N := by rw [← hx_eq, List.length_ofFn]
    have hEvD : evalCoNondetCode (codeToBits0 D) x [] = 𝒟.eval interpretation (toFin i) 0 := by
      rw [codeToBits0_bitsToCode0]
      have h1 := evalCoNondetCode_encCircuit (n := N) (L := 0) 𝒟 x [] hx_len rfl
      rw [h1]
      congr 1
      funext k
      have hk : k = Fin.castAdd 0 k := rfl
      rw [hk, Fin.append_left]
      simp only [toFin]
      exact (List.getD_eq_getElem _ _ (by omega)).symm
    have hcb : ∀ y' : List Bool, y'.length ≤ deltaSizeBound p q N →
        bitsToCode0 (frame y' ++ frame []) ≤ 2 ^ (4 * u.size + 8) := by
      intro y' hy'
      have h1 : bitsToCode0 (frame y' ++ frame []) <
          2 ^ (bitsToCode0 (frame y' ++ frame [])).size := Nat.lt_size_self _
      have h2 : (bitsToCode0 (frame y' ++ frame [])).size ≤ 4 * u.size + 8 := by
        have hs1 := bitsToCode0_size_le (frame y' ++ frame [])
        have hs2 : (frame y' ++ frame []).length = 2 * y'.length + 2 := by simp [length_frame]
        have hs3 : deltaSizeBound p q N ≤ u.size := by
          rw [unaryCode_size]; exact deltaSizeBound_le_two_pow hp (by omega) hq
        omega
      exact le_of_lt (lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) h2))
    have hstep := fun c (hc : c ≤ 2 ^ (4 * u.size + 8)) => hall i.1 (by omega) c hc
    have hstep0 := hstep (bitsToCode0 (frame [] ++ frame [])) (hcb [] (Nat.zero_le _))
    rw [hu_s, hD_L] at hstep0
    rcases hstep0.2 with ⟨hy_len, hz_len, hVy_t, hDz_f⟩ | ⟨_, hDz1⟩
    · rw [List.eq_nil_of_length_eq_zero hz_len] at hDz_f
      have hxA : x ∈ A := (hVspec x hx_len).mpr ⟨_, hy_len, hVy_t⟩
      rw [hx_eq, ← hEvD, hDz_f, decide_eq_true hxA]
      decide
    · have hD_true : evalCoNondetCode (codeToBits0 D) x [] = true := by
        have huf : unframe (dropFrame (codeToBits0 (bitsToCode0 (frame [] ++ frame [])))) = [] := by
          rw [codeToBits0_bitsToCode0, dropFrame_frame_append]; decide
        have h1 := hDz1 (by rw [huf]; rfl)
        rwa [huf] at h1
      have hxNotA : x ∉ A := by
        intro hxA
        obtain ⟨y', hy'_len, hVy'⟩ := (hVspec x hx_len).mp hxA
        have hst := (hstep (bitsToCode0 (frame y' ++ frame [])) (hcb y' hy'_len.le)).2
        rw [hu_s, hD_L] at hst
        rcases hst with ⟨_, hz_len, _, hDz⟩ | ⟨hVy0, _⟩
        · rw [List.eq_nil_of_length_eq_zero hz_len, hD_true] at hDz; cases hDz
        · have h0 := hVy0 (by simpa [codeToBits0_bitsToCode0, unframe_frame_append] using hy'_len)
          rw [codeToBits0_bitsToCode0, unframe_frame_append, hVy'] at h0; cases h0
      rw [hx_eq, ← hEvD, hD_true, decide_eq_false hxNotA]
      decide
  let agree := Finset.univ.filter fun y : Fin N → Bool =>
    𝒟.eval interpretation y 0 = decide (List.ofFn y ∈ A)
  let disagree := Finset.univ.filter fun y : Fin N → Bool =>
    𝒟.eval interpretation y 0 ≠ decide (List.ofFn y ∈ A)
  have hdis_card : avgErrCount p q N ≤ disagree.card := by
    have hsub : (Finset.univ.image toFin) ⊆ disagree := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, htoFin_dis i⟩
    have himg : (Finset.univ.image toFin).card = avgErrCount p q N := by
      rw [Finset.card_image_of_injective _ htoFin_inj, Finset.card_fin]
    rw [← himg]
    exact Finset.card_le_card hsub
  have hpart : agree.card + disagree.card = 2 ^ N := by
    have hdisj : Disjoint agree disagree := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      exact (Finset.mem_filter.mp hy2).2 (Finset.mem_filter.mp hy1).2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hunion : agree ∪ disagree = Finset.univ := by
      ext y; simp only [agree, disagree, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact Classical.em _
    rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h2even : 2 ^ N / 2 + 2 ^ N / 2 = 2 ^ N := by
    have hpow : 2 ^ N = 2 * 2 ^ (N - 1) := by
      cases N with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    omega
  change agree.card ≤ _
  rcases Nat.eq_zero_or_pos (floorRoot q (N ^ p)) with h0 | hpos
  · have hs1 : deltaSizeBound p q N = 1 := by simp [deltaSizeBound, h0]
    rw [hs1, Nat.div_one]
    omega
  · have h2le : 2 ≤ deltaSizeBound p q N :=
      le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hpos)
    have hdiv_le : 2 ^ N / deltaSizeBound p q N ≤ 2 ^ N / 2 :=
      Nat.div_le_div_left h2le (by norm_num)
    simp only [avgErrCount] at hdis_card
    omega


end Papers.arxiv_2602_19934
