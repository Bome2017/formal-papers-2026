module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sajjad Akherati, Xinmiao Zhang,
   "Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption
   and Hardware Accelerator", arXiv:2605.17222, https://arxiv.org/abs/2605.17222. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_17222.RNSCKKS
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conflict-Free Bit-Reversed NTT Automorphism Permutation and PE Operating Modes

This module formalizes Section V of Sajjad Akherati and Xinmiao Zhang,
*Triple-Hoisted Baby-Step Giant-Step Linear Transformation over CKKS Homomorphic Encryption
and Hardware Accelerator* (`arXiv:2605.17222`, `main.tex`):

- `k`-bit reversal `bitrev` with full semantic API (`< 2^k`, bit-level characterization,
  involution, bijection on `Fin (2^k)`, and block-address split lemma).
- Negacyclic NTT evaluation `negacyclicNTT` on `NegacyclicRing N R` and exact correspondence
  with the NTT-domain automorphism index map `autoIdx` (Eq. (5), line 633).
- Multi-bank bit-reversed address decomposition (line 639), verification of Eq. (6) line 1
  (line 646), compiling counterexample to the carry-dropped Eq. (6) line 2 (line 647), and
  exact carry-corrected Eq. (6) decomposition.
- Formal proof (following the paper's proof by contradiction, lines 653–667) that the
  destination memory bank `f'` depends solely on the source bank `f` and forms a bijection on
  `Fin dp`, guaranteeing bank-conflict-free in-place permutation using `dp` `dp`-to-1 multiplexers.
- Algebraic specification of all six Processing Element (PE) modes (lines 586–587) and exact
  NTT/INTT butterfly invertibility.
-/

public section

namespace Papers.arxiv_2605_17222

open Polynomial

/-! ### Bit-Reversal Arithmetic (`bitrev`, lines 635–665) -/

/-- Reverses the `k` least significant bits of a natural number `x` (Section V, line 635). -/
public def bitrev : ℕ → ℕ → ℕ
  | _, 0 => 0
  | x, k + 1 => (x % 2) * 2 ^ k + bitrev (x / 2) k

@[simp]
theorem bitrev_zero (x : ℕ) : bitrev x 0 = 0 := by rw [bitrev]

theorem bitrev_succ (x k : ℕ) : bitrev x (k + 1) = (x % 2) * 2 ^ k + bitrev (x / 2) k := by
  rw [bitrev]

/-- Paper example (Section V, line 635): `bitrev(1, 3) = bitrev('001', 3) = '100' = 4`. -/
theorem bitrev_example_1_3 : bitrev 1 3 = 4 := by decide

/-- `bitrev x k` is strictly less than `2 ^ k`. -/
theorem bitrev_lt (x k : ℕ) : bitrev x k < 2 ^ k := by
  induction k generalizing x with
  | zero => simp [bitrev]
  | succ k ih =>
    rw [bitrev_succ, pow_succ']
    have h1 : x % 2 ≤ 1 := by omega
    have h2 : bitrev (x / 2) k < 2 ^ k := ih (x / 2)
    have h3 : (x % 2) * 2 ^ k ≤ 2 ^ k := by
      rcases Nat.mod_two_eq_zero_or_one x with hm | hm <;> simp [hm]
    omega

private theorem testBit_add_mul_two_pow {a b k j : ℕ} (hb : b < 2 ^ k) :
    (a * 2 ^ k + b).testBit j = if j < k then b.testBit j else a.testBit (j - k) := by
  by_cases hj : j < k
  · simp only [hj, ↓reduceIte]
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ k = 2 ^ j * 2 ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hj.le]
    have hdiv : (a * 2 ^ k + b) / 2 ^ j = a * 2 ^ (k - j) + b / 2 ^ j := by
      have hre : a * 2 ^ k + b = 2 ^ j * (a * 2 ^ (k - j)) + b := by rw [hpow]; ring
      rw [hre, Nat.mul_add_div (Nat.two_pow_pos j)]
    rw [hdiv]
    have heven : 2 ∣ a * 2 ^ (k - j) := by
      have hge : 1 ≤ k - j := by omega
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hge
      rw [hm, pow_succ]
      exact ⟨a * 2 ^ m, by ring⟩
    obtain ⟨c, hc⟩ := heven
    rw [hc]
    simp
  · simp only [hj, ↓reduceIte]
    have hle : k ≤ j := Nat.le_of_not_lt hj
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
      rw [← pow_add, Nat.add_sub_of_le hle]
    rw [hpow, ← Nat.div_div_eq_div_mul, mul_comm a (2 ^ k),
      Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, add_zero]

/-- Bit-level characterization of `bitrev`: bit `j` of `bitrev x k` equals bit `k - 1 - j`
of `x` when `j < k`, and `false` otherwise. -/
theorem bitrev_testBit (x k j : ℕ) :
    (bitrev x k).testBit j = (decide (j < k) && x.testBit (k - 1 - j)) := by
  induction k generalizing x j with
  | zero => simp [bitrev]
  | succ k ih =>
    rw [bitrev_succ]
    rw [testBit_add_mul_two_pow (bitrev_lt (x / 2) k)]
    by_cases hjk : j < k
    · have hjlt : j < k + 1 := by omega
      simp only [hjk, hjlt, ↓reduceIte, decide_true, Bool.true_and]
      rw [ih (x / 2) j]
      simp only [hjk, decide_true, Bool.true_and]
      rw [Nat.testBit_div_two]
      congr 1
      omega
    · by_cases hjeq : j = k
      · subst hjeq
        have hzero : j + 1 - 1 - j = 0 := by omega
        simp only [lt_self_iff_false, ↓reduceIte, Nat.sub_self, lt_add_iff_pos_right,
          zero_lt_one, decide_true, Bool.true_and, hzero]
        rw [Nat.testBit_zero, Nat.testBit_zero]
        simp
      · have hgt : ¬ j < k + 1 := by omega
        have hpos : 1 ≤ j - k := by omega
        have hlt : x % 2 < 2 ^ (j - k) := by
          have : 2 ^ 1 ≤ 2 ^ (j - k) := Nat.pow_le_pow_right (by omega) hpos
          omega
        simp only [hjk, hgt, ↓reduceIte, decide_false, Bool.false_and]
        exact Nat.testBit_eq_false_of_lt hlt

/-- `bitrev` is an involution on `{x | x < 2 ^ k}`. -/
theorem bitrev_involutive {x k : ℕ} (hx : x < 2 ^ k) : bitrev (bitrev x k) k = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bitrev_testBit]
  by_cases hj : j < k
  · have hrev : k - 1 - j < k := by omega
    simp only [hj, decide_true, Bool.true_and, bitrev_testBit, hrev]
    congr 1
    omega
  · simp only [hj, decide_false, Bool.false_and]
    have hlt : x < 2 ^ j := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    exact (Nat.testBit_eq_false_of_lt hlt).symm

/-- `bitrev` is injective on `{x | x < 2 ^ k}`. -/
theorem bitrev_injOn {x y k : ℕ} (hx : x < 2 ^ k) (hy : y < 2 ^ k)
    (h : bitrev x k = bitrev y k) : x = y := by
  rw [← bitrev_involutive hx, ← bitrev_involutive hy, h]

/-- Bit-reversal permutation on `Fin (2 ^ k)`. -/
public def bitrevPerm (k : ℕ) : Equiv.Perm (Fin (2 ^ k)) where
  toFun i := ⟨bitrev i.val k, bitrev_lt i.val k⟩
  invFun i := ⟨bitrev i.val k, bitrev_lt i.val k⟩
  left_inv i := Fin.ext (bitrev_involutive i.isLt)
  right_inv i := Fin.ext (bitrev_involutive i.isLt)

/-- Block-splitting identity for `bitrev`: reversing a `(d + m)`-bit number `a * 2^m + b`
places `bitrev b m` in the top `m` bits and `bitrev a d` in the bottom `d` bits. -/
theorem bitrev_split {a b d m : ℕ} (hb : b < 2 ^ m) :
    bitrev (a * 2 ^ m + b) (d + m) = bitrev b m * 2 ^ d + bitrev a d := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [bitrev_testBit, testBit_add_mul_two_pow (bitrev_lt a d)]
  by_cases hjd : j < d
  · have hjdm : j < d + m := by omega
    have hnotm : ¬ (d + m - 1 - j < m) := by omega
    simp only [hjd, hjdm, ↓reduceIte, decide_true, Bool.true_and, bitrev_testBit]
    rw [testBit_add_mul_two_pow hb]
    simp only [hnotm, ↓reduceIte]
    congr 1
    omega
  · by_cases hjdm : j < d + m
    · have hltm : d + m - 1 - j < m := by omega
      have hjm : j - d < m := by omega
      simp only [hjd, hjdm, hjm, ↓reduceIte, decide_true, Bool.true_and, bitrev_testBit]
      rw [testBit_add_mul_two_pow hb]
      simp only [hltm, ↓reduceIte]
      congr 1
      omega
    · have hnotjm : ¬ (j - d < m) := by omega
      simp only [hjd, hjdm, hnotjm, ↓reduceIte, decide_false, Bool.false_and, bitrev_testBit]

/-! ### NTT-Domain Automorphism Permutation `autoIdx` (Eq. (5), lines 631–635) -/

/-- The NTT-domain automorphism index map (Eq. (5), line 633):
`j = ((g_r * (2i + 1) mod 2N) - 1) / 2`. -/
public def autoIdx (N g_r i : ℕ) : ℕ :=
  ((g_r * (2 * i + 1)) % (2 * N) - 1) / 2

/-- For odd `g_r` and `N > 0`, `autoIdx` equals `(g_r * i + (g_r - 1) / 2) % N`. -/
theorem autoIdx_eq_mod {N g_r : ℕ} (hN : 0 < N) (hg : Odd g_r) (i : ℕ) :
    autoIdx N g_r i = (g_r * i + (g_r - 1) / 2) % N := by
  obtain ⟨m, rfl⟩ := hg
  unfold autoIdx
  have hsub : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hsub]
  set t := (2 * m + 1) * i + m
  have hexp : (2 * m + 1) * (2 * i + 1) = 2 * t + 1 := by dsimp [t]; ring
  rw [hexp]
  have hmod : (2 * t + 1) % (2 * N) = 2 * (t % N) + 1 := by
    have hdiv : 2 * t + 1 = (2 * N) * (t / N) + (2 * (t % N) + 1) := by
      calc 2 * t + 1 = 2 * (N * (t / N) + t % N) + 1 := by rw [Nat.div_add_mod]
        _ = (2 * N) * (t / N) + (2 * (t % N) + 1) := by ring
    have hlt : 2 * (t % N) + 1 < 2 * N := by
      have := Nat.mod_lt t hN
      omega
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  rw [hmod]
  omega

/-- `autoIdx N g_r i < N` for `N > 0` and odd `g_r`. -/
theorem autoIdx_lt {N g_r : ℕ} (hN : 0 < N) (hg : Odd g_r) (i : ℕ) :
    autoIdx N g_r i < N := by
  rw [autoIdx_eq_mod hN hg]
  exact Nat.mod_lt _ hN

/-- Exact congruence `2 * autoIdx N g_r i + 1 = (g_r * (2 * i + 1)) % (2 * N)`. -/
theorem two_mul_autoIdx_add_one {N g_r : ℕ} (hN : 0 < N) (hg : Odd g_r) (i : ℕ) :
    2 * autoIdx N g_r i + 1 = (g_r * (2 * i + 1)) % (2 * N) := by
  obtain ⟨m, rfl⟩ := hg
  rw [autoIdx_eq_mod hN ⟨m, rfl⟩]
  have hsub : (2 * m + 1 - 1) / 2 = m := by omega
  rw [hsub]
  set t := (2 * m + 1) * i + m
  have hexp : (2 * m + 1) * (2 * i + 1) = 2 * t + 1 := by dsimp [t]; ring
  rw [hexp]
  have hdiv : 2 * t + 1 = (2 * N) * (t / N) + (2 * (t % N) + 1) := by
    calc 2 * t + 1 = 2 * (N * (t / N) + t % N) + 1 := by rw [Nat.div_add_mod]
      _ = (2 * N) * (t / N) + (2 * (t % N) + 1) := by ring
  have hlt : 2 * (t % N) + 1 < 2 * N := by
    have := Nat.mod_lt t hN
    omega
  rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- `autoIdx N g_r` is injective on `Fin N` whenever `g_r` is coprime to `2N`. -/
theorem autoIdx_injective {N g_r : ℕ} (hN : 0 < N) (hcop : Nat.Coprime g_r (2 * N)) :
    Function.Injective fun i : Fin N ↦
      (⟨autoIdx N g_r i.val, autoIdx_lt hN (odd_of_coprime_two_mul hcop) i.val⟩ : Fin N) := by
  have hg : Odd g_r := odd_of_coprime_two_mul hcop
  have hcopN : Nat.Coprime g_r N := hcop.coprime_dvd_right (dvd_mul_left N 2)
  intro i₁ i₂ heq
  have hval : autoIdx N g_r i₁.val = autoIdx N g_r i₂.val := congrArg Fin.val heq
  rw [autoIdx_eq_mod hN hg, autoIdx_eq_mod hN hg] at hval
  have hmod : g_r * i₁.val + (g_r - 1) / 2 ≡ g_r * i₂.val + (g_r - 1) / 2 [MOD N] := hval
  have hmul : g_r * i₁.val ≡ g_r * i₂.val [MOD N] := Nat.ModEq.add_right_cancel' _ hmod
  have hi : i₁.val ≡ i₂.val [MOD N] := Nat.ModEq.cancel_left_of_coprime hcopN.symm hmul
  rw [Nat.ModEq, Nat.mod_eq_of_lt i₁.isLt, Nat.mod_eq_of_lt i₂.isLt] at hi
  exact Fin.ext hi

/-- Bijective NTT-domain automorphism permutation `Fin N ≃ Fin N` (line 635). -/
public noncomputable def autoIdxPerm (N g_r : ℕ) (hN : 0 < N) (hcop : Nat.Coprime g_r (2 * N)) :
    Equiv.Perm (Fin N) :=
  Equiv.ofBijective
    (fun i : Fin N ↦ ⟨autoIdx N g_r i.val, autoIdx_lt hN (odd_of_coprime_two_mul hcop) i.val⟩)
    (Finite.injective_iff_bijective.mp (autoIdx_injective hN hcop))

/-- Negacyclic NTT evaluation at primitive `2N`-th root of unity `ζ` (`ζ ^ N = -1`):
evaluates `P ∈ R[x] / (x^N + 1)` at `ζ^(2i + 1)`. -/
public noncomputable def negacyclicNTT (N : ℕ) {R : Type*} [CommRing R]
    (ζ : R) (hζ : ζ ^ N = -1) (i : Fin N) : NegacyclicRing N R →+* R :=
  AdjoinRoot.lift (RingHom.id R) (ζ ^ (2 * i.val + 1)) (by
    rw [eval₂_negacyclicPoly, ← pow_mul, mul_comm, pow_mul, hζ,
      (show Odd (2 * i.val + 1) from ⟨i.val, rfl⟩).neg_one_pow]
    ring)

/-- **NTT-Domain Automorphism Correspondence Theorem** (Eq. (2) ↔ Eq. (5), lines 631–635):
applying the polynomial automorphism `φ_{g_r} : P(x) ↦ P(x^{g_r}) mod (x^N + 1)` corresponds
in the negacyclic NTT domain to permuting evaluation coordinates by `autoIdx`:
`NTT(φ_{g_r}(P))_i = NTT(P)_{autoIdx(N, g_r, i)}`. -/
theorem ntt_negacyclicAuto (N : ℕ) (hN : 0 < N) {R : Type*} [CommRing R]
    (ζ : R) (hζ : ζ ^ N = -1) (g_r : ℕ) (hg : Odd g_r) (i : Fin N)
    (P : NegacyclicRing N R) :
    negacyclicNTT N ζ hζ i (negacyclicAutoEnd N R g_r hg P) =
      negacyclicNTT N ζ hζ ⟨autoIdx N g_r i.val, autoIdx_lt hN hg i.val⟩ P := by
  have hhom : (negacyclicNTT N ζ hζ i).comp (negacyclicAutoEnd N R g_r hg) =
      negacyclicNTT N ζ hζ ⟨autoIdx N g_r i.val, autoIdx_lt hN hg i.val⟩ := by
    apply AdjoinRoot.ringHom_ext
    · ext r
      simp only [RingHom.comp_apply, negacyclicAutoEnd_of, negacyclicNTT, AdjoinRoot.lift_of]
    · simp only [RingHom.comp_apply, negacyclicAutoEnd_root, map_pow, negacyclicNTT,
        AdjoinRoot.lift_root, ← pow_mul]
      have hζ2N : ζ ^ (2 * N) = 1 := by
        rw [mul_comm, pow_mul, hζ]; norm_num
      have hmod : ∀ n : ℕ, ζ ^ n = ζ ^ (n % (2 * N)) := by
        intro n
        conv_lhs => rw [← Nat.div_add_mod n (2 * N)]
        rw [pow_add, pow_mul, hζ2N, one_pow, one_mul]
      rw [hmod ((2 * i.val + 1) * g_r), mul_comm (2 * i.val + 1) g_r,
        ← two_mul_autoIdx_add_one hN hg i.val]
  exact congrArg (fun f ↦ f P) hhom

/-! ### Bit-Reversed Multi-Bank Address Decomposition and Conflict-Free Routing (lines 635–667) -/

/-- `k_f = bitrev(f, d)` (bottom `d` bits of `idx`, line 642). -/
public def bankBitRev (d f : ℕ) : ℕ := bitrev f d

/-- `j_f = bitrev(n_f, k - d) mod 2^(k - 2d)` (middle `k - 2d` bits of `idx`, line 642). -/
public def addrMidBits (k d n_f : ℕ) : ℕ := bitrev n_f (k - d) % 2 ^ (k - 2 * d)

/-- `i_f = bitrev(n_f, k - d) / 2^(k - 2d)` (top `d` bits of `idx`, line 642). -/
public def addrHighBits (k d n_f : ℕ) : ℕ := bitrev n_f (k - d) / 2 ^ (k - 2 * d)

/-- **Bit-Reversed Polynomial Index Decomposition** (Section V, line 639):
for `N = 2^k`, `dp = 2^d` with `2d ≤ k`, bank `f < dp`, and address `n_f < N / dp`:
`bitrev(f * (N / dp) + n_f, k) = i_f * (N / dp) + j_f * dp + k_f`. -/
theorem bitrev_addr_decomp {k d f n_f : ℕ} (hdk : 2 * d ≤ k)
    (hn : n_f < 2 ^ (k - d)) :
    bitrev (f * 2 ^ (k - d) + n_f) k =
      addrHighBits k d n_f * 2 ^ (k - d) + addrMidBits k d n_f * 2 ^ d + bankBitRev d f := by
  have hk : d + (k - d) = k := by omega
  have hsplit := bitrev_split (a := f) (b := n_f) (d := d) (m := k - d) hn
  rw [hk] at hsplit
  rw [hsplit]
  unfold addrHighBits addrMidBits bankBitRev
  have hdiv := Nat.div_add_mod (bitrev n_f (k - d)) (2 ^ (k - 2 * d))
  have hpow : 2 ^ (k - 2 * d) * 2 ^ d = 2 ^ (k - d) := by
    rw [← pow_add]; congr 1; omega
  calc bitrev n_f (k - d) * 2 ^ d + bitrev f d
      = (2 ^ (k - 2 * d) * (bitrev n_f (k - d) / 2 ^ (k - 2 * d)) +
          bitrev n_f (k - d) % 2 ^ (k - 2 * d)) * 2 ^ d + bitrev f d := by rw [hdiv]
    _ = (bitrev n_f (k - d) / 2 ^ (k - 2 * d)) * (2 ^ (k - 2 * d) * 2 ^ d) +
          (bitrev n_f (k - d) % 2 ^ (k - 2 * d)) * 2 ^ d + bitrev f d := by ring
    _ = (bitrev n_f (k - d) / 2 ^ (k - 2 * d)) * 2 ^ (k - d) +
          (bitrev n_f (k - d) % 2 ^ (k - 2 * d)) * 2 ^ d + bitrev f d := by rw [hpow]

/-- Low `d` bits `v_f = (g_r * k_f + (g_r - 1)/2) mod dp` (Section V, line 651). -/
public def permV (d g_r f : ℕ) : ℕ :=
  (g_r * bankBitRev d f + (g_r - 1) / 2) % 2 ^ d

/-- Middle `k - 2d` bits `u_f` of `g_r * k_f + (g_r - 1)/2` (Section V, line 651). -/
public def permU (k d g_r f : ℕ) : ℕ :=
  ((g_r * bankBitRev d f + (g_r - 1) / 2) / 2 ^ d) % 2 ^ (k - 2 * d)

/-- Remaining high bits `t_f` of `g_r * k_f + (g_r - 1)/2` (Section V, line 651). -/
public def permT (k d g_r f : ℕ) : ℕ :=
  (g_r * bankBitRev d f + (g_r - 1) / 2) / 2 ^ (k - d)

/-- Exact bit-field reconstruction `g_r * k_f + (g_r - 1)/2 = t_f * (N / dp) + u_f * dp + v_f`
(Section V, line 651). -/
theorem perm_tuv_identity {k d g_r f : ℕ} (hdk : 2 * d ≤ k) :
    g_r * bankBitRev d f + (g_r - 1) / 2 =
      permT k d g_r f * 2 ^ (k - d) + permU k d g_r f * 2 ^ d + permV d g_r f := by
  unfold permT permU permV
  set s := g_r * bankBitRev d f + (g_r - 1) / 2
  have h1 := Nat.div_add_mod s (2 ^ d)
  have h2 := Nat.div_add_mod (s / 2 ^ d) (2 ^ (k - 2 * d))
  have hdiv : (s / 2 ^ d) / 2 ^ (k - 2 * d) = s / 2 ^ (k - d) := by
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    congr 2; omega
  have hpow : 2 ^ (k - 2 * d) * 2 ^ d = 2 ^ (k - d) := by
    rw [← pow_add]; congr 1; omega
  rw [hdiv] at h2
  have hstep : 2 ^ d * (s / 2 ^ d) =
      2 ^ d * (2 ^ (k - 2 * d) * (s / 2 ^ (k - d)) + (s / 2 ^ d) % 2 ^ (k - 2 * d)) :=
    congrArg (2 ^ d * ·) h2.symm
  calc s = 2 ^ d * (s / 2 ^ d) + s % 2 ^ d := h1.symm
    _ = 2 ^ d * (2 ^ (k - 2 * d) * (s / 2 ^ (k - d)) + (s / 2 ^ d) % 2 ^ (k - 2 * d)) +
          s % 2 ^ d := by rw [hstep]
    _ = (s / 2 ^ (k - d)) * (2 ^ (k - 2 * d) * 2 ^ d) +
          ((s / 2 ^ d) % 2 ^ (k - 2 * d)) * 2 ^ d + s % 2 ^ d := by ring
    _ = (s / 2 ^ (k - d)) * 2 ^ (k - d) +
          ((s / 2 ^ d) % 2 ^ (k - 2 * d)) * 2 ^ d + s % 2 ^ d := by rw [hpow]

/-- Verification of Eq. (6) line 1 (line 646):
`idx' = [[g_r i_f]_{dp} (N/dp) + [g_r j_f]_{N/dp} dp + g_r k_f + (g_r - 1)/2]_N`. -/
theorem eq_perm2_line1 {k d g_r i_f j_f k_f : ℕ} (hdk : 2 * d ≤ k) (hg : Odd g_r) :
    autoIdx (2 ^ k) g_r (i_f * 2 ^ (k - d) + j_f * 2 ^ d + k_f) =
      ((g_r * i_f) % 2 ^ d * 2 ^ (k - d) +
        (g_r * j_f) % 2 ^ (k - d) * 2 ^ d +
        (g_r * k_f + (g_r - 1) / 2)) % 2 ^ k := by
  rw [autoIdx_eq_mod (by positivity) hg]
  have h1 : 2 ^ k = 2 ^ d * 2 ^ (k - d) := by rw [← pow_add]; congr 1; omega
  have h2 : 2 ^ k = 2 ^ (k - d) * 2 ^ d := by rw [← pow_add]; congr 1; omega
  have hmod1 : (g_r * i_f) % 2 ^ d * 2 ^ (k - d) ≡ g_r * i_f * 2 ^ (k - d) [MOD 2 ^ k] := by
    rw [h1, Nat.ModEq]
    have hd := Nat.div_add_mod (g_r * i_f) (2 ^ d)
    have : g_r * i_f * 2 ^ (k - d) =
        (2 ^ d * 2 ^ (k - d)) * (g_r * i_f / 2 ^ d) + (g_r * i_f) % 2 ^ d * 2 ^ (k - d) := by
      calc g_r * i_f * 2 ^ (k - d)
          = (2 ^ d * (g_r * i_f / 2 ^ d) + (g_r * i_f) % 2 ^ d) * 2 ^ (k - d) := by rw [hd]
        _ = (2 ^ d * 2 ^ (k - d)) * (g_r * i_f / 2 ^ d) +
              (g_r * i_f) % 2 ^ d * 2 ^ (k - d) := by ring
    rw [this, Nat.mul_add_mod]
  have hmod2 : (g_r * j_f) % 2 ^ (k - d) * 2 ^ d ≡ g_r * j_f * 2 ^ d [MOD 2 ^ k] := by
    rw [h2, Nat.ModEq]
    have hd := Nat.div_add_mod (g_r * j_f) (2 ^ (k - d))
    have : g_r * j_f * 2 ^ d =
        (2 ^ (k - d) * 2 ^ d) * (g_r * j_f / 2 ^ (k - d)) +
          (g_r * j_f) % 2 ^ (k - d) * 2 ^ d := by
      calc g_r * j_f * 2 ^ d
          = (2 ^ (k - d) * (g_r * j_f / 2 ^ (k - d)) + (g_r * j_f) % 2 ^ (k - d)) * 2 ^ d := by
            rw [hd]
        _ = (2 ^ (k - d) * 2 ^ d) * (g_r * j_f / 2 ^ (k - d)) +
              (g_r * j_f) % 2 ^ (k - d) * 2 ^ d := by ring
    rw [this, Nat.mul_add_mod]
  have hsum : (g_r * i_f) % 2 ^ d * 2 ^ (k - d) + (g_r * j_f) % 2 ^ (k - d) * 2 ^ d +
      (g_r * k_f + (g_r - 1) / 2) ≡
      g_r * (i_f * 2 ^ (k - d) + j_f * 2 ^ d + k_f) + (g_r - 1) / 2 [MOD 2 ^ k] := by
    have hcomb := (hmod1.add hmod2).add_right (g_r * k_f + (g_r - 1) / 2)
    have hring : g_r * i_f * 2 ^ (k - d) + g_r * j_f * 2 ^ d + (g_r * k_f + (g_r - 1) / 2) =
        g_r * (i_f * 2 ^ (k - d) + j_f * 2 ^ d + k_f) + (g_r - 1) / 2 := by ring
    rwa [hring] at hcomb
  exact hsum.symm

/-- **Formalization Note Counterexample (Eq. (6) line 2, line 647)**:
For `N = 16` (`k = 4`), `dp = 2` (`d = 1`), `g_r = 5`, `i_f = 1`, `j_f = 1`, `k_f = 0`
(`f = 0`, `n_f = 3`, `idx = 10`, `v_f = 0`, `u_f = 1`, `t_f = 0`), the literal Eq. (6) line 2
formula `[g_r i_f + t_f]_{dp} (N/dp) + [g_r j_f + u_f]_{N/dp} dp + v_f` evaluates to `20`,
whereas `idx' = autoIdx 16 5 10 = 4` (omitting the carry from `g_r j_f + u_f` and using
modulus `N/dp = 8` instead of `N/dp^2 = 4`). -/
theorem eq_perm2_line2_counterexample :
    let k := 4
    let d := 1
    let g_r := 5
    let i_f := 1
    let j_f := 1
    let f := 0
    let idx := i_f * 2 ^ (k - d) + j_f * 2 ^ d + bankBitRev d f
    let literalRHS :=
      (g_r * i_f + permT k d g_r f) % 2 ^ d * 2 ^ (k - d) +
        (g_r * j_f + permU k d g_r f) % 2 ^ (k - d) * 2 ^ d + permV d g_r f
    autoIdx (2 ^ k) g_r idx = 4 ∧ literalRHS = 20 ∧ autoIdx (2 ^ k) g_r idx ≠ literalRHS := by
  decide

/-- Carry-repaired middle field `j'_f = (g_r * j_f + u_f) mod (N / dp^2)` of `idx'`. -/
public def permJ' (k d g_r f n_f : ℕ) : ℕ :=
  (g_r * addrMidBits k d n_f + permU k d g_r f) % 2 ^ (k - 2 * d)

/-- Carry-repaired high field
`i'_f = (g_r * i_f + t_f + (g_r * j_f + u_f) / (N / dp^2)) mod dp` of `idx'`. -/
public def permI' (k d g_r f n_f : ℕ) : ℕ :=
  (g_r * addrHighBits k d n_f + permT k d g_r f +
    (g_r * addrMidBits k d n_f + permU k d g_r f) / 2 ^ (k - 2 * d)) % 2 ^ d

/-- **Carry-Repaired Eq. (6) Exact Decomposition** (Section V, lines 643–651):
for `2d ≤ k`, odd `g_r`, `f < 2^d`, `n_f < 2^(k - d)`, the mapped polynomial index `idx'`
decomposes with non-overlapping bit fields `i'_f < dp`, `j'_f < N / dp^2`, `k'_f = v_f < dp` as
`idx' = i'_f * (N / dp) + j'_f * dp + v_f`. -/
theorem eq_perm2_repaired {k d g_r f n_f : ℕ} (hdk : 2 * d ≤ k) (hg : Odd g_r)
    (hn : n_f < 2 ^ (k - d)) :
    autoIdx (2 ^ k) g_r (bitrev (f * 2 ^ (k - d) + n_f) k) =
      permI' k d g_r f n_f * 2 ^ (k - d) + permJ' k d g_r f n_f * 2 ^ d + permV d g_r f := by
  rw [bitrev_addr_decomp hdk hn, autoIdx_eq_mod (by positivity) hg]
  have hlin : g_r * (addrHighBits k d n_f * 2 ^ (k - d) +
      addrMidBits k d n_f * 2 ^ d + bankBitRev d f) + (g_r - 1) / 2 =
      (g_r * addrHighBits k d n_f + permT k d g_r f +
        (g_r * addrMidBits k d n_f + permU k d g_r f) / 2 ^ (k - 2 * d)) * 2 ^ (k - d) +
        permJ' k d g_r f n_f * 2 ^ d + permV d g_r f := by
    have htuv := perm_tuv_identity (k := k) (d := d) (g_r := g_r) (f := f) hdk
    have hdiv := Nat.div_add_mod (g_r * addrMidBits k d n_f + permU k d g_r f) (2 ^ (k - 2 * d))
    have hpow : 2 ^ (k - 2 * d) * 2 ^ d = 2 ^ (k - d) := by
      rw [← pow_add]; congr 1; omega
    unfold permJ'
    calc g_r * (addrHighBits k d n_f * 2 ^ (k - d) +
            addrMidBits k d n_f * 2 ^ d + bankBitRev d f) + (g_r - 1) / 2
        = g_r * addrHighBits k d n_f * 2 ^ (k - d) + g_r * addrMidBits k d n_f * 2 ^ d +
            (g_r * bankBitRev d f + (g_r - 1) / 2) := by ring
      _ = g_r * addrHighBits k d n_f * 2 ^ (k - d) + g_r * addrMidBits k d n_f * 2 ^ d +
            (permT k d g_r f * 2 ^ (k - d) + permU k d g_r f * 2 ^ d + permV d g_r f) := by
          rw [htuv]
      _ = (g_r * addrHighBits k d n_f + permT k d g_r f) * 2 ^ (k - d) +
            (g_r * addrMidBits k d n_f + permU k d g_r f) * 2 ^ d + permV d g_r f := by ring
      _ = (g_r * addrHighBits k d n_f + permT k d g_r f) * 2 ^ (k - d) +
            (2 ^ (k - 2 * d) * ((g_r * addrMidBits k d n_f + permU k d g_r f) / 2 ^ (k - 2 * d)) +
              (g_r * addrMidBits k d n_f + permU k d g_r f) % 2 ^ (k - 2 * d)) * 2 ^ d +
            permV d g_r f := by rw [hdiv]
      _ = (g_r * addrHighBits k d n_f + permT k d g_r f) * 2 ^ (k - d) +
            ((g_r * addrMidBits k d n_f + permU k d g_r f) / 2 ^ (k - 2 * d)) *
              (2 ^ (k - 2 * d) * 2 ^ d) +
            ((g_r * addrMidBits k d n_f + permU k d g_r f) % 2 ^ (k - 2 * d)) * 2 ^ d +
            permV d g_r f := by ring
      _ = (g_r * addrHighBits k d n_f + permT k d g_r f +
            (g_r * addrMidBits k d n_f + permU k d g_r f) / 2 ^ (k - 2 * d)) * 2 ^ (k - d) +
            ((g_r * addrMidBits k d n_f + permU k d g_r f) % 2 ^ (k - 2 * d)) * 2 ^ d +
            permV d g_r f := by rw [hpow]; ring
  rw [hlin]
  set A := g_r * addrHighBits k d n_f + permT k d g_r f +
    (g_r * addrMidBits k d n_f + permU k d g_r f) / 2 ^ (k - 2 * d)
  have hlt : permI' k d g_r f n_f * 2 ^ (k - d) + permJ' k d g_r f n_f * 2 ^ d + permV d g_r f <
      2 ^ k := by
    have hi' : permI' k d g_r f n_f < 2 ^ d := Nat.mod_lt _ (by positivity)
    have hj' : permJ' k d g_r f n_f < 2 ^ (k - 2 * d) := Nat.mod_lt _ (by positivity)
    have hv' : permV d g_r f < 2 ^ d := Nat.mod_lt _ (by positivity)
    have hpow1 : 2 ^ (k - 2 * d) * 2 ^ d = 2 ^ (k - d) := by rw [← pow_add]; congr 1; omega
    have hpow2 : 2 ^ d * 2 ^ (k - d) = 2 ^ k := by rw [← pow_add]; congr 1; omega
    have hmid : permJ' k d g_r f n_f * 2 ^ d + permV d g_r f < 2 ^ (k - d) := by
      have hle : permJ' k d g_r f n_f + 1 ≤ 2 ^ (k - 2 * d) := hj'
      have hmul : (permJ' k d g_r f n_f + 1) * 2 ^ d ≤ 2 ^ (k - d) := by
        rw [← hpow1]; exact Nat.mul_le_mul_right _ hle
      linarith
    have hle2 : permI' k d g_r f n_f + 1 ≤ 2 ^ d := hi'
    have hmul2 : (permI' k d g_r f n_f + 1) * 2 ^ (k - d) ≤ 2 ^ k := by
      rw [← hpow2]; exact Nat.mul_le_mul_right _ hle2
    linarith
  have hAdiv := Nat.div_add_mod A (2 ^ d)
  have hpow2 : 2 ^ d * 2 ^ (k - d) = 2 ^ k := by rw [← pow_add]; congr 1; omega
  have hsplit : A * 2 ^ (k - d) + permJ' k d g_r f n_f * 2 ^ d + permV d g_r f =
      2 ^ k * (A / 2 ^ d) +
        (permI' k d g_r f n_f * 2 ^ (k - d) + permJ' k d g_r f n_f * 2 ^ d + permV d g_r f) := by
    change A * 2 ^ (k - d) + permJ' k d g_r f n_f * 2 ^ d + permV d g_r f =
      2 ^ k * (A / 2 ^ d) +
        (A % 2 ^ d * 2 ^ (k - d) + permJ' k d g_r f n_f * 2 ^ d + permV d g_r f)
    calc A * 2 ^ (k - d) + permJ' k d g_r f n_f * 2 ^ d + permV d g_r f
        = (2 ^ d * (A / 2 ^ d) + A % 2 ^ d) * 2 ^ (k - d) +
            permJ' k d g_r f n_f * 2 ^ d + permV d g_r f := by rw [hAdiv]
      _ = (2 ^ d * 2 ^ (k - d)) * (A / 2 ^ d) +
            (A % 2 ^ d * 2 ^ (k - d) + permJ' k d g_r f n_f * 2 ^ d + permV d g_r f) := by ring
      _ = 2 ^ k * (A / 2 ^ d) +
            (A % 2 ^ d * 2 ^ (k - d) + permJ' k d g_r f n_f * 2 ^ d + permV d g_r f) := by
          rw [hpow2]
  rw [hsplit, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

/-- **Section V Proof by Contradiction (`k'_{f₁} ≠ k'_{f₂}`, lines 653–658)**:
for odd `g_r` and distinct memory banks `f₁ ≠ f₂ < dp = 2^d`, the bottom `d` bits
`k'_f = v_f = (g_r * k_f + (g_r - 1)/2) mod dp` are distinct. -/
theorem permV_injective {d g_r f₁ f₂ : ℕ} (hg : Odd g_r)
    (hf₁ : f₁ < 2 ^ d) (hf₂ : f₂ < 2 ^ d) (hne : f₁ ≠ f₂) :
    permV d g_r f₁ ≠ permV d g_r f₂ := by
  intro heq
  unfold permV at heq
  have hmod : g_r * bankBitRev d f₁ + (g_r - 1) / 2 ≡
      g_r * bankBitRev d f₂ + (g_r - 1) / 2 [MOD 2 ^ d] := heq
  have hmul : g_r * bankBitRev d f₁ ≡ g_r * bankBitRev d f₂ [MOD 2 ^ d] :=
    Nat.ModEq.add_right_cancel' _ hmod
  have hcop : Nat.Coprime g_r (2 ^ d) := by
    have h2 : Nat.Coprime g_r 2 := by
      obtain ⟨m, rfl⟩ := hg
      have hgcd : Nat.gcd (2 * m + 1) 2 ∣ 2 := Nat.gcd_dvd_right _ _
      have h1 : Nat.gcd (2 * m + 1) 2 ∣ 2 * m + 1 := Nat.gcd_dvd_left _ _
      have hdiv1 : Nat.gcd (2 * m + 1) 2 ∣ 1 := by
        have : 2 * m + 1 = 2 * m + 1 := rfl
        have hm : Nat.gcd (2 * m + 1) 2 ∣ 2 * m := dvd_mul_of_dvd_left hgcd m
        exact (Nat.dvd_add_right hm).mp h1
      exact Nat.eq_one_of_dvd_one hdiv1
    exact h2.pow_right d
  have hk_mod : bankBitRev d f₁ ≡ bankBitRev d f₂ [MOD 2 ^ d] :=
    Nat.ModEq.cancel_left_of_coprime hcop.symm hmul
  have hk1_lt : bankBitRev d f₁ < 2 ^ d := bitrev_lt f₁ d
  have hk2_lt : bankBitRev d f₂ < 2 ^ d := bitrev_lt f₂ d
  rw [Nat.ModEq, Nat.mod_eq_of_lt hk1_lt, Nat.mod_eq_of_lt hk2_lt] at hk_mod
  exact hne (bitrev_injOn hf₁ hf₂ hk_mod)

/-- Destination memory bank `f' = bitrev(v_f, d)` (Section V, line 665), depending
**solely on the source bank `f`** and independent of the in-bank address `n_f`. -/
public def destBank (d g_r f : ℕ) : ℕ :=
  bitrev (permV d g_r f) d

/-- Destination in-bank address `n'_f = bitrev(i'_f * (N / dp^2) + j'_f, k - d)`
(Section V, lines 662–665). -/
public def destAddr (k d g_r f n_f : ℕ) : ℕ :=
  bitrev (permI' k d g_r f n_f * 2 ^ (k - 2 * d) + permJ' k d g_r f n_f) (k - d)

/-- `destBank d g_r f < dp = 2^d`. -/
theorem destBank_lt (d g_r f : ℕ) : destBank d g_r f < 2 ^ d :=
  bitrev_lt _ d

/-- `destAddr k d g_r f n_f < N / dp = 2^(k - d)`. -/
theorem destAddr_lt (k d g_r f n_f : ℕ) : destAddr k d g_r f n_f < 2 ^ (k - d) :=
  bitrev_lt _ (k - d)

/-- **Destination Memory Block & Address Decomposition** (Section V, line 662):
`bitrev(idx', k) = f' * (N / dp) + n'_f`, where `f' = destBank d g_r f` depends only on `f`. -/
theorem dest_addr_decomp {k d g_r f n_f : ℕ} (hdk : 2 * d ≤ k) (hg : Odd g_r)
    (hn : n_f < 2 ^ (k - d)) :
    bitrev (autoIdx (2 ^ k) g_r (bitrev (f * 2 ^ (k - d) + n_f) k)) k =
      destBank d g_r f * 2 ^ (k - d) + destAddr k d g_r f n_f := by
  rw [eq_perm2_repaired hdk hg hn]
  set hi := permI' k d g_r f n_f
  set hj := permJ' k d g_r f n_f
  set hv := permV d g_r f
  have hv_lt : hv < 2 ^ d := Nat.mod_lt _ (by positivity)
  have hpow1 : 2 ^ (k - 2 * d) * 2 ^ d = 2 ^ (k - d) := by rw [← pow_add]; congr 1; omega
  have hrewrite : hi * 2 ^ (k - d) + hj * 2 ^ d + hv =
      (hi * 2 ^ (k - 2 * d) + hj) * 2 ^ d + hv := by
    calc hi * 2 ^ (k - d) + hj * 2 ^ d + hv
        = hi * (2 ^ (k - 2 * d) * 2 ^ d) + hj * 2 ^ d + hv := by rw [hpow1]
      _ = (hi * 2 ^ (k - 2 * d) + hj) * 2 ^ d + hv := by ring
  rw [hrewrite]
  have hk : (k - d) + d = k := by omega
  have hsplit := bitrev_split (a := hi * 2 ^ (k - 2 * d) + hj) (b := hv) (d := k - d) (m := d) hv_lt
  rw [hk] at hsplit
  rw [hsplit]
  rfl

/-- **Main Bank-Conflict-Free Theorem** (Section V, lines 665–667):
for every odd `g_r`, distinct source banks `f₁ ≠ f₂ < dp` map to distinct destination banks
`destBank d g_r f₁ ≠ destBank d g_r f₂`. -/
theorem destBank_injective {d g_r : ℕ} (hg : Odd g_r) :
    Function.Injective fun f : Fin (2 ^ d) ↦ (⟨destBank d g_r f.val, destBank_lt d g_r f.val⟩ :
      Fin (2 ^ d)) := by
  intro f₁ f₂ heq
  have hval : bitrev (permV d g_r f₁.val) d = bitrev (permV d g_r f₂.val) d :=
    congrArg Fin.val heq
  have hv : permV d g_r f₁.val = permV d g_r f₂.val :=
    bitrev_injOn (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity)) hval
  by_contra hne
  exact permV_injective hg f₁.isLt f₂.isLt (fun h ↦ hne (Fin.ext h)) hv

/-- **Conflict-Free Bank Permutation Equivalence** (Section V, lines 665–667):
`destBank d g_r` is a bijection on `Fin (2^d)`. Hence reading one coefficient from each of
the `dp` memory banks at arbitrary per-bank addresses routes one coefficient to each of the
`dp` destination banks with zero bank conflicts, implementable by `dp` `dp`-to-1 multiplexers. -/
public noncomputable def destBankPerm (d g_r : ℕ) (hg : Odd g_r) : Equiv.Perm (Fin (2 ^ d)) :=
  Equiv.ofBijective
    (fun f : Fin (2 ^ d) ↦ ⟨destBank d g_r f.val, destBank_lt d g_r f.val⟩)
    (Finite.injective_iff_bijective.mp (destBank_injective hg))

/-- End-to-end conflict-free memory routing theorem: for any `2d ≤ k`, odd `g_r`, and
arbitrary per-bank read addresses `addr : Fin (2^d) → Fin (2^(k - d))`, the destination bank
`bitrev(autoIdx(bitrev(f * (N/dp) + addr f))) / (N/dp)` equals `destBankPerm d g_r hg f`,
so all `dp` outputs land in pairwise distinct memory banks. -/
theorem bank_conflict_free {k d g_r : ℕ} (hdk : 2 * d ≤ k) (hg : Odd g_r)
    (addr : Fin (2 ^ d) → Fin (2 ^ (k - d))) :
    Function.Bijective fun f : Fin (2 ^ d) ↦
      (⟨bitrev (autoIdx (2 ^ k) g_r (bitrev (f.val * 2 ^ (k - d) + (addr f).val) k)) k /
          2 ^ (k - d), by
        have hlt := bitrev_lt (autoIdx (2 ^ k) g_r
          (bitrev (f.val * 2 ^ (k - d) + (addr f).val) k)) k
        have hpow : 2 ^ d * 2 ^ (k - d) = 2 ^ k := by rw [← pow_add]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (by positivity), hpow]
        exact hlt⟩ : Fin (2 ^ d)) := by
  have heq : (fun f : Fin (2 ^ d) ↦
      (⟨bitrev (autoIdx (2 ^ k) g_r (bitrev (f.val * 2 ^ (k - d) + (addr f).val) k)) k /
          2 ^ (k - d), by
        have hlt := bitrev_lt (autoIdx (2 ^ k) g_r
          (bitrev (f.val * 2 ^ (k - d) + (addr f).val) k)) k
        have hpow : 2 ^ d * 2 ^ (k - d) = 2 ^ k := by rw [← pow_add]; congr 1; omega
        rw [Nat.div_lt_iff_lt_mul (by positivity), hpow]
        exact hlt⟩ : Fin (2 ^ d))) = destBankPerm d g_r hg := by
    funext f
    apply Fin.ext
    change bitrev (autoIdx (2 ^ k) g_r (bitrev (f.val * 2 ^ (k - d) + (addr f).val) k)) k /
      2 ^ (k - d) = destBank d g_r f.val
    rw [dest_addr_decomp hdk hg (addr f).isLt, mul_comm (destBank d g_r f.val),
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (destAddr_lt k d g_r f.val (addr f).val),
      add_zero]
  rw [heq]
  exact (destBankPerm d g_r hg).bijective

/-! ### Processing Element (PE) Six Operating Modes (Section V, lines 586–587) -/

/-- The six operating modes supported by each Processing Element (PE) in the proposed
hardware accelerator (Section V, line 586; Table IV). -/
public inductive PEMode where
  /-- Cooley–Tukey NTT butterfly: `(a_0 + a_1 * tf, a_0 - a_1 * tf)`. -/
  | ntt
  /-- Gentleman–Sande INTT butterfly: `((a_0 + a_1)/2, ((a_0 - a_1)/2) * tf)`. -/
  | intt
  /-- Coefficient-wise polynomial multiplication: `(a_0 * a_1, 0)`. -/
  | cwpm
  /-- Coefficient-wise polynomial addition: `(a_0 + a_1, 0)`. -/
  | cwpa
  /-- Constant multiplication: `(c * a_0, 0)`. -/
  | cm
  /-- Combined subtraction and constant multiplication: `(c * (a_0 - a_1), 0)`. -/
  | cwpaCm
  deriving DecidableEq

/-- Algebraic output pair `(out_0, out_1)` of a PE over a commutative ring `R` with a
halving element `invTwo` (`2 * invTwo = 1`, e.g., `ZMod q` for odd RNS modulus `q`),
taking inputs `a_0, a_1` and scalar/twiddle parameter `c` (Section V, lines 586–587). -/
public def peEval {R : Type*} [CommRing R] (invTwo : R) :
    PEMode → R → R → R → R × R
  | .ntt, a0, a1, tf => (a0 + a1 * tf, a0 - a1 * tf)
  | .intt, a0, a1, tf => ((a0 + a1) * invTwo, ((a0 - a1) * invTwo) * tf)
  | .cwpm, a0, a1, _ => (a0 * a1, 0)
  | .cwpa, a0, a1, _ => (a0 + a1, 0)
  | .cm, a0, _, c => (c * a0, 0)
  | .cwpaCm, a0, a1, c => (c * (a0 - a1), 0)

/-- **NTT / INTT Butterfly Invertibility Theorem** (Section V, line 586):
applying the INTT mode with `tfInv` (`tf * tfInv = 1`) to the outputs of the NTT mode with `tf`
recovers `(a_0, a_1)` exactly whenever `2 * invTwo = 1`. -/
theorem pe_intt_ntt_inverse {R : Type*} [CommRing R] {invTwo tf tfInv : R}
    (h2 : 2 * invTwo = 1) (htf : tf * tfInv = 1) (a0 a1 : R) :
    let out := peEval invTwo .ntt a0 a1 tf
    peEval invTwo .intt out.1 out.2 tfInv = (a0, a1) := by
  dsimp only [peEval]
  apply Prod.ext
  · calc (a0 + a1 * tf + (a0 - a1 * tf)) * invTwo
        = a0 * (2 * invTwo) := by ring
      _ = a0 := by rw [h2, mul_one]
  · calc (a0 + a1 * tf - (a0 - a1 * tf)) * invTwo * tfInv
        = a1 * (2 * invTwo) * (tf * tfInv) := by ring
      _ = a1 := by rw [h2, htf, mul_one, mul_one]

/-- **Rescaling Realization via PE `cwpaCm` Mode** (Eq. (1), line 127; Section V, line 586):
running a PE in `cwpaCm` mode on `(c^(j), c^(L))` with constant `q_L⁻¹` computes the exact
RNS rescaling limb `rescaleRNS B c j`. -/
theorem pe_cwpaCm_eq_rescaleRNS {L : ℕ} (B : RNSBasis (L + 1))
    (c : ∀ k : Fin (L + 1), ZMod (B.moduli k)) (j : Fin L)
    (invTwo : ZMod (B.moduli j.castSucc)) :
    (peEval invTwo .cwpaCm (c j.castSucc)
      ((c (Fin.last L)).val : ZMod (B.moduli j.castSucc))
      (B.moduli (Fin.last L) : ZMod (B.moduli j.castSucc))⁻¹).1 =
    rescaleRNS B c j := by
  rw [rescaleRNS_eq]
  unfold peEval
  rfl

end Papers.arxiv_2605_17222
