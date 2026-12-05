module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trevor Vaughn, "A Simple Las Vegas
   Algorithm for Sparse Nonnegative Convolution", arXiv:2608.16123,
   https://arxiv.org/abs/2608.16123. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16123.DenseFFT

import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Hashing without Primes and Reduced Sparsity

Unconditional proof of Lemma `lem:bfn_hash` (Bringmann–Fischer–Nakos 2022, Lemma 13, as cited
in Section 6 of `arXiv:2608.16123`) and Lemma `lem:reduced_sparsity` (`main.tex:637-716`) under
standard Lean axioms.

## Main definitions

- `bfnMod`, `bfnHash`, `bfnHashM`, `bfnPhi`: prime-free almost-additive linear hash family
  $h_s(x) = \lfloor m \cdot ((s x) \bmod W) / W \rfloor \in \mathbb{Z}_m$ with
  $W = 2^{\lceil \log_2(m N) \rceil}$ and fixed offset set $\Phi_m = \{0, -1\} \subseteq
  \mathbb{Z}_m$.
- `derivVec`, `deriv2Vec`, `hashVec`: weighted derivative vectors $\partial V$, $\partial^2 V$
  and hashed vector $hV$.

## Main results

- `bfn_hash_family` (`lem:bfn_hash`): constant-time evaluation (`time = 4`), uniform difference
  bound $\Pr_s[h_s(x) - h_s(y) = q] \le 4 / m$ ($\kappa = 4$), and almost-additivity
  $h_s(x) + h_s(y) = h_s(x + y) + \phi$ with $\phi \in \Phi_m$ ($|\Phi_m| \le 2$).
- `reduced_sparsity` (`lem:reduced_sparsity`): for $P \in \{A, \partial A, \partial^2 A\}$ and
  $Q \in \{B, \partial B, \partial^2 B\}$, $|\mathrm{supp}(hP \star_m hQ)| \le |\Phi| t$ and
  $|\mathrm{supp}(hP \star hQ)| \le 2 |\Phi| t$.
-/

public section

namespace Papers.arxiv_2608_16123

open Cslib.Algorithms.Lean
open scoped ENNReal

/-! ### Prime-free almost-additive linear hash family (`lem:bfn_hash`) -/

/-- Power-of-two modulus $W = 2^{\lceil \log_2(m N) \rceil}$ for the prime-free hash family. -/
def bfnMod (N m : ℕ) : ℕ :=
  2 ^ Nat.clog 2 (m * N)

/-- `bfnMod N m` is always positive. -/
theorem bfnMod_pos (N m : ℕ) : 0 < bfnMod N m :=
  pow_pos (by norm_num) _

/-- `NeZero` instance for `bfnMod N m`. -/
instance instNeZeroBfnMod (N m : ℕ) : NeZero (bfnMod N m) :=
  ⟨(bfnMod_pos N m).ne'⟩

/-- `m * N ≤ bfnMod N m`. -/
theorem mul_le_bfnMod (N m : ℕ) : m * N ≤ bfnMod N m :=
  Nat.le_pow_clog (by norm_num : 1 < 2) (m * N)

/-- `bfnMod N 0 = 1`. -/
theorem bfnMod_zero_right (N : ℕ) : bfnMod N 0 = 1 := by
  simp [bfnMod]

/-- When `1 ≤ m * N`, `bfnMod N m ≤ 2 * m * N`. -/
theorem bfnMod_le_two_mul {N m : ℕ} (h : 1 ≤ m * N) : bfnMod N m ≤ 2 * (m * N) := by
  unfold bfnMod
  by_cases h1 : m * N = 1
  · rw [h1]; norm_num
  · have hpos : 1 ≤ Nat.clog 2 (m * N) := Nat.clog_pos (by norm_num) (by omega)
    have hlt : 2 ^ (Nat.clog 2 (m * N) - 1) < m * N :=
      (Nat.lt_clog_iff_pow_lt (by norm_num : 1 < 2)).mp (by omega)
    have hpow : 2 ^ Nat.clog 2 (m * N) = 2 * 2 ^ (Nat.clog 2 (m * N) - 1) := by
      conv_lhs => rw [show Nat.clog 2 (m * N) = (Nat.clog 2 (m * N) - 1) + 1 by omega, pow_succ']
    omega

/-- Prime-free linear hash function
$h_s(x) = \lfloor m \cdot ((s x) \bmod W) / W \rfloor \in \mathbb{Z}_m$. -/
def bfnHash (N m : ℕ) (s : Fin (bfnMod N m)) (x : ℕ) : ZMod m :=
  (((m * ((s.val * x) % bfnMod N m)) / bfnMod N m : ℕ) : ZMod m)

/-- Constant-time `TimeM ℕ`-tracked evaluator for `bfnHash` (4 word operations: multiplication,
bitmask mod $2^w$, multiplication by $m$, and bitshift by $w$). -/
def bfnHashM (N m : ℕ) (s : Fin (bfnMod N m)) (x : ℕ) : TimeM ℕ (ZMod m) :=
  ⟨bfnHash N m s x, 4⟩

/-- Return value of `bfnHashM`. -/
theorem bfnHashM_ret (N m : ℕ) (s : Fin (bfnMod N m)) (x : ℕ) :
    (bfnHashM N m s x).ret = bfnHash N m s x := by
  rfl

/-- Time cost of `bfnHashM` (4 constant-time operations). -/
theorem bfnHashM_time (N m : ℕ) (s : Fin (bfnMod N m)) (x : ℕ) :
    (bfnHashM N m s x).time = 4 := by
  rfl

/-- Fixed almost-additivity offset set $\Phi_m = \{0, -1\} \subseteq \mathbb{Z}_m$. -/
def bfnPhi (m : ℕ) : Finset (ZMod m) :=
  {0, -1}

/-- The offset set `bfnPhi m` has size at most `2` (absolute constant $\varphi_0 = 2$). -/
theorem card_bfnPhi_le (m : ℕ) : (bfnPhi m).card ≤ 2 := by
  unfold bfnPhi
  exact Finset.card_le_two

/-- Almost-additivity of `bfnHash` (part (iii) of `lem:bfn_hash`):
for all `s`, `x`, `y`, there exists `φ ∈ bfnPhi m` with `h_s(x) + h_s(y) = h_s(x + y) + φ`. -/
theorem bfnHash_almost_additive (N m : ℕ) (s : Fin (bfnMod N m)) (x y : ℕ) :
    ∃ φ ∈ bfnPhi m, bfnHash N m s x + bfnHash N m s y = bfnHash N m s (x + y) + φ := by
  let W := bfnMod N m
  have hW : 0 < W := bfnMod_pos N m
  let a := (s.val * x) % W
  let b := (s.val * y) % W
  let c := (s.val * (x + y)) % W
  have ha : a < W := Nat.mod_lt _ hW
  have hb : b < W := Nat.mod_lt _ hW
  have hc : c < W := Nat.mod_lt _ hW
  have hmod : (a + b) % W = c := by
    dsimp [a, b, c]
    rw [← Nat.add_mod, ← mul_add]
  have hcarry : a + b = c ∨ a + b = c + W := by
    by_cases hlt : a + b < W
    · left; rw [← hmod, Nat.mod_eq_of_lt hlt]
    · right
      have hsub : a + b - W < W := by omega
      have hmod2 : (a + b) % W = a + b - W := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]
      omega
  let qa := (m * a) / W
  let ra := (m * a) % W
  let qb := (m * b) / W
  let rb := (m * b) % W
  let qc := (m * c) / W
  let rc := (m * c) % W
  have hra : ra < W := Nat.mod_lt _ hW
  have hrb : rb < W := Nat.mod_lt _ hW
  have hrc : rc < W := Nat.mod_lt _ hW
  have hda : W * qa + ra = m * a := Nat.div_add_mod (m * a) W
  have hdb : W * qb + rb = m * b := Nat.div_add_mod (m * b) W
  have hdc : W * qc + rc = m * c := Nat.div_add_mod (m * c) W
  have hqa_eq : bfnHash N m s x = (qa : ZMod m) := rfl
  have hqb_eq : bfnHash N m s y = (qb : ZMod m) := rfl
  have hqc_eq : bfnHash N m s (x + y) = (qc : ZMod m) := rfl
  rcases hcarry with h0 | h1
  · have heq : W * (qa + qb) + (ra + rb) = W * qc + rc := by
      have hm_eq : m * a + m * b = m * c := by rw [← mul_add, h0]
      rw [mul_add]; omega
    have hcases : qa + qb = qc ∨ qa + qb + 1 = qc := by
      by_cases hle : qc ≤ qa + qb
      · left
        by_contra hne
        have hstep : W * (qc + 1) ≤ W * (qa + qb) := Nat.mul_le_mul_left W (by omega)
        rw [mul_add, mul_one] at hstep
        omega
      · right
        by_contra hne
        have hstep : W * (qa + qb + 2) ≤ W * qc := Nat.mul_le_mul_left W (by omega)
        rw [mul_add] at hstep
        omega
    rcases hcases with hq0 | hq1
    · refine ⟨0, by simp [bfnPhi], ?_⟩
      rw [hqa_eq, hqb_eq, hqc_eq, ← Nat.cast_add, hq0, add_zero]
    · refine ⟨-1, by simp [bfnPhi], ?_⟩
      rw [hqa_eq, hqb_eq, hqc_eq]
      have hcast : ((qa + qb + 1 : ℕ) : ZMod m) = (qc : ZMod m) := congrArg Nat.cast hq1
      push_cast at hcast
      linear_combination hcast
  · have heq : W * (qa + qb) + (ra + rb) = W * (qc + m) + rc := by
      have hm_eq : m * a + m * b = m * c + m * W := by rw [← mul_add, h1, mul_add]
      have hcomm : W * m = m * W := mul_comm W m
      rw [mul_add, mul_add]; omega
    have hcases : qa + qb = qc + m ∨ qa + qb + 1 = qc + m := by
      by_cases hle : qc + m ≤ qa + qb
      · left
        by_contra hne
        have hstep : W * (qc + m + 1) ≤ W * (qa + qb) := Nat.mul_le_mul_left W (by omega)
        rw [mul_add, mul_one] at hstep
        omega
      · right
        by_contra hne
        have hstep : W * (qa + qb + 2) ≤ W * (qc + m) := Nat.mul_le_mul_left W (by omega)
        rw [mul_add] at hstep
        omega
    rcases hcases with hq0 | hq1
    · refine ⟨0, by simp [bfnPhi], ?_⟩
      rw [hqa_eq, hqb_eq, hqc_eq]
      have hcast : ((qa + qb : ℕ) : ZMod m) = ((qc + m : ℕ) : ZMod m) := congrArg Nat.cast hq0
      push_cast at hcast
      simpa using hcast
    · refine ⟨-1, by simp [bfnPhi], ?_⟩
      rw [hqa_eq, hqb_eq, hqc_eq]
      have hcast : ((qa + qb + 1 : ℕ) : ZMod m) = ((qc + m : ℕ) : ZMod m) := congrArg Nat.cast hq1
      push_cast at hcast
      simp only [ZMod.natCast_self, add_zero] at hcast
      linear_combination hcast

private theorem exists_pow_two_mul_odd {d : ℕ} (hd : 0 < d) :
    ∃ k u : ℕ, d = 2 ^ k * u ∧ Odd u := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases heven : 2 ∣ d
    · obtain ⟨d', rfl⟩ := heven
      obtain ⟨k, u, heq, hodd⟩ := ih d' (by omega) (by omega)
      exact ⟨k + 1, u, by rw [pow_succ', mul_assoc, ← heq], hodd⟩
    · refine ⟨0, d, by simp, Nat.odd_iff.mpr (by omega)⟩

/-- Exact fiber counting bound for `bfnHash N m s d = r` when `1 ≤ d < N` and `1 ≤ m`. -/
private theorem card_filter_bfnHash_eq_le {N m d : ℕ} [NeZero m] (hd0 : 0 < d) (hdN : d < N)
    (r : ZMod m) :
    m * (Finset.univ.filter fun s : Fin (bfnMod N m) ↦ bfnHash N m s d = r).card ≤
      2 * bfnMod N m := by
  set w := Nat.clog 2 (m * N)
  set W := bfnMod N m
  have hm_pos : 0 < m := NeZero.pos m
  have hW_eq : W = 2 ^ w := rfl
  have hW_ge : m * N ≤ W := mul_le_bfnMod N m
  have hW_pos : 0 < W := bfnMod_pos N m
  obtain ⟨k, u, hd_eq, hodd⟩ := exists_pow_two_mul_odd hd0
  have h2k_le_d : 2 ^ k ≤ d := by
    have hu_pos : 1 ≤ u := by rcases hodd with ⟨t, rfl⟩; omega
    calc 2 ^ k = 2 ^ k * 1 := (mul_one _).symm
      _ ≤ 2 ^ k * u := Nat.mul_le_mul_left _ hu_pos
      _ = d := hd_eq.symm
  have h2k_lt_W : 2 ^ k < 2 ^ w := by
    have : m * 2 ^ k < m * N := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h2k_le_d hdN) hm_pos
    have h1 : 2 ^ k ≤ m * 2 ^ k := Nat.le_mul_of_pos_left _ hm_pos
    omega
  have hk_le_w : k ≤ w := le_of_lt ((Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2k_lt_W)
  set M := 2 ^ (w - k)
  have hM_pos : 0 < M := pow_pos (by norm_num) _
  have : NeZero M := ⟨hM_pos.ne'⟩
  have hW_split : W = 2 ^ k * M := by
    rw [hW_eq, ← pow_add, Nat.add_sub_of_le hk_le_w]
  have hcop : Nat.Coprime u M :=
    Nat.Coprime.pow_right (w - k) (Nat.coprime_two_right.mpr hodd)
  let r₀ := r.val
  have hr₀_lt : r₀ < m := ZMod.val_lt r
  let J := (Finset.range M).filter fun j ↦
    r₀ * W ≤ m * (2 ^ k * j) ∧ m * (2 ^ k * j) < (r₀ + 1) * W
  -- Characterize bfnHash N m s d = r via ((s.val * u) % M) ∈ J
  have hiff : ∀ s : Fin W, bfnHash N m s d = r ↔ (s.val * u) % M ∈ J := by
    intro s
    have hval_lt : (m * ((s.val * d) % W)) / W < m := by
      have hmod : (s.val * d) % W < W := Nat.mod_lt _ hW_pos
      exact (Nat.div_lt_iff_lt_mul hW_pos).mpr (Nat.mul_lt_mul_of_pos_left hmod hm_pos)
    have hcast_iff : bfnHash N m s d = r ↔ (m * ((s.val * d) % W)) / W = r₀ := by
      unfold bfnHash
      constructor
      · intro h
        have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast_of_lt hval_lt] at hv
      · intro h
        rw [h]; exact ZMod.natCast_zmod_val r
    have hmod_eq : (s.val * d) % W = 2 ^ k * ((s.val * u) % M) := by
      set sv := s.val
      rw [hd_eq, hW_split]
      have hcomm : sv * (2 ^ k * u) = 2 ^ k * (sv * u) := by ring
      rw [hcomm, Nat.mul_mod_mul_left]
    rw [hcast_iff, hmod_eq]
    simp only [J, Finset.mem_filter, Finset.mem_range, Nat.mod_lt _ hM_pos, true_and]
    constructor
    · intro hdiv
      have h1 := Nat.div_add_mod (m * (2 ^ k * ((s.val * u) % M))) W
      have h2 := Nat.mod_lt (m * (2 ^ k * ((s.val * u) % M))) hW_pos
      rw [hdiv, mul_comm W r₀] at h1
      constructor
      · omega
      · rw [add_mul, one_mul]; omega
    · rintro ⟨hlo, hhi⟩
      have h1 := Nat.div_add_mod (m * (2 ^ k * ((s.val * u) % M))) W
      have h2 := Nat.mod_lt (m * (2 ^ k * ((s.val * u) % M))) hW_pos
      set q := (m * (2 ^ k * ((s.val * u) % M))) / W
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hstep : (q + 1) * W ≤ r₀ * W := Nat.mul_le_mul_right W hlt
        rw [add_mul, one_mul, mul_comm q W] at hstep
        omega
      · have hstep : (r₀ + 1) * W ≤ q * W := Nat.mul_le_mul_right W hgt
        rw [mul_comm q W] at hstep
        omega
  -- Exact cardinality of S is 2 ^ k * J.card via bijection with Fin (2^k) × J
  let uUnit : (ZMod M)ˣ := ZMod.unitOfCoprime u hcop
  let S := Finset.univ.filter fun s : Fin W ↦ bfnHash N m s d = r
  let fwd : {s : Fin W // s ∈ S} → Fin (2 ^ k) × {j : ℕ // j ∈ J} := fun ⟨s, hs⟩ ↦
    let q : Fin (2 ^ k) :=
      ⟨s.val / M, (Nat.div_lt_iff_lt_mul hM_pos).mpr (by rw [← hW_split]; exact s.isLt)⟩
    let j : {j : ℕ // j ∈ J} := ⟨(s.val * u) % M, (hiff s).mp (Finset.mem_filter.mp hs).2⟩
    (q, j)
  let bwd : Fin (2 ^ k) × {j : ℕ // j ∈ J} → {s : Fin W // s ∈ S} := fun ⟨q, ⟨j, hj⟩⟩ ↦
    let t : ℕ := ((uUnit⁻¹ : (ZMod M)ˣ).val * (j : ZMod M)).val
    have ht_lt : t < M := ZMod.val_lt _
    have hs_lt : q.val * M + t < W := by
      rw [hW_split]
      have hq := q.isLt
      nlinarith
    let s : Fin W := ⟨q.val * M + t, hs_lt⟩
    have hsu : (s.val * u) % M = j := by
      have hj_lt : j < M := (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
      have hz : ((s.val * u : ℕ) : ZMod M) = (j : ZMod M) := by
        dsimp only [s, t]
        push_cast
        rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
        have hu_eq : (u : ZMod M) = (uUnit : ZMod M) := (ZMod.coe_unitOfCoprime u hcop).symm
        rw [hu_eq, mul_comm _ (j : ZMod M), mul_assoc, Units.inv_mul, mul_one]
      have hval := congrArg ZMod.val hz
      rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hj_lt] at hval
      exact hval
    ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff s).mpr (hsu.symm ▸ hj)⟩⟩
  have hbij : Function.Bijective fwd := by
    refine Function.bijective_iff_has_inverse.mpr ⟨bwd, ?_, ?_⟩
    · rintro ⟨s, hs⟩
      apply Subtype.ext; apply Fin.ext
      dsimp only [fwd, bwd]
      have ht_eq : ((uUnit⁻¹ : (ZMod M)ˣ).val * (((s.val * u) % M : ℕ) : ZMod M)).val =
          s.val % M := by
        have hz : ((uUnit⁻¹ : (ZMod M)ˣ).val * (((s.val * u) % M : ℕ) : ZMod M)) =
            (s.val : ZMod M) := by
          rw [ZMod.natCast_mod, Nat.cast_mul]
          have hu_eq : (u : ZMod M) = (uUnit : ZMod M) := (ZMod.coe_unitOfCoprime u hcop).symm
          rw [hu_eq, mul_comm (s.val : ZMod M), ← mul_assoc, Units.inv_mul, one_mul]
        rw [hz, ZMod.val_natCast]
      rw [ht_eq, mul_comm (s.val / M) M, Nat.div_add_mod]
    · rintro ⟨q, ⟨j, hj⟩⟩
      have hj_lt : j < M := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      apply Prod.ext
      · apply Fin.ext
        dsimp only [fwd, bwd]
        have ht_lt : ((uUnit⁻¹ : (ZMod M)ˣ).val * (j : ZMod M)).val < M := ZMod.val_lt _
        rw [mul_comm q.val M, Nat.mul_add_div hM_pos, Nat.div_eq_of_lt ht_lt, add_zero]
      · apply Subtype.ext
        dsimp only [fwd, bwd]
        have hz : (((q.val * M +
          ((uUnit⁻¹ : (ZMod M)ˣ).val * (j : ZMod M)).val) * u : ℕ) : ZMod M) =
            (j : ZMod M) := by
          push_cast
          rw [ZMod.natCast_self, mul_zero, zero_add, ZMod.natCast_zmod_val]
          have hu_eq : (u : ZMod M) = (uUnit : ZMod M) := (ZMod.coe_unitOfCoprime u hcop).symm
          rw [hu_eq, mul_comm _ (j : ZMod M), mul_assoc, Units.inv_mul, mul_one]
        have hval := congrArg ZMod.val hz
        rw [ZMod.val_natCast, ZMod.val_natCast_of_lt hj_lt] at hval
        exact hval
  have hcardS : S.card = 2 ^ k * J.card := by
    have h1 : S.card = Fintype.card {s : Fin W // s ∈ S} := (Fintype.card_coe S).symm
    rw [h1, Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
  rw [show Finset.univ.filter (fun s : Fin W ↦ bfnHash N m s d = r) = S from rfl, hcardS]
  by_cases hJ : J.Nonempty
  · let jMin := J.min' hJ
    let jMax := J.max' hJ
    have hmin_mem : jMin ∈ J := Finset.min'_mem J hJ
    have hmax_mem : jMax ∈ J := Finset.max'_mem J hJ
    have hsub : J ⊆ Finset.Icc jMin jMax := fun j hj ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le J j hj, Finset.le_max' J j hj⟩
    have hJcard : J.card ≤ jMax - jMin + 1 := by
      calc J.card ≤ (Finset.Icc jMin jMax).card := Finset.card_le_card hsub
        _ = jMax + 1 - jMin := Nat.card_Icc jMin jMax
        _ = jMax - jMin + 1 := by
            have : jMin ≤ jMax := Finset.min'_le J jMax hmax_mem
            omega
    have hlo : r₀ * W ≤ m * (2 ^ k * jMin) := (Finset.mem_filter.mp hmin_mem).2.1
    have hhi : m * (2 ^ k * jMax) < (r₀ + 1) * W := (Finset.mem_filter.mp hmax_mem).2.2
    have hle_mm : jMin ≤ jMax := Finset.min'_le J jMax hmax_mem
    have hdiff : m * (2 ^ k * (jMax - jMin)) < W := by
      have h1 : m * (2 ^ k * (jMax - jMin)) + m * (2 ^ k * jMin) = m * (2 ^ k * jMax) := by
        have : 2 ^ k * (jMax - jMin) + 2 ^ k * jMin = 2 ^ k * jMax := by
          rw [← mul_add, Nat.sub_add_cancel hle_mm]
        rw [← mul_add, this]
      nlinarith
    have hm2k : m * 2 ^ k < W := by
      have : m * 2 ^ k < m * N := Nat.mul_lt_mul_of_pos_left (lt_of_le_of_lt h2k_le_d hdN) hm_pos
      omega
    calc m * (2 ^ k * J.card)
        ≤ m * (2 ^ k * (jMax - jMin + 1)) :=
          Nat.mul_le_mul_left m (Nat.mul_le_mul_left (2 ^ k) hJcard)
      _ = m * (2 ^ k * (jMax - jMin)) + m * 2 ^ k := by ring
      _ ≤ 2 * W := by omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hJ
    simp [hJ]

/-- Uniform difference bound (part (ii) of `lem:bfn_hash`) with absolute constant `κ = 4`:
for all distinct `x, y < N` and every `q : ZMod m`, `Pr[h_s(x) - h_s(y) = q] ≤ 4 / m`. -/
theorem bfnHash_diff_prob_le {N m : ℕ} [NeZero m] {x y : ℕ} (hx : x < N) (hy : y < N)
    (hxy : x ≠ y) (q : ZMod m) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin (bfnMod N m))).toOuterMeasure
      {s | bfnHash N m s x - bfnHash N m s y = q} ≤ (4 : ℝ≥0∞) / (m : ℝ≥0∞) := by
  classical
  have hm_pos : 0 < m := NeZero.pos m
  set μ := Cslib.Probability.PMF.uniformOfFintype (Fin (bfnMod N m))
  have hsingle : ∀ d : ℕ, 0 < d → d < N → ∀ r : ZMod m,
      μ.toOuterMeasure {s | bfnHash N m s d = r} ≤ (2 : ℝ≥0∞) / (m : ℝ≥0∞) := by
    intro d hd0 hdN r
    rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fin]
    have hcnt := card_filter_bfnHash_eq_le (N := N) (m := m) hd0 hdN r
    have hW_ne0 : (bfnMod N m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (bfnMod_pos N m).ne'
    have hW_ne_top : (bfnMod N m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    have hm_ne0 : (m : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hm_ne_top : (m : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [ENNReal.le_div_iff_mul_le (Or.inl hm_ne0) (Or.inl hm_ne_top),
      mul_comm _ (m : ℝ≥0∞), ← mul_assoc, ENNReal.mul_inv_le_iff hW_ne0 hW_ne_top]
    exact_mod_cast hcnt
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · set d := y - x
    have hd0 : 0 < d := by omega
    have hdN : d < N := by omega
    have hsub : {s : Fin (bfnMod N m) | bfnHash N m s x - bfnHash N m s y = q} ⊆
        {s | bfnHash N m s d = -q} ∪ {s | bfnHash N m s d = -q - 1} := by
      intro s hs
      obtain ⟨φ, hφ, hadd⟩ := bfnHash_almost_additive N m s x d
      have hxd : x + d = y := by omega
      rw [hxd] at hadd
      simp only [bfnPhi, Finset.mem_insert, Finset.mem_singleton] at hφ
      rcases hφ with rfl | rfl
      · left
        change bfnHash N m s d = -q
        have h1 : bfnHash N m s x - bfnHash N m s y = q := hs
        linear_combination hadd - h1
      · right
        change bfnHash N m s d = -q - 1
        have h1 : bfnHash N m s x - bfnHash N m s y = q := hs
        linear_combination hadd - h1
    calc _ ≤ μ.toOuterMeasure ({s | bfnHash N m s d = -q} ∪ {s | bfnHash N m s d = -q - 1}) :=
          MeasureTheory.measure_mono hsub
      _ ≤ μ.toOuterMeasure {s | bfnHash N m s d = -q} +
          μ.toOuterMeasure {s | bfnHash N m s d = -q - 1} :=
          MeasureTheory.measure_union_le _ _
      _ ≤ (2 : ℝ≥0∞) / (m : ℝ≥0∞) + (2 : ℝ≥0∞) / (m : ℝ≥0∞) :=
          add_le_add (hsingle d hd0 hdN (-q)) (hsingle d hd0 hdN (-q - 1))
      _ = (4 : ℝ≥0∞) / (m : ℝ≥0∞) := by rw [← ENNReal.add_div]; norm_num
  · set d := x - y
    have hd0 : 0 < d := by omega
    have hdN : d < N := by omega
    have hsub : {s : Fin (bfnMod N m) | bfnHash N m s x - bfnHash N m s y = q} ⊆
        {s | bfnHash N m s d = q} ∪ {s | bfnHash N m s d = q - 1} := by
      intro s hs
      obtain ⟨φ, hφ, hadd⟩ := bfnHash_almost_additive N m s y d
      have hyd : y + d = x := by omega
      rw [hyd] at hadd
      simp only [bfnPhi, Finset.mem_insert, Finset.mem_singleton] at hφ
      rcases hφ with rfl | rfl
      · left
        change bfnHash N m s d = q
        have h1 : bfnHash N m s x - bfnHash N m s y = q := hs
        linear_combination hadd + h1
      · right
        change bfnHash N m s d = q - 1
        have h1 : bfnHash N m s x - bfnHash N m s y = q := hs
        linear_combination hadd + h1
    calc _ ≤ μ.toOuterMeasure ({s | bfnHash N m s d = q} ∪ {s | bfnHash N m s d = q - 1}) :=
          MeasureTheory.measure_mono hsub
      _ ≤ μ.toOuterMeasure {s | bfnHash N m s d = q} +
          μ.toOuterMeasure {s | bfnHash N m s d = q - 1} :=
          MeasureTheory.measure_union_le _ _
      _ ≤ (2 : ℝ≥0∞) / (m : ℝ≥0∞) + (2 : ℝ≥0∞) / (m : ℝ≥0∞) :=
          add_le_add (hsingle d hd0 hdN q) (hsingle d hd0 hdN (q - 1))
      _ = (4 : ℝ≥0∞) / (m : ℝ≥0∞) := by rw [← ENNReal.add_div]; norm_num

/-- **Lemma `lem:bfn_hash` (Linear hashing without primes, [BFN22, Lemma 13], `main.tex:637-662`)**:
Unconditionally for all `N` and `m ≥ 1`, `bfnHash N m` and `bfnPhi m` satisfy:
(i) constant-time evaluation (`(bfnHashM N m s x).time = 4`);
(ii) uniform difference bound with `κ = 4`: `Pr[h(x) - h(y) = q] ≤ 4 / m`;
(iii) almost-additivity with `|bfnPhi m| ≤ 2`: `h(x) + h(y) = h(x + y) + φ` for some
`φ ∈ bfnPhi m`. -/
theorem bfn_hash_family {N m : ℕ} [NeZero m] :
    (∀ s x, (bfnHashM N m s x).ret = bfnHash N m s x ∧ (bfnHashM N m s x).time = 4) ∧
    (∀ {x y : ℕ}, x < N → y < N → x ≠ y → ∀ q : ZMod m,
      (Cslib.Probability.PMF.uniformOfFintype (Fin (bfnMod N m))).toOuterMeasure
        {s | bfnHash N m s x - bfnHash N m s y = q} ≤ (4 : ℝ≥0∞) / (m : ℝ≥0∞)) ∧
    ((bfnPhi m).card ≤ 2 ∧
      ∀ s x y, ∃ φ ∈ bfnPhi m, bfnHash N m s x + bfnHash N m s y = bfnHash N m s (x + y) + φ) := by
  exact ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun hx hy hxy q ↦ bfnHash_diff_prob_le hx hy hxy q,
    card_bfnPhi_le m, fun s x y ↦ bfnHash_almost_additive N m s x y⟩

/-! ### Derivative vectors, hashed vectors, and Lemma `lem:reduced_sparsity` -/

/-- First coordinate-weighted derivative vector $(\partial V)_x = x V_x$. -/
def derivVec {n : ℕ} (V : Fin n → ℕ) (x : Fin n) : ℕ :=
  x.val * V x

/-- Coordinate evaluation of `derivVec`. -/
theorem derivVec_apply {n : ℕ} (V : Fin n → ℕ) (x : Fin n) :
    derivVec V x = x.val * V x := by
  rfl

/-- Second coordinate-weighted derivative vector $(\partial^2 V)_x = x^2 V_x$. -/
def deriv2Vec {n : ℕ} (V : Fin n → ℕ) (x : Fin n) : ℕ :=
  x.val ^ 2 * V x

/-- Coordinate evaluation of `deriv2Vec`. -/
theorem deriv2Vec_apply {n : ℕ} (V : Fin n → ℕ) (x : Fin n) :
    deriv2Vec V x = x.val ^ 2 * V x := by
  rfl

/-- Hashed length-`m` vector $(h V)_r = \sum_{x : h(x) = r} V_x$. -/
def hashVec {n m : ℕ} (h : ℕ → ZMod m) (V : Fin n → ℕ) (r : Fin m) : ℕ :=
  ∑ x : Fin n, if h x.val = finToZMod r then V x else 0

/-- Coordinate evaluation of `hashVec`. -/
theorem hashVec_apply {n m : ℕ} (h : ℕ → ZMod m) (V : Fin n → ℕ) (r : Fin m) :
    hashVec h V r = ∑ x : Fin n, if h x.val = finToZMod r then V x else 0 := by
  rfl

/-- Support of `derivVec V` is contained in `supp V`. -/
theorem supp_derivVec_subset {n : ℕ} (V : Fin n → ℕ) : supp (derivVec V) ⊆ supp V := by
  intro x hx
  rw [mem_supp_iff, derivVec] at hx
  rw [mem_supp_iff]
  intro h0; exact hx (by simp [h0])

/-- Support of `deriv2Vec V` is contained in `supp V`. -/
theorem supp_deriv2Vec_subset {n : ℕ} (V : Fin n → ℕ) : supp (deriv2Vec V) ⊆ supp V := by
  intro x hx
  rw [mem_supp_iff, deriv2Vec] at hx
  rw [mem_supp_iff]
  intro h0; exact hx (by simp [h0])

/-- Support of `hashVec h V` has size at most `|supp V|`. -/
theorem card_supp_hashVec_le {n m : ℕ} [NeZero m] (h : ℕ → ZMod m) (V : Fin n → ℕ) :
    (supp (hashVec h V)).card ≤ (supp V).card := by
  have hsub : supp (hashVec h V) ⊆ (supp V).image (fun x : Fin n ↦ zmodToFin (h x.val)) := by
    intro r hr
    rw [mem_supp_iff_pos, hashVec, Finset.sum_pos_iff] at hr
    obtain ⟨x, _, hpos⟩ := hr
    split_ifs at hpos with hx
    · exact Finset.mem_image.mpr ⟨x, mem_supp_iff_pos.mpr hpos, by rw [hx, zmodToFin_finToZMod]⟩
    · omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- General cyclic sparsity bound for almost-additive hashing (`lem:reduced_sparsity`, part 1). -/
theorem reduced_cyclic_sparsity_le {n m : ℕ} [NeZero m] {h : ℕ → ZMod m} {Φ : Finset (ZMod m)}
    (hadd : ∀ x y : ℕ, x < n → y < n → ∃ φ ∈ Φ, h x + h y = h (x + y) + φ)
    {A B P Q : Fin n → ℕ} (hP : supp P ⊆ supp A) (hQ : supp Q ⊆ supp B) :
    (supp (cyclicConvNat (hashVec h P) (hashVec h Q))).card ≤ Φ.card * (supp (conv A B)).card := by
  let target : Finset (Fin m) :=
    (supp (conv A B)).biUnion fun z ↦ Φ.image fun φ ↦ zmodToFin (h z.val + φ)
  have hsub : supp (cyclicConvNat (hashVec h P) (hashVec h Q)) ⊆ target := by
    intro r hr
    rw [mem_supp_iff_pos, cyclicConvNat_eq_sum] at hr
    obtain ⟨r₁, -, hr'⟩ := Finset.sum_pos_iff.mp hr
    obtain ⟨r₂, -, hr''⟩ := Finset.sum_pos_iff.mp hr'
    split_ifs at hr'' with hr12
    · have h1 : 0 < hashVec h P r₁ := Nat.pos_of_mul_pos_right hr''
      have h2 : 0 < hashVec h Q r₂ := Nat.pos_of_mul_pos_left hr''
      rw [hashVec, Finset.sum_pos_iff] at h1 h2
      obtain ⟨x, -, hx_pos⟩ := h1
      obtain ⟨y, -, hy_pos⟩ := h2
      split_ifs at hx_pos with hxr1
      · split_ifs at hy_pos with hyr2
        · have hxA : x ∈ supp A := hP (mem_supp_iff_pos.mpr hx_pos)
          have hyB : y ∈ supp B := hQ (mem_supp_iff_pos.mpr hy_pos)
          let z : Fin (2 * n - 1) := ⟨x.val + y.val, by omega⟩
          have hzC : z ∈ supp (conv A B) := mem_supp_conv_iff.mpr ⟨x, hxA, y, hyB, rfl⟩
          obtain ⟨φ, hφ, hφeq⟩ := hadd x.val y.val x.isLt y.isLt
          have hr_eq : finToZMod r = h z.val + φ := by
            rw [← hr12, finToZMod_add, ← hxr1, ← hyr2]
            exact hφeq
          have hr_fin : zmodToFin (h z.val + φ) = r := by rw [← hr_eq, zmodToFin_finToZMod]
          exact Finset.mem_biUnion.mpr ⟨z, hzC, Finset.mem_image.mpr ⟨φ, hφ, hr_fin⟩⟩
        · omega
      · omega
    · omega
  calc (supp (cyclicConvNat (hashVec h P) (hashVec h Q))).card
      ≤ target.card := Finset.card_le_card hsub
    _ ≤ ∑ z ∈ supp (conv A B), (Φ.image fun φ ↦ zmodToFin (h z.val + φ)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _z ∈ supp (conv A B), Φ.card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
    _ = Φ.card * (supp (conv A B)).card := by simp [mul_comm]

/-- Ordinary convolution sparsity is at most twice the cyclic convolution sparsity. -/
theorem card_supp_conv_le_two_mul_cyclic {m : ℕ} (P Q : Fin m → ℕ) :
    (supp (conv P Q)).card ≤ 2 * (supp (cyclicConvNat P Q)).card := by
  by_cases hm0 : m = 0
  · subst hm0; rw [supp_eq_filter]; simp
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let bucket : Fin m → Finset (Fin (2 * m - 1)) := fun r ↦
      if h : r.val + m < 2 * m - 1 then
        {⟨r.val, by omega⟩, ⟨r.val + m, h⟩}
      else {⟨r.val, by omega⟩}
    let target : Finset (Fin (2 * m - 1)) := (supp (cyclicConvNat P Q)).biUnion bucket
    have hsub : supp (conv P Q) ⊆ target := by
      intro q hq
      have hq_pos : 0 < conv P Q q := mem_supp_iff_pos.mp hq
      let r : Fin m := ⟨q.val % m, Nat.mod_lt _ hm⟩
      have hcyc_pos : 0 < cyclicConvNat P Q r := by
        rw [cyclicConvNat_eq_fold_conv]
        by_cases hlt : q.val < m
        · have hr_val : r.val = q.val := Nat.mod_eq_of_lt hlt
          have hq_eq : (⟨r.val, by omega⟩ : Fin (2 * m - 1)) = q := Fin.ext hr_val
          rw [hq_eq]; omega
        · have hr_val : r.val = q.val - m := by
            have h1 : q.val - m < m := by omega
            dsimp [r]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1]
          have hrm : r.val + m < 2 * m - 1 := by omega
          have hq_eq : (⟨r.val + m, hrm⟩ : Fin (2 * m - 1)) = q := Fin.ext (by dsimp only; omega)
          simp only [hrm, ↓reduceDIte, hq_eq]; omega
      have hr_supp : r ∈ supp (cyclicConvNat P Q) := mem_supp_iff_pos.mpr hcyc_pos
      refine Finset.mem_biUnion.mpr ⟨r, hr_supp, ?_⟩
      dsimp only [bucket]
      by_cases hlt : q.val < m
      · have hr_val : r.val = q.val := Nat.mod_eq_of_lt hlt
        have hq_eq : (⟨r.val, by omega⟩ : Fin (2 * m - 1)) = q := Fin.ext hr_val
        split_ifs <;> simp [hq_eq]
      · have hr_val : r.val = q.val - m := by
          have h1 : q.val - m < m := by omega
          dsimp [r]; rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt h1]
        have hrm : r.val + m < 2 * m - 1 := by omega
        have hq_eq : (⟨r.val + m, hrm⟩ : Fin (2 * m - 1)) = q := Fin.ext (by dsimp only; omega)
        simp only [hrm, ↓reduceDIte]
        simp [hq_eq]
    calc (supp (conv P Q)).card
        ≤ target.card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ supp (cyclicConvNat P Q), (bucket r).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ supp (cyclicConvNat P Q), 2 := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          dsimp only [bucket]
          split_ifs
          · exact Finset.card_le_two
          · simp
      _ = 2 * (supp (cyclicConvNat P Q)).card := by simp [mul_comm]

/-- **Lemma `lem:reduced_sparsity` (Sparsity of the reduced convolutions,
Vaughn `main.tex:688-698`)**:
For `P ∈ {A, ∂A, ∂²A}` and `Q ∈ {B, ∂B, ∂²B}` and any almost-additive hash `h` with offset set `Φ`,
`|supp(hP ⋆_m hQ)| ≤ |Φ| * t` and `|supp(hP ⋆ hQ)| ≤ 2 * |Φ| * t`. -/
theorem reduced_sparsity {n m : ℕ} [NeZero m] {h : ℕ → ZMod m} {Φ : Finset (ZMod m)}
    (hadd : ∀ x y : ℕ, x < n → y < n → ∃ φ ∈ Φ, h x + h y = h (x + y) + φ)
    {A B P Q : Fin n → ℕ}
    (hP : P = A ∨ P = derivVec A ∨ P = deriv2Vec A)
    (hQ : Q = B ∨ Q = derivVec B ∨ Q = deriv2Vec B) :
    (supp (cyclicConvNat (hashVec h P) (hashVec h Q))).card ≤ Φ.card * (supp (conv A B)).card ∧
    (supp (conv (hashVec h P) (hashVec h Q))).card ≤ 2 * Φ.card * (supp (conv A B)).card := by
  have hPsub : supp P ⊆ supp A := by
    rcases hP with rfl | rfl | rfl
    · exact Finset.Subset.refl _
    · exact supp_derivVec_subset A
    · exact supp_deriv2Vec_subset A
  have hQsub : supp Q ⊆ supp B := by
    rcases hQ with rfl | rfl | rfl
    · exact Finset.Subset.refl _
    · exact supp_derivVec_subset B
    · exact supp_deriv2Vec_subset B
  have hcyc := reduced_cyclic_sparsity_le hadd hPsub hQsub
  have hord := (card_supp_conv_le_two_mul_cyclic (hashVec h P) (hashVec h Q)).trans
    (Nat.mul_le_mul_left 2 hcyc)
  exact ⟨hcyc, by simpa [mul_assoc] using hord⟩

end Papers.arxiv_2608_16123
