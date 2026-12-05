module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shimon Kogan, Merav Parter, "Multi-Source
   Reachability in Near-Optimal Time", arXiv:2606.25612, https://arxiv.org/abs/2606.25612.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_25612.Direachability
public import Papers.arxiv_2606_25612.RuntimeRecurrence
public import Papers.arxiv_2606_25612.WordRAMPrimitives
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Word-RAM DAG Reachability Subroutines and Dyadic Sum Identities

This module provides the dyadic `lowBitPow` grouping lemmas, pure-integer source-splitting lemma,
scratch/frame contracts, and compiled helper subroutines (`direachSetupCode`, `initReachCode`,
`lowBitPowCode`, `extractRSubCode`, `extractESubCode`) used by `WordRAMDireachability.lean`.

## Main definitions

* `Papers.arxiv_2606_25612.mmScratchMax`, `Papers.arxiv_2606_25612.direachScratch`,
  `Papers.arxiv_2606_25612.direachWordBound`, `Papers.arxiv_2606_25612.dReg`
* `Papers.arxiv_2606_25612.DireachFrame`, `Papers.arxiv_2606_25612.DireachDisjoint`

## Main results

* `Papers.arxiv_2606_25612.sum_lowBitPow_Ico`, `Papers.arxiv_2606_25612.div_ceil_chunk_spec`
* `Papers.arxiv_2606_25612.initReachCode_spec`, `Papers.arxiv_2606_25612.lowBitPowCode_spec`
* `Papers.arxiv_2606_25612.extractRSubCode_spec`, `Papers.arxiv_2606_25612.extractESubCode_spec`
-/

public section

namespace Papers.arxiv_2606_25612

open Cslib.WordRAM
open scoped BigOperators

/-! ### Dyadic `lowBitPow` identities and pure-integer chunk splitting -/

/-- Uniqueness of the 2-adic factorization `m = (2 * q + 1) * 2 ^ h`. -/
theorem lowBitPow_eq_of_odd_mul_two_pow {m h q : ℕ} (hm : m = (2 * q + 1) * 2 ^ h) :
    lowBitPow m = 2 ^ h := by
  have hpos : 0 < m := by
    have : 0 < 2 ^ h := Nat.two_pow_pos h
    rw [hm]; exact Nat.mul_pos (by omega) this
  obtain ⟨h', q', hlb, hm'⟩ := lowBitPow_spec hpos
  suffices h' = h by rw [hlb, this]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdiv : 2 ^ (h' + 1) ∣ 2 ^ h := Nat.pow_dvd_pow 2 (by omega)
    have hdivm : 2 ^ (h' + 1) ∣ m := dvd_trans hdiv ⟨2 * q + 1, by rw [hm]; ring⟩
    rw [hm', pow_succ] at hdivm
    obtain ⟨t, ht⟩ := hdivm
    have hEq : (2 * q' + 1) * 2 ^ h' = (2 * t) * 2 ^ h' := by linarith
    have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos h') hEq
    omega
  · have hdiv : 2 ^ (h + 1) ∣ 2 ^ h' := Nat.pow_dvd_pow 2 (by omega)
    have hdivm : 2 ^ (h + 1) ∣ m := dvd_trans hdiv ⟨2 * q' + 1, by rw [hm']; ring⟩
    rw [hm, pow_succ] at hdivm
    obtain ⟨t, ht⟩ := hdivm
    have hEq : (2 * q + 1) * 2 ^ h = (2 * t) * 2 ^ h := by linarith
    have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos h) hEq
    omega

/-- `lowBitPow (2 ^ k) = 2 ^ k`. -/
theorem lowBitPow_two_pow (k : ℕ) : lowBitPow (2 ^ k) = 2 ^ k :=
  lowBitPow_eq_of_odd_mul_two_pow (q := 0) (by ring)

/-- For `1 ≤ m < 2 ^ k`, `lowBitPow m = 2 ^ h` with `h < k`, `lowBitPow m ≤ m`, and
`m + lowBitPow m ≤ 2 ^ k`. -/
theorem lowBitPow_bounds_of_lt_two_pow {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < 2 ^ k) :
    ∃ h q : ℕ, h < k ∧ lowBitPow m = 2 ^ h ∧ m = (2 * q + 1) * 2 ^ h ∧
      2 ^ h ≤ m ∧ m + 2 ^ h ≤ 2 ^ k := by
  obtain ⟨h, q, hlb, hmq⟩ := lowBitPow_spec (by omega : 0 < m)
  have h2le : 2 ^ h ≤ m := by rw [hmq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have h2lt : 2 ^ h < 2 ^ k := lt_of_le_of_lt h2le hmk
  have hhk : h < k := by
    by_contra hge
    have : 2 ^ k ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have h2k : 2 ^ k = 2 ^ (k - h) * 2 ^ h := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hhk)]
  have h2kh_even : 2 ^ (k - h) = 2 * 2 ^ (k - h - 1) := by
    have : k - h = (k - h - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hq_lt : 2 * q + 1 < 2 ^ (k - h) := by
    rw [hmq, h2k] at hmk
    exact Nat.lt_of_mul_lt_mul_right hmk
  have hq_le : 2 * q + 2 ≤ 2 ^ (k - h) := by omega
  have hadd_le : m + 2 ^ h ≤ 2 ^ k := by
    rw [hmq, h2k]
    calc (2 * q + 1) * 2 ^ h + 2 ^ h = (2 * q + 2) * 2 ^ h := by ring
      _ ≤ 2 ^ (k - h) * 2 ^ h := Nat.mul_le_mul_right _ hq_le
  exact ⟨h, q, hhk, hlb, hmq, h2le, hadd_le⟩

/-- Adding `2 ^ k` does not change `lowBitPow m` when `1 ≤ m < 2 ^ k`. -/
theorem lowBitPow_add_two_pow {k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < 2 ^ k) :
    lowBitPow (2 ^ k + m) = lowBitPow m := by
  obtain ⟨h, q, hhk, hlb, hmq, _, _⟩ := lowBitPow_bounds_of_lt_two_pow hm1 hmk
  have h2k : 2 ^ k = 2 * 2 ^ (k - h - 1) * 2 ^ h := by
    have h1 : 2 ^ k = 2 ^ (k - h) * 2 ^ h := by rw [← pow_add, Nat.sub_add_cancel (le_of_lt hhk)]
    have h2 : 2 ^ (k - h) = 2 * 2 ^ (k - h - 1) := by
      have hexp : k - h = (k - h - 1) + 1 := by omega
      conv_lhs => rw [hexp, pow_succ']
    rw [h1, h2]
  have hsum : 2 ^ k + m = (2 * (2 ^ (k - h - 1) + q) + 1) * 2 ^ h := by
    rw [h2k, hmq]; ring
  rw [lowBitPow_eq_of_odd_mul_two_pow hsum, hlb]

/-- Grouping a dyadic sum over `m ∈ [1, 2 ^ k)` by `b = lowBitPow m = 2 ^ h`: each level
`h ∈ [0, k)` appears exactly `2 ^ (k - 1 - h)` times. -/
theorem sum_lowBitPow_Ico (f : ℕ → ℕ) :
    ∀ k : ℕ, ∑ m ∈ Finset.Ico 1 (2 ^ k), f (lowBitPow m) =
      ∑ h ∈ Finset.range k, 2 ^ (k - 1 - h) * f (2 ^ h)
  | 0 => by simp
  | k + 1 => by
    have h2k1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h2k2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [← Finset.sum_Ico_consecutive (f := fun m ↦ f (lowBitPow m)) h2k1 h2k2]
    have hmid : Finset.Ico (2 ^ k) (2 ^ (k + 1)) =
        insert (2 ^ k) (Finset.Ico (2 ^ k + 1) (2 ^ (k + 1))) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hmid, Finset.sum_insert (by simp)]
    have hshift : ∑ m ∈ Finset.Ico (2 ^ k + 1) (2 ^ (k + 1)), f (lowBitPow m) =
        ∑ m ∈ Finset.Ico 1 (2 ^ k), f (lowBitPow m) := by
      refine Finset.sum_bij (fun m _ ↦ m - 2 ^ k) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_Ico] at hm ⊢; rw [pow_succ'] at hm; omega
      · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_Ico] at hm₁ hm₂; omega
      · intro b hb
        simp only [Finset.mem_Ico] at hb
        refine ⟨2 ^ k + b, ?_, by omega⟩
        simp only [Finset.mem_Ico]; rw [pow_succ']; omega
      · intro m hm
        simp only [Finset.mem_Ico] at hm
        have h1 : 1 ≤ m - 2 ^ k := by omega
        have h2 : m - 2 ^ k < 2 ^ k := by rw [pow_succ'] at hm; omega
        have hadd : 2 ^ k + (m - 2 ^ k) = m := by omega
        rw [← hadd, lowBitPow_add_two_pow h1 h2, hadd]
    rw [hshift, lowBitPow_two_pow, sum_lowBitPow_Ico f k, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
    have h2sum : 2 * ∑ h ∈ Finset.range k, 2 ^ (k - 1 - h) * f (2 ^ h) =
        ∑ h ∈ Finset.range k, 2 ^ (k - h) * f (2 ^ h) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun h hh ↦ ?_
      rw [Finset.mem_range] at hh
      have hexp : k - h = (k - 1 - h) + 1 := by omega
      rw [hexp, pow_succ', mul_assoc]
    linarith

/-- Pure-integer source-splitting lemma: for `1 ≤ a ≤ ⌈(2^k)^σ⌉` (`σ ≤ 1`), `h < k`, `b = 2^h`,
and `q = 2^(k - h)`, setting `chunk = (a + q - 1) / q` satisfies `1 ≤ chunk`,
`chunk ≤ ⌈b^σ⌉`, and `(a + chunk - 1) / chunk ≤ q`. -/
theorem div_ceil_chunk_spec {σ : ℝ} (hσ1 : σ ≤ 1) {k h a : ℕ} (hhk : h < k) (ha1 : 1 ≤ a)
    (ha_le : a ≤ Nat.ceil (((2 ^ k : ℕ) : ℝ) ^ σ)) :
    let b := 2 ^ h
    let q := 2 ^ (k - h)
    let chunk := (a + q - 1) / q
    1 ≤ chunk ∧ chunk ≤ Nat.ceil ((b : ℝ) ^ σ) ∧ (a + chunk - 1) / chunk ≤ q := by
  intro b q chunk
  have hq1 : 1 ≤ q := Nat.one_le_two_pow
  have hch1 : 1 ≤ chunk := by
    dsimp only [chunk]; rw [Nat.le_div_iff_mul_le hq1]; omega
  have hj_le : k - h ≤ k := by omega
  have hkh : k - (k - h) = h := by omega
  obtain ⟨_, ha_qc, _⟩ := source_split_chunks_le hσ1 hj_le ha_le
  rw [hkh] at ha_qc
  have hch_le : chunk ≤ Nat.ceil ((b : ℝ) ^ σ) := by
    dsimp only [chunk, b, q] at hq1 ⊢
    rw [Nat.div_le_iff_le_mul_add_pred hq1]
    have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
    rw [hcast] at ha_qc
    omega
  have ha_le_qch : a ≤ q * chunk := by
    have hdiv : q * chunk + (a + q - 1) % q = a + q - 1 := Nat.div_add_mod (a + q - 1) q
    have hmod : (a + q - 1) % q < q := Nat.mod_lt _ hq1
    omega
  have hchunks : (a + chunk - 1) / chunk ≤ q := by
    rw [Nat.div_le_iff_le_mul_add_pred hch1]
    have : q * chunk = chunk * q := Nat.mul_comm _ _
    omega
  exact ⟨hch1, hch_le, hchunks⟩

/-! ### Scratch layout, register frame, and helper subroutines -/

/-- Maximum scratch workspace of `mm` over all matrix sizes `b ∈ [1, N]`. -/
@[expose] def mmScratchMax {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (N : ℕ) : ℕ :=
  (Finset.Icc 1 N).sup mm.scratch

theorem le_mmScratchMax {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    {b N : ℕ} (hb1 : 1 ≤ b) (hbN : b ≤ N) :
    mm.scratch b ≤ mmScratchMax mm N :=
  Finset.le_sup (f := mm.scratch) (Finset.mem_Icc.mpr ⟨hb1, hbN⟩)

/-- Upper bound on `mmScratchMax mm N` from a pointwise bound on `mm.scratch`. -/
theorem mmScratchMax_le_of_le {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    {N B : ℕ} (h : ∀ b, 1 ≤ b → b ≤ N → mm.scratch b ≤ B) :
    mmScratchMax mm N ≤ B :=
  Finset.sup_le fun b hb ↦ by
    rw [Finset.mem_Icc] at hb
    exact h b hb.1 hb.2

/-- Scratch memory size required by `direachReachCode mm` on `a` sources and `N` vertices. -/
@[expose] def direachScratch {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (a N : ℕ) : ℕ :=
  2 * (a * N) + N * N + mmScratchMax mm N

/-- Additive breakdown of `direachScratch`. -/
theorem direachScratch_eq_add {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (a N : ℕ) :
    direachScratch mm a N = 2 * (a * N) + N * N + mmScratchMax mm N := rfl

/-- Word-width upper bound sufficient for every address and value in `direachReachCode mm`. -/
@[expose] def direachWordBound {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (a N baseG baseS baseR baseScr : ℕ) : ℕ :=
  max (max (baseG + N * N) (baseS + a))
    (max (baseR + a * N) (baseScr + direachScratch mm a N)) +
    N ^ 3 + 2 * (a * N) + 2 * N + 32

/-- Additive breakdown of `direachWordBound`. -/
theorem direachWordBound_eq_sum {σ : ℝ} {T : ℕ → ℕ} {r : ℕ} (mm : RectMatMulSubroutine σ T r)
    (a N baseG baseS baseR baseScr : ℕ) :
    direachWordBound mm a N baseG baseS baseR baseScr =
      max (max (baseG + N * N) (baseS + a))
        (max (baseR + a * N) (baseScr + direachScratch mm a N)) +
        N ^ 3 + 2 * (a * N) + 2 * N + 32 := rfl

/-- Caller register `k` (`0 ≤ k < 24`) in the `Fin (r + 36)` frame of `direachReachCode`, disjoint
from the `Fin (r + 12)` register space of `splitMatMulCode mm`. -/
@[expose] def dReg (r : ℕ) (k : Fin 24) : Fin (r + 36) :=
  ⟨r + 12 + k.val, by omega⟩

/-- Numeric index of caller register `dReg r k`. -/
theorem dReg_val (r : ℕ) (k : Fin 24) : (dReg r k).val = r + 12 + k.val := rfl

theorem dReg_eq_iff {r : ℕ} {k₁ k₂ : Fin 24} : dReg r k₁ = dReg r k₂ ↔ k₁ = k₂ := by
  constructor
  · intro h; ext; have := congrArg Fin.val h; simp only [dReg] at this; omega
  · rintro rfl; rfl

/-- Persistent caller register invariant of `direachReachCode`. -/
structure DireachFrame {r : ℕ} (a N baseG baseS baseR baseScr : ℕ) (s : Data (r + 36)) : Prop where
  hA : s.regs (dReg r 0) = a
  hN : s.regs (dReg r 1) = N
  hBaseG : s.regs (dReg r 2) = baseG
  hBaseS : s.regs (dReg r 3) = baseS
  hBaseR : s.regs (dReg r 4) = baseR
  hBaseScr : s.regs (dReg r 5) = baseScr
  hZero : s.regs (dReg r 6) = 0
  hOne : s.regs (dReg r 7) = 1
  hRsub : s.regs (dReg r 8) = baseScr
  hEsub : s.regs (dReg r 9) = baseScr + a * N
  hZ : s.regs (dReg r 10) = baseScr + a * N + N * N
  hMM : s.regs (dReg r 11) = baseScr + 2 * (a * N) + N * N

/-- Memory disjointness contract for `direachReachCode`. -/
structure DireachDisjoint (a N baseG baseS baseR baseScr scrLen : ℕ) : Prop where
  hRG : DisjointRange baseR (a * N) baseG (N * N)
  hRS : DisjointRange baseR (a * N) baseS a
  hSG : DisjointRange baseScr scrLen baseG (N * N)
  hSS : DisjointRange baseScr scrLen baseS a
  hSR : DisjointRange baseScr scrLen baseR (a * N)

theorem DireachFrame.of_agree {r a N baseG baseS baseR baseScr : ℕ}
    {s₁ s₂ : Data (r + 36)} (hf : DireachFrame a N baseG baseS baseR baseScr s₁)
    (hag : ∀ k : Fin 24, k.val < 12 → s₂.regs (dReg r k) = s₁.regs (dReg r k)) :
    DireachFrame a N baseG baseS baseR baseScr s₂ :=
  ⟨(hag 0 (by decide)).trans hf.hA, (hag 1 (by decide)).trans hf.hN,
   (hag 2 (by decide)).trans hf.hBaseG, (hag 3 (by decide)).trans hf.hBaseS,
   (hag 4 (by decide)).trans hf.hBaseR, (hag 5 (by decide)).trans hf.hBaseScr,
   (hag 6 (by decide)).trans hf.hZero, (hag 7 (by decide)).trans hf.hOne,
   (hag 8 (by decide)).trans hf.hRsub, (hag 9 (by decide)).trans hf.hEsub,
   (hag 10 (by decide)).trans hf.hZ, (hag 11 (by decide)).trans hf.hMM⟩

theorem fin_addr_lt {a b : ℕ} (i : Fin a) (j : Fin b) : i.val * b + j.val < a * b := by
  have hm : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
  have ha : i.val * b + b = (i.val + 1) * b := by ring
  omega

theorem direach_fits_G {σ : ℝ} {T : ℕ → ℕ} {r a N baseG baseS baseR baseScr w : ℕ}
    {mm : RectMatMulSubroutine σ T r}
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) :
    Fits w (baseG + N * N) :=
  hfit.of_le (by
    have h1 := le_max_left (baseG + N * N) (baseS + a)
    have h2 := le_max_left (max (baseG + N * N) (baseS + a))
      (max (baseR + a * N) (baseScr + direachScratch mm a N))
    dsimp only [direachWordBound]; omega)

theorem direach_fits_S {σ : ℝ} {T : ℕ → ℕ} {r a N baseG baseS baseR baseScr w : ℕ}
    {mm : RectMatMulSubroutine σ T r}
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) :
    Fits w (baseS + a) :=
  hfit.of_le (by
    have h1 := le_max_right (baseG + N * N) (baseS + a)
    have h2 := le_max_left (max (baseG + N * N) (baseS + a))
      (max (baseR + a * N) (baseScr + direachScratch mm a N))
    dsimp only [direachWordBound]; omega)

theorem direach_fits_R {σ : ℝ} {T : ℕ → ℕ} {r a N baseG baseS baseR baseScr w : ℕ}
    {mm : RectMatMulSubroutine σ T r}
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) :
    Fits w (baseR + a * N) :=
  hfit.of_le (by
    have h1 := le_max_left (baseR + a * N) (baseScr + direachScratch mm a N)
    have h2 := le_max_right (max (baseG + N * N) (baseS + a))
      (max (baseR + a * N) (baseScr + direachScratch mm a N))
    dsimp only [direachWordBound]; omega)

theorem direach_fits_Scr {σ : ℝ} {T : ℕ → ℕ} {r a N baseG baseS baseR baseScr w : ℕ}
    {mm : RectMatMulSubroutine σ T r}
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) :
    Fits w (baseScr + direachScratch mm a N) :=
  hfit.of_le (by
    have h1 := le_max_right (baseR + a * N) (baseScr + direachScratch mm a N)
    have h2 := le_max_right (max (baseG + N * N) (baseS + a))
      (max (baseR + a * N) (baseScr + direachScratch mm a N))
    dsimp only [direachWordBound]; omega)

theorem direach_fits_small {σ : ℝ} {T : ℕ → ℕ} {r a N baseG baseS baseR baseScr w v : ℕ}
    {mm : RectMatMulSubroutine σ T r}
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr))
    (hv : v ≤ N ^ 3 + 2 * (a * N) + 2 * N + 32) :
    Fits w v :=
  hfit.of_le (by dsimp only [direachWordBound]; omega)


/-- One step of a variable-cost `while` loop under `ExecWithin`. -/
theorem execLoopIter {B : Basis} {r w T₁ T₂ : ℕ} {c : Cond r} {body : Code B r}
    {x y z : Data r} (hc : c.Holds x) (h₁ : ExecWithin w body x y T₁)
    (h₂ : ExecWithin w (.loop c body) y z T₂) :
    ExecWithin w (.loop c body) x z (T₁ + T₂ + 2) := by
  obtain ⟨m, hm, h1⟩ := h₁
  obtain ⟨n, hn, h2⟩ := h₂
  exact ⟨m + n + 2, by omega, Exec.loop_iter hc h1 h2⟩

/-! ### 1. Setup and initialization of `R[i, u] = adj[S[i], u]` -/

/-- Initializes constant registers (`0`, `1`) and scratch base addresses (`R_sub`, `E_sub`, `Z`,
`MM`) in the `DireachFrame` register file. -/
def direachSetupCode (r : ℕ) : Code .standard (r + 36) :=
  let rA := dReg r 0; let rN := dReg r 1; let rScr := dReg r 5
  let r0 := dReg r 6; let r1 := dReg r 7
  let rRsub := dReg r 8; let rEsub := dReg r 9; let rZ := dReg r 10; let rMM := dReg r 11
  let rTmp := dReg r 23; let rVal := dReg r 22
  ram[
    r0 ← #0;
    r1 ← #1;
    rRsub ← rScr;
    rTmp ← rA * rN;
    rEsub ← rRsub + rTmp;
    rVal ← rN * rN;
    rZ ← rEsub + rVal;
    rMM ← rZ + rTmp
  ]

theorem direachSetupCode_spec {σ : ℝ} {T : ℕ → ℕ} {r a N baseG baseS baseR baseScr w : ℕ}
    {mm : RectMatMulSubroutine σ T r}
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) {x : Data (r + 36)}
    (h0 : x.regs (dReg r 0) = a) (h1 : x.regs (dReg r 1) = N)
    (h2 : x.regs (dReg r 2) = baseG) (h3 : x.regs (dReg r 3) = baseS)
    (h4 : x.regs (dReg r 4) = baseR) (h5 : x.regs (dReg r 5) = baseScr) :
    ∃ y : Data (r + 36),
      ExecWithin w (direachSetupCode r) x y 8 ∧
      DireachFrame a N baseG baseS baseR baseScr y ∧
      y.mem = x.mem := by
  have hfs := direach_fits_Scr hfit
  have hscr_eq : direachScratch mm a N = 2 * (a * N) + N * N + mmScratchMax mm N := rfl
  let s1 := x.set (dReg r 6) 0
  let s2 := s1.set (dReg r 7) 1
  let s3 := s2.set (dReg r 8) baseScr
  let s4 := s3.set (dReg r 23) (a * N)
  let s5 := s4.set (dReg r 9) (baseScr + a * N)
  let s6 := s5.set (dReg r 22) (N * N)
  let s7 := s6.set (dReg r 10) (baseScr + a * N + N * N)
  let s8 := s7.set (dReg r 11) (baseScr + 2 * (a * N) + N * N)
  have e1 : ExecWithin (B := .standard) w (.op (.const (dReg r 6) 0)) x s1 1 :=
    execConst (hfit.of_le (Nat.zero_le _))
  have e2 : ExecWithin (B := .standard) w (.op (.const (dReg r 7) 1)) s1 s2 1 :=
    execConst (direach_fits_small hfit (by omega))
  have e3 : ExecWithin (B := .standard) w (.op (.copy (dReg r 8) (dReg r 5))) s2 s3 1 :=
    execCopy (by simp [s2, s1, dReg_eq_iff, h5])
  have e4 : ExecWithin (B := .standard) w
      (.op (.bin .mul (dReg r 23) (dReg r 0) (dReg r 1))) s3 s4 1 :=
    execBin (by simp [BinOp.eval, s3, s2, s1, dReg_eq_iff, h0, h1])
      (hfs.of_le (by omega))
  have e5 : ExecWithin (B := .standard) w
      (.op (.bin .add (dReg r 9) (dReg r 8) (dReg r 23))) s4 s5 1 :=
    execBin (by simp [BinOp.eval, s4, s3, dReg_eq_iff]) (hfs.of_le (by omega))
  have e6 : ExecWithin (B := .standard) w
      (.op (.bin .mul (dReg r 22) (dReg r 1) (dReg r 1))) s5 s6 1 :=
    execBin (by simp [BinOp.eval, s5, s4, s3, s2, s1, dReg_eq_iff, h1]) (hfs.of_le (by omega))
  have e7 : ExecWithin (B := .standard) w
      (.op (.bin .add (dReg r 10) (dReg r 9) (dReg r 22))) s6 s7 1 :=
    execBin (by simp [BinOp.eval, s6, s5, dReg_eq_iff]) (hfs.of_le (by omega))
  have e8 : ExecWithin (B := .standard) w
      (.op (.bin .add (dReg r 11) (dReg r 10) (dReg r 23))) s7 s8 1 :=
    execBin (by simp [BinOp.eval, s7, s6, s5, s4, dReg_eq_iff]; ring) (hfs.of_le (by omega))
  refine ⟨s8, (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8))))))).mono (by omega),
    ⟨by simp [s8, s7, s6, s5, s4, s3, s2, s1, dReg_eq_iff, h0],
     by simp [s8, s7, s6, s5, s4, s3, s2, s1, dReg_eq_iff, h1],
     by simp [s8, s7, s6, s5, s4, s3, s2, s1, dReg_eq_iff, h2],
     by simp [s8, s7, s6, s5, s4, s3, s2, s1, dReg_eq_iff, h3],
     by simp [s8, s7, s6, s5, s4, s3, s2, s1, dReg_eq_iff, h4],
     by simp [s8, s7, s6, s5, s4, s3, s2, s1, dReg_eq_iff, h5],
     by simp [s8, s7, s6, s5, s4, s3, s2, s1, dReg_eq_iff],
     by simp [s8, s7, s6, s5, s4, s3, s2, dReg_eq_iff],
     by simp [s8, s7, s6, s5, s4, s3, dReg_eq_iff],
     by simp [s8, s7, s6, s5, dReg_eq_iff],
     by simp [s8, s7, dReg_eq_iff],
     by simp [s8]⟩, rfl⟩

/-- Inner loop body copying one entry from row `S[i]` of the adjacency matrix into row `i` of
`R`. -/
def initReachInnerBody (r : ℕ) : Code .standard (r + 36) :=
  let r1 := dReg r 7; let rJ := dReg r 18; let rSrcRow := dReg r 19; let rDstRow := dReg r 20
  let rAddr := dReg r 21; let rVal := dReg r 22
  ram[
    rAddr ← rSrcRow + rJ;
    rVal ← *rAddr;
    rAddr ← rDstRow + rJ;
    *rAddr ← rVal;
    rJ ← rJ + r1
  ]

/-- Shared 5-instruction execution lemma for copying one row element from `srcRow + j` to
`dstRow + j` and incrementing `dReg r 18`. -/
private theorem exec_copyRowElem {r w srcRow dstRow j val : ℕ} {t : Data (r + 36)}
    (h1 : t.regs (dReg r 7) = 1) (hJ : t.regs (dReg r 18) = j)
    (hSrc : t.regs (dReg r 19) = srcRow) (hDst : t.regs (dReg r 20) = dstRow)
    (hMem : t.mem (srcRow + j) = val)
    (hfSrc : Fits w (srcRow + j)) (hfDst : Fits w (dstRow + j)) (hfJ : Fits w (j + 1)) :
    let t5 := ((((t.set (dReg r 21) (srcRow + j)).set (dReg r 22) val).set (dReg r 21)
      (dstRow + j)).write (dstRow + j) val).set (dReg r 18) (j + 1)
    ExecWithin w (initReachInnerBody r) t t5 5 := by
  let t1 := t.set (dReg r 21) (srcRow + j)
  let t2 := t1.set (dReg r 22) val
  let t3 := t2.set (dReg r 21) (dstRow + j)
  let t4 := t3.write (dstRow + j) val
  let t5 := t4.set (dReg r 18) (j + 1)
  have et1 : ExecWithin (B := .standard) w
      (.op (.bin .add (dReg r 21) (dReg r 19) (dReg r 18))) t t1 1 :=
    execBin (by simp [BinOp.eval, hSrc, hJ]) hfSrc
  have et2 : ExecWithin (B := .standard) w (.op (.load (dReg r 22) (dReg r 21))) t1 t2 1 :=
    execLoad (addr := srcRow + j) (by simp [t1]) (by simpa [t1] using hMem)
  have et3 : ExecWithin (B := .standard) w
      (.op (.bin .add (dReg r 21) (dReg r 20) (dReg r 18))) t2 t3 1 :=
    execBin (by simp [BinOp.eval, t2, t1, dReg_eq_iff, hDst, hJ]) hfDst
  have et4 : ExecWithin (B := .standard) w (.op (.store (dReg r 21) (dReg r 22))) t3 t4 1 :=
    execStore (by simp [t3]) (by simp [t3, t2, dReg_eq_iff])
  have et5 : ExecWithin (B := .standard) w
      (.op (.bin .add (dReg r 18) (dReg r 18) (dReg r 7))) t4 t5 1 :=
    execBin (by simp [BinOp.eval, t4, t3, t2, t1, dReg_eq_iff, hJ, h1]) hfJ
  exact (et1.seq (et2.seq (et3.seq (et4.seq et5)))).mono (by omega)

/-- Outer loop body copying the adjacency row of source `S[i]` into row `i` of `R`. -/
def initReachOuterBody (r : ℕ) : Code .standard (r + 36) :=
  let rN := dReg r 1; let rG := dReg r 2; let rS := dReg r 3; let rR := dReg r 4
  let r0 := dReg r 6; let r1 := dReg r 7; let rI := dReg r 17; let rJ := dReg r 18
  let rSrcRow := dReg r 19; let rDstRow := dReg r 20; let rAddr := dReg r 21
  .seq (ram[
    rAddr ← rS + rI;
    rSrcRow ← *rAddr;
    rSrcRow ← rSrcRow * rN;
    rSrcRow ← rG + rSrcRow;
    rDstRow ← rI * rN;
    rDstRow ← rR + rDstRow;
    rJ ← r0
  ]) (.seq (.loop (.lt rJ rN) (initReachInnerBody r)) (ram[ rI ← rI + r1 ]))

/-- Word-RAM routine initializing `R[i, u] = adj[S[i], u]` for all `i < a` and `u < N`. -/
def initReachCode (r : ℕ) : Code .standard (r + 36) :=
  .seq (.op (.copy (dReg r 17) (dReg r 6)))
    (.loop (.lt (dReg r 17) (dReg r 0)) (initReachOuterBody r))

theorem initReachCode_spec {σ : ℝ} {T : ℕ → ℕ} {r a N baseG baseS baseR baseScr w : ℕ}
    {mm : RectMatMulSubroutine σ T r}
    (G : Digraph (Fin N)) [DecidableRel G.Adj] (S : Fin a → Fin N)
    (hd : DireachDisjoint a N baseG baseS baseR baseScr (direachScratch mm a N))
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) {x : Data (r + 36)}
    (hf : DireachFrame a N baseG baseS baseR baseScr x)
    (hG : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG x.mem)
    (hS : ∀ i : Fin a, x.mem (baseS + i.val) = (S i).val) :
    ∃ y : Data (r + 36),
      ExecWithin w (initReachCode r) x y (a * (N * 7 + 12) + 3) ∧
      BoolMatAt (Matrix.of fun i u ↦ decide (G.Adj (S i) u)) baseR y.mem ∧
      DireachFrame a N baseG baseS baseR baseScr y ∧
      (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) → y.mem addr = x.mem addr) := by
  have hfG := direach_fits_G hfit
  have hfS := direach_fits_S hfit
  have hfR := direach_fits_R hfit
  let s0 := x.set (dReg r 17) 0
  have es0 : ExecWithin (B := .standard) w (.op (.copy (dReg r 17) (dReg r 6))) x s0 1 :=
    execCopy hf.hZero
  let OInv : ℕ → Data (r + 36) → Prop := fun i s ↦
    DireachFrame a N baseG baseS baseR baseScr s ∧
    (∀ i' : Fin a, i'.val < i → ∀ u : Fin N,
      s.mem (baseR + i'.val * N + u.val) = if G.Adj (S i') u then 1 else 0) ∧
    (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) → s.mem addr = x.mem addr)
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := a) (T := N * 7 + 10)
    (index := dReg r 17) (limit := dReg r 0) (body := initReachOuterBody r) (x := s0) OInv
    (fun s hs ↦ hs.1.hA)
    (fun s hs hi_lt ↦ by
      set i := s.regs (dReg r 17) with hi_eq
      let iFin : Fin a := ⟨i, hi_lt⟩
      have hSi_mem : s.mem (baseS + i) = (S iFin).val := by
        rw [hs.2.2 _ (hd.hRS.symm.not_mem_of_mem ⟨by omega, by omega⟩)]
        exact hS iFin
      have hSiN : (S iFin).val * N ≤ N * N := Nat.mul_le_mul_right N (le_of_lt (S iFin).isLt)
      have hiN : i * N ≤ a * N := Nat.mul_le_mul_right N (le_of_lt hi_lt)
      let p1 := s.set (dReg r 21) (baseS + i)
      let p2 := p1.set (dReg r 19) (S iFin).val
      let p3 := p2.set (dReg r 19) ((S iFin).val * N)
      let p4 := p3.set (dReg r 19) (baseG + (S iFin).val * N)
      let p5 := p4.set (dReg r 20) (i * N)
      let p6 := p5.set (dReg r 20) (baseR + i * N)
      let p7 := p6.set (dReg r 18) 0
      have ep1 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 21) (dReg r 3) (dReg r 17))) s p1 1 :=
        execBin (by simp [BinOp.eval, hs.1.hBaseS, hi_eq.symm]) (hfS.of_le (by omega))
      have ep2 : ExecWithin (B := .standard) w
          (.op (.load (dReg r 19) (dReg r 21))) p1 p2 1 :=
        execLoad (addr := baseS + i) (by simp [p1]) (by simpa [p1] using hSi_mem)
      have ep3 : ExecWithin (B := .standard) w
          (.op (.bin .mul (dReg r 19) (dReg r 19) (dReg r 1))) p2 p3 1 :=
        execBin (by simp [BinOp.eval, p2, p1, dReg_eq_iff, hs.1.hN]) (hfG.of_le (by omega))
      have ep4 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 19) (dReg r 2) (dReg r 19))) p3 p4 1 :=
        execBin (by simp [BinOp.eval, p3, p2, p1, dReg_eq_iff, hs.1.hBaseG])
          (hfG.of_le (by omega))
      have ep5 : ExecWithin (B := .standard) w
          (.op (.bin .mul (dReg r 20) (dReg r 17) (dReg r 1))) p4 p5 1 :=
        execBin (by simp [BinOp.eval, p4, p3, p2, p1, dReg_eq_iff, hs.1.hN, hi_eq.symm])
          (hfR.of_le (by omega))
      have ep6 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 20) (dReg r 4) (dReg r 20))) p5 p6 1 :=
        execBin (by simp [BinOp.eval, p5, p4, p3, p2, p1, dReg_eq_iff, hs.1.hBaseR])
          (hfR.of_le (by omega))
      have ep7 : ExecWithin (B := .standard) w (.op (.copy (dReg r 18) (dReg r 6))) p6 p7 1 :=
        execCopy (by simp [p6, p5, p4, p3, p2, p1, dReg_eq_iff, hs.1.hZero])
      have hp7_f : DireachFrame a N baseG baseS baseR baseScr p7 :=
        hs.1.of_agree fun k hk ↦ by
          have hne : ∀ m : Fin 24, m.val ≥ 12 → dReg r k ≠ dReg r m := fun m hm h ↦ by
            have := congrArg Fin.val (dReg_eq_iff.mp h); omega
          simp only [p7, p6, p5, p4, p3, p2, p1, Data.set_regs,
            Function.update_of_ne (hne 18 (by decide)),
            Function.update_of_ne (hne 20 (by decide)),
            Function.update_of_ne (hne 19 (by decide)),
            Function.update_of_ne (hne 21 (by decide))]
      let IInv : ℕ → Data (r + 36) → Prop := fun j t ↦
        DireachFrame a N baseG baseS baseR baseScr t ∧
        t.regs (dReg r 17) = i ∧
        t.regs (dReg r 19) = baseG + (S iFin).val * N ∧
        t.regs (dReg r 20) = baseR + i * N ∧
        (∀ i' : Fin a, i'.val < i → ∀ u : Fin N,
          t.mem (baseR + i'.val * N + u.val) = if G.Adj (S i') u then 1 else 0) ∧
        (∀ u : Fin N, u.val < j →
          t.mem (baseR + i * N + u.val) = if G.Adj (S iFin) u then 1 else 0) ∧
        (∀ addr, ¬ (baseR ≤ addr ∧ addr < baseR + a * N) → t.mem addr = x.mem addr)
      obtain ⟨q, hq_ex, hqP, _⟩ := ExecWithin.loop_count (w := w) (N := N) (T := 5)
        (index := dReg r 18) (limit := dReg r 1) (body := initReachInnerBody r) (x := p7) IInv
        (fun t ht ↦ ht.1.hN)
        (fun t ht hj_lt ↦ by
          set j := t.regs (dReg r 18) with hj_eq
          let jFin : Fin N := ⟨j, hj_lt⟩
          have hG_in : (S iFin).val * N + j < N * N := fin_addr_lt (S iFin) jFin
          have hR_in : i * N + j < a * N := fin_addr_lt iFin jFin
          have hG_mem : t.mem (baseG + (S iFin).val * N + j) =
              if G.Adj (S iFin) jFin then 1 else 0 := by
            rw [ht.2.2.2.2.2.2 _ (hd.hRG.symm.not_mem_of_mem ⟨by omega, by omega⟩)]
            simpa using hG (S iFin) jFin
          let t1 := t.set (dReg r 21) (baseG + (S iFin).val * N + j)
          let t2 := t1.set (dReg r 22) (if G.Adj (S iFin) jFin then 1 else 0)
          let t3 := t2.set (dReg r 21) (baseR + i * N + j)
          let t4 := t3.write (baseR + i * N + j) (if G.Adj (S iFin) jFin then 1 else 0)
          let t5 := t4.set (dReg r 18) (j + 1)
          have hstep : ExecWithin w (initReachInnerBody r) t t5 5 :=
            exec_copyRowElem ht.1.hOne hj_eq.symm ht.2.2.1 ht.2.2.2.1 hG_mem
              (hfG.of_le (by omega)) (hfR.of_le (by omega)) (direach_fits_small hfit (by omega))
          refine ⟨t5, hstep,
            ⟨ht.1.of_agree fun k hk ↦ by
                have hne : ∀ m : Fin 24, m.val ≥ 12 → dReg r k ≠ dReg r m := fun m hm h ↦ by
                  have := congrArg Fin.val (dReg_eq_iff.mp h); omega
                simp only [t5, t4, t3, t2, t1, Data.set_regs, Data.write_regs,
                  Function.update_of_ne (hne 18 (by decide)),
                  Function.update_of_ne (hne 21 (by decide)),
                  Function.update_of_ne (hne 22 (by decide))],
              by simp [t5, t4, t3, t2, t1, dReg_eq_iff, ht.2.1],
              by simp [t5, t4, t3, t2, t1, dReg_eq_iff, ht.2.2.1],
              by simp [t5, t4, t3, t2, t1, dReg_eq_iff, ht.2.2.2.1],
              fun i' hi' u ↦ by
                have hne : baseR + i'.val * N + u.val ≠ baseR + i * N + j := by
                  have h1 : (i'.val + 1) * N ≤ i * N := Nat.mul_le_mul_right N hi'
                  have h2 : i'.val * N + N = (i'.val + 1) * N := by ring
                  have := u.isLt; omega
                simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne]
                exact ht.2.2.2.2.1 i' hi' u,
              fun u hu ↦ by
                by_cases huj : u.val = j
                · have hu_eq : u = jFin := Fin.ext huj
                  subst hu_eq
                  simp [t5, t4, jFin]
                · have hne : baseR + i * N + u.val ≠ baseR + i * N + j := by omega
                  simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                    Function.update_of_ne hne]
                  exact ht.2.2.2.2.2.1 u (by omega),
              fun addr hout ↦ by
                have hne : addr ≠ baseR + i * N + j := by omega
                simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne]
                exact ht.2.2.2.2.2.2 addr hout⟩, by simp [t5]⟩)
        (by simp [p7])
        ⟨hp7_f, by simp [p7, p6, p5, p4, p3, p2, p1, dReg_eq_iff, hi_eq.symm],
         by simp [p7, p6, p5, p4, dReg_eq_iff], by simp [p7, p6, dReg_eq_iff],
         hs.2.1, fun _ hu ↦ by simp [p7] at hu, hs.2.2⟩
      let q1 := q.set (dReg r 17) (i + 1)
      have eq1 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 17) (dReg r 17) (dReg r 7))) q q1 1 :=
        execBin (by simp [BinOp.eval, hqP.2.1, hqP.1.hOne]) (hfS.of_le (by omega))
      have hq_ex' : ExecWithin w (.loop (.lt (dReg r 18) (dReg r 1)) (initReachInnerBody r))
          p7 q (N * 7 + 2) :=
        hq_ex.mono (by simp [p7])
      refine ⟨q1, ((ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq (ep6.seq ep7)))))).seq
        (hq_ex'.seq eq1)).mono (by omega),
        ⟨hqP.1.of_agree fun k hk ↦ by
            have hne : dReg r k ≠ dReg r 17 := fun h ↦ by
              have := congrArg Fin.val (dReg_eq_iff.mp h); omega
            simp only [q1, Data.set_regs, Function.update_of_ne hne],
          fun i' hi' u ↦ by
            by_cases hi'i : i'.val = i
            · have heq : i' = iFin := Fin.ext hi'i
              subst heq; exact hqP.2.2.2.2.2.1 u u.isLt
            · exact hqP.2.2.2.2.1 i' (by omega) u,
          hqP.2.2.2.2.2.2⟩, by simp [q1]⟩)
    (by simp [s0]) ⟨hf.of_agree fun k hk ↦ by
      have hne : dReg r k ≠ dReg r 17 := fun h ↦ by
        have := congrArg Fin.val (dReg_eq_iff.mp h); omega
      simp only [s0, Data.set_regs, Function.update_of_ne hne],
      fun _ h _ ↦ by simp [s0] at h, fun _ _ ↦ rfl⟩
  have hy_ex' : ExecWithin w (.loop (.lt (dReg r 17) (dReg r 0)) (initReachOuterBody r))
      s0 y (a * (N * 7 + 12) + 2) :=
    hy_ex.mono (by simp [s0])
  exact ⟨y, (es0.seq hy_ex').mono (by omega),
    fun i u ↦ by simpa using hyP.2.1 i i.isLt u, hyP.1, hyP.2.2⟩

/-! ### 2. `lowBitPowCode`: computing `b = lowBitPow m` by repeated doubling -/

/-- Loop body doubling the candidate power of two while it still divides `m`. -/
def lowBitPowBody (r : ℕ) : Code .standard (r + 36) :=
  let rM := dReg r 12; let rB := dReg r 13; let rVal := dReg r 22; let rTmp := dReg r 23
  ram[
    rB ← rTmp;
    rTmp ← rB + rB;
    rVal ← rM % rTmp
  ]

/-- Word-RAM routine computing `lowBitPow m` (the largest power of `2` dividing `m`) into
register `dReg r 13`. -/
def lowBitPowCode (r : ℕ) : Code .standard (r + 36) :=
  let r0 := dReg r 6; let r1 := dReg r 7; let rM := dReg r 12; let rB := dReg r 13
  let rVal := dReg r 22; let rTmp := dReg r 23
  .seq (ram[ rB ← r1; rTmp ← rB + rB; rVal ← rM % rTmp ])
    (.loop (.eq rVal r0) (lowBitPowBody r))

theorem lowBitPowCode_spec {σ : ℝ} {T : ℕ → ℕ} {r a N baseG baseS baseR baseScr w k m : ℕ}
    {mm : RectMatMulSubroutine σ T r}
    (hNk : N = 2 ^ k) (hm1 : 1 ≤ m) (hmN : m < N)
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) {x : Data (r + 36)}
    (hf : DireachFrame a N baseG baseS baseR baseScr x) (hM : x.regs (dReg r 12) = m) :
    ∃ y : Data (r + 36),
      ExecWithin w (lowBitPowCode r) x y (5 * k + 5) ∧
      y.regs (dReg r 13) = lowBitPow m ∧
      DireachFrame a N baseG baseS baseR baseScr y ∧
      y.regs (dReg r 12) = m ∧
      y.mem = x.mem := by
  obtain ⟨h, q, hhk, hlb, hmq, _, _⟩ := lowBitPow_bounds_of_lt_two_pow hm1 (hNk ▸ hmN)
  have h2pow_le : ∀ t ≤ h, 2 ^ (t + 1) ≤ 2 * N := fun t ht ↦ by
    have h1 : 2 ^ (t + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hdiv : ∀ t < h, m % 2 ^ (t + 1) = 0 := fun t ht ↦ by
    have hd : 2 ^ (t + 1) ∣ 2 ^ h := Nat.pow_dvd_pow 2 (by omega)
    have hdm : 2 ^ (t + 1) ∣ m := dvd_trans hd ⟨2 * q + 1, by rw [hmq]; ring⟩
    exact Nat.mod_eq_zero_of_dvd hdm
  have hndiv : m % 2 ^ (h + 1) ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
    rw [hmq, pow_succ] at ht
    have hEq : (2 * q + 1) * 2 ^ h = (2 * t) * 2 ^ h := by linarith
    have := Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos h) hEq
    omega
  let s1 := x.set (dReg r 13) 1
  let s2 := s1.set (dReg r 23) 2
  let s3 := s2.set (dReg r 22) (m % 2)
  have es1 : ExecWithin (B := .standard) w (.op (.copy (dReg r 13) (dReg r 7))) x s1 1 :=
    execCopy hf.hOne
  have es2 : ExecWithin (B := .standard) w
      (.op (.bin .add (dReg r 23) (dReg r 13) (dReg r 13))) s1 s2 1 :=
    execBin (by simp [BinOp.eval, s1]) (direach_fits_small hfit (by omega))
  have es3 : ExecWithin (B := .standard) w
      (.op (.bin .mod (dReg r 22) (dReg r 12) (dReg r 23))) s2 s3 1 :=
    execBin (by simp [BinOp.eval, s2, s1, dReg_eq_iff, hM])
      (direach_fits_small hfit (by have := Nat.mod_le m 2; omega))
  have hloop : ∀ (rem t : ℕ) (s : Data (r + 36)), t + rem = h →
      DireachFrame a N baseG baseS baseR baseScr s →
      s.regs (dReg r 12) = m → s.regs (dReg r 13) = 2 ^ t →
      s.regs (dReg r 23) = 2 ^ (t + 1) → s.regs (dReg r 22) = m % 2 ^ (t + 1) →
      ∃ y : Data (r + 36),
        ExecWithin w (.loop (.eq (dReg r 22) (dReg r 6)) (lowBitPowBody r)) s y (5 * rem + 2) ∧
        y.regs (dReg r 13) = 2 ^ h ∧
        DireachFrame a N baseG baseS baseR baseScr y ∧
        y.regs (dReg r 12) = m ∧
        y.mem = s.mem := by
    intro rem
    induction rem with
    | zero =>
      intro t s ht hfs hMs hBs _ hVs
      have hth : t = h := by omega
      subst hth
      have hend : ¬ (Cond.eq (dReg r 22) (dReg r 6)).Holds s := by
        rw [Cond.holds_eq, hVs, hfs.hZero]; exact hndiv
      exact ⟨s, ⟨2, by omega, Exec.loop_exit hend⟩, hBs, hfs, hMs, rfl⟩
    | succ rem ih =>
      intro t s ht hfs hMs hBs hTs hVs
      have hth : t < h := by omega
      have hhold : (Cond.eq (dReg r 22) (dReg r 6)).Holds s := by
        rw [Cond.holds_eq, hVs, hfs.hZero]; exact hdiv t hth
      have hpow2 : 2 ^ (t + 1) + 2 ^ (t + 1) = 2 ^ (t + 2) := by rw [pow_succ]; ring
      have hfit2 : Fits w (2 ^ (t + 2)) := direach_fits_small hfit (by
        have := h2pow_le (t + 1) (by omega); omega)
      let u1 := s.set (dReg r 13) (2 ^ (t + 1))
      let u2 := u1.set (dReg r 23) (2 ^ (t + 2))
      let u3 := u2.set (dReg r 22) (m % 2 ^ (t + 2))
      have eu1 : ExecWithin (B := .standard) w (.op (.copy (dReg r 13) (dReg r 23))) s u1 1 :=
        execCopy hTs
      have eu2 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 23) (dReg r 13) (dReg r 13))) u1 u2 1 :=
        execBin (by simp [BinOp.eval, u1, hpow2]) hfit2
      have eu3 : ExecWithin (B := .standard) w
          (.op (.bin .mod (dReg r 22) (dReg r 12) (dReg r 23))) u2 u3 1 :=
        execBin (by simp [BinOp.eval, u2, u1, dReg_eq_iff, hMs])
          (direach_fits_small hfit (by have := Nat.mod_le m (2 ^ (t + 2)); omega))
      have hu3_f : DireachFrame a N baseG baseS baseR baseScr u3 :=
        hfs.of_agree fun l hl ↦ by
          have hne : ∀ j : Fin 24, j.val ≥ 12 → dReg r l ≠ dReg r j := fun j hj h' ↦ by
            have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
          simp only [u3, u2, u1, Data.set_regs,
            Function.update_of_ne (hne 22 (by decide)),
            Function.update_of_ne (hne 23 (by decide)),
            Function.update_of_ne (hne 13 (by decide))]
      obtain ⟨y, hy_ex, hyB, hyF, hyM, hyMem⟩ :=
        ih (t + 1) u3 (by omega) hu3_f
          (by simp [u3, u2, u1, dReg_eq_iff, hMs])
          (by simp [u3, u2, u1, dReg_eq_iff]) (by simp [u3, u2, dReg_eq_iff]) (by simp [u3])
      exact ⟨y, (execLoopIter hhold (T₁ := 3) ((eu1.seq (eu2.seq eu3)).mono (by decide)) hy_ex).mono
        (by omega), hyB, hyF, hyM, hyMem⟩
  have hs3_f : DireachFrame a N baseG baseS baseR baseScr s3 :=
    hf.of_agree fun l hl ↦ by
      have hne : ∀ j : Fin 24, j.val ≥ 12 → dReg r l ≠ dReg r j := fun j hj h' ↦ by
        have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
      simp only [s3, s2, s1, Data.set_regs,
        Function.update_of_ne (hne 22 (by decide)),
        Function.update_of_ne (hne 23 (by decide)),
        Function.update_of_ne (hne 13 (by decide))]
  obtain ⟨y, hy_ex, hyB, hyF, hyM, hyMem⟩ :=
    hloop h 0 s3 (by omega) hs3_f (by simp [s3, s2, s1, dReg_eq_iff, hM])
      (by simp [s3, s2, s1, dReg_eq_iff]) (by simp [s3, s2, dReg_eq_iff]) (by simp [s3])
  exact ⟨y, ((es1.seq (es2.seq es3)).seq hy_ex).mono (by omega), hlb ▸ hyB, hyF, hyM, hyMem⟩

/-! ### 3. Submatrix extractors (`R_sub`, `E_sub`) and OR-merge (`Z → R`) -/

/-- Inner loop body copying one entry between row slices during submatrix extraction. -/
def extractRSubInner (r : ℕ) : Code .standard (r + 36) :=
  let r1 := dReg r 7; let rJ := dReg r 18; let rSrcRow := dReg r 19; let rDstRow := dReg r 20
  let rAddr := dReg r 21; let rVal := dReg r 22
  ram[
    rAddr ← rSrcRow + rJ;
    rVal ← *rAddr;
    rAddr ← rDstRow + rJ;
    *rAddr ← rVal;
    rJ ← rJ + r1
  ]

/-- Outer loop body copying columns `[lo, lo + b)` of row `i` of `R` into `R_sub`. -/
def extractRSubOuter (r : ℕ) : Code .standard (r + 36) :=
  let rN := dReg r 1; let rR := dReg r 4; let r0 := dReg r 6; let r1 := dReg r 7
  let rRsub := dReg r 8; let rB := dReg r 13; let rLo := dReg r 14
  let rI := dReg r 17; let rJ := dReg r 18; let rSrcRow := dReg r 19; let rDstRow := dReg r 20
  .seq (ram[
    rSrcRow ← rI * rN;
    rSrcRow ← rR + rSrcRow;
    rSrcRow ← rSrcRow + rLo;
    rDstRow ← rI * rB;
    rDstRow ← rRsub + rDstRow;
    rJ ← r0
  ]) (.seq (.loop (.lt rJ rB) (extractRSubInner r)) (ram[ rI ← rI + r1 ]))

/-- Word-RAM routine extracting the `a × b` column slice `R[:, lo..lo+b)` into scratch buffer
`R_sub`. -/
def extractRSubCode (r : ℕ) : Code .standard (r + 36) :=
  .seq (.op (.copy (dReg r 17) (dReg r 6)))
    (.loop (.lt (dReg r 17) (dReg r 0)) (extractRSubOuter r))

theorem extractRSubCode_spec {σ : ℝ} {T : ℕ → ℕ}
    {r a N b lo baseG baseS baseR baseScr w : ℕ} {mm : RectMatMulSubroutine σ T r}
    (hlo : lo + b ≤ N) (M : Matrix (Fin a) (Fin N) Bool)
    (hd : DireachDisjoint a N baseG baseS baseR baseScr (direachScratch mm a N))
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) {x : Data (r + 36)}
    (hf : DireachFrame a N baseG baseS baseR baseScr x)
    (hB : x.regs (dReg r 13) = b) (hLo : x.regs (dReg r 14) = lo)
    (hM : BoolMatAt M baseR x.mem) :
    ∃ y : Data (r + 36),
      ExecWithin w (extractRSubCode r) x y (a * (b * 7 + 11) + 3) ∧
      MatAt (Matrix.of fun (i : Fin a) (j : Fin b) ↦
        if M i ⟨lo + j.val, by omega⟩ then 1 else 0) baseScr y.mem ∧
      (∀ k : Fin 24, k.val < 17 → y.regs (dReg r k) = x.regs (dReg r k)) ∧
      (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + a * b) → y.mem addr = x.mem addr) := by
  have hfR := direach_fits_R hfit
  have hfS := direach_fits_Scr hfit
  have hscr_eq : direachScratch mm a N = 2 * (a * N) + N * N + mmScratchMax mm N := rfl
  have hab_le : a * b ≤ a * N := Nat.mul_le_mul_left a (by omega)
  have hdRS_sub : DisjointRange baseScr (a * b) baseR (a * N) := by
    rcases hd.hSR with h | h <;> [left; right] <;> omega
  let s0 := x.set (dReg r 17) 0
  have es0 : ExecWithin (B := .standard) w (.op (.copy (dReg r 17) (dReg r 6))) x s0 1 :=
    execCopy hf.hZero
  let OInv : ℕ → Data (r + 36) → Prop := fun i s ↦
    (∀ k : Fin 24, k.val < 17 → s.regs (dReg r k) = x.regs (dReg r k)) ∧
    (∀ i' : Fin a, i'.val < i → ∀ j : Fin b,
      s.mem (baseScr + i'.val * b + j.val) = if M i' ⟨lo + j.val, by omega⟩ then 1 else 0) ∧
    (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + a * b) → s.mem addr = x.mem addr)
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := a) (T := b * 7 + 9)
    (index := dReg r 17) (limit := dReg r 0) (body := extractRSubOuter r) (x := s0) OInv
    (fun s hs ↦ (hs.1 0 (by decide)).trans hf.hA)
    (fun s hs hi_lt ↦ by
      set i := s.regs (dReg r 17) with hi_eq
      let iFin : Fin a := ⟨i, hi_lt⟩
      have hsf := hf.of_agree fun k hk ↦ hs.1 k (by omega)
      have hiN : (i + 1) * N ≤ a * N := Nat.mul_le_mul_right N hi_lt
      have hiN2 : i * N + N = (i + 1) * N := by ring
      have hib : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi_lt
      have hib2 : i * b + b = (i + 1) * b := by ring
      let p1 := s.set (dReg r 19) (i * N)
      let p2 := p1.set (dReg r 19) (baseR + i * N)
      let p3 := p2.set (dReg r 19) (baseR + i * N + lo)
      let p4 := p3.set (dReg r 20) (i * b)
      let p5 := p4.set (dReg r 20) (baseScr + i * b)
      let p6 := p5.set (dReg r 18) 0
      have ep1 : ExecWithin (B := .standard) w
          (.op (.bin .mul (dReg r 19) (dReg r 17) (dReg r 1))) s p1 1 :=
        execBin (by simp [BinOp.eval, hsf.hN, hi_eq.symm]) (hfR.of_le (by omega))
      have ep2 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 19) (dReg r 4) (dReg r 19))) p1 p2 1 :=
        execBin (by simp [BinOp.eval, p1, dReg_eq_iff, hsf.hBaseR]) (hfR.of_le (by omega))
      have ep3 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 19) (dReg r 19) (dReg r 14))) p2 p3 1 :=
        execBin (by simp [BinOp.eval, p2, p1, dReg_eq_iff, (hs.1 14 (by decide)).trans hLo])
          (hfR.of_le (by omega))
      have ep4 : ExecWithin (B := .standard) w
          (.op (.bin .mul (dReg r 20) (dReg r 17) (dReg r 13))) p3 p4 1 :=
        execBin (by simp [BinOp.eval, p3, p2, p1, dReg_eq_iff, hi_eq.symm,
          (hs.1 13 (by decide)).trans hB]) (hfS.of_le (by omega))
      have ep5 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 20) (dReg r 8) (dReg r 20))) p4 p5 1 :=
        execBin (by simp [BinOp.eval, p4, p3, p2, p1, dReg_eq_iff, hsf.hRsub])
          (hfS.of_le (by omega))
      have ep6 : ExecWithin (B := .standard) w (.op (.copy (dReg r 18) (dReg r 6))) p5 p6 1 :=
        execCopy (by simp [p5, p4, p3, p2, p1, dReg_eq_iff, hsf.hZero])
      let IInv : ℕ → Data (r + 36) → Prop := fun j t ↦
        (∀ k : Fin 24, k.val < 17 → t.regs (dReg r k) = x.regs (dReg r k)) ∧
        t.regs (dReg r 17) = i ∧
        t.regs (dReg r 19) = baseR + i * N + lo ∧
        t.regs (dReg r 20) = baseScr + i * b ∧
        (∀ i' : Fin a, i'.val < i → ∀ j' : Fin b,
          t.mem (baseScr + i'.val * b + j'.val) = if M i' ⟨lo + j'.val, by omega⟩ then 1 else 0) ∧
        (∀ j' : Fin b, j'.val < j →
          t.mem (baseScr + i * b + j'.val) = if M iFin ⟨lo + j'.val, by omega⟩ then 1 else 0) ∧
        (∀ addr, ¬ (baseScr ≤ addr ∧ addr < baseScr + a * b) → t.mem addr = x.mem addr)
      obtain ⟨q, hq_ex, hqP, _⟩ := ExecWithin.loop_count (w := w) (N := b) (T := 5)
        (index := dReg r 18) (limit := dReg r 13) (body := extractRSubInner r) (x := p6) IInv
        (fun t ht ↦ (ht.1 13 (by decide)).trans hB)
        (fun t ht hj_lt ↦ by
          set j := t.regs (dReg r 18) with hj_eq
          let jFin : Fin b := ⟨j, hj_lt⟩
          let uFin : Fin N := ⟨lo + j, by omega⟩
          have hR_in : baseR ≤ baseR + i * N + (lo + j) ∧
              baseR + i * N + (lo + j) < baseR + a * N := by omega
          have hS_in : baseScr ≤ baseScr + i * b + j ∧ baseScr + i * b + j < baseScr + a * b := by
            omega
          have hM_mem : t.mem (baseR + i * N + lo + j) = if M iFin uFin then 1 else 0 := by
            have hadr : baseR + i * N + lo + j = baseR + i * N + (lo + j) := by omega
            rw [hadr, ht.2.2.2.2.2.2 _ (hdRS_sub.symm.not_mem_of_mem hR_in)]
            exact hM iFin uFin
          let t1 := t.set (dReg r 21) (baseR + i * N + lo + j)
          let t2 := t1.set (dReg r 22) (if M iFin uFin then 1 else 0)
          let t3 := t2.set (dReg r 21) (baseScr + i * b + j)
          let t4 := t3.write (baseScr + i * b + j) (if M iFin uFin then 1 else 0)
          let t5 := t4.set (dReg r 18) (j + 1)
          have hstep : ExecWithin w (extractRSubInner r) t t5 5 :=
            exec_copyRowElem ((ht.1 7 (by decide)).trans hf.hOne) hj_eq.symm ht.2.2.1 ht.2.2.2.1
              hM_mem (hfR.of_le (by omega)) (hfS.of_le (by omega))
              (direach_fits_small hfit (by omega))
          refine ⟨t5, hstep,
            ⟨fun k hk ↦ by
                have hne : ∀ m : Fin 24, m.val ≥ 17 → dReg r k ≠ dReg r m := fun m hm h' ↦ by
                  have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
                simp only [t5, t4, t3, t2, t1, Data.set_regs, Data.write_regs,
                  Function.update_of_ne (hne 18 (by decide)),
                  Function.update_of_ne (hne 21 (by decide)),
                  Function.update_of_ne (hne 22 (by decide)), ht.1 k hk],
              by simp [t5, t4, t3, t2, t1, dReg_eq_iff, ht.2.1],
              by simp [t5, t4, t3, t2, t1, dReg_eq_iff, ht.2.2.1],
              by simp [t5, t4, t3, t2, t1, dReg_eq_iff, ht.2.2.2.1],
              fun i' hi' j' ↦ by
                have hne : baseScr + i'.val * b + j'.val ≠ baseScr + i * b + j := by
                  have h1 : (i'.val + 1) * b ≤ i * b := Nat.mul_le_mul_right b hi'
                  have h2 : i'.val * b + b = (i'.val + 1) * b := by ring
                  have := j'.isLt; omega
                simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne]
                exact ht.2.2.2.2.1 i' hi' j',
              fun j' hj' ↦ by
                by_cases hjj : j'.val = j
                · have heq : j' = jFin := Fin.ext hjj
                  subst heq; simp [t5, t4, uFin, jFin]
                · have hne : baseScr + i * b + j'.val ≠ baseScr + i * b + j := by omega
                  simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                    Function.update_of_ne hne]
                  exact ht.2.2.2.2.2.1 j' (by omega),
              fun addr hout ↦ by
                have hne : addr ≠ baseScr + i * b + j := by omega
                simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne]
                exact ht.2.2.2.2.2.2 addr hout⟩, by simp [t5]⟩)
        (by simp [p6])
        ⟨fun k hk ↦ by
            have hne : ∀ m : Fin 24, m.val ≥ 17 → dReg r k ≠ dReg r m := fun m hm h' ↦ by
              have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
            simp only [p6, p5, p4, p3, p2, p1, Data.set_regs,
              Function.update_of_ne (hne 18 (by decide)),
              Function.update_of_ne (hne 20 (by decide)),
              Function.update_of_ne (hne 19 (by decide)), hs.1 k hk],
          by simp [p6, p5, p4, p3, p2, p1, dReg_eq_iff, hi_eq.symm],
          by simp [p6, p5, p4, p3, dReg_eq_iff], by simp [p6, p5, dReg_eq_iff],
          hs.2.1, fun _ h ↦ by simp [p6] at h, hs.2.2⟩
      let q1 := q.set (dReg r 17) (i + 1)
      have eq1 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 17) (dReg r 17) (dReg r 7))) q q1 1 :=
        execBin (by simp [BinOp.eval, hqP.2.1, (hqP.1 7 (by decide)).trans hf.hOne])
          (direach_fits_S hfit |>.of_le (by omega))
      have hq_ex' : ExecWithin w (.loop (.lt (dReg r 18) (dReg r 13)) (extractRSubInner r))
          p6 q (b * 7 + 2) :=
        hq_ex.mono (by simp [p6])
      refine ⟨q1, ((ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq ep6))))).seq
        (hq_ex'.seq eq1)).mono (by omega),
        ⟨fun k hk ↦ by
            have hne : dReg r k ≠ dReg r 17 := fun h' ↦ by
              have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
            simp only [q1, Data.set_regs, Function.update_of_ne hne, hqP.1 k hk],
          fun i' hi' j' ↦ by
            by_cases hi'i : i'.val = i
            · have heq : i' = iFin := Fin.ext hi'i
              subst heq; exact hqP.2.2.2.2.2.1 j' j'.isLt
            · exact hqP.2.2.2.2.1 i' (by omega) j',
          hqP.2.2.2.2.2.2⟩, by simp [q1]⟩)
    (by simp [s0])
    ⟨fun k hk ↦ by
        have hne : dReg r k ≠ dReg r 17 := fun h' ↦ by
          have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
        simp only [s0, Data.set_regs, Function.update_of_ne hne],
      fun _ h _ ↦ by simp [s0] at h, fun _ _ ↦ rfl⟩
  have hy_ex' : ExecWithin w (.loop (.lt (dReg r 17) (dReg r 0)) (extractRSubOuter r))
      s0 y (a * (b * 7 + 11) + 2) :=
    hy_ex.mono (by simp [s0])
  exact ⟨y, (es0.seq hy_ex').mono (by omega),
    fun i j ↦ by simpa using hyP.2.1 i i.isLt j, hyP.1, hyP.2.2⟩

/-- Outer loop body copying row `lo + i`, columns `[m, m + b)` of the adjacency matrix into
`E_sub`. -/
def extractESubOuter (r : ℕ) : Code .standard (r + 36) :=
  let rN := dReg r 1; let rG := dReg r 2; let r0 := dReg r 6; let r1 := dReg r 7
  let rEsub := dReg r 9; let rM := dReg r 12; let rB := dReg r 13; let rLo := dReg r 14
  let rI := dReg r 17; let rJ := dReg r 18; let rSrcRow := dReg r 19; let rDstRow := dReg r 20
  .seq (ram[
    rSrcRow ← rLo + rI;
    rSrcRow ← rSrcRow * rN;
    rSrcRow ← rG + rSrcRow;
    rSrcRow ← rSrcRow + rM;
    rDstRow ← rI * rB;
    rDstRow ← rEsub + rDstRow;
    rJ ← r0
  ]) (.seq (.loop (.lt rJ rB) (extractRSubInner r)) (ram[ rI ← rI + r1 ]))

/-- Word-RAM routine extracting the `b × b` off-diagonal block `adj[lo..lo+b, m..m+b)` into
scratch buffer `E_sub`. -/
def extractESubCode (r : ℕ) : Code .standard (r + 36) :=
  .seq (.op (.copy (dReg r 17) (dReg r 6)))
    (.loop (.lt (dReg r 17) (dReg r 13)) (extractESubOuter r))

theorem extractESubCode_spec {σ : ℝ} {T : ℕ → ℕ}
    {r a N b lo m baseG baseS baseR baseScr w : ℕ} {mm : RectMatMulSubroutine σ T r}
    (hlo : lo + b ≤ N) (hm : m + b ≤ N) (G : Digraph (Fin N)) [DecidableRel G.Adj]
    (hd : DireachDisjoint a N baseG baseS baseR baseScr (direachScratch mm a N))
    (hfit : Fits w (direachWordBound mm a N baseG baseS baseR baseScr)) {x : Data (r + 36)}
    (hf : DireachFrame a N baseG baseS baseR baseScr x)
    (hM : x.regs (dReg r 12) = m) (hB : x.regs (dReg r 13) = b) (hLo : x.regs (dReg r 14) = lo)
    (hG : BoolMatAt (Matrix.of fun u v ↦ decide (G.Adj u v)) baseG x.mem) :
    let bE := baseScr + a * N
    ∃ y : Data (r + 36),
      ExecWithin w (extractESubCode r) x y (b * (b * 7 + 12) + 3) ∧
      MatAt (Matrix.of fun (i : Fin b) (j : Fin b) ↦
        if G.Adj ⟨lo + i.val, by omega⟩ ⟨m + j.val, by omega⟩ then 1 else 0) bE y.mem ∧
      (∀ k : Fin 24, k.val < 17 → y.regs (dReg r k) = x.regs (dReg r k)) ∧
      (∀ addr, ¬ (bE ≤ addr ∧ addr < bE + b * b) → y.mem addr = x.mem addr) := by
  intro bE
  have hfG := direach_fits_G hfit
  have hfS := direach_fits_Scr hfit
  have hscr_eq : direachScratch mm a N = 2 * (a * N) + N * N + mmScratchMax mm N := rfl
  have hbb_le : b * b ≤ N * N := Nat.mul_le_mul (by omega) (by omega)
  have hdEG : DisjointRange bE (b * b) baseG (N * N) := by
    rcases hd.hSG with h | h <;> [left; right] <;> dsimp only [bE] <;> omega
  let s0 := x.set (dReg r 17) 0
  have es0 : ExecWithin (B := .standard) w (.op (.copy (dReg r 17) (dReg r 6))) x s0 1 :=
    execCopy hf.hZero
  let OInv : ℕ → Data (r + 36) → Prop := fun i s ↦
    (∀ k : Fin 24, k.val < 17 → s.regs (dReg r k) = x.regs (dReg r k)) ∧
    (∀ i' : Fin b, i'.val < i → ∀ j : Fin b,
      s.mem (bE + i'.val * b + j.val) =
        if G.Adj ⟨lo + i'.val, by omega⟩ ⟨m + j.val, by omega⟩ then 1 else 0) ∧
    (∀ addr, ¬ (bE ≤ addr ∧ addr < bE + b * b) → s.mem addr = x.mem addr)
  obtain ⟨y, hy_ex, hyP, _⟩ := ExecWithin.loop_count (w := w) (N := b) (T := b * 7 + 10)
    (index := dReg r 17) (limit := dReg r 13) (body := extractESubOuter r) (x := s0) OInv
    (fun s hs ↦ (hs.1 13 (by decide)).trans hB)
    (fun s hs hi_lt ↦ by
      set i := s.regs (dReg r 17) with hi_eq
      let iFin : Fin b := ⟨i, hi_lt⟩
      let uFin : Fin N := ⟨lo + i, by omega⟩
      have hsf := hf.of_agree fun k hk ↦ hs.1 k (by omega)
      have huN : (lo + i + 1) * N ≤ N * N := Nat.mul_le_mul_right N (by omega)
      have huN2 : (lo + i) * N + N = (lo + i + 1) * N := by ring
      have hib : (i + 1) * b ≤ b * b := Nat.mul_le_mul_right b hi_lt
      have hib2 : i * b + b = (i + 1) * b := by ring
      let p1 := s.set (dReg r 19) (lo + i)
      let p2 := p1.set (dReg r 19) ((lo + i) * N)
      let p3 := p2.set (dReg r 19) (baseG + (lo + i) * N)
      let p4 := p3.set (dReg r 19) (baseG + (lo + i) * N + m)
      let p5 := p4.set (dReg r 20) (i * b)
      let p6 := p5.set (dReg r 20) (bE + i * b)
      let p7 := p6.set (dReg r 18) 0
      have ep1 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 19) (dReg r 14) (dReg r 17))) s p1 1 :=
        execBin (by simp [BinOp.eval, (hs.1 14 (by decide)).trans hLo, hi_eq.symm])
          (direach_fits_small hfit (by omega))
      have ep2 : ExecWithin (B := .standard) w
          (.op (.bin .mul (dReg r 19) (dReg r 19) (dReg r 1))) p1 p2 1 :=
        execBin (by simp [BinOp.eval, p1, dReg_eq_iff, hsf.hN]) (hfG.of_le (by omega))
      have ep3 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 19) (dReg r 2) (dReg r 19))) p2 p3 1 :=
        execBin (by simp [BinOp.eval, p2, p1, dReg_eq_iff, hsf.hBaseG]) (hfG.of_le (by omega))
      have ep4 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 19) (dReg r 19) (dReg r 12))) p3 p4 1 :=
        execBin (by simp [BinOp.eval, p3, p2, p1, dReg_eq_iff, (hs.1 12 (by decide)).trans hM])
          (hfG.of_le (by omega))
      have ep5 : ExecWithin (B := .standard) w
          (.op (.bin .mul (dReg r 20) (dReg r 17) (dReg r 13))) p4 p5 1 :=
        execBin (by simp [BinOp.eval, p4, p3, p2, p1, dReg_eq_iff, hi_eq.symm,
          (hs.1 13 (by decide)).trans hB]) (hfS.of_le (by omega))
      have ep6 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 20) (dReg r 9) (dReg r 20))) p5 p6 1 :=
        execBin (by simp [BinOp.eval, p5, p4, p3, p2, p1, dReg_eq_iff, hsf.hEsub, bE])
          (hfS.of_le (by dsimp only [bE]; omega))
      have ep7 : ExecWithin (B := .standard) w (.op (.copy (dReg r 18) (dReg r 6))) p6 p7 1 :=
        execCopy (by simp [p6, p5, p4, p3, p2, p1, dReg_eq_iff, hsf.hZero])
      let IInv : ℕ → Data (r + 36) → Prop := fun j t ↦
        (∀ k : Fin 24, k.val < 17 → t.regs (dReg r k) = x.regs (dReg r k)) ∧
        t.regs (dReg r 17) = i ∧
        t.regs (dReg r 19) = baseG + (lo + i) * N + m ∧
        t.regs (dReg r 20) = bE + i * b ∧
        (∀ i' : Fin b, i'.val < i → ∀ j' : Fin b,
          t.mem (bE + i'.val * b + j'.val) =
            if G.Adj ⟨lo + i'.val, by omega⟩ ⟨m + j'.val, by omega⟩ then 1 else 0) ∧
        (∀ j' : Fin b, j'.val < j →
          t.mem (bE + i * b + j'.val) = if G.Adj uFin ⟨m + j'.val, by omega⟩ then 1 else 0) ∧
        (∀ addr, ¬ (bE ≤ addr ∧ addr < bE + b * b) → t.mem addr = x.mem addr)
      obtain ⟨q, hq_ex, hqP, _⟩ := ExecWithin.loop_count (w := w) (N := b) (T := 5)
        (index := dReg r 18) (limit := dReg r 13) (body := extractRSubInner r) (x := p7) IInv
        (fun t ht ↦ (ht.1 13 (by decide)).trans hB)
        (fun t ht hj_lt ↦ by
          set j := t.regs (dReg r 18) with hj_eq
          let jFin : Fin b := ⟨j, hj_lt⟩
          let vFin : Fin N := ⟨m + j, by omega⟩
          have hG_in : baseG ≤ baseG + (lo + i) * N + (m + j) ∧
              baseG + (lo + i) * N + (m + j) < baseG + N * N := by omega
          have hE_in : bE ≤ bE + i * b + j ∧ bE + i * b + j < bE + b * b := by omega
          have hG_mem : t.mem (baseG + (lo + i) * N + m + j) =
              if G.Adj uFin vFin then 1 else 0 := by
            have hadr : baseG + (lo + i) * N + m + j = baseG + (lo + i) * N + (m + j) := by omega
            rw [hadr, ht.2.2.2.2.2.2 _ (hdEG.symm.not_mem_of_mem hG_in)]
            simpa [uFin, vFin] using hG uFin vFin
          let t1 := t.set (dReg r 21) (baseG + (lo + i) * N + m + j)
          let t2 := t1.set (dReg r 22) (if G.Adj uFin vFin then 1 else 0)
          let t3 := t2.set (dReg r 21) (bE + i * b + j)
          let t4 := t3.write (bE + i * b + j) (if G.Adj uFin vFin then 1 else 0)
          let t5 := t4.set (dReg r 18) (j + 1)
          have hstep : ExecWithin w (extractRSubInner r) t t5 5 :=
            exec_copyRowElem ((ht.1 7 (by decide)).trans hf.hOne) hj_eq.symm ht.2.2.1 ht.2.2.2.1
              hG_mem (hfG.of_le (by omega)) (hfS.of_le (by dsimp only [bE]; omega))
              (direach_fits_small hfit (by omega))
          refine ⟨t5, hstep,
            ⟨fun k hk ↦ by
                have hne : ∀ m' : Fin 24, m'.val ≥ 17 → dReg r k ≠ dReg r m' := fun m' hm' h' ↦ by
                  have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
                simp only [t5, t4, t3, t2, t1, Data.set_regs, Data.write_regs,
                  Function.update_of_ne (hne 18 (by decide)),
                  Function.update_of_ne (hne 21 (by decide)),
                  Function.update_of_ne (hne 22 (by decide)), ht.1 k hk],
              by simp [t5, t4, t3, t2, t1, dReg_eq_iff, ht.2.1],
              by simp [t5, t4, t3, t2, t1, dReg_eq_iff, ht.2.2.1],
              by simp [t5, t4, t3, t2, t1, dReg_eq_iff, ht.2.2.2.1],
              fun i' hi' j' ↦ by
                have hne : bE + i'.val * b + j'.val ≠ bE + i * b + j := by
                  have h1 : (i'.val + 1) * b ≤ i * b := Nat.mul_le_mul_right b hi'
                  have h2 : i'.val * b + b = (i'.val + 1) * b := by ring
                  have := j'.isLt; omega
                simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne]
                exact ht.2.2.2.2.1 i' hi' j',
              fun j' hj' ↦ by
                by_cases hjj : j'.val = j
                · have heq : j' = jFin := Fin.ext hjj
                  subst heq; simp [t5, t4, vFin, jFin]
                · have hne : bE + i * b + j'.val ≠ bE + i * b + j := by omega
                  simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                    Function.update_of_ne hne]
                  exact ht.2.2.2.2.2.1 j' (by omega),
              fun addr hout ↦ by
                have hne : addr ≠ bE + i * b + j := by omega
                simp only [t5, t4, t3, t2, t1, Data.set_mem, Data.write_mem,
                  Function.update_of_ne hne]
                exact ht.2.2.2.2.2.2 addr hout⟩, by simp [t5]⟩)
        (by simp [p7])
        ⟨fun k hk ↦ by
            have hne : ∀ m' : Fin 24, m'.val ≥ 17 → dReg r k ≠ dReg r m' := fun m' hm' h' ↦ by
              have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
            simp only [p7, p6, p5, p4, p3, p2, p1, Data.set_regs,
              Function.update_of_ne (hne 18 (by decide)),
              Function.update_of_ne (hne 20 (by decide)),
              Function.update_of_ne (hne 19 (by decide)), hs.1 k hk],
          by simp [p7, p6, p5, p4, p3, p2, p1, dReg_eq_iff, hi_eq.symm],
          by simp [p7, p6, p5, p4, dReg_eq_iff], by simp [p7, p6, dReg_eq_iff],
          hs.2.1, fun _ h ↦ by simp [p7] at h, hs.2.2⟩
      let q1 := q.set (dReg r 17) (i + 1)
      have eq1 : ExecWithin (B := .standard) w
          (.op (.bin .add (dReg r 17) (dReg r 17) (dReg r 7))) q q1 1 :=
        execBin (by simp [BinOp.eval, hqP.2.1, (hqP.1 7 (by decide)).trans hf.hOne])
          (direach_fits_small hfit (by omega))
      have hq_ex' : ExecWithin w (.loop (.lt (dReg r 18) (dReg r 13)) (extractRSubInner r))
          p7 q (b * 7 + 2) :=
        hq_ex.mono (by simp [p7])
      refine ⟨q1, ((ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq (ep6.seq ep7)))))).seq
        (hq_ex'.seq eq1)).mono (by omega),
        ⟨fun k hk ↦ by
            have hne : dReg r k ≠ dReg r 17 := fun h' ↦ by
              have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
            simp only [q1, Data.set_regs, Function.update_of_ne hne, hqP.1 k hk],
          fun i' hi' j' ↦ by
            by_cases hi'i : i'.val = i
            · have heq : i' = iFin := Fin.ext hi'i
              subst heq; exact hqP.2.2.2.2.2.1 j' j'.isLt
            · exact hqP.2.2.2.2.1 i' (by omega) j',
          hqP.2.2.2.2.2.2⟩, by simp [q1]⟩)
    (by simp [s0])
    ⟨fun k hk ↦ by
        have hne : dReg r k ≠ dReg r 17 := fun h' ↦ by
          have := congrArg Fin.val (dReg_eq_iff.mp h'); omega
        simp only [s0, Data.set_regs, Function.update_of_ne hne],
      fun _ h _ ↦ by simp [s0] at h, fun _ _ ↦ rfl⟩
  have hy_ex' : ExecWithin w (.loop (.lt (dReg r 17) (dReg r 13)) (extractESubOuter r))
      s0 y (b * (b * 7 + 12) + 2) :=
    hy_ex.mono (by simp [s0])
  exact ⟨y, (es0.seq hy_ex').mono (by omega),
    fun i j ↦ by simpa using hyP.2.1 i i.isLt j, hyP.1, hyP.2.2⟩

theorem isRandFree_direachSetupCode (r : ℕ) : (direachSetupCode r).IsRandFree := by
  simp [direachSetupCode, Code.IsRandFree]

theorem not_readsWidth_direachSetupCode (r : ℕ) : ¬ (direachSetupCode r).ReadsWidth := by
  simp [direachSetupCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

theorem isRandFree_initReachCode (r : ℕ) : (initReachCode r).IsRandFree := by
  simp [initReachCode, initReachOuterBody, initReachInnerBody, Code.IsRandFree]

theorem not_readsWidth_initReachCode (r : ℕ) : ¬ (initReachCode r).ReadsWidth := by
  simp [initReachCode, initReachOuterBody, initReachInnerBody, Code.ReadsWidth, Op.ReadsWidth,
    Op.bin]

theorem isRandFree_lowBitPowCode (r : ℕ) : (lowBitPowCode r).IsRandFree := by
  simp [lowBitPowCode, lowBitPowBody, Code.IsRandFree]

theorem not_readsWidth_lowBitPowCode (r : ℕ) : ¬ (lowBitPowCode r).ReadsWidth := by
  simp [lowBitPowCode, lowBitPowBody, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

theorem isRandFree_extractRSubCode (r : ℕ) : (extractRSubCode r).IsRandFree := by
  simp [extractRSubCode, extractRSubOuter, extractRSubInner, Code.IsRandFree]

theorem not_readsWidth_extractRSubCode (r : ℕ) : ¬ (extractRSubCode r).ReadsWidth := by
  simp [extractRSubCode, extractRSubOuter, extractRSubInner, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

theorem isRandFree_extractESubCode (r : ℕ) : (extractESubCode r).IsRandFree := by
  simp [extractESubCode, extractESubOuter, extractRSubInner, Code.IsRandFree]

theorem not_readsWidth_extractESubCode (r : ℕ) : ¬ (extractESubCode r).ReadsWidth := by
  simp [extractESubCode, extractESubOuter, extractRSubInner, Code.ReadsWidth, Op.ReadsWidth, Op.bin]

end Papers.arxiv_2606_25612
