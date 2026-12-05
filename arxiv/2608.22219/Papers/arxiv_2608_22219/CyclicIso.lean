module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolás Honorato-Droguett, "Linear-Time
   Transformations Between Connectivity Maintenance and Points Spreading on Linear and Cyclic
   Domains", arXiv:2608.22219, https://arxiv.org/abs/2608.22219. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22219.IsotonicAlgo

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tripled-Array Theorem for Cyclic L₁ Isotonic Regression

This module proves that cyclic `L₁` isotonic regression (`min_{y_0 ≤ ... ≤ y_{n-1} ≤ y_0 + W}
∑_i |y_i - a_i|` for `W ≥ 0`) is solved exactly by running the `O(n log n)` linear `L₁` isotonic
regression solver `linearIsoM` on the tripled shifted array `(a - W, a, a + W)` and extracting
the middle block `y_i = z^*_{n + i}`.

## Main definitions

* `tiledArray`: `(K + 2)`-block shifted tiling `B_K(q * n + i) = a_i + (q - 1) * W` (the tripled
  array at `K = 1`).
* `isoTotal`: total threshold balance `D(u) = ∑_{i < n} isoStep u (a i)`.

## Main results

* `tripled_boundary_eq`: boundary periodicity `z^*_{n-1} + W = z^*_{2n-1}` and
  `z^*_n + W = z^*_{2n}`, establishing cyclic feasibility `y_{n-1} ≤ y_0 + W`.
* `tripled_cyclic_iso_optimal`: the middle block `y` is globally optimal over all monotone
  cyclic-feasible `w : Fin n → ℝ`.
-/

public section

namespace Papers.arxiv_2608_22219

open Cslib (FreeM)

/-- `(K + 2)`-block shifted tiling `B_K(q * n + i) = a_i + (q - 1) * W` for `q ∈ {0, ..., K + 1}`.
At `K = 1`, this is the tripled array `(a - W, a, a + W)` of length `3 * n`. -/
def tiledArray {n : ℕ} (hn : 0 < n) (K : ℕ) (a : Fin n → ℝ) (W : ℝ) :
    Fin ((K + 2) * n) → ℝ :=
  fun j ↦ a ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ + (((j.1 / n : ℕ) : ℝ) - 1) * W

/-- Equation lemma for `tiledArray`. -/
theorem tiledArray_eq {n : ℕ} (hn : 0 < n) (K : ℕ) (a : Fin n → ℝ) (W : ℝ)
    (j : Fin ((K + 2) * n)) :
    tiledArray hn K a W j =
      a ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ + (((j.1 / n : ℕ) : ℝ) - 1) * W := by rfl

/-- Total threshold balance `D(u) = ∑_{i : Fin n} isoStep u (a i)`. -/
noncomputable def isoTotal {n : ℕ} (a : Fin n → ℝ) (u : ℝ) : ℤ :=
  isoPrefixSum a u n

private noncomputable def tripledIsoSol {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (W : ℝ) :
    Fin (3 * n) → ℝ :=
  (linearIsoM (tiledArray hn 1 a W)).eval RealRAMOp.honest

private theorem tripledIsoSol_monotone {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) (W : ℝ) :
    Monotone (tripledIsoSol hn a W) :=
  linearIsoM_monotone (tiledArray hn 1 a W)

private theorem div_mod_succ {n : ℕ} (hn : 0 < n) (m : ℕ) :
    (m % n + 1 < n ∧ (m + 1) / n = m / n ∧ (m + 1) % n = m % n + 1) ∨
    (m % n = n - 1 ∧ (m + 1) / n = m / n + 1 ∧ (m + 1) % n = 0) := by
  have hm := Nat.mod_lt m hn
  have hd := Nat.div_add_mod m n
  by_cases h : m % n + 1 < n
  · left
    have h1 : m + 1 = m % n + 1 + n * (m / n) := by omega
    refine ⟨h, ?_, ?_⟩
    · rw [h1, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt h, zero_add]
    · rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · right
    have hmeq : m % n = n - 1 := by omega
    have h1 : m + 1 = n * (m / n + 1) := by
      calc m + 1 = n * (m / n) + m % n + 1 := by omega
        _ = n * (m / n) + n := by omega
        _ = n * (m / n + 1) := by ring
    refine ⟨hmeq, ?_, ?_⟩
    · rw [h1, Nat.mul_div_cancel_left _ hn]
    · rw [h1, Nat.mul_mod_right]

private theorem isoStep_antitone {u₁ u₂ v : ℝ} (h : u₁ ≤ u₂) : isoStep u₂ v ≤ isoStep u₁ v := by
  by_cases h2 : u₂ ≤ v
  · rw [isoStep_of_le h2, isoStep_of_le (le_trans h h2)]
  · rw [isoStep_of_gt (lt_of_not_ge h2)]
    by_cases h1 : u₁ ≤ v
    · rw [isoStep_of_le h1]; omega
    · rw [isoStep_of_gt (lt_of_not_ge h1)]

private theorem isoTotal_antitone {n : ℕ} (a : Fin n → ℝ) {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) :
    isoTotal a u₂ ≤ isoTotal a u₁ := by
  unfold isoTotal
  rw [isoPrefixSum_eq, isoPrefixSum_eq]
  apply Finset.sum_le_sum
  intro j _
  simp only [j.2, ↓reduceIte]
  exact isoStep_antitone h

private theorem isoStep_tiledArray {n : ℕ} (hn : 0 < n) (K : ℕ) (a : Fin n → ℝ) (W s : ℝ)
    (j : Fin ((K + 2) * n)) :
    isoStep s (tiledArray hn K a W j) =
      isoStep (s - (((j.1 / n : ℕ) : ℝ) - 1) * W) (a ⟨j.1 % n, Nat.mod_lt j.1 hn⟩) := by
  rw [tiledArray_eq]
  by_cases h : s ≤ a ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ + (((j.1 / n : ℕ) : ℝ) - 1) * W
  · rw [isoStep_of_le h, isoStep_of_le (by linarith)]
  · have hlt : a ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ + (((j.1 / n : ℕ) : ℝ) - 1) * W < s :=
      lt_of_not_ge h
    rw [isoStep_of_gt hlt, isoStep_of_gt (by linarith)]

private theorem isoPrefixSum_tiledArray_shift {n : ℕ} (hn : 0 < n) (K₁ K₂ : ℕ)
    (a : Fin n → ℝ) (W s : ℝ) (t m : ℕ)
    (ht : t * n + m ≤ (K₂ + 2) * n) (hm : m ≤ (K₁ + 2) * n) :
    isoPrefixSum (tiledArray hn K₂ a W) s (t * n + m) -
      isoPrefixSum (tiledArray hn K₂ a W) s (t * n) =
      isoPrefixSum (tiledArray hn K₁ a W) (s - (t : ℝ) * W) m := by
  induction m with
  | zero =>
    simp [isoPrefixSum_zero]
  | succ m ih =>
    have h1 : t * n + m < (K₂ + 2) * n := by omega
    have h2 : m < (K₁ + 2) * n := by omega
    have hsucc2 : isoPrefixSum (tiledArray hn K₂ a W) s (t * n + (m + 1)) =
        isoPrefixSum (tiledArray hn K₂ a W) s (t * n + m) +
          isoStep s (tiledArray hn K₂ a W ⟨t * n + m, h1⟩) := by
      have hassoc : t * n + (m + 1) = (t * n + m) + 1 := by omega
      rw [hassoc, isoPrefixSum_succ _ _ h1]
    have hsucc1 : isoPrefixSum (tiledArray hn K₁ a W) (s - (t : ℝ) * W) (m + 1) =
        isoPrefixSum (tiledArray hn K₁ a W) (s - (t : ℝ) * W) m +
          isoStep (s - (t : ℝ) * W) (tiledArray hn K₁ a W ⟨m, h2⟩) :=
      isoPrefixSum_succ _ _ h2
    have hstep_eq : isoStep s (tiledArray hn K₂ a W ⟨t * n + m, h1⟩) =
        isoStep (s - (t : ℝ) * W) (tiledArray hn K₁ a W ⟨m, h2⟩) := by
      rw [isoStep_tiledArray, isoStep_tiledArray]
      dsimp only
      have hmod : (t * n + m) % n = m % n := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right]
      have hdiv : (t * n + m) / n = t + m / n := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.add_comm]
      have hfin : (⟨(t * n + m) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          ⟨m % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod
      rw [hfin, hdiv]
      congr 1
      push_cast
      ring
    rw [hsucc2, hsucc1, ← ih (by omega) (by omega), hstep_eq]
    ring

private theorem isoPrefixSum_tiledArray_first_block {n : ℕ} (hn : 0 < n) (K : ℕ)
    (a : Fin n → ℝ) (W s : ℝ) (k : ℕ) (hk : k ≤ n) :
    isoPrefixSum (tiledArray hn K a W) s k = isoPrefixSum a (s + W) k := by
  induction k with
  | zero => simp [isoPrefixSum_zero]
  | succ k ih =>
    have hkn : k < n := by omega
    have hkB : k < (K + 2) * n := by
      have : 1 * n ≤ (K + 2) * n := Nat.mul_le_mul_right n (by omega)
      omega
    rw [isoPrefixSum_succ _ _ hkB, isoPrefixSum_succ _ _ hkn, ih (by omega)]
    congr 1
    rw [isoStep_tiledArray]
    dsimp only
    have hmod : k % n = k := Nat.mod_eq_of_lt hkn
    have hdiv : k / n = 0 := Nat.div_eq_of_lt hkn
    have hfin : (⟨k % n, Nat.mod_lt k hn⟩ : Fin n) = ⟨k, hkn⟩ := Fin.ext hmod
    rw [hfin, hdiv]
    congr 1
    norm_num

private theorem isoPrefixSum_tiledArray_jump_zero {n : ℕ} (hn : 0 < n) (K : ℕ)
    (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) (s : ℝ) (i : ℕ) (hi : i ≤ n) :
    isoTotal a (s + W) ≤
      isoPrefixSum (tiledArray hn K a W) s (i + n) - isoPrefixSum (tiledArray hn K a W) s i ∧
    isoPrefixSum (tiledArray hn K a W) s (i + n) - isoPrefixSum (tiledArray hn K a W) s i ≤
      isoTotal a s := by
  have hmono : ∀ m₁ m₂ : ℕ, m₁ ≤ m₂ → m₂ ≤ n →
      isoPrefixSum (tiledArray hn K a W) s (m₁ + n) - isoPrefixSum (tiledArray hn K a W) s m₁ ≤
      isoPrefixSum (tiledArray hn K a W) s (m₂ + n) - isoPrefixSum (tiledArray hn K a W) s m₂ := by
    intro m₁ m₂ hle hm₂
    induction hle with
    | refl => exact le_rfl
    | @step m _ ih =>
      have hmn : m < n := by omega
      have h2n : 2 * n ≤ (K + 2) * n := Nat.mul_le_mul_right n (by omega)
      have hmB1 : m < (K + 2) * n := by omega
      have hmB2 : m + n < (K + 2) * n := by omega
      have hstep1 := isoPrefixSum_succ (tiledArray hn K a W) s hmB1
      have hstep2 : isoPrefixSum (tiledArray hn K a W) s (m + 1 + n) =
          isoPrefixSum (tiledArray hn K a W) s (m + n) +
            isoStep s (tiledArray hn K a W ⟨m + n, hmB2⟩) := by
        have hassoc : m + 1 + n = (m + n) + 1 := by omega
        rw [hassoc, isoPrefixSum_succ _ _ hmB2]
      have hdiff_nonneg : isoStep s (tiledArray hn K a W ⟨m, hmB1⟩) ≤
          isoStep s (tiledArray hn K a W ⟨m + n, hmB2⟩) := by
        rw [isoStep_tiledArray, isoStep_tiledArray]
        dsimp only
        have hmod : (m + n) % n = m % n := Nat.add_mod_right m n
        have hdiv1 : m / n = 0 := Nat.div_eq_of_lt hmn
        have hdiv2 : (m + n) / n = 1 := by rw [Nat.add_div_right _ hn, hdiv1]
        have hfin : (⟨(m + n) % n, Nat.mod_lt _ hn⟩ : Fin n) =
            ⟨m % n, Nat.mod_lt _ hn⟩ := Fin.ext hmod
        rw [hfin, hdiv1, hdiv2]
        apply isoStep_antitone
        push_cast
        linarith
      have hprev := ih (by omega)
      linarith
  have h0 : isoPrefixSum (tiledArray hn K a W) s (0 + n) -
      isoPrefixSum (tiledArray hn K a W) s 0 = isoTotal a (s + W) := by
    rw [zero_add, isoPrefixSum_zero, sub_zero,
      isoPrefixSum_tiledArray_first_block hn K a W s n le_rfl]
    rfl
  have hn_val : isoPrefixSum (tiledArray hn K a W) s (n + n) -
      isoPrefixSum (tiledArray hn K a W) s n = isoTotal a s := by
    have h2n : 2 * n ≤ (K + 2) * n := Nat.mul_le_mul_right n (by omega)
    have hshift := isoPrefixSum_tiledArray_shift hn K K a W s 1 n (by omega) (by omega)
    rw [one_mul] at hshift
    rw [hshift, isoPrefixSum_tiledArray_first_block hn K a W _ n le_rfl]
    have hs : s - (1 : ℕ) * W + W = s := by push_cast; ring
    rw [hs]
    rfl
  exact ⟨h0 ▸ hmono 0 i (Nat.zero_le i) hi, hn_val ▸ hmono i n hi le_rfl⟩

private theorem isoPrefixSum_tiledArray_jump {n : ℕ} (hn : 0 < n) (K : ℕ)
    (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) (s : ℝ) (q i : ℕ) (hq : q ≤ K) (hi : i ≤ n) :
    isoTotal a (s - ((q : ℝ) - 1) * W) ≤
      isoPrefixSum (tiledArray hn K a W) s (q * n + i + n) -
        isoPrefixSum (tiledArray hn K a W) s (q * n + i) ∧
    isoPrefixSum (tiledArray hn K a W) s (q * n + i + n) -
        isoPrefixSum (tiledArray hn K a W) s (q * n + i) ≤
      isoTotal a (s - (q : ℝ) * W) := by
  have h2n : 2 * n ≤ (K + 2) * n := Nat.mul_le_mul_right n (by omega)
  have hle_tot : q * n + (i + n) ≤ (K + 2) * n := by
    have h1 : (q + 2) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n (by omega)
    have h2 : (q + 2) * n = q * n + n + n := by ring
    omega
  have h1 := isoPrefixSum_tiledArray_shift hn K K a W s q (i + n) hle_tot (by omega)
  have h2 := isoPrefixSum_tiledArray_shift hn K K a W s q i (by omega) (by omega)
  have hsub : isoPrefixSum (tiledArray hn K a W) s (q * n + i + n) -
      isoPrefixSum (tiledArray hn K a W) s (q * n + i) =
      isoPrefixSum (tiledArray hn K a W) (s - (q : ℝ) * W) (i + n) -
      isoPrefixSum (tiledArray hn K a W) (s - (q : ℝ) * W) i := by
    have hassoc : q * n + i + n = q * n + (i + n) := by omega
    rw [hassoc]
    linarith
  rw [hsub]
  have hjump := isoPrefixSum_tiledArray_jump_zero hn K a hW (s - (q : ℝ) * W) i hi
  have hs_eq : s - (q : ℝ) * W + W = s - ((q : ℝ) - 1) * W := by ring
  rwa [hs_eq] at hjump

private theorem isoCut_eq_of_iff {m : ℕ} {x : Fin m → ℝ} (hx : Monotone x) (s : ℝ)
    {c : ℕ} (hc : c ≤ m) (hiff : ∀ j : Fin m, x j < s ↔ j.1 < c) :
    isoCut x s = c := by
  apply le_antisymm
  · by_contra hgt
    push Not at hgt
    have hcm : c < m := lt_of_lt_of_le hgt (isoCut_le x s)
    have h1 : x ⟨c, hcm⟩ < s := (lt_isoCut_iff hx s ⟨c, hcm⟩).mp hgt
    have h2 : c < c := (hiff ⟨c, hcm⟩).mp h1
    omega
  · by_contra hgt
    push Not at hgt
    have hkm : isoCut x s < m := lt_of_lt_of_le hgt hc
    have h1 : x ⟨isoCut x s, hkm⟩ < s := (hiff ⟨isoCut x s, hkm⟩).mpr hgt
    have h2 : isoCut x s < isoCut x s := (lt_isoCut_iff hx s ⟨isoCut x s, hkm⟩).mpr h1
    omega

private theorem tripled_cut_cases {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W)
    (s : ℝ) :
    (0 ≤ isoTotal a s →
      isoCut (tripledIsoSol hn a W) (s - W) < n ∧ isoCut (tripledIsoSol hn a W) s < 2 * n) ∧
    (isoTotal a (s - W) < 0 →
      n < isoCut (tripledIsoSol hn a W) (s - W) ∧ 2 * n < isoCut (tripledIsoSol hn a W) s) ∧
    (isoTotal a s < 0 → 0 ≤ isoTotal a (s - W) →
      isoCut (tripledIsoSol hn a W) (s - W) < 2 * n ∧
      isoCut (tripledIsoSol hn a W) s = n + isoCut (tripledIsoSol hn a W) (s - W) ∧
      n < isoCut (tripledIsoSol hn a W) s) := by
  have hmin : ∀ u r, r ≤ 3 * n →
      isoPrefixSum (tiledArray hn 1 a W) u (isoCut (tripledIsoSol hn a W) u) ≤
        isoPrefixSum (tiledArray hn 1 a W) u r :=
    fun u r hr ↦ (isoCut_linearIsoM_is_smallest_min (tiledArray hn 1 a W) u).2.1 r hr
  have hstrict : ∀ u r, r < isoCut (tripledIsoSol hn a W) u →
      isoPrefixSum (tiledArray hn 1 a W) u (isoCut (tripledIsoSol hn a W) u) <
        isoPrefixSum (tiledArray hn 1 a W) u r :=
    fun u r hr ↦ (isoCut_linearIsoM_is_smallest_min (tiledArray hn 1 a W) u).2.2 r hr
  have hk_le : ∀ u, isoCut (tripledIsoSol hn a W) u ≤ 3 * n :=
    fun u ↦ isoCut_le (tripledIsoSol hn a W) u
  have hlt2n_of_nonneg : ∀ u, 0 ≤ isoTotal a u → isoCut (tripledIsoSol hn a W) u < 2 * n := by
    intro u hu
    by_contra hge
    push Not at hge
    set i := isoCut (tripledIsoSol hn a W) u - 2 * n
    have hi : i ≤ n := by have := hk_le u; omega
    have hjump := (isoPrefixSum_tiledArray_jump hn 1 a hW u 1 i le_rfl hi).1
    have harg : u - ((1 : ℕ) - 1 : ℝ) * W = u := by push_cast; ring
    have hidx : 1 * n + i + n = isoCut (tripledIsoSol hn a W) u := by omega
    have hlt_r : 1 * n + i < isoCut (tripledIsoSol hn a W) u := by omega
    rw [harg, hidx] at hjump
    linarith [hstrict u (1 * n + i) hlt_r]
  have hgt_n_of_neg : ∀ u, isoTotal a u < 0 → n < isoCut (tripledIsoSol hn a W) u := by
    intro u hu
    by_contra hle
    push Not at hle
    have hjump := (isoPrefixSum_tiledArray_jump hn 1 a hW u 0
      (isoCut (tripledIsoSol hn a W) u) (Nat.zero_le 1) hle).2
    have harg : u - (0 : ℕ) * W = u := by push_cast; ring
    rw [harg, zero_mul, zero_add] at hjump
    linarith [hmin u (isoCut (tripledIsoSol hn a W) u + n) (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · intro hDs
    have hDsW : 0 ≤ isoTotal a (s - W) := le_trans hDs (isoTotal_antitone a (by linarith))
    refine ⟨?_, hlt2n_of_nonneg s hDs⟩
    have hlt2 := hlt2n_of_nonneg (s - W) hDsW
    by_contra hge
    push Not at hge
    set i := isoCut (tripledIsoSol hn a W) (s - W) - n
    have hi : i ≤ n := by omega
    have hjump := (isoPrefixSum_tiledArray_jump hn 1 a hW (s - W) 0 i (Nat.zero_le 1) hi).1
    have harg : (s - W) - ((0 : ℕ) - 1 : ℝ) * W = s := by push_cast; ring
    have hidx : 0 * n + i + n = isoCut (tripledIsoSol hn a W) (s - W) := by omega
    have hlt_r : 0 * n + i < isoCut (tripledIsoSol hn a W) (s - W) := by omega
    rw [harg, hidx] at hjump
    linarith [hstrict (s - W) (0 * n + i) hlt_r]
  · intro hDsW
    have hDs : isoTotal a s < 0 := lt_of_le_of_lt (isoTotal_antitone a (by linarith)) hDsW
    refine ⟨hgt_n_of_neg (s - W) hDsW, ?_⟩
    have hgt1 := hgt_n_of_neg s hDs
    by_contra hle
    push Not at hle
    set i := isoCut (tripledIsoSol hn a W) s - n
    have hi : i ≤ n := by omega
    have hjump := (isoPrefixSum_tiledArray_jump hn 1 a hW s 1 i le_rfl hi).2
    have harg : s - (1 : ℕ) * W = s - W := by push_cast; ring
    have hidx1 : 1 * n + i = isoCut (tripledIsoSol hn a W) s := by omega
    rw [harg, hidx1] at hjump
    linarith [hmin s (isoCut (tripledIsoSol hn a W) s + n) (by omega)]
  · intro hDs hDsW
    have h1 : isoCut (tripledIsoSol hn a W) (s - W) < 2 * n := hlt2n_of_nonneg (s - W) hDsW
    have h2 : n < isoCut (tripledIsoSol hn a W) s := hgt_n_of_neg s hDs
    set m₀ := isoCut (tripledIsoSol hn a W) (s - W)
    set m₁ := isoCut (tripledIsoSol hn a W) s - n
    have hm₁_eq : n + m₁ = isoCut (tripledIsoSol hn a W) s := by omega
    have hm₁_le : m₁ ≤ 2 * n := by have := hk_le s; omega
    have hshift0 := isoPrefixSum_tiledArray_shift hn 1 1 a W s 1 m₀ (by omega) (by omega)
    have hshift1 := isoPrefixSum_tiledArray_shift hn 1 1 a W s 1 m₁ (by omega) (by omega)
    have harg : s - (1 : ℕ) * W = s - W := by push_cast; ring
    rw [one_mul, harg] at hshift0 hshift1
    have hle1 : m₁ ≤ m₀ := by
      by_contra hgt
      push Not at hgt
      have hopt0 := hmin (s - W) m₁ (by omega)
      have hst := hstrict s (n + m₀) (by omega)
      rw [← hm₁_eq] at hst
      linarith
    have hle2 : m₀ ≤ m₁ := by
      by_contra hgt
      push Not at hgt
      have hopt1 := hmin s (n + m₀) (by omega)
      rw [← hm₁_eq] at hopt1
      have hst := hstrict (s - W) m₁ (by omega)
      linarith
    exact ⟨h1, by omega, h2⟩

private theorem tripledIsoSol_boundary_eq {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    {W : ℝ} (hW : 0 ≤ W) :
    tripledIsoSol hn a W ⟨n - 1, by omega⟩ + W = tripledIsoSol hn a W ⟨2 * n - 1, by omega⟩ ∧
    tripledIsoSol hn a W ⟨n, by omega⟩ + W = tripledIsoSol hn a W ⟨2 * n, by omega⟩ ∧
    tripledIsoSol hn a W ⟨2 * n - 1, by omega⟩ ≤ tripledIsoSol hn a W ⟨n, by omega⟩ + W := by
  have hz_mono : Monotone (tripledIsoSol hn a W) := tripledIsoSol_monotone hn a W
  have hreal_eq : ∀ u v : ℝ, (∀ s : ℝ, u < s ↔ v < s) → u = v := by
    intro u v hiff
    apply le_antisymm
    · by_contra hlt; push Not at hlt
      exact lt_irrefl u ((hiff u).mpr hlt)
    · by_contra hlt; push Not at hlt
      exact lt_irrefl v ((hiff v).mp hlt)
  have h1 : tripledIsoSol hn a W ⟨n - 1, by omega⟩ + W =
      tripledIsoSol hn a W ⟨2 * n - 1, by omega⟩ := by
    apply hreal_eq
    intro s
    have hlt1 : tripledIsoSol hn a W ⟨n - 1, by omega⟩ + W < s ↔
        tripledIsoSol hn a W ⟨n - 1, by omega⟩ < s - W := by
      constructor <;> intro h <;> linarith
    rw [hlt1, ← lt_isoCut_iff hz_mono (s - W), ← lt_isoCut_iff hz_mono s]
    dsimp only
    obtain ⟨hc1, hc2, hc3⟩ := tripled_cut_cases hn a hW s
    by_cases hDs : 0 ≤ isoTotal a s
    · obtain ⟨hA, hB⟩ := hc1 hDs
      constructor <;> intro h <;> omega
    · push Not at hDs
      by_cases hDsW : 0 ≤ isoTotal a (s - W)
      · obtain ⟨_, hEq, _⟩ := hc3 hDs hDsW
        constructor <;> intro h <;> omega
      · push Not at hDsW
        obtain ⟨hA, hB⟩ := hc2 hDsW
        constructor <;> intro h <;> omega
  have h2 : tripledIsoSol hn a W ⟨n, by omega⟩ + W =
      tripledIsoSol hn a W ⟨2 * n, by omega⟩ := by
    apply hreal_eq
    intro s
    have hlt1 : tripledIsoSol hn a W ⟨n, by omega⟩ + W < s ↔
        tripledIsoSol hn a W ⟨n, by omega⟩ < s - W := by
      constructor <;> intro h <;> linarith
    rw [hlt1, ← lt_isoCut_iff hz_mono (s - W), ← lt_isoCut_iff hz_mono s]
    dsimp only
    obtain ⟨hc1, hc2, hc3⟩ := tripled_cut_cases hn a hW s
    by_cases hDs : 0 ≤ isoTotal a s
    · obtain ⟨hA, hB⟩ := hc1 hDs
      constructor <;> intro h <;> omega
    · push Not at hDs
      by_cases hDsW : 0 ≤ isoTotal a (s - W)
      · obtain ⟨_, hEq, _⟩ := hc3 hDs hDsW
        constructor <;> intro h <;> omega
      · push Not at hDsW
        obtain ⟨hA, hB⟩ := hc2 hDsW
        constructor <;> intro h <;> omega
  refine ⟨h1, h2, ?_⟩
  rw [← h1]
  have hmono_step : tripledIsoSol hn a W ⟨n - 1, by omega⟩ ≤ tripledIsoSol hn a W ⟨n, by omega⟩ :=
    hz_mono (Fin.mk_le_mk.mpr (by omega))
  linarith

/-- Boundary periodicity and cyclic feasibility of the middle block of `linearIsoM` on the tripled
array `(a - W, a, a + W)`. -/
theorem tripled_boundary_eq {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) :
    let z := (linearIsoM (tiledArray hn 1 a W)).eval RealRAMOp.honest
    z ⟨n - 1, by omega⟩ + W = z ⟨2 * n - 1, by omega⟩ ∧
    z ⟨n, by omega⟩ + W = z ⟨2 * n, by omega⟩ ∧
    z ⟨2 * n - 1, by omega⟩ ≤ z ⟨n, by omega⟩ + W :=
  tripledIsoSol_boundary_eq hn a hW

private noncomputable def tiledSol {n : ℕ} (hn : 0 < n) (K : ℕ) (a : Fin n → ℝ) (W : ℝ) :
    Fin ((K + 2) * n) → ℝ :=
  fun j ↦
    if _ : j.1 < n then tripledIsoSol hn a W ⟨j.1, by omega⟩
    else if _ : j.1 < (K + 1) * n then
      tripledIsoSol hn a W ⟨n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ +
        (((j.1 / n - 1 : ℕ) : ℝ)) * W
    else
      tripledIsoSol hn a W ⟨2 * n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ +
        (((K - 1 : ℕ) : ℝ)) * W

private theorem tiledSol_monotone {n : ℕ} (hn : 0 < n) {K : ℕ} (hK : 1 ≤ K)
    (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) :
    Monotone (tiledSol hn K a W) := by
  have hz_mono : Monotone (tripledIsoSol hn a W) := tripledIsoSol_monotone hn a W
  obtain ⟨_, _, hwrap⟩ := tripledIsoSol_boundary_eq hn a hW
  apply monotone_of_lineGap_nonneg
  intro i
  rw [lineGap_eq]
  have hm_lt : i.1 + 1 < (K + 2) * n := by omega
  unfold tiledSol
  dsimp only
  by_cases hm1 : i.1 + 1 < n
  · have hm0 : i.1 < n := by omega
    simp only [hm1, hm0, ↓reduceDIte]
    have := hz_mono (show (⟨i.1, by omega⟩ : Fin (3 * n)) ≤ ⟨i.1 + 1, by omega⟩ from
      Fin.mk_le_mk.mpr (by omega))
    linarith
  · by_cases hm0 : i.1 < n
    · have h2n : 2 * n ≤ (K + 1) * n := Nat.mul_le_mul_right n (by omega)
      have hm1K : i.1 + 1 < (K + 1) * n := by omega
      simp only [hm1, hm0, hm1K, ↓reduceDIte]
      have hmod : (i.1 + 1) % n = 0 := by rw [show i.1 + 1 = n by omega, Nat.mod_self]
      have hdiv : (i.1 + 1) / n = 1 := by rw [show i.1 + 1 = n by omega, Nat.div_self hn]
      have hfin1 : (⟨i.1, by omega⟩ : Fin (3 * n)) = ⟨n - 1, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      have hfin2 : (⟨n + (i.1 + 1) % n,
          by have := Nat.mod_lt (i.1 + 1) hn; omega⟩ : Fin (3 * n)) =
          ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hfin1, hfin2, hdiv]
      have := hz_mono (show (⟨n - 1, by omega⟩ : Fin (3 * n)) ≤ ⟨n, by omega⟩ from
        Fin.mk_le_mk.mpr (by omega))
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      linarith
    · by_cases hm1K : i.1 + 1 < (K + 1) * n
      · have hm0K : i.1 < (K + 1) * n := by omega
        simp only [hm1, hm0, hm1K, hm0K, ↓reduceDIte]
        rcases div_mod_succ hn i.1 with ⟨hmlt, hdiv_eq, hmod_eq⟩ | ⟨hmeq, hdiv_eq, hmod_eq⟩
        · have := hz_mono (show
            (⟨n + i.1 % n, by have := Nat.mod_lt i.1 hn; omega⟩ : Fin (3 * n)) ≤
            ⟨n + (i.1 + 1) % n, by have := Nat.mod_lt (i.1 + 1) hn; omega⟩ from
            Fin.mk_le_mk.mpr (by omega))
          rw [hdiv_eq]
          linarith
        · have hdiv_ge : 1 ≤ i.1 / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
          have hfin1 : (⟨n + i.1 % n, by have := Nat.mod_lt i.1 hn; omega⟩ : Fin (3 * n)) =
              ⟨2 * n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hfin2 : (⟨n + (i.1 + 1) % n,
              by have := Nat.mod_lt (i.1 + 1) hn; omega⟩ : Fin (3 * n)) =
              ⟨n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin1, hfin2, hdiv_eq]
          have hsub_cast : (((i.1 / n + 1 - 1 : ℕ) : ℝ)) = (((i.1 / n - 1 : ℕ) : ℝ)) + 1 := by
            have : i.1 / n + 1 - 1 = (i.1 / n - 1) + 1 := by omega
            rw [this]; push_cast; ring
          rw [hsub_cast]
          linarith
      · by_cases hm0K : i.1 < (K + 1) * n
        · simp only [hm1, hm0, hm1K, hm0K, ↓reduceDIte]
          have hmeq : i.1 + 1 = (K + 1) * n := by omega
          have hKn : K * n + n = (K + 1) * n := by ring
          have hdiv_m : i.1 / n = K := Nat.div_eq_of_lt_le (by omega) (by omega)
          have hmod_m : i.1 % n = n - 1 := by
            have hd1 := Nat.div_add_mod i.1 n
            rw [hdiv_m, mul_comm] at hd1
            omega
          have hmod_m1 : (i.1 + 1) % n = 0 := by rw [hmeq, Nat.mul_mod_left]
          have hfin1 : (⟨n + i.1 % n, by have := Nat.mod_lt i.1 hn; omega⟩ : Fin (3 * n)) =
              ⟨2 * n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
          have hfin2 : (⟨2 * n + (i.1 + 1) % n,
              by have := Nat.mod_lt (i.1 + 1) hn; omega⟩ : Fin (3 * n)) =
              ⟨2 * n, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin1, hfin2, hdiv_m]
          have := hz_mono (show (⟨2 * n - 1, by omega⟩ : Fin (3 * n)) ≤ ⟨2 * n, by omega⟩ from
            Fin.mk_le_mk.mpr (by omega))
          linarith
        · simp only [hm1, hm0, hm1K, hm0K, ↓reduceDIte]
          have hK2 : (K + 1 + 1) * n = (K + 2) * n := by ring
          have hdiv_m : i.1 / n = K + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          have hdiv_m1 : (i.1 + 1) / n = K + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
          rcases div_mod_succ hn i.1 with ⟨_, _, hmod_eq⟩ | ⟨_, hdiv_eq, _⟩
          · have := hz_mono (show
              (⟨2 * n + i.1 % n, by have := Nat.mod_lt i.1 hn; omega⟩ : Fin (3 * n)) ≤
              ⟨2 * n + (i.1 + 1) % n, by have := Nat.mod_lt (i.1 + 1) hn; omega⟩ from
              Fin.mk_le_mk.mpr (by omega))
            linarith
          · omega

private theorem tiledArray_step_down {n : ℕ} (hn : 0 < n) (K : ℕ) (a : Fin n → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (s : ℝ) {q₀ : ℕ}
    (hnonneg : ∀ q, q₀ ≤ q → q ≤ K → 0 ≤ isoTotal a (s - ((q : ℝ) - 1) * W)) :
    ∀ r, q₀ * n ≤ r → r ≤ (K + 2) * n →
      ∃ r', r' ≤ (q₀ + 1) * n ∧
        isoPrefixSum (tiledArray hn K a W) s r' ≤ isoPrefixSum (tiledArray hn K a W) s r := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hlo hhi
    by_cases hle : r ≤ (q₀ + 1) * n
    · exact ⟨r, hle, le_rfl⟩
    · have hgt : (q₀ + 1) * n < r := lt_of_not_ge hle
      have hq1_mul : (q₀ + 1) * n = q₀ * n + n := by ring
      set q := (r - n) / n
      set i := (r - n) % n
      have hq_ge : q₀ ≤ q := (Nat.le_div_iff_mul_le hn).mpr (by omega)
      have hi_le : i ≤ n := (Nat.mod_lt (r - n) hn).le
      by_cases hq_le : q ≤ K
      · have hjump := (isoPrefixSum_tiledArray_jump hn K a hW s q i hq_le hi_le).1
        have hdecomp : q * n + i = r - n := by
          have := Nat.div_add_mod (r - n) n; rw [mul_comm] at this; exact this
        have hsub_add : r - n + n = r := by omega
        rw [hdecomp, hsub_add] at hjump
        have hD : 0 ≤ isoTotal a (s - ((q : ℝ) - 1) * W) := hnonneg q hq_ge hq_le
        obtain ⟨r', hr'le, hr'sum⟩ := ih (r - n) (by omega) (by omega) (by omega)
        exact ⟨r', hr'le, by linarith⟩
      · have hr_eq : r = (K + 2) * n := by
          have h1 : (K + 1) * n ≤ r - n := (Nat.le_div_iff_mul_le hn).mp (by omega)
          have h2 : (K + 2) * n = (K + 1) * n + n := by ring
          omega
        have hK_ge : q₀ ≤ K := by
          have h1 : (q₀ + 1) * n < (K + 2) * n := hr_eq ▸ hgt
          have : q₀ + 1 < K + 2 := Nat.lt_of_mul_lt_mul_right h1
          omega
        have hjump := (isoPrefixSum_tiledArray_jump hn K a hW s K n le_rfl le_rfl).1
        have hidx1 : K * n + n = (K + 1) * n := by ring
        have hidx2 : K * n + n + n = r := by rw [hr_eq]; ring
        rw [hidx2, hidx1] at hjump
        have hD : 0 ≤ isoTotal a (s - ((K : ℝ) - 1) * W) := hnonneg K hK_ge le_rfl
        have hK1_lt : (K + 1) * n < r := by
          have h2 : (K + 2) * n = (K + 1) * n + n := by ring
          omega
        obtain ⟨r', hr'le, hr'sum⟩ := ih ((K + 1) * n) hK1_lt
          (Nat.mul_le_mul_right n (by omega)) (Nat.mul_le_mul_right n (by omega))
        exact ⟨r', hr'le, by linarith⟩

private theorem tiledArray_step_up {n : ℕ} (hn : 0 < n) (K : ℕ) (a : Fin n → ℝ)
    {W : ℝ} (hW : 0 ≤ W) (s : ℝ) {q₁ : ℕ} (hq₁ : q₁ ≤ K + 1)
    (hneg : ∀ q, q < q₁ → isoTotal a (s - (q : ℝ) * W) < 0) :
    ∀ r, r < q₁ * n →
      ∃ r', q₁ * n ≤ r' ∧ r' < (q₁ + 1) * n ∧
        isoPrefixSum (tiledArray hn K a W) s r' ≤ isoPrefixSum (tiledArray hn K a W) s r := by
  intro r hr
  induction hd : q₁ * n - r using Nat.strong_induction_on generalizing r with
  | ind d ih =>
    set q := r / n
    set i := r % n
    have hq_lt : q < q₁ := Nat.div_lt_of_lt_mul (mul_comm q₁ n ▸ hr)
    have hq_le : q ≤ K := by omega
    have hi_le : i ≤ n := (Nat.mod_lt r hn).le
    have hjump := (isoPrefixSum_tiledArray_jump hn K a hW s q i hq_le hi_le).2
    have hdecomp : q * n + i = r := by
      have := Nat.div_add_mod r n; rw [mul_comm] at this; exact this
    rw [hdecomp] at hjump
    have hD : isoTotal a (s - (q : ℝ) * W) < 0 := hneg q hq_lt
    by_cases hreach : r + n < q₁ * n
    · obtain ⟨r', hr1, hr2, hrsum⟩ := ih (q₁ * n - (r + n)) (by omega) (r + n) hreach rfl
      exact ⟨r', hr1, hr2, by linarith⟩
    · refine ⟨r + n, by omega, ?_, by linarith⟩
      have : (q₁ + 1) * n = q₁ * n + n := by ring
      omega

private theorem tiledSol_cut_min_case1 {n : ℕ} (hn : 0 < n) {K : ℕ} (hK : 1 ≤ K)
    (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) (s : ℝ) (hI : 0 ≤ isoTotal a s)
    (r : ℕ) (hr : r ≤ (K + 2) * n) :
    isoPrefixSum (tiledArray hn K a W) s (isoCut (tiledSol hn K a W) s) ≤
      isoPrefixSum (tiledArray hn K a W) s r := by
  have hz_mono := tripledIsoSol_monotone hn a W
  have hY_mono := tiledSol_monotone hn hK a hW
  obtain ⟨_, hbd2, _⟩ := tripledIsoSol_boundary_eq hn a hW
  have hmin_b : ∀ u m, m ≤ 3 * n →
      isoPrefixSum (tiledArray hn 1 a W) u (isoCut (tripledIsoSol hn a W) u) ≤
        isoPrefixSum (tiledArray hn 1 a W) u m :=
    fun u m hm ↦ (isoCut_linearIsoM_is_smallest_min (tiledArray hn 1 a W) u).2.1 m hm
  have hk_lt : isoCut (tripledIsoSol hn a W) s < 2 * n := (tripled_cut_cases hn a hW s).1 hI |>.2
  have hge_2n : s ≤ tripledIsoSol hn a W ⟨2 * n, by omega⟩ := by
    by_contra hlt; push Not at hlt
    have := (lt_isoCut_iff hz_mono s ⟨2 * n, by omega⟩).mpr hlt
    dsimp only at this; omega
  have h2n_le : 2 * n ≤ (K + 2) * n := Nat.mul_le_mul_right n (by omega)
  have hcut_eq : isoCut (tiledSol hn K a W) s = isoCut (tripledIsoSol hn a W) s := by
    apply isoCut_eq_of_iff hY_mono s (by omega)
    intro j
    unfold tiledSol
    split_ifs with h0 hK'
    · exact (lt_isoCut_iff hz_mono s ⟨j.1, by omega⟩).symm
    · by_cases hj2 : j.1 < 2 * n
      · have hdiv : j.1 / n = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hmod : j.1 % n = j.1 - n := by
          have := Nat.div_add_mod j.1 n; rw [hdiv, mul_one] at this; omega
        have hfin : (⟨n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ : Fin (3 * n)) =
            ⟨j.1, by omega⟩ := Fin.ext (by dsimp only; omega)
        rw [hdiv, hfin]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
        exact (lt_isoCut_iff hz_mono s ⟨j.1, by omega⟩).symm
      · have hdiv_ge : 2 ≤ j.1 / n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
        have hge_s : s ≤ tripledIsoSol hn a W
            ⟨n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ +
            (((j.1 / n - 1 : ℕ) : ℝ)) * W := by
          have h1 : tripledIsoSol hn a W ⟨n, by omega⟩ ≤
              tripledIsoSol hn a W ⟨n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ :=
            hz_mono (Fin.mk_le_mk.mpr (by omega))
          have h2 : (1 : ℝ) ≤ ((j.1 / n - 1 : ℕ) : ℝ) := by
            have : 1 ≤ j.1 / n - 1 := by omega
            exact_mod_cast this
          have h3 : W ≤ (((j.1 / n - 1 : ℕ) : ℝ)) * W := by nlinarith
          linarith
        constructor
        · intro hlt; linarith
        · intro hlt; omega
    · have hge_s : s ≤ tripledIsoSol hn a W
          ⟨2 * n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ +
          (((K - 1 : ℕ) : ℝ)) * W := by
        have h1 : tripledIsoSol hn a W ⟨2 * n, by omega⟩ ≤
            tripledIsoSol hn a W ⟨2 * n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ :=
          hz_mono (Fin.mk_le_mk.mpr (by omega))
        have h2 : (0 : ℝ) ≤ (((K - 1 : ℕ) : ℝ)) * W := mul_nonneg (Nat.cast_nonneg _) hW
        linarith
      have h2n_le' : 2 * n ≤ (K + 1) * n := Nat.mul_le_mul_right n (by omega)
      constructor
      · intro hlt; linarith
      · intro hlt; omega
  rw [hcut_eq]
  have hshift0 : ∀ m, m ≤ 2 * n →
      isoPrefixSum (tiledArray hn K a W) s m = isoPrefixSum (tiledArray hn 1 a W) s m := by
    intro m hm
    have h := isoPrefixSum_tiledArray_shift hn 1 K a W s 0 m (by omega) (by omega)
    simp only [zero_mul, zero_add, isoPrefixSum_zero, sub_zero, Nat.cast_zero] at h
    exact h
  by_cases hr2 : r ≤ 2 * n
  · rw [hshift0 _ hk_lt.le, hshift0 r hr2]
    exact hmin_b s r (by omega)
  · obtain ⟨r', hr'le, hr'sum⟩ := tiledArray_step_down hn K a hW s (q₀ := 1)
      (fun q hq _ ↦ le_trans hI (isoTotal_antitone a (by
        have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
        nlinarith)))
      r (by omega) hr
    have hr'2 : r' ≤ 2 * n := by omega
    have hmin_r' : isoPrefixSum (tiledArray hn K a W) s (isoCut (tripledIsoSol hn a W) s) ≤
        isoPrefixSum (tiledArray hn K a W) s r' := by
      rw [hshift0 _ hk_lt.le, hshift0 r' hr'2]
      exact hmin_b s r' (by omega)
    exact le_trans hmin_r' hr'sum

private theorem tiledSol_cut_min_case2 {n : ℕ} (hn : 0 < n) {K : ℕ} (hK : 1 ≤ K)
    (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) (s : ℝ) (hII : isoTotal a (s - (K : ℝ) * W) < 0)
    (r : ℕ) (hr : r ≤ (K + 2) * n) :
    isoPrefixSum (tiledArray hn K a W) s (isoCut (tiledSol hn K a W) s) ≤
      isoPrefixSum (tiledArray hn K a W) s r := by
  have hz_mono := tripledIsoSol_monotone hn a W
  have hY_mono := tiledSol_monotone hn hK a hW
  have hmin_b : ∀ u m, m ≤ 3 * n →
      isoPrefixSum (tiledArray hn 1 a W) u (isoCut (tripledIsoSol hn a W) u) ≤
        isoPrefixSum (tiledArray hn 1 a W) u m :=
    fun u m hm ↦ (isoCut_linearIsoM_is_smallest_min (tiledArray hn 1 a W) u).2.1 m hm
  set s' := s - ((K - 1 : ℕ) : ℝ) * W
  have hs'W : s' - W = s - (K : ℝ) * W := by
    have hKeq : ((K - 1 : ℕ) : ℝ) + 1 = (K : ℝ) := by
      have : K - 1 + 1 = K := by omega
      exact_mod_cast this
    dsimp only [s']; rw [← hKeq]; ring
  have hDs'W : isoTotal a (s' - W) < 0 := hs'W.symm ▸ hII
  have hk_gt : 2 * n < isoCut (tripledIsoSol hn a W) s' :=
    (tripled_cut_cases hn a hW s').2.1 hDs'W |>.2
  have hk_le : isoCut (tripledIsoSol hn a W) s' ≤ 3 * n := isoCut_le (tripledIsoSol hn a W) s'
  have hlt_2n : tripledIsoSol hn a W ⟨2 * n - 1, by omega⟩ < s' :=
    (lt_isoCut_iff hz_mono s' ⟨2 * n - 1, by omega⟩).mp (by dsimp only; omega)
  have hK3 : (K - 1) * n + 3 * n = (K + 2) * n := by
    have hKeq : K - 1 + 3 = K + 2 := by omega
    calc (K - 1) * n + 3 * n = (K - 1 + 3) * n := by ring
      _ = (K + 2) * n := by rw [hKeq]
  have hK2 : (K - 1) * n + 2 * n = (K + 1) * n := by
    have hKeq : K - 1 + 2 = K + 1 := by omega
    calc (K - 1) * n + 2 * n = (K - 1 + 2) * n := by ring
      _ = (K + 1) * n := by rw [hKeq]
  have hK2' : (K + 2) * n = (K + 1) * n + n := by ring
  have hcut_eq : isoCut (tiledSol hn K a W) s = (K - 1) * n + isoCut (tripledIsoSol hn a W) s' := by
    apply isoCut_eq_of_iff hY_mono s (by omega)
    intro j
    unfold tiledSol
    split_ifs with h0 hK'
    · have hjlt : j.1 < (K - 1) * n + isoCut (tripledIsoSol hn a W) s' := by omega
      have h1 : tripledIsoSol hn a W ⟨j.1, by omega⟩ ≤
          tripledIsoSol hn a W ⟨2 * n - 1, by omega⟩ :=
        hz_mono (Fin.mk_le_mk.mpr (by omega))
      have h2 : s' ≤ s := by dsimp only [s']; nlinarith [Nat.cast_nonneg (α := ℝ) (K - 1)]
      constructor
      · intro _; exact hjlt
      · intro _; linarith
    · have hjlt : j.1 < (K - 1) * n + isoCut (tripledIsoSol hn a W) s' := by omega
      have hdiv_lt : j.1 / n < K + 1 := Nat.div_lt_of_lt_mul (mul_comm (K + 1) n ▸ hK')
      have hdiv_le : j.1 / n ≤ K := by omega
      have h1 : tripledIsoSol hn a W ⟨n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ ≤
          tripledIsoSol hn a W ⟨2 * n - 1, by omega⟩ :=
        hz_mono (Fin.mk_le_mk.mpr (by have := Nat.mod_lt j.1 hn; omega))
      have h2 : (((j.1 / n - 1 : ℕ) : ℝ)) * W ≤ (((K - 1 : ℕ) : ℝ)) * W :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) hW
      constructor
      · intro _; exact hjlt
      · intro _; dsimp only [s'] at hlt_2n; linarith
    · have hK2_eq : (K + 1 + 1) * n = (K + 2) * n := by ring
      have hdiv_eq : j.1 / n = K + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmod_eq : j.1 % n = j.1 - (K + 1) * n := by
        have := Nat.div_add_mod j.1 n; rw [hdiv_eq, mul_comm] at this; omega
      have hlt_iff : tripledIsoSol hn a W ⟨2 * n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ +
          (((K - 1 : ℕ) : ℝ)) * W < s ↔
          tripledIsoSol hn a W ⟨2 * n + j.1 % n, by have := Nat.mod_lt j.1 hn; omega⟩ < s' := by
        dsimp only [s']; constructor <;> intro h <;> linarith
      rw [hlt_iff, ← lt_isoCut_iff hz_mono s']
      dsimp only
      constructor <;> intro h <;> omega
  rw [hcut_eq]
  have hshift_last : ∀ m, m ≤ 3 * n →
      isoPrefixSum (tiledArray hn K a W) s ((K - 1) * n + m) -
        isoPrefixSum (tiledArray hn K a W) s ((K - 1) * n) =
        isoPrefixSum (tiledArray hn 1 a W) s' m := fun m hm ↦
    isoPrefixSum_tiledArray_shift hn 1 K a W s (K - 1) m (by omega) hm
  by_cases hr_ge : (K - 1) * n ≤ r
  · set m := r - (K - 1) * n
    have hm_eq : (K - 1) * n + m = r := by omega
    have hm_le : m ≤ 3 * n := by omega
    have h1 := hshift_last (isoCut (tripledIsoSol hn a W) s') hk_le
    have h2 := hshift_last m hm_le
    rw [hm_eq] at h2
    linarith [hmin_b s' m hm_le]
  · obtain ⟨r', hr'1, hr'2, hr'sum⟩ := tiledArray_step_up hn K a hW s (q₁ := K - 1) (by omega)
      (fun q hq ↦ lt_of_le_of_lt (isoTotal_antitone a (by
        have hqK : (q : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith)) hII)
      r (by omega)
    set m := r' - (K - 1) * n
    have hm_eq : (K - 1) * n + m = r' := by omega
    have hstep_n : (K - 1 + 1) * n = (K - 1) * n + n := by ring
    have hm_le : m ≤ 3 * n := by omega
    have h1 := hshift_last (isoCut (tripledIsoSol hn a W) s') hk_le
    have h2 := hshift_last m hm_le
    rw [hm_eq] at h2
    linarith [hmin_b s' m hm_le]

private theorem tiledSol_cut_case3 {n : ℕ} (hn : 0 < n) {K : ℕ} (hK : 1 ≤ K)
    (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) (s : ℝ) {t : ℕ} (ht1 : 1 ≤ t) (htK : t ≤ K)
    (hDt_neg : isoTotal a (s - ((t - 1 : ℕ) : ℝ) * W) < 0)
    (hDt_pos : 0 ≤ isoTotal a (s - (t : ℝ) * W)) :
    isoCut (tiledSol hn K a W) s =
      (t - 1) * n + isoCut (tripledIsoSol hn a W) (s - ((t - 1 : ℕ) : ℝ) * W) := by
  have hz_mono := tripledIsoSol_monotone hn a W
  have hY_mono := tiledSol_monotone hn hK a hW
  obtain ⟨hbd1, hbd2, _⟩ := tripledIsoSol_boundary_eq hn a hW
  set s' := s - ((t - 1 : ℕ) : ℝ) * W
  have hs'W : s' - W = s - (t : ℝ) * W := by
    have hteq : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
      have : t - 1 + 1 = t := by omega
      exact_mod_cast this
    dsimp only [s']; rw [← hteq]; ring
  obtain ⟨hk_s'W_lt, hk_shift, hk_s'_gt⟩ :=
    (tripled_cut_cases hn a hW s').2.2 hDt_neg (hs'W.symm ▸ hDt_pos)
  have hk_s'_le : isoCut (tripledIsoSol hn a W) s' ≤ 3 * n := isoCut_le (tripledIsoSol hn a W) s'
  have ht3 : (t - 1) * n + 3 * n = (t + 2) * n := by
    have : t - 1 + 3 = t + 2 := by omega
    calc (t - 1) * n + 3 * n = (t - 1 + 3) * n := by ring
      _ = (t + 2) * n := by rw [this]
  have ht2 : (t - 1) * n + 2 * n = (t + 1) * n := by
    have : t - 1 + 2 = t + 1 := by omega
    calc (t - 1) * n + 2 * n = (t - 1 + 2) * n := by ring
      _ = (t + 1) * n := by rw [this]
  have ht1_mul : (t - 1) * n + n = t * n := by
    have : t - 1 + 1 = t := by omega
    calc (t - 1) * n + n = (t - 1 + 1) * n := by ring
      _ = t * n := by rw [this]
  have ht2_le_K2 : (t + 2) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n (by omega)
  apply isoCut_eq_of_iff hY_mono s (by omega)
  intro j
  unfold tiledSol
  have hz_n_1 : tripledIsoSol hn a W ⟨n - 1, by omega⟩ < s' :=
    (lt_isoCut_iff hz_mono s' ⟨n - 1, by omega⟩).mp (by dsimp only; omega)
  have hz_2n_ge : s' - W ≤ tripledIsoSol hn a W ⟨2 * n, by omega⟩ := by
    by_contra hlt; push Not at hlt
    have := (lt_isoCut_iff hz_mono (s' - W) ⟨2 * n, by omega⟩).mpr hlt
    dsimp only at this; omega
  split_ifs with h0 hK'
  · have hjlt : j.1 < (t - 1) * n + isoCut (tripledIsoSol hn a W) s' := by omega
    have h1 : tripledIsoSol hn a W ⟨j.1, by omega⟩ ≤
        tripledIsoSol hn a W ⟨n - 1, by omega⟩ :=
      hz_mono (Fin.mk_le_mk.mpr (by omega))
    have h2 : s' ≤ s := by dsimp only [s']; nlinarith [Nat.cast_nonneg (α := ℝ) (t - 1)]
    constructor
    · intro _; exact hjlt
    · intro _; linarith
  · set q := j.1 / n
    set i := j.1 % n
    have hi_lt : i < n := Nat.mod_lt j.1 hn
    have hq_ge1 : 1 ≤ q := (Nat.le_div_iff_mul_le hn).mpr (by omega)
    have hq_ltK1 : q < K + 1 := Nat.div_lt_of_lt_mul (mul_comm (K + 1) n ▸ hK')
    have hdecomp : q * n + i = j.1 := by
      have := Nat.div_add_mod j.1 n; rw [mul_comm] at this; exact this
    by_cases hq_lt : q < t
    · have h1 : tripledIsoSol hn a W ⟨n + i, by omega⟩ ≤
          tripledIsoSol hn a W ⟨2 * n - 1, by omega⟩ :=
        hz_mono (Fin.mk_le_mk.mpr (by omega))
      have h3 : (((q - 1 : ℕ) : ℝ)) + 1 ≤ ((t - 1 : ℕ) : ℝ) := by
        have : q - 1 + 1 ≤ t - 1 := by omega
        exact_mod_cast this
      have hqn : (q + 1) * n ≤ t * n := Nat.mul_le_mul_right n (by omega)
      have hqn' : (q + 1) * n = q * n + n := by ring
      have hjlt : j.1 < (t - 1) * n + isoCut (tripledIsoSol hn a W) s' := by omega
      constructor
      · intro _; exact hjlt
      · intro _; dsimp only [s'] at hz_n_1; nlinarith
    · by_cases hq_eq : q = t
      · have hlt_iff : tripledIsoSol hn a W ⟨n + i, by omega⟩ + (((q - 1 : ℕ) : ℝ)) * W < s ↔
            tripledIsoSol hn a W ⟨n + i, by omega⟩ < s' := by
          rw [hq_eq]; dsimp only [s']; constructor <;> intro h <;> linarith
        rw [hlt_iff, ← lt_isoCut_iff hz_mono s']
        dsimp only
        have hqn : q * n = t * n := by rw [hq_eq]
        have hj_eq : (t - 1) * n + (n + i) = j.1 := by omega
        constructor <;> intro h <;> omega
      · by_cases hq_eq1 : q = t + 1
        · have hlt_iff : tripledIsoSol hn a W ⟨n + i, by omega⟩ +
              (((q - 1 : ℕ) : ℝ)) * W < s ↔
              tripledIsoSol hn a W ⟨n + i, by omega⟩ < s' - W := by
            have hsub : (((q - 1 : ℕ) : ℝ)) = ((t - 1 : ℕ) : ℝ) + 1 := by
              have : q - 1 = (t - 1) + 1 := by omega
              rw [this]; push_cast; ring
            rw [hsub]; dsimp only [s']; constructor <;> intro h <;> linarith
          rw [hlt_iff, ← lt_isoCut_iff hz_mono (s' - W)]
          dsimp only
          have hqn : q * n = (t + 1) * n := by rw [hq_eq1]
          have hj_eq : (t - 1) * n + (2 * n + i) = j.1 := by omega
          rw [hk_shift]
          constructor <;> intro h <;> omega
        · have hq_ge2 : t + 2 ≤ q := by omega
          have h1 : tripledIsoSol hn a W ⟨n, by omega⟩ ≤
              tripledIsoSol hn a W ⟨n + i, by omega⟩ :=
            hz_mono (Fin.mk_le_mk.mpr (by omega))
          have h2 : (((t - 1 : ℕ) : ℝ)) + 2 ≤ ((q - 1 : ℕ) : ℝ) := by
            have : t - 1 + 2 ≤ q - 1 := by omega
            exact_mod_cast this
          have hqn : (t + 2) * n ≤ q * n := Nat.mul_le_mul_right n hq_ge2
          have hjge : (t - 1) * n + isoCut (tripledIsoSol hn a W) s' ≤ j.1 := by omega
          constructor
          · intro hlt; dsimp only [s'] at hz_2n_ge; nlinarith
          · intro hlt; omega
  · set i := j.1 % n
    have hi_lt : i < n := Nat.mod_lt j.1 hn
    have hK2_eq : (K + 1 + 1) * n = (K + 2) * n := by ring
    have hdiv_eq : j.1 / n = K + 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have hdecomp : (K + 1) * n + i = j.1 := by
      have := Nat.div_add_mod j.1 n; rw [hdiv_eq, mul_comm] at this; exact this
    by_cases ht_eq_K : t = K
    · subst ht_eq_K
      have hlt_iff : tripledIsoSol hn a W ⟨2 * n + i, by omega⟩ +
          (((t - 1 : ℕ) : ℝ)) * W < s ↔
          tripledIsoSol hn a W ⟨2 * n + i, by omega⟩ < s' := by
        dsimp only [s']; constructor <;> intro h <;> linarith
      rw [hlt_iff, ← lt_isoCut_iff hz_mono s']
      dsimp only
      constructor <;> intro h <;> omega
    · have h1 : tripledIsoSol hn a W ⟨2 * n, by omega⟩ ≤
          tripledIsoSol hn a W ⟨2 * n + i, by omega⟩ :=
        hz_mono (Fin.mk_le_mk.mpr (by omega))
      have h2 : (((t - 1 : ℕ) : ℝ)) + 1 ≤ ((K - 1 : ℕ) : ℝ) := by
        have : t - 1 + 1 ≤ K - 1 := by omega
        exact_mod_cast this
      have hKn : (t + 2) * n ≤ (K + 1) * n := Nat.mul_le_mul_right n (by omega)
      have hjge : (t - 1) * n + isoCut (tripledIsoSol hn a W) s' ≤ j.1 := by omega
      constructor
      · intro hlt; dsimp only [s'] at hz_2n_ge; nlinarith
      · intro hlt; omega

private theorem tiledSol_cut_min_case3 {n : ℕ} (hn : 0 < n) {K : ℕ} (hK : 1 ≤ K)
    (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) (s : ℝ)
    (hI : isoTotal a s < 0) (hII : 0 ≤ isoTotal a (s - (K : ℝ) * W))
    (r : ℕ) (hr : r ≤ (K + 2) * n) :
    isoPrefixSum (tiledArray hn K a W) s (isoCut (tiledSol hn K a W) s) ≤
      isoPrefixSum (tiledArray hn K a W) s r := by
  have hmin_b : ∀ u m, m ≤ 3 * n →
      isoPrefixSum (tiledArray hn 1 a W) u (isoCut (tripledIsoSol hn a W) u) ≤
        isoPrefixSum (tiledArray hn 1 a W) u m :=
    fun u m hm ↦ (isoCut_linearIsoM_is_smallest_min (tiledArray hn 1 a W) u).2.1 m hm
  have hex_t : ∃ t : ℕ, 1 ≤ t ∧ t ≤ K ∧
      isoTotal a (s - ((t - 1 : ℕ) : ℝ) * W) < 0 ∧
      0 ≤ isoTotal a (s - (t : ℝ) * W) := by
    suffices h : ∀ m : ℕ, 1 ≤ m → m ≤ K → 0 ≤ isoTotal a (s - (m : ℝ) * W) →
        ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧
          isoTotal a (s - ((t - 1 : ℕ) : ℝ) * W) < 0 ∧
          0 ≤ isoTotal a (s - (t : ℝ) * W) by
      exact h K hK le_rfl hII
    intro m
    induction m with
    | zero => intro h0; omega
    | succ m ih =>
      intro _ hmK hnonneg
      by_cases hprev : 0 ≤ isoTotal a (s - (m : ℝ) * W)
      · by_cases hm0 : m = 0
        · subst hm0
          simp only [Nat.cast_zero, zero_mul, sub_zero] at hprev
          linarith
        · obtain ⟨t, ht1, ht2, hA, hB⟩ := ih (by omega) (by omega) hprev
          exact ⟨t, ht1, by omega, hA, hB⟩
      · push Not at hprev
        exact ⟨m + 1, by omega, le_rfl,
          by simpa only [Nat.add_sub_cancel] using hprev, hnonneg⟩
  obtain ⟨t, ht1, htK, hDt_neg, hDt_pos⟩ := hex_t
  set s' := s - ((t - 1 : ℕ) : ℝ) * W
  have hk_s'_le : isoCut (tripledIsoSol hn a W) s' ≤ 3 * n := isoCut_le (tripledIsoSol hn a W) s'
  have ht3 : (t - 1) * n + 3 * n = (t + 2) * n := by
    have : t - 1 + 3 = t + 2 := by omega
    calc (t - 1) * n + 3 * n = (t - 1 + 3) * n := by ring
      _ = (t + 2) * n := by rw [this]
  have ht2_le_K2 : (t + 2) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n (by omega)
  rw [tiledSol_cut_case3 hn hK a hW s ht1 htK hDt_neg hDt_pos]
  have hshift_win : ∀ m, m ≤ 3 * n →
      isoPrefixSum (tiledArray hn K a W) s ((t - 1) * n + m) -
        isoPrefixSum (tiledArray hn K a W) s ((t - 1) * n) =
        isoPrefixSum (tiledArray hn 1 a W) s' m := fun m hm ↦
    isoPrefixSum_tiledArray_shift hn 1 K a W s (t - 1) m (by omega) hm
  have hwin_opt : ∀ r', (t - 1) * n ≤ r' → r' ≤ (t + 2) * n →
      isoPrefixSum (tiledArray hn K a W) s ((t - 1) * n + isoCut (tripledIsoSol hn a W) s') ≤
        isoPrefixSum (tiledArray hn K a W) s r' := by
    intro r' hr'1 hr'2
    set m := r' - (t - 1) * n
    have hm_eq : (t - 1) * n + m = r' := by omega
    have hm_le : m ≤ 3 * n := by omega
    have h1 := hshift_win (isoCut (tripledIsoSol hn a W) s') hk_s'_le
    have h2 := hshift_win m hm_le
    rw [hm_eq] at h2
    linarith [hmin_b s' m hm_le]
  have ht_step : (t - 1 + 1) * n ≤ (t + 2) * n := Nat.mul_le_mul_right n (by omega)
  by_cases hr_lo : r < (t - 1) * n
  · obtain ⟨r', hr'1, hr'2, hr'sum⟩ := tiledArray_step_up hn K a hW s (q₁ := t - 1) (by omega)
      (fun q hq ↦ lt_of_le_of_lt (isoTotal_antitone a (by
        have : (q : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        nlinarith)) hDt_neg)
      r hr_lo
    exact le_trans (hwin_opt r' hr'1 (by omega)) hr'sum
  · by_cases hr_hi : r ≤ (t + 2) * n
    · exact hwin_opt r (by omega) hr_hi
    · have ht1_le : (t + 1) * n ≤ (t + 2) * n := Nat.mul_le_mul_right n (by omega)
      obtain ⟨r', hr'le, hr'sum⟩ := tiledArray_step_down hn K a hW s (q₀ := t + 1)
        (fun q hq _ ↦ le_trans hDt_pos (isoTotal_antitone a (by
          have hcast : (t : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hq
          nlinarith)))
        r (by omega) hr
      by_cases hr'_ge : (t - 1) * n ≤ r'
      · exact le_trans (hwin_opt r' hr'_ge hr'le) hr'sum
      · obtain ⟨r'', hr''1, hr''2, hr''sum⟩ := tiledArray_step_up hn K a hW s (q₁ := t - 1)
          (by omega)
          (fun q hq ↦ lt_of_le_of_lt (isoTotal_antitone a (by
            have : (q : ℝ) ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
            nlinarith)) hDt_neg)
          r' (by omega)
        exact le_trans (hwin_opt r'' hr''1 (by omega)) (le_trans hr''sum hr'sum)

private theorem tiledSol_cut_min {n : ℕ} (hn : 0 < n) {K : ℕ} (hK : 1 ≤ K)
    (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) (s : ℝ) (r : ℕ) (hr : r ≤ (K + 2) * n) :
    isoPrefixSum (tiledArray hn K a W) s (isoCut (tiledSol hn K a W) s) ≤
      isoPrefixSum (tiledArray hn K a W) s r := by
  by_cases hI : 0 ≤ isoTotal a s
  · exact tiledSol_cut_min_case1 hn hK a hW s hI r hr
  · push Not at hI
    by_cases hII : isoTotal a (s - (K : ℝ) * W) < 0
    · exact tiledSol_cut_min_case2 hn hK a hW s hII r hr
    · push Not at hII
      exact tiledSol_cut_min_case3 hn hK a hW s hI hII r hr

/-- **Tripled-array theorem for cyclic `L₁` isotonic regression**:
for `n ≥ 1`, `W ≥ 0`, and any `a : Fin n → ℝ`, letting `y` be the middle block of
`linearIsoM` on `(a - W, a, a + W)`, `y` is monotone, cyclic-feasible (`y_{n-1} ≤ y_0 + W`),
and globally optimal over all monotone cyclic-feasible `w`. -/
theorem tripled_cyclic_iso_optimal {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) {W : ℝ} (hW : 0 ≤ W) :
    let z := (linearIsoM (tiledArray hn 1 a W)).eval RealRAMOp.honest
    let y : Fin n → ℝ := fun i ↦ z ⟨n + i.1, by omega⟩
    Monotone y ∧ y ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ y ⟨0, hn⟩ + W ∧
      ∀ w : Fin n → ℝ, Monotone w →
        w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ w ⟨0, hn⟩ + W →
        lineCostOne a y ≤ lineCostOne a w := by
  change Monotone (fun i : Fin n ↦ tripledIsoSol hn a W ⟨n + i.1, by omega⟩) ∧
    tripledIsoSol hn a W ⟨n + (n - 1), by omega⟩ ≤
      tripledIsoSol hn a W ⟨n + 0, by omega⟩ + W ∧
    ∀ w : Fin n → ℝ, Monotone w →
      w ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ w ⟨0, hn⟩ + W →
      lineCostOne a (fun i : Fin n ↦ tripledIsoSol hn a W ⟨n + i.1, by omega⟩) ≤
        lineCostOne a w
  let y : Fin n → ℝ := fun i ↦ tripledIsoSol hn a W ⟨n + i.1, by omega⟩
  have hz_mono : Monotone (tripledIsoSol hn a W) := tripledIsoSol_monotone hn a W
  have hy_mono : Monotone y := fun i j hij ↦ hz_mono (Fin.mk_le_mk.mpr (by omega))
  obtain ⟨_, _, hwrap⟩ := tripledIsoSol_boundary_eq hn a hW
  have hy_wrap : tripledIsoSol hn a W ⟨n + (n - 1), by omega⟩ ≤
      tripledIsoSol hn a W ⟨n + 0, by omega⟩ + W := by
    have hfin1 : (⟨n + (n - 1), by omega⟩ : Fin (3 * n)) = ⟨2 * n - 1, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    have hfin2 : (⟨n + 0, by omega⟩ : Fin (3 * n)) = ⟨n, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    rw [hfin1, hfin2]
    exact hwrap
  refine ⟨hy_mono, hy_wrap, fun w hw_mono hw_wrap ↦ ?_⟩
  have hK_bound : ∀ K : ℕ, 1 ≤ K →
      (K : ℝ) * lineCostOne a y ≤ ((K + 2 : ℕ) : ℝ) * lineCostOne a w := by
    intro K hK
    let W_K : Fin ((K + 2) * n) → ℝ :=
      fun j ↦ w ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ + (((j.1 / n : ℕ) : ℝ) - 1) * W
    have hW_K_mono : Monotone W_K := by
      apply monotone_of_lineGap_nonneg
      intro i
      rw [lineGap_eq]
      dsimp only [W_K]
      rcases div_mod_succ hn i.1 with ⟨hmlt, hdiv_eq, hmod_eq⟩ | ⟨hmeq, hdiv_eq, hmod_eq⟩
      · have := hw_mono (show
          (⟨i.1 % n, Nat.mod_lt _ hn⟩ : Fin n) ≤ ⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ from
          Fin.mk_le_mk.mpr (by omega))
        rw [hdiv_eq]
        linarith
      · have hfin1 : (⟨i.1 % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ :=
          Fin.ext (by dsimp only; omega)
        have hfin2 : (⟨(i.1 + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨0, hn⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [hfin1, hfin2, hdiv_eq]
        push_cast
        linarith
    have hopt_K : lineCostOne (tiledArray hn K a W) (tiledSol hn K a W) ≤
        lineCostOne (tiledArray hn K a W) W_K :=
      iso_opt_of_threshold_min (tiledSol_monotone hn hK a hW) hW_K_mono
        fun s ↦ tiledSol_cut_min hn hK a hW s (isoCut W_K s) (isoCut_le W_K s)
    have hsum_blocks : ∀ f : Fin ((K + 2) * n) → ℝ,
        (∑ j : Fin ((K + 2) * n), f j) =
          ∑ q : Fin (K + 2), ∑ i : Fin n,
            f ⟨q.1 * n + i.1, by
              have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
              have : (q.1 + 1) * n = q.1 * n + n := by ring
              omega⟩ := by
      intro f
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv finProdFinEquiv.symm _ _ ?_
      intro j
      congr 1
      apply Fin.ext
      simp only [finProdFinEquiv_symm_apply]
      have := Nat.div_add_mod j.1 n
      rw [mul_comm] at this
      exact this.symm
    have hcost_W_K : lineCostOne (tiledArray hn K a W) W_K =
        ((K + 2 : ℕ) : ℝ) * lineCostOne a w := by
      rw [lineCostOne_eq_sum_abs (tiledArray hn K a W) W_K, hsum_blocks]
      have hblk : ∀ q : Fin (K + 2),
          (∑ i : Fin n, |tiledArray hn K a W ⟨q.1 * n + i.1, by
            have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
            have : (q.1 + 1) * n = q.1 * n + n := by ring
            omega⟩ - W_K ⟨q.1 * n + i.1, by
            have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
            have : (q.1 + 1) * n = q.1 * n + n := by ring
            omega⟩|) = lineCostOne a w := by
        intro q
        rw [lineCostOne_eq_sum_abs]
        apply Finset.sum_congr rfl
        intro i _
        dsimp only [tiledArray, W_K]
        have hmod : (q.1 * n + i.1) % n = i.1 := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
        have hfin : (⟨(q.1 * n + i.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = i := Fin.ext hmod
        rw [hfin]
        congr 1
        ring
      simp_rw [hblk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcost_Y_ge : (K : ℝ) * lineCostOne a y ≤
        lineCostOne (tiledArray hn K a W) (tiledSol hn K a W) := by
      rw [lineCostOne_eq_sum_abs (tiledArray hn K a W) (tiledSol hn K a W), hsum_blocks]
      let mid : Finset (Fin (K + 2)) :=
        Finset.univ.filter (fun q : Fin (K + 2) ↦ 1 ≤ q.1 ∧ q.1 ≤ K)
      have hle_mid :
          (∑ q ∈ mid, ∑ i : Fin n, |tiledArray hn K a W ⟨q.1 * n + i.1, by
            have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
            have : (q.1 + 1) * n = q.1 * n + n := by ring
            omega⟩ - tiledSol hn K a W ⟨q.1 * n + i.1, by
            have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
            have : (q.1 + 1) * n = q.1 * n + n := by ring
            omega⟩|) ≤
          ∑ q : Fin (K + 2), ∑ i : Fin n, |tiledArray hn K a W ⟨q.1 * n + i.1, by
            have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
            have : (q.1 + 1) * n = q.1 * n + n := by ring
            omega⟩ - tiledSol hn K a W ⟨q.1 * n + i.1, by
            have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
            have : (q.1 + 1) * n = q.1 * n + n := by ring
            omega⟩| :=
        Finset.sum_le_univ_sum_of_nonneg fun q ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      have hmid_eq :
          (∑ q ∈ mid, ∑ i : Fin n, |tiledArray hn K a W ⟨q.1 * n + i.1, by
            have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
            have : (q.1 + 1) * n = q.1 * n + n := by ring
            omega⟩ - tiledSol hn K a W ⟨q.1 * n + i.1, by
            have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
            have : (q.1 + 1) * n = q.1 * n + n := by ring
            omega⟩|) = (K : ℝ) * lineCostOne a y := by
        have hblk : ∀ q ∈ mid,
            (∑ i : Fin n, |tiledArray hn K a W ⟨q.1 * n + i.1, by
              have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
              have : (q.1 + 1) * n = q.1 * n + n := by ring
              omega⟩ - tiledSol hn K a W ⟨q.1 * n + i.1, by
              have hq1 : (q.1 + 1) * n ≤ (K + 2) * n := Nat.mul_le_mul_right n q.2
              have : (q.1 + 1) * n = q.1 * n + n := by ring
              omega⟩|) = lineCostOne a y := by
          intro q hq
          have ⟨hq1, hqK⟩ := (Finset.mem_filter.mp hq).2
          rw [lineCostOne_eq_sum_abs]
          apply Finset.sum_congr rfl
          intro i _
          dsimp only [tiledArray, tiledSol, y]
          have hnot0 : ¬ q.1 * n + i.1 < n := by
            have h1 : 1 * n ≤ q.1 * n := Nat.mul_le_mul_right n hq1
            omega
          have hltK : q.1 * n + i.1 < (K + 1) * n := by
            have h1 : (q.1 + 1) * n ≤ (K + 1) * n := Nat.mul_le_mul_right n (by omega)
            have h2 : (q.1 + 1) * n = q.1 * n + n := by ring
            omega
          simp only [hnot0, hltK, ↓reduceDIte]
          have hmod : (q.1 * n + i.1) % n = i.1 := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
          have hdiv : (q.1 * n + i.1) / n = q.1 := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt i.2, zero_add]
          have hmod_lt : (q.1 * n + i.1) % n < n := Nat.mod_lt _ hn
          have hfin1 : (⟨(q.1 * n + i.1) % n, hmod_lt⟩ : Fin n) = i := Fin.ext hmod
          have hfin2 : (⟨n + (q.1 * n + i.1) % n, by omega⟩ : Fin (3 * n)) =
              ⟨n + i.1, by omega⟩ := Fin.ext (by dsimp only; rw [hmod])
          rw [hfin1, hfin2, hdiv]
          have hsub_cast : (((q.1 - 1 : ℕ) : ℝ)) = (q.1 : ℝ) - 1 := by
            rw [Nat.cast_sub hq1, Nat.cast_one]
          rw [hsub_cast]
          congr 1
          ring
        rw [Finset.sum_congr rfl hblk, Finset.sum_const, nsmul_eq_mul]
        congr 1
        have hcard : mid.card = K := by
          have hbij : mid.card = (Finset.univ : Finset (Fin K)).card := by
            refine Finset.card_bij (fun q hq ↦ ⟨q.1 - 1, by
              have := (Finset.mem_filter.mp hq).2; omega⟩) ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro a ha b hb hab
              have ha1 := (Finset.mem_filter.mp ha).2.1
              have hb1 := (Finset.mem_filter.mp hb).2.1
              have hval := congrArg (Fin.val (n := K)) hab
              dsimp only at hval
              exact Fin.ext (by omega)
            · intro k _
              exact ⟨⟨k.1 + 1, by omega⟩,
                Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩,
                Fin.ext (by dsimp only; omega)⟩
          rw [hbij, Finset.card_univ, Fintype.card_fin]
        exact_mod_cast hcard
      linarith
    linarith
  by_contra hgt
  push Not at hgt
  set δ := lineCostOne a y - lineCostOne a w
  have hδ : 0 < δ := by linarith
  obtain ⟨K, hKgt⟩ := exists_nat_gt (2 * lineCostOne a w / δ)
  have hK1 : 1 ≤ K + 1 := Nat.succ_pos K
  have hbound := hK_bound (K + 1) hK1
  have hK1gt : 2 * lineCostOne a w / δ < ((K + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  have hmul := (div_lt_iff₀ hδ).mp hK1gt
  push_cast at hbound hmul
  dsimp only [δ] at hmul
  linarith

end Papers.arxiv_2608_22219
