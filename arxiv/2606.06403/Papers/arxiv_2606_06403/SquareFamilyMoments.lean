module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchita Sharma, "Second-Jet Equivariant
   $\eta$ Separations on Lens Spaces", arXiv:2606.06403, https://arxiv.org/abs/2606.06403.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06403.CyclotomicTrace

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Square-Family Block Moments and Nonvanishing (`arXiv:2606.06403`, Section 5.6 & Appendix C)

This module formalizes the block-residue moment identities, closed-form evaluation of the cubic
trace contribution `D_3(ℓ)`, and nonvanishing of the trigonometric square-family coefficient
`C_ℓ = S_P(α₁) - S_P(α₂)` for every odd `ℓ ≥ 5` (`P = ℓ^2`):

* `Papers.arxiv_2606_06403.blockResidue1`, `Papers.arxiv_2606_06403.blockResidue2`,
  `Papers.arxiv_2606_06403.blockMoment`: the block residues `R₁(t, n)`, `R₂(t, n)` modulo
  `P = N^2` and the moments `M_k(N)`.
* `Papers.arxiv_2606_06403.block_moment_identities`: closed-form identities for `M₁(N)`,
  `M₂(N)`, and `M₃(N)` for every odd `N ≥ 5`.
* `Papers.arxiv_2606_06403.D3_closed_form`: closed-form evaluation of `D_3(ℓ)`.
* `Papers.arxiv_2606_06403.sqCoeffFormula`,
  `Papers.arxiv_2606_06403.Cell_closed_form_and_ne_zero`: closed-form evaluation and strict
  negativity `C_ℓ < 0` (`C_ℓ ≠ 0`) for every odd `ℓ ≥ 5`, together with the `ℓ = 5` check
  `sqCoeffFormula 5 = -6080`.

Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_06403

open Finset

/-! ### Block residues and moments -/

/-- First block residue `R₁(t, n) = [n - 1 + N (t - n - (N + 1) / 2)]_{N^2}`. -/
def blockResidue1 (N t n : ℕ) : ℕ :=
  (((n : ℤ) - 1 + (N : ℤ) * ((t : ℤ) - (n : ℤ) - ((N + 1) / 2 : ℕ))).emod (N ^ 2 : ℕ)).toNat

theorem blockResidue1_def (N t n : ℕ) :
    blockResidue1 N t n =
      (((n : ℤ) - 1 + (N : ℤ) * ((t : ℤ) - (n : ℤ) - ((N + 1) / 2 : ℕ))).emod
        (N ^ 2 : ℕ)).toNat := (rfl)

/-- Second block residue `R₂(t, n) = [n - 1 + N (t - 2n - 1)]_{N^2}`. -/
def blockResidue2 (N t n : ℕ) : ℕ :=
  (((n : ℤ) - 1 + (N : ℤ) * ((t : ℤ) - 2 * (n : ℤ) - 1)).emod (N ^ 2 : ℕ)).toNat

theorem blockResidue2_def (N t n : ℕ) :
    blockResidue2 N t n =
      (((n : ℤ) - 1 + (N : ℤ) * ((t : ℤ) - 2 * (n : ℤ) - 1)).emod (N ^ 2 : ℕ)).toNat := (rfl)

/-- Block moment `M_k(N) = ∑_{t,n=0}^{N-1} (Nt + n) (R₁(t, n)^k - R₂(t, n)^k)`. -/
def blockMoment (k N : ℕ) : ℚ :=
  ∑ t ∈ Finset.range N, ∑ n ∈ Finset.range N,
    ((N * t + n : ℕ) : ℚ) * ((blockResidue1 N t n : ℚ) ^ k - (blockResidue2 N t n : ℚ) ^ k)

theorem blockMoment_def (k N : ℕ) :
    blockMoment k N =
      ∑ t ∈ Finset.range N, ∑ n ∈ Finset.range N,
        ((N * t + n : ℕ) : ℚ) *
          ((blockResidue1 N t n : ℚ) ^ k - (blockResidue2 N t n : ℚ) ^ k) := (rfl)

/-! ### Power sums and residue reduction helpers -/

private def sumPow1 (K : ℕ) : ℚ := (K : ℚ) * ((K : ℚ) - 1) / 2
private def sumPow2 (K : ℕ) : ℚ := (K : ℚ) * ((K : ℚ) - 1) * (2 * (K : ℚ) - 1) / 6
private def sumPow3 (K : ℕ) : ℚ := (K : ℚ) ^ 2 * ((K : ℚ) - 1) ^ 2 / 4
private def sumPow4 (K : ℕ) : ℚ :=
  (K : ℚ) * ((K : ℚ) - 1) * (2 * (K : ℚ) - 1) * (3 * (K : ℚ) ^ 2 - 3 * (K : ℚ) - 1) / 30

private theorem sum_range_pow1 (K : ℕ) : ∑ n ∈ Finset.range K, (n : ℚ) = sumPow1 K := by
  induction K with | zero => simp [sumPow1] | succ K ih =>
    rw [sum_range_succ, ih, sumPow1, sumPow1, Nat.cast_succ]; ring

private theorem sum_range_pow2 (K : ℕ) : ∑ n ∈ Finset.range K, (n : ℚ) ^ 2 = sumPow2 K := by
  induction K with | zero => simp [sumPow2] | succ K ih =>
    rw [sum_range_succ, ih, sumPow2, sumPow2, Nat.cast_succ]; ring

private theorem sum_range_pow3 (K : ℕ) : ∑ n ∈ Finset.range K, (n : ℚ) ^ 3 = sumPow3 K := by
  induction K with | zero => simp [sumPow3] | succ K ih =>
    rw [sum_range_succ, ih, sumPow3, sumPow3, Nat.cast_succ]; ring

private theorem sum_range_pow4 (K : ℕ) : ∑ n ∈ Finset.range K, (n : ℚ) ^ 4 = sumPow4 K := by
  induction K with | zero => simp [sumPow4] | succ K ih =>
    rw [sum_range_succ, ih, sumPow4, sumPow4, Nat.cast_succ]; ring

private theorem sum_Ico_pow_sub {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℚ) :
    ∑ n ∈ Finset.Ico a b, f n = ∑ n ∈ Finset.range b, f n - ∑ n ∈ Finset.range a, f n := by
  have h := Finset.sum_Ico_consecutive f (Nat.zero_le a) hab
  rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico] at h; exact eq_sub_of_add_eq' h

private theorem sum_Ico_poly4 {a b : ℕ} (hab : a ≤ b) (c₀ c₁ c₂ c₃ c₄ : ℚ) :
    ∑ n ∈ Finset.Ico a b,
      (c₀ + c₁ * (n : ℚ) + c₂ * (n : ℚ) ^ 2 + c₃ * (n : ℚ) ^ 3 + c₄ * (n : ℚ) ^ 4) =
      c₀ * ((b : ℚ) - (a : ℚ)) + c₁ * (sumPow1 b - sumPow1 a) +
        c₂ * (sumPow2 b - sumPow2 a) + c₃ * (sumPow3 b - sumPow3 a) +
        c₄ * (sumPow4 b - sumPow4 a) := by
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Ico_pow_sub hab, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, sum_range_pow1, sum_range_pow2, sum_range_pow3,
    sum_range_pow4]
  ring

private theorem sum_range_split_odd {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℚ) :
    ∑ n ∈ Finset.range (2 * k + 1), f n =
      f 0 + ∑ n ∈ Finset.Ico 1 k, f n + ∑ n ∈ Finset.Ico k (2 * k + 1), f n := by
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < 2 * k + 1),
    ← Finset.sum_Ico_consecutive f (by omega : 1 ≤ k) (by omega : k ≤ 2 * k + 1), add_assoc]

private theorem emod_eq_of_dvd_sub_lt {M a b : ℤ} (h0 : 0 ≤ b) (hlt : b < M)
    (hd : M ∣ b - a) : a % M = b := by
  rw [Int.modEq_iff_dvd.mpr hd, Int.emod_eq_of_lt h0 hlt]

private theorem add_mul_lt_sq {N n y : ℕ} (hn : n < N) (hy : y < N) : n + N * y < N ^ 2 := by
  calc n + N * y < N + N * y := Nat.add_lt_add_right hn _
    _ = N * (y + 1) := by ring
    _ ≤ N * N := Nat.mul_le_mul_left N hy
    _ = N ^ 2 := (sq N).symm

private theorem mod_toNat_lt {P : ℕ} (hP : 0 < P) (x : ℤ) : (x % (P : ℤ)).toNat < P :=
  Int.ofNat_lt.mp (by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Nat.cast_ne_zero.mpr hP.ne'))]
    exact Int.emod_lt_of_pos _ (Nat.cast_pos.mpr hP))

private theorem residue_sq_eq_add_mul_mod {N n : ℕ} (hN : 0 < N) (hn : n < N) (Q : ℤ) :
    (((n : ℤ) - 1 + (N : ℤ) * Q).emod ((N ^ 2 : ℕ) : ℤ)).toNat =
      (((n : ℤ) - 1) % (N : ℤ)).toNat +
        N * ((Q - (if n = 0 then (1 : ℤ) else 0)) % (N : ℤ)).toNat := by
  let cn : ℕ := (((n : ℤ) - 1) % (N : ℤ)).toNat
  let eps : ℤ := if n = 0 then 1 else 0
  let q : ℕ := ((Q - eps) % (N : ℤ)).toNat
  have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hcn_Z : (cn : ℤ) = ((n : ℤ) - 1) % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ)
  have hq_Z : (q : ℤ) = (Q - eps) % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ)
  have hcn_rel : (n : ℤ) - 1 = (cn : ℤ) - (N : ℤ) * eps := by
    by_cases hn0 : n = 0
    · subst hn0
      have he1 : ((-1 : ℤ) % (N : ℤ)) = (N : ℤ) - 1 :=
        emod_eq_of_dvd_sub_lt (by omega) (by omega) ⟨1, by ring⟩
      have hcn_eq : (cn : ℤ) = (N : ℤ) - 1 := by rw [hcn_Z]; simpa using he1
      simp only [eps, ↓reduceIte]; rw [Nat.cast_zero]; linarith
    · have hcn_val : (cn : ℤ) = (n : ℤ) - 1 := by
        rw [hcn_Z, Int.emod_eq_of_lt (by omega) (by omega)]
      simp only [eps, hn0, ↓reduceIte]; linarith
  rcases Int.modEq_iff_dvd.mp (by rw [hq_Z, Int.emod_emod] :
      (Q - eps) % (N : ℤ) = (q : ℤ) % (N : ℤ)) with ⟨t, ht⟩
  have hdvd : ((N ^ 2 : ℕ) : ℤ) ∣ (((cn + N * q : ℕ) : ℤ) - ((n : ℤ) - 1 + (N : ℤ) * Q)) :=
    ⟨t, by push_cast; rw [hcn_rel, show (q : ℤ) = Q - eps + (N : ℤ) * t by linarith]; ring⟩
  have heq := emod_eq_of_dvd_sub_lt (by positivity)
    (by exact_mod_cast add_mul_lt_sq (mod_toNat_lt hN _) (mod_toNat_lt hN _)) hdvd
  change ((((n : ℤ) - 1 + (N : ℤ) * Q) % ((N ^ 2 : ℕ) : ℤ)).toNat) = cn + N * q
  rw [heq]; exact Nat.cast_injective (R := ℤ) (Int.toNat_of_nonneg (by positivity))

private def blockG (N a c : ℕ) : ℚ :=
  ∑ t ∈ Finset.range N, (t : ℚ) * ((((t : ℤ) - (c : ℤ)) % (N : ℤ)).toNat : ℚ) ^ a

private theorem blockG_eq_mod (N a c : ℕ) : blockG N a c = blockG N a (c % N) := by
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 3; simp only [Int.natCast_emod, Int.sub_emod, Int.emod_emod]

private theorem sum_range_mod_sub_bij {N : ℕ} (hN : 0 < N) (c : ℕ) (f : ℕ → ℕ → ℚ) :
    ∑ t ∈ Finset.range N, f t (((t : ℤ) - (c : ℤ)) % (N : ℤ)).toNat =
      ∑ q ∈ Finset.range N, f (((q : ℤ) + (c : ℤ)) % (N : ℤ)).toNat q := by
  have hNZ : (N : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hleft : ∀ t < N,
      ((((((t : ℤ) - (c : ℤ)) % (N : ℤ)).toNat : ℤ) + (c : ℤ)) % (N : ℤ)).toNat = t :=
    fun t ht ↦ Nat.cast_injective (R := ℤ) (by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ), Int.add_emod,
        Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ), Int.emod_emod, ← Int.add_emod,
        sub_add_cancel, Int.emod_eq_of_lt (by omega) (by omega)])
  refine Finset.sum_nbij' (fun t ↦ (((t : ℤ) - (c : ℤ)) % (N : ℤ)).toNat)
      (fun q ↦ (((q : ℤ) + (c : ℤ)) % (N : ℤ)).toNat)
      (fun _ _ ↦ Finset.mem_range.mpr (mod_toNat_lt hN _))
      (fun _ _ ↦ Finset.mem_range.mpr (mod_toNat_lt hN _))
      (fun t ht ↦ hleft t (Finset.mem_range.mp ht)) (fun q hq ↦ Nat.cast_injective (R := ℤ) (by
        rw [Finset.mem_range] at hq
        rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ), Int.sub_emod,
          Int.toNat_of_nonneg (Int.emod_nonneg _ hNZ), Int.emod_emod, ← Int.sub_emod,
          add_sub_cancel_right, Int.emod_eq_of_lt (by omega) (by omega)]))
      (fun t ht ↦ by rw [hleft t (Finset.mem_range.mp ht)])

private theorem sum_mod_sub_pow_const (N a c : ℕ) (hN : 0 < N) :
    ∑ t ∈ Finset.range N, ((((t : ℤ) - (c : ℤ)) % (N : ℤ)).toNat : ℚ) ^ a =
      ∑ q ∈ Finset.range N, (q : ℚ) ^ a :=
  sum_range_mod_sub_bij hN c (fun _ q ↦ (q : ℚ) ^ a)

private theorem blockG_eval {N a c : ℕ} (hN : 0 < N) (hc : c < N) :
    blockG N a c =
      (∑ q ∈ Finset.range N, (q : ℚ) ^ (a + 1)) +
        (c : ℚ) * (∑ q ∈ Finset.range N, (q : ℚ) ^ a) -
        (N : ℚ) * ((∑ q ∈ Finset.range N, (q : ℚ) ^ a) -
          ∑ q ∈ Finset.range (N - c), (q : ℚ) ^ a) := by
  rw [blockG, sum_range_mod_sub_bij hN c (fun t q ↦ (t : ℚ) * (q : ℚ) ^ a)]
  have hterm : ∀ q ∈ Finset.range N,
      ((((q : ℤ) + (c : ℤ)) % (N : ℤ)).toNat : ℚ) * (q : ℚ) ^ a =
        (q : ℚ) ^ (a + 1) + (c : ℚ) * (q : ℚ) ^ a -
          ((N : ℚ) * (q : ℚ) ^ a - if q < N - c then (N : ℚ) * (q : ℚ) ^ a else 0) := by
    intro q hq; rw [Finset.mem_range] at hq
    have hZ : (((q : ℤ) + (c : ℤ)) % (N : ℤ)).toNat =
        if q < N - c then q + c else q + c - N := by
      split_ifs with hlt
      · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · have hm : ((q : ℤ) + (c : ℤ)) % (N : ℤ) = (q : ℤ) + (c : ℤ) - (N : ℤ) :=
          emod_eq_of_dvd_sub_lt (by omega) (by omega) ⟨-1, by ring⟩
        rw [hm]; omega
    rw [hZ]; split_ifs
    · push_cast; rw [pow_succ']; ring
    · rw [Nat.cast_sub (by omega : N ≤ q + c)]; push_cast; rw [pow_succ']; ring
  have hsub : ∑ q ∈ Finset.range N, (if q < N - c then (N : ℚ) * (q : ℚ) ^ a else 0) =
      (N : ℚ) * ∑ q ∈ Finset.range (N - c), (q : ℚ) ^ a := by
    rw [← Finset.sum_subset (Finset.range_mono (by omega : N - c ≤ N)) (fun q _ hq ↦ by
      have hge : N - c ≤ q := by simpa [Finset.mem_range] using hq
      exact ite_eq_right_iff.mpr fun hlt ↦ False.elim (by omega)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun q hq ↦
      ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_range.mp hq) h)
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsub]; ring

private theorem blockG_one_sub {N c₁ c₂ : ℕ} (hN : 0 < N) (h1 : c₁ < N) (h2 : c₂ < N) :
    blockG N 1 c₁ - blockG N 1 c₂ =
      (N : ℚ) * ((c₁ : ℚ) * ((c₁ : ℚ) - (N : ℚ)) - (c₂ : ℚ) * ((c₂ : ℚ) - (N : ℚ))) / 2 := by
  rw [blockG_eval hN h1, blockG_eval hN h2]
  simp_rw [show (1 + 1 : ℕ) = 2 by decide, pow_one, sum_range_pow1, sum_range_pow2, sumPow1,
    sumPow2, Nat.cast_sub (le_of_lt h1), Nat.cast_sub (le_of_lt h2)]; ring

private theorem blockG_two_sub {N c₁ c₂ : ℕ} (hN : 0 < N) (h1 : c₁ < N) (h2 : c₂ < N) :
    blockG N 2 c₁ - blockG N 2 c₂ = ((c₁ : ℚ) - (c₂ : ℚ)) * sumPow2 N + (N : ℚ) *
      (((N : ℚ) - (c₁ : ℚ)) * ((N : ℚ) - (c₁ : ℚ) - 1) * (2 * ((N : ℚ) - (c₁ : ℚ)) - 1) / 6 -
       ((N : ℚ) - (c₂ : ℚ)) * ((N : ℚ) - (c₂ : ℚ) - 1) * (2 * ((N : ℚ) - (c₂ : ℚ)) - 1) / 6) := by
  rw [blockG_eval hN h1, blockG_eval hN h2]
  simp_rw [show (2 + 1 : ℕ) = 3 by decide, sum_range_pow2, sum_range_pow3, sumPow2,
    Nat.cast_sub (le_of_lt h1), Nat.cast_sub (le_of_lt h2)]; ring

private theorem blockG_three_sub {N c₁ c₂ : ℕ} (hN : 0 < N) (h1 : c₁ < N) (h2 : c₂ < N) :
    blockG N 3 c₁ - blockG N 3 c₂ = ((c₁ : ℚ) - (c₂ : ℚ)) * sumPow3 N + (N : ℚ) *
      (((N : ℚ) - (c₁ : ℚ)) ^ 2 * ((N : ℚ) - (c₁ : ℚ) - 1) ^ 2 / 4 -
       ((N : ℚ) - (c₂ : ℚ)) ^ 2 * ((N : ℚ) - (c₂ : ℚ) - 1) ^ 2 / 4) := by
  rw [blockG_eval hN h1, blockG_eval hN h2]
  simp_rw [show (3 + 1 : ℕ) = 4 by decide, sum_range_pow3, sum_range_pow4, sumPow3,
    Nat.cast_sub (le_of_lt h1), Nat.cast_sub (le_of_lt h2)]; ring

private theorem blockMoment_expand {N : ℕ} (hN : 0 < N) (k : ℕ) (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    let h := (N + 1) / 2
    blockMoment k N =
      (N : ℚ) * ∑ n ∈ Finset.range N,
        let cn : ℕ := (((n : ℤ) - 1) % (N : ℤ)).toNat
        let eps : ℕ := if n = 0 then 1 else 0
        let b1 : ℕ := n + h + eps
        let b2 : ℕ := 2 * n + 1 + eps
        if k = 1 then (N : ℚ) * (blockG N 1 b1 - blockG N 1 b2)
        else if k = 2 then 2 * (cn : ℚ) * (N : ℚ) * (blockG N 1 b1 - blockG N 1 b2) +
            (N : ℚ) ^ 2 * (blockG N 2 b1 - blockG N 2 b2)
        else 3 * (cn : ℚ) ^ 2 * (N : ℚ) * (blockG N 1 b1 - blockG N 1 b2) +
            3 * (cn : ℚ) * (N : ℚ) ^ 2 * (blockG N 2 b1 - blockG N 2 b2) +
            (N : ℚ) ^ 3 * (blockG N 3 b1 - blockG N 3 b2) := by
  dsimp only; rw [blockMoment_def, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  let cn : ℕ := (((n : ℤ) - 1) % (N : ℤ)).toNat
  let b1 : ℕ := n + (N + 1) / 2 + if n = 0 then 1 else 0
  let b2 : ℕ := 2 * n + 1 + if n = 0 then 1 else 0
  let u : ℕ → ℕ := fun t ↦ (((t : ℤ) - (b1 : ℤ)) % (N : ℤ)).toNat
  let v : ℕ → ℕ := fun t ↦ (((t : ℤ) - (b2 : ℤ)) % (N : ℤ)).toNat
  have hR : ∀ t : ℕ,
      blockResidue1 N t n = cn + N * u t ∧ blockResidue2 N t n = cn + N * v t := fun t ↦ by
    have h1 := residue_sq_eq_add_mul_mod hN (Finset.mem_range.mp hn)
      ((t : ℤ) - (n : ℤ) - ((N + 1) / 2 : ℕ))
    have h2 := residue_sq_eq_add_mul_mod hN (Finset.mem_range.mp hn) ((t : ℤ) - 2 * (n : ℤ) - 1)
    change blockResidue1 N t n = _ at h1; change blockResidue2 N t n = _ at h2
    refine ⟨h1.trans (congrArg (fun x : ℤ ↦ cn + N * (x % (N : ℤ)).toNat) ?_),
      h2.trans (congrArg (fun x : ℤ ↦ cn + N * (x % (N : ℤ)).toNat) ?_)⟩
    · by_cases hn0 : n = 0 <;> simp only [b1, hn0, ↓reduceIte] <;> push_cast <;> ring
    · by_cases hn0 : n = 0 <;> simp only [b2, hn0, ↓reduceIte] <;> push_cast <;> ring
  have hpow0 : ∀ a : ℕ, ∑ t ∈ Finset.range N, ((u t : ℚ) ^ a - (v t : ℚ) ^ a) = 0 := fun a ↦ by
    rw [Finset.sum_sub_distrib, sum_mod_sub_pow_const N a b1 hN,
      sum_mod_sub_pow_const N a b2 hN, sub_self]
  have hG : ∀ a : ℕ, ∑ t ∈ Finset.range N, (t : ℚ) * ((u t : ℚ) ^ a - (v t : ℚ) ^ a) =
      blockG N a b1 - blockG N a b2 := fun a ↦ by simp only [mul_sub, Finset.sum_sub_distrib]; rfl
  rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
  · simp only [↓reduceIte, pow_one]
    have hpt : ∀ t : ℕ, ((N * t + n : ℕ) : ℚ) *
          ((blockResidue1 N t n : ℚ) - (blockResidue2 N t n : ℚ)) =
        (N : ℚ) ^ 2 * ((t : ℚ) * ((u t : ℚ) ^ 1 - (v t : ℚ) ^ 1)) +
          (N : ℚ) * (n : ℚ) * ((u t : ℚ) ^ 1 - (v t : ℚ) ^ 1) := fun t ↦ by
      rcases hR t with ⟨h1, h2⟩; rw [h1, h2]; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hG, hpow0, mul_zero, add_zero]; ring
  · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
    have hpt : ∀ t : ℕ, ((N * t + n : ℕ) : ℚ) *
          ((blockResidue1 N t n : ℚ) ^ 2 - (blockResidue2 N t n : ℚ) ^ 2) =
        (2 * (cn : ℚ) * (N : ℚ) ^ 2) * ((t : ℚ) * ((u t : ℚ) ^ 1 - (v t : ℚ) ^ 1)) +
          (N : ℚ) ^ 3 * ((t : ℚ) * ((u t : ℚ) ^ 2 - (v t : ℚ) ^ 2)) +
          (2 * (cn : ℚ) * (N : ℚ) * (n : ℚ)) * ((u t : ℚ) ^ 1 - (v t : ℚ) ^ 1) +
          ((N : ℚ) ^ 2 * (n : ℚ)) * ((u t : ℚ) ^ 2 - (v t : ℚ) ^ 2) := fun t ↦ by
      rcases hR t with ⟨h1, h2⟩; rw [h1, h2]; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hG, hpow0, mul_zero, add_zero]; ring
  · simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte]
    have hpt : ∀ t : ℕ, ((N * t + n : ℕ) : ℚ) *
          ((blockResidue1 N t n : ℚ) ^ 3 - (blockResidue2 N t n : ℚ) ^ 3) =
        (3 * (cn : ℚ) ^ 2 * (N : ℚ) ^ 2) * ((t : ℚ) * ((u t : ℚ) ^ 1 - (v t : ℚ) ^ 1)) +
          (3 * (cn : ℚ) * (N : ℚ) ^ 3) * ((t : ℚ) * ((u t : ℚ) ^ 2 - (v t : ℚ) ^ 2)) +
          (N : ℚ) ^ 4 * ((t : ℚ) * ((u t : ℚ) ^ 3 - (v t : ℚ) ^ 3)) +
          (3 * (cn : ℚ) ^ 2 * (N : ℚ) * (n : ℚ)) * ((u t : ℚ) ^ 1 - (v t : ℚ) ^ 1) +
          (3 * (cn : ℚ) * (N : ℚ) ^ 2 * (n : ℚ)) * ((u t : ℚ) ^ 2 - (v t : ℚ) ^ 2) +
          ((N : ℚ) ^ 3 * (n : ℚ)) * ((u t : ℚ) ^ 3 - (v t : ℚ) ^ 3) := fun t ↦ by
      rcases hR t with ⟨h1, h2⟩; rw [h1, h2]; push_cast; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hG, hpow0, mul_zero, add_zero]; ring

private theorem sum_odd_poly4 {k : ℕ} (hk : 2 ≤ k) (f : ℕ → ℚ) (v₀ : ℚ)
    (c₀ c₁ c₂ c₃ c₄ d₀ d₁ d₂ d₃ d₄ : ℚ) (h0 : f 0 = v₀)
    (hlo : ∀ n ∈ Finset.Ico 1 k,
      f n = c₀ + c₁ * (n : ℚ) + c₂ * (n : ℚ) ^ 2 + c₃ * (n : ℚ) ^ 3 + c₄ * (n : ℚ) ^ 4)
    (hhi : ∀ n ∈ Finset.Ico k (2 * k + 1),
      f n = d₀ + d₁ * (n : ℚ) + d₂ * (n : ℚ) ^ 2 + d₃ * (n : ℚ) ^ 3 + d₄ * (n : ℚ) ^ 4) :
    ∑ n ∈ Finset.range (2 * k + 1), f n = v₀ +
      (c₀ * ((k : ℚ) - 1) + c₁ * (sumPow1 k - sumPow1 1) + c₂ * (sumPow2 k - sumPow2 1) +
        c₃ * (sumPow3 k - sumPow3 1) + c₄ * (sumPow4 k - sumPow4 1)) +
      (d₀ * ((2 * (k : ℚ) + 1) - (k : ℚ)) + d₁ * (sumPow1 (2 * k + 1) - sumPow1 k) +
        d₂ * (sumPow2 (2 * k + 1) - sumPow2 k) + d₃ * (sumPow3 (2 * k + 1) - sumPow3 k) +
        d₄ * (sumPow4 (2 * k + 1) - sumPow4 k)) := by
  rw [sum_range_split_odd hk, h0, Finset.sum_congr rfl hlo, Finset.sum_congr rfl hhi,
    sum_Ico_poly4 (by omega : 1 ≤ k), sum_Ico_poly4 (by omega : k ≤ 2 * k + 1)]
  push_cast; ring

private def oddCn (k n : ℕ) : ℕ := (((n : ℤ) - 1) % ((2 * k + 1 : ℕ) : ℤ)).toNat
private def oddB1 (k n : ℕ) : ℕ := n + (k + 1) + if n = 0 then 1 else 0
private def oddB2 (n : ℕ) : ℕ := 2 * n + 1 + if n = 0 then 1 else 0
private def oddGDiff (k a n : ℕ) : ℚ :=
  blockG (2 * k + 1) a (oddB1 k n) - blockG (2 * k + 1) a (oddB2 n)

private theorem oddGDiff_eq_mod (k a n : ℕ) :
    oddGDiff k a n = blockG (2 * k + 1) a (oddB1 k n % (2 * k + 1)) -
      blockG (2 * k + 1) a (oddB2 n % (2 * k + 1)) := by
  rw [oddGDiff, blockG_eq_mod _ _ (oddB1 k n), blockG_eq_mod _ _ (oddB2 n)]

private theorem oddCn_pos {k n : ℕ} (hn1 : 1 ≤ n) (hn : n < 2 * k + 1) : oddCn k n = n - 1 := by
  have hcn : (((n : ℤ) - 1) % ((2 * k + 1 : ℕ) : ℤ)) = (n : ℤ) - 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  simp only [oddCn, hcn]; omega

private theorem odd_block_params {k n : ℕ} (hk : 2 ≤ k) (hn : n < 2 * k + 1) :
    (n = 0 → oddCn k n = 2 * k ∧ oddB1 k n % (2 * k + 1) = k + 2 ∧
      oddB2 n % (2 * k + 1) = 2) ∧
    (1 ≤ n → n < k → oddCn k n = n - 1 ∧ oddB1 k n % (2 * k + 1) = n + k + 1 ∧
      oddB2 n % (2 * k + 1) = 2 * n + 1) ∧
    (k ≤ n → oddCn k n = n - 1 ∧ oddB1 k n % (2 * k + 1) = n - k ∧
      oddB2 n % (2 * k + 1) = 2 * n - 2 * k) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    have hcn : ((-1 : ℤ) % ((2 * k + 1 : ℕ) : ℤ)) = (2 * k : ℤ) :=
      emod_eq_of_dvd_sub_lt (by omega) (by omega) ⟨1, by push_cast; ring⟩
    refine ⟨by simp only [oddCn, Nat.cast_zero, zero_sub, hcn]; omega, ?_, ?_⟩
    · simp only [oddB1, ↓reduceIte, zero_add]; rw [Nat.mod_eq_of_lt (by omega)]
    · simp only [oddB2, ↓reduceIte, mul_zero, zero_add]; rw [Nat.mod_eq_of_lt (by omega)]
  · intro hn1 hnk
    refine ⟨oddCn_pos hn1 hn, ?_, ?_⟩
    · simp only [oddB1, show n ≠ 0 by omega, ↓reduceIte, add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [oddB2, show n ≠ 0 by omega, ↓reduceIte, add_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
  · intro hkn
    refine ⟨oddCn_pos (by omega) hn, ?_, ?_⟩
    · simp only [oddB1, show n ≠ 0 by omega, ↓reduceIte, add_zero]
      rw [show n + (k + 1) = (n - k) + (2 * k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · simp only [oddB2, show n ≠ 0 by omega, ↓reduceIte, add_zero]
      rw [show 2 * n + 1 = (2 * n - 2 * k) + (2 * k + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]

/-- **Lemma (`lem:block-moment-identities`).** For every odd integer `N ≥ 5`, the first three
block moments `M₁(N)`, `M₂(N)`, and `M₃(N)` satisfy the closed-form polynomial identities. -/
theorem block_moment_identities {N : ℕ} (hN_odd : Odd N) (hN : 5 ≤ N) :
    blockMoment 1 N = (N : ℚ) ^ 3 * ((N : ℚ) - 1) / 2 ∧
      blockMoment 2 N = (N : ℚ) ^ 3 * ((N : ℚ) - 1) * ((N : ℚ) ^ 2 - 2) / 2 ∧
      blockMoment 3 N = -((N : ℚ) ^ 3 * ((N : ℚ) - 1) *
        (11 * (N : ℚ) ^ 5 - 460 * (N : ℚ) ^ 4 + 70 * (N : ℚ) ^ 3 +
          1420 * (N : ℚ) ^ 2 - 81 * (N : ℚ) - 1440)) / 960 := by
  rcases hN_odd with ⟨k, rfl⟩
  have hk : 2 ≤ k := by omega
  have hN0 : 0 < 2 * k + 1 := by omega
  have hh : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  let P : ℚ := 2 * (k : ℚ) + 1
  let P3 : ℚ := P ^ 3
  have hN_cast : ((2 * k + 1 : ℕ) : ℚ) = P := by dsimp [P]; push_cast; ring
  have hM1 : blockMoment 1 (2 * k + 1) = P ^ 3 * (P - 1) / 2 := by
    have hsum : ∑ n ∈ Finset.range (2 * k + 1), P ^ 2 * oddGDiff k 1 n = P ^ 3 * (P - 1) / 2 := by
      have h0 : P ^ 2 * oddGDiff k 1 0 = -((k : ℚ) * ((k : ℚ) - 3) * P3 / 2) := by
        have hp := (odd_block_params hk hN0).1 rfl
        rw [oddGDiff_eq_mod, hp.2.1, hp.2.2, blockG_one_sub hN0 (by omega) (by omega)]
        dsimp [P3, P]; push_cast; ring
      have hlo : ∀ n ∈ Finset.Ico 1 k, P ^ 2 * oddGDiff k 1 n =
          P3 * (-(k : ℚ) * ((k : ℚ) - 1) / 2) + P3 * ((4 * (k : ℚ) - 1) / 2) * (n : ℚ) +
            P3 * (-3 / 2) * (n : ℚ) ^ 2 + 0 * (n : ℚ) ^ 3 + 0 * (n : ℚ) ^ 4 := by
        intro n hn; rcases Finset.mem_Ico.mp hn with ⟨hn1, hnk⟩
        have hp := (odd_block_params hk (by omega : n < 2 * k + 1)).2.1 hn1 hnk
        rw [oddGDiff_eq_mod, hp.2.1, hp.2.2, blockG_one_sub hN0 (by omega) (by omega)]
        dsimp [P3, P]; push_cast; ring
      have hhi : ∀ n ∈ Finset.Ico k (2 * k + 1), P ^ 2 * oddGDiff k 1 n =
          P3 * (-(k : ℚ) * (5 * (k : ℚ) + 1) / 2) + P3 * ((8 * (k : ℚ) + 1) / 2) * (n : ℚ) +
            P3 * (-3 / 2) * (n : ℚ) ^ 2 + 0 * (n : ℚ) ^ 3 + 0 * (n : ℚ) ^ 4 := by
        intro n hn; rcases Finset.mem_Ico.mp hn with ⟨hkn, hnN⟩
        have hp := (odd_block_params hk hnN).2.2 hkn
        rw [oddGDiff_eq_mod, hp.2.1, hp.2.2, blockG_one_sub hN0 (by omega) (by omega),
          Nat.cast_sub hkn, Nat.cast_sub (by omega : 2 * k ≤ 2 * n)]
        dsimp [P3, P]; push_cast; ring
      rw [sum_odd_poly4 hk _ _ _ _ _ _ _ _ _ _ _ _ h0 hlo hhi]
      dsimp [sumPow1, sumPow2, sumPow3, sumPow4, P3, P]; push_cast; ring
    rw [blockMoment_expand hN0 1 (by decide) (by decide), Finset.mul_sum, ← hsum]
    simp only [↓reduceIte, hh, hN_cast]
    refine Finset.sum_congr rfl fun n _ ↦ by dsimp [oddGDiff, oddB1, oddB2]; ring
  have hM2 : blockMoment 2 (2 * k + 1) = P ^ 3 * (P - 1) * (P ^ 2 - 2) / 2 := by
    have hsum : ∑ n ∈ Finset.range (2 * k + 1),
        (2 * (oddCn k n : ℚ) * P ^ 2 * oddGDiff k 1 n + P ^ 3 * oddGDiff k 2 n) =
        P ^ 3 * (P - 1) * (P ^ 2 - 2) / 2 := by
      have h0 : 2 * (oddCn k 0 : ℚ) * P ^ 2 * oddGDiff k 1 0 + P ^ 3 * oddGDiff k 2 0 =
          -((k : ℚ) * ((k : ℚ) + 1) * P3 * (12 * (k : ℚ) ^ 2 - 52 * (k : ℚ) + 13) / 6) := by
        have hp := (odd_block_params hk hN0).1 rfl
        rw [hp.1, oddGDiff_eq_mod, oddGDiff_eq_mod, hp.2.1, hp.2.2,
          blockG_one_sub hN0 (by omega) (by omega), blockG_two_sub hN0 (by omega) (by omega)]
        dsimp [sumPow2, P3, P]; push_cast; ring
      have hlo : ∀ n ∈ Finset.Ico 1 k,
          2 * (oddCn k n : ℚ) * P ^ 2 * oddGDiff k 1 n + P ^ 3 * oddGDiff k 2 n =
          P3 * (-(k : ℚ) * (12 * (k : ℚ) ^ 3 - 16 * (k : ℚ) ^ 2 - 15 * (k : ℚ) + 7) / 6) +
            P3 * ((68 * (k : ℚ) ^ 3 - 12 * (k : ℚ) ^ 2 - 36 * (k : ℚ) + 7) / 6) * (n : ℚ) +
            P3 * (-7 * (2 * (k : ℚ) - 1) * P / 2) * (n : ℚ) ^ 2 +
            P3 * (2 * (7 * (k : ℚ) - 1) / 3) * (n : ℚ) ^ 3 + 0 * (n : ℚ) ^ 4 := by
        intro n hn; rcases Finset.mem_Ico.mp hn with ⟨hn1, hnk⟩
        have hp := (odd_block_params hk (by omega : n < 2 * k + 1)).2.1 hn1 hnk
        rw [hp.1, oddGDiff_eq_mod, oddGDiff_eq_mod, hp.2.1, hp.2.2,
          blockG_one_sub hN0 (by omega) (by omega), blockG_two_sub hN0 (by omega) (by omega),
          Nat.cast_sub hn1]; dsimp [sumPow2, P3, P]; push_cast; ring
      have hhi : ∀ n ∈ Finset.Ico k (2 * k + 1),
          2 * (oddCn k n : ℚ) * P ^ 2 * oddGDiff k 1 n + P ^ 3 * oddGDiff k 2 n =
          P3 * (-(k : ℚ) * (132 * (k : ℚ) ^ 3 + 104 * (k : ℚ) ^ 2 - 9 * (k : ℚ) - 5) / 6) +
            P3 * ((260 * (k : ℚ) ^ 3 + 156 * (k : ℚ) ^ 2 - 24 * (k : ℚ) - 5) / 6) * (n : ℚ) +
            P3 * (-P * (26 * (k : ℚ) - 5) / 2) * (n : ℚ) ^ 2 +
            P3 * (2 * (7 * (k : ℚ) - 1) / 3) * (n : ℚ) ^ 3 + 0 * (n : ℚ) ^ 4 := by
        intro n hn; rcases Finset.mem_Ico.mp hn with ⟨hkn, hnN⟩
        have hp := (odd_block_params hk hnN).2.2 hkn
        rw [hp.1, oddGDiff_eq_mod, oddGDiff_eq_mod, hp.2.1, hp.2.2,
          blockG_one_sub hN0 (by omega) (by omega), blockG_two_sub hN0 (by omega) (by omega),
          Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hkn,
          Nat.cast_sub (by omega : 2 * k ≤ 2 * n)]; dsimp [sumPow2, P3, P]; push_cast; ring
      rw [sum_odd_poly4 hk _ _ _ _ _ _ _ _ _ _ _ _ h0 hlo hhi]
      dsimp [sumPow1, sumPow2, sumPow3, sumPow4, P3, P]; push_cast; ring
    rw [blockMoment_expand hN0 2 (by decide) (by decide), Finset.mul_sum, ← hsum]
    simp only [OfNat.ofNat_ne_one, ↓reduceIte, hh, hN_cast]
    refine Finset.sum_congr rfl fun n _ ↦ by dsimp [oddCn, oddGDiff, oddB1, oddB2]; ring
  have hM3 : blockMoment 3 (2 * k + 1) = -((P ^ 3 * (P - 1) *
      (11 * P ^ 5 - 460 * P ^ 4 + 70 * P ^ 3 + 1420 * P ^ 2 - 81 * P - 1440)) / 960) := by
    have hsum : ∑ n ∈ Finset.range (2 * k + 1),
        (3 * (oddCn k n : ℚ) ^ 2 * P ^ 2 * oddGDiff k 1 n +
          3 * (oddCn k n : ℚ) * P ^ 3 * oddGDiff k 2 n + P ^ 4 * oddGDiff k 3 n) =
        -((P ^ 3 * (P - 1) *
          (11 * P ^ 5 - 460 * P ^ 4 + 70 * P ^ 3 + 1420 * P ^ 2 - 81 * P - 1440)) / 960) := by
      have h0 : 3 * (oddCn k 0 : ℚ) ^ 2 * P ^ 2 * oddGDiff k 1 0 +
          3 * (oddCn k 0 : ℚ) * P ^ 3 * oddGDiff k 2 0 + P ^ 4 * oddGDiff k 3 0 =
          -((k : ℚ) * P3 * (28 * (k : ℚ) ^ 5 - 108 * (k : ℚ) ^ 4 - 205 * (k : ℚ) ^ 3 -
            22 * (k : ℚ) ^ 2 + 43 * (k : ℚ) - 12) / 4) := by
        have hp := (odd_block_params hk hN0).1 rfl
        rw [hp.1, oddGDiff_eq_mod, oddGDiff_eq_mod, oddGDiff_eq_mod, hp.2.1, hp.2.2,
          blockG_one_sub hN0 (by omega) (by omega), blockG_two_sub hN0 (by omega) (by omega),
          blockG_three_sub hN0 (by omega) (by omega)]; dsimp [sumPow2, sumPow3, P3, P]
        push_cast; ring
      have hlo : ∀ n ∈ Finset.Ico 1 k,
          3 * (oddCn k n : ℚ) ^ 2 * P ^ 2 * oddGDiff k 1 n +
            3 * (oddCn k n : ℚ) * P ^ 3 * oddGDiff k 2 n + P ^ 4 * oddGDiff k 3 n =
          P3 * (-(k : ℚ) * (28 * (k : ℚ) ^ 5 - 44 * (k : ℚ) ^ 4 - 77 * (k : ℚ) ^ 3 +
              26 * (k : ℚ) ^ 2 + 27 * (k : ℚ) - 8) / 4) +
            P3 * (52 * (k : ℚ) ^ 5 - 53 * (k : ℚ) ^ 3 + 5 * (k : ℚ) ^ 2 + 13 * (k : ℚ) - 2) *
              (n : ℚ) +
            P3 * (-(360 * (k : ℚ) ^ 4 + 56 * (k : ℚ) ^ 3 - 216 * (k : ℚ) ^ 2 + 25) / 4) *
              (n : ℚ) ^ 2 +
            P3 * ((120 * (k : ℚ) ^ 3 + 8 * (k : ℚ) ^ 2 - 38 * (k : ℚ) + 3) / 2) * (n : ℚ) ^ 3 +
            P3 * (-(60 * (k : ℚ) ^ 2 + 4 * (k : ℚ) + 5) / 4) * (n : ℚ) ^ 4 := by
        intro n hn; rcases Finset.mem_Ico.mp hn with ⟨hn1, hnk⟩
        have hp := (odd_block_params hk (by omega : n < 2 * k + 1)).2.1 hn1 hnk
        rw [hp.1, oddGDiff_eq_mod, oddGDiff_eq_mod, oddGDiff_eq_mod, hp.2.1, hp.2.2,
          blockG_one_sub hN0 (by omega) (by omega), blockG_two_sub hN0 (by omega) (by omega),
          blockG_three_sub hN0 (by omega) (by omega), Nat.cast_sub hn1]
        dsimp [sumPow2, sumPow3, P3, P]; push_cast; ring
      have hhi : ∀ n ∈ Finset.Ico k (2 * k + 1),
          3 * (oddCn k n : ℚ) ^ 2 * P ^ 2 * oddGDiff k 1 n +
            3 * (oddCn k n : ℚ) * P ^ 3 * oddGDiff k 2 n + P ^ 4 * oddGDiff k 3 n =
          P3 * (-(k : ℚ) * (668 * (k : ℚ) ^ 5 + 948 * (k : ℚ) ^ 4 + 211 * (k : ℚ) ^ 3 -
              110 * (k : ℚ) ^ 2 - 5 * (k : ℚ) + 4) / 4) +
            P3 * (396 * (k : ℚ) ^ 5 + 464 * (k : ℚ) ^ 4 + 61 * (k : ℚ) ^ 3 -
              45 * (k : ℚ) ^ 2 + 2 * (k : ℚ) + 1) * (n : ℚ) +
            P3 * (-(1320 * (k : ℚ) ^ 4 + 1112 * (k : ℚ) ^ 3 - 60 * (k : ℚ) + 13) / 4) *
              (n : ℚ) ^ 2 +
            P3 * ((232 * (k : ℚ) ^ 3 + 104 * (k : ℚ) ^ 2 - 14 * (k : ℚ) + 5) / 2) * (n : ℚ) ^ 3 +
            P3 * (-(60 * (k : ℚ) ^ 2 + 4 * (k : ℚ) + 5) / 4) * (n : ℚ) ^ 4 := by
        intro n hn; rcases Finset.mem_Ico.mp hn with ⟨hkn, hnN⟩
        have hp := (odd_block_params hk hnN).2.2 hkn
        rw [hp.1, oddGDiff_eq_mod, oddGDiff_eq_mod, oddGDiff_eq_mod, hp.2.1, hp.2.2,
          blockG_one_sub hN0 (by omega) (by omega), blockG_two_sub hN0 (by omega) (by omega),
          blockG_three_sub hN0 (by omega) (by omega), Nat.cast_sub (by omega : 1 ≤ n),
          Nat.cast_sub hkn, Nat.cast_sub (by omega : 2 * k ≤ 2 * n)]
        dsimp [sumPow2, sumPow3, P3, P]; push_cast; ring
      rw [sum_odd_poly4 hk _ _ _ _ _ _ _ _ _ _ _ _ h0 hlo hhi]
      dsimp [sumPow1, sumPow2, sumPow3, sumPow4, P3, P]; push_cast; ring
    rw [blockMoment_expand hN0 3 (by decide) (by decide), Finset.mul_sum, ← hsum]
    simp only [OfNat.ofNat_ne_one, Nat.reduceEqDiff, ↓reduceIte, hh, hN_cast]
    refine Finset.sum_congr rfl fun n _ ↦ by dsimp [oddCn, oddGDiff, oddB1, oddB2]; ring
  rw [hM1, hM2, hM3, hN_cast]; refine ⟨rfl, rfl, by ring⟩

/-! ### Closed-form evaluation of `D_3(ℓ)` and nonvanishing of `C_ℓ` -/

private theorem alpha1_residue_eq_blockResidue1 {N : ℕ} (hN_odd : Odd N) (hN : 1 ≤ N)
    (t n : ℕ) :
    ((-(halfAddThree (sqAlpha1 N) : ℤ) -
        (sqAlpha1 N : ℤ) * ((N * t + n : ℕ) : ℤ)).emod (N ^ 2 : ℕ)).toNat =
      blockResidue1 N t n := by
  have ha1Z : (sqAlpha1 N : ℤ) = (N : ℤ) ^ 2 + (N : ℤ) - 1 := by
    rw [sqAlpha1_def, Nat.cast_sub (Nat.le_add_left_of_le hN)]; push_cast; ring
  have hf1 : halfAddThree (sqAlpha1 N) = N * ((N + 1) / 2) + 1 := by
    rcases hN_odd with ⟨k, rfl⟩; rw [halfAddThree_def, sqAlpha1_def]
    have h1 : (2 * k + 1) ^ 2 + (2 * k + 1) - 1 + 3 = 2 * ((2 * k + 1) * (k + 1) + 1) := by
      zify [show 1 ≤ (2 * k + 1) ^ 2 + (2 * k + 1) by omega]; ring
    rw [h1, Nat.mul_div_right _ (by decide), show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  have hmod : (-(halfAddThree (sqAlpha1 N) : ℤ) - (sqAlpha1 N : ℤ) * ((N * t + n : ℕ) : ℤ)) %
        ((N ^ 2 : ℕ) : ℤ) =
      ((n : ℤ) - 1 + (N : ℤ) * ((t : ℤ) - (n : ℤ) - ((N + 1) / 2 : ℕ))) % ((N ^ 2 : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mpr ⟨(N : ℤ) * (t : ℤ) + (t : ℤ) + (n : ℤ),
      by rw [hf1, ha1Z]; push_cast; ring⟩
  rw [blockResidue1_def]; exact congrArg Int.toNat hmod

private theorem alpha2_residue_eq_blockResidue2 {N : ℕ} (hN : 1 ≤ N) (t n : ℕ) :
    ((-(halfAddThree (sqAlpha2 N) : ℤ) -
        (sqAlpha2 N : ℤ) * ((N * t + n : ℕ) : ℤ)).emod (N ^ 2 : ℕ)).toNat =
      blockResidue2 N t n := by
  have ha2Z : (sqAlpha2 N : ℤ) = 2 * (N : ℤ) - 1 := by
    rw [sqAlpha2_def, Nat.cast_sub (by omega)]; push_cast; ring
  have hf2 : halfAddThree (sqAlpha2 N) = N + 1 := by rw [halfAddThree_def, sqAlpha2_def]; omega
  have hmod : (-(halfAddThree (sqAlpha2 N) : ℤ) - (sqAlpha2 N : ℤ) * ((N * t + n : ℕ) : ℤ)) %
        ((N ^ 2 : ℕ) : ℤ) =
      ((n : ℤ) - 1 + (N : ℤ) * ((t : ℤ) - 2 * (n : ℤ) - 1)) % ((N ^ 2 : ℕ) : ℤ) :=
    Int.modEq_iff_dvd.mpr ⟨2 * (t : ℤ), by rw [hf2, ha2Z]; push_cast; ring⟩
  rw [blockResidue2_def]; exact congrArg Int.toNat hmod

private theorem emod_toNat_lt {P : ℕ} (hP : 0 < P) (x : ℤ) : (x.emod P).toNat < P := by
  change (x % (P : ℤ)).toNat < P; exact mod_toNat_lt hP x

private theorem sum_range_sq_double (N : ℕ) (f : ℕ → ℚ) :
    ∑ r ∈ Finset.range (N ^ 2), f r =
      ∑ t ∈ Finset.range N, ∑ n ∈ Finset.range N, f (N * t + n) := by
  by_cases hN0 : N = 0
  · subst hN0; simp
  · have hN : 0 < N := Nat.pos_of_ne_zero hN0
    rw [← Finset.sum_product']
    refine Finset.sum_nbij' (fun r ↦ (r / N, r % N)) (fun p ↦ N * p.1 + p.2)
      (fun r hr ↦ Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.div_lt_of_lt_mul
        (by rw [← sq]; exact Finset.mem_range.mp hr)), Finset.mem_range.mpr (Nat.mod_lt r hN)⟩)
      (fun p hp ↦ Finset.mem_range.mpr (by
        rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
        rw [Finset.mem_range] at h1 h2; nlinarith))
      (fun r _ ↦ Nat.div_add_mod r N)
      (fun p hp ↦ by
        have hp2 := Finset.mem_range.mp (Finset.mem_product.mp hp).2
        ext <;> dsimp
        · rw [Nat.mul_add_div hN, Nat.div_eq_of_lt hp2, add_zero]
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hp2])
      (fun r _ ↦ by rw [Nat.div_add_mod])

/-- **Theorem (`thm:D3-closed-form`).** For every odd integer `ℓ ≥ 5`,
`D_3(ℓ) = - (ℓ^2 (ℓ - 1)^2 (ℓ + 1) (11 ℓ^2 + 20 ℓ + 81)) / 5760`. -/
theorem D3_closed_form {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    D3Trace l =
      -(((l : ℚ) ^ 2 * ((l : ℚ) - 1) ^ 2 * ((l : ℚ) + 1) *
        (11 * (l : ℚ) ^ 2 + 20 * (l : ℚ) + 81)) / 5760) := by
  have hl0 : 0 < l := by omega
  have hP0 : 0 < l ^ 2 := by nlinarith
  let F : ℕ → ℚ := fun r ↦ (r : ℚ) *
    ((cubicConv (l ^ 2) ((-(halfAddThree (sqAlpha1 l) : ℤ) -
        (sqAlpha1 l : ℤ) * (r : ℤ)).emod ((l ^ 2 : ℕ) : ℤ)).toNat : ℚ) -
     (cubicConv (l ^ 2) ((-(halfAddThree (sqAlpha2 l) : ℤ) -
        (sqAlpha2 l : ℤ) * (r : ℤ)).emod ((l ^ 2 : ℕ) : ℤ)).toNat : ℚ))
  have hIco : ∑ r ∈ Finset.Ico 1 (l ^ 2), F r = ∑ r ∈ Finset.range (l ^ 2), F r := by
    rw [← zero_add (∑ r ∈ Finset.Ico 1 (l ^ 2), F r), ← show F 0 = 0 by simp [F],
      ← Finset.sum_eq_sum_Ico_succ_bot hP0, ← Finset.range_eq_Ico]
  rw [D3_trace_to_convolution hl]
  change ((l ^ 2 : ℕ) : ℚ)⁻¹ ^ 3 * ∑ r ∈ Finset.Ico 1 (l ^ 2), F r = _
  rw [hIco, sum_range_sq_double]
  let P : ℚ := (l : ℚ) ^ 2
  have hP_cast : ((l ^ 2 : ℕ) : ℚ) = P := by push_cast; rfl
  have hpt : ∀ t n : ℕ, F (l * t + n) = P ^ 2 *
      ((1 / 6 : ℚ) * (((l * t + n : ℕ) : ℚ) *
          ((blockResidue1 l t n : ℚ) ^ 3 - (blockResidue2 l t n : ℚ) ^ 3)) -
       ((P - 3) / 4) * (((l * t + n : ℕ) : ℚ) *
          ((blockResidue1 l t n : ℚ) ^ 2 - (blockResidue2 l t n : ℚ) ^ 2)) +
       ((P ^ 2 - 9 * P + 12) / 12) * (((l * t + n : ℕ) : ℚ) *
          ((blockResidue1 l t n : ℚ) ^ 1 - (blockResidue2 l t n : ℚ) ^ 1))) := fun t n ↦ by
    dsimp only [F]
    rw [alpha1_residue_eq_blockResidue1 hl_odd (by omega),
      alpha2_residue_eq_blockResidue2 (by omega),
      HP_polynomial_form (by nlinarith) (by rw [blockResidue1_def]; exact emod_toNat_lt hP0 _),
      HP_polynomial_form (by nlinarith) (by rw [blockResidue2_def]; exact emod_toNat_lt hP0 _),
      hP_cast]; ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← blockMoment_def]
  rcases block_moment_identities hl_odd hl with ⟨hM1, hM2, hM3⟩
  rw [hM1, hM2, hM3, hP_cast]; dsimp [P]; field_simp [Nat.cast_ne_zero.mpr hl0.ne']; ring

/-- Closed-form expression for the square-family coefficient
`C_ℓ = - (ℓ^2 (ℓ - 1)^2 (ℓ + 1) (11 ℓ^2 + 20 ℓ + 81)) / 180`. -/
def sqCoeffFormula (l : ℕ) : ℚ :=
  -(((l : ℚ) ^ 2 * ((l : ℚ) - 1) ^ 2 * ((l : ℚ) + 1) *
    (11 * (l : ℚ) ^ 2 + 20 * (l : ℚ) + 81)) / 180)

theorem sqCoeffFormula_def (l : ℕ) :
    sqCoeffFormula l =
      -(((l : ℚ) ^ 2 * ((l : ℚ) - 1) ^ 2 * ((l : ℚ) + 1) *
        (11 * (l : ℚ) ^ 2 + 20 * (l : ℚ) + 81)) / 180) := (rfl)

theorem sqCoeffFormula_five : sqCoeffFormula 5 = -6080 := by rw [sqCoeffFormula_def]; norm_num

theorem sqCoeffFormula_lt_zero {l : ℕ} (hl : 5 ≤ l) : sqCoeffFormula l < 0 := by
  rw [sqCoeffFormula_def]
  have hl1 : 0 < (l : ℚ) - 1 := by linarith [show (5 : ℚ) ≤ l by exact_mod_cast hl]
  have hnum : 0 < (l : ℚ) ^ 2 * ((l : ℚ) - 1) ^ 2 * ((l : ℚ) + 1) *
      (11 * (l : ℚ) ^ 2 + 20 * (l : ℚ) + 81) := by positivity
  linarith

theorem sqCoeffFormula_ne_zero {l : ℕ} (hl : 5 ≤ l) : sqCoeffFormula l ≠ 0 :=
  ne_of_lt (sqCoeffFormula_lt_zero hl)

/-- **Theorem (`thm:Cell-nonvanishing-square-family`).** For every odd integer `ℓ ≥ 5`,
`S_P(α₁) - S_P(α₂) = C_ℓ` in closed form, and `C_ℓ < 0` (hence `C_ℓ ≠ 0`). -/
theorem Cell_closed_form_and_ne_zero {l : ℕ} (hl_odd : Odd l) (hl : 5 ≤ l) :
    trigTraceSum (l ^ 2) (sqAlpha1 l) - trigTraceSum (l ^ 2) (sqAlpha2 l) =
        (sqCoeffFormula l : ℝ) ∧
      sqCoeffFormula l < 0 := by
  refine ⟨?_, sqCoeffFormula_lt_zero hl⟩
  rw [trigTraceSum_sub_eq_D3_D1 hl_odd hl, D1_cancellation hl_odd hl, D3_closed_form hl_odd hl,
    sqCoeffFormula_def, Rat.cast_zero, mul_zero, add_zero]; push_cast; ring

end Papers.arxiv_2606_06403
