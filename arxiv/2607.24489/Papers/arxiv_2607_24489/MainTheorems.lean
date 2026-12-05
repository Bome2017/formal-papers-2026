module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atiratch Laoharenoo and
   Chanatip Sujsuntinukul, "Asymptotic areas between powers of sine and cosine curves",
   arXiv:2607.24489 (v1), https://arxiv.org/abs/2607.24489.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2607_24489.Defs
public import Papers.arxiv_2607_24489.ExplicitFormulas

import Papers.arxiv_2607_24489.AsymptoticLimits
import Papers.arxiv_2607_24489.HarmonicIntegrals
import Papers.arxiv_2607_24489.SumRecurrences
import Papers.arxiv_2607_24489.ZeroSplitting

/-!
# Half-Interval Reflection Relations, Full-Period Coincidence, and General-$\rho$ Reductions

This module establishes the reflection relations and two-step recurrences on `[1 / 2, 1]` for
$R_{n,\rho}$, $T_{n,\rho}$, $I_{n,\rho}$, and $J_{n,\rho}$, the full-period equality
$I_{n,1} = J_{n,1}$ and Dombrowski-Dresden formulas on $[0, \pi]$, and the periodicity and
reflection formulas for arbitrary $\rho \ge 0$ under standard Lean axioms.

## Main declarations

* `asympSinHalfArea_eq_sub`, `asympCosHalfArea_eq_sub`: reflection identities
  $R_{n,\rho} = I_{n,1/2} - I_{n,1-\rho}$ and $T_{n,\rho} = J_{n,1/2} - J_{n,1-\rho}$ for
  $\rho \in [1/2, 1]$.
* `asympSinArea_odd_rec_ge_half`, `asympCosArea_odd_rec_ge_half`,
  `asympSinArea_even_rec_ge_half`, `asympCosArea_even_rec_ge_half`: recursive formulas for
  $I_{n,\rho}$ and $J_{n,\rho}$ when $n \ge 3$ and $\rho \in [1/2, 1]$.
* `asympSinArea_one_eq_asympCosArea_one`, `asympCosArea_one_odd`,
  `asympCosArea_one_mod_four_eq_two`, `asympCosArea_one_mod_four_eq_zero`: equality
  $I_{n,1} = J_{n,1}$ and explicit Dombrowski-Dresden values on $[0, \pi]$.
* `asympSinArea_eq_of_even_floor`, `asympSinArea_eq_of_odd_floor`,
  `asympCosArea_eq_of_even_floor`, `asympCosArea_eq_of_odd_floor`: general-$\rho$ reductions
  for all $\rho \ge 0$.

## Source correspondence

Formalized from `arXiv:2607.24489v1`:

*  (and Section 5): `asympSinHalfArea_eq_sub`, `asympCosHalfArea_eq_sub`.
*  (and Section 5): `asympSinArea_odd_rec_ge_half`,
  `asympCosArea_odd_rec_ge_half`, `asympSinArea_even_rec_ge_half`,
  `asympCosArea_even_rec_ge_half`.
* Section 5.1 unlabelled corollary and Section 1 formulas for $\mathcal{A}_n$:
  `asympSinArea_one_eq_asympCosArea_one`, `asympCosArea_one_odd`,
  `asympCosArea_one_mod_four_eq_two`, `asympCosArea_one_mod_four_eq_zero`,
  `asympCosArea_one_odd_rec`, `asympCosArea_one_even_rec`,
  `asympCosArea_one_val_one`, `asympCosArea_two_val_one`, `asympCosArea_three_val_one`,
  `asympCosArea_four_val_one`.
*  (and Section 6): `asympSinArea_eq_of_even_floor`,
  `asympSinArea_eq_of_odd_floor`, `asympCosArea_eq_of_even_floor`,
  `asympCosArea_eq_of_odd_floor`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_24489

open Filter Topology
open scoped BigOperators

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun k ↦ ∑ i ∈ s, f i k) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### Section 5, Theorem 1.3 & Corollary 1.4: Half-interval relations and `[1 / 2, 1]` -/

private lemma sinAreaSeq_zero_left (k : ℕ) (ρ : ℝ) : sinAreaSeq 0 k ρ = 0 := by
  simp [sinAreaSeq_def]

private lemma cosAreaSeq_zero_left (k : ℕ) (ρ : ℝ) : cosAreaSeq 0 k ρ = 0 := by
  simp [cosAreaSeq_def]

/-- Convergence of `sinAreaSeq n k ρ` to `asympSinArea n ρ` for all `n : ℕ` and
`ρ ∈ [0, 1 / 2]`. -/
theorem tendsto_sinAreaSeq_le_half (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) Filter.atTop (𝓝 (asympSinArea n ρ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · have h0 : Tendsto (fun k : ℕ ↦ sinAreaSeq 0 k ρ) atTop (𝓝 0) := by
      simp [sinAreaSeq_zero_left]
    rwa [asympSinArea_eq_of_tendsto h0]
  · rcases Nat.even_or_odd n with hn | hn
    · have h := tendsto_sinAreaSeq_even hn₀ hn hρ
      rwa [asympSinArea_eq_of_tendsto h]
    · have h := tendsto_sinAreaSeq_odd hn hρ
      rwa [asympSinArea_eq_of_tendsto h]

/-- Convergence of `cosAreaSeq n k ρ` to `asympCosArea n ρ` for all `n : ℕ` and
`ρ ∈ [0, 1 / 2]`. -/
theorem tendsto_cosAreaSeq_le_half (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Filter.Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) Filter.atTop (𝓝 (asympCosArea n ρ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · have h0 : Tendsto (fun k : ℕ ↦ cosAreaSeq 0 k ρ) atTop (𝓝 0) := by
      simp [cosAreaSeq_zero_left]
    rwa [asympCosArea_eq_of_tendsto h0]
  · rcases Nat.even_or_odd n with hn | hn
    · have h := tendsto_cosAreaSeq_even hn₀ hn hρ
      rwa [asympCosArea_eq_of_tendsto h]
    · have h := tendsto_cosAreaSeq_odd hn hρ
      rwa [asympCosArea_eq_of_tendsto h]

/-- Convergence of `sinHalfAreaSeq n k ρ` to `asympSinArea n (1 / 2) - asympSinArea n (1 - ρ)`
for all `n : ℕ` and `ρ ∈ [1 / 2, 1]`. -/
theorem tendsto_sinHalfAreaSeq_eq_sub (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Filter.Tendsto (fun k : ℕ ↦ sinHalfAreaSeq n k ρ) Filter.atTop
      (𝓝 (asympSinArea n (1 / 2) - asympSinArea n (1 - ρ))) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1ρ : 1 - ρ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  rcases eq_or_lt_of_le hρ.1 with rfl | hgt
  · rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, sub_self]
    have h0 : (fun k : ℕ ↦ sinHalfAreaSeq n k (1 / 2)) = fun _ ↦ 0 := by
      funext k; rw [one_div]; exact sinHalfAreaSeq_one_half n k
    rw [h0]; exact tendsto_const_nhds
  · rcases Nat.even_or_odd n with hn | hn
    · have hdiff := (tendsto_sinAreaSeq_le_half n h12).sub (tendsto_sinAreaSeq_le_half n h1ρ)
      exact hdiff.congr fun k ↦ (sinHalfAreaSeq_eq_sub_of_even hn k ρ).symm
    · refine tendsto_of_even_odd ?_ ?_
      · have hzero := tendsto_sinHalfAreaSeq_even_sub_sum_odd hn ⟨hgt, hρ.2⟩
        have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
          tendsto_atTop_mono (f := id) (fun k ↦ by dsimp; omega) tendsto_id
        have hsum : Tendsto (fun k : ℕ ↦
            (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
              ∑ m ∈ Finset.Iic ((n - 1) / 2),
                (-1 : ℝ) ^ m * (n.choose m : ℝ) *
                  (let K : ℕ := 2 * k
                  let c : ℤ := ⌈((K : ℝ) + 3) / 4⌉
                  ∑ l ∈ Finset.Icc (1 : ℤ) (⌊(ρ * ((K : ℝ) + 1) + 1) / 2⌋ - c),
                    ((∫ x in (((2 * l + 2 * c - 3 : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1))..
                          (((2 * l + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1)),
                        sinHarmDiff (n - 2 * m) K x) -
                      ∫ x in (((2 * l + 2 * c - 4 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1))..
                          (((2 * l + 2 * c - 1 : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1)),
                        sinHarmDiff (n - 2 * m) K x)))
            atTop (𝓝 ((-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
              ∑ m ∈ Finset.Iic ((n - 1) / 2),
                (-1 : ℝ) ^ m * (n.choose m : ℝ) *
                  (4 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
                      ((-1 : ℝ) ^ ((n - 2 * m - 1) / 2) -
                        Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)) -
                    2 * (1 - ρ) / ((n - 2 * m : ℕ) : ℝ) *
                      Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)))) := by
          refine (tendsto_sum_finset _ fun m hm ↦ ?_).const_mul _
          obtain ⟨r, hr⟩ := hn
          have hj_odd : Odd (n - 2 * m) := ⟨r - m, by simp only [Finset.mem_Iic] at hm; omega⟩
          have hlim_m := (tendsto_sum_sinHarmDiff_half_odd hj_odd hgt 0).comp h2k
          exact (hlim_m.const_mul ((-1 : ℝ) ^ m * (n.choose m : ℝ))).congr
            fun k ↦ by dsimp [Function.comp_def]; rw [add_zero]
        have heven := hzero.add hsum
        rw [zero_add] at heven
        have hval : (-1 : ℝ) ^ ((n - 1) / 2) / (2 : ℝ) ^ (n - 1) *
            ∑ m ∈ Finset.Iic ((n - 1) / 2),
              (-1 : ℝ) ^ m * (n.choose m : ℝ) *
                (4 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2) *
                    ((-1 : ℝ) ^ ((n - 2 * m - 1) / 2) -
                      Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)) -
                  2 * (1 - ρ) / ((n - 2 * m : ℕ) : ℝ) *
                    Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)) =
            asympSinArea n (1 / 2) - asympSinArea n (1 - ρ) := by
          rw [asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_odd hn h12),
            asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_odd hn h1ρ),
            ← sinHalfLimitOdd_eq_sub hn ρ]
          congr 1
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_le : 2 * m ≤ n := by
            obtain ⟨r, rfl⟩ := hn; simp only [Finset.mem_Iic] at hm; omega
          rw [Nat.cast_sub hm_le]; push_cast; rfl
        rw [hval] at heven
        exact heven.congr fun k ↦ by dsimp only; ring
      · have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
          tendsto_atTop_mono (f := id) (fun k ↦ by dsimp; omega) tendsto_id
        have hdiff := ((tendsto_sinAreaSeq_le_half n h12).sub
          (tendsto_sinAreaSeq_le_half n h1ρ)).comp h2k1
        exact hdiff.congr fun k ↦
          (sinHalfAreaSeq_eq_sub_of_odd_right n ⟨k, rfl⟩ ρ).symm

/-- Convergence of `cosHalfAreaSeq n k ρ` to `asympCosArea n (1 / 2) - asympCosArea n (1 - ρ)`
for all `n : ℕ` and `ρ ∈ [1 / 2, 1]`. -/
theorem tendsto_cosHalfAreaSeq_eq_sub (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Filter.Tendsto (fun k : ℕ ↦ cosHalfAreaSeq n k ρ) Filter.atTop
      (𝓝 (asympCosArea n (1 / 2) - asympCosArea n (1 - ρ))) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1ρ : 1 - ρ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  rcases eq_or_lt_of_le hρ.1 with rfl | hgt
  · rw [show 1 - (1 / 2 : ℝ) = 1 / 2 by norm_num, sub_self]
    have h0 : (fun k : ℕ ↦ cosHalfAreaSeq n k (1 / 2)) = fun _ ↦ 0 := by
      funext k; rw [one_div]; exact cosHalfAreaSeq_one_half n k
    rw [h0]; exact tendsto_const_nhds
  · rcases Nat.even_or_odd n with hn | hn
    · have hdiff := (tendsto_cosAreaSeq_le_half n h12).sub (tendsto_cosAreaSeq_le_half n h1ρ)
      exact hdiff.congr fun k ↦ (cosHalfAreaSeq_eq_sub_of_even hn k ρ).symm
    · refine tendsto_of_even_odd ?_ ?_
      · have hzero := tendsto_cosHalfAreaSeq_even_sub_sum_odd hn ⟨hgt, hρ.2⟩
        have h2k : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
          tendsto_atTop_mono (f := id) (fun k ↦ by dsimp; omega) tendsto_id
        have hsum : Tendsto (fun k : ℕ ↦
            1 / (2 : ℝ) ^ (n - 1) *
              ∑ m ∈ Finset.Iic ((n - 1) / 2),
                (n.choose m : ℝ) *
                  (let K : ℕ := 2 * k
                  let c : ℤ := ⌈((K : ℝ) + 1) / 4⌉
                  ∑ l ∈ Finset.Icc (1 : ℤ) (⌊ρ * ((K : ℝ) + 1) / 2⌋ - c),
                    ((∫ x in (((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1))..
                          (((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1)),
                        cosHarmDiff (n - 2 * m) K x) -
                      ∫ x in (((2 * l + 2 * c - 2 : ℤ) : ℝ) * Real.pi / ((K : ℝ) - 1))..
                          (((2 * l + 2 * c : ℤ) : ℝ) * Real.pi / ((K : ℝ) + 1)),
                        cosHarmDiff (n - 2 * m) K x)))
            atTop (𝓝 (1 / (2 : ℝ) ^ (n - 1) *
              ∑ m ∈ Finset.Iic ((n - 1) / 2),
                (n.choose m : ℝ) *
                  (-(4 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2)) *
                      Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) +
                    (1 - 2 * ρ) / ((n - 2 * m : ℕ) : ℝ) *
                      Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)))) := by
          refine (tendsto_sum_finset _ fun m hm ↦ ?_).const_mul _
          obtain ⟨r, hr⟩ := hn
          have hj_odd : Odd (n - 2 * m) := ⟨r - m, by simp only [Finset.mem_Iic] at hm; omega⟩
          have hlim_m := (tendsto_sum_cosHarmDiff_half_odd hj_odd hgt 0).comp h2k
          exact (hlim_m.const_mul (n.choose m : ℝ)).congr
            fun k ↦ by dsimp [Function.comp_def]; rw [add_zero]
        have heven := hzero.add hsum
        rw [zero_add] at heven
        have hval : 1 / (2 : ℝ) ^ (n - 1) *
            ∑ m ∈ Finset.Iic ((n - 1) / 2),
              (n.choose m : ℝ) *
                (-(4 / (Real.pi * (((n - 2 * m : ℕ) : ℝ)) ^ 2)) *
                    Real.cos (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi) +
                  (1 - 2 * ρ) / ((n - 2 * m : ℕ) : ℝ) *
                    Real.sin (ρ * ((n - 2 * m : ℕ) : ℝ) * Real.pi)) =
            asympCosArea n (1 / 2) - asympCosArea n (1 - ρ) := by
          rw [asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_odd hn h12),
            asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_odd hn h1ρ),
            ← cosHalfLimitOdd_eq_sub hn ρ]
          congr 1
          refine Finset.sum_congr rfl fun m hm ↦ ?_
          have hm_le : 2 * m ≤ n := by
            obtain ⟨r, rfl⟩ := hn; simp only [Finset.mem_Iic] at hm; omega
          rw [Nat.cast_sub hm_le]; push_cast; rfl
        rw [hval] at heven
        exact heven.congr fun k ↦ by dsimp only; ring
      · have h2k1 : Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop :=
          tendsto_atTop_mono (f := id) (fun k ↦ by dsimp; omega) tendsto_id
        have hdiff := ((tendsto_cosAreaSeq_le_half n h12).sub
          (tendsto_cosAreaSeq_le_half n h1ρ)).comp h2k1
        exact hdiff.congr fun k ↦
          (cosHalfAreaSeq_eq_sub_of_odd_right n ⟨k, rfl⟩ ρ).symm

/-- Reflection relation $R_{n,\rho} = I_{n,1/2} - I_{n,1-\rho}$ for $\rho \in [1/2, 1]$. -/
theorem asympSinHalfArea_eq_sub (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    asympSinHalfArea n ρ = asympSinArea n (1 / 2) - asympSinArea n (1 - ρ) :=
  asympSinHalfArea_eq_of_tendsto (tendsto_sinHalfAreaSeq_eq_sub n hρ)

/-- Reflection relation $T_{n,\rho} = J_{n,1/2} - J_{n,1-\rho}$ for $\rho \in [1/2, 1]$. -/
theorem asympCosHalfArea_eq_sub (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    asympCosHalfArea n ρ = asympCosArea n (1 / 2) - asympCosArea n (1 - ρ) :=
  asympCosHalfArea_eq_of_tendsto (tendsto_cosHalfAreaSeq_eq_sub n hρ)

/-- Identity $I_{n,\rho} = 2 I_{n,1/2} - I_{n,1-\rho}$ for $\rho \in [1/2, 1]$, together with
convergence of `sinAreaSeq n k ρ`. -/
theorem tendsto_sinAreaSeq_ge_half (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Filter.Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) Filter.atTop
      (𝓝 (2 * asympSinArea n (1 / 2) - asympSinArea n (1 - ρ))) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hsum := (tendsto_sinAreaSeq_le_half n h12).add (tendsto_sinHalfAreaSeq_eq_sub n hρ)
  rw [show asympSinArea n (1 / 2) + (asympSinArea n (1 / 2) - asympSinArea n (1 - ρ)) =
    2 * asympSinArea n (1 / 2) - asympSinArea n (1 - ρ) by ring] at hsum
  exact hsum.congr fun k ↦ (sinAreaSeq_eq_add_sinHalfAreaSeq n k ρ).symm

/-- Identity $J_{n,\rho} = 2 J_{n,1/2} - J_{n,1-\rho}$ for $\rho \in [1/2, 1]$, together with
convergence of `cosAreaSeq n k ρ`. -/
theorem tendsto_cosAreaSeq_ge_half (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    Filter.Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) Filter.atTop
      (𝓝 (2 * asympCosArea n (1 / 2) - asympCosArea n (1 - ρ))) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hsum := (tendsto_cosAreaSeq_le_half n h12).add (tendsto_cosHalfAreaSeq_eq_sub n hρ)
  rw [show asympCosArea n (1 / 2) + (asympCosArea n (1 / 2) - asympCosArea n (1 - ρ)) =
    2 * asympCosArea n (1 / 2) - asympCosArea n (1 - ρ) by ring] at hsum
  exact hsum.congr fun k ↦ (cosAreaSeq_eq_add_cosHalfAreaSeq n k ρ).symm

/-- Reflection identity $I_{n,\rho} = 2 I_{n,1/2} - I_{n,1-\rho}$ for $\rho \in [1/2, 1]$. -/
theorem asympSinArea_eq_two_mul_sub (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    asympSinArea n ρ = 2 * asympSinArea n (1 / 2) - asympSinArea n (1 - ρ) :=
  asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_ge_half n hρ)

/-- Reflection identity $J_{n,\rho} = 2 J_{n,1/2} - J_{n,1-\rho}$ for $\rho \in [1/2, 1]$. -/
theorem asympCosArea_eq_two_mul_sub (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    asympCosArea n ρ = 2 * asympCosArea n (1 / 2) - asympCosArea n (1 - ρ) :=
  asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_ge_half n hρ)

/-- Recursive formula for $I_{n,\rho}$ when $n \ge 3$ is odd and $\rho \in [1/2, 1]$. -/
theorem asympSinArea_odd_rec_ge_half {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    asympSinArea n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * asympSinArea (n - 2) ρ +
        2 * (1 - ρ) / (n : ℝ) * Real.sin ((1 - ρ) * Real.pi) ^ (n - 1) *
          Real.cos ((1 - ρ) * Real.pi) +
        4 / (Real.pi * (n : ℝ) ^ 2) * (2 - Real.sin ((1 - ρ) * Real.pi) ^ n) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1ρ : 1 - ρ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hrec_half := asympSinArea_odd_rec hn hn3 h12
  rw [one_div_mul_eq_div, Real.sin_pi_div_two, Real.cos_pi_div_two, one_pow, mul_zero,
    sub_zero] at hrec_half
  rw [asympSinArea_eq_two_mul_sub n hρ, asympSinArea_eq_two_mul_sub (n - 2) hρ, hrec_half,
    asympSinArea_odd_rec hn hn3 h1ρ]
  ring

/-- Recursive formula for $J_{n,\rho}$ when $n \ge 3$ is odd and $\rho \in [1/2, 1]$. -/
theorem asympCosArea_odd_rec_ge_half {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    asympCosArea n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * asympCosArea (n - 2) ρ +
        (1 - 2 * ρ) / (n : ℝ) * Real.cos ((1 - ρ) * Real.pi) ^ (n - 1) *
          Real.sin ((1 - ρ) * Real.pi) +
        4 / (Real.pi * (n : ℝ) ^ 2) * (1 + Real.cos ((1 - ρ) * Real.pi) ^ n) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1ρ : 1 - ρ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hn_pos : n ≠ 0 := by omega
  have hrec_half := asympCosArea_odd_rec hn hn3 h12
  rw [one_div_mul_eq_div, Real.cos_pi_div_two, zero_pow hn_pos, sub_zero, mul_one,
    show 2 * (1 / 2 : ℝ) - 1 = 0 by norm_num, zero_div, zero_mul, zero_mul,
    sub_zero] at hrec_half
  rw [asympCosArea_eq_two_mul_sub n hρ, asympCosArea_eq_two_mul_sub (n - 2) hρ, hrec_half,
    asympCosArea_odd_rec hn hn3 h1ρ]
  ring

/-- Recursive formula for $I_{n,\rho}$ when $n \ge 3$ is even and $\rho \in [1/2, 1]$. -/
theorem asympSinArea_even_rec_ge_half {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    asympSinArea n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * asympSinArea (n - 2) ρ +
        (3 - 4 * ρ) / (n : ℝ) * Real.sin ((1 - ρ) * Real.pi) ^ (n - 1) *
          Real.cos ((1 - ρ) * Real.pi) +
        8 / (Real.pi * (n : ℝ) ^ 2) * (2 - Real.sin ((1 - ρ) * Real.pi) ^ n) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1ρ : 1 - ρ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hrec_half := asympSinArea_even_rec hn hn3 h12
  rw [one_div_mul_eq_div, Real.sin_pi_div_two, Real.cos_pi_div_two, one_pow, mul_zero,
    sub_zero] at hrec_half
  rw [asympSinArea_eq_two_mul_sub n hρ, asympSinArea_eq_two_mul_sub (n - 2) hρ, hrec_half,
    asympSinArea_even_rec hn hn3 h1ρ]
  ring

/-- Recursive formula for $J_{n,\rho}$ when $n \ge 3$ is even and $\rho \in [1/2, 1]$. -/
theorem asympCosArea_even_rec_ge_half {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) {ρ : ℝ}
    (hρ : ρ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    asympCosArea n ρ =
      ((n : ℝ) - 1) / (n : ℝ) * asympCosArea (n - 2) ρ +
        (3 - 4 * ρ) / (n : ℝ) * Real.cos ((1 - ρ) * Real.pi) ^ (n - 1) *
          Real.sin ((1 - ρ) * Real.pi) +
        8 / (Real.pi * (n : ℝ) ^ 2) * (1 + Real.cos ((1 - ρ) * Real.pi) ^ n) := by
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have h1ρ : 1 - ρ ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith [hρ.2], by linarith [hρ.1]⟩
  have hn_pos : n ≠ 0 := by omega
  have hn1_pos : n - 1 ≠ 0 := by omega
  have hrec_half := asympCosArea_even_rec hn hn3 h12
  rw [one_div_mul_eq_div, Real.cos_pi_div_two, zero_pow hn_pos, zero_pow hn1_pos, sub_zero,
    mul_one, mul_zero, zero_mul, sub_zero] at hrec_half
  rw [asympCosArea_eq_two_mul_sub n hρ, asympCosArea_eq_two_mul_sub (n - 2) hρ, hrec_half,
    asympCosArea_even_rec hn hn3 h1ρ]
  ring

/-! ### Section 5.1 & Introduction: Coincidence $I_{n,1} = J_{n,1}$ and Dombrowski-Dresden values -/

/-- For every $n \in \mathbb{N}$, the asymptotic sine and cosine areas over $[0, \pi]$ coincide:
$I_{n,1} = J_{n,1}$. -/
theorem asympSinArea_one_eq_asympCosArea_one (n : ℕ) :
    asympSinArea n 1 = asympCosArea n 1 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  rw [asympSinArea_eq_two_mul_sub n h1, asympCosArea_eq_two_mul_sub n h1, sub_self,
    asympSinArea_zero_right, asympCosArea_zero_right, sub_zero, sub_zero]
  rcases Nat.eq_zero_or_pos n with rfl | hn₀
  · have hs : asympSinArea 0 (1 / 2) = 0 :=
      asympSinArea_eq_of_tendsto (by simp [sinAreaSeq_zero_left])
    have hc : asympCosArea 0 (1 / 2) = 0 :=
      asympCosArea_eq_of_tendsto (by simp [cosAreaSeq_zero_left])
    rw [hs, hc]
  · congr 1
    rcases Nat.even_or_odd n with hn | hn
    · rw [asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_even hn₀ hn h12),
        asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_even hn₀ hn h12)]
      exact sinAreaFormulaEven_one_half_eq_cosAreaFormulaEven_one_half hn₀ hn
    · rw [asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_odd hn h12),
        asympCosArea_eq_of_tendsto (tendsto_cosAreaSeq_odd hn h12)]
      exact sinAreaFormulaOdd_one_half_eq_cosAreaFormulaOdd_one_half hn

/-- Explicit Dombrowski-Dresden closed form for $\mathcal{A}_n = J_{n,1}$ when $n$ is odd. -/
theorem asympCosArea_one_odd {n : ℕ} (hn : Odd n) :
    asympCosArea n 1 =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 1) / 2),
          (n.choose m : ℝ) / ((n : ℝ) - 2 * (m : ℝ)) ^ 2 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  rw [← asympSinArea_one_eq_asympCosArea_one, asympSinArea_eq_two_mul_sub n h1, sub_self,
    asympSinArea_zero_right, sub_zero,
    asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_odd hn h12)]
  exact two_mul_sinAreaFormulaOdd_one_half hn

/-- Explicit Dombrowski-Dresden closed form for $\mathcal{A}_n = J_{n,1}$ when
$n \equiv 2 \pmod{4}$. -/
theorem asympCosArea_one_mod_four_eq_two {n : ℕ} (hn : n % 4 = 2) :
    asympCosArea n 1 =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 2) / 4),
          (n.choose (2 * m) : ℝ) / ((n : ℝ) / 2 - 2 * (m : ℝ)) ^ 2 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hn₀ : 0 < n := by omega
  have heven : Even n := ⟨2 * ((n - 2) / 4) + 1, by omega⟩
  rw [← asympSinArea_one_eq_asympCosArea_one, asympSinArea_eq_two_mul_sub n h1, sub_self,
    asympSinArea_zero_right, sub_zero,
    asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_even hn₀ heven h12)]
  exact two_mul_sinAreaFormulaEven_one_half_mod_four_eq_two hn

/-- Explicit Dombrowski-Dresden closed form for $\mathcal{A}_n = J_{n,1}$ when $n > 0$ and
$n \equiv 0 \pmod{4}$. -/
theorem asympCosArea_one_mod_four_eq_zero {n : ℕ} (hn₀ : 0 < n) (hn : n % 4 = 0) :
    asympCosArea n 1 =
      1 / ((2 : ℝ) ^ ((n : ℤ) - 4) * Real.pi) *
        ∑ m ∈ Finset.Iic ((n - 4) / 4),
          (n.choose (2 * m + 1) : ℝ) / ((n : ℝ) / 2 - (2 * (m : ℝ) + 1)) ^ 2 := by
  have h1 : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have heven : Even n := ⟨2 * (((n - 4) / 4) + 1), by omega⟩
  rw [← asympSinArea_one_eq_asympCosArea_one, asympSinArea_eq_two_mul_sub n h1, sub_self,
    asympSinArea_zero_right, sub_zero,
    asympSinArea_eq_of_tendsto (tendsto_sinAreaSeq_even hn₀ heven h12)]
  exact two_mul_sinAreaFormulaEven_one_half_mod_four_eq_zero hn₀ hn

/-- Dombrowski-Dresden recurrence $\mathcal{A}_n = ((n - 1) / n) \mathcal{A}_{n-2} + 8 / (n^2 \pi)$
for odd $n \ge 3$. -/
theorem asympCosArea_one_odd_rec {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    asympCosArea n 1 =
      ((n : ℝ) - 1) / (n : ℝ) * asympCosArea (n - 2) 1 + 8 / ((n : ℝ) ^ 2 * Real.pi) := by
  have h := asympCosArea_odd_rec_ge_half hn hn3 ⟨by norm_num, le_rfl⟩
  rw [sub_self, zero_mul, Real.sin_zero, Real.cos_zero, one_pow, mul_zero, add_zero] at h
  rw [h]; ring

/-- Dombrowski-Dresden recurrence $\mathcal{A}_n = ((n - 1) / n) \mathcal{A}_{n-2} + 16 / (n^2 \pi)$
for even $n \ge 3$. -/
theorem asympCosArea_one_even_rec {n : ℕ} (hn : Even n) (hn3 : 3 ≤ n) :
    asympCosArea n 1 =
      ((n : ℝ) - 1) / (n : ℝ) * asympCosArea (n - 2) 1 + 16 / ((n : ℝ) ^ 2 * Real.pi) := by
  have h := asympCosArea_even_rec_ge_half hn hn3 ⟨by norm_num, le_rfl⟩
  rw [sub_self, zero_mul, Real.sin_zero, Real.cos_zero, one_pow, mul_zero, add_zero] at h
  rw [h]; ring

/-- Concrete value $\mathcal{A}_1 = 8 / \pi$. -/
theorem asympCosArea_one_val_one : asympCosArea 1 1 = 8 / Real.pi := by
  rw [asympCosArea_one_odd (show Odd 1 from ⟨0, rfl⟩)]
  have h0 : Finset.Iic ((1 - 1) / 2) = ({0} : Finset ℕ) := rfl
  rw [h0, Finset.sum_singleton]
  norm_num
  ring

/-- Concrete value $\mathcal{A}_2 = 4 / \pi$. -/
theorem asympCosArea_two_val_one : asympCosArea 2 1 = 4 / Real.pi := by
  rw [asympCosArea_one_mod_four_eq_two (n := 2) rfl]
  have h0 : Finset.Iic ((2 - 2) / 4) = ({0} : Finset ℕ) := rfl
  rw [h0, Finset.sum_singleton]
  norm_num
  ring

/-- Concrete value $\mathcal{A}_3 = 56 / (9 \pi)$. -/
theorem asympCosArea_three_val_one : asympCosArea 3 1 = 56 / (9 * Real.pi) := by
  rw [asympCosArea_one_odd_rec (show Odd 3 from ⟨1, rfl⟩) (by omega), asympCosArea_one_val_one]
  norm_num
  ring

/-- Concrete value $\mathcal{A}_4 = 4 / \pi$. -/
theorem asympCosArea_four_val_one : asympCosArea 4 1 = 4 / Real.pi := by
  rw [asympCosArea_one_even_rec (show Even 4 from ⟨2, rfl⟩) (by omega), asympCosArea_two_val_one]
  norm_num
  ring

/-! ### Section 6 & Theorem 1.5: General $\rho \ge 0$ -/

/-- Convergence of `sinAreaSeq n k ρ` to `asympSinArea n ρ` for all `n : ℕ` and
`ρ ∈ [0, 1]`. -/
theorem tendsto_sinAreaSeq_le_one (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) Filter.atTop (𝓝 (asympSinArea n ρ)) := by
  by_cases hle : ρ ≤ 1 / 2
  · exact tendsto_sinAreaSeq_le_half n ⟨hρ.1, hle⟩
  · have hge : ρ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_of_not_ge hle, hρ.2⟩
    rw [asympSinArea_eq_two_mul_sub n hge]
    exact tendsto_sinAreaSeq_ge_half n hge

/-- Convergence of `cosAreaSeq n k ρ` to `asympCosArea n ρ` for all `n : ℕ` and
`ρ ∈ [0, 1]`. -/
theorem tendsto_cosAreaSeq_le_one (n : ℕ) {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) :
    Filter.Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) Filter.atTop (𝓝 (asympCosArea n ρ)) := by
  by_cases hle : ρ ≤ 1 / 2
  · exact tendsto_cosAreaSeq_le_half n ⟨hρ.1, hle⟩
  · have hge : ρ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨le_of_not_ge hle, hρ.2⟩
    rw [asympCosArea_eq_two_mul_sub n hge]
    exact tendsto_cosAreaSeq_ge_half n hge

/-- General formula $I_{n,\rho} = \lfloor\rho\rfloor I_{n,1} + I_{n,\{\rho\}}$ for $\rho \ge 0$
when $\lfloor\rho\rfloor$ is even. -/
theorem asympSinArea_eq_of_even_floor (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (he : Even ⌊ρ⌋) :
    asympSinArea n ρ =
      (⌊ρ⌋ : ℝ) * asympSinArea n 1 + asympSinArea n (Int.fract ρ) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hfr : Int.fract ρ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg ρ, le_of_lt (Int.fract_lt_one ρ)⟩
  have hlim := ((tendsto_sinAreaSeq_le_one n h1).const_mul (⌊ρ⌋ : ℝ)).add
    (tendsto_sinAreaSeq_le_one n hfr)
  exact asympSinArea_eq_of_tendsto (hlim.congr fun k ↦ (sinAreaSeq_eq_of_even_floor n k hρ he).symm)

/-- General formula $I_{n,\rho} = (\lfloor\rho\rfloor + 1) I_{n,1} - I_{n,1-\{\rho\}}$ for
$\rho \ge 0$ when $\lfloor\rho\rfloor$ is odd. -/
theorem asympSinArea_eq_of_odd_floor (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ho : Odd ⌊ρ⌋) :
    asympSinArea n ρ =
      ((⌊ρ⌋ : ℝ) + 1) * asympSinArea n 1 - asympSinArea n (1 - Int.fract ρ) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h1fr : 1 - Int.fract ρ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.fract_lt_one ρ], by linarith [Int.fract_nonneg ρ]⟩
  have hlim := ((tendsto_sinAreaSeq_le_one n h1).const_mul ((⌊ρ⌋ : ℝ) + 1)).sub
    (tendsto_sinAreaSeq_le_one n h1fr)
  exact asympSinArea_eq_of_tendsto (hlim.congr fun k ↦ (sinAreaSeq_eq_of_odd_floor n k hρ ho).symm)

/-- General formula $J_{n,\rho} = \lfloor\rho\rfloor J_{n,1} + J_{n,\{\rho\}}$ for $\rho \ge 0$
when $\lfloor\rho\rfloor$ is even. -/
theorem asympCosArea_eq_of_even_floor (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (he : Even ⌊ρ⌋) :
    asympCosArea n ρ =
      (⌊ρ⌋ : ℝ) * asympCosArea n 1 + asympCosArea n (Int.fract ρ) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hfr : Int.fract ρ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg ρ, le_of_lt (Int.fract_lt_one ρ)⟩
  have hlim := ((tendsto_cosAreaSeq_le_one n h1).const_mul (⌊ρ⌋ : ℝ)).add
    (tendsto_cosAreaSeq_le_one n hfr)
  exact asympCosArea_eq_of_tendsto (hlim.congr fun k ↦ (cosAreaSeq_eq_of_even_floor n k hρ he).symm)

/-- General formula $J_{n,\rho} = (\lfloor\rho\rfloor + 1) J_{n,1} - J_{n,1-\{\rho\}}$ for
$\rho \ge 0$ when $\lfloor\rho\rfloor$ is odd. -/
theorem asympCosArea_eq_of_odd_floor (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) (ho : Odd ⌊ρ⌋) :
    asympCosArea n ρ =
      ((⌊ρ⌋ : ℝ) + 1) * asympCosArea n 1 - asympCosArea n (1 - Int.fract ρ) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h1fr : 1 - Int.fract ρ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by linarith [Int.fract_lt_one ρ], by linarith [Int.fract_nonneg ρ]⟩
  have hlim := ((tendsto_cosAreaSeq_le_one n h1).const_mul ((⌊ρ⌋ : ℝ) + 1)).sub
    (tendsto_cosAreaSeq_le_one n h1fr)
  exact asympCosArea_eq_of_tendsto (hlim.congr fun k ↦ (cosAreaSeq_eq_of_odd_floor n k hρ ho).symm)

/-- Convergence of `sinAreaSeq n k ρ` to `asympSinArea n ρ` for all `n : ℕ` and all `ρ ≥ 0`. -/
theorem tendsto_sinAreaSeq_of_nonneg (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Filter.Tendsto (fun k : ℕ ↦ sinAreaSeq n k ρ) Filter.atTop (𝓝 (asympSinArea n ρ)) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rcases Int.even_or_odd ⌊ρ⌋ with he | ho
  · rw [asympSinArea_eq_of_even_floor n hρ he]
    have hfr : Int.fract ρ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg ρ, le_of_lt (Int.fract_lt_one ρ)⟩
    exact (((tendsto_sinAreaSeq_le_one n h1).const_mul (⌊ρ⌋ : ℝ)).add
      (tendsto_sinAreaSeq_le_one n hfr)).congr fun k ↦ (sinAreaSeq_eq_of_even_floor n k hρ he).symm
  · rw [asympSinArea_eq_of_odd_floor n hρ ho]
    have h1fr : 1 - Int.fract ρ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [Int.fract_lt_one ρ], by linarith [Int.fract_nonneg ρ]⟩
    exact (((tendsto_sinAreaSeq_le_one n h1).const_mul ((⌊ρ⌋ : ℝ) + 1)).sub
      (tendsto_sinAreaSeq_le_one n h1fr)).congr fun k ↦ (sinAreaSeq_eq_of_odd_floor n k hρ ho).symm

/-- Convergence of `cosAreaSeq n k ρ` to `asympCosArea n ρ` for all `n : ℕ` and all `ρ ≥ 0`. -/
theorem tendsto_cosAreaSeq_of_nonneg (n : ℕ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Filter.Tendsto (fun k : ℕ ↦ cosAreaSeq n k ρ) Filter.atTop (𝓝 (asympCosArea n ρ)) := by
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rcases Int.even_or_odd ⌊ρ⌋ with he | ho
  · rw [asympCosArea_eq_of_even_floor n hρ he]
    have hfr : Int.fract ρ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg ρ, le_of_lt (Int.fract_lt_one ρ)⟩
    exact (((tendsto_cosAreaSeq_le_one n h1).const_mul (⌊ρ⌋ : ℝ)).add
      (tendsto_cosAreaSeq_le_one n hfr)).congr fun k ↦ (cosAreaSeq_eq_of_even_floor n k hρ he).symm
  · rw [asympCosArea_eq_of_odd_floor n hρ ho]
    have h1fr : 1 - Int.fract ρ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [Int.fract_lt_one ρ], by linarith [Int.fract_nonneg ρ]⟩
    exact (((tendsto_cosAreaSeq_le_one n h1).const_mul ((⌊ρ⌋ : ℝ) + 1)).sub
      (tendsto_cosAreaSeq_le_one n h1fr)).congr fun k ↦ (cosAreaSeq_eq_of_odd_floor n k hρ ho).symm

end Papers.arxiv_2607_24489

end
