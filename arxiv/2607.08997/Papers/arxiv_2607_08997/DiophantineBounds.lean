module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenghan Zang, "Improved lower bounds of
   the time complexity of shellsort", arXiv:2607.08997, https://arxiv.org/abs/2607.08997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2607_08997.PotentialBound

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-!
# Simultaneous Diophantine Approximation and General Gap Bounds (Lemma 2, Theorems 4–5, Corollary 2)

Formalizes Lemma 2, Theorem 4, Corollary 2, and Theorem 5 of Zhenghan Zang,
*Improved lower bounds of the time complexity of shellsort* (`arXiv:2607.08997`, Section 2).

## Main definitions

- `minGapDenom`: the denominator `min_{1 ≤ s ≤ k - 1} (l_{s+1} + N ^ (1 - 1 / (2s)))`
  appearing in Corollary 2 and Theorem 5.

## Main results

- `lemma_two`: Lemma 2 (`main.tex:196-198`), simultaneous rational Diophantine approximation
  via `m`-dimensional pigeonhole.
- `theorem_four`: Theorem 4 (`main.tex:185-191`) with exact constant `1 / (4π)` and `c = 1`.
- `corollary_two`: Corollary 2 (`main.tex:228-233`) with exact constant `1 / (4π)` and `c = 1`.
- `theorem_five`: Theorem 5 (`main.tex:237-242`) with `C₁ = 1 / 200` for all `N > 4`.
-/

public section

namespace Papers.arxiv_2607_08997

/-! ### Lemma 2: Simultaneous Rational Diophantine Approximation (`main.tex:196-198`) -/

/-- **Lemma 2** (`main.tex:196-198`): for any integers `a₁, ..., aₘ` (generalizing `1 ≤ aᵢ ≤ N`)
and positive integers `Q, M` with `2 M Q^m ≤ N`, there exists a real `r` with `‖r‖ ≥ M / N`,
`N r ∈ ℤ`, and `‖aᵢ r‖ ≤ 1 / Q` for all `i`. -/
public theorem lemma_two {N m Q M : ℕ} (a : Fin m → ℤ) (hQ : 0 < Q) (hM : 0 < M)
    (hN : 2 * M * Q ^ m ≤ N) :
    ∃ r : ℝ, (M : ℝ) / N ≤ distToInt r ∧ (∃ q : ℤ, (N : ℝ) * r = (q : ℝ)) ∧
      ∀ i : Fin m, distToInt ((a i : ℝ) * r) ≤ 1 / (Q : ℝ) := by
  have hN_pos : 0 < N := by
    have : 1 ≤ Q ^ m := Nat.one_le_pow m Q hQ
    nlinarith
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hQ_real_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  -- Map each `k ∈ {0, ..., M * Q^m}` to its hypercube index in `(Fin Q)^m`
  set box : Fin (M * Q ^ m + 1) → (Fin m → Fin Q) := fun k i ↦
    ⟨Nat.floor ((Q : ℝ) * Int.fract ((k.1 : ℝ) * (a i : ℝ) / (N : ℝ))), by
      have hlt1 : Int.fract ((k.1 : ℝ) * (a i : ℝ) / (N : ℝ)) < 1 := Int.fract_lt_one _
      have hltQ : (Q : ℝ) * Int.fract ((k.1 : ℝ) * (a i : ℝ) / (N : ℝ)) < (Q : ℝ) := by
        nlinarith
      exact (Nat.floor_lt (mul_nonneg hQ_real_pos.le (Int.fract_nonneg _))).mpr hltQ⟩
  have hcard : Fintype.card (Fin m → Fin Q) * M < Fintype.card (Fin (M * Q ^ m + 1)) := by
    simp only [Fintype.card_fun, Fintype.card_fin]
    linarith [Nat.mul_comm (Q ^ m) M]
  obtain ⟨b, hb⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := box) hcard
  set S : Finset (Fin (M * Q ^ m + 1)) := Finset.univ.filter (fun k ↦ box k = b)
  have hS_card : M + 1 ≤ S.card := hb
  have hS_ne : S.Nonempty := Finset.card_pos.mp (by omega)
  set kmin : Fin (M * Q ^ m + 1) := S.min' hS_ne
  set kmax : Fin (M * Q ^ m + 1) := S.max' hS_ne
  have hkmin_mem : kmin ∈ S := Finset.min'_mem S hS_ne
  have hkmax_mem : kmax ∈ S := Finset.max'_mem S hS_ne
  have hS_sub : S ⊆ Finset.Icc kmin kmax := fun k hk ↦
    Finset.mem_Icc.mpr ⟨Finset.min'_le S k hk, Finset.le_max' S k hk⟩
  have hIcc_card : (Finset.Icc kmin kmax).card = kmax.1 + 1 - kmin.1 := by
    rw [Fin.card_Icc]
  have hkmin_le_kmax : kmin.1 ≤ kmax.1 := Fin.le_def.mp (Finset.min'_le S kmax hkmax_mem)
  set q : ℕ := kmax.1 - kmin.1
  have hq_ge_M : M ≤ q := by
    have h1 : S.card ≤ (Finset.Icc kmin kmax).card := Finset.card_le_card hS_sub
    omega
  have hq_le_half : 2 * q ≤ N := by
    have h1 : q ≤ M * Q ^ m := by
      have : kmax.1 ≤ M * Q ^ m := Nat.lt_succ_iff.mp kmax.2
      omega
    calc 2 * q ≤ 2 * (M * Q ^ m) := Nat.mul_le_mul_left 2 h1
      _ = 2 * M * Q ^ m := (Nat.mul_assoc 2 M (Q ^ m)).symm
      _ ≤ N := hN
  set r : ℝ := (q : ℝ) / (N : ℝ)
  refine ⟨r, ?_, ⟨(q : ℤ), ?_⟩, ?_⟩
  · have hr0 : 0 ≤ r := by positivity
    have hr_half : r ≤ 1 / 2 := by
      simp only [r]
      rw [div_le_div_iff₀ hN_real_pos (by norm_num)]
      have hcast : ((2 * q : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hq_le_half
      push_cast at hcast
      linarith
    rw [distToInt_eq_self hr0 hr_half]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hq_ge_M) hN_real_pos.le
  · simp only [r, Int.cast_natCast]
    exact mul_div_cancel₀ _ hN_real_pos.ne'
  · intro i
    have hbox_max : box kmax i = b i := congrFun (Finset.mem_filter.mp hkmax_mem).2 i
    have hbox_min : box kmin i = b i := congrFun (Finset.mem_filter.mp hkmin_mem).2 i
    set x₁ : ℝ := (kmax.1 : ℝ) * (a i : ℝ) / (N : ℝ)
    set x₂ : ℝ := (kmin.1 : ℝ) * (a i : ℝ) / (N : ℝ)
    have h1_lo : ((b i).1 : ℝ) ≤ (Q : ℝ) * Int.fract x₁ := by
      have : (b i).1 = Nat.floor ((Q : ℝ) * Int.fract x₁) := by
        simpa [box, x₁] using (congrArg Fin.val hbox_max).symm
      rw [this]
      exact Nat.floor_le (mul_nonneg hQ_real_pos.le (Int.fract_nonneg _))
    have h1_hi : (Q : ℝ) * Int.fract x₁ < ((b i).1 : ℝ) + 1 := by
      have : (b i).1 = Nat.floor ((Q : ℝ) * Int.fract x₁) := by
        simpa [box, x₁] using (congrArg Fin.val hbox_max).symm
      rw [this]
      exact Nat.lt_floor_add_one _
    have h2_lo : ((b i).1 : ℝ) ≤ (Q : ℝ) * Int.fract x₂ := by
      have : (b i).1 = Nat.floor ((Q : ℝ) * Int.fract x₂) := by
        simpa [box, x₂] using (congrArg Fin.val hbox_min).symm
      rw [this]
      exact Nat.floor_le (mul_nonneg hQ_real_pos.le (Int.fract_nonneg _))
    have h2_hi : (Q : ℝ) * Int.fract x₂ < ((b i).1 : ℝ) + 1 := by
      have : (b i).1 = Nat.floor ((Q : ℝ) * Int.fract x₂) := by
        simpa [box, x₂] using (congrArg Fin.val hbox_min).symm
      rw [this]
      exact Nat.lt_floor_add_one _
    have hfract_diff : |Int.fract x₁ - Int.fract x₂| ≤ 1 / (Q : ℝ) := by
      rw [abs_le, le_div_iff₀ hQ_real_pos, ← neg_div, div_le_iff₀ hQ_real_pos]
      constructor <;> nlinarith
    have har : (a i : ℝ) * r = x₁ - x₂ := by
      simp only [r, q, x₁, x₂, Nat.cast_sub hkmin_le_kmax]
      ring
    have hdecomp : (a i : ℝ) * r - ((⌊x₁⌋ - ⌊x₂⌋ : ℤ) : ℝ) = Int.fract x₁ - Int.fract x₂ := by
      rw [har, Int.cast_sub]
      simp only [Int.fract]
      ring
    calc distToInt ((a i : ℝ) * r)
        ≤ |(a i : ℝ) * r - ((⌊x₁⌋ - ⌊x₂⌋ : ℤ) : ℝ)| := distToInt_le_abs_sub_int _ _
      _ = |Int.fract x₁ - Int.fract x₂| := by rw [hdecomp]
      _ ≤ 1 / (Q : ℝ) := hfract_diff

/-! ### Shared Root-of-Unity Construction for Theorem 4 and Corollary 2 -/

private theorem half_lt_floor_of_one_le {y : ℝ} (hy : 1 ≤ y) : y / 2 < (Nat.floor y : ℝ) := by
  by_cases h2 : y < 2
  · have hfl : 1 ≤ Nat.floor y := Nat.floor_pos.mpr hy
    have hfl_r : (1 : ℝ) ≤ (Nat.floor y : ℝ) := Nat.one_le_cast.mpr hfl
    linarith
  · have hlt := Nat.lt_floor_add_one y
    linarith

private theorem exists_root_of_fin_gaps {N m : ℕ} (hN : 4 < N) (hm : 1 ≤ m) (a : Fin m → ℕ) :
    ∃ r : ℝ,
      (N : ℝ) ^ (-(1 : ℝ) / 2) / 4 < distToInt r ∧
      (1 : ℝ) / N ≤ distToInt r ∧
      (∃ q : ℤ, (N : ℝ) * r = (q : ℝ)) ∧
      ∀ i : Fin m, distToInt ((a i : ℝ) * r) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set yQ : ℝ := (N : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)))
  have hyQ_ge1 : 1 ≤ yQ := Real.one_le_rpow hNge1 (by positivity)
  set Q : ℕ := Nat.floor yQ
  have hQ_pos : 0 < Q := Nat.floor_pos.mpr hyQ_ge1
  have hQ_real_pos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ_pos
  have hQ_le : (Q : ℝ) ≤ yQ := Nat.floor_le (by linarith)
  have hQ_gt : yQ / 2 < (Q : ℝ) := half_lt_floor_of_one_le hyQ_ge1
  have hQm_le_sqrt : ((Q ^ m : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Nat.cast_pow]
    calc (Q : ℝ) ^ m ≤ yQ ^ m := pow_le_pow_left₀ hQ_real_pos.le hQ_le m
      _ = (N : ℝ) ^ ((1 : ℝ) / (2 * (m : ℝ)) * (m : ℝ)) := by
          simp only [yQ, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      _ = (N : ℝ) ^ ((1 : ℝ) / 2) := by
          congr 1; field_simp [hmpos.ne']
  set M : ℕ := N / (2 * Q ^ m)
  have h2MQ : 2 * M * Q ^ m ≤ N := by
    calc 2 * M * Q ^ m = 2 * Q ^ m * M := by ring
      _ ≤ N := Nat.mul_div_le N (2 * Q ^ m)
  have hsqrt_gt2 : (2 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) := by
    have hsq : (2 : ℝ) ^ (2 : ℕ) < ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNpos.le]
      norm_num
      exact_mod_cast hN
    nlinarith [Real.rpow_nonneg hNpos.le ((1 : ℝ) / 2)]
  have hdiv_ge_half_sqrt : (N : ℝ) ^ ((1 : ℝ) / 2) / 2 ≤ (N : ℝ) / (2 * ((Q ^ m : ℕ) : ℝ)) := by
    have hQm_pos : (0 : ℝ) < ((Q ^ m : ℕ) : ℝ) := Nat.cast_pos.mpr (pow_pos hQ_pos m)
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hN_eq : (N : ℝ) ^ ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 2) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num
    nlinarith [hQm_le_sqrt, Real.rpow_pos_of_pos hNpos ((1 : ℝ) / 2)]
  have hdiv_ge1 : (1 : ℝ) ≤ (N : ℝ) / (2 * ((Q ^ m : ℕ) : ℝ)) := by linarith
  have hM_eq_floor : M = Nat.floor ((N : ℝ) / (2 * ((Q ^ m : ℕ) : ℝ))) := by
    have h2Qm_pos : 0 < 2 * Q ^ m := by positivity
    have h2Qm_rpos : (0 : ℝ) < 2 * ((Q ^ m : ℕ) : ℝ) := by positivity
    symm
    rw [Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ h2Qm_rpos]
      have hcast : ((M * (2 * Q ^ m) : ℕ) : ℝ) ≤ (N : ℝ) :=
        Nat.cast_le.mpr (Nat.div_mul_le_self N (2 * Q ^ m))
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hcast
    · rw [div_lt_iff₀ h2Qm_rpos]
      have hlt : N < (M + 1) * (2 * Q ^ m) := by
        simpa [M, Nat.mul_comm] using Nat.lt_mul_div_succ N h2Qm_pos
      have hcast : (N : ℝ) < (((M + 1) * (2 * Q ^ m) : ℕ) : ℝ) := Nat.cast_lt.mpr hlt
      simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hcast
  have hM_pos : 0 < M := by
    rw [hM_eq_floor]; exact Nat.floor_pos.mpr hdiv_ge1
  have hM_gt : (N : ℝ) ^ ((1 : ℝ) / 2) / 4 < (M : ℝ) := by
    rw [hM_eq_floor]
    have hfl := half_lt_floor_of_one_le hdiv_ge1
    linarith
  obtain ⟨r, hr_dist, hr_int, hr_approx⟩ := lemma_two (fun i ↦ (a i : ℤ)) hQ_pos hM_pos h2MQ
  refine ⟨r, ?_, ?_, hr_int, ?_⟩
  · have h1 : (N : ℝ) ^ (-(1 : ℝ) / 2) / 4 = (N : ℝ) ^ ((1 : ℝ) / 2) / 4 / (N : ℝ) := by
      rw [div_div, div_eq_div_iff (by norm_num) (by positivity)]
      calc (N : ℝ) ^ (-(1 : ℝ) / 2) * (4 * (N : ℝ))
          = 4 * ((N : ℝ) ^ (-(1 : ℝ) / 2) * (N : ℝ) ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
        _ = 4 * (N : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_add hNpos]; norm_num
        _ = (N : ℝ) ^ ((1 : ℝ) / 2) * 4 := by ring
    rw [h1]
    exact lt_of_lt_of_le (div_lt_div_of_pos_right hM_gt hNpos) hr_dist
  · exact le_trans (div_le_div_of_nonneg_right (Nat.one_le_cast.mpr hM_pos) hNpos.le) hr_dist
  · intro i
    have hi := hr_approx i
    simp only [Int.cast_natCast] at hi
    have hinv : 1 / (Q : ℝ) ≤ 2 * (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) := by
      have hneg : (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) = yQ⁻¹ := by
        simp only [yQ, ← Real.rpow_neg hNpos.le]
        congr 1; ring
      rw [hneg, div_le_iff₀ hQ_real_pos]
      have hyQ_pos : 0 < yQ := by linarith
      have : 2 * yQ⁻¹ * (yQ / 2) = 1 := by field_simp [hyQ_pos.ne']
      nlinarith
    exact le_trans hi hinv

private theorem exp_pow_eq_one_of_nat_mul_eq_int {N : ℕ} {r : ℝ}
    (hq : ∃ q : ℤ, (N : ℝ) * r = (q : ℝ)) :
    (Complex.exp (2 * Real.pi * r * Complex.I)) ^ N = 1 := by
  obtain ⟨q, hq⟩ := hq
  rw [← Complex.exp_nat_mul]
  have heq : (N : ℂ) * (2 * Real.pi * r * Complex.I) = (q : ℤ) * (2 * Real.pi * Complex.I) := by
    have hq' : (N : ℂ) * (r : ℂ) = (q : ℂ) := by
      exact_mod_cast hq
    calc (N : ℂ) * (2 * Real.pi * r * Complex.I)
        = ((N : ℂ) * (r : ℂ)) * (2 * Real.pi * Complex.I) := by ring
      _ = (q : ℤ) * (2 * Real.pi * Complex.I) := by rw [hq']
  rw [heq, Complex.exp_int_mul_two_pi_mul_I]

/-! ### Theorem 4 (`main.tex:185-191`) -/

/-- **Theorem 4** (`main.tex:185-191`): there exists a universal constant `c > 0` (explicitly
`c = 1`) such that for any `N > 4`, strictly decreasing gap sequence `L` with terms `< N`,
and `1 ≤ x` with `l(x, N) ≥ 1` (which implies `x < N`), there exists an `N`-th root of unity `z`
with `|1 - z| ≥ c N ^ (-1 / 2)` such that every permutation `σ` satisfies
`T(N, σ, L) ≥ (1 / (4π)) * |p(N, σ, z) - p(N, id, z)| / (x + N ^ (1 - 1 / (2 l(x, N))))`. -/
public theorem theorem_four :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 4 < N →
      ∀ (L : List ℕ), IsGapSeq L → (∀ s ∈ L, s < N) →
      ∀ (x : ℝ), 1 ≤ x → 1 ≤ gapCount L N x →
      ∃ z : ℂ, z ^ N = 1 ∧ c * (N : ℝ) ^ (-(1 : ℝ) / 2) ≤ ‖1 - z‖ ∧
        ∀ σ : Equiv.Perm (Fin N),
          (1 / (4 * Real.pi)) *
            (‖permPotential N σ z - permPotential N 1 z‖ /
              (x + (N : ℝ) ^ (1 - 1 / (2 * (gapCount L N x : ℝ))))) ≤
            (shellsortSwaps N σ L : ℝ) := by
  refine ⟨1, zero_lt_one, fun N hN L hL hL_lt x hx1 hgc ↦ ?_⟩
  obtain ⟨a, _, ha_mem⟩ := exists_fin_of_gapCount L N x
  obtain ⟨r, hr_gt, _, hr_int, hr_approx⟩ := exists_root_of_fin_gaps hN hgc a
  set z : ℂ := Complex.exp (2 * Real.pi * r * Complex.I)
  refine ⟨z, exp_pow_eq_one_of_nat_mul_eq_int hr_int, ?_, ?_⟩
  · rw [one_mul, norm_sub_rev]
    have h4 := four_mul_distToInt_le_norm_exp_sub_one r
    linarith
  · intro σ
    set m : ℕ := gapCount L N x
    set α : ℝ := 2 * (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ)))
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hα_nn : 0 ≤ α := by positivity
    have happrox_L : ∀ s ∈ L, x ≤ (s : ℝ) → distToInt ((s : ℝ) * r) ≤ α := by
      intro s hs hsx
      obtain ⟨i, rfl⟩ := ha_mem s hs hsx (hL_lt s hs)
      exact hr_approx i
    have hthm1 := theorem_one hL r x α (by linarith) hα_nn happrox_L σ
    have hpow_mul : (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) * (N : ℝ) =
        (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))) := by
      calc (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) * (N : ℝ)
          = (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ)) + 1) := (Real.rpow_add hNpos _ _).symm
        _ = (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))) := by congr 1; ring
    have hden_le : 2 * (x + Real.pi * α * (N : ℝ)) ≤
        4 * Real.pi * (x + (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ)))) := by
      have hterm : Real.pi * α * (N : ℝ) =
          2 * Real.pi * (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))) := by
        simp only [α]
        calc Real.pi * (2 * (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ)))) * (N : ℝ)
            = 2 * Real.pi * ((N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) * (N : ℝ)) := by ring
          _ = 2 * Real.pi * (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))) := by rw [hpow_mul]
      rw [hterm]
      have hpi : 3 < Real.pi := Real.pi_gt_three
      nlinarith
    have hden_pos1 : 0 < 2 * (x + Real.pi * α * (N : ℝ)) := by positivity
    have hfrac : (1 / (4 * Real.pi)) *
        (‖permPotential N σ z - permPotential N 1 z‖ /
          (x + (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))))) =
        ‖permPotential N σ z - permPotential N 1 z‖ /
          (4 * Real.pi * (x + (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))))) := by
      rw [one_div_mul_eq_div, div_div, mul_comm (x + _) (4 * Real.pi)]
    rw [hfrac]
    exact le_trans
      (div_le_div_of_nonneg_left (norm_nonneg _) hden_pos1 hden_le) hthm1

/-! ### Corollary 2 and Theorem 5 (`main.tex:228-242`) -/

/-- The minimum denominator `min_{1 ≤ s ≤ k - 1} (l_{s+1} + N ^ (1 - 1 / (2s)))` for a gap
sequence `L = (l₁, ..., l_k)` of length `k ≥ 2` (Corollary 2 and Theorem 5). -/
public noncomputable def minGapDenom (N : ℕ) (L : List ℕ) (hL : 2 ≤ L.length) : ℝ :=
  Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun s : Fin (L.length - 1) ↦
      (L[s.1 + 1]'(by omega) : ℝ) + (N : ℝ) ^ (1 - 1 / (2 * ((s.1 + 1 : ℕ) : ℝ))))

/-- Every index `s : Fin (L.length - 1)` bounds `minGapDenom N L hL` from above. -/
public theorem minGapDenom_le (N : ℕ) (L : List ℕ) (hL : 2 ≤ L.length)
    (s : Fin (L.length - 1)) :
    minGapDenom N L hL ≤
      (L[s.1 + 1]'(by omega) : ℝ) + (N : ℝ) ^ (1 - 1 / (2 * ((s.1 + 1 : ℕ) : ℝ))) :=
  Finset.inf'_le _ (Finset.mem_univ s)

/-- `minGapDenom N L hL` is attained at some index `s : Fin (L.length - 1)`. -/
public theorem exists_minGapDenom_eq (N : ℕ) (L : List ℕ) (hL : 2 ≤ L.length) :
    ∃ s : Fin (L.length - 1),
      minGapDenom N L hL =
        (L[s.1 + 1]'(by omega) : ℝ) + (N : ℝ) ^ (1 - 1 / (2 * ((s.1 + 1 : ℕ) : ℝ))) := by
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    (fun s : Fin (L.length - 1) ↦
      (L[s.1 + 1]'(by omega) : ℝ) + (N : ℝ) ^ (1 - 1 / (2 * ((s.1 + 1 : ℕ) : ℝ))))
  exact ⟨s, hs⟩

/-- `minGapDenom N L hL` is strictly positive whenever `IsGapSeq L`. -/
public theorem minGapDenom_pos {N : ℕ} {L : List ℕ} (hL : IsGapSeq L)
    (hlen : 2 ≤ L.length) : 0 < minGapDenom N L hlen := by
  obtain ⟨s, hs⟩ := exists_minGapDenom_eq N L hlen
  rw [hs]
  have h1 : (1 : ℝ) ≤ (L[s.1 + 1]'(by omega) : ℝ) :=
    Nat.one_le_cast.mpr (hL.one_le_of_mem (List.getElem_mem _))
  have h2 : 0 ≤ (N : ℝ) ^ (1 - 1 / (2 * ((s.1 + 1 : ℕ) : ℝ))) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  linarith

private theorem exists_root_for_minGapDenom {N : ℕ} (hN : 4 < N) {L : List ℕ}
    (hL : IsGapSeq L) (hlen : 2 ≤ L.length) :
    ∃ r : ℝ,
      (N : ℝ) ^ (-(1 : ℝ) / 2) / 4 < distToInt r ∧
      (1 : ℝ) / N ≤ distToInt r ∧
      (∃ q : ℤ, (N : ℝ) * r = (q : ℝ)) ∧
      ∀ σ : Equiv.Perm (Fin N),
        (1 / (4 * Real.pi)) *
          (‖permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I)) -
            permPotential N 1 (Complex.exp (2 * Real.pi * r * Complex.I))‖ /
            minGapDenom N L hlen) ≤
          (shellsortSwaps N σ L : ℝ) := by
  obtain ⟨s, hs_eq⟩ := exists_minGapDenom_eq N L hlen
  set m : ℕ := s.1 + 1
  have hm_ge1 : 1 ≤ m := by omega
  have hm_lt : m < L.length := by omega
  set a : Fin m → ℕ := fun i ↦ L[i.1]'(by omega)
  obtain ⟨r, hr_gt, hr_1N, hr_int, hr_approx⟩ := exists_root_of_fin_gaps hN hm_ge1 a
  refine ⟨r, hr_gt, hr_1N, hr_int, fun σ ↦ ?_⟩
  set x₀ : ℝ := (L[m]'hm_lt : ℝ)
  have hx₀_ge1 : 1 ≤ x₀ := Nat.one_le_cast.mpr (hL.one_le_of_mem (List.getElem_mem _))
  set α : ℝ := 2 * (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ)))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hα_nn : 0 ≤ α := by positivity
  have happrox_gt : ∀ g ∈ L, x₀ < (g : ℝ) → distToInt ((g : ℝ) * r) ≤ α := by
    intro g hg hgt
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hg
    have hidx_lt : idx < m := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hmlt
      · exact lt_irrefl _ hgt
      · have hgt_pair : L[m] > L[idx] :=
          List.pairwise_iff_getElem.mp hL.pairwise_gt m idx hm_lt hidx hmlt
        have : (L[idx] : ℝ) < (L[m] : ℝ) := Nat.cast_lt.mpr hgt_pair
        linarith
    exact hr_approx ⟨idx, hidx_lt⟩
  have hthm1 := theorem_one_of_gt hL r x₀ α (by linarith) hα_nn happrox_gt σ
  have hpow_mul : (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) * (N : ℝ) =
      (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))) := by
    calc (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) * (N : ℝ)
        = (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) * (N : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ)) + 1) := (Real.rpow_add hNpos _ _).symm
      _ = (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))) := by congr 1; ring
  have hden_le : 2 * (x₀ + Real.pi * α * (N : ℝ)) ≤
      4 * Real.pi * (x₀ + (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ)))) := by
    have hterm : Real.pi * α * (N : ℝ) =
        2 * Real.pi * (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))) := by
      simp only [α]
      calc Real.pi * (2 * (N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ)))) * (N : ℝ)
          = 2 * Real.pi * ((N : ℝ) ^ (-(1 : ℝ) / (2 * (m : ℝ))) * (N : ℝ)) := by ring
        _ = 2 * Real.pi * (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))) := by rw [hpow_mul]
    rw [hterm]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    nlinarith
  have hden_pos1 : 0 < 2 * (x₀ + Real.pi * α * (N : ℝ)) := by positivity
  rw [hs_eq]
  have hfrac : (1 / (4 * Real.pi)) *
      (‖permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I)) -
        permPotential N 1 (Complex.exp (2 * Real.pi * r * Complex.I))‖ /
        (x₀ + (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))))) =
      ‖permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I)) -
        permPotential N 1 (Complex.exp (2 * Real.pi * r * Complex.I))‖ /
        (4 * Real.pi * (x₀ + (N : ℝ) ^ (1 - 1 / (2 * (m : ℝ))))) := by
    rw [one_div_mul_eq_div, div_div, mul_comm (x₀ + _) (4 * Real.pi)]
  simpa only [m, x₀] using
    le_trans (hfrac ▸ div_le_div_of_nonneg_left (norm_nonneg _) hden_pos1 hden_le) hthm1

/-- **Corollary 2** (`main.tex:228-233`): there exists a universal constant `c > 0` (explicitly
`c = 1`) such that for any `N > 4` and any strictly decreasing gap sequence `L = (l₁, ..., l_k)`
with `l_k = 1` and `k ≥ 2` (so the minimum over `1 ≤ s ≤ k - 1` is nonempty), there exists an
`N`-th root of unity `z` with `|z - 1| > c N ^ (-1 / 2)` such that for every permutation `σ`,
`T(N, σ, L) ≥ (1 / (4π)) * |p(N, σ, z) - p(N, id, z)| / minGapDenom N L hlen`. -/
public theorem corollary_two :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ), 4 < N →
      ∀ (L : List ℕ), IsGapSeq L → (hlen : 2 ≤ L.length) →
      ∃ z : ℂ, z ^ N = 1 ∧ c * (N : ℝ) ^ (-(1 : ℝ) / 2) < ‖z - 1‖ ∧
        ∀ σ : Equiv.Perm (Fin N),
          (1 / (4 * Real.pi)) *
            (‖permPotential N σ z - permPotential N 1 z‖ / minGapDenom N L hlen) ≤
            (shellsortSwaps N σ L : ℝ) := by
  refine ⟨1, zero_lt_one, fun N hN L hL hlen ↦ ?_⟩
  obtain ⟨r, hr_gt, _, hr_int, hbound⟩ := exists_root_for_minGapDenom hN hL hlen
  refine ⟨Complex.exp (2 * Real.pi * r * Complex.I),
    exp_pow_eq_one_of_nat_mul_eq_int hr_int, ?_, hbound⟩
  rw [one_mul]
  have h4 := four_mul_distToInt_le_norm_exp_sub_one r
  linarith

/-- **Theorem 5** (`main.tex:237-242`): there exists a universal constant `C₁ > 0` (explicitly
`C₁ = 1 / 200`) such that for any `N > 4` and any strictly decreasing gap sequence
`L = (l₁, ..., l_k)` with `l_k = 1` and `k ≥ 2`, there exists a permutation `σ` of `1, ..., N`
satisfying `T(N, σ, L) > C₁ N² / min_{1 ≤ s ≤ k-1} (l_{s+1} + N ^ (1 - 1 / (2s)))`. -/
public theorem theorem_five :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (N : ℕ), 4 < N →
      ∀ (L : List ℕ), IsGapSeq L → (hlen : 2 ≤ L.length) →
      ∃ σ : Equiv.Perm (Fin N),
        C₁ * (N : ℝ) ^ 2 / minGapDenom N L hlen < (shellsortSwaps N σ L : ℝ) := by
  refine ⟨1 / 200, by norm_num, fun N hN L hL hlen ↦ ?_⟩
  obtain ⟨r, _, hr_1N, _, hbound⟩ := exists_root_for_minGapDenom hN hL hlen
  obtain ⟨σ, hσ⟩ := exists_perm_potential_diff_ge (by omega : 1 < N) hr_1N
  refine ⟨σ, ?_⟩
  have hden_pos : 0 < minGapDenom N L hlen := minGapDenom_pos hL hlen
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpi_lt : Real.pi < 4 := Real.pi_lt_four
  have hconst : (1 / 200 : ℝ) < (1 / (4 * Real.pi)) * (3 / 32) := by
    rw [show (1 / (4 * Real.pi)) * (3 / 32) = 3 / (128 * Real.pi) by ring,
      div_lt_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hstep1 : (1 / 200 : ℝ) * (N : ℝ) ^ 2 / minGapDenom N L hlen <
      (1 / (4 * Real.pi)) * ((3 / 32 : ℝ) * (N : ℝ) ^ 2 / minGapDenom N L hlen) := by
    have hrhs : (1 / (4 * Real.pi)) * ((3 / 32 : ℝ) * (N : ℝ) ^ 2 / minGapDenom N L hlen) =
        ((1 / (4 * Real.pi)) * (3 / 32)) * ((N : ℝ) ^ 2 / minGapDenom N L hlen) := by ring
    have hlhs : (1 / 200 : ℝ) * (N : ℝ) ^ 2 / minGapDenom N L hlen =
        (1 / 200 : ℝ) * ((N : ℝ) ^ 2 / minGapDenom N L hlen) := by ring
    rw [hlhs, hrhs]
    exact mul_lt_mul_of_pos_right hconst (by positivity)
  have hstep2 : (1 / (4 * Real.pi)) * ((3 / 32 : ℝ) * (N : ℝ) ^ 2 / minGapDenom N L hlen) ≤
      (1 / (4 * Real.pi)) *
        (‖permPotential N σ (Complex.exp (2 * Real.pi * r * Complex.I)) -
          permPotential N 1 (Complex.exp (2 * Real.pi * r * Complex.I))‖ /
          minGapDenom N L hlen) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hσ hden_pos.le) (by positivity)
  exact lt_of_lt_of_le hstep1 (le_trans hstep2 (hbound σ))

end Papers.arxiv_2607_08997

end
