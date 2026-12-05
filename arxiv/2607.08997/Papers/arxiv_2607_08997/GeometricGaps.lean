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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Papers.arxiv_2607_08997.PotentialBound

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# Geometric Gap Sequence Lower Bounds (Theorems 2 and 3, and Tokuda's Sequence)

Formalizes Theorems 2 and 3 of Zhenghan Zang, *Improved lower bounds of the time complexity
of shellsort* (`arXiv:2607.08997`, Section 2), together with the Tokuda gap sequence application
(`main.tex:19, 26, 181`).

## Main results

- `theorem_two_literal_counterexample`: refutes the literal `C / d` factor in Theorem 2
  (`main.tex:151-160`) for arbitrary small `d > 0`.
- `theorem_two_repaired` / `theorem_two_half_repaired`: sharp repair of Theorem 2 replacing
  `C / d` with `C / (1 + d)` for all `d ≥ 0` (including `d = 0`).
- `theorem_two_of_one_le_d` / `theorem_two_half_of_one_le_d`: exact `C / d` bound whenever
  `1 ≤ d`.
- `theorem_three`: Theorem 3 (`main.tex:170-175`) for gap sequences approximating rational
  geometric progressions `q (a / b)^n` (`a > b > 1`).
- `tokudaSeq`, `tokuda_worstCase_lower_bound`: explicit `Ω(N ^ 1.26)` worst-case lower bound
  for Tokuda's gap sequence (`main.tex:19, 26, 181`).
-/

public section

namespace Papers.arxiv_2607_08997

open Filter

/-! ### Theorem 2: Counterexample to Literal `C / d` and Sharp Repair (`main.tex:151-160`) -/

private theorem exists_nat_rpow_ge (A ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, A ≤ (N : ℝ) ^ ε := by
  have ht : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (ht.eventually_ge_atTop A)
  exact ⟨N₀, hN₀⟩

/-- **Counterexample to the literal `C / d` factor in Theorem 2** (`main.tex:151-160`):
for any `0 < lam₁ < lam₂`, `μ > 0`, `0 < ν, η < 1`, any constant `C > 0`, and any threshold `N₀`,
there exist `N ≥ N₀`, a nontrivial strictly decreasing gap sequence `L` (length 2, ending in `1`,
all terms `< N`), a real `r' ∈ [lam₁ N^ν, lam₂ N^ν]`, and a strictly positive `d > 0` satisfying
all hypotheses of Theorem 2 such that `T(N, σ, L) ≤ (C / d) N^(1 + min ν η)` for every
permutation `σ`. -/
public theorem theorem_two_literal_counterexample
    {lam₁ lam₂ μ ν η C : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hμ : 0 < μ)
    (hν0 : 0 < ν) (hν1 : ν < 1) (hη0 : 0 < η) (hη1 : η < 1) (hC : 0 < C) (N₀ : ℕ) :
    ∃ (N : ℕ) (L : List ℕ) (r' d : ℝ),
      N₀ ≤ N ∧ 1 < N ∧ IsGapSeq L ∧ 2 ≤ L.length ∧ (∀ s ∈ L, s < N) ∧
      lam₁ * (N : ℝ) ^ ν ≤ r' ∧ r' ≤ lam₂ * (N : ℝ) ^ ν ∧ 0 < d ∧
      (∀ s ∈ L, μ * (N : ℝ) ^ (1 - η) ≤ (s : ℝ) → ∃ s' : ℤ, |(s : ℝ) - (s' : ℝ) * r'| ≤ d) ∧
      ∀ σ : Equiv.Perm (Fin N),
        (shellsortSwaps N σ L : ℝ) ≤ (C / d) * (N : ℝ) ^ (1 + min ν η) := by
  obtain ⟨N₁, hN₁⟩ := exists_nat_rpow_ge (2 / μ) (1 - η) (by linarith)
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_ge (2 / lam₁) ν hν0
  obtain ⟨N₃, hN₃⟩ := exists_nat_rpow_ge (2 / (lam₂ - lam₁)) ν hν0
  obtain ⟨N₄, hN₄⟩ := exists_nat_rpow_ge (2 * lam₂) (1 - ν) (by linarith)
  set N := max (max N₀ 2) (max (max N₁ N₂) (max N₃ N₄))
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_gt1 : 1 < N := by
    have : 2 ≤ N := le_trans (le_max_right _ _) (le_max_left _ _)
    omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have h1 : 2 / μ ≤ (N : ℝ) ^ (1 - η) :=
    hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _))
  have h2 : 2 / lam₁ ≤ (N : ℝ) ^ ν :=
    hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
  have h3 : 2 / (lam₂ - lam₁) ≤ (N : ℝ) ^ ν :=
    hN₃ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
  have h4 : 2 * lam₂ ≤ (N : ℝ) ^ (1 - ν) :=
    hN₄ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
  set g : ℕ := Nat.ceil (lam₁ * (N : ℝ) ^ ν)
  have hg_ge : lam₁ * (N : ℝ) ^ ν ≤ (g : ℝ) := Nat.le_ceil _
  have hg_lt : (g : ℝ) < lam₁ * (N : ℝ) ^ ν + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hlam₁.le (Real.rpow_nonneg hNpos.le _))
  have hg_ge2 : (2 : ℝ) ≤ (g : ℝ) := by
    have : 2 ≤ lam₁ * (N : ℝ) ^ ν := by
      have := mul_le_mul_of_nonneg_left h2 hlam₁.le
      rwa [mul_div_cancel₀ _ hlam₁.ne'] at this
    linarith
  have hg_le_lam2 : (g : ℝ) ≤ lam₂ * (N : ℝ) ^ ν := by
    have hgap : 2 ≤ (lam₂ - lam₁) * (N : ℝ) ^ ν := by
      have hpos : 0 < lam₂ - lam₁ := sub_pos.mpr hlam
      have := mul_le_mul_of_nonneg_left h3 hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    linarith
  have hg_lt_N : (g : ℝ) < N := by
    have hsplit : (N : ℝ) ^ (1 - ν) * (N : ℝ) ^ ν = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    have hlam2 : 2 * (lam₂ * (N : ℝ) ^ ν) ≤ (N : ℝ) := by
      calc 2 * (lam₂ * (N : ℝ) ^ ν) = (2 * lam₂) * (N : ℝ) ^ ν := by ring
        _ ≤ (N : ℝ) ^ (1 - ν) * (N : ℝ) ^ ν :=
            mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hNpos.le _)
        _ = N := hsplit
    have hlam2_pos : 0 < lam₂ * (N : ℝ) ^ ν :=
      mul_pos (lt_trans hlam₁ hlam) (Real.rpow_pos_of_pos hNpos _)
    linarith
  have hg_gt1 : 1 < g := by
    have : (1 : ℝ) < (g : ℝ) := by linarith
    exact_mod_cast this
  have hg_lt_N_nat : g < N := by exact_mod_cast hg_lt_N
  set L : List ℕ := [g, 1]
  have hL_gap : IsGapSeq L := IsGapSeq.mk (by simp [L, hg_gt1]) rfl
  have hL_lt : ∀ s ∈ L, s < N := by
    intro s hs
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hg_lt_N_nat
    · exact hN_gt1
  set d : ℝ := C / (2 * (N : ℝ) ^ 2 + 1)
  have hd_pos : 0 < d := by positivity
  refine ⟨N, L, (g : ℝ), d, hN0, hN_gt1, hL_gap, by simp [L], hL_lt, hg_ge, hg_le_lam2, hd_pos,
    ?_, ?_⟩
  · intro s hs hs_ge
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine ⟨1, ?_⟩
      simp [hd_pos.le]
    · exfalso
      have h2_le : 2 ≤ μ * (N : ℝ) ^ (1 - η) := by
        have := mul_le_mul_of_nonneg_left h1 hμ.le
        rwa [mul_div_cancel₀ _ hμ.ne'] at this
      simp only [Nat.cast_one] at hs_ge
      linarith
  · intro σ
    have hsw : shellsortSwaps N σ L ≤ 2 * (N * N) := by
      simpa [L] using shellsortSwaps_le_length_mul_sq N σ L
    have hsw_real : (shellsortSwaps N σ L : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by
      have hcast : (shellsortSwaps N σ L : ℝ) ≤ ((2 * (N * N) : ℕ) : ℝ) := Nat.cast_le.mpr hsw
      push_cast at hcast
      linarith
    have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 + min ν η) :=
      Real.one_le_rpow hNge1 (by linarith [lt_min hν0 hη0])
    have hCd : C / d = 2 * (N : ℝ) ^ 2 + 1 := by
      simp only [d]
      field_simp [hC.ne']
    rw [hCd]
    have hpos_lhs : 0 < 2 * (N : ℝ) ^ 2 + 1 := by positivity
    nlinarith

/-- **Theorem 2 (repaired)** (`main.tex:151-160`): replacing `C / d` by `C / (1 + d)` gives a
valid lower bound for all `d ≥ 0` (including `d = 0`), with `C > 0` depending only on
`lam₁, lam₂, μ` — independent of `ν` and `η` (valid for all `0 < ν < 1` and all real `η`,
generalizing `0 < η < 1`). -/
public theorem theorem_two_repaired
    {lam₁ lam₂ μ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hμ : 0 < μ) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (ν η : ℝ), 0 < ν → ν < 1 →
      ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
        ∀ (L : List ℕ), IsGapSeq L →
        ∀ (r' d : ℝ), lam₁ * (N : ℝ) ^ ν ≤ r' → r' ≤ lam₂ * (N : ℝ) ^ ν → 0 ≤ d →
          (∀ s ∈ L, μ * (N : ℝ) ^ (1 - η) ≤ (s : ℝ) →
            ∃ s' : ℤ, |(s : ℝ) - (s' : ℝ) * r'| ≤ d) →
          ∃ σ : Equiv.Perm (Fin N),
            C / (1 + d) * (N : ℝ) ^ (1 + min ν η) < (shellsortSwaps N σ L : ℝ) := by
  obtain ⟨C₀, hC₀, hcor1⟩ := corollary_one
  have hlam₂ : 0 < lam₂ := lt_trans hlam₁ hlam
  have hdenom_pos : 0 < μ + Real.pi / lam₁ := by positivity
  refine ⟨C₀ / (4 * (μ + Real.pi / lam₁)), by positivity, fun ν η hν0 hν1 ↦ ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_rpow_ge (2 / lam₁) ν hν0
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_ge lam₂ (1 - ν) (by linarith)
  refine ⟨max 2 (max N₁ N₂), fun N hN L hL r' d hr1 hr2 hd happrox ↦ ?_⟩
  have hN_gt1 : 1 < N := by
    have : 2 ≤ N := le_trans (le_max_left _ _) hN
    omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hr'_ge2 : 2 ≤ r' := by
    have h1 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have h2 : 2 ≤ lam₁ * (N : ℝ) ^ ν := by
      have := mul_le_mul_of_nonneg_left h1 hlam₁.le
      rwa [mul_div_cancel₀ _ hlam₁.ne'] at this
    linarith
  have hr'_pos : 0 < r' := by linarith
  have hr'_le_N : r' ≤ (N : ℝ) := by
    have h1 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have hsplit : (N : ℝ) ^ (1 - ν) * (N : ℝ) ^ ν = (N : ℝ) := by
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    have h2 : lam₂ * (N : ℝ) ^ ν ≤ (N : ℝ) := by
      calc lam₂ * (N : ℝ) ^ ν
          ≤ (N : ℝ) ^ (1 - ν) * (N : ℝ) ^ ν :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hNpos.le _)
        _ = N := hsplit
    linarith
  have hdist_r : distToInt (1 / r') = 1 / r' :=
    distToInt_eq_self (by positivity) (by rw [div_le_div_iff₀ hr'_pos (by norm_num)]; linarith)
  have hr_ge : (1 : ℝ) / N ≤ distToInt (1 / r') := by
    rw [hdist_r]
    exact one_div_le_one_div_of_le hr'_pos hr'_le_N
  have hx₀_pos : 0 < μ * (N : ℝ) ^ (1 - η) := by positivity
  have hα_nonneg : 0 ≤ d / r' := div_nonneg hd hr'_pos.le
  have happrox' : ∀ s ∈ L, μ * (N : ℝ) ^ (1 - η) ≤ (s : ℝ) →
      distToInt ((s : ℝ) * (1 / r')) ≤ d / r' := by
    intro s hs hs_ge
    obtain ⟨s', hs'⟩ := happrox s hs hs_ge
    calc distToInt ((s : ℝ) * (1 / r'))
        ≤ |(s : ℝ) * (1 / r') - (s' : ℝ)| := distToInt_le_abs_sub_int _ s'
      _ = |((s : ℝ) - (s' : ℝ) * r') / r'| := by
          congr 1; field_simp [hr'_pos.ne']
      _ = |(s : ℝ) - (s' : ℝ) * r'| / r' := by
          rw [abs_div, abs_of_pos hr'_pos]
      _ ≤ d / r' := div_le_div_of_nonneg_right hs' hr'_pos.le
  obtain ⟨σ, hσ⟩ := hcor1 N hN_gt1 L hL (1 / r') (μ * (N : ℝ) ^ (1 - η)) (d / r')
    hr_ge hx₀_pos hα_nonneg happrox'
  refine ⟨σ, ?_⟩
  have hmin_η : 1 - η ≤ 1 - min ν η := sub_le_sub_left (min_le_right ν η) 1
  have hmin_ν : 1 - ν ≤ 1 - min ν η := sub_le_sub_left (min_le_left ν η) 1
  have hpow_η : (N : ℝ) ^ (1 - η) ≤ (N : ℝ) ^ (1 - min ν η) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 hmin_η
  have hpow_ν : (N : ℝ) ^ (1 - ν) ≤ (N : ℝ) ^ (1 - min ν η) :=
    Real.rpow_le_rpow_of_exponent_le hNge1 hmin_ν
  have hdiv_N : (N : ℝ) / r' ≤ (1 / lam₁) * (N : ℝ) ^ (1 - min ν η) := by
    have hsplit : (N : ℝ) = (N : ℝ) ^ (1 - ν) * (N : ℝ) ^ ν := by
      rw [← Real.rpow_add hNpos, sub_add_cancel, Real.rpow_one]
    have h1 : (N : ℝ) / r' ≤ (N : ℝ) / (lam₁ * (N : ℝ) ^ ν) :=
      div_le_div_of_nonneg_left hNpos.le (by positivity) hr1
    have h2 : (N : ℝ) / (lam₁ * (N : ℝ) ^ ν) = (1 / lam₁) * (N : ℝ) ^ (1 - ν) := by
      have hpow_ne : (N : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
      calc (N : ℝ) / (lam₁ * (N : ℝ) ^ ν)
          = ((N : ℝ) ^ (1 - ν) * (N : ℝ) ^ ν) / (lam₁ * (N : ℝ) ^ ν) := by rw [← hsplit]
        _ = (1 / lam₁) * (N : ℝ) ^ (1 - ν) := by field_simp [hlam₁.ne', hpow_ne]
    calc (N : ℝ) / r' ≤ (1 / lam₁) * (N : ℝ) ^ (1 - ν) := h2 ▸ h1
      _ ≤ (1 / lam₁) * (N : ℝ) ^ (1 - min ν η) :=
          mul_le_mul_of_nonneg_left hpow_ν (by positivity)
  have hden_le : 2 * (μ * (N : ℝ) ^ (1 - η) + Real.pi * (d / r') * (N : ℝ)) ≤
      2 * (μ + Real.pi / lam₁) * (1 + d) * (N : ℝ) ^ (1 - min ν η) := by
    have hterm1 : μ * (N : ℝ) ^ (1 - η) ≤ μ * (N : ℝ) ^ (1 - min ν η) :=
      mul_le_mul_of_nonneg_left hpow_η hμ.le
    have hterm2 : Real.pi * (d / r') * (N : ℝ) ≤
        (Real.pi / lam₁) * d * (N : ℝ) ^ (1 - min ν η) := by
      have heq : Real.pi * (d / r') * (N : ℝ) = Real.pi * d * ((N : ℝ) / r') := by ring
      rw [heq]
      calc Real.pi * d * ((N : ℝ) / r')
          ≤ Real.pi * d * ((1 / lam₁) * (N : ℝ) ^ (1 - min ν η)) :=
            mul_le_mul_of_nonneg_left hdiv_N (by positivity)
        _ = (Real.pi / lam₁) * d * (N : ℝ) ^ (1 - min ν η) := by ring
    have hpow_nn : 0 ≤ (N : ℝ) ^ (1 - min ν η) := Real.rpow_nonneg hNpos.le _
    have hpi_nn : 0 ≤ Real.pi / lam₁ := by positivity
    nlinarith
  have hden_pos1 : 0 < 2 * (μ * (N : ℝ) ^ (1 - η) + Real.pi * (d / r') * (N : ℝ)) := by
    positivity
  have hfrac : C₀ * (N : ℝ) ^ 2 / (2 * (μ + Real.pi / lam₁) * (1 + d) * (N : ℝ) ^ (1 - min ν η)) ≤
      C₀ * (N : ℝ) ^ 2 / (2 * (μ * (N : ℝ) ^ (1 - η) + Real.pi * (d / r') * (N : ℝ))) :=
    div_le_div_of_nonneg_left (by positivity) hden_pos1 hden_le
  have hpow_eq : (N : ℝ) ^ 2 / (N : ℝ) ^ (1 - min ν η) = (N : ℝ) ^ (1 + min ν η) := by
    have h2 : (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast (N : ℝ) 2).symm
    rw [h2, ← Real.rpow_sub hNpos]
    congr 1; ring
  have hsimp : C₀ * (N : ℝ) ^ 2 / (2 * (μ + Real.pi / lam₁) * (1 + d) * (N : ℝ) ^ (1 - min ν η)) =
      2 * (C₀ / (4 * (μ + Real.pi / lam₁)) / (1 + d) * (N : ℝ) ^ (1 + min ν η)) := by
    rw [← hpow_eq]
    have hne1 : (1 + d) ≠ 0 := by linarith
    have hne2 : (N : ℝ) ^ (1 - min ν η) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
    field_simp [hdenom_pos.ne', hne1, hne2]
    ring
  have hpos_rhs : 0 < C₀ / (4 * (μ + Real.pi / lam₁)) / (1 + d) * (N : ℝ) ^ (1 + min ν η) := by
    have : 0 < (N : ℝ) ^ (1 + min ν η) := Real.rpow_pos_of_pos hNpos _
    have : 0 < 1 + d := by linarith
    positivity
  linarith

/-- **Theorem 2 (`ν = η = 1 / 2`, repaired)** (`main.tex:156-159`): the `N ^ (3 / 2)` lower bound
with `C / (1 + d)` for all `d ≥ 0`. -/
public theorem theorem_two_half_repaired
    {lam₁ lam₂ μ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hμ : 0 < μ) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
      ∀ (L : List ℕ), IsGapSeq L →
      ∀ (r' d : ℝ), lam₁ * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ r' → r' ≤ lam₂ * (N : ℝ) ^ ((1 : ℝ) / 2) →
        0 ≤ d →
        (∀ s ∈ L, μ * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (s : ℝ) →
          ∃ s' : ℤ, |(s : ℝ) - (s' : ℝ) * r'| ≤ d) →
        ∃ σ : Equiv.Perm (Fin N),
          C / (1 + d) * (N : ℝ) ^ ((3 : ℝ) / 2) < (shellsortSwaps N σ L : ℝ) := by
  obtain ⟨C, hC, hthm2⟩ := theorem_two_repaired hlam₁ hlam hμ
  obtain ⟨N₀, hN₀⟩ := hthm2 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, N₀, fun N hN L hL r' d hr1 hr2 hd happrox ↦ ?_⟩
  have h1 : (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by norm_num
  have h2 : (1 : ℝ) + min ((1 : ℝ) / 2) ((1 : ℝ) / 2) = (3 : ℝ) / 2 := by norm_num
  obtain ⟨σ, hσ⟩ := hN₀ N hN L hL r' d hr1 hr2 hd (by rw [h1]; exact happrox)
  exact ⟨σ, by rwa [h2] at hσ⟩

/-- **Theorem 2 (under `1 ≤ d`)**: the literal `C / d` bound holds whenever `1 ≤ d`, with `C > 0`
depending only on `lam₁, lam₂, μ` — independent of `ν` and `η` (valid for all `0 < ν < 1` and all
real `η`, generalizing `0 < η < 1`). -/
public theorem theorem_two_of_one_le_d
    {lam₁ lam₂ μ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hμ : 0 < μ) :
    ∃ (C : ℝ), 0 < C ∧ ∀ (ν η : ℝ), 0 < ν → ν < 1 →
      ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
        ∀ (L : List ℕ), IsGapSeq L →
        ∀ (r' d : ℝ), lam₁ * (N : ℝ) ^ ν ≤ r' → r' ≤ lam₂ * (N : ℝ) ^ ν → 1 ≤ d →
          (∀ s ∈ L, μ * (N : ℝ) ^ (1 - η) ≤ (s : ℝ) →
            ∃ s' : ℤ, |(s : ℝ) - (s' : ℝ) * r'| ≤ d) →
          ∃ σ : Equiv.Perm (Fin N),
            C / d * (N : ℝ) ^ (1 + min ν η) < (shellsortSwaps N σ L : ℝ) := by
  obtain ⟨C, hC, hthm2⟩ := theorem_two_repaired hlam₁ hlam hμ
  refine ⟨C / 2, by positivity, fun ν η hν0 hν1 ↦ ?_⟩
  obtain ⟨N₀, hN₀⟩ := hthm2 ν η hν0 hν1
  refine ⟨N₀, fun N hN L hL r' d hr1 hr2 hd happrox ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := hN₀ N hN L hL r' d hr1 hr2 (by linarith) happrox
  refine ⟨σ, ?_⟩
  have hcd : C / 2 / d ≤ C / (1 + d) := by
    rw [div_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hpow_nn : 0 ≤ (N : ℝ) ^ (1 + min ν η) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hcd hpow_nn) hσ

/-- **Theorem 2 (`ν = η = 1 / 2`, under `1 ≤ d`)**: the literal `C / d * N ^ (3 / 2)` bound
holds whenever `1 ≤ d`. -/
public theorem theorem_two_half_of_one_le_d
    {lam₁ lam₂ μ : ℝ} (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hμ : 0 < μ) :
    ∃ (C : ℝ), 0 < C ∧ ∃ (N₀ : ℕ), ∀ (N : ℕ), N₀ ≤ N →
      ∀ (L : List ℕ), IsGapSeq L →
      ∀ (r' d : ℝ), lam₁ * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ r' → r' ≤ lam₂ * (N : ℝ) ^ ((1 : ℝ) / 2) →
        1 ≤ d →
        (∀ s ∈ L, μ * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (s : ℝ) →
          ∃ s' : ℤ, |(s : ℝ) - (s' : ℝ) * r'| ≤ d) →
        ∃ σ : Equiv.Perm (Fin N),
          C / d * (N : ℝ) ^ ((3 : ℝ) / 2) < (shellsortSwaps N σ L : ℝ) := by
  obtain ⟨C, hC, hthm2⟩ := theorem_two_of_one_le_d hlam₁ hlam hμ
  obtain ⟨N₀, hN₀⟩ := hthm2 (1 / 2) (1 / 2) (by norm_num) (by norm_num)
  refine ⟨C, hC, N₀, fun N hN L hL r' d hr1 hr2 hd happrox ↦ ?_⟩
  have h1 : (1 : ℝ) - (1 : ℝ) / 2 = (1 : ℝ) / 2 := by norm_num
  have h2 : (1 : ℝ) + min ((1 : ℝ) / 2) ((1 : ℝ) / 2) = (3 : ℝ) / 2 := by norm_num
  obtain ⟨σ, hσ⟩ := hN₀ N hN L hL r' d hr1 hr2 hd (by rw [h1]; exact happrox)
  exact ⟨σ, by rwa [h2] at hσ⟩

/-! ### Theorem 3: Rational Geometric Gap Sequences (`main.tex:170-175`) -/

private theorem geom_choose_params {a b : ℕ} (hb : 1 < b) (hab : b < a)
    {q d : ℚ} (hq : 0 < q) (hd : 0 < d) {N : ℕ} (hN_gt1 : 1 < N)
    (hN_ge_d : (d : ℝ) ≤ (N : ℝ)) (hN_ge_qa : (q : ℝ) * ((a : ℝ) / (b : ℝ)) ≤ (N : ℝ)) :
    let γ : ℝ := Real.logb (b : ℝ) (a : ℝ)
    let c₁ : ℝ := (1 / ((q : ℝ) * (a : ℝ))) ^ (1 / (2 * γ - 1))
    let c₂ : ℝ := (2 / (q : ℝ)) ^ (1 / (2 * γ - 1))
    ∃ n₀ m : ℕ,
      (∀ k : ℕ, (q : ℝ) * ((a : ℝ) / (b : ℝ)) ^ k < (N : ℝ) + (d : ℝ) → k ≤ n₀) ∧
      ((a : ℝ) / (b : ℝ)) ^ m ≤ c₂ * (N : ℝ) ^ (γ / (2 * γ - 1)) ∧
      c₁ * (N : ℝ) ^ (γ / (2 * γ - 1)) ≤ (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m ∧
      (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m ≤ (a : ℝ) * c₂ * (N : ℝ) ^ (γ / (2 * γ - 1)) := by
  intro γ c₁ c₂
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := Nat.one_lt_cast.mpr hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have ha_gt_b : (b : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hab_gt1 : (1 : ℝ) < (a : ℝ) / (b : ℝ) := (one_lt_div hb_pos).mpr ha_gt_b
  have hab_pos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := by linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Rat.cast_pos.mpr hd
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  have hγ_gt1 : 1 < γ := by
    rw [show γ = Real.logb (b : ℝ) (a : ℝ) from rfl, Real.lt_logb_iff_rpow_lt hb_gt1 ha_pos,
      Real.rpow_one]
    exact ha_gt_b
  have hγ_sub_pos : 0 < γ - 1 := by linarith
  have h2γ_pos : 0 < 2 * γ - 1 := by linarith
  have hb_rpow_γ : (b : ℝ) ^ γ = (a : ℝ) := Real.rpow_logb hb_pos hb_gt1.ne' ha_pos
  have hab_eq_b : (a : ℝ) / (b : ℝ) = (b : ℝ) ^ (γ - 1) := by
    rw [Real.rpow_sub hb_pos, hb_rpow_γ, Real.rpow_one]
  set y : ℝ := ((N : ℝ) + (d : ℝ)) / (q : ℝ)
  have hy_ge_ab : (a : ℝ) / (b : ℝ) ≤ y := by
    rw [le_div_iff₀ hq_pos]; linarith
  have hy_gt1 : 1 < y := lt_of_lt_of_le hab_gt1 hy_ge_ab
  have hy_pos : 0 < y := by linarith
  set n₀ : ℕ := Nat.floor (Real.logb ((a : ℝ) / (b : ℝ)) y)
  have hn₀_le : (n₀ : ℝ) ≤ Real.logb ((a : ℝ) / (b : ℝ)) y :=
    Nat.floor_le (Real.logb_nonneg hab_gt1 hy_gt1.le)
  have hn₀_gt : Real.logb ((a : ℝ) / (b : ℝ)) y - 1 < (n₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one (Real.logb ((a : ℝ) / (b : ℝ)) y)]
  have hbn₀_eq : (b : ℝ) ^ ((γ - 1) * (n₀ : ℝ)) = ((a : ℝ) / (b : ℝ)) ^ n₀ := by
    rw [hab_eq_b, ← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
  have hbn₀_upper : (b : ℝ) ^ ((γ - 1) * (n₀ : ℝ)) ≤ (2 / (q : ℝ)) * (N : ℝ) := by
    rw [hbn₀_eq, ← Real.rpow_natCast]
    have h1 : ((a : ℝ) / (b : ℝ)) ^ (n₀ : ℝ) ≤ y := by
      calc ((a : ℝ) / (b : ℝ)) ^ (n₀ : ℝ)
          ≤ ((a : ℝ) / (b : ℝ)) ^ Real.logb ((a : ℝ) / (b : ℝ)) y :=
            Real.rpow_le_rpow_of_exponent_le hab_gt1.le hn₀_le
        _ = y := Real.rpow_logb hab_pos hab_gt1.ne' hy_pos
    have h2 : y ≤ (2 / (q : ℝ)) * (N : ℝ) := by
      simp only [y]; rw [div_le_iff₀ hq_pos]
      have : (2 / (q : ℝ)) * (N : ℝ) * (q : ℝ) = 2 * (N : ℝ) := by field_simp [hq_pos.ne']
      linarith
    exact le_trans h1 h2
  have hbn₀_lower : (N : ℝ) / ((q : ℝ) * (a : ℝ)) ≤ (b : ℝ) ^ ((γ - 1) * (n₀ : ℝ)) := by
    rw [hbn₀_eq, ← Real.rpow_natCast]
    have h1 : y / ((a : ℝ) / (b : ℝ)) < ((a : ℝ) / (b : ℝ)) ^ (n₀ : ℝ) := by
      have hlhs : y / ((a : ℝ) / (b : ℝ)) =
          ((a : ℝ) / (b : ℝ)) ^ (Real.logb ((a : ℝ) / (b : ℝ)) y - 1) := by
        rw [Real.rpow_sub hab_pos, Real.rpow_logb hab_pos hab_gt1.ne' hy_pos, Real.rpow_one]
      rw [hlhs]
      exact Real.rpow_lt_rpow_of_exponent_lt hab_gt1 hn₀_gt
    have h2 : (N : ℝ) / ((q : ℝ) * (a : ℝ)) ≤ y / ((a : ℝ) / (b : ℝ)) := by
      have hba : y / ((a : ℝ) / (b : ℝ)) = ((N : ℝ) + (d : ℝ)) * (b : ℝ) / ((q : ℝ) * (a : ℝ)) := by
        simp only [y]; field_simp [hq_pos.ne', ha_pos.ne', hb_pos.ne']
      rw [hba]
      exact div_le_div_of_nonneg_right (by nlinarith [hb_gt1, hd_pos]) (by positivity)
    exact le_trans h2 h1.le
  set m₀ : ℝ := (Real.logb (b : ℝ) (N : ℝ) + (n₀ : ℝ)) / (2 * γ - 1)
  have hm₀_nn : 0 ≤ m₀ := by
    have : 0 ≤ Real.logb (b : ℝ) (N : ℝ) := Real.logb_nonneg hb_gt1 hNge1
    positivity
  set m : ℕ := Nat.floor m₀
  have hm_le : (m : ℝ) ≤ m₀ := Nat.floor_le hm₀_nn
  have hm_gt : m₀ - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one m₀]
  set B : ℝ := (b : ℝ) ^ ((γ - 1) * m₀)
  have hB_pos : 0 < B := Real.rpow_pos_of_pos hb_pos _
  have hB_pow : B ^ (2 * γ - 1) = (N : ℝ) ^ (γ - 1) * (b : ℝ) ^ ((γ - 1) * (n₀ : ℝ)) := by
    simp only [B, ← Real.rpow_mul hb_pos.le]
    have hexp : (γ - 1) * m₀ * (2 * γ - 1) =
        (γ - 1) * Real.logb (b : ℝ) (N : ℝ) + (γ - 1) * (n₀ : ℝ) := by
      simp only [m₀]
      rw [mul_assoc, div_mul_cancel₀ _ h2γ_pos.ne']
      ring
    rw [hexp, Real.rpow_add hb_pos]
    congr 1
    rw [mul_comm, Real.rpow_mul hb_pos.le, Real.rpow_logb hb_pos hb_gt1.ne' hNpos]
  have hNγ_split : (N : ℝ) ^ γ = (N : ℝ) ^ (γ - 1) * (N : ℝ) := by
    calc (N : ℝ) ^ γ = (N : ℝ) ^ ((γ - 1) + 1) := by congr 1; ring
      _ = (N : ℝ) ^ (γ - 1) * (N : ℝ) := by rw [Real.rpow_add hNpos, Real.rpow_one]
  have hB_upper : B ≤ c₂ * (N : ℝ) ^ (γ / (2 * γ - 1)) := by
    have hpow_le : B ^ (2 * γ - 1) ≤ (2 / (q : ℝ)) * (N : ℝ) ^ γ := by
      rw [hB_pow, hNγ_split]
      have hmul := mul_le_mul_of_nonneg_left hbn₀_upper (Real.rpow_nonneg hNpos.le (γ - 1))
      linarith only [hmul]
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hB_pos.le _) hpow_le
      (by positivity : 0 ≤ 1 / (2 * γ - 1))
    rw [← Real.rpow_mul hB_pos.le, mul_one_div_cancel h2γ_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _),
      ← Real.rpow_mul hNpos.le] at h1
    simpa [c₂, div_eq_mul_inv] using h1
  have hB_lower : c₁ * (N : ℝ) ^ (γ / (2 * γ - 1)) ≤ B := by
    have hpow_ge : (1 / ((q : ℝ) * (a : ℝ))) * (N : ℝ) ^ γ ≤ B ^ (2 * γ - 1) := by
      rw [hB_pow, hNγ_split]
      have hmul := mul_le_mul_of_nonneg_left hbn₀_lower (Real.rpow_nonneg hNpos.le (γ - 1))
      have heq : (1 / ((q : ℝ) * (a : ℝ))) * ((N : ℝ) ^ (γ - 1) * (N : ℝ)) =
          (N : ℝ) ^ (γ - 1) * ((N : ℝ) / ((q : ℝ) * (a : ℝ))) := by ring
      linarith only [hmul, heq]
    have h1 := Real.rpow_le_rpow (by positivity) hpow_ge
      (by positivity : 0 ≤ 1 / (2 * γ - 1))
    rw [← Real.rpow_mul hB_pos.le, mul_one_div_cancel h2γ_pos.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hNpos.le _),
      ← Real.rpow_mul hNpos.le] at h1
    simpa [c₁, div_eq_mul_inv] using h1
  have hratio_m₀ : (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m₀ = B := by
    have hnum : (N : ℝ) * (b : ℝ) ^ n₀ = (b : ℝ) ^ ((2 * γ - 1) * m₀) := by
      have hexp : (2 * γ - 1) * m₀ = Real.logb (b : ℝ) (N : ℝ) + (n₀ : ℝ) := by
        simp only [m₀]; exact mul_div_cancel₀ _ h2γ_pos.ne'
      rw [hexp, Real.rpow_add hb_pos, Real.rpow_logb hb_pos hb_gt1.ne' hNpos, Real.rpow_natCast]
    have hden : (a : ℝ) ^ m₀ = (b : ℝ) ^ (γ * m₀) := by
      rw [← hb_rpow_γ, ← Real.rpow_mul hb_pos.le]
    rw [hnum, hden, ← Real.rpow_sub hb_pos]
    congr 1; ring
  refine ⟨n₀, m, ?_, ?_, ?_, ?_⟩
  · intro k hk
    have h2 : ((a : ℝ) / (b : ℝ)) ^ k < y := by
      simp only [y]; rw [lt_div_iff₀ hq_pos]; linarith only [hk]
    have h3 : (k : ℝ) < Real.logb ((a : ℝ) / (b : ℝ)) y := by
      rw [Real.lt_logb_iff_rpow_lt hab_gt1 hy_pos, Real.rpow_natCast]; exact h2
    have h4 : (k : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by push_cast; linarith only [h3, hn₀_gt]
    have h5 : k < n₀ + 1 := Nat.cast_lt.mp h4
    omega
  · have hab_m_le_B : ((a : ℝ) / (b : ℝ)) ^ m ≤ B := by
      rw [hab_eq_b, ← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le hb_gt1.le
        (mul_le_mul_of_nonneg_left hm_le hγ_sub_pos.le)
    exact le_trans hab_m_le_B hB_upper
  · have hratio_ge_B : B ≤ (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m := by
      rw [← hratio_m₀, ← Real.rpow_natCast (a : ℝ) m]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos ha_pos _)
        (Real.rpow_le_rpow_of_exponent_le (by linarith only [hb_gt1, ha_gt_b]) hm_le)
    exact le_trans hB_lower hratio_ge_B
  · have hratio_le_aB : (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m ≤ (a : ℝ) * B := by
      rw [← hratio_m₀, ← Real.rpow_natCast (a : ℝ) m]
      have hpow_a : (a : ℝ) ^ m₀ ≤ (a : ℝ) * (a : ℝ) ^ (m : ℝ) := by
        calc (a : ℝ) ^ m₀
            ≤ (a : ℝ) ^ ((m : ℝ) + 1) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hb_gt1, ha_gt_b])
                (by linarith only [hm_gt])
          _ = (a : ℝ) * (a : ℝ) ^ (m : ℝ) := by
              rw [Real.rpow_add ha_pos, Real.rpow_one, mul_comm]
      rw [div_le_iff₀ (Real.rpow_pos_of_pos ha_pos _)]
      have hmul : (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m₀ * (a : ℝ) ^ m₀ = (N : ℝ) * (b : ℝ) ^ n₀ :=
        div_mul_cancel₀ _ (Real.rpow_pos_of_pos ha_pos _).ne'
      have hpos_div : 0 ≤ (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m₀ := by positivity
      calc (N : ℝ) * (b : ℝ) ^ n₀
          = (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m₀ * (a : ℝ) ^ m₀ := hmul.symm
        _ ≤ (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m₀ * ((a : ℝ) * (a : ℝ) ^ (m : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_a hpos_div
        _ = (a : ℝ) * ((N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m₀) * (a : ℝ) ^ (m : ℝ) := by ring
    calc (N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m
        ≤ (a : ℝ) * B := hratio_le_aB
      _ ≤ (a : ℝ) * (c₂ * (N : ℝ) ^ (γ / (2 * γ - 1))) :=
          mul_le_mul_of_nonneg_left hB_upper ha_pos.le
      _ = (a : ℝ) * c₂ * (N : ℝ) ^ (γ / (2 * γ - 1)) := by ring

/-- **Theorem 3** (`main.tex:170-175`): for integers `a > b > 1` (generalizing the coprime case)
and fixed rationals `q, d > 0`, if each strictly decreasing gap sequence `L N` (with terms `< N`)
has every term within `< d` of some `q (a / b)^n` (`n ∈ ℤ`), then
`max_σ T(N, σ, L N) = Ω(N ^ (1 + (log_b a - 1) / (2 log_b a - 1)))`. -/
public theorem theorem_three
    {a b : ℕ} (hb : 1 < b) (hab : b < a)
    {q d : ℚ} (hq : 0 < q) (hd : 0 < d)
    (L : ℕ → List ℕ)
    (hL : ∀ N, 1 < N → IsGapSeq (L N) ∧ ∀ s ∈ L N, s < N)
    (happrox : ∀ N, 1 < N → ∀ s ∈ L N,
      ∃ n : ℤ, |(s : ℝ) - (q : ℝ) * ((a : ℝ) / (b : ℝ)) ^ n| < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      C * (N : ℝ) ^ (1 + (Real.logb (b : ℝ) (a : ℝ) - 1) /
        (2 * Real.logb (b : ℝ) (a : ℝ) - 1)) ≤ (worstCaseSwaps N (L N) : ℝ) := by
  obtain ⟨C₀, hC₀, hcor1⟩ := corollary_one
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := Nat.one_lt_cast.mpr hb
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have ha_gt_b : (b : ℝ) < (a : ℝ) := Nat.cast_lt.mpr hab
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hab_gt1 : (1 : ℝ) < (a : ℝ) / (b : ℝ) := (one_lt_div hb_pos).mpr ha_gt_b
  have hq_pos : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
  have hd_pos : (0 : ℝ) < (d : ℝ) := Rat.cast_pos.mpr hd
  set γ : ℝ := Real.logb (b : ℝ) (a : ℝ)
  have hγ_gt1 : 1 < γ := by
    rw [show γ = Real.logb (b : ℝ) (a : ℝ) from rfl, Real.lt_logb_iff_rpow_lt hb_gt1 ha_pos,
      Real.rpow_one]
    exact ha_gt_b
  have h2γ_pos : 0 < 2 * γ - 1 := by linarith
  set q₁ : ℕ := q.num.natAbs
  set q₂ : ℕ := q.den
  have hq₂_pos : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr q.pos
  have hq_eq : (q : ℝ) = (q₁ : ℝ) / (q₂ : ℝ) := by
    have hnum_pos : 0 < q.num := Rat.num_pos.mpr hq
    have hnum_abs : (q₁ : ℤ) = q.num := Int.natAbs_of_nonneg hnum_pos.le
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast hnum_abs.symm
  set c₁ : ℝ := (1 / ((q : ℝ) * (a : ℝ))) ^ (1 / (2 * γ - 1))
  set c₂ : ℝ := (2 / (q : ℝ)) ^ (1 / (2 * γ - 1))
  have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos (by positivity) _
  have hc₂_pos : 0 < c₂ := Real.rpow_pos_of_pos (by positivity) _
  set K : ℝ := (q : ℝ) * c₂ + (d : ℝ) + Real.pi * (d : ℝ) * (q₂ : ℝ) * (a : ℝ) * c₂
  have hK_pos : 0 < K := by positivity
  refine ⟨C₀ / (2 * K), by positivity, ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_nat_rpow_ge (1 / ((q₂ : ℝ) * c₁)) (γ / (2 * γ - 1)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_nat_rpow_ge (2 * (q₂ : ℝ) * (a : ℝ) * c₂)
    ((γ - 1) / (2 * γ - 1)) (by positivity)
  set N₃ : ℕ := Nat.ceil (max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ)))) + 2
  rw [Filter.eventually_atTop]
  refine ⟨max N₃ (max N₁ N₂), fun N hN ↦ ?_⟩
  have hN_gt1 : 1 < N := by
    have : N₃ ≤ N := le_trans (le_max_left _ _) hN
    omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNge1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN_ge_d : (d : ℝ) ≤ (N : ℝ) := by
    have h1 : N₃ ≤ N := le_trans (le_max_left _ _) hN
    have h2 : (d : ℝ) ≤ max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ))) := le_max_left _ _
    have h3 : max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ))) ≤
        (Nat.ceil (max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ)))) : ℝ) := Nat.le_ceil _
    have h4 : (Nat.ceil (max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ)))) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ)))) ≤ N)
    linarith only [h2, h3, h4]
  have hN_ge_qa : (q : ℝ) * ((a : ℝ) / (b : ℝ)) ≤ (N : ℝ) := by
    have h1 : N₃ ≤ N := le_trans (le_max_left _ _) hN
    have h2 : (q : ℝ) * ((a : ℝ) / (b : ℝ)) ≤ max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ))) :=
      le_max_right _ _
    have h3 : max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ))) ≤
        (Nat.ceil (max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ)))) : ℝ) := Nat.le_ceil _
    have h4 : (Nat.ceil (max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ)))) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (by omega : Nat.ceil (max (d : ℝ) ((q : ℝ) * ((a : ℝ) / (b : ℝ)))) ≤ N)
    linarith only [h2, h3, h4]
  obtain ⟨n₀, m, hn₀_max, hm_upper, hrat_lower, hrat_upper⟩ :=
    geom_choose_params hb hab hq hd hN_gt1 hN_ge_d hN_ge_qa
  set r : ℝ := (b : ℝ) ^ n₀ * (q₂ : ℝ) / (a : ℝ) ^ m
  have hr_pos : 0 < r := by positivity
  set x₀ : ℝ := (q : ℝ) * ((a : ℝ) / (b : ℝ)) ^ m + (d : ℝ)
  have hx₀_pos : 0 < x₀ := by positivity
  set α : ℝ := (d : ℝ) * r
  have hα_nn : 0 ≤ α := by positivity
  have hNr_eq : (N : ℝ) * r = (q₂ : ℝ) * ((N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m) := by
    simp only [r]; ring
  have hNr_ge1 : 1 ≤ (N : ℝ) * r := by
    have h1 : (q₂ : ℝ) * (c₁ * (N : ℝ) ^ (γ / (2 * γ - 1))) ≤ (N : ℝ) * r := by
      rw [hNr_eq]; exact mul_le_mul_of_nonneg_left hrat_lower hq₂_pos.le
    have h2 := hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN)
    have h3 : 1 ≤ (q₂ : ℝ) * c₁ * (N : ℝ) ^ (γ / (2 * γ - 1)) := by
      have hpos : 0 < (q₂ : ℝ) * c₁ := by positivity
      have := mul_le_mul_of_nonneg_left h2 hpos.le
      rwa [mul_div_cancel₀ _ hpos.ne'] at this
    linarith only [h1, h3]
  have hr_le_half : r ≤ 1 / 2 := by
    have h1 : (N : ℝ) * r ≤ (q₂ : ℝ) * (a : ℝ) * c₂ * (N : ℝ) ^ (γ / (2 * γ - 1)) := by
      rw [hNr_eq]
      have := mul_le_mul_of_nonneg_left hrat_upper hq₂_pos.le
      linarith only [this]
    have h2 := hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
    have hsplit : (N : ℝ) ^ ((γ - 1) / (2 * γ - 1)) * (N : ℝ) ^ (γ / (2 * γ - 1)) = (N : ℝ) := by
      rw [← Real.rpow_add hNpos]
      have hexp : (γ - 1) / (2 * γ - 1) + γ / (2 * γ - 1) = 1 := by
        rw [← add_div, show (γ - 1) + γ = 2 * γ - 1 by ring, div_self h2γ_pos.ne']
      rw [hexp, Real.rpow_one]
    have h3 : 2 * ((q₂ : ℝ) * (a : ℝ) * c₂ * (N : ℝ) ^ (γ / (2 * γ - 1))) ≤ (N : ℝ) := by
      calc 2 * ((q₂ : ℝ) * (a : ℝ) * c₂ * (N : ℝ) ^ (γ / (2 * γ - 1)))
          = (2 * (q₂ : ℝ) * (a : ℝ) * c₂) * (N : ℝ) ^ (γ / (2 * γ - 1)) := by ring
        _ ≤ (N : ℝ) ^ ((γ - 1) / (2 * γ - 1)) * (N : ℝ) ^ (γ / (2 * γ - 1)) :=
            mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hNpos.le _)
        _ = N := hsplit
    have h4 : 2 * ((N : ℝ) * r) ≤ (N : ℝ) := by linarith only [h1, h3]
    nlinarith only [h4, hNpos]
  have hr_dist : (1 : ℝ) / N ≤ distToInt r := by
    rw [distToInt_eq_self hr_pos.le hr_le_half, div_le_iff₀ hNpos]
    linarith only [hNr_ge1]
  have happrox_s : ∀ s ∈ L N, x₀ ≤ (s : ℝ) → distToInt ((s : ℝ) * r) ≤ α := by
    intro s hs hs_ge
    obtain ⟨n, hn⟩ := happrox N hN_gt1 s hs
    have hs_lt_N : (s : ℝ) < (N : ℝ) := Nat.cast_lt.mpr ((hL N hN_gt1).2 s hs)
    have hn_gt_m : (m : ℤ) < n := by
      have h1 : (q : ℝ) * ((a : ℝ) / (b : ℝ)) ^ (m : ℤ) < (q : ℝ) * ((a : ℝ) / (b : ℝ)) ^ n := by
        rw [zpow_natCast]
        have hlt := (abs_lt.mp hn).2
        linarith only [hs_ge, hlt]
      exact (zpow_lt_zpow_iff_right₀ hab_gt1).mp (lt_of_mul_lt_mul_left h1 hq_pos.le)
    have hn_nonneg : 0 ≤ n := le_trans (Int.natCast_nonneg m) (le_of_lt hn_gt_m)
    set k : ℕ := n.toNat
    have hk_eq : (k : ℤ) = n := Int.toNat_of_nonneg hn_nonneg
    have hm_le_k : m ≤ k := by omega
    have hk_le_n₀ : k ≤ n₀ := by
      apply hn₀_max k
      have hgt := (abs_lt.mp hn).1
      rw [← hk_eq, zpow_natCast] at hgt
      linarith only [hgt, hs_lt_N]
    have hint : (q : ℝ) * ((a : ℝ) / (b : ℝ)) ^ n * r =
        ((q₁ * a ^ (k - m) * b ^ (n₀ - k) : ℕ) : ℝ) := by
      rw [← hk_eq, zpow_natCast, hq_eq]
      simp only [r, div_pow, Nat.cast_mul, Nat.cast_pow]
      have ha_split : (a : ℝ) ^ k = (a : ℝ) ^ (k - m) * (a : ℝ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hm_le_k]
      have hb_split : (b : ℝ) ^ n₀ = (b : ℝ) ^ (n₀ - k) * (b : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hk_le_n₀]
      rw [ha_split, hb_split]
      field_simp [hq₂_pos.ne', pow_ne_zero k hb_pos.ne', pow_ne_zero m ha_pos.ne']
    calc distToInt ((s : ℝ) * r)
        ≤ |(s : ℝ) * r - ((q₁ * a ^ (k - m) * b ^ (n₀ - k) : ℕ) : ℤ)| :=
          distToInt_le_abs_sub_int _ _
      _ = |((s : ℝ) - (q : ℝ) * ((a : ℝ) / (b : ℝ)) ^ n) * r| := by
          rw [Int.cast_natCast, ← hint, sub_mul]
      _ = |(s : ℝ) - (q : ℝ) * ((a : ℝ) / (b : ℝ)) ^ n| * r := by
          rw [abs_mul, abs_of_pos hr_pos]
      _ ≤ (d : ℝ) * r := mul_le_mul_of_nonneg_right hn.le hr_pos.le
  obtain ⟨σ, hσ⟩ := hcor1 N hN_gt1 (L N) (hL N hN_gt1).1 r x₀ α hr_dist hx₀_pos hα_nn happrox_s
  have hworst : (shellsortSwaps N σ (L N) : ℝ) ≤ (worstCaseSwaps N (L N) : ℝ) :=
    Nat.cast_le.mpr (shellsortSwaps_le_worstCaseSwaps N σ (L N))
  have hpow_ge1 : (1 : ℝ) ≤ (N : ℝ) ^ (γ / (2 * γ - 1)) :=
    Real.one_le_rpow hNge1 (by positivity)
  have hden_le : x₀ + Real.pi * α * (N : ℝ) ≤ K * (N : ℝ) ^ (γ / (2 * γ - 1)) := by
    have h1 : (q : ℝ) * ((a : ℝ) / (b : ℝ)) ^ m ≤
        (q : ℝ) * c₂ * (N : ℝ) ^ (γ / (2 * γ - 1)) := by
      have := mul_le_mul_of_nonneg_left hm_upper hq_pos.le
      linarith only [this]
    have h2 : (d : ℝ) ≤ (d : ℝ) * (N : ℝ) ^ (γ / (2 * γ - 1)) := by
      nlinarith only [hd_pos, hpow_ge1]
    have h3 : Real.pi * α * (N : ℝ) ≤
        Real.pi * (d : ℝ) * (q₂ : ℝ) * (a : ℝ) * c₂ * (N : ℝ) ^ (γ / (2 * γ - 1)) := by
      have heq : Real.pi * α * (N : ℝ) =
          Real.pi * (d : ℝ) * (q₂ : ℝ) * ((N : ℝ) * (b : ℝ) ^ n₀ / (a : ℝ) ^ m) := by
        simp only [α, r]; ring
      rw [heq]
      have hcoef : 0 ≤ Real.pi * (d : ℝ) * (q₂ : ℝ) := by positivity
      have := mul_le_mul_of_nonneg_left hrat_upper hcoef
      linarith only [this]
    simp only [x₀, K]
    linarith only [h1, h2, h3]
  have hden_pos : 0 < 2 * (x₀ + Real.pi * α * (N : ℝ)) := by positivity
  have hpow_div : (N : ℝ) ^ 2 / (N : ℝ) ^ (γ / (2 * γ - 1)) =
      (N : ℝ) ^ (1 + (γ - 1) / (2 * γ - 1)) := by
    rw [show (N : ℝ) ^ (2 : ℕ) = (N : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast (N : ℝ) 2).symm,
      ← Real.rpow_sub hNpos]
    congr 1
    field_simp [h2γ_pos.ne']
    ring
  calc C₀ / (2 * K) * (N : ℝ) ^ (1 + (γ - 1) / (2 * γ - 1))
      = C₀ * (N : ℝ) ^ 2 / (2 * (K * (N : ℝ) ^ (γ / (2 * γ - 1)))) := by
        rw [← hpow_div]
        have hne : (N : ℝ) ^ (γ / (2 * γ - 1)) ≠ 0 := (Real.rpow_pos_of_pos hNpos _).ne'
        field_simp [hK_pos.ne', hne]
    _ ≤ C₀ * (N : ℝ) ^ 2 / (2 * (x₀ + Real.pi * α * (N : ℝ))) :=
        div_le_div_of_nonneg_left (by positivity) hden_pos (by linarith only [hden_le])
    _ ≤ (shellsortSwaps N σ (L N) : ℝ) := hσ
    _ ≤ (worstCaseSwaps N (L N) : ℝ) := hworst

/-! ### Application to Tokuda's Gap Sequence (`main.tex:19, 26, 181`) -/

/-- The `k`-th term `⌊(9 * (9 / 4)^k - 4) / 5⌋` of Tokuda's gap sequence (`main.tex:26`). -/
public noncomputable def tokudaTerm (k : ℕ) : ℕ :=
  Nat.floor ((9 * ((9 : ℝ) / 4) ^ k - 4) / 5)

/-- Tokuda's strictly decreasing gap sequence of terms `< N`. -/
public noncomputable def tokudaSeq (N : ℕ) : List ℕ :=
  ((List.range N).map tokudaTerm).filter (· < N) |>.reverse

private theorem tokudaTerm_zero : tokudaTerm 0 = 1 := by
  unfold tokudaTerm
  norm_num

private theorem tokudaTerm_strictMono : StrictMono tokudaTerm := by
  refine strictMono_nat_of_lt_succ (fun k ↦ ?_)
  unfold tokudaTerm
  have h1 : (1 : ℝ) ≤ ((9 : ℝ) / 4) ^ k := one_le_pow₀ (by norm_num)
  have hstep : (9 * ((9 : ℝ) / 4) ^ k - 4) / 5 + 1 ≤
      (9 * ((9 : ℝ) / 4) ^ (k + 1) - 4) / 5 := by
    rw [pow_succ]
    linarith
  have hnn : 0 ≤ (9 * ((9 : ℝ) / 4) ^ k - 4) / 5 := by linarith
  have hlt : (Nat.floor ((9 * ((9 : ℝ) / 4) ^ k - 4) / 5) : ℝ) + 1 ≤
      (9 * ((9 : ℝ) / 4) ^ (k + 1) - 4) / 5 := by
    linarith [Nat.floor_le hnn]
  exact Nat.lt_of_succ_le (Nat.le_floor (by exact_mod_cast hlt))

/-- For `N > 1`, `tokudaSeq N` is a strictly decreasing gap sequence with all terms `< N`. -/
public theorem tokudaSeq_isGapSeq {N : ℕ} (hN : 1 < N) :
    IsGapSeq (tokudaSeq N) ∧ ∀ s ∈ tokudaSeq N, s < N := by
  have hlt_range : ∀ s ∈ ((List.range N).map tokudaTerm).filter (· < N), s < N := by
    intro s hs
    exact of_decide_eq_true (List.mem_filter.mp hs).2
  have hlt_all : ∀ s ∈ tokudaSeq N, s < N := by
    intro s hs
    exact hlt_range s (List.mem_reverse.mp hs)
  have hpair_lt : (((List.range N).map tokudaTerm).filter (· < N)).Pairwise (· < ·) := by
    apply List.Pairwise.filter
    rw [List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun h ↦ tokudaTerm_strictMono h)
  have hpair_gt : (tokudaSeq N).Pairwise (· > ·) := by
    unfold tokudaSeq
    rw [List.pairwise_reverse]
    exact hpair_lt
  have hhead : (((List.range N).map tokudaTerm).filter (· < N)).head? = some 1 := by
    cases hN_eq : N with
    | zero => omega
    | succ m =>
      have hm : 0 < m := by omega
      rw [List.range_eq_range', List.range'_succ, List.map_cons, tokudaTerm_zero,
        List.filter_cons_of_pos (by simp [hm])]
      rfl
  have hlast : (tokudaSeq N).getLast? = some 1 := by
    unfold tokudaSeq
    rw [List.getLast?_reverse, hhead]
  exact ⟨IsGapSeq.mk hpair_gt hlast, hlt_all⟩

/-- **Tokuda's sequence lower bound** (`main.tex:19, 181`): worst-case Shellsort time complexity
using Tokuda's gap sequence is `Ω(N ^ 1.26)`. -/
public theorem tokuda_worstCase_lower_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      C * (N : ℝ) ^ ((126 : ℝ) / 100) ≤ (worstCaseSwaps N (tokudaSeq N) : ℝ) := by
  have happrox : ∀ N, 1 < N → ∀ s ∈ tokudaSeq N,
      ∃ n : ℤ, |(s : ℝ) - ((9 / 5 : ℚ) : ℝ) * ((9 : ℝ) / (4 : ℝ)) ^ n| < ((2 : ℚ) : ℝ) := by
    intro N _ s hs
    have hmem : s ∈ ((List.range N).map tokudaTerm).filter (· < N) := List.mem_reverse.mp hs
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hmem).1
    refine ⟨(k : ℤ), ?_⟩
    rw [zpow_natCast]
    unfold tokudaTerm
    have harg_nn : 0 ≤ (9 * ((9 : ℝ) / 4) ^ k - 4) / 5 := by
      have : (1 : ℝ) ≤ ((9 : ℝ) / 4) ^ k := one_le_pow₀ (by norm_num)
      linarith
    have hfl_le : (Nat.floor ((9 * ((9 : ℝ) / 4) ^ k - 4) / 5) : ℝ) ≤
        (9 * ((9 : ℝ) / 4) ^ k - 4) / 5 := Nat.floor_le harg_nn
    have hfl_gt : (9 * ((9 : ℝ) / 4) ^ k - 4) / 5 - 1 <
        (Nat.floor ((9 * ((9 : ℝ) / 4) ^ k - 4) / 5) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((9 * ((9 : ℝ) / 4) ^ k - 4) / 5)]
    rw [abs_lt]
    norm_num
    constructor <;> linarith
  obtain ⟨C, hC, hev⟩ := theorem_three (a := 9) (b := 4) (by norm_num) (by norm_num)
    (q := 9 / 5) (d := 2) (by norm_num) (by norm_num) tokudaSeq
    (fun N hN ↦ tokudaSeq_isGapSeq hN) happrox
  have hexp_le : (126 : ℝ) / 100 ≤
      1 + (Real.logb (4 : ℝ) (9 : ℝ) - 1) / (2 * Real.logb (4 : ℝ) (9 : ℝ) - 1) := by
    set γ := Real.logb (4 : ℝ) (9 : ℝ)
    have hγ_gt : (158 : ℝ) / 100 < γ := by
      rw [show γ = Real.logb (4 : ℝ) (9 : ℝ) from rfl,
        Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
      have hpow_lt : (4 : ℝ) ^ (158 : ℕ) < (9 : ℝ) ^ (100 : ℕ) := by norm_num
      have hrpow_eq : ((4 : ℝ) ^ ((158 : ℝ) / 100)) ^ (100 : ℕ) = (4 : ℝ) ^ (158 : ℕ) := by
        rw [← Real.rpow_natCast ((4 : ℝ) ^ _), ← Real.rpow_mul (by norm_num),
          show ((158 : ℝ) / 100) * (100 : ℕ) = (158 : ℕ) by norm_num, Real.rpow_natCast]
      by_contra hge
      push Not at hge
      have h100 : (9 : ℝ) ^ (100 : ℕ) ≤ ((4 : ℝ) ^ ((158 : ℝ) / 100)) ^ (100 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hge 100
      linarith
    have h2γ_pos : 0 < 2 * γ - 1 := by linarith
    have hsub : (26 : ℝ) / 100 ≤ (γ - 1) / (2 * γ - 1) := by
      rw [le_div_iff₀ h2γ_pos]
      linarith
    linarith
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with N hN hN1
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  calc C * (N : ℝ) ^ ((126 : ℝ) / 100)
      ≤ C * (N : ℝ) ^ (1 + (Real.logb (4 : ℝ) (9 : ℝ) - 1) /
          (2 * Real.logb (4 : ℝ) (9 : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hNge1 hexp_le) hC.le
    _ ≤ (worstCaseSwaps N (tokudaSeq N) : ℝ) := hN

end Papers.arxiv_2607_08997

end
