module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shihan Kanungo, "Classifying Groups of
   Certain Orders", arXiv:2606.25230 (v1), https://arxiv.org/abs/2606.25230. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Finite.GroupEnumeration
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ClassicalPNT
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Papers.arxiv_2606_25230.HolderFormula
import Papers.arxiv_2606_25230.SquarefreeSieves

/-!
# Squarefree Group Enumeration Asymptotics and Surjectivity Conjecture

This module formalizes the remaining results of Section 7 of *Classifying Groups of Certain
Orders* by Shihan Kanungo (`arXiv:2606.25230v1`, lines 560–573):

1. **Erdős–Murty–Murty Theorem**: along the filter `squarefreeAtTop` of squarefree natural numbers
   tending to infinity,
   $$\limsup_{\substack{n \to \infty \\ n\text{ squarefree}}} \frac{\log f(n)}{\log n} = 1,$$
   proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
   by combining Hölder's 1895 formula (`numGroups_eq_holderFormula`) with the sieve and prime
   counting bounds from `Papers.arxiv_2606_25230.SquarefreeSieves`.
2. **Group Enumeration Surjectivity Conjecture & Small Squarefree Realizations**: the implication
   from surjectivity of `Group.numGroups` on squarefree integers to
   `Group.EnumerationSurjectiveConjecture`, together with explicit squarefree realizations of
   `Group.numGroups n = m` for `m ∈ {1, 2, 3, 4, 5, 6}` (`n = 1, 6, 609, 30, 273, 42`).

## Main declarations

- `Papers.arxiv_2606_25230.squarefreeAtTop`, `Papers.arxiv_2606_25230.squarefreeAtTop_neBot`:
  filter of squarefree natural numbers tending to infinity and its non-triviality.
- `Papers.arxiv_2606_25230.erdosMurtyMurtyLimsup`,
  `Papers.arxiv_2606_25230.erdosMurtyMurty_limsup_le_one`,
  `Papers.arxiv_2606_25230.one_le_erdosMurtyMurty_limsup`,
  `Papers.arxiv_2606_25230.erdosMurtyMurty_limsup_eq_one`: the Erdős–Murty–Murty limit superior
  theorem `limsup_{n → ∞, n squarefree} log f(n) / log n = 1`.
- `Papers.arxiv_2606_25230.SquarefreeEnumerationSurjective`,
  `Papers.arxiv_2606_25230.enumerationSurjectiveConjecture_of_squarefree`: the squarefree group
  enumeration surjectivity statement and its implication for
  `Group.EnumerationSurjectiveConjecture`.
- `Papers.arxiv_2606_25230.exists_squarefree_numGroups_eq_one`,
  `Papers.arxiv_2606_25230.exists_squarefree_numGroups_eq_two`,
  `Papers.arxiv_2606_25230.exists_squarefree_numGroups_eq_three`,
  `Papers.arxiv_2606_25230.exists_squarefree_numGroups_eq_four`,
  `Papers.arxiv_2606_25230.exists_squarefree_numGroups_eq_five`,
  `Papers.arxiv_2606_25230.exists_squarefree_numGroups_eq_six`: concrete squarefree witnesses
  for `Group.numGroups n = 1, 2, 3, 4, 5, 6`.

## Source correspondence

- `groups.tex` Section 7
  (`\section{Further Results and Conjectures}`, lines 560–573): the Erdős–Murty–Murty theorem
  `M = 1` and the group enumeration surjectivity conjecture (`\begin{conj}`, lines 566–572).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2606_25230

/-! ### Filter of Squarefree Integers and Erdős–Murty–Murty Upper Bound -/

/-- The filter of squarefree natural numbers tending to infinity (`groups.tex`, lines 560–562). -/
@[expose] def squarefreeAtTop : Filter ℕ :=
  Filter.atTop ⊓ Filter.principal {n : ℕ | Squarefree n}

/-- Definitional unfolding of `squarefreeAtTop`. -/
theorem squarefreeAtTop_def :
    squarefreeAtTop = Filter.atTop ⊓ Filter.principal {n : ℕ | Squarefree n} :=
  rfl

/-- There are arbitrarily large squarefree natural numbers, so `squarefreeAtTop` is `NeBot`. -/
instance squarefreeAtTop_neBot : squarefreeAtTop.NeBot := by
  rw [squarefreeAtTop_def, Filter.inf_principal_neBot_iff]
  intro s hs
  obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.mp hs
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes (N + 1)
  exact ⟨p, hN p (by omega), hp.squarefree⟩

/-- The limit superior `M := limsup_{n → ∞, n squarefree} log f(n) / log n`
(`groups.tex`, lines 560–562). -/
@[expose] noncomputable def erdosMurtyMurtyLimsup : ℝ :=
  Filter.limsup
    (fun n : ℕ ↦ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ)) squarefreeAtTop

/-- Definitional unfolding of `erdosMurtyMurtyLimsup`. -/
theorem erdosMurtyMurtyLimsup_def :
    erdosMurtyMurtyLimsup = Filter.limsup
      (fun n : ℕ ↦ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ)) squarefreeAtTop :=
  rfl

/-- For every squarefree `n ≥ 2`, `0 ≤ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ) ≤ 1`. -/
private lemma log_numGroups_div_log_mem_Icc {n : ℕ} (hsq : Squarefree n) (hn : 2 ≤ n) :
    0 ≤ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ) ∧
      Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ) ≤ 1 := by
  have hn1 : 1 < n := by omega
  have hf_pos : 1 ≤ Group.numGroups n := Group.numGroups_pos_iff.mpr (by omega)
  have hf_lt : Group.numGroups n < n := numGroups_lt_self_of_squarefree hsq hn1
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hlogf_nn : 0 ≤ Real.log (Group.numGroups n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hf_pos)
  have hlogf_le : Real.log (Group.numGroups n : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by exact_mod_cast hf_pos) (by exact_mod_cast hf_lt.le)
  exact ⟨div_nonneg hlogf_nn hlogn_pos.le, (div_le_one hlogn_pos).mpr hlogf_le⟩

/-- Upper bound `erdosMurtyMurtyLimsup ≤ 1` from `f(n) < n` for squarefree `n > 1`
(`groups.tex`, lines 556 and 561). -/
theorem erdosMurtyMurty_limsup_le_one : erdosMurtyMurtyLimsup ≤ 1 := by
  rw [erdosMurtyMurtyLimsup_def]
  have hev : ∀ᶠ n : ℕ in squarefreeAtTop,
      Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ) ≤ 1 := by
    rw [squarefreeAtTop_def, Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn hsq
    exact (log_numGroups_div_log_mem_Icc hsq hn).2
  have hcobdd : Filter.IsCoboundedUnder (· ≤ ·) squarefreeAtTop
      (fun n : ℕ ↦ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ)) := by
    refine Filter.IsBoundedUnder.isCoboundedUnder_le ⟨0, ?_⟩
    rw [Filter.eventually_map, squarefreeAtTop_def, Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn hsq
    exact (log_numGroups_div_log_mem_Icc hsq hn).1
  exact Filter.limsup_le_of_le hcobdd hev

/-- Reduction of `1 ≤ erdosMurtyMurtyLimsup` to finding arbitrarily large squarefree `n` with
`1 - ε ≤ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ)` for every `ε ∈ (0, 1 / 4)`. -/
private lemma one_le_erdosMurtyMurty_limsup_of_exists
    (hex : ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ N : ℕ,
      ∃ n : ℕ, N ≤ n ∧ Squarefree n ∧
        1 - ε ≤ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ)) :
    1 ≤ erdosMurtyMurtyLimsup := by
  rw [erdosMurtyMurtyLimsup_def]
  have hbdd : Filter.IsBoundedUnder (· ≤ ·) squarefreeAtTop
      (fun n : ℕ ↦ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ)) := by
    refine ⟨1, ?_⟩
    rw [Filter.eventually_map, squarefreeAtTop_def, Filter.eventually_inf_principal]
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn hsq
    exact (log_numGroups_div_log_mem_Icc hsq hn).2
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  set ε : ℝ := min (1 - r) (1 / 8)
  have hε_pos : 0 < ε := lt_min (sub_pos.mpr hr) (by norm_num)
  have hε_lt : ε < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr_le : r ≤ 1 - ε := by have : ε ≤ 1 - r := min_le_left _ _; linarith
  have hfreq : ∃ᶠ n : ℕ in squarefreeAtTop,
      r ≤ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ) := by
    rw [squarefreeAtTop_def, Filter.frequently_inf_principal, Filter.frequently_atTop]
    intro N
    obtain ⟨n, hNn, hsq, hbound⟩ := hex ε hε_pos hε_lt N
    exact ⟨n, hNn, hsq, hr_le.trans hbound⟩
  exact Filter.le_limsup_of_frequently_le hfreq hbdd

/-! ### Erdős–Murty–Murty Lower Bound and Main Limit Superior Theorem -/

private lemma exists_alpha_param {ε : ℝ} (hε0 : 0 < ε) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 / 4 ∧ α < 1 ∧
      (2 ^ 16 * (16 / 9 : ℝ) * 18 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * α) ≤ ε / 16 := by
  let C₀ : ℝ := Nat.divisorRpowBoundConst (1 / 10)
  have hC₀ : 0 < C₀ := Nat.divisorRpowBoundConst_pos (by norm_num)
  let K_α : ℝ := 2 ^ 16 * (16 / 9 : ℝ) * 18 * C₀ ^ 3
  have hK_α : 0 < K_α := by positivity
  let α : ℝ := min (1 / 4 : ℝ) (ε / (16 * K_α))
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have hα_le : α ≤ 1 / 4 := min_le_left _ _
  have hαK : K_α * α ≤ ε / 16 := by
    have h1 : α ≤ ε / (16 * K_α) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity : 0 < 16 * K_α)).mp h1
    linarith
  exact ⟨α, hα0, hα_le, by linarith, by simpa [K_α, C₀] using hαK⟩

private lemma exists_PB_params {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∃ P₀ B₀ : ℕ, 10 ≤ P₀ ∧ 36 / (P₀ : ℝ) ≤ ε / 16 ∧
      10 ≤ B₀ ∧ 36 * (P₀ : ℝ) / (B₀ : ℝ) ≤ ε / 16 ∧ 2 * (P₀ : ℝ) ≤ (B₀ : ℝ) := by
  let P₀ : ℕ := max 10 (Nat.ceil (36 * 16 / ε) + 1)
  have hP₀_ge10 : 10 ≤ P₀ := le_max_left _ _
  have hP₀_pos : (0 : ℝ) < (P₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hP₀_bound : 36 / (P₀ : ℝ) ≤ ε / 16 := by
    have h1 : 36 * 16 / ε ≤ (P₀ : ℝ) := by
      have hceil : 36 * 16 / ε ≤ (Nat.ceil (36 * 16 / ε) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (36 * 16 / ε) + 1 ≤ P₀ := le_max_right _ _
      have hmax : ((Nat.ceil (36 * 16 / ε) + 1 : ℕ) : ℝ) ≤ (P₀ : ℝ) := by exact_mod_cast hle
      push_cast at hmax; linarith
    have h2 : 36 * 16 ≤ (P₀ : ℝ) * ε := (div_le_iff₀ hε0).mp h1
    rw [div_le_div_iff₀ hP₀_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  let B₀ : ℕ := max 10 (Nat.ceil (36 * 16 * (P₀ : ℝ) / ε) + 1)
  have hB₀_ge10 : 10 ≤ B₀ := le_max_left _ _
  have hB₀_pos : (0 : ℝ) < (B₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hB₀_bound : 36 * (P₀ : ℝ) / (B₀ : ℝ) ≤ ε / 16 := by
    have h1 : 36 * 16 * (P₀ : ℝ) / ε ≤ (B₀ : ℝ) := by
      have hceil : 36 * 16 * (P₀ : ℝ) / ε ≤ (Nat.ceil (36 * 16 * (P₀ : ℝ) / ε) : ℝ) := Nat.le_ceil _
      have hle : Nat.ceil (36 * 16 * (P₀ : ℝ) / ε) + 1 ≤ B₀ := le_max_right _ _
      have hmax : ((Nat.ceil (36 * 16 * (P₀ : ℝ) / ε) + 1 : ℕ) : ℝ) ≤ (B₀ : ℝ) := by
        exact_mod_cast hle
      push_cast at hmax; linarith
    have h2 : 36 * 16 * (P₀ : ℝ) ≤ (B₀ : ℝ) * ε := (div_le_iff₀ hε0).mp h1
    rw [div_le_div_iff₀ hB₀_pos (by norm_num : (0 : ℝ) < 16)]; linarith
  have h2PB : 2 * (P₀ : ℝ) ≤ (B₀ : ℝ) := by
    have hmul : 36 * (P₀ : ℝ) ≤ (ε / 16) * (B₀ : ℝ) := (div_le_iff₀ hB₀_pos).mp hB₀_bound
    nlinarith
  exact ⟨P₀, B₀, hP₀_ge10, hP₀_bound, hB₀_ge10, hB₀_bound, h2PB⟩

private lemma exists_X_big_ge (A₁ A₂ A₃ A₄ A₅ A₆ A₇ : ℝ) :
    ∃ X : ℝ, A₁ ≤ X ∧ A₂ ≤ X ∧ A₃ ≤ X ∧ A₄ ≤ X ∧ A₅ ≤ X ∧ A₆ ≤ X ∧ A₇ ≤ X := by
  refine ⟨max A₁ (max A₂ (max A₃ (max A₄ (max A₅ (max A₆ A₇))))), ?_⟩
  refine ⟨le_max_left _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))

private lemma rpow_fourth_le_of_PB {P B X : ℝ} (hP : 10 ≤ P) (h2PB : 2 * P ≤ B)
    (hX : (P * B + 4) ^ 2 + P ^ 4 + 16 ≤ X) : P + 4 ≤ X ^ (1 / 4 : ℝ) := by
  have hB : 0 ≤ B := by linarith only [hP, h2PB]
  have hp4_le : (P + 4) ^ 4 ≤ X := by
    have h1 : (P + 4) ^ 2 ≤ 2 * P ^ 2 := by nlinarith only [hP]
    have h2 : (P + 4) ^ 4 ≤ 4 * P ^ 4 := by nlinarith only [h1, sq_nonneg P]
    have hP2_B : 2 * P ^ 2 ≤ P * B := by nlinarith only [hP, h2PB]
    have h3 : 4 * P ^ 4 ≤ (P * B) ^ 2 := by nlinarith only [hP2_B, sq_nonneg P]
    have h4 : (P * B) ^ 2 ≤ (P * B + 4) ^ 2 := by nlinarith only [hP, hB]
    linarith only [h2, h3, h4, hX, sq_nonneg (P ^ 2)]
  calc P + 4 = ((P + 4) ^ 4) ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast (P + 4) 4, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ X ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hp4_le (by norm_num)

private lemma rpow_half_le_of_PB {P B X : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B)
    (hX : (P * B + 4) ^ 2 + P ^ 4 + 16 ≤ X) : P * B + 4 ≤ X ^ (1 / 2 : ℝ) := by
  have hsq_le : (P * B + 4) ^ 2 ≤ X := by linarith only [hX, sq_nonneg (P ^ 2)]
  calc P * B + 4 = ((P * B + 4) ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
    _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hsq_le (by norm_num)

private lemma rpow_one_sub_alpha_small {ε α X : ℝ} (hε0 : 0 < ε) (hα0 : 0 < α) (hX_pos : 0 < X)
    (hX : ((32 * Real.log 4 + 4) / ε) ^ (1 / α) + 16 ≤ X) :
    (32 * Real.log 4 + 4) * X ^ (1 - α) ≤ ε * X := by
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hB_pos : 0 < (32 * Real.log 4 + 4) / ε := by positivity
  have h1 : ((32 * Real.log 4 + 4) / ε) ^ (1 / α) ≤ X := by linarith only [hX]
  have h2 : (32 * Real.log 4 + 4) / ε ≤ X ^ α := by
    calc (32 * Real.log 4 + 4) / ε = (((32 * Real.log 4 + 4) / ε) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul hB_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
      _ ≤ X ^ α := Real.rpow_le_rpow (by positivity) h1 hα0.le
  have h3 : 32 * Real.log 4 + 4 ≤ ε * X ^ α := by
    have h2' := (div_le_iff₀ hε0).mp h2
    linarith only [h2']
  have hsplit : X = X ^ (1 - α) * X ^ α := by
    rw [← Real.rpow_add hX_pos, sub_add_cancel, Real.rpow_one]
  calc (32 * Real.log 4 + 4) * X ^ (1 - α)
      ≤ (ε * X ^ α) * X ^ (1 - α) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le _)
    _ = ε * (X ^ (1 - α) * X ^ α) := by ring
    _ = ε * X := by rw [← hsplit]

private lemma rpow_three_fourths_small {ε X : ℝ} (hε0 : 0 < ε) (hX_pos : 0 < X)
    (hlogX_pos : 0 < Real.log X) (hX : (256 / ε) ^ 8 + 16 ≤ X) :
    2 * X ^ (3 / 4 : ℝ) ≤ (ε / 16) * (X / Real.log X) := by
  have hlog_le : Real.log X ≤ 8 * X ^ (1 / 8 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos (1 / 8 : ℝ))
    rw [Real.log_rpow hX_pos] at h1
    linarith only [h1]
  have h1 : (256 / ε) ^ 8 ≤ X := by linarith only [hX]
  have h2 : 256 / ε ≤ X ^ (1 / 8 : ℝ) := by
    calc 256 / ε = ((256 / ε) ^ 8) ^ (1 / 8 : ℝ) := by
          rw [← Real.rpow_natCast (256 / ε) 8, ← Real.rpow_mul (by positivity)]; norm_num
      _ ≤ X ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have h3 : 256 ≤ ε * X ^ (1 / 8 : ℝ) := by
    have h2' := (div_le_iff₀ hε0).mp h2
    linarith only [h2']
  have hsplit : X = X ^ (7 / 8 : ℝ) * X ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hX_pos]; norm_num
  have hsplit34 : X ^ (7 / 8 : ℝ) = X ^ (3 / 4 : ℝ) * X ^ (1 / 8 : ℝ) := by
    rw [← Real.rpow_add hX_pos]; norm_num
  have h256 : 256 * X ^ (7 / 8 : ℝ) ≤ ε * (X ^ (7 / 8 : ℝ) * X ^ (1 / 8 : ℝ)) := by
    have := mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hX_pos.le (7 / 8 : ℝ))
    linarith only [this]
  rw [← mul_div_assoc, le_div_iff₀ hlogX_pos]
  calc 2 * X ^ (3 / 4 : ℝ) * Real.log X
      ≤ 2 * X ^ (3 / 4 : ℝ) * (8 * X ^ (1 / 8 : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = 16 * X ^ (7 / 8 : ℝ) := by rw [hsplit34]; ring
    _ ≤ (ε / 16) * (X ^ (7 / 8 : ℝ) * X ^ (1 / 8 : ℝ)) := by linarith only [h256]
    _ = (ε / 16) * X := by rw [← hsplit]

/-- Parameter selection and asymptotic threshold `X_big` for the Erdős–Murty–Murty lower bound
construction at tolerance `ε ∈ (0, 1 / 4)` and target lower bound `N : ℕ`. -/
private lemma exists_erdosMurtyMurty_params {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (N : ℕ) :
    ∃ (α : ℝ) (P₀ B₀ : ℕ) (X_big : ℝ),
      0 < α ∧ α ≤ 1 / 4 ∧ α < 1 ∧
      (2 ^ 16 * (16 / 9 : ℝ) * 18 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * α) ≤ ε / 16 ∧
      10 ≤ P₀ ∧ 36 / (P₀ : ℝ) ≤ ε / 16 ∧
      10 ≤ B₀ ∧ 36 * (P₀ : ℝ) / (B₀ : ℝ) ≤ ε / 16 ∧
      16 ≤ X_big ∧
      (3 / 4 : ℝ) * (X_big / Real.log X_big) ≤
        (((Finset.Ioc ⌊X_big ^ (1 - α)⌋₊ ⌊X_big⌋₊).filter Nat.Prime).card : ℝ) ∧
      (8 / ε) * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ)) + 4 ≤ Real.log X_big ∧
      1 / α ≤ Real.log X_big ∧
      2 ≤ X_big ^ α ∧
      (P₀ : ℝ) + 4 ≤ X_big ^ (1 / 4 : ℝ) ∧
      (P₀ : ℝ) * (B₀ : ℝ) + 4 ≤ X_big ^ (1 / 2 : ℝ) ∧
      (32 * Real.log 4 + 4) * X_big ^ (1 - α) ≤ ε * X_big ∧
      2 * X_big ^ (3 / 4 : ℝ) ≤ (ε / 16) * (X_big / Real.log X_big) ∧
      (4 * (N : ℝ) + 16) ^ 2 ≤ X_big := by
  obtain ⟨α, hα0, hα_le, hα1, hαK⟩ := exists_alpha_param hε0
  obtain ⟨P₀, B₀, hP₀_ge10, hP₀_bound, hB₀_ge10, hB₀_bound, h2PB⟩ := exists_PB_params hε0 hε1
  obtain ⟨X_pnt, hX_pnt16, hX_pnt⟩ := exists_prime_interval_card_ge hα0 hα1
  let L₀ : ℝ := (8 / ε) * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ)) + 4
  obtain ⟨X_big, hX_pnt_le, hX_exp, hX_2, hX_PB, hX_32, hX_256, hN_big⟩ := exists_X_big_ge
    X_pnt (Real.exp (max (1 / α) L₀)) ((2 : ℝ) ^ (1 / α) + 16)
    (((P₀ : ℝ) * (B₀ : ℝ) + 4) ^ 2 + (P₀ : ℝ) ^ 4 + 16)
    (((32 * Real.log 4 + 4) / ε) ^ (1 / α) + 16) ((256 / ε) ^ 8 + 16) ((4 * (N : ℝ) + 16) ^ 2)
  have hX16 : 16 ≤ X_big := hX_pnt16.trans hX_pnt_le
  have hX_pos : 0 < X_big := lt_of_lt_of_le (by norm_num) hX16
  have hlogX_ge_L₀ : L₀ ≤ Real.log X_big := by
    have h2 := Real.log_le_log (Real.exp_pos _) hX_exp
    rw [Real.log_exp] at h2
    exact (le_max_right _ _).trans h2
  have hlogX_ge_invα : 1 / α ≤ Real.log X_big := by
    have h2 := Real.log_le_log (Real.exp_pos _) hX_exp
    rw [Real.log_exp] at h2
    exact (le_max_left _ _).trans h2
  have hlogX_pos : 0 < Real.log X_big := lt_of_lt_of_le (by positivity) hlogX_ge_invα
  have hXα_ge2 : 2 ≤ X_big ^ α := by
    have h1' : (2 : ℝ) ^ (1 / α) ≤ X_big := by linarith only [hX_2]
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / α)) ^ α := by
          rw [← Real.rpow_mul two_pos.le, one_div_mul_cancel hα0.ne', Real.rpow_one]
      _ ≤ X_big ^ α := Real.rpow_le_rpow (by positivity) h1' hα0.le
  have hq4 : (P₀ : ℝ) + 4 ≤ X_big ^ (1 / 4 : ℝ) :=
    rpow_fourth_le_of_PB (by exact_mod_cast hP₀_ge10) h2PB hX_PB
  have hq2 : (P₀ : ℝ) * (B₀ : ℝ) + 4 ≤ X_big ^ (1 / 2 : ℝ) :=
    rpow_half_le_of_PB (Nat.cast_nonneg _) (Nat.cast_nonneg _) hX_PB
  have hXα_small : (32 * Real.log 4 + 4) * X_big ^ (1 - α) ≤ ε * X_big :=
    rpow_one_sub_alpha_small hε0 hα0 hX_pos hX_32
  have hX34_small : 2 * X_big ^ (3 / 4 : ℝ) ≤ (ε / 16) * (X_big / Real.log X_big) :=
    rpow_three_fourths_small hε0 hX_pos hlogX_pos hX_256
  exact ⟨α, P₀, B₀, X_big, hα0, hα_le, hα1, hαK, hP₀_ge10, hP₀_bound, hB₀_ge10, hB₀_bound,
    hX16, hX_pnt X_big hX_pnt_le, hlogX_ge_L₀, hlogX_ge_invα, hXα_ge2, hq4, hq2,
    hXα_small, hX34_small, hN_big⟩

/-- Filtering primes in `(X_big^{1-α}, X_big]` to obtain a large subset `𝒬` of primes whose
shifted values `q - 1` have only small prime factors and bounded prime-power divisors. -/
private lemma exists_good_prime_set {ε α X_big : ℝ} {P₀ B₀ : ℕ}
    (hε1 : ε < 1 / 4) (hα0 : 0 < α) (hα_le : α ≤ 1 / 4)
    (hαK : (2 ^ 16 * (16 / 9 : ℝ) * 18 * (Nat.divisorRpowBoundConst (1 / 10)) ^ 3 * α) ≤ ε / 16)
    (hP₀_ge10 : 10 ≤ P₀) (hP₀_bound : 36 / (P₀ : ℝ) ≤ ε / 16)
    (hB₀_ge10 : 10 ≤ B₀) (hB₀_bound : 36 * (P₀ : ℝ) / (B₀ : ℝ) ≤ ε / 16)
    (hX16 : 16 ≤ X_big)
    (h𝒜_card : (3 / 4 : ℝ) * (X_big / Real.log X_big) ≤
      (((Finset.Ioc ⌊X_big ^ (1 - α)⌋₊ ⌊X_big⌋₊).filter Nat.Prime).card : ℝ))
    (hlogX_ge_invα : 1 / α ≤ Real.log X_big)
    (hXα_ge2 : 2 ≤ X_big ^ α)
    (hq4 : (P₀ : ℝ) + 4 ≤ X_big ^ (1 / 4 : ℝ))
    (hq2 : (P₀ : ℝ) * (B₀ : ℝ) + 4 ≤ X_big ^ (1 / 2 : ℝ))
    (hX34_small : 2 * X_big ^ (3 / 4 : ℝ) ≤ (ε / 16) * (X_big / Real.log X_big)) :
    ∃ 𝒬 : Finset ℕ,
      𝒬.Nonempty ∧
      (1 / 2 : ℝ) * (X_big / Real.log X_big) ≤ (𝒬.card : ℝ) ∧
      (∀ q ∈ 𝒬, q.Prime ∧ ⌊X_big ^ (1 - α)⌋₊ < q ∧ (q : ℝ) ≤ X_big) ∧
      (∀ q ∈ 𝒬, ∀ r ∈ (q - 1).primeFactors, r ≤ ⌊X_big ^ (1 - α)⌋₊) ∧
      (∀ q ∈ 𝒬, ∀ p : ℕ, p.Prime → P₀ < p → ¬ p ^ 2 ∣ q - 1) ∧
      (∀ q ∈ 𝒬, ∀ p ∈ Nat.primesLE P₀, ∀ e : ℕ, B₀ < p ^ e → ¬ p ^ e ∣ q - 1) := by
  classical
  have hX_pos : 0 < X_big := by linarith
  have hlogX_pos : 0 < Real.log X_big := Real.log_pos (by linarith)
  let 𝒜 : Finset ℕ := (Finset.Ioc ⌊X_big ^ (1 - α)⌋₊ ⌊X_big⌋₊).filter Nat.Prime
  let Bad1 := 𝒜.filter (fun q ↦ ∃ r ∈ (q - 1).primeFactors, ⌊X_big ^ (1 - α)⌋₊ < r)
  let Bad2 := 𝒜.filter (fun q ↦ ∃ p ∈ (q - 1).primeFactors, P₀ < p ∧ p ^ 2 ∣ q - 1)
  let Bad3 := 𝒜.filter (fun q ↦ ∃ p ∈ Nat.primesLE P₀, p ^ (Nat.log p B₀ + 1) ∣ q - 1)
  have hBad1 : (Bad1.card : ℝ) ≤ (ε / 16) * (X_big / Real.log X_big) := by
    have hlogα : 1 ≤ α * Real.log X_big := by linarith [(div_le_iff₀ hα0).mp hlogX_ge_invα]
    exact (badLargeFactor_sum_le hX16 hα0 hα_le hXα_ge2 hlogα).trans
      (mul_le_mul_of_nonneg_right hαK (by positivity))
  have hBad2 : (Bad2.card : ℝ) ≤ (ε / 8) * (X_big / Real.log X_big) := by
    have h1 := badLargeSq_sum_le (α := α) hX16 hP₀_ge10 hq4
    have h2 : (36 / (P₀ : ℝ)) * (X_big / Real.log X_big) ≤ (ε / 16) * (X_big / Real.log X_big) :=
      mul_le_mul_of_nonneg_right hP₀_bound (by positivity)
    linarith
  have hBad3 : (Bad3.card : ℝ) ≤ (ε / 16) * (X_big / Real.log X_big) := by
    have h1 := badSmallPow_sum_le (α := α) hX16 hB₀_ge10 hq2
    have h2 : (36 * (P₀ : ℝ) / (B₀ : ℝ)) * (X_big / Real.log X_big) ≤
        (ε / 16) * (X_big / Real.log X_big) :=
      mul_le_mul_of_nonneg_right hB₀_bound (by positivity)
    exact h1.trans h2
  let 𝒬 : Finset ℕ := 𝒜.filter (fun q ↦
    (∀ r ∈ (q - 1).primeFactors, r ≤ ⌊X_big ^ (1 - α)⌋₊) ∧
    (∀ p : ℕ, p.Prime → P₀ < p → ¬ p ^ 2 ∣ q - 1) ∧
    (∀ p ∈ Nat.primesLE P₀, ∀ e : ℕ, B₀ < p ^ e → ¬ p ^ e ∣ q - 1))
  have h𝒜_sub : 𝒜 ⊆ 𝒬 ∪ (Bad1 ∪ (Bad2 ∪ Bad3)) := by
    intro q hq
    by_cases h1 : ∀ r ∈ (q - 1).primeFactors, r ≤ ⌊X_big ^ (1 - α)⌋₊
    · by_cases h2 : ∀ p : ℕ, p.Prime → P₀ < p → ¬ p ^ 2 ∣ q - 1
      · by_cases h3 : ∀ p ∈ Nat.primesLE P₀, ∀ e : ℕ, B₀ < p ^ e → ¬ p ^ e ∣ q - 1
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h1, h2, h3⟩)
        · push Not at h3
          rcases h3 with ⟨p, hpP₀, e, hBe, hpe⟩
          have hp_pr : p.Prime := Nat.prime_of_mem_primesLE hpP₀
          have he_ge : Nat.log p B₀ + 1 ≤ e := by
            by_contra hlt
            have hpow_le : p ^ e ≤ B₀ :=
              (Nat.pow_le_pow_right hp_pr.pos (by omega)).trans (Nat.pow_log_le_self p (by omega))
            omega
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨hq, p, hpP₀, (Nat.pow_dvd_pow p he_ge).trans hpe⟩)))
      · push Not at h2
        rcases h2 with ⟨p, hp_pr, hpP₀, hp2⟩
        have hq_pr : q.Prime := (Finset.mem_filter.mp hq).2
        have hp_pf : p ∈ (q - 1).primeFactors :=
          Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans (dvd_pow_self p two_ne_zero) hp2,
            by have := hq_pr.two_le; omega⟩
        exact Finset.mem_union_right _ (Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, p, hp_pf, hpP₀, hp2⟩)))
    · push Not at h1
      obtain ⟨r, hr_pf, hr_gt⟩ := h1
      exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hq, r, hr_pf, hr_gt⟩))
  have h𝒜_le :
      (𝒜.card : ℝ) ≤ (𝒬.card : ℝ) + (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
    have hnat : 𝒜.card ≤ 𝒬.card + (Bad1.card + (Bad2.card + Bad3.card)) :=
      (Finset.card_le_card h𝒜_sub).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_left ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _))
    have hcast : (𝒜.card : ℝ) ≤ ((𝒬.card + (Bad1.card + (Bad2.card + Bad3.card)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at hcast; linarith
  have h𝒬_card : (1 / 2 : ℝ) * (X_big / Real.log X_big) ≤ (𝒬.card : ℝ) := by
    change (3 / 4 : ℝ) * (X_big / Real.log X_big) ≤ (𝒜.card : ℝ) at h𝒜_card
    have hxr_pos : 0 < X_big / Real.log X_big := by positivity
    have hsum_bad :
        (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) ≤
          (1 / 4 : ℝ) * (X_big / Real.log X_big) := by
      have hbad_coeff : ε / 16 + ε / 8 + ε / 16 ≤ 1 / 4 := by linarith
      calc (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ)
          ≤ (ε / 16 + ε / 8 + ε / 16) * (X_big / Real.log X_big) := by linarith
        _ ≤ (1 / 4 : ℝ) * (X_big / Real.log X_big) :=
            mul_le_mul_of_nonneg_right hbad_coeff hxr_pos.le
    linarith
  have h𝒬_ne : 𝒬.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    rw [hemp, Finset.card_empty, Nat.cast_zero] at h𝒬_card
    have : 0 < (1 / 2 : ℝ) * (X_big / Real.log X_big) := by positivity
    linarith
  refine ⟨𝒬, h𝒬_ne, h𝒬_card, fun q hq ↦ ?_,
    fun q hq ↦ (Finset.mem_filter.mp hq).2.1,
    fun q hq ↦ (Finset.mem_filter.mp hq).2.2.1,
    fun q hq ↦ (Finset.mem_filter.mp hq).2.2.2⟩
  rcases Finset.mem_filter.mp (Finset.mem_filter.mp hq).1 with ⟨hqI, hq_pr⟩
  rcases Finset.mem_Ioc.mp hqI with ⟨hq_lo, hq_hi⟩
  exact ⟨hq_pr, hq_lo, (Nat.le_floor_iff hX_pos.le).mp hq_hi⟩

/-- Combining `M = ∏ q ∈ 𝒬, q` and `P = ∏_{p ≤ ⌊X_big^{1-α}⌋₊, 1 ≤ c_M(p)} p` yields a
squarefree integer `n = P * M ≥ N` with `log f(n) / log n ≥ 1 - ε`. -/
private lemma log_ratio_ge_of_good_prime_set {ε α X_big : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    {N P₀ B₀ : ℕ}
    (hα_le : α ≤ 1 / 4) (hX16 : 16 ≤ X_big)
    (hlogX_ge_L₀ : (8 / ε) * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ)) + 4 ≤ Real.log X_big)
    (hXα_small : (32 * Real.log 4 + 4) * X_big ^ (1 - α) ≤ ε * X_big)
    (hN_big : (4 * (N : ℝ) + 16) ^ 2 ≤ X_big)
    {𝒬 : Finset ℕ} (h𝒬_ne : 𝒬.Nonempty)
    (h𝒬_card : (1 / 2 : ℝ) * (X_big / Real.log X_big) ≤ (𝒬.card : ℝ))
    (h𝒬_prime : ∀ q ∈ 𝒬, q.Prime ∧ ⌊X_big ^ (1 - α)⌋₊ < q ∧ (q : ℝ) ≤ X_big)
    (h𝒬_smooth : ∀ q ∈ 𝒬, ∀ r ∈ (q - 1).primeFactors, r ≤ ⌊X_big ^ (1 - α)⌋₊)
    (h𝒬_sq : ∀ q ∈ 𝒬, ∀ p : ℕ, p.Prime → P₀ < p → ¬ p ^ 2 ∣ q - 1)
    (h𝒬_pow : ∀ q ∈ 𝒬, ∀ p ∈ Nat.primesLE P₀, ∀ e : ℕ, B₀ < p ^ e → ¬ p ^ e ∣ q - 1) :
    ∃ n : ℕ, N ≤ n ∧ Squarefree n ∧
      1 - ε ≤ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ) := by
  classical
  have hX_pos : 0 < X_big := by linarith
  have hlogX_pos : 0 < Real.log X_big := Real.log_pos (by linarith)
  have hX1a_ge2 : 2 ≤ X_big ^ (1 - α) := by
    have hX34_le : X_big ^ (3 / 4 : ℝ) ≤ X_big ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h16_34 : (2 : ℝ) ≤ (16 : ℝ) ^ (3 / 4 : ℝ) := by
      calc (2 : ℝ) = ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ (16 : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity)
            ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (4 / 3 : ℝ) ≤ 4)).trans
              (by norm_num)) (by norm_num)
    linarith [Real.rpow_le_rpow (by norm_num) hX16 (by norm_num : (0 : ℝ) ≤ 3 / 4)]
  obtain ⟨hsq_n, hn_ge2, hlogf_ge⟩ := holder_lower_bound_of_prime_set (y := X_big ^ (1 - α))
    hX1a_ge2 h𝒬_ne
    (fun q hq ↦ ⟨(h𝒬_prime q hq).1, (h𝒬_prime q hq).2.1⟩)
    h𝒬_smooth h𝒬_sq h𝒬_pow
  let M : ℕ := ∏ q ∈ 𝒬, q
  let P : ℕ :=
    ∏ p ∈ (Nat.primesLE ⌊X_big ^ (1 - α)⌋₊).filter (fun p ↦ 1 ≤ congrOnePrimeCount M p), p
  let n : ℕ := P * M
  have hq_sqrt : ∀ q ∈ 𝒬, X_big ^ (1 / 2 : ℝ) ≤ (q : ℝ) := by
    intro q hq
    have hgt : (⌊X_big ^ (1 - α)⌋₊ : ℝ) < (q : ℝ) := by exact_mod_cast (h𝒬_prime q hq).2.1
    have hfl : X_big ^ (1 - α) - 1 < (⌊X_big ^ (1 - α)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hX34 : X_big ^ (3 / 4 : ℝ) ≤ X_big ^ (1 - α) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hdiff : X_big ^ (1 / 2 : ℝ) + 1 ≤ X_big ^ (3 / 4 : ℝ) := by
      have hs : (2 : ℝ) ≤ X_big ^ (1 / 4 : ℝ) := by
        calc (2 : ℝ) = ((16 : ℝ) ^ (1 / 4 : ℝ)) := by
              rw [show (16 : ℝ) = 2 ^ 4 by norm_num, ← Real.rpow_natCast 2 4,
                ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ X_big ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by norm_num) hX16 (by norm_num)
      have hmul : X_big ^ (1 / 2 : ℝ) * 2 ≤ X_big ^ (3 / 4 : ℝ) := by
        calc X_big ^ (1 / 2 : ℝ) * 2 ≤ X_big ^ (1 / 2 : ℝ) * X_big ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hX_pos.le _)
          _ = X_big ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hX_pos]; norm_num
      have h12 : (1 : ℝ) ≤ X_big ^ (1 / 2 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      linarith
    linarith
  have hlogM_ge_card : (𝒬.card : ℝ) * ((1 / 2 : ℝ) * Real.log X_big) ≤ Real.log (M : ℝ) := by
    have hM_eq : Real.log (M : ℝ) = ∑ q ∈ 𝒬, Real.log (q : ℝ) := by
      dsimp only [M]
      rw [Nat.cast_prod, Real.log_prod fun q hq ↦
        Nat.cast_ne_zero.mpr (h𝒬_prime q hq).1.ne_zero]
    rw [hM_eq]
    calc (𝒬.card : ℝ) * ((1 / 2 : ℝ) * Real.log X_big)
        = ∑ _q ∈ 𝒬, (1 / 2 : ℝ) * Real.log X_big := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ 𝒬, Real.log (q : ℝ) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [← Real.log_rpow hX_pos (1 / 2 : ℝ)]
          exact Real.log_le_log (Real.rpow_pos_of_pos hX_pos _) (hq_sqrt q hq)
  have hlogM_ge_X : X_big / 4 ≤ Real.log (M : ℝ) := by
    calc X_big / 4 = ((1 / 2 : ℝ) * (X_big / Real.log X_big)) * ((1 / 2 : ℝ) * Real.log X_big) := by
          field_simp [hlogX_pos.ne']; ring
      _ ≤ (𝒬.card : ℝ) * ((1 / 2 : ℝ) * Real.log X_big) :=
          mul_le_mul_of_nonneg_right h𝒬_card (by positivity)
      _ ≤ Real.log (M : ℝ) := hlogM_ge_card
  have hlogM_pos : 0 < Real.log (M : ℝ) := by linarith
  have hP_pos : 1 ≤ P := Finset.one_le_prod fun p hp ↦
    (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).pos
  have hM_pos : 0 < M := Finset.prod_pos fun q hq ↦ (h𝒬_prime q hq).1.pos
  have hN_le_n : N ≤ n := by
    obtain ⟨q₀, hq₀⟩ := h𝒬_ne
    have hq₀_ge : (N : ℝ) ≤ (q₀ : ℝ) := by
      have h2 : 4 * (N : ℝ) + 16 ≤ X_big ^ (1 / 2 : ℝ) := by
        calc 4 * (N : ℝ) + 16 = ((4 * (N : ℝ) + 16) ^ 2) ^ (1 / 2 : ℝ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]; norm_num
          _ ≤ X_big ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) hN_big (by norm_num)
      linarith [hq_sqrt q₀ hq₀, Nat.cast_nonneg (α := ℝ) N]
    have hq₀_nat : N ≤ q₀ := by exact_mod_cast hq₀_ge
    exact hq₀_nat.trans ((Nat.le_of_dvd hM_pos (Finset.dvd_prod_of_mem id hq₀)).trans
      (Nat.le_mul_of_pos_left M hP_pos))
  have hB_term : (𝒬.card : ℝ) * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ)) ≤
      (ε / 4) * Real.log (M : ℝ) := by
    have hL : 1 + (P₀ : ℝ) * Real.log (B₀ : ℝ) ≤ (ε / 4) * ((1 / 2 : ℝ) * Real.log X_big) := by
      have h1 : (8 * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ))) / ε ≤ Real.log X_big := by
        linarith [show (8 * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ))) / ε =
          (8 / ε) * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ)) by ring]
      have h3 := (div_le_iff₀ hε0).mp h1
      linarith
    calc (𝒬.card : ℝ) * (1 + (P₀ : ℝ) * Real.log (B₀ : ℝ))
        ≤ (𝒬.card : ℝ) * ((ε / 4) * ((1 / 2 : ℝ) * Real.log X_big)) :=
          mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg _)
      _ = (ε / 4) * ((𝒬.card : ℝ) * ((1 / 2 : ℝ) * Real.log X_big)) := by ring
      _ ≤ (ε / 4) * Real.log (M : ℝ) := mul_le_mul_of_nonneg_left hlogM_ge_card (by positivity)
  have hP_term : Real.log 4 * X_big ^ (1 - α) ≤ (ε / 8) * Real.log (M : ℝ) := by
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h1 : 32 * (Real.log 4 * X_big ^ (1 - α)) ≤ ε * X_big := by
      nlinarith [Real.rpow_nonneg hX_pos.le (1 - α)]
    have h2 : ε * X_big ≤ 4 * ε * Real.log (M : ℝ) := by nlinarith
    linarith
  have hlogP_le : Real.log (P : ℝ) ≤ Real.log 4 * X_big ^ (1 - α) := by
    have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have hP_eq : Real.log (P : ℝ) =
        ∑ p ∈ (Nat.primesLE ⌊X_big ^ (1 - α)⌋₊).filter (fun p ↦ 1 ≤ congrOnePrimeCount M p),
          Real.log (p : ℝ) := by
      dsimp only [P]
      rw [Nat.cast_prod, Real.log_prod fun p hp ↦
        Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primesLE (Finset.mem_filter.mp hp).1).ne_zero]
    rw [hP_eq]
    calc ∑ p ∈ (Nat.primesLE ⌊X_big ^ (1 - α)⌋₊).filter (fun p ↦ 1 ≤ congrOnePrimeCount M p),
          Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE ⌊X_big ^ (1 - α)⌋₊, Real.log (p : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ ↦ Real.log_natCast_nonneg _
      _ = Chebyshev.theta (⌊X_big ^ (1 - α)⌋₊ : ℝ) :=
          (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ Real.log 4 * (⌊X_big ^ (1 - α)⌋₊ : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ ≤ Real.log 4 * X_big ^ (1 - α) :=
          mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg hX_pos.le _)) hlog4_pos.le
  have hn_gt1 : 1 < n := by
    change 2 ≤ n at hn_ge2
    omega
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn_gt1)
  have hlogn_le : Real.log (n : ℝ) ≤ (1 + ε / 2) * Real.log (M : ℝ) := by
    have hP_ne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have hprod : Real.log (n : ℝ) = Real.log (P : ℝ) + Real.log (M : ℝ) := by
      dsimp only [n]; rw [Nat.cast_mul, Real.log_mul hP_ne hM_ne]
    have h_eps_le : (ε / 8) * Real.log (M : ℝ) ≤ (ε / 2) * Real.log (M : ℝ) := by nlinarith
    linarith
  have hratio : 1 - ε ≤ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlogn_pos]
    have hnum_lower : (1 - 3 * ε / 8) * Real.log (M : ℝ) ≤ Real.log (Group.numGroups n : ℝ) := by
      linarith
    have h1 : (1 - ε) * ((1 + ε / 2) * Real.log (M : ℝ)) ≤
        (1 - 3 * ε / 8) * Real.log (M : ℝ) := by
      have hquad : (1 - ε) * (1 + ε / 2) ≤ 1 - 3 * ε / 8 := by nlinarith
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hquad hlogM_pos.le
    exact (mul_le_mul_of_nonneg_left hlogn_le (by linarith)).trans (h1.trans hnum_lower)
  exact ⟨n, hN_le_n, hsq_n, hratio⟩

/-- For every `ε ∈ (0, 1 / 4)` and `N : ℕ`, there exists a squarefree integer `n ≥ N` such that
`1 - ε ≤ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ)`. -/
private lemma exists_squarefree_log_ratio_ge {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ Squarefree n ∧
      1 - ε ≤ Real.log (Group.numGroups n : ℝ) / Real.log (n : ℝ) := by
  obtain ⟨α, P₀, B₀, X_big, hα0, hα_le, _, hαK, hP₀_ge10, hP₀_bound, hB₀_ge10, hB₀_bound,
    hX16, h𝒜_card, hlogX_ge_L₀, hlogX_ge_invα, hXα_ge2, hq4, hq2, hXα_small, hX34_small, hN_big⟩ :=
    exists_erdosMurtyMurty_params hε0 hε1 N
  obtain ⟨𝒬, h𝒬_ne, h𝒬_card, h𝒬_prime, h𝒬_smooth, h𝒬_sq, h𝒬_pow⟩ :=
    exists_good_prime_set hε1 hα0 hα_le hαK hP₀_ge10 hP₀_bound hB₀_ge10 hB₀_bound hX16 h𝒜_card
      hlogX_ge_invα hXα_ge2 hq4 hq2 hX34_small
  exact log_ratio_ge_of_good_prime_set hε0 hε1 hα_le hX16 hlogX_ge_L₀ hXα_small hN_big
    h𝒬_ne h𝒬_card h𝒬_prime h𝒬_smooth h𝒬_sq h𝒬_pow

/-- Erdős–Murty–Murty lower bound (`groups.tex`, lines 560–562):
`1 ≤ erdosMurtyMurtyLimsup`. -/
theorem one_le_erdosMurtyMurty_limsup : 1 ≤ erdosMurtyMurtyLimsup :=
  one_le_erdosMurtyMurty_limsup_of_exists fun ε hε0 hε1 N ↦
    exists_squarefree_log_ratio_ge (ε := ε) hε0 hε1 N

/-- Erdős–Murty–Murty Theorem (`groups.tex`, lines 560–562):
`limsup_{n → ∞, n squarefree} log f(n) / log n = 1`. -/
theorem erdosMurtyMurty_limsup_eq_one : erdosMurtyMurtyLimsup = 1 :=
  le_antisymm erdosMurtyMurty_limsup_le_one one_le_erdosMurtyMurty_limsup

/-! ### Group Enumeration Surjectivity Conjecture and Small Squarefree Values -/

/-- The statement that every positive integer is realized as `Group.numGroups n` for some
squarefree natural number `n` (`groups.tex`, lines 566–572). -/
@[expose] def SquarefreeEnumerationSurjective : Prop :=
  ∀ m : ℕ, 0 < m → ∃ n : ℕ, Squarefree n ∧ Group.numGroups n = m

/-- Definitional unfolding of `SquarefreeEnumerationSurjective`. -/
theorem squarefreeEnumerationSurjective_def :
    SquarefreeEnumerationSurjective =
      (∀ m : ℕ, 0 < m → ∃ n : ℕ, Squarefree n ∧ Group.numGroups n = m) :=
  rfl

/-- Logical characterization of `SquarefreeEnumerationSurjective`. -/
@[simp]
theorem squarefreeEnumerationSurjective_iff :
    SquarefreeEnumerationSurjective ↔
      ∀ m : ℕ, 0 < m → ∃ n : ℕ, Squarefree n ∧ Group.numGroups n = m :=
  Iff.rfl

/-- Surjectivity of `Group.numGroups` on squarefree integers implies
`Group.EnumerationSurjectiveConjecture` (`groups.tex`, lines 566–572). -/
theorem enumerationSurjectiveConjecture_of_squarefree
    (h : SquarefreeEnumerationSurjective) : Group.EnumerationSurjectiveConjecture := by
  rw [Group.enumerationSurjectiveConjecture_iff]
  intro m hm
  obtain ⟨n, _, hn⟩ := h m hm
  exact ⟨n, hn⟩

/-- Helper showing that a product of distinct primes is squarefree. -/
private lemma squarefree_of_prod_primes {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) :=
  Finset.squarefree_prod_of_pairwise_isCoprime
    (fun a ha b hb hne ↦ Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hs a ha) (hs b hb)).mpr hne))
    (fun a ha ↦ (hs a ha).squarefree)

/-- Helper computing `n.primeFactors` when `n` equals the product of a finite set of primes. -/
private lemma primeFactors_eq_of_prod {n : ℕ} {s : Finset ℕ}
    (hs : ∀ p ∈ s, p.Prime) (hprod : ∏ p ∈ s, p = n) :
    n.primeFactors = s := by
  rw [← hprod]
  exact Nat.primeFactors_prod hs

/-- Squarefree realization `m = 1` at `n = 1` (`groups.tex`, line 572). -/
theorem exists_squarefree_numGroups_eq_one :
    ∃ n : ℕ, Squarefree n ∧ Group.numGroups n = 1 :=
  ⟨1, squarefree_one, Group.numGroups_one⟩

/-- Squarefree realization `m = 2` at `n = 6 = 2 · 3` (`groups.tex`, line 572). -/
theorem exists_squarefree_numGroups_eq_two :
    ∃ n : ℕ, Squarefree n ∧ Group.numGroups n = 2 := by
  have hsq : Squarefree 6 := by
    rw [show (6 : ℕ) = ∏ p ∈ ({2, 3} : Finset ℕ), p by decide]
    exact squarefree_of_prod_primes (by decide)
  refine ⟨6, hsq, ?_⟩
  rw [numGroups_eq_holderFormula hsq]
  exact holderFormula_six

/-- Squarefree realization `m = 3` at `n = 609 = 3 · 7 · 29` (`groups.tex`, line 572). -/
theorem exists_squarefree_numGroups_eq_three :
    ∃ n : ℕ, Squarefree n ∧ Group.numGroups n = 3 := by
  have hsq : Squarefree 609 := by
    rw [show (609 : ℕ) = ∏ p ∈ ({3, 7, 29} : Finset ℕ), p by decide]
    exact squarefree_of_prod_primes (by decide)
  refine ⟨609, hsq, ?_⟩
  rw [numGroups_eq_holderFormula hsq]
  have hdiv : (609 : ℕ).divisors = {1, 3, 7, 21, 29, 87, 203, 609} := by decide
  have hp3 : (3 : ℕ).primeFactors = {3} := Nat.prime_three.primeFactors
  have hp7 : (7 : ℕ).primeFactors = {7} := (by decide : Nat.Prime 7).primeFactors
  have hp29 : (29 : ℕ).primeFactors = {29} := (by decide : Nat.Prime 29).primeFactors
  have hp21 : (21 : ℕ).primeFactors = {3, 7} :=
    primeFactors_eq_of_prod (s := {3, 7}) (by decide) (by decide)
  have hp87 : (87 : ℕ).primeFactors = {3, 29} :=
    primeFactors_eq_of_prod (s := {3, 29}) (by decide) (by decide)
  have hp203 : (203 : ℕ).primeFactors = {7, 29} :=
    primeFactors_eq_of_prod (s := {7, 29}) (by decide) (by decide)
  have hp609 : (609 : ℕ).primeFactors = {3, 7, 29} :=
    primeFactors_eq_of_prod (s := {3, 7, 29}) (by decide) (by decide)
  simp only [holderFormula_def, hdiv,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 7, 21, 29, 87, 203, 609} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({7, 21, 29, 87, 203, 609} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({21, 29, 87, 203, 609} : Finset ℕ)),
    Finset.sum_insert (by decide : (21 : ℕ) ∉ ({29, 87, 203, 609} : Finset ℕ)),
    Finset.sum_insert (by decide : (29 : ℕ) ∉ ({87, 203, 609} : Finset ℕ)),
    Finset.sum_insert (by decide : (87 : ℕ) ∉ ({203, 609} : Finset ℕ)),
    Finset.sum_insert (by decide : (203 : ℕ) ∉ ({609} : Finset ℕ)),
    Finset.sum_singleton]
  norm_num
  simp only [holderTerm_def, congrOnePrimeCount_def, Nat.div_one,
    hp3, hp7, hp29, hp21, hp87, hp203, hp609, Nat.primeFactors_one]
  decide

/-- Squarefree realization `m = 4` at `n = 30 = 2 · 3 · 5` (`groups.tex`, line 572). -/
theorem exists_squarefree_numGroups_eq_four :
    ∃ n : ℕ, Squarefree n ∧ Group.numGroups n = 4 := by
  have hsq : Squarefree 30 := by
    rw [show (30 : ℕ) = ∏ p ∈ ({2, 3, 5} : Finset ℕ), p by decide]
    exact squarefree_of_prod_primes (by decide)
  refine ⟨30, hsq, ?_⟩
  rw [numGroups_eq_holderFormula hsq]
  have hdiv : (30 : ℕ).divisors = {1, 2, 3, 5, 6, 10, 15, 30} := by decide
  have hp2 : (2 : ℕ).primeFactors = {2} := Nat.prime_two.primeFactors
  have hp3 : (3 : ℕ).primeFactors = {3} := Nat.prime_three.primeFactors
  have hp5 : (5 : ℕ).primeFactors = {5} := (by decide : Nat.Prime 5).primeFactors
  have hp6 : (6 : ℕ).primeFactors = {2, 3} :=
    primeFactors_eq_of_prod (s := {2, 3}) (by decide) (by decide)
  have hp10 : (10 : ℕ).primeFactors = {2, 5} :=
    primeFactors_eq_of_prod (s := {2, 5}) (by decide) (by decide)
  have hp15 : (15 : ℕ).primeFactors = {3, 5} :=
    primeFactors_eq_of_prod (s := {3, 5}) (by decide) (by decide)
  have hp30 : (30 : ℕ).primeFactors = {2, 3, 5} :=
    primeFactors_eq_of_prod (s := {2, 3, 5}) (by decide) (by decide)
  simp only [holderFormula_def, hdiv,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 5, 6, 10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 5, 6, 10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({5, 6, 10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (5 : ℕ) ∉ ({6, 10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ ({10, 15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (10 : ℕ) ∉ ({15, 30} : Finset ℕ)),
    Finset.sum_insert (by decide : (15 : ℕ) ∉ ({30} : Finset ℕ)),
    Finset.sum_singleton]
  norm_num
  simp only [holderTerm_def, congrOnePrimeCount_def, Nat.div_one,
    hp2, hp3, hp5, hp6, hp10, hp15, hp30, Nat.primeFactors_one]
  decide

/-- Squarefree realization `m = 5` at `n = 273 = 3 · 7 · 13` (`groups.tex`, line 572). -/
theorem exists_squarefree_numGroups_eq_five :
    ∃ n : ℕ, Squarefree n ∧ Group.numGroups n = 5 := by
  have hsq : Squarefree 273 := by
    rw [show (273 : ℕ) = ∏ p ∈ ({3, 7, 13} : Finset ℕ), p by decide]
    exact squarefree_of_prod_primes (by decide)
  refine ⟨273, hsq, ?_⟩
  rw [numGroups_eq_holderFormula hsq]
  have hdiv : (273 : ℕ).divisors = {1, 3, 7, 13, 21, 39, 91, 273} := by decide
  have hp3 : (3 : ℕ).primeFactors = {3} := Nat.prime_three.primeFactors
  have hp7 : (7 : ℕ).primeFactors = {7} := (by decide : Nat.Prime 7).primeFactors
  have hp13 : (13 : ℕ).primeFactors = {13} := (by decide : Nat.Prime 13).primeFactors
  have hp21 : (21 : ℕ).primeFactors = {3, 7} :=
    primeFactors_eq_of_prod (s := {3, 7}) (by decide) (by decide)
  have hp39 : (39 : ℕ).primeFactors = {3, 13} :=
    primeFactors_eq_of_prod (s := {3, 13}) (by decide) (by decide)
  have hp91 : (91 : ℕ).primeFactors = {7, 13} :=
    primeFactors_eq_of_prod (s := {7, 13}) (by decide) (by decide)
  have hp273 : (273 : ℕ).primeFactors = {3, 7, 13} :=
    primeFactors_eq_of_prod (s := {3, 7, 13}) (by decide) (by decide)
  simp only [holderFormula_def, hdiv,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({3, 7, 13, 21, 39, 91, 273} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({7, 13, 21, 39, 91, 273} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({13, 21, 39, 91, 273} : Finset ℕ)),
    Finset.sum_insert (by decide : (13 : ℕ) ∉ ({21, 39, 91, 273} : Finset ℕ)),
    Finset.sum_insert (by decide : (21 : ℕ) ∉ ({39, 91, 273} : Finset ℕ)),
    Finset.sum_insert (by decide : (39 : ℕ) ∉ ({91, 273} : Finset ℕ)),
    Finset.sum_insert (by decide : (91 : ℕ) ∉ ({273} : Finset ℕ)),
    Finset.sum_singleton]
  norm_num
  simp only [holderTerm_def, congrOnePrimeCount_def, Nat.div_one,
    hp3, hp7, hp13, hp21, hp39, hp91, hp273, Nat.primeFactors_one]
  decide

/-- Squarefree realization `m = 6` at `n = 42 = 2 · 3 · 7` (`groups.tex`, line 572). -/
theorem exists_squarefree_numGroups_eq_six :
    ∃ n : ℕ, Squarefree n ∧ Group.numGroups n = 6 := by
  have hsq : Squarefree 42 := by
    rw [show (42 : ℕ) = ∏ p ∈ ({2, 3, 7} : Finset ℕ), p by decide]
    exact squarefree_of_prod_primes (by decide)
  refine ⟨42, hsq, ?_⟩
  rw [numGroups_eq_holderFormula hsq]
  have hdiv : (42 : ℕ).divisors = {1, 2, 3, 6, 7, 14, 21, 42} := by decide
  have hp2 : (2 : ℕ).primeFactors = {2} := Nat.prime_two.primeFactors
  have hp3 : (3 : ℕ).primeFactors = {3} := Nat.prime_three.primeFactors
  have hp7 : (7 : ℕ).primeFactors = {7} := (by decide : Nat.Prime 7).primeFactors
  have hp6 : (6 : ℕ).primeFactors = {2, 3} :=
    primeFactors_eq_of_prod (s := {2, 3}) (by decide) (by decide)
  have hp14 : (14 : ℕ).primeFactors = {2, 7} :=
    primeFactors_eq_of_prod (s := {2, 7}) (by decide) (by decide)
  have hp21 : (21 : ℕ).primeFactors = {3, 7} :=
    primeFactors_eq_of_prod (s := {3, 7}) (by decide) (by decide)
  have hp42 : (42 : ℕ).primeFactors = {2, 3, 7} :=
    primeFactors_eq_of_prod (s := {2, 3, 7}) (by decide) (by decide)
  simp only [holderFormula_def, hdiv,
    Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 6, 7, 14, 21, 42} : Finset ℕ)),
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6, 7, 14, 21, 42} : Finset ℕ)),
    Finset.sum_insert (by decide : (3 : ℕ) ∉ ({6, 7, 14, 21, 42} : Finset ℕ)),
    Finset.sum_insert (by decide : (6 : ℕ) ∉ ({7, 14, 21, 42} : Finset ℕ)),
    Finset.sum_insert (by decide : (7 : ℕ) ∉ ({14, 21, 42} : Finset ℕ)),
    Finset.sum_insert (by decide : (14 : ℕ) ∉ ({21, 42} : Finset ℕ)),
    Finset.sum_insert (by decide : (21 : ℕ) ∉ ({42} : Finset ℕ)),
    Finset.sum_singleton]
  norm_num
  simp only [holderTerm_def, congrOnePrimeCount_def, Nat.div_one,
    hp2, hp3, hp7, hp6, hp14, hp21, hp42, Nat.primeFactors_one]
  decide

end Papers.arxiv_2606_25230

end
