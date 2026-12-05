/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Jiang, "Discrete Concavity of
   Token-Graph Spectral Radii via Lorentzian Semigroups", arXiv:2609.25037,
   https://arxiv.org/abs/2609.25037v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import Papers.arxiv_2609_25037.FiniteTimeULC

/-!
# Spectral Concavity, Midpoint Monotonicity, and APS Conjectures 5 and 6

Formalizes Section 1 (`thm:spectral`, `eq:spectral-concavity`, `eq:monotonicity`, and the equality
case at $\vartheta = -1$) and Section 6 (`eq:log-ulc`, `eq:difference-symmetry`, `cor:aps`) of
`main.tex` (`arXiv:2609.25037v1`) inside
`namespace Papers.arxiv_2609_25037`:
1. Discrete spectral concavity `tokenTopEigenvalue_discrete_concave` (`thm:spectral`,
   `eq:spectral-concavity`), derived by passing the logarithmic finite-time ultra log-concavity
   inequality `tokenHeatContent_log_ulc` (`eq:log-ulc`) to the large-time growth-rate limit
   `tendsto_one_div_mul_log_tokenHeatContent`, together with equality at $\vartheta = -1$
   (`tokenTopEigenvalue_discrete_concave_neg_one`).
2. Forward-difference monotonicity and complement antisymmetry (`eq:difference-symmetry`), yielding
   midpoint monotonicity `tokenTopEigenvalue_mono_half`, `tokenTopEigenvalue_mono_half_real`,
   multi-step monotonicity `tokenTopEigenvalue_mono_of_le_half`, upper-half antitonicity
   `tokenTopEigenvalue_anti_half`, odd-order middle equality `tokenTopEigenvalue_mid_eq_of_odd`, and
   the combined statement `spectral_concavity_and_monotonicity` (`thm:spectral`).
3. Apte–Parekh–Sud monotonicity (`cor:aps`) at $\vartheta = 1$ (signless Laplacian) and
   $\vartheta = 0$ (adjacency) in both weighted matrix and unweighted `SimpleGraph` forms, together
   with a non-degenerate `Fin 4` witness.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25037

open Filter WeightedGraph
open scoped Matrix

/-! ### 1. Discrete Spectral Concavity (`thm:spectral`, `eq:spectral-concavity`, `eq:log-ulc`) -/

section SpectralConcavity

variable {V : Type*}

/-- Logarithmic form of finite-time ultra log-concavity (`eq:log-ulc`): for every graph weight
`w`, `-1 ≤ ϑ ≤ 1`, `0 ≤ t`, and `1 ≤ k ≤ Fintype.card V - 1`,
`log a_{k-1}^(ϑ)(t) + log a_{k+1}^(ϑ)(t) + 2 log(choose n k) - log(choose n (k - 1)) -
log(choose n (k + 1)) ≤ 2 log a_k^(ϑ)(t)`. -/
theorem tokenHeatContent_log_ulc [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ t : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) (ht : 0 ≤ t) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 1) :
    Real.log (tokenHeatContent w (k - 1) ϑ t) + Real.log (tokenHeatContent w (k + 1) ϑ t) +
        (2 * Real.log ((Fintype.card V).choose k : ℝ) -
          Real.log ((Fintype.card V).choose (k - 1) : ℝ) -
          Real.log ((Fintype.card V).choose (k + 1) : ℝ)) ≤
      2 * Real.log (tokenHeatContent w k ϑ t) := by
  have ha0 : 0 < tokenHeatContent w (k - 1) ϑ t := tokenHeatContent_pos w (by omega) ϑ t
  have ha1 : 0 < tokenHeatContent w k ϑ t := tokenHeatContent_pos w (by omega) ϑ t
  have ha2 : 0 < tokenHeatContent w (k + 1) ϑ t := tokenHeatContent_pos w (by omega) ϑ t
  have hc0 : (0 : ℝ) < ((Fintype.card V).choose (k - 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc1 : (0 : ℝ) < ((Fintype.card V).choose k : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hc2 : (0 : ℝ) < ((Fintype.card V).choose (k + 1) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hlog := normTokenHeatContent_log_concave hw hϑ ht hk1 hk2
  rw [normTokenHeatContent_def, normTokenHeatContent_def, normTokenHeatContent_def,
    Real.log_div ha0.ne' hc0.ne', Real.log_div ha1.ne' hc1.ne',
    Real.log_div ha2.ne' hc2.ne'] at hlog
  linarith

/-- **Discrete spectral concavity (`thm:spectral`, `eq:spectral-concavity`)**: for every graph
weight `w`, `-1 ≤ ϑ ≤ 1`, and `1 ≤ k ≤ Fintype.card V - 1`,
`tokenTopEigenvalue w (k - 1) ϑ + tokenTopEigenvalue w (k + 1) ϑ ≤
2 * tokenTopEigenvalue w k ϑ`. -/
theorem tokenTopEigenvalue_discrete_concave [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 1) :
    tokenTopEigenvalue w (k - 1) ϑ + tokenTopEigenvalue w (k + 1) ϑ ≤
      2 * tokenTopEigenvalue w k ϑ := by
  let C : ℝ := 2 * Real.log ((Fintype.card V).choose k : ℝ) -
    Real.log ((Fintype.card V).choose (k - 1) : ℝ) -
    Real.log ((Fintype.card V).choose (k + 1) : ℝ)
  have hlhs :
      Filter.Tendsto
        (fun t : ℝ ↦
          (1 / t) * Real.log (tokenHeatContent w (k - 1) ϑ t) +
            (1 / t) * Real.log (tokenHeatContent w (k + 1) ϑ t) + (1 / t) * C)
        Filter.atTop
        (nhds (tokenTopEigenvalue w (k - 1) ϑ + tokenTopEigenvalue w (k + 1) ϑ + 0)) := by
    refine ((tendsto_one_div_mul_log_tokenHeatContent hw (by omega) ϑ).add
      (tendsto_one_div_mul_log_tokenHeatContent hw (by omega) ϑ)).add ?_
    simpa only [one_div, zero_mul] using tendsto_inv_atTop_zero.mul_const C
  have hrhs :
      Filter.Tendsto
        (fun t : ℝ ↦ 2 * ((1 / t) * Real.log (tokenHeatContent w k ϑ t)))
        Filter.atTop (nhds (2 * tokenTopEigenvalue w k ϑ)) :=
    tendsto_const_nhds.mul (tendsto_one_div_mul_log_tokenHeatContent hw (by omega) ϑ)
  have hle :
      ∀ᶠ t : ℝ in Filter.atTop,
        (1 / t) * Real.log (tokenHeatContent w (k - 1) ϑ t) +
          (1 / t) * Real.log (tokenHeatContent w (k + 1) ϑ t) + (1 / t) * C ≤
        2 * ((1 / t) * Real.log (tokenHeatContent w k ϑ t)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    have hmul := mul_le_mul_of_nonneg_left
      (tokenHeatContent_log_ulc hw hϑ ht.le hk1 hk2) (one_div_pos.mpr ht).le
    dsimp only [C]
    linarith
  simpa only [add_zero] using le_of_tendsto_of_tendsto hlhs hrhs hle

/-- At `ϑ = -1`, equality holds in `tokenTopEigenvalue_discrete_concave`, with all top
eigenvalues equal to `0` (`eq:minus-one`). -/
theorem tokenTopEigenvalue_discrete_concave_neg_one [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ Fintype.card V - 1) :
    tokenTopEigenvalue w (k - 1) (-1) + tokenTopEigenvalue w (k + 1) (-1) =
      2 * tokenTopEigenvalue w k (-1) := by
  rw [tokenTopEigenvalue_neg_one hw (by omega), tokenTopEigenvalue_neg_one hw (by omega),
    tokenTopEigenvalue_neg_one hw (by omega)]
  ring

end SpectralConcavity

/-! ### 2. Complement-Symmetry Midpoint Monotonicity (`thm:spectral`, `eq:monotonicity`) -/

section MidpointMonotonicity

variable {V : Type*}

private lemma tokenTopEigenvalue_diff_antitone [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {ϑ : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ Fintype.card V) :
    tokenTopEigenvalue w j ϑ - tokenTopEigenvalue w (j - 1) ϑ ≤
      tokenTopEigenvalue w i ϑ - tokenTopEigenvalue w (i - 1) ϑ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m him ih =>
    have hc := tokenTopEigenvalue_discrete_concave hw hϑ (k := m) (by omega) (by omega)
    have hstep :
        tokenTopEigenvalue w (m + 1) ϑ - tokenTopEigenvalue w m ϑ ≤
          tokenTopEigenvalue w m ϑ - tokenTopEigenvalue w (m - 1) ϑ := by
      linarith
    rw [show m + 1 - 1 = m by omega]
    exact hstep.trans (ih (by omega))

private lemma tokenTopEigenvalue_diff_compl [Fintype V] (w : V → V → ℝ) (ϑ : ℝ) {r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r ≤ Fintype.card V) :
    tokenTopEigenvalue w (Fintype.card V - r + 1) ϑ -
        tokenTopEigenvalue w (Fintype.card V - r) ϑ =
      -(tokenTopEigenvalue w r ϑ - tokenTopEigenvalue w (r - 1) ϑ) := by
  rw [show Fintype.card V - r + 1 = Fintype.card V - (r - 1) by omega,
    tokenTopEigenvalue_compl w (by omega : r - 1 ≤ Fintype.card V) ϑ,
    tokenTopEigenvalue_compl w hrn ϑ]
  ring

/-- **Midpoint monotonicity (`thm:spectral`, `eq:monotonicity`)**: for every graph weight `w`,
`-1 ≤ ϑ ≤ 1`, and `2 * k < Fintype.card V`,
`tokenTopEigenvalue w k ϑ ≤ tokenTopEigenvalue w (k + 1) ϑ`. -/
theorem tokenTopEigenvalue_mono_half [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) {k : ℕ} (hk : 2 * k < Fintype.card V) :
    tokenTopEigenvalue w k ϑ ≤ tokenTopEigenvalue w (k + 1) ϑ := by
  have hd_le := tokenTopEigenvalue_diff_antitone hw hϑ (i := k + 1)
    (j := Fintype.card V - (k + 1) + 1) (by omega) (by omega) (by omega)
  rw [Nat.add_sub_cancel, tokenTopEigenvalue_diff_compl w ϑ (by omega) (by omega),
    show k + 1 - 1 = k by omega] at hd_le
  linarith

/-- Real-division convenience form of `tokenTopEigenvalue_mono_half` for
`(k : ℝ) < (Fintype.card V : ℝ) / 2` (`eq:monotonicity`). -/
theorem tokenTopEigenvalue_mono_half_real [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) {k : ℕ} (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    tokenTopEigenvalue w k ϑ ≤ tokenTopEigenvalue w (k + 1) ϑ := by
  have hk_nat : 2 * k < Fintype.card V :=
    Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  exact tokenTopEigenvalue_mono_half hw hϑ hk_nat

/-- Multi-step monotonicity of `tokenTopEigenvalue` up to `Fintype.card V / 2`. -/
theorem tokenTopEigenvalue_mono_of_le_half [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Fintype.card V / 2) :
    tokenTopEigenvalue w i ϑ ≤ tokenTopEigenvalue w j ϑ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih =>
    have hm_lt : 2 * m < Fintype.card V := by omega
    exact (ih (by omega)).trans (tokenTopEigenvalue_mono_half hw hϑ hm_lt)

/-- Complement-side antitonicity of `tokenTopEigenvalue` above the midpoint. -/
theorem tokenTopEigenvalue_anti_half [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) {k : ℕ} (hk_top : k + 1 ≤ Fintype.card V)
    (hk_half : Fintype.card V < 2 * (k + 1)) :
    tokenTopEigenvalue w (k + 1) ϑ ≤ tokenTopEigenvalue w k ϑ := by
  have hcompl := tokenTopEigenvalue_mono_half hw hϑ (k := Fintype.card V - (k + 1)) (by omega)
  rwa [show Fintype.card V - (k + 1) + 1 = Fintype.card V - k by omega,
    tokenTopEigenvalue_compl w hk_top,
    tokenTopEigenvalue_compl w (by omega : k ≤ Fintype.card V)] at hcompl

/-- For odd `Fintype.card V`, the two middle token levels `(n - 1) / 2` and `(n - 1) / 2 + 1`
are complements and have equal top eigenvalue. -/
theorem tokenTopEigenvalue_mid_eq_of_odd [Fintype V] (w : V → V → ℝ) (ϑ : ℝ)
    (hn : Odd (Fintype.card V)) :
    tokenTopEigenvalue w ((Fintype.card V - 1) / 2) ϑ =
      tokenTopEigenvalue w ((Fintype.card V - 1) / 2 + 1) ϑ := by
  obtain ⟨m, hm⟩ := hn
  have hcompl := tokenTopEigenvalue_compl w (by omega : (Fintype.card V - 1) / 2 ≤ Fintype.card V) ϑ
  rw [show Fintype.card V - (Fintype.card V - 1) / 2 = (Fintype.card V - 1) / 2 + 1 by omega]
    at hcompl
  exact hcompl.symm

/-- **Spectral concavity and midpoint monotonicity (`thm:spectral`)**: for every graph weight `w`
and `-1 ≤ ϑ ≤ 1`,
1. `h_{k-1}^(ϑ) + h_{k+1}^(ϑ) ≤ 2 * h_k^(ϑ)` for `1 ≤ k ≤ n - 1` (`eq:spectral-concavity`),
2. `h_{n - k}^(ϑ) = h_k^(ϑ)` for `k ≤ n`, and
3. `h_k^(ϑ) ≤ h_{k+1}^(ϑ)` for `(k : ℝ) < n / 2` (`eq:monotonicity`). -/
theorem spectral_concavity_and_monotonicity [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {ϑ : ℝ} (hϑ : -1 ≤ ϑ ∧ ϑ ≤ 1) :
    (∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card V - 1 →
        tokenTopEigenvalue w (k - 1) ϑ + tokenTopEigenvalue w (k + 1) ϑ ≤
          2 * tokenTopEigenvalue w k ϑ) ∧
      (∀ k : ℕ, k ≤ Fintype.card V →
        tokenTopEigenvalue w (Fintype.card V - k) ϑ = tokenTopEigenvalue w k ϑ) ∧
      (∀ k : ℕ, (k : ℝ) < (Fintype.card V : ℝ) / 2 →
        tokenTopEigenvalue w k ϑ ≤ tokenTopEigenvalue w (k + 1) ϑ) :=
  ⟨fun _ hk1 hk2 ↦ tokenTopEigenvalue_discrete_concave hw hϑ hk1 hk2,
   fun _ hk ↦ tokenTopEigenvalue_compl w hk ϑ,
   fun _ hk ↦ tokenTopEigenvalue_mono_half_real hw hϑ hk⟩

end MidpointMonotonicity

/-! ### 3. APS Conjectures 5 and 6 (`cor:aps`) and Non-Degenerate Witness -/

section APSConjectures

variable {V : Type*}

/-- The weighted token signless Laplacian matrix `Q(F_k(G)) = D_k + A_k` is symmetric. -/
theorem isSymm_tokenSignlessLapMatrix [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    (tokenSignlessLapMatrix w k).IsSymm := by
  classical
  rw [tokenSignlessLapMatrix_def]
  exact (Matrix.isSymm_diagonal _).add (isSymm_tokenAdjMatrix w k)

/-- For a graph weight `w`, the weighted token signless Laplacian matrix
`tokenSignlessLapMatrix w k` is entrywise nonnegative. -/
theorem isEntrywiseNonneg_tokenSignlessLapMatrix [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) (k : ℕ) :
    Matrix.IsEntrywiseNonneg (tokenSignlessLapMatrix w k) := by
  classical
  intro S T
  rw [tokenSignlessLapMatrix_def, Matrix.add_apply]
  by_cases hST : S = T
  · subst hST
    rw [tokenDegMatrix_apply_diag, tokenAdjMatrix_apply_diag, add_zero]
    exact tokenDeg_nonneg hw k S
  · rw [tokenDegMatrix_apply_ne _ _ hST, zero_add]
    exact isEntrywiseNonneg_tokenAdjMatrix hw k S T

/-- At `ϑ = 1`, `tokenTopEigenvalue w k 1` equals the largest eigenvalue of
`tokenSignlessLapMatrix w k`. -/
theorem tokenTopEigenvalue_param_one [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    tokenTopEigenvalue w k 1 = (isSymm_tokenSignlessLapMatrix w k).maxEigenvalue := by
  rw [tokenTopEigenvalue_def]
  congr 1
  exact tokenHamiltonian_param_one w k

/-- At `ϑ = 0`, `tokenTopEigenvalue w k 0` equals the largest eigenvalue of `tokenAdjMatrix w k`. -/
theorem tokenTopEigenvalue_param_zero [Fintype V] (w : V → V → ℝ) (k : ℕ) :
    tokenTopEigenvalue w k 0 = (isSymm_tokenAdjMatrix w k).maxEigenvalue := by
  rw [tokenTopEigenvalue_def]
  congr 1
  exact tokenHamiltonian_param_zero w k

/-- **Weighted APS Conjecture 5 (`cor:aps`, signless Laplacian largest eigenvalue)**: for every
graph weight `w` and `(k : ℝ) < (Fintype.card V : ℝ) / 2`,
`λ_max(Q(F_k(G))) ≤ λ_max(Q(F_{k+1}(G)))`. -/
theorem aps_conjecture5_signlessLap_weighted [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    (isSymm_tokenSignlessLapMatrix w k).maxEigenvalue ≤
      (isSymm_tokenSignlessLapMatrix w (k + 1)).maxEigenvalue := by
  rw [← tokenTopEigenvalue_param_one, ← tokenTopEigenvalue_param_one]
  exact tokenTopEigenvalue_mono_half_real hw ⟨by norm_num, le_rfl⟩ hk

/-- **Weighted APS Conjecture 5 (`cor:aps`, signless Laplacian spectral radius)**: for every graph
weight `w` and `(k : ℝ) < (Fintype.card V : ℝ) / 2`,
`(tokenSignlessLapMatrix w k).realSpectralRadius ≤
(tokenSignlessLapMatrix w (k + 1)).realSpectralRadius`. -/
theorem aps_conjecture5_signlessLapSpectralRadius_weighted [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    (tokenSignlessLapMatrix w k).realSpectralRadius ≤
      (tokenSignlessLapMatrix w (k + 1)).realSpectralRadius := by
  have hk_nat : 2 * k < Fintype.card V :=
    Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  have : Nonempty (TokenConfig V k) := nonempty_tokenConfig (by omega)
  have : Nonempty (TokenConfig V (k + 1)) := nonempty_tokenConfig (by omega)
  rw [Matrix.IsSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg
      (isSymm_tokenSignlessLapMatrix w k) (isEntrywiseNonneg_tokenSignlessLapMatrix hw k),
    Matrix.IsSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg
      (isSymm_tokenSignlessLapMatrix w (k + 1))
      (isEntrywiseNonneg_tokenSignlessLapMatrix hw (k + 1))]
  exact aps_conjecture5_signlessLap_weighted hw hk

/-- **Weighted APS Conjecture 6 (`cor:aps`, adjacency largest eigenvalue)**: for every graph weight
`w` and `(k : ℝ) < (Fintype.card V : ℝ) / 2`,
`λ_max(A(F_k(G))) ≤ λ_max(A(F_{k+1}(G)))`. -/
theorem aps_conjecture6_adj_weighted [Fintype V] {w : V → V → ℝ} (hw : IsGraphWeight w)
    {k : ℕ} (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    (isSymm_tokenAdjMatrix w k).maxEigenvalue ≤
      (isSymm_tokenAdjMatrix w (k + 1)).maxEigenvalue := by
  rw [← tokenTopEigenvalue_param_zero, ← tokenTopEigenvalue_param_zero]
  exact tokenTopEigenvalue_mono_half_real hw ⟨by norm_num, by norm_num⟩ hk

/-- **Weighted APS Conjecture 6 (`cor:aps`, adjacency spectral radius)**: for every graph weight `w`
and `(k : ℝ) < (Fintype.card V : ℝ) / 2`,
`(tokenAdjMatrix w k).realSpectralRadius ≤ (tokenAdjMatrix w (k + 1)).realSpectralRadius`. -/
theorem aps_conjecture6_adjSpectralRadius_weighted [Fintype V] {w : V → V → ℝ}
    (hw : IsGraphWeight w) {k : ℕ} (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    (tokenAdjMatrix w k).realSpectralRadius ≤
      (tokenAdjMatrix w (k + 1)).realSpectralRadius := by
  have hk_nat : 2 * k < Fintype.card V :=
    Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  have : Nonempty (TokenConfig V k) := nonempty_tokenConfig (by omega)
  have : Nonempty (TokenConfig V (k + 1)) := nonempty_tokenConfig (by omega)
  rw [Matrix.IsSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg
      (isSymm_tokenAdjMatrix w k) (isEntrywiseNonneg_tokenAdjMatrix hw k),
    Matrix.IsSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg
      (isSymm_tokenAdjMatrix w (k + 1)) (isEntrywiseNonneg_tokenAdjMatrix hw (k + 1))]
  exact aps_conjecture6_adj_weighted hw hk

/-- **Unweighted APS Conjecture 5 (`cor:aps`, signless Laplacian largest eigenvalue)**: for every
finite simple graph `G` and `(k : ℝ) < (Fintype.card V : ℝ) / 2`,
`((tokenGraph G k).isSymm_signlessLapMatrix ℝ).maxEigenvalue ≤
((tokenGraph G (k + 1)).isSymm_signlessLapMatrix ℝ).maxEigenvalue`. -/
theorem aps_conjecture5_signlessLap_simpleGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    ((tokenGraph G k).isSymm_signlessLapMatrix ℝ).maxEigenvalue ≤
      ((tokenGraph G (k + 1)).isSymm_signlessLapMatrix ℝ).maxEigenvalue := by
  have h1 : ((tokenGraph G k).isSymm_signlessLapMatrix ℝ).maxEigenvalue =
      (isSymm_tokenSignlessLapMatrix (simpleGraphWeight G) k).maxEigenvalue := by
    congr 1
    exact (tokenSignlessLapMatrix_simpleGraphWeight G k).symm
  have h2 : ((tokenGraph G (k + 1)).isSymm_signlessLapMatrix ℝ).maxEigenvalue =
      (isSymm_tokenSignlessLapMatrix (simpleGraphWeight G) (k + 1)).maxEigenvalue := by
    congr 1
    exact (tokenSignlessLapMatrix_simpleGraphWeight G (k + 1)).symm
  rw [h1, h2]
  exact aps_conjecture5_signlessLap_weighted (isGraphWeight_simpleGraphWeight G) hk

/-- **Unweighted APS Conjecture 5 (`cor:aps`, signless Laplacian spectral radius)**: for every
finite simple graph `G` and `(k : ℝ) < (Fintype.card V : ℝ) / 2`,
`(tokenGraph G k).signlessLapSpectralRadius ≤
(tokenGraph G (k + 1)).signlessLapSpectralRadius`. -/
theorem aps_conjecture5_signlessLapSpectralRadius_simpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    (tokenGraph G k).signlessLapSpectralRadius ≤
      (tokenGraph G (k + 1)).signlessLapSpectralRadius := by
  have hk_nat : 2 * k < Fintype.card V :=
    Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  have : Nonempty (TokenConfig V k) := nonempty_tokenConfig (by omega)
  have : Nonempty (TokenConfig V (k + 1)) := nonempty_tokenConfig (by omega)
  rw [SimpleGraph.signlessLapSpectralRadius_eq_maxEigenvalue,
    SimpleGraph.signlessLapSpectralRadius_eq_maxEigenvalue]
  exact aps_conjecture5_signlessLap_simpleGraph G hk

/-- **Unweighted APS Conjecture 6 (`cor:aps`, adjacency largest eigenvalue)**: for every finite
simple graph `G` and `(k : ℝ) < (Fintype.card V : ℝ) / 2`,
`((tokenGraph G k).isSymm_adjMatrix (α := ℝ)).maxEigenvalue ≤
((tokenGraph G (k + 1)).isSymm_adjMatrix (α := ℝ)).maxEigenvalue`. -/
theorem aps_conjecture6_adj_simpleGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    ((tokenGraph G k).isSymm_adjMatrix (α := ℝ)).maxEigenvalue ≤
      ((tokenGraph G (k + 1)).isSymm_adjMatrix (α := ℝ)).maxEigenvalue := by
  have h1 : ((tokenGraph G k).isSymm_adjMatrix (α := ℝ)).maxEigenvalue =
      (isSymm_tokenAdjMatrix (simpleGraphWeight G) k).maxEigenvalue := by
    congr 1
    exact (tokenAdjMatrix_simpleGraphWeight G k).symm
  have h2 : ((tokenGraph G (k + 1)).isSymm_adjMatrix (α := ℝ)).maxEigenvalue =
      (isSymm_tokenAdjMatrix (simpleGraphWeight G) (k + 1)).maxEigenvalue := by
    congr 1
    exact (tokenAdjMatrix_simpleGraphWeight G (k + 1)).symm
  rw [h1, h2]
  exact aps_conjecture6_adj_weighted (isGraphWeight_simpleGraphWeight G) hk

/-- **Unweighted APS Conjecture 6 (`cor:aps`, adjacency spectral radius)**: for every finite simple
graph `G` and `(k : ℝ) < (Fintype.card V : ℝ) / 2`,
`(tokenGraph G k).adjSpectralRadius ≤ (tokenGraph G (k + 1)).adjSpectralRadius`. -/
theorem aps_conjecture6_adjSpectralRadius_simpleGraph [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (hk : (k : ℝ) < (Fintype.card V : ℝ) / 2) :
    (tokenGraph G k).adjSpectralRadius ≤ (tokenGraph G (k + 1)).adjSpectralRadius := by
  have hk_nat : 2 * k < Fintype.card V :=
    Nat.cast_lt (α := ℝ).mp (by push_cast; linarith)
  have : Nonempty (TokenConfig V k) := nonempty_tokenConfig (by omega)
  have : Nonempty (TokenConfig V (k + 1)) := nonempty_tokenConfig (by omega)
  rw [SimpleGraph.adjSpectralRadius_eq_maxEigenvalue,
    SimpleGraph.adjSpectralRadius_eq_maxEigenvalue]
  exact aps_conjecture6_adj_simpleGraph G hk

/-- Non-degenerate `Fin 4` witness (`K_4` with `k = 1`, `ϑ = 1 / 2`) verifying joint
satisfiability of `IsGraphWeight w`, `w 0 1 = 1`, `-1 ≤ ϑ ≤ 1`, `1 ≤ k ≤ n - 1`, and
`k < n / 2`, together with the resulting concavity and APS monotonicity inequalities. -/
theorem exists_spectralConcavity_witness_fin_four :
    ∃ (w : Fin 4 → Fin 4 → ℝ) (ϑ : ℝ) (k : ℕ),
      IsGraphWeight w ∧ w 0 1 = 1 ∧ (-1 ≤ ϑ ∧ ϑ ≤ 1) ∧
        1 ≤ k ∧ k ≤ Fintype.card (Fin 4) - 1 ∧
        (k : ℝ) < (Fintype.card (Fin 4) : ℝ) / 2 ∧
        tokenTopEigenvalue w (k - 1) ϑ + tokenTopEigenvalue w (k + 1) ϑ ≤
          2 * tokenTopEigenvalue w k ϑ ∧
        tokenTopEigenvalue w k ϑ ≤ tokenTopEigenvalue w (k + 1) ϑ ∧
        (tokenGraph (⊤ : SimpleGraph (Fin 4)) k).adjSpectralRadius = 3 ∧
        3 ≤ (tokenGraph (⊤ : SimpleGraph (Fin 4)) (k + 1)).adjSpectralRadius ∧
        (tokenGraph (⊤ : SimpleGraph (Fin 4)) k).signlessLapSpectralRadius = 6 ∧
        6 ≤ (tokenGraph (⊤ : SimpleGraph (Fin 4)) (k + 1)).signlessLapSpectralRadius := by
  let G : SimpleGraph (Fin 4) := ⊤
  let w : Fin 4 → Fin 4 → ℝ := simpleGraphWeight G
  have hw : IsGraphWeight w := isGraphWeight_simpleGraphWeight G
  have hw01 : w 0 1 = 1 := simpleGraphWeight_of_adj (by decide : G.Adj 0 1)
  have hϑ : (-1 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hk1 : 1 ≤ (1 : ℕ) := le_rfl
  have hk2 : (1 : ℕ) ≤ Fintype.card (Fin 4) - 1 := by norm_num [Fintype.card_fin]
  have hk_real : ((1 : ℕ) : ℝ) < (Fintype.card (Fin 4) : ℝ) / 2 := by
    norm_num [Fintype.card_fin]
  have hadj1 : (tokenGraph G 1).adjSpectralRadius = 3 := by
    rw [(tokenGraphOneIso G).adjSpectralRadius_eq, SimpleGraph.adjSpectralRadius_top,
      Fintype.card_fin]
    norm_num
  have hq1 : (tokenGraph G 1).signlessLapSpectralRadius = 6 := by
    rw [(tokenGraphOneIso G).signlessLapSpectralRadius_eq,
      SimpleGraph.signlessLapSpectralRadius_top, Fintype.card_fin]
    norm_num
  refine ⟨w, 1 / 2, 1, hw, hw01, hϑ, hk1, hk2, hk_real,
    tokenTopEigenvalue_discrete_concave hw hϑ hk1 hk2,
    tokenTopEigenvalue_mono_half_real hw hϑ hk_real, hadj1, ?_, hq1, ?_⟩
  · simpa only [hadj1] using aps_conjecture6_adjSpectralRadius_simpleGraph G hk_real
  · simpa only [hq1] using aps_conjecture5_signlessLapSpectralRadius_simpleGraph G hk_real

end APSConjectures

end Papers.arxiv_2609_25037
