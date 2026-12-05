module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shisheng Li, "Asymptotics of the Tchoukaillon array and a conjecture of Beluhov",
arXiv:2608.17517v1, https://arxiv.org/abs/2608.17517. Original paper copyright (c) 2026
Shisheng Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2608_17517.Trace

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Trace Drops, Mass Estimates, Conjugate Widths, and Divergence

Formalization of §3 and §4.1–§4.2 of Shisheng Li, *Asymptotics of the Tchoukaillon array and a
conjecture of Beluhov* (`tchoukaillon.tex`, lines 490–693 and
763–769):

1. **Trace drops, monotonicity, and two-sided mass estimate (§3)**: definition of the step drops
   `tchoukaillonDropA` (`a_k = ⌊Y_{k - 1} / k⌋`) and `tchoukaillonDropB`
   (`b_k = ⌊X_{k - 1} / k⌋`), monotonicity on `Set.Ici 2`, the `{0, 1}` difference bound
   `a_k - b_k ∈ {0, 1}`, and the two-sided near-invariant bounds
   `2 M - 1 ≤ k (X_k + Y_k) ≤ 2 M - 1 + k (k - 1)` together with endpoint bounds at
   `N = i + j + 1` and the quadratic cap `M ≤ N ^ 2`.
2. **Tail sums, conjugate widths, interlacing, and divergence (§4.1–§4.2)**: downward telescoping
   of `X` and `Y` into drop tails, area decompositions of `M`, conjugate level-widths
   `tchoukaillonWidthR` (`R_m`) and `tchoukaillonWidthS` (`S_m`), crossing-index
   characterizations, layer-cake tail identities `sum_tchoukaillonDropB_tail_eq_layer` and
   `sum_tchoukaillonDropA_tail_eq_layer`, width readings of `M`, interlacing
   `R_{m + 1} ≤ S_m ≤ R_m` with `R_1 = N`, concrete width table at `(5, 9)` (`M = 100`), and
   divergence of `R_m` and `S_m` along `Filter.cofinite` and `tchoukaillonLocate`.

## Main declarations

- `tchoukaillonDropA`, `tchoukaillonDropB`, `tchoukaillonTraceX_pred_eq_add_dropA`,
  `tchoukaillonTraceY_pred_eq_add_dropB`, `antitoneOn_tchoukaillonDropA`,
  `antitoneOn_tchoukaillonDropB`, `tchoukaillonDropB_le_dropA`,
  `tchoukaillonDropA_le_dropB_add_one`, `tchoukaillonDrop_sub_mem`: step drops and their
  monotonicity and `{0, 1}` gap properties.
- `two_mul_tchoukaillon_sub_one_le`, `mul_trace_sum_le_two_mul_tchoukaillon`,
  `tchoukaillon_mass_bounds`, `tchoukaillon_endpoint_bounds`, `tchoukaillon_le_sq_N`:
  two-sided mass bounds for `k (X_k + Y_k)`, endpoint specialization, and `M ≤ (i + j + 1) ^ 2`.
- `tchoukaillonTraceX_eq_add_sum_dropA`, `tchoukaillonTraceY_eq_add_sum_dropB`,
  `tchoukaillon_eq_add_sum_dropB`, `tchoukaillon_eq_add_sum_dropA`,
  `tchoukaillonDropA_eq_div_tail`, `tchoukaillonDropB_eq_div_tail`: tail sums, drop-area
  formulas for `M`, and downward drop recurrences.
- `tchoukaillonWidthR`, `tchoukaillonWidthS`, `le_tchoukaillonWidthR_iff`,
  `le_tchoukaillonWidthS_iff`, `sum_tchoukaillonDropB_tail_eq_layer`,
  `sum_tchoukaillonDropA_tail_eq_layer`, `tchoukaillon_eq_add_sum_widthS`,
  `tchoukaillon_eq_add_sum_widthR`, `tchoukaillonWidth_interlace`, `tchoukaillonWidthR_one`,
  `tendsto_tchoukaillonWidthR_cofinite`, `tendsto_tchoukaillonWidthS_cofinite`,
  `tendsto_tchoukaillonWidthR_locate`, `tendsto_tchoukaillonWidthS_locate`: conjugate widths,
  layer-cake tail identities, row-sum formulas, interlacing, and divergence.

## Source correspondence

- §3 (, `\eqref{eq:ab}`, , `\eqref{eq:abdiff}`,
  , `\eqref{eq:mass}`, `\eqref{eq:massN}`, lines 490–555):
  `tchoukaillonDropA`, `tchoukaillonDropB`, `antitoneOn_tchoukaillonDropA`,
  `antitoneOn_tchoukaillonDropB`, `tchoukaillonDrop_sub_mem`, `tchoukaillon_mass_bounds`,
  `tchoukaillon_endpoint_bounds`, `tchoukaillon_le_sq_N`.
- §4.1–§4.2 (, `\eqref{eq:tails}`, `\eqref{eq:Msum}`, `\eqref{eq:abrec}`,
  `\eqref{eq:width}`, `\eqref{eq:layer}`, `\eqref{eq:MsumRS}`, ,
  `\eqref{eq:interlace}`, , , lines 558–693 and
  763–769): `tchoukaillonTraceX_eq_add_sum_dropA`, `tchoukaillonTraceY_eq_add_sum_dropB`,
  `tchoukaillon_eq_add_sum_dropB`, `tchoukaillon_eq_add_sum_dropA`,
  `tchoukaillonDropA_eq_div_tail`, `tchoukaillonDropB_eq_div_tail`, `tchoukaillonWidthR`,
  `tchoukaillonWidthS`, `sum_tchoukaillonDropB_tail_eq_layer`,
  `sum_tchoukaillonDropA_tail_eq_layer`, `tchoukaillon_eq_add_sum_widthS`,
  `tchoukaillon_eq_add_sum_widthR`, `tchoukaillonWidth_interlace`, `tchoukaillonWidthR_one`,
  `tchoukaillonWidth_five_nine`, `two_mul_tchoukaillon_sub_one_lt_widthR`,
  `tendsto_tchoukaillonWidthR_cofinite`, `tendsto_tchoukaillonWidthS_cofinite`,
  `tendsto_tchoukaillonWidthR_locate`, `tendsto_tchoukaillonWidthS_locate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17517

/-! ### §3 Trace drops and monotonicity -/

/-- The `X`-coordinate step drop `a_k` of the Tchoukaillon trace for cell `(i, j)` at order `k`:
equal to `tchoukaillonTraceY i j (k - 1) / k` for `2 ≤ k`, and `0` for `k < 2`. -/
def tchoukaillonDropA (i j k : ℕ) : ℕ :=
  if 2 ≤ k then tchoukaillonTraceY i j (k - 1) / k else 0

/-- The `Y`-coordinate step drop `b_k` of the Tchoukaillon trace for cell `(i, j)` at order `k`:
equal to `tchoukaillonTraceX i j (k - 1) / k` for `2 ≤ k`, and `0` for `k < 2`. -/
def tchoukaillonDropB (i j k : ℕ) : ℕ :=
  if 2 ≤ k then tchoukaillonTraceX i j (k - 1) / k else 0

/-- Definitional unfolding of `tchoukaillonDropA`. -/
theorem tchoukaillonDropA_def (i j k : ℕ) :
    tchoukaillonDropA i j k = if 2 ≤ k then tchoukaillonTraceY i j (k - 1) / k else 0 := by
  rfl

/-- Definitional unfolding of `tchoukaillonDropB`. -/
theorem tchoukaillonDropB_def (i j k : ℕ) :
    tchoukaillonDropB i j k = if 2 ≤ k then tchoukaillonTraceX i j (k - 1) / k else 0 := by
  rfl

@[simp] theorem tchoukaillonDropA_zero (i j : ℕ) : tchoukaillonDropA i j 0 = 0 := by rfl
@[simp] theorem tchoukaillonDropA_one (i j : ℕ) : tchoukaillonDropA i j 1 = 0 := by rfl
@[simp] theorem tchoukaillonDropB_zero (i j : ℕ) : tchoukaillonDropB i j 0 = 0 := by rfl
@[simp] theorem tchoukaillonDropB_one (i j : ℕ) : tchoukaillonDropB i j 1 = 0 := by rfl

/-- For every order `k ≥ 2`, the `X`-drop `tchoukaillonDropA i j k` equals
`tchoukaillonTraceY i j (k - 1) / k`. -/
theorem tchoukaillonDropA_of_ge {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonDropA i j k = tchoukaillonTraceY i j (k - 1) / k := by
  rw [tchoukaillonDropA_def, ite_eq_left hk]

/-- For every order `k ≥ 2`, the `Y`-drop `tchoukaillonDropB i j k` equals
`tchoukaillonTraceX i j (k - 1) / k`. -/
theorem tchoukaillonDropB_of_ge {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonDropB i j k = tchoukaillonTraceX i j (k - 1) / k := by
  rw [tchoukaillonDropB_def, ite_eq_left hk]

/-- For every order `k ≥ 2`, `X_k = X_{k - 1} - a_k`. -/
theorem tchoukaillonTraceX_eq_sub_drop {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceX i j k = tchoukaillonTraceX i j (k - 1) - tchoukaillonDropA i j k := by
  rw [tchoukaillonTraceX_succ hk, tchoukaillonDropA_of_ge hk]

/-- For every order `k ≥ 2`, `Y_k = Y_{k - 1} - b_k`. -/
theorem tchoukaillonTraceY_eq_sub_drop {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceY i j k = tchoukaillonTraceY i j (k - 1) - tchoukaillonDropB i j k := by
  rw [tchoukaillonTraceY_succ hk, tchoukaillonDropB_of_ge hk]

/-- Additive step form for `X` drops: for every order `k ≥ 2`, `X_{k - 1} = X_k + a_k`. -/
theorem tchoukaillonTraceX_pred_eq_add_dropA {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceX i j (k - 1) = tchoukaillonTraceX i j k + tchoukaillonDropA i j k := by
  have hle := div_tchoukaillonTraceY_le (i := i) (j := j) hk
  rw [tchoukaillonTraceX_eq_sub_drop hk, tchoukaillonDropA_of_ge hk]
  omega

/-- Additive step form for `Y` drops: for every order `k ≥ 2`, `Y_{k - 1} = Y_k + b_k`. -/
theorem tchoukaillonTraceY_pred_eq_add_dropB {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceY i j (k - 1) = tchoukaillonTraceY i j k + tchoukaillonDropB i j k := by
  have hle := div_tchoukaillonTraceX_le (i := i) (j := j) hk
  rw [tchoukaillonTraceY_eq_sub_drop hk, tchoukaillonDropB_of_ge hk]
  omega

/-- Beyond the stabilizing order `i + j + 1`, the drop `tchoukaillonDropA i j k` vanishes. -/
theorem tchoukaillonDropA_eq_zero_of_gt {i j k : ℕ} (hk : i + j + 1 < k) :
    tchoukaillonDropA i j k = 0 := by
  rw [tchoukaillonDropA_of_ge (by omega), tchoukaillonTraceY_stationary (by omega)]
  exact Nat.div_eq_of_lt hk

/-- Beyond the stabilizing order `i + j + 1`, the drop `tchoukaillonDropB i j k` vanishes. -/
theorem tchoukaillonDropB_eq_zero_of_gt {i j k : ℕ} (hk : i + j + 1 < k) :
    tchoukaillonDropB i j k = 0 := by
  rw [tchoukaillonDropB_of_ge (by omega), tchoukaillonTraceX_stationary (by omega)]
  exact Nat.div_eq_of_lt (by omega)

private lemma antitoneOn_of_succ_le {f : ℕ → ℕ} (hstep : ∀ k, 1 ≤ k → f (k + 1) ≤ f k) :
    AntitoneOn f (Set.Ici 1) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  clear hk₂
  have h1 : 1 ≤ k₁ := hk₁
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk₁₂
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact le_trans (hstep (k₁ + d) (by omega)) (ih (by omega))

private lemma antitoneOn_tchoukaillonTraceX (i j : ℕ) :
    AntitoneOn (tchoukaillonTraceX i j) (Set.Ici 1) :=
  antitoneOn_of_succ_le fun k hk ↦ by
    rw [tchoukaillonTraceX_succ (by omega), Nat.add_sub_cancel]
    exact Nat.sub_le _ _

private lemma antitoneOn_tchoukaillonTraceY (i j : ℕ) :
    AntitoneOn (tchoukaillonTraceY i j) (Set.Ici 1) :=
  antitoneOn_of_succ_le fun k hk ↦ by
    rw [tchoukaillonTraceY_succ (by omega), Nat.add_sub_cancel]
    exact Nat.sub_le _ _

/-- The drop sequence `k ↦ tchoukaillonDropA i j k` is nonincreasing for `k ≥ 2`. -/
theorem antitoneOn_tchoukaillonDropA (i j : ℕ) :
    AntitoneOn (tchoukaillonDropA i j) (Set.Ici 2) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  have hk₁' : 2 ≤ k₁ := hk₁
  have hk₂' : 2 ≤ k₂ := hk₂
  rw [tchoukaillonDropA_of_ge hk₁', tchoukaillonDropA_of_ge hk₂']
  have hY : tchoukaillonTraceY i j (k₂ - 1) ≤ tchoukaillonTraceY i j (k₁ - 1) :=
    antitoneOn_tchoukaillonTraceY i j (by change 1 ≤ _; omega) (by change 1 ≤ _; omega) (by omega)
  exact le_trans (Nat.div_le_div_right hY) (Nat.div_le_div_left hk₁₂ (by omega))

/-- The drop sequence `k ↦ tchoukaillonDropB i j k` is nonincreasing for `k ≥ 2`. -/
theorem antitoneOn_tchoukaillonDropB (i j : ℕ) :
    AntitoneOn (tchoukaillonDropB i j) (Set.Ici 2) := by
  intro k₁ hk₁ k₂ hk₂ hk₁₂
  have hk₁' : 2 ≤ k₁ := hk₁
  have hk₂' : 2 ≤ k₂ := hk₂
  rw [tchoukaillonDropB_of_ge hk₁', tchoukaillonDropB_of_ge hk₂']
  have hX : tchoukaillonTraceX i j (k₂ - 1) ≤ tchoukaillonTraceX i j (k₁ - 1) :=
    antitoneOn_tchoukaillonTraceX i j (by change 1 ≤ _; omega) (by change 1 ≤ _; omega) (by omega)
  exact le_trans (Nat.div_le_div_right hX) (Nat.div_le_div_left hk₁₂ (by omega))

/-- At every order `k`, `tchoukaillonDropB i j k ≤ tchoukaillonDropA i j k`. -/
theorem tchoukaillonDropB_le_dropA (i j k : ℕ) :
    tchoukaillonDropB i j k ≤ tchoukaillonDropA i j k := by
  rw [tchoukaillonDropB_def, tchoukaillonDropA_def]
  split_ifs with hk
  · exact Nat.div_le_div_right (Nat.le_of_lt (tchoukaillonTrace_lt (by omega)))
  · exact le_rfl

/-- At every order `k`, `tchoukaillonDropA i j k ≤ tchoukaillonDropB i j k + 1`. -/
theorem tchoukaillonDropA_le_dropB_add_one (i j k : ℕ) :
    tchoukaillonDropA i j k ≤ tchoukaillonDropB i j k + 1 := by
  rw [tchoukaillonDropA_def, tchoukaillonDropB_def]
  split_ifs with hk
  · have hlt := tchoukaillonTrace_lt (i := i) (j := j) (k := k - 1) (by omega)
    have hgap := (tchoukaillonTrace_gap (i := i) (j := j) (k := k - 1) (by omega)).2
    calc
      tchoukaillonTraceY i j (k - 1) / k ≤ (tchoukaillonTraceX i j (k - 1) + k) / k :=
        Nat.div_le_div_right (by omega)
      _ = tchoukaillonTraceX i j (k - 1) / k + 1 := Nat.add_div_right _ (by omega)
  · omega

/-- For every order `k ≥ 2`, the integer difference `a_k - b_k` lies in `{0, 1}`. -/
theorem tchoukaillonDrop_sub_mem {i j k : ℕ} (hk : 2 ≤ k) :
    ((tchoukaillonDropA i j k : ℤ) - (tchoukaillonDropB i j k : ℤ)) ∈ ({0, 1} : Set ℤ) := by
  have hle := tchoukaillonDropB_le_dropA i j k
  have hge := tchoukaillonDropA_le_dropB_add_one i j k
  rw [tchoukaillonDropA_of_ge hk, tchoukaillonDropB_of_ge hk] at hle hge ⊢
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  omega

/-! ### §3 Two-sided mass estimate -/

private lemma mass_succ_identity (i j k : ℕ) (hk : 1 ≤ k) :
    (k + 1) * (tchoukaillonTraceX i j (k + 1) + tchoukaillonTraceY i j (k + 1)) =
      k * (tchoukaillonTraceX i j k + tchoukaillonTraceY i j k) +
        (tchoukaillonTraceX i j k % (k + 1) + tchoukaillonTraceY i j k % (k + 1)) := by
  have hx := tchoukaillonTraceX_pred_eq_add_dropA (i := i) (j := j) (k := k + 1) (by omega)
  have hy := tchoukaillonTraceY_pred_eq_add_dropB (i := i) (j := j) (k := k + 1) (by omega)
  rw [Nat.add_sub_cancel, tchoukaillonDropA_of_ge (by omega), Nat.add_sub_cancel] at hx
  rw [Nat.add_sub_cancel, tchoukaillonDropB_of_ge (by omega), Nat.add_sub_cancel] at hy
  have hdx := (Nat.div_add_mod (tchoukaillonTraceX i j k) (k + 1)).symm
  have hdy := (Nat.div_add_mod (tchoukaillonTraceY i j k) (k + 1)).symm
  nlinarith

/-- Lower mass bound: for every order `k ≥ 1`,
`2 * tchoukaillon i j - 1 ≤ k * (tchoukaillonTraceX i j k + tchoukaillonTraceY i j k)`. -/
theorem two_mul_tchoukaillon_sub_one_le {i j k : ℕ} (hk : 1 ≤ k) :
    2 * tchoukaillon i j - 1 ≤ k * (tchoukaillonTraceX i j k + tchoukaillonTraceY i j k) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    have hpos := tchoukaillon_pos i j
    simp only [Nat.add_zero, Nat.one_mul, tchoukaillonTraceX_one, tchoukaillonTraceY_one]
    omega
  | succ d ih =>
    have hstep := mass_succ_identity i j (1 + d) (by omega)
    have hprev := ih (by omega)
    rw [show 1 + (d + 1) = (1 + d) + 1 by omega]
    omega

/-- Upper mass bound: for every order `k ≥ 1`,
`k * (tchoukaillonTraceX i j k + tchoukaillonTraceY i j k) ≤
  2 * tchoukaillon i j - 1 + k * (k - 1)`. -/
theorem mul_trace_sum_le_two_mul_tchoukaillon {i j k : ℕ} (hk : 1 ≤ k) :
    k * (tchoukaillonTraceX i j k + tchoukaillonTraceY i j k) ≤
      2 * tchoukaillon i j - 1 + k * (k - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero =>
    have hpos := tchoukaillon_pos i j
    simp only [Nat.add_zero, Nat.one_mul, Nat.sub_self, Nat.mul_zero,
      tchoukaillonTraceX_one, tchoukaillonTraceY_one]
    omega
  | succ d ih =>
    set k' := 1 + d
    have hstep := mass_succ_identity i j k' (by omega)
    have hprev := ih (by omega)
    have hrx : tchoukaillonTraceX i j k' % (k' + 1) ≤ k' :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hry : tchoukaillonTraceY i j k' % (k' + 1) ≤ k' :=
      Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
    have hquad : k' * (k' - 1) + 2 * k' = (k' + 1) * k' := by
      rw [show k' - 1 = d by omega]
      change (1 + d) * d + 2 * (1 + d) = (1 + d + 1) * (1 + d)
      ring
    rw [show 1 + (d + 1) = k' + 1 by omega, show k' + 1 - 1 = k' by omega]
    omega

/-- Two-sided mass estimate for `1 ≤ k ≤ i + j + 1`: `k * (X_k + Y_k)` lies between
`2 * tchoukaillon i j - 1` and `2 * tchoukaillon i j - 1 + k * (k - 1)`. -/
theorem tchoukaillon_mass_bounds {i j k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ i + j + 1) :
    2 * tchoukaillon i j - 1 ≤ k * (tchoukaillonTraceX i j k + tchoukaillonTraceY i j k) ∧
      k * (tchoukaillonTraceX i j k + tchoukaillonTraceY i j k) ≤
        2 * tchoukaillon i j - 1 + k * (k - 1) := by
  rcases eq_or_lt_of_le hkN with rfl | hklt
  · rw [tchoukaillonTraceX_end, tchoukaillonTraceY_end]
    have hlow := two_mul_tchoukaillon_sub_one_le (i := i) (j := j) hk
    have hhigh := mul_trace_sum_le_two_mul_tchoukaillon (i := i) (j := j) hk
    rw [tchoukaillonTraceX_end, tchoukaillonTraceY_end] at hlow hhigh
    exact ⟨hlow, hhigh⟩
  · have hltY := lt_tchoukaillonTraceY hk hklt
    exact ⟨two_mul_tchoukaillon_sub_one_le hk,
      le_trans (by omega) (mul_trace_sum_le_two_mul_tchoukaillon hk)⟩

/-- Endpoint specialization of the two-sided mass estimate at the stabilizing order
`N = i + j + 1`: `(i + j + 1) * (i + 1) ≤ 2 * tchoukaillon i j - 1` and
`2 * tchoukaillon i j - 1 ≤ (i + j + 1) * (i + (i + j + 1))`. -/
theorem tchoukaillon_endpoint_bounds (i j : ℕ) :
    (i + j + 1) * (i + 1) ≤ 2 * tchoukaillon i j - 1 ∧
      2 * tchoukaillon i j - 1 ≤ (i + j + 1) * (i + (i + j + 1)) := by
  obtain ⟨hlow, hhigh⟩ :=
    tchoukaillon_mass_bounds (i := i) (j := j) (k := i + j + 1) (by omega) le_rfl
  rw [tchoukaillonTraceX_end, tchoukaillonTraceY_end] at hlow hhigh
  have hmul : (i + j + 1) * (i + 1) + (i + j + 1) * (i + j + 1 - 1) =
      (i + j + 1) * (i + (i + j + 1)) := by
    rw [Nat.add_sub_cancel]; ring
  exact ⟨by omega, hlow⟩

/-- Quadratic upper bound `tchoukaillon i j ≤ (i + j + 1) ^ 2` on every entry of the limiting
Tchoukaillon array. -/
theorem tchoukaillon_le_sq_N (i j : ℕ) : tchoukaillon i j ≤ (i + j + 1) ^ 2 := by
  have hpos := tchoukaillon_pos i j
  have hup := (tchoukaillon_endpoint_bounds i j).2
  set N := i + j + 1
  have hmul : N * (i + N) ≤ N * (2 * N - 1) := Nat.mul_le_mul_left N (by omega)
  have hsq : N * (2 * N - 1) + N = 2 * N ^ 2 := by
    have hsub : 2 * N - 1 + 1 = 2 * N := by omega
    calc
      N * (2 * N - 1) + N = N * (2 * N - 1 + 1) := by ring
      _ = 2 * N ^ 2 := by rw [hsub]; ring
  omega

/-! ### §4.1–§4.2 Tail sums, conjugate widths, interlacing, and divergence -/

private lemma sum_tail_telescope {N k : ℕ} {X a : ℕ → ℕ}
    (hstep : ∀ l, 2 ≤ l → X (l - 1) = X l + a l)
    (hstat : ∀ l, N ≤ l → X l = X N) (hk : 2 ≤ k) :
    X (k - 1) = X N + ∑ l ∈ Finset.Icc k N, a l := by
  by_cases hkN : k ≤ N
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkN
    induction d generalizing k with
    | zero =>
      obtain rfl : k = N := by omega
      rw [Finset.Icc_self, Finset.sum_singleton, hstep k hk]
    | succ d ih =>
      have hstep_next := ih (k := k + 1) (by omega) (by omega) (by omega)
      rw [Nat.add_sub_cancel] at hstep_next
      have hins : Finset.Icc k N = insert k (Finset.Icc (k + 1) N) := by
        ext l; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hstep k hk, hstep_next, hins, Finset.sum_insert (by simp)]
      omega
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, Nat.add_zero]
    exact hstat (k - 1) (by omega)

/-- Downward telescope for `tchoukaillonTraceX`: for every `k ≥ 2`, `X_{k - 1}` equals `i`
plus the tail sum of drops `a_l` over `k ≤ l ≤ i + j + 1`. -/
theorem tchoukaillonTraceX_eq_add_sum_dropA {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceX i j (k - 1) =
      i + ∑ l ∈ Finset.Icc k (i + j + 1), tchoukaillonDropA i j l := by
  have h := sum_tail_telescope (N := i + j + 1) (X := tchoukaillonTraceX i j)
    (a := tchoukaillonDropA i j) (fun _ hl ↦ tchoukaillonTraceX_pred_eq_add_dropA hl)
    (fun _ hl ↦ by rw [tchoukaillonTraceX_stationary hl, tchoukaillonTraceX_end]) hk
  rwa [tchoukaillonTraceX_end] at h

/-- Downward telescope for `tchoukaillonTraceY`: for every `k ≥ 2`, `Y_{k - 1}` equals
`i + j + 1` plus the tail sum of drops `b_l` over `k ≤ l ≤ i + j + 1`. -/
theorem tchoukaillonTraceY_eq_add_sum_dropB {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonTraceY i j (k - 1) =
      (i + j + 1) + ∑ l ∈ Finset.Icc k (i + j + 1), tchoukaillonDropB i j l := by
  have h := sum_tail_telescope (N := i + j + 1) (X := tchoukaillonTraceY i j)
    (a := tchoukaillonDropB i j) (fun _ hl ↦ tchoukaillonTraceY_pred_eq_add_dropB hl)
    (fun _ hl ↦ by rw [tchoukaillonTraceY_stationary hl, tchoukaillonTraceY_end]) hk
  rwa [tchoukaillonTraceY_end] at h

/-- Total `b`-drop decomposition of `tchoukaillon i j`:
`tchoukaillon i j = (i + j + 1) + ∑ k ∈ Finset.Icc 2 (i + j + 1), tchoukaillonDropB i j k`. -/
theorem tchoukaillon_eq_add_sum_dropB (i j : ℕ) :
    tchoukaillon i j =
      (i + j + 1) + ∑ k ∈ Finset.Icc 2 (i + j + 1), tchoukaillonDropB i j k := by
  simpa using tchoukaillonTraceY_eq_add_sum_dropB (i := i) (j := j) (k := 2) le_rfl

/-- Total `a`-drop decomposition of `tchoukaillon i j`:
`tchoukaillon i j = i + 1 + ∑ k ∈ Finset.Icc 2 (i + j + 1), tchoukaillonDropA i j k`. -/
theorem tchoukaillon_eq_add_sum_dropA (i j : ℕ) :
    tchoukaillon i j =
      i + 1 + ∑ k ∈ Finset.Icc 2 (i + j + 1), tchoukaillonDropA i j k := by
  have h := tchoukaillonTraceX_eq_add_sum_dropA (i := i) (j := j) (k := 2) le_rfl
  have hpos := tchoukaillon_pos i j
  rw [show (2 - 1 : ℕ) = 1 from rfl, tchoukaillonTraceX_one] at h
  omega

/-- Downward recurrence for `tchoukaillonDropA`: for `k ≥ 2`, `a_k` is the floor quotient by `k`
of `(i + j + 1)` plus the `b`-drop tail from `k` to `i + j + 1`. -/
theorem tchoukaillonDropA_eq_div_tail {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonDropA i j k =
      ((i + j + 1) + ∑ l ∈ Finset.Icc k (i + j + 1), tchoukaillonDropB i j l) / k := by
  rw [tchoukaillonDropA_of_ge hk, tchoukaillonTraceY_eq_add_sum_dropB hk]

/-- Downward recurrence for `tchoukaillonDropB`: for `k ≥ 2`, `b_k` is the floor quotient by `k`
of `i` plus the `a`-drop tail from `k` to `i + j + 1`. -/
theorem tchoukaillonDropB_eq_div_tail {i j k : ℕ} (hk : 2 ≤ k) :
    tchoukaillonDropB i j k =
      (i + ∑ l ∈ Finset.Icc k (i + j + 1), tchoukaillonDropA i j l) / k := by
  rw [tchoukaillonDropB_of_ge hk, tchoukaillonTraceX_eq_add_sum_dropA hk]

/-- Conjugate level-width `R_m` of the `a`-drop staircase at cell `(i, j)` and height `m`, counting
`1` plus the number of orders `k ∈ [2, i + j + 1]` at which `tchoukaillonDropA i j k ≥ m`. -/
def tchoukaillonWidthR (i j m : ℕ) : ℕ :=
  1 + ((Finset.Icc 2 (i + j + 1)).filter (fun k ↦ m ≤ tchoukaillonDropA i j k)).card

/-- Conjugate level-width `S_m` of the `b`-drop staircase at cell `(i, j)` and height `m`, counting
`1` plus the number of orders `k ∈ [2, i + j + 1]` at which `tchoukaillonDropB i j k ≥ m`. -/
def tchoukaillonWidthS (i j m : ℕ) : ℕ :=
  1 + ((Finset.Icc 2 (i + j + 1)).filter (fun k ↦ m ≤ tchoukaillonDropB i j k)).card

/-- Definitional unfolding of `tchoukaillonWidthR`. -/
theorem tchoukaillonWidthR_def (i j m : ℕ) :
    tchoukaillonWidthR i j m =
      1 + ((Finset.Icc 2 (i + j + 1)).filter (fun k ↦ m ≤ tchoukaillonDropA i j k)).card := by
  rfl

/-- Definitional unfolding of `tchoukaillonWidthS`. -/
theorem tchoukaillonWidthS_def (i j m : ℕ) :
    tchoukaillonWidthS i j m =
      1 + ((Finset.Icc 2 (i + j + 1)).filter (fun k ↦ m ≤ tchoukaillonDropB i j k)).card := by
  rfl

private lemma staircase_width_le (N : ℕ) (hN : 1 ≤ N) (f : ℕ → ℕ) (m : ℕ) :
    1 + ((Finset.Icc 2 N).filter (fun k ↦ m ≤ f k)).card ≤ N := by
  have hsub : ((Finset.Icc 2 N).filter (fun k ↦ m ≤ f k)).card ≤ (Finset.Icc 2 N).card :=
    Finset.card_filter_le _ _
  rw [Nat.card_Icc] at hsub
  omega

private lemma staircase_le_width_iff {N k m : ℕ} {f : ℕ → ℕ}
    (hanti : AntitoneOn f (Set.Ici 2)) (hzero : ∀ l, N < l → f l = 0)
    (hk : 2 ≤ k) (hm : 1 ≤ m) :
    k ≤ 1 + ((Finset.Icc 2 N).filter (fun l ↦ m ≤ f l)).card ↔ m ≤ f k := by
  constructor
  · intro hle
    by_contra hlt
    have hsub : (Finset.Icc 2 N).filter (fun l ↦ m ≤ f l) ⊆ Finset.Ico 2 k := by
      intro l hl
      rw [Finset.mem_filter, Finset.mem_Icc] at hl
      rw [Finset.mem_Ico]
      refine ⟨hl.1.1, ?_⟩
      by_contra hkl
      have hfl : f l ≤ f k :=
        hanti (by change 2 ≤ k; exact hk) (by change 2 ≤ l; exact hl.1.1) (by omega)
      omega
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Ico] at hcard
    omega
  · intro hfk
    have hkN : k ≤ N := by
      by_contra hgt; have hz := hzero k (by omega); omega
    have hsub : Finset.Icc 2 k ⊆ (Finset.Icc 2 N).filter (fun l ↦ m ≤ f l) := by
      intro l hl
      rw [Finset.mem_Icc] at hl
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hl.1, le_trans hl.2 hkN⟩,
        le_trans hfk (hanti (by change 2 ≤ l; exact hl.1) (by change 2 ≤ k; exact hk) hl.2)⟩
    have hcard := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hcard
    omega

private lemma staircase_layer_sum {N k : ℕ} (hN : 1 ≤ N) {f : ℕ → ℕ}
    (hanti : AntitoneOn f (Set.Ici 2)) (hzero : ∀ l, N < l → f l = 0) (hk : 2 ≤ k) :
    ∑ l ∈ Finset.Icc k N, f l =
      ∑ r ∈ Finset.Icc 1 (f 2),
        ((1 + ((Finset.Icc 2 N).filter (fun l ↦ r ≤ f l)).card) + 1 - k) := by
  let W : ℕ → ℕ := fun r ↦ 1 + ((Finset.Icc 2 N).filter (fun l ↦ r ≤ f l)).card
  have hpoint : ∀ l ∈ Finset.Icc k N,
      f l = ∑ r ∈ Finset.Icc 1 (f 2), if r ≤ f l then 1 else 0 := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hfl2 : f l ≤ f 2 :=
      hanti (by change 2 ≤ 2; exact le_rfl) (by change 2 ≤ l; omega) (by omega)
    rw [← Finset.card_filter]
    have hfilt : (Finset.Icc 1 (f 2)).filter (fun r ↦ r ≤ f l) = Finset.Icc 1 (f l) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hfilt, Nat.card_Icc]
    omega
  rw [Finset.sum_congr rfl hpoint, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  rw [← Finset.card_filter]
  have hWN : W r ≤ N := staircase_width_le N hN f r
  have hfilt : (Finset.Icc k N).filter (fun l ↦ r ≤ f l) = Finset.Icc k (W r) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hkl, _⟩, hrfl⟩
      exact ⟨hkl, (staircase_le_width_iff hanti hzero (by omega) hr.1).mpr hrfl⟩
    · rintro ⟨hkl, hlW⟩
      exact ⟨⟨hkl, le_trans hlW hWN⟩,
        (staircase_le_width_iff hanti hzero (by omega) hr.1).mp hlW⟩
  rw [hfilt, Nat.card_Icc]

/-- Every width `tchoukaillonWidthR i j m` is at least `1`. -/
theorem one_le_tchoukaillonWidthR (i j m : ℕ) : 1 ≤ tchoukaillonWidthR i j m := by
  rw [tchoukaillonWidthR_def]; omega

/-- Every width `tchoukaillonWidthR i j m` is at most the stabilizing order `i + j + 1`. -/
theorem tchoukaillonWidthR_le (i j m : ℕ) : tchoukaillonWidthR i j m ≤ i + j + 1 :=
  staircase_width_le (i + j + 1) (by omega) (tchoukaillonDropA i j) m

/-- Every width `tchoukaillonWidthS i j m` is at least `1`. -/
theorem one_le_tchoukaillonWidthS (i j m : ℕ) : 1 ≤ tchoukaillonWidthS i j m := by
  rw [tchoukaillonWidthS_def]; omega

/-- Every width `tchoukaillonWidthS i j m` is at most the stabilizing order `i + j + 1`. -/
theorem tchoukaillonWidthS_le (i j m : ℕ) : tchoukaillonWidthS i j m ≤ i + j + 1 :=
  staircase_width_le (i + j + 1) (by omega) (tchoukaillonDropB i j) m

/-- The conjugate width sequence `m ↦ tchoukaillonWidthR i j m` is nonincreasing. -/
theorem antitone_tchoukaillonWidthR (i j : ℕ) : Antitone (tchoukaillonWidthR i j) := by
  intro m₁ m₂ hm
  rw [tchoukaillonWidthR_def, tchoukaillonWidthR_def]
  refine Nat.add_le_add_left (Finset.card_le_card fun k hk ↦ ?_) 1
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, le_trans hm hk.2⟩

/-- The conjugate width sequence `m ↦ tchoukaillonWidthS i j m` is nonincreasing. -/
theorem antitone_tchoukaillonWidthS (i j : ℕ) : Antitone (tchoukaillonWidthS i j) := by
  intro m₁ m₂ hm
  rw [tchoukaillonWidthS_def, tchoukaillonWidthS_def]
  refine Nat.add_le_add_left (Finset.card_le_card fun k hk ↦ ?_) 1
  simp only [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, le_trans hm hk.2⟩

/-- Crossing-index characterization of `tchoukaillonWidthR`: for `2 ≤ k` and `1 ≤ m`,
`k ≤ tchoukaillonWidthR i j m` if and only if `m ≤ tchoukaillonDropA i j k`. -/
theorem le_tchoukaillonWidthR_iff {i j k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    k ≤ tchoukaillonWidthR i j m ↔ m ≤ tchoukaillonDropA i j k :=
  staircase_le_width_iff (antitoneOn_tchoukaillonDropA i j)
    (fun _ hl ↦ tchoukaillonDropA_eq_zero_of_gt hl) hk hm

/-- Crossing-index characterization of `tchoukaillonWidthS`: for `2 ≤ k` and `1 ≤ m`,
`k ≤ tchoukaillonWidthS i j m` if and only if `m ≤ tchoukaillonDropB i j k`. -/
theorem le_tchoukaillonWidthS_iff {i j k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    k ≤ tchoukaillonWidthS i j m ↔ m ≤ tchoukaillonDropB i j k :=
  staircase_le_width_iff (antitoneOn_tchoukaillonDropB i j)
    (fun _ hl ↦ tchoukaillonDropB_eq_zero_of_gt hl) hk hm

/-- Immediately past the width `R_m`, the `a`-drop strictly falls below `m` (`1 ≤ m`). -/
theorem tchoukaillonDropA_widthR_succ_lt {i j m : ℕ} (hm : 1 ≤ m) :
    tchoukaillonDropA i j (tchoukaillonWidthR i j m + 1) < m := by
  have hk : 2 ≤ tchoukaillonWidthR i j m + 1 := by
    have := one_le_tchoukaillonWidthR i j m; omega
  by_contra hge
  have hle := (le_tchoukaillonWidthR_iff hk hm).mpr (Nat.not_lt.mp hge)
  omega

/-- Immediately past the width `S_m`, the `b`-drop strictly falls below `m` (`1 ≤ m`). -/
theorem tchoukaillonDropB_widthS_succ_lt {i j m : ℕ} (hm : 1 ≤ m) :
    tchoukaillonDropB i j (tchoukaillonWidthS i j m + 1) < m := by
  have hk : 2 ≤ tchoukaillonWidthS i j m + 1 := by
    have := one_le_tchoukaillonWidthS i j m; omega
  by_contra hge
  have hle := (le_tchoukaillonWidthS_iff hk hm).mpr (Nat.not_lt.mp hge)
  omega

/-- Layer-cake decomposition of the `b`-drop tail for `k ≥ 2`:
`∑ l ∈ Finset.Icc k (i + j + 1), b_l = ∑ r ∈ Finset.Icc 1 b_2, (S_r + 1 - k)`. -/
theorem sum_tchoukaillonDropB_tail_eq_layer {i j k : ℕ} (hk : 2 ≤ k) :
    ∑ l ∈ Finset.Icc k (i + j + 1), tchoukaillonDropB i j l =
      ∑ r ∈ Finset.Icc 1 (tchoukaillonDropB i j 2), (tchoukaillonWidthS i j r + 1 - k) := by
  rw [staircase_layer_sum (by omega) (antitoneOn_tchoukaillonDropB i j)
    (fun _ hl ↦ tchoukaillonDropB_eq_zero_of_gt hl) hk]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tchoukaillonWidthS_def]

/-- Layer-cake decomposition of the `a`-drop tail for `k ≥ 2`:
`∑ l ∈ Finset.Icc k (i + j + 1), a_l = ∑ r ∈ Finset.Icc 1 a_2, (R_r + 1 - k)`. -/
theorem sum_tchoukaillonDropA_tail_eq_layer {i j k : ℕ} (hk : 2 ≤ k) :
    ∑ l ∈ Finset.Icc k (i + j + 1), tchoukaillonDropA i j l =
      ∑ r ∈ Finset.Icc 1 (tchoukaillonDropA i j 2), (tchoukaillonWidthR i j r + 1 - k) := by
  rw [staircase_layer_sum (by omega) (antitoneOn_tchoukaillonDropA i j)
    (fun _ hl ↦ tchoukaillonDropA_eq_zero_of_gt hl) hk]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [tchoukaillonWidthR_def]

/-- Row-sum width reading of `tchoukaillon i j` via `S_m`:
`tchoukaillon i j = (i + j + 1) + ∑ m ∈ Finset.Icc 1 (tchoukaillonDropB i j 2), (S_m - 1)`. -/
theorem tchoukaillon_eq_add_sum_widthS (i j : ℕ) :
    tchoukaillon i j =
      (i + j + 1) +
        ∑ m ∈ Finset.Icc 1 (tchoukaillonDropB i j 2), (tchoukaillonWidthS i j m - 1) := by
  rw [tchoukaillon_eq_add_sum_dropB, sum_tchoukaillonDropB_tail_eq_layer le_rfl]
  refine congrArg ((i + j + 1) + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  omega

/-- Row-sum width reading of `tchoukaillon i j` via `R_m`:
`tchoukaillon i j = i + 1 + ∑ m ∈ Finset.Icc 1 (tchoukaillonDropA i j 2), (R_m - 1)`. -/
theorem tchoukaillon_eq_add_sum_widthR (i j : ℕ) :
    tchoukaillon i j =
      i + 1 +
        ∑ m ∈ Finset.Icc 1 (tchoukaillonDropA i j 2), (tchoukaillonWidthR i j m - 1) := by
  rw [tchoukaillon_eq_add_sum_dropA, sum_tchoukaillonDropA_tail_eq_layer le_rfl]
  refine congrArg (i + 1 + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  omega

/-- Interlacing of the conjugate widths: for every `m ≥ 1`,
`tchoukaillonWidthR i j (m + 1) ≤ tchoukaillonWidthS i j m` and
`tchoukaillonWidthS i j m ≤ tchoukaillonWidthR i j m`. -/
theorem tchoukaillonWidth_interlace {i j m : ℕ} (hm : 1 ≤ m) :
    tchoukaillonWidthR i j (m + 1) ≤ tchoukaillonWidthS i j m ∧
      tchoukaillonWidthS i j m ≤ tchoukaillonWidthR i j m := by
  constructor
  · by_cases hR : 2 ≤ tchoukaillonWidthR i j (m + 1)
    · have ha := (le_tchoukaillonWidthR_iff hR (by omega : 1 ≤ m + 1)).mp le_rfl
      have hab := tchoukaillonDropA_le_dropB_add_one i j (tchoukaillonWidthR i j (m + 1))
      exact (le_tchoukaillonWidthS_iff hR hm).mpr (by omega)
    · have h1 := one_le_tchoukaillonWidthS i j m; omega
  · by_cases hS : 2 ≤ tchoukaillonWidthS i j m
    · have hb := (le_tchoukaillonWidthS_iff hS hm).mp le_rfl
      have hba := tchoukaillonDropB_le_dropA i j (tchoukaillonWidthS i j m)
      exact (le_tchoukaillonWidthR_iff hS hm).mpr (le_trans hb hba)
    · have h1 := one_le_tchoukaillonWidthR i j m; omega

/-- At level `1`, the first width `tchoukaillonWidthR i j 1` equals `i + j + 1`. -/
@[simp]
theorem tchoukaillonWidthR_one (i j : ℕ) : tchoukaillonWidthR i j 1 = i + j + 1 := by
  have hle := tchoukaillonWidthR_le i j 1
  by_cases hN : 2 ≤ i + j + 1
  · refine le_antisymm hle ((le_tchoukaillonWidthR_iff hN le_rfl).mpr ?_)
    rw [tchoukaillonDropA_of_ge hN]
    have hlt := lt_tchoukaillonTraceY (i := i) (j := j) (k := i + j + 1 - 1) (by omega) (by omega)
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  · have h1 := one_le_tchoukaillonWidthR i j 1; omega

/-- Concrete evaluation at `(i, j) = (5, 9)` (`M = 100`): the first six conjugate widths are
`R_1, ..., R_6 = 15, 8, 6, 5, 5, 4` and `S_1, ..., S_6 = 10, 7, 6, 5, 4, 4`. -/
theorem tchoukaillonWidth_five_nine :
    (List.range 6).map (fun m ↦ tchoukaillonWidthR 5 9 (m + 1)) = [15, 8, 6, 5, 5, 4] ∧
      (List.range 6).map (fun m ↦ tchoukaillonWidthS 5 9 (m + 1)) = [10, 7, 6, 5, 4, 4] := by
  have htr := tchoukaillonTrace_five_nine
  let pairs : List (ℕ × ℕ) :=
    [(99, 100), (49, 51), (32, 35), (24, 27), (19, 23), (16, 20), (14, 18), (12, 17),
     (11, 16), (10, 15), (9, 15), (8, 15), (7, 15), (6, 15), (5, 15)]
  have hpair : ∀ k, (hk : k < 15) →
      (tchoukaillonTraceX 5 9 (k + 1), tchoukaillonTraceY 5 9 (k + 1)) =
        pairs[k]'(by dsimp [pairs]; omega) := by
    intro k hk
    have hget := congrArg (fun l : List (ℕ × ℕ) ↦ l[k]?) htr
    simp only [List.getElem?_map, List.getElem?_range hk, Option.map_some] at hget
    have hp : pairs[k]? = some (pairs[k]'(by dsimp [pairs]; omega)) :=
      List.getElem?_eq_getElem (by dsimp [pairs]; omega)
    rw [hp] at hget
    exact Option.some.inj hget
  have hIcc : Finset.Icc 2 15 = ((List.range 14).map (fun k ↦ k + 2)).toFinset := by decide
  have hnodup : ((List.range 14).map (fun k ↦ k + 2)).Nodup := by decide
  let dropAList : List ℕ := [50, 17, 8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1]
  let dropBList : List ℕ := [49, 16, 8, 4, 3, 2, 1, 1, 1, 0, 0, 0, 0, 0]
  have hmapA : (List.range 14).map (fun k ↦ tchoukaillonDropA 5 9 (k + 2)) = dropAList := by
    have hpA : (List.range 14).map (fun k ↦ tchoukaillonDropA 5 9 (k + 2)) =
        (List.range 14).attach.map (fun ⟨k, hk⟩ ↦
          (pairs[k]'(by have := List.mem_range.mp hk; dsimp [pairs]; omega)).2 / (k + 2)) := by
      rw [List.map_attach_eq_pmap]
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_map, List.getElem_pmap, List.getElem_range]
      have hk15 : k < 15 := by simp at hk1; omega
      have hp := congrArg Prod.snd (hpair k hk15)
      dsimp only at hp
      rw [tchoukaillonDropA_of_ge (by omega), show k + 2 - 1 = k + 1 by omega, hp]
    rw [hpA]; decide
  have hmapB : (List.range 14).map (fun k ↦ tchoukaillonDropB 5 9 (k + 2)) = dropBList := by
    have hpB : (List.range 14).map (fun k ↦ tchoukaillonDropB 5 9 (k + 2)) =
        (List.range 14).attach.map (fun ⟨k, hk⟩ ↦
          (pairs[k]'(by have := List.mem_range.mp hk; dsimp [pairs]; omega)).1 / (k + 2)) := by
      rw [List.map_attach_eq_pmap]
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_map, List.getElem_pmap, List.getElem_range]
      have hk15 : k < 15 := by simp at hk1; omega
      have hp := congrArg Prod.fst (hpair k hk15)
      dsimp only at hp
      rw [tchoukaillonDropB_of_ge (by omega), show k + 2 - 1 = k + 1 by omega, hp]
    rw [hpB]; decide
  have hR_eq : ∀ m, tchoukaillonWidthR 5 9 m =
      1 + (dropAList.map (fun v ↦ if m ≤ v then 1 else 0)).sum := by
    intro m
    rw [tchoukaillonWidthR_def, show (5 + 9 + 1 : ℕ) = 15 from rfl, Finset.card_filter, hIcc,
      List.sum_toFinset _ hnodup, ← hmapA, List.map_map]
    rfl
  have hS_eq : ∀ m, tchoukaillonWidthS 5 9 m =
      1 + (dropBList.map (fun v ↦ if m ≤ v then 1 else 0)).sum := by
    intro m
    rw [tchoukaillonWidthS_def, show (5 + 9 + 1 : ℕ) = 15 from rfl, Finset.card_filter, hIcc,
      List.sum_toFinset _ hnodup, ← hmapB, List.map_map]
    rfl
  simp only [hR_eq, hS_eq]
  decide

/-- Upper bound on `2 * tchoukaillon i j - 1` in terms of any width `R_m` (`m ≥ 1`):
`2 * tchoukaillon i j - 1 < 2 * m * R_m * (R_m + 1)`. -/
theorem two_mul_tchoukaillon_sub_one_lt_widthR {i j m : ℕ} (hm : 1 ≤ m) :
    2 * tchoukaillon i j - 1 <
      2 * m * tchoukaillonWidthR i j m * (tchoukaillonWidthR i j m + 1) := by
  set k := tchoukaillonWidthR i j m
  have hk1 : 1 ≤ k := one_le_tchoukaillonWidthR i j m
  have ha := tchoukaillonDropA_widthR_succ_lt (i := i) (j := j) hm
  rw [tchoukaillonDropA_of_ge (by omega : 2 ≤ k + 1), Nat.add_sub_cancel] at ha
  have hY : tchoukaillonTraceY i j k < m * (k + 1) := (Nat.div_lt_iff_lt_mul (by omega)).mp ha
  have hXY : tchoukaillonTraceX i j k < tchoukaillonTraceY i j k := tchoukaillonTrace_lt hk1
  have hlow := two_mul_tchoukaillon_sub_one_le (i := i) (j := j) hk1
  have hsum : tchoukaillonTraceX i j k + tchoukaillonTraceY i j k < 2 * (m * (k + 1)) := by omega
  have hmul : k * (tchoukaillonTraceX i j k + tchoukaillonTraceY i j k) <
      k * (2 * (m * (k + 1))) := Nat.mul_lt_mul_of_pos_left hsum (by omega)
  have hring : k * (2 * (m * (k + 1))) = 2 * m * k * (k + 1) := by ring
  omega

/-- For each fixed level `m ≥ 1`, `tchoukaillonWidthR p.1 p.2 m → ∞` along `Filter.cofinite` on
`ℕ × ℕ`. -/
theorem tendsto_tchoukaillonWidthR_cofinite {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ tchoukaillonWidthR p.1 p.2 m) Filter.cofinite Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  rw [Filter.Eventually, Filter.mem_cofinite]
  refine (finite_tchoukaillon_le_nat (m * B * (B + 1) + 1)).subset fun p hp ↦ ?_
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hp ⊢
  have hlt := two_mul_tchoukaillon_sub_one_lt_widthR (i := p.1) (j := p.2) hm
  have hpos := tchoukaillon_pos p.1 p.2
  have hRle : tchoukaillonWidthR p.1 p.2 m ≤ B := by omega
  have hprod : 2 * m * tchoukaillonWidthR p.1 p.2 m * (tchoukaillonWidthR p.1 p.2 m + 1) ≤
      2 * m * B * (B + 1) := by gcongr
  have hlin : 2 * m * B * (B + 1) = 2 * (m * B * (B + 1)) := by ring
  omega

/-- For each fixed level `m ≥ 1`, `tchoukaillonWidthS p.1 p.2 m → ∞` along `Filter.cofinite` on
`ℕ × ℕ`. -/
theorem tendsto_tchoukaillonWidthS_cofinite {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ tchoukaillonWidthS p.1 p.2 m) Filter.cofinite Filter.atTop :=
  Filter.tendsto_atTop_mono (fun p ↦ (tchoukaillonWidth_interlace (i := p.1) (j := p.2) hm).1)
    (tendsto_tchoukaillonWidthR_cofinite (by omega))

/-- For each fixed level `m ≥ 1`, the width `R_m` at the located cell `tchoukaillonLocate M` tends
to `∞` as `M → ∞`. -/
theorem tendsto_tchoukaillonWidthR_locate {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun M : ℕ ↦ tchoukaillonWidthR (tchoukaillonLocate M).1 (tchoukaillonLocate M).2 m)
      Filter.atTop Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  rw [Filter.eventually_atTop]
  refine ⟨m * B * (B + 1) + 1, fun M hM ↦ ?_⟩
  have hM1 : 1 ≤ M := by omega
  have hlt := two_mul_tchoukaillon_sub_one_lt_widthR
    (i := (tchoukaillonLocate M).1) (j := (tchoukaillonLocate M).2) hm
  rw [tchoukaillon_tchoukaillonLocate hM1] at hlt
  by_contra hltB
  have hRle :
      tchoukaillonWidthR (tchoukaillonLocate M).1 (tchoukaillonLocate M).2 m ≤ B := by omega
  have hprod :
      2 * m * tchoukaillonWidthR (tchoukaillonLocate M).1 (tchoukaillonLocate M).2 m *
          (tchoukaillonWidthR (tchoukaillonLocate M).1 (tchoukaillonLocate M).2 m + 1) ≤
        2 * m * B * (B + 1) := by gcongr
  have hlin : 2 * m * B * (B + 1) = 2 * (m * B * (B + 1)) := by ring
  omega

/-- For each fixed level `m ≥ 1`, the width `S_m` at the located cell `tchoukaillonLocate M` tends
to `∞` as `M → ∞`. -/
theorem tendsto_tchoukaillonWidthS_locate {m : ℕ} (hm : 1 ≤ m) :
    Filter.Tendsto
      (fun M : ℕ ↦ tchoukaillonWidthS (tchoukaillonLocate M).1 (tchoukaillonLocate M).2 m)
      Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_mono
    (fun M ↦ (tchoukaillonWidth_interlace
      (i := (tchoukaillonLocate M).1) (j := (tchoukaillonLocate M).2) hm).1)
    (tendsto_tchoukaillonWidthR_locate (by omega))

end Papers.arxiv_2608_17517

end
