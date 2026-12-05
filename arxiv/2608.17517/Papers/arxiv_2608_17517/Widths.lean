module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shisheng Li, "Asymptotics of the Tchoukaillon array and a conjecture of Beluhov",
arXiv:2608.17517v1, https://arxiv.org/abs/2608.17517. Original paper copyright (c) 2026
Shisheng Li, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2608_17517.Drops

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# No-Skipping, Single-Level Reading, and Nearest-Integer Width Recurrence

Formalization of §4.3 of Shisheng Li, *Asymptotics of the Tchoukaillon array and a conjecture
of Beluhov* (`tchoukaillon.tex`, lines 700–865):

1. **No-skipping and single-level reading**: clean level landings
   `(a_{R_m}, a_{R_m + 1}) = (m, m - 1)` once `R_m ≥ 2 m + 1` and
   `(b_{S_m}, b_{S_m + 1}) = (m, m - 1)` once `S_m ≥ 2 m + 2`, the cofinite and
   `N = i + j + 1 ≥ N₀` no-skipping statements `eventually_tchoukaillon_no_skip` and
   `exists_no_skip_of_add_ge`, single-level bounds `tchoukaillon_singleLevel_bounds_of_dropA` and
   `tchoukaillon_singleLevel_bounds` reconstructing `M` from a single clean width `R_m`, and the
   explicit remainder inequality `abs_tchoukaillon_sub_mul_widthR_sq_le`.
2. **Nearest-integer width recurrence**: rounding remainders `tchoukaillonRemE` and
   `tchoukaillonRemF` with sharp bounds `1 - m ≤ E_m ≤ m - 1` and `1 - m ≤ F_m ≤ m`, and the
   exact nearest-integer width recurrences `tchoukaillonWidthR_eq_round` and
   `tchoukaillonWidthS_eq_round`.

## Main declarations

- `tchoukaillonDropA_widthR_of_ge`, `tchoukaillonDropB_widthS_of_ge`,
  `eventually_tchoukaillon_no_skip`, `exists_no_skip_of_add_ge`: no-skipped-levels theorem in
  threshold, cofinite, and `N₀ ≤ i + j + 1` forms.
- `tchoukaillon_singleLevel_bounds_of_dropA`, `tchoukaillon_singleLevel_bounds`,
  `abs_tchoukaillon_sub_mul_widthR_sq_le`: single-level reading of `M` and explicit error bound
  `|Ч_{i, j} - m R_m ^ 2| ≤ 2 (R_m ^ 2 + m R_m)`.
- `tchoukaillonRemE`, `tchoukaillonRemF`, `tchoukaillonWidthR_mul_eq_add_remE`,
  `tchoukaillonWidthS_mul_eq_add_remF`, `tchoukaillonRemE_bounds`, `tchoukaillonRemF_bounds`,
  `tchoukaillonWidthR_eq_round`, `tchoukaillonWidthS_eq_round`: rounding remainders and exact
  nearest-integer width recurrences.

## Source correspondence

- §4.3 (, `\eqref{eq:noskip}`, ,
  `\eqref{eq:crossread}`, , `\eqref{eq:renewround}`, `\eqref{eq:renewR}`,
  lines 702–865): `tchoukaillonDropA_widthR_of_ge`, `tchoukaillonDropB_widthS_of_ge`,
  `eventually_tchoukaillon_no_skip`, `exists_no_skip_of_add_ge`,
  `tchoukaillon_singleLevel_bounds_of_dropA`, `tchoukaillon_singleLevel_bounds`,
  `abs_tchoukaillon_sub_mul_widthR_sq_le`, `tchoukaillonRemE`, `tchoukaillonRemF`,
  `tchoukaillonRemE_bounds`, `tchoukaillonRemF_bounds`, `tchoukaillonWidthR_eq_round`,
  `tchoukaillonWidthS_eq_round`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_17517

/-! ### §4.3 No-skipping, single-level reading, and nearest-integer width recurrence -/

private lemma mul_pred_add_self (a k : ℕ) (hk : 1 ≤ k) : a * (k - 1) + a = a * k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]; ring

/-- No skipped `a`-levels once `R_m ≥ 2 * m + 1` (`m ≥ 1`): at the crossing order `R_m`, the
`a`-drop equals `m` and steps cleanly to `m - 1` at `R_m + 1`. -/
theorem tchoukaillonDropA_widthR_of_ge {i j m : ℕ} (hm : 1 ≤ m)
    (hR : 2 * m + 1 ≤ tchoukaillonWidthR i j m) :
    tchoukaillonDropA i j (tchoukaillonWidthR i j m) = m ∧
      tchoukaillonDropA i j (tchoukaillonWidthR i j m + 1) = m - 1 := by
  set k := tchoukaillonWidthR i j m
  have hk2 : 2 ≤ k := by omega
  set A := tchoukaillonDropA i j k
  have hmA : m ≤ A := (le_tchoukaillonWidthR_iff hk2 hm).mp le_rfl
  have hAk : A * k ≤ tchoukaillonTraceY i j (k - 1) := by
    have ha := tchoukaillonDropA_of_ge (i := i) (j := j) hk2
    change A = _ at ha; rw [ha]; exact Nat.div_mul_le_self _ _
  have hbA : tchoukaillonDropB i j k ≤ A := tchoukaillonDropB_le_dropA i j k
  have hYpred := tchoukaillonTraceY_pred_eq_add_dropB (i := i) (j := j) hk2
  have hYlow : A * (k - 1) ≤ tchoukaillonTraceY i j k := by
    have := mul_pred_add_self A k (by omega); omega
  have ha_lt : tchoukaillonDropA i j (k + 1) < m := tchoukaillonDropA_widthR_succ_lt hm
  have ha_succ_eq : tchoukaillonDropA i j (k + 1) = tchoukaillonTraceY i j k / (k + 1) := by
    rw [tchoukaillonDropA_of_ge (by omega), Nat.add_sub_cancel]
  have hYhigh : tchoukaillonTraceY i j k < m * (k + 1) := by
    have hdiv : tchoukaillonTraceY i j k / (k + 1) < m := ha_succ_eq ▸ ha_lt
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp hdiv
  have hAm : A = m := by
    by_contra hne
    have hmul : (m + 1) * (k - 1) ≤ A * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
    have hlin : m * (k + 1) + k = (m + 1) * (k - 1) + 2 * m + 1 := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      rw [hk', Nat.add_sub_cancel]; ring
    omega
  refine ⟨hAm, ?_⟩
  rw [hAm] at hYlow
  have hlow2 : (m - 1) * (k + 1) ≤ tchoukaillonTraceY i j k := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [hk'] at hR
    rw [hk', Nat.add_sub_cancel] at hYlow
    rw [hk', Nat.add_sub_cancel]
    nlinarith
  have hge_div : m - 1 ≤ tchoukaillonDropA i j (k + 1) := by
    rw [ha_succ_eq]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hlow2
  exact le_antisymm (by omega) hge_div

/-- No skipped `b`-levels once `S_m ≥ 2 * m + 2` (`m ≥ 1`): at the crossing order `S_m`, the
`b`-drop equals `m` and steps cleanly to `m - 1` at `S_m + 1`. -/
theorem tchoukaillonDropB_widthS_of_ge {i j m : ℕ} (hm : 1 ≤ m)
    (hS : 2 * m + 2 ≤ tchoukaillonWidthS i j m) :
    tchoukaillonDropB i j (tchoukaillonWidthS i j m) = m ∧
      tchoukaillonDropB i j (tchoukaillonWidthS i j m + 1) = m - 1 := by
  set k := tchoukaillonWidthS i j m
  have hk2 : 2 ≤ k := by omega
  set B := tchoukaillonDropB i j k
  have hmB : m ≤ B := (le_tchoukaillonWidthS_iff hk2 hm).mp le_rfl
  have hBk : B * k ≤ tchoukaillonTraceX i j (k - 1) := by
    have hb := tchoukaillonDropB_of_ge (i := i) (j := j) hk2
    change B = _ at hb; rw [hb]; exact Nat.div_mul_le_self _ _
  have haB : tchoukaillonDropA i j k ≤ B + 1 := tchoukaillonDropA_le_dropB_add_one i j k
  have hXpred := tchoukaillonTraceX_pred_eq_add_dropA (i := i) (j := j) hk2
  have hXlow : B * (k - 1) - 1 ≤ tchoukaillonTraceX i j k := by
    have := mul_pred_add_self B k (by omega); omega
  have hb_lt : tchoukaillonDropB i j (k + 1) < m := tchoukaillonDropB_widthS_succ_lt hm
  have hb_succ_eq : tchoukaillonDropB i j (k + 1) = tchoukaillonTraceX i j k / (k + 1) := by
    rw [tchoukaillonDropB_of_ge (by omega), Nat.add_sub_cancel]
  have hXhigh : tchoukaillonTraceX i j k < m * (k + 1) := by
    have hdiv : tchoukaillonTraceX i j k / (k + 1) < m := hb_succ_eq ▸ hb_lt
    exact (Nat.div_lt_iff_lt_mul (by omega)).mp hdiv
  have hBm : B = m := by
    by_contra hne
    have hmul : (m + 1) * (k - 1) ≤ B * (k - 1) := Nat.mul_le_mul_right (k - 1) (by omega)
    have hlin : m * (k + 1) + k = (m + 1) * (k - 1) + 2 * m + 1 := by
      obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
      rw [hk', Nat.add_sub_cancel]; ring
    omega
  refine ⟨hBm, ?_⟩
  rw [hBm] at hXlow
  have hlow2 : (m - 1) * (k + 1) ≤ tchoukaillonTraceX i j k := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ k)
    rw [hk'] at hS
    rw [hk', Nat.add_sub_cancel] at hXlow
    rw [hk', Nat.add_sub_cancel]
    have hmk : 1 ≤ (m' + 1) * k' := by nlinarith
    have hXlow' : (m' + 1) * k' ≤ tchoukaillonTraceX i j (k' + 1) + 1 := by omega
    nlinarith
  have hge_div : m - 1 ≤ tchoukaillonDropB i j (k + 1) := by
    rw [hb_succ_eq]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr hlow2
  exact le_antisymm (by omega) hge_div

/-- For each fixed level `m ≥ 1`, all but finitely many cells `(i, j) : ℕ × ℕ` satisfy the clean
no-skipping equalities at both `R_m` and `S_m`. -/
theorem eventually_tchoukaillon_no_skip {m : ℕ} (hm : 1 ≤ m) :
    ∀ᶠ p : ℕ × ℕ in Filter.cofinite,
      (tchoukaillonDropA p.1 p.2 (tchoukaillonWidthR p.1 p.2 m) = m ∧
        tchoukaillonDropA p.1 p.2 (tchoukaillonWidthR p.1 p.2 m + 1) = m - 1) ∧
      (tchoukaillonDropB p.1 p.2 (tchoukaillonWidthS p.1 p.2 m) = m ∧
        tchoukaillonDropB p.1 p.2 (tchoukaillonWidthS p.1 p.2 m + 1) = m - 1) := by
  have hR := (tendsto_tchoukaillonWidthR_cofinite hm).eventually_ge_atTop (2 * m + 1)
  have hS := (tendsto_tchoukaillonWidthS_cofinite hm).eventually_ge_atTop (2 * m + 2)
  exact (hR.and hS).mono fun p ⟨hpR, hpS⟩ ↦
    ⟨tchoukaillonDropA_widthR_of_ge hm hpR, tchoukaillonDropB_widthS_of_ge hm hpS⟩

/-- Explicit `N = i + j + 1` form of no-skipping: for each fixed level `m ≥ 1`, there exists
`N₀ : ℕ` such that every cell `(i, j)` with `N₀ ≤ i + j + 1` satisfies the clean no-skipping
equalities at both `R_m` and `S_m`. -/
theorem exists_no_skip_of_add_ge {m : ℕ} (hm : 1 ≤ m) :
    ∃ N₀ : ℕ, ∀ i j : ℕ, N₀ ≤ i + j + 1 →
      (tchoukaillonDropA i j (tchoukaillonWidthR i j m) = m ∧
        tchoukaillonDropA i j (tchoukaillonWidthR i j m + 1) = m - 1) ∧
      (tchoukaillonDropB i j (tchoukaillonWidthS i j m) = m ∧
        tchoukaillonDropB i j (tchoukaillonWidthS i j m + 1) = m - 1) := by
  classical
  have hfin : {p : ℕ × ℕ | ¬((tchoukaillonDropA p.1 p.2 (tchoukaillonWidthR p.1 p.2 m) = m ∧
      tchoukaillonDropA p.1 p.2 (tchoukaillonWidthR p.1 p.2 m + 1) = m - 1) ∧
      (tchoukaillonDropB p.1 p.2 (tchoukaillonWidthS p.1 p.2 m) = m ∧
      tchoukaillonDropB p.1 p.2 (tchoukaillonWidthS p.1 p.2 m + 1) = m - 1))}.Finite := by
    exact eventually_tchoukaillon_no_skip hm
  refine ⟨hfin.toFinset.sup (fun p ↦ p.1 + p.2 + 2), fun i j hN ↦ ?_⟩
  by_contra hbad
  have hmem : (i, j) ∈ hfin.toFinset := hfin.mem_toFinset.mpr hbad
  have hle := Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2 + 2) hmem
  omega

/-- Single-level reading of `tchoukaillon i j` at any level `m ≥ 1` where
`a_{R_m + 1} = m - 1`:
`((m : ℝ) - 2) * R_m ^ 2 ≤ tchoukaillon i j < m * R_m * (R_m + 1) + 1 / 2`. -/
theorem tchoukaillon_singleLevel_bounds_of_dropA {i j m : ℕ} (hm : 1 ≤ m)
    (ha : tchoukaillonDropA i j (tchoukaillonWidthR i j m + 1) = m - 1) :
    ((m : ℝ) - 2) * (tchoukaillonWidthR i j m : ℝ) ^ 2 ≤ (tchoukaillon i j : ℝ) ∧
      (tchoukaillon i j : ℝ) <
        (m : ℝ) * (tchoukaillonWidthR i j m : ℝ) * ((tchoukaillonWidthR i j m : ℝ) + 1) +
          1 / 2 := by
  set k := tchoukaillonWidthR i j m
  have hk1 : 1 ≤ k := one_le_tchoukaillonWidthR i j m
  have hMpos : 1 ≤ tchoukaillon i j := tchoukaillon_pos i j
  constructor
  · have ha_eq := tchoukaillonDropA_of_ge (i := i) (j := j) (k := k + 1) (by omega)
    rw [Nat.add_sub_cancel] at ha_eq
    have ha' : tchoukaillonDropA i j (k + 1) = m - 1 := ha
    rw [ha'] at ha_eq
    have hYlow_nat : (m - 1) * (k + 1) ≤ tchoukaillonTraceY i j k := by
      rw [ha_eq]; exact Nat.div_mul_le_self _ _
    have hlt := tchoukaillonTrace_lt (i := i) (j := j) hk1
    have hgap := (tchoukaillonTrace_gap (i := i) (j := j) hk1).2
    have hmass := mul_trace_sum_le_two_mul_tchoukaillon (i := i) (j := j) hk1
    have hYlow : ((m : ℝ) - 1) * ((k : ℝ) + 1) ≤ (tchoukaillonTraceY i j k : ℝ) := by
      have hcast : (((m - 1) * (k + 1) : ℕ) : ℝ) ≤ (tchoukaillonTraceY i j k : ℝ) := by
        exact_mod_cast hYlow_nat
      rw [Nat.cast_mul, Nat.cast_sub hm] at hcast
      push_cast at hcast
      linarith
    have hXY : (tchoukaillonTraceY i j k : ℝ) - (k : ℝ) ≤ (tchoukaillonTraceX i j k : ℝ) := by
      have : tchoukaillonTraceY i j k ≤ tchoukaillonTraceX i j k + k := by omega
      have hcast : (tchoukaillonTraceY i j k : ℝ) ≤ (tchoukaillonTraceX i j k : ℝ) + (k : ℝ) := by
        exact_mod_cast this
      linarith
    have hmass_real :
        (k : ℝ) * ((tchoukaillonTraceX i j k : ℝ) + (tchoukaillonTraceY i j k : ℝ)) ≤
          2 * (tchoukaillon i j : ℝ) - 1 + (k : ℝ) * ((k : ℝ) - 1) := by
      have hcast :
          ((k * (tchoukaillonTraceX i j k + tchoukaillonTraceY i j k) : ℕ) : ℝ) ≤
            (((2 * tchoukaillon i j - 1) + k * (k - 1) : ℕ) : ℝ) := by
        exact_mod_cast hmass
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_mul,
        Nat.cast_mul, Nat.cast_sub hk1] at hcast
      push_cast at hcast
      linarith
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · have hup_nat : 2 * tchoukaillon i j - 1 < 2 * m * k * (k + 1) :=
      two_mul_tchoukaillon_sub_one_lt_widthR (i := i) (j := j) hm
    have hup_le : 2 * tchoukaillon i j ≤ 2 * m * k * (k + 1) := by omega
    have hup_real : (2 * tchoukaillon i j : ℝ) ≤ 2 * (m : ℝ) * (k : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast hup_le
    linarith

/-- Single-level reading of `tchoukaillon i j` at any level `m ≥ 1` satisfying the no-skipping
threshold `2 * m + 1 ≤ R_m`:
`((m : ℝ) - 2) * R_m ^ 2 ≤ tchoukaillon i j < m * R_m * (R_m + 1) + 1 / 2`. -/
theorem tchoukaillon_singleLevel_bounds {i j m : ℕ} (hm : 1 ≤ m)
    (hR : 2 * m + 1 ≤ tchoukaillonWidthR i j m) :
    ((m : ℝ) - 2) * (tchoukaillonWidthR i j m : ℝ) ^ 2 ≤ (tchoukaillon i j : ℝ) ∧
      (tchoukaillon i j : ℝ) <
        (m : ℝ) * (tchoukaillonWidthR i j m : ℝ) * ((tchoukaillonWidthR i j m : ℝ) + 1) +
          1 / 2 :=
  tchoukaillon_singleLevel_bounds_of_dropA hm (tchoukaillonDropA_widthR_of_ge hm hR).2

/-- Explicit remainder form of single-level reading: whenever `1 ≤ m` and `2 * m + 1 ≤ R_m`,
`|(tchoukaillon i j : ℝ) - (m : ℝ) * (R_m : ℝ) ^ 2| ≤ 2 * ((R_m : ℝ) ^ 2 + (m : ℝ) * R_m)`. -/
theorem abs_tchoukaillon_sub_mul_widthR_sq_le {i j m : ℕ} (hm : 1 ≤ m)
    (hR : 2 * m + 1 ≤ tchoukaillonWidthR i j m) :
    |(tchoukaillon i j : ℝ) - (m : ℝ) * (tchoukaillonWidthR i j m : ℝ) ^ 2| ≤
      2 * ((tchoukaillonWidthR i j m : ℝ) ^ 2 + (m : ℝ) * (tchoukaillonWidthR i j m : ℝ)) := by
  obtain ⟨hlow, hhigh⟩ := tchoukaillon_singleLevel_bounds hm hR
  set R : ℝ := (tchoukaillonWidthR i j m : ℝ)
  have hR_ge : 1 ≤ R := by
    have h1 : 1 ≤ tchoukaillonWidthR i j m := one_le_tchoukaillonWidthR i j m
    dsimp only [R]
    exact_mod_cast h1
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hRm_nonneg : 0 ≤ (m : ℝ) * R := mul_nonneg (by positivity) (by positivity)
  have hRsq_ge : 1 ≤ R ^ 2 := by nlinarith
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

/-- Integer rounding remainder `E_m` of the `R_m` width recurrence at cell `(i, j)` and level `m`:
`E_m = (2 m - 1) R_m - (N + ∑_{r = 1}^{m - 1} S_r)` with `N = i + j + 1`. -/
def tchoukaillonRemE (i j m : ℕ) : ℤ :=
  (2 * (m : ℤ) - 1) * (tchoukaillonWidthR i j m : ℤ) -
    (((i + j + 1 : ℕ) : ℤ) + ∑ r ∈ Finset.Icc 1 (m - 1), (tchoukaillonWidthS i j r : ℤ))

/-- Integer rounding remainder `F_m` of the `S_m` width recurrence at cell `(i, j)` and level `m`:
`F_m = 2 m S_m - (i + ∑_{r = 1}^m R_r)`. -/
def tchoukaillonRemF (i j m : ℕ) : ℤ :=
  2 * (m : ℤ) * (tchoukaillonWidthS i j m : ℤ) -
    ((i : ℤ) + ∑ r ∈ Finset.Icc 1 m, (tchoukaillonWidthR i j r : ℤ))

/-- Definitional unfolding of `tchoukaillonRemE`. -/
theorem tchoukaillonRemE_def (i j m : ℕ) :
    tchoukaillonRemE i j m =
      (2 * (m : ℤ) - 1) * (tchoukaillonWidthR i j m : ℤ) -
        (((i + j + 1 : ℕ) : ℤ) +
          ∑ r ∈ Finset.Icc 1 (m - 1), (tchoukaillonWidthS i j r : ℤ)) := by
  rfl

/-- Definitional unfolding of `tchoukaillonRemF`. -/
theorem tchoukaillonRemF_def (i j m : ℕ) :
    tchoukaillonRemF i j m =
      2 * (m : ℤ) * (tchoukaillonWidthS i j m : ℤ) -
        ((i : ℤ) + ∑ r ∈ Finset.Icc 1 m, (tchoukaillonWidthR i j r : ℤ)) := by
  rfl

/-- Linear recurrence form for `(2 * m - 1) * R_m` in terms of `i + j + 1`, lower `S`-widths, and
`tchoukaillonRemE i j m`. -/
theorem tchoukaillonWidthR_mul_eq_add_remE (i j m : ℕ) :
    (2 * (m : ℤ) - 1) * (tchoukaillonWidthR i j m : ℤ) =
      ((i + j + 1 : ℕ) : ℤ) + (∑ r ∈ Finset.Icc 1 (m - 1), (tchoukaillonWidthS i j r : ℤ)) +
        tchoukaillonRemE i j m := by
  rw [tchoukaillonRemE_def]; ring

/-- Linear recurrence form for `2 * m * S_m` in terms of `i`, lower `R`-widths, and
`tchoukaillonRemF i j m`. -/
theorem tchoukaillonWidthS_mul_eq_add_remF (i j m : ℕ) :
    2 * (m : ℤ) * (tchoukaillonWidthS i j m : ℤ) =
      (i : ℤ) + (∑ r ∈ Finset.Icc 1 m, (tchoukaillonWidthR i j r : ℤ)) +
        tchoukaillonRemF i j m := by
  rw [tchoukaillonRemF_def]; ring

private lemma tchoukaillonRemE_eq_traceY {i j m : ℕ} (hm : 1 ≤ m) :
    tchoukaillonRemE i j m =
      (m : ℤ) * (tchoukaillonWidthR i j m : ℤ) -
        (tchoukaillonTraceY i j (tchoukaillonWidthR i j m) : ℤ) := by
  rw [tchoukaillonRemE_def]
  set k := tchoukaillonWidthR i j m
  have hk1 : 1 ≤ k := one_le_tchoukaillonWidthR i j m
  by_cases hk2 : 2 ≤ k
  · set B := tchoukaillonDropB i j k
    have hmA : m ≤ tchoukaillonDropA i j k := (le_tchoukaillonWidthR_iff hk2 hm).mp le_rfl
    have hab := tchoukaillonDropA_le_dropB_add_one i j k
    have hmB : m - 1 ≤ B := by omega
    have hBb2 : B ≤ tchoukaillonDropB i j 2 :=
      antitoneOn_tchoukaillonDropB i j (by change 2 ≤ 2; exact le_rfl)
        (by change 2 ≤ k; exact hk2) hk2
    have hYpred := tchoukaillonTraceY_pred_eq_add_dropB (i := i) (j := j) hk2
    have hYtail := tchoukaillonTraceY_eq_add_sum_dropB (i := i) (j := j) hk2
    rw [sum_tchoukaillonDropB_tail_eq_layer hk2] at hYtail
    have htrunc1 :
        ∑ r ∈ Finset.Icc 1 (tchoukaillonDropB i j 2), (tchoukaillonWidthS i j r + 1 - k) =
          ∑ r ∈ Finset.Icc 1 B, (tchoukaillonWidthS i j r + 1 - k) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hBb2) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot
      have hltS : tchoukaillonWidthS i j r < k := by
        by_contra hge
        have hleB := (le_tchoukaillonWidthS_iff hk2 hr.1).mp (Nat.not_lt.mp hge)
        omega
      omega
    have hsplit : Finset.Icc 1 B = Finset.Icc 1 (m - 1) ∪ Finset.Icc m B := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (m - 1)) (Finset.Icc m B) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; rw [Finset.mem_Icc] at hr1 hr2; omega
    rw [htrunc1, hsplit, Finset.sum_union hdisj] at hYtail
    have hmid : ∑ r ∈ Finset.Icc m B, (tchoukaillonWidthS i j r + 1 - k) = B + 1 - m := by
      have hcongr : ∀ r ∈ Finset.Icc m B, tchoukaillonWidthS i j r + 1 - k = 1 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hkS := (le_tchoukaillonWidthS_iff hk2 (by omega)).mpr hr.2
        have hSR := (tchoukaillonWidth_interlace (i := i) (j := j) (m := r) (by omega)).2
        have hRk := antitone_tchoukaillonWidthR i j hr.1
        omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_one, Nat.card_Icc]
    rw [hmid] at hYtail
    have hlow_z :
        ((∑ r ∈ Finset.Icc 1 (m - 1), (tchoukaillonWidthS i j r + 1 - k) : ℕ) : ℤ) =
          (∑ r ∈ Finset.Icc 1 (m - 1), (tchoukaillonWidthS i j r : ℤ)) -
            ((m : ℤ) - 1) * ((k : ℤ) - 1) := by
      push_cast
      have hterm : ∀ r ∈ Finset.Icc 1 (m - 1),
          ((tchoukaillonWidthS i j r + 1 - k : ℕ) : ℤ) =
            (tchoukaillonWidthS i j r : ℤ) - ((k : ℤ) - 1) := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hkR : k ≤ tchoukaillonWidthR i j (r + 1) :=
          antitone_tchoukaillonWidthR i j (by omega : r + 1 ≤ m)
        have hRS := (tchoukaillonWidth_interlace (i := i) (j := j) hr.1).1
        have hkS : k ≤ tchoukaillonWidthS i j r := le_trans hkR hRS
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc]
      have hm_card : m - 1 + 1 - 1 = m - 1 := by omega
      rw [hm_card, nsmul_eq_mul, Nat.cast_sub hm]; push_cast; ring
    have hYz :
        (tchoukaillonTraceY i j k : ℤ) + (B : ℤ) =
          ((i + j + 1 : ℕ) : ℤ) +
            ((∑ r ∈ Finset.Icc 1 (m - 1), (tchoukaillonWidthS i j r + 1 - k) : ℕ) : ℤ) +
            ((B + 1 - m : ℕ) : ℤ) := by
      have h := congrArg (Nat.cast (R := ℤ)) (hYpred.symm.trans hYtail)
      push_cast at h ⊢
      linarith
    rw [hlow_z, show ((B + 1 - m : ℕ) : ℤ) = (B : ℤ) + 1 - (m : ℤ) by omega] at hYz
    linarith
  · have hk_eq : k = 1 := by omega
    have hb2_lt : tchoukaillonDropB i j 2 < m := by
      have ha2 : tchoukaillonDropA i j (k + 1) < m := tchoukaillonDropA_widthR_succ_lt hm
      rw [hk_eq] at ha2
      exact lt_of_le_of_lt (tchoukaillonDropB_le_dropA i j 2) ha2
    have hM := tchoukaillon_eq_add_sum_widthS i j
    have hsum_ext :
        ∑ r ∈ Finset.Icc 1 (tchoukaillonDropB i j 2), (tchoukaillonWidthS i j r - 1) =
          ∑ r ∈ Finset.Icc 1 (m - 1), (tchoukaillonWidthS i j r - 1) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot
      have hS1 : tchoukaillonWidthS i j r = 1 := by
        have h1 := one_le_tchoukaillonWidthS i j r
        by_contra hne
        have hr_le := (le_tchoukaillonWidthS_iff (i := i) (j := j) (k := 2) le_rfl hr.1).mp
          (by omega)
        omega
      omega
    rw [hsum_ext] at hM
    have hc := congrArg (Nat.cast (R := ℤ)) hM
    push_cast at hc
    have hterm : ∀ r ∈ Finset.Icc 1 (m - 1),
        ((tchoukaillonWidthS i j r - 1 : ℕ) : ℤ) = (tchoukaillonWidthS i j r : ℤ) - 1 := by
      intro r _; have := one_le_tchoukaillonWidthS i j r; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show m - 1 + 1 - 1 = m - 1 by omega, nsmul_eq_mul, Nat.cast_sub hm] at hc
    rw [hk_eq, tchoukaillonTraceY_one]
    push_cast at hc ⊢
    linarith

private lemma tchoukaillonRemF_eq_traceX {i j m : ℕ} (hm : 1 ≤ m) :
    tchoukaillonRemF i j m =
      (m : ℤ) * (tchoukaillonWidthS i j m : ℤ) -
        (tchoukaillonTraceX i j (tchoukaillonWidthS i j m) : ℤ) := by
  rw [tchoukaillonRemF_def]
  set k := tchoukaillonWidthS i j m
  have hk1 : 1 ≤ k := one_le_tchoukaillonWidthS i j m
  by_cases hk2 : 2 ≤ k
  · set A := tchoukaillonDropA i j k
    have hmB : m ≤ tchoukaillonDropB i j k := (le_tchoukaillonWidthS_iff hk2 hm).mp le_rfl
    have hmA : m ≤ A := le_trans hmB (tchoukaillonDropB_le_dropA i j k)
    have hAa2 : A ≤ tchoukaillonDropA i j 2 :=
      antitoneOn_tchoukaillonDropA i j (by change 2 ≤ 2; exact le_rfl)
        (by change 2 ≤ k; exact hk2) hk2
    have hXpred := tchoukaillonTraceX_pred_eq_add_dropA (i := i) (j := j) hk2
    have hXtail := tchoukaillonTraceX_eq_add_sum_dropA (i := i) (j := j) hk2
    rw [sum_tchoukaillonDropA_tail_eq_layer hk2] at hXtail
    have htrunc1 :
        ∑ r ∈ Finset.Icc 1 (tchoukaillonDropA i j 2), (tchoukaillonWidthR i j r + 1 - k) =
          ∑ r ∈ Finset.Icc 1 A, (tchoukaillonWidthR i j r + 1 - k) := by
      symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hAa2) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot
      have hltR : tchoukaillonWidthR i j r < k := by
        by_contra hge
        have hleA := (le_tchoukaillonWidthR_iff hk2 hr.1).mp (Nat.not_lt.mp hge)
        omega
      omega
    have hsplit : Finset.Icc 1 A = Finset.Icc 1 m ∪ Finset.Icc (m + 1) A := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (m + 1) A) := by
      rw [Finset.disjoint_left]; intro r hr1 hr2; rw [Finset.mem_Icc] at hr1 hr2; omega
    rw [htrunc1, hsplit, Finset.sum_union hdisj] at hXtail
    have hmid : ∑ r ∈ Finset.Icc (m + 1) A, (tchoukaillonWidthR i j r + 1 - k) = A - m := by
      have hcongr : ∀ r ∈ Finset.Icc (m + 1) A, tchoukaillonWidthR i j r + 1 - k = 1 := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hkR := (le_tchoukaillonWidthR_iff hk2 (by omega)).mpr hr.2
        have hRm1 := antitone_tchoukaillonWidthR i j hr.1
        have hRS := (tchoukaillonWidth_interlace (i := i) (j := j) hm).1
        omega
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, Nat.mul_one, Nat.card_Icc]
      omega
    rw [hmid] at hXtail
    have hlow_z :
        ((∑ r ∈ Finset.Icc 1 m, (tchoukaillonWidthR i j r + 1 - k) : ℕ) : ℤ) =
          (∑ r ∈ Finset.Icc 1 m, (tchoukaillonWidthR i j r : ℤ)) -
            (m : ℤ) * ((k : ℤ) - 1) := by
      push_cast
      have hterm : ∀ r ∈ Finset.Icc 1 m,
          ((tchoukaillonWidthR i j r + 1 - k : ℕ) : ℤ) =
            (tchoukaillonWidthR i j r : ℤ) - ((k : ℤ) - 1) := by
        intro r hr
        rw [Finset.mem_Icc] at hr
        have hkRm : k ≤ tchoukaillonWidthR i j m := (tchoukaillonWidth_interlace hm).2
        have hRmr := antitone_tchoukaillonWidthR i j hr.2
        have hkR : k ≤ tchoukaillonWidthR i j r := le_trans hkRm hRmr
        omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
        show m + 1 - 1 = m by omega, nsmul_eq_mul]
    have hXz := congrArg (Nat.cast (R := ℤ)) (hXpred.symm.trans hXtail)
    change ((tchoukaillonTraceX i j k + A : ℕ) : ℤ) = _ at hXz
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, hlow_z, Nat.cast_sub hmA] at hXz
    linarith
  · have hk_eq : k = 1 := by omega
    have hMpos := tchoukaillon_pos i j
    have ha2_le : tchoukaillonDropA i j 2 ≤ m := by
      have hb2 : tchoukaillonDropB i j (k + 1) < m := tchoukaillonDropB_widthS_succ_lt hm
      rw [hk_eq] at hb2
      change tchoukaillonDropB i j 2 < m at hb2
      have hab := tchoukaillonDropA_le_dropB_add_one i j 2
      omega
    have hM := tchoukaillon_eq_add_sum_widthR i j
    have hsum_ext :
        ∑ r ∈ Finset.Icc 1 (tchoukaillonDropA i j 2), (tchoukaillonWidthR i j r - 1) =
          ∑ r ∈ Finset.Icc 1 m, (tchoukaillonWidthR i j r - 1) := by
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right ha2_le) fun r hr hnot ↦ ?_
      rw [Finset.mem_Icc] at hr hnot
      have hR1 : tchoukaillonWidthR i j r = 1 := by
        have h1 := one_le_tchoukaillonWidthR i j r
        by_contra hne
        have hr_le := (le_tchoukaillonWidthR_iff (i := i) (j := j) (k := 2) le_rfl hr.1).mp
          (by omega)
        omega
      omega
    rw [hsum_ext] at hM
    have hc := congrArg (Nat.cast (R := ℤ)) hM
    push_cast at hc
    have hterm : ∀ r ∈ Finset.Icc 1 m,
        ((tchoukaillonWidthR i j r - 1 : ℕ) : ℤ) = (tchoukaillonWidthR i j r : ℤ) - 1 := by
      intro r _; have := one_le_tchoukaillonWidthR i j r; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc,
      show m + 1 - 1 = m by omega, nsmul_eq_mul] at hc
    rw [hk_eq, tchoukaillonTraceX_one, Nat.cast_sub hMpos]
    push_cast
    linarith

/-- Sharp bounds on the `R_m` rounding remainder (`m ≥ 1`):
`1 - m ≤ tchoukaillonRemE i j m ≤ m - 1`. -/
theorem tchoukaillonRemE_bounds {i j m : ℕ} (hm : 1 ≤ m) :
    1 - (m : ℤ) ≤ tchoukaillonRemE i j m ∧ tchoukaillonRemE i j m ≤ (m : ℤ) - 1 := by
  rw [tchoukaillonRemE_eq_traceY hm]
  set k := tchoukaillonWidthR i j m
  have hk1 : 1 ≤ k := one_le_tchoukaillonWidthR i j m
  have ha_succ := tchoukaillonDropA_widthR_succ_lt (i := i) (j := j) hm
  rw [tchoukaillonDropA_of_ge (by omega : 2 ≤ k + 1), Nat.add_sub_cancel] at ha_succ
  have hYhigh : tchoukaillonTraceY i j k < m * (k + 1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp ha_succ
  constructor
  · have hlin : m * (k + 1) = m * k + m := by ring
    omega
  · by_cases hk2 : 2 ≤ k
    · set A := tchoukaillonDropA i j k
      set B := tchoukaillonDropB i j k
      have hmA : m ≤ A := (le_tchoukaillonWidthR_iff hk2 hm).mp le_rfl
      have hAk : A * k ≤ tchoukaillonTraceY i j (k - 1) := by
        have ha := tchoukaillonDropA_of_ge (i := i) (j := j) hk2
        change A = _ at ha; rw [ha]; exact Nat.div_mul_le_self _ _
      have hBk : B * k ≤ tchoukaillonTraceX i j (k - 1) := by
        have hb := tchoukaillonDropB_of_ge (i := i) (j := j) hk2
        change B = _ at hb; rw [hb]; exact Nat.div_mul_le_self _ _
      have hbA : B ≤ A := tchoukaillonDropB_le_dropA i j k
      have hltXY : tchoukaillonTraceX i j (k - 1) < tchoukaillonTraceY i j (k - 1) :=
        tchoukaillonTrace_lt (by omega)
      have hYpred : tchoukaillonTraceY i j (k - 1) = tchoukaillonTraceY i j k + B :=
        tchoukaillonTraceY_pred_eq_add_dropB (i := i) (j := j) hk2
      have hmulA := mul_pred_add_self A k hk1
      have hmulm : m * (k - 1) ≤ A * (k - 1) := Nat.mul_le_mul_right (k - 1) hmA
      have hmulm_exp := mul_pred_add_self m k hk1
      by_cases hBA : B = A
      · rw [hBA] at hBk hYpred; omega
      · omega
    · have hk_eq : k = 1 := by omega
      rw [hk_eq, tchoukaillonTraceY_one]
      have hpos := tchoukaillon_pos i j
      omega

/-- Sharp bounds on the `S_m` rounding remainder (`m ≥ 1`):
`1 - m ≤ tchoukaillonRemF i j m ≤ m`. -/
theorem tchoukaillonRemF_bounds {i j m : ℕ} (hm : 1 ≤ m) :
    1 - (m : ℤ) ≤ tchoukaillonRemF i j m ∧ tchoukaillonRemF i j m ≤ (m : ℤ) := by
  rw [tchoukaillonRemF_eq_traceX hm]
  set k := tchoukaillonWidthS i j m
  have hk1 : 1 ≤ k := one_le_tchoukaillonWidthS i j m
  have hb_succ := tchoukaillonDropB_widthS_succ_lt (i := i) (j := j) hm
  rw [tchoukaillonDropB_of_ge (by omega : 2 ≤ k + 1), Nat.add_sub_cancel] at hb_succ
  have hXhigh : tchoukaillonTraceX i j k < m * (k + 1) :=
    (Nat.div_lt_iff_lt_mul (by omega)).mp hb_succ
  constructor
  · have hlin : m * (k + 1) = m * k + m := by ring
    omega
  · by_cases hk2 : 2 ≤ k
    · set A := tchoukaillonDropA i j k
      set B := tchoukaillonDropB i j k
      have hmB : m ≤ B := (le_tchoukaillonWidthS_iff hk2 hm).mp le_rfl
      have hBk : B * k ≤ tchoukaillonTraceX i j (k - 1) := by
        have hb := tchoukaillonDropB_of_ge (i := i) (j := j) hk2
        change B = _ at hb; rw [hb]; exact Nat.div_mul_le_self _ _
      have hY_ge_Ak : A * k ≤ tchoukaillonTraceY i j (k - 1) := by
        have ha := tchoukaillonDropA_of_ge (i := i) (j := j) hk2
        change A = _ at ha; rw [ha]; exact Nat.div_mul_le_self _ _
      have haB : A ≤ B + 1 := tchoukaillonDropA_le_dropB_add_one i j k
      have hbA : B ≤ A := tchoukaillonDropB_le_dropA i j k
      have hltXY := tchoukaillonTrace_lt (i := i) (j := j) (k := k - 1) (by omega)
      have hgap := (tchoukaillonTrace_gap (i := i) (j := j) (k := k - 1) (by omega)).2
      have hXpred : tchoukaillonTraceX i j (k - 1) = tchoukaillonTraceX i j k + A :=
        tchoukaillonTraceX_pred_eq_add_dropA (i := i) (j := j) hk2
      have hmulB := mul_pred_add_self B k hk1
      have hmulm : m * (k - 1) ≤ B * (k - 1) := Nat.mul_le_mul_right (k - 1) hmB
      have hmulm_exp := mul_pred_add_self m k hk1
      by_cases hAB : A = B
      · rw [hAB] at hXpred; omega
      · have hAB1 : A = B + 1 := by omega
        have hAk_exp : (B + 1) * k = B * k + k := by ring
        rw [hAB1] at hXpred
        rw [hAB1, hAk_exp] at hY_ge_Ak
        omega
    · have hk_eq : k = 1 := by omega
      rw [hk_eq]
      omega

/-- Exact nearest-integer width recurrence for `tchoukaillonWidthR` (`m ≥ 1`):
`R_m = ⌊((i + j + 1) + ∑_{r = 1}^{m - 1} S_r) / (2 m - 1) + 1 / 2⌋`. -/
theorem tchoukaillonWidthR_eq_round {i j m : ℕ} (hm : 1 ≤ m) :
    (tchoukaillonWidthR i j m : ℤ) =
      ⌊(((i + j + 1 : ℕ) : ℝ) + ∑ r ∈ Finset.Icc 1 (m - 1), (tchoukaillonWidthS i j r : ℝ)) /
          (2 * (m : ℝ) - 1) +
        1 / 2⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hlin := congrArg (Int.cast (R := ℝ)) (tchoukaillonWidthR_mul_eq_add_remE i j m)
  push_cast at hlin ⊢
  obtain ⟨hE_low, hE_high⟩ := tchoukaillonRemE_bounds (i := i) (j := j) hm
  have hE_low_r : 1 - (m : ℝ) ≤ (tchoukaillonRemE i j m : ℝ) := by exact_mod_cast hE_low
  have hE_high_r : (tchoukaillonRemE i j m : ℝ) ≤ (m : ℝ) - 1 := by exact_mod_cast hE_high
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) < 2 * (m : ℝ) - 1 := by linarith
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hden]
    nlinarith
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hden]
    nlinarith

/-- Exact nearest-integer width recurrence for `tchoukaillonWidthS` (`m ≥ 1`):
`S_m = ⌊(i + ∑_{r = 1}^m R_r) / (2 m) + 1 / 2⌋`. -/
theorem tchoukaillonWidthS_eq_round {i j m : ℕ} (hm : 1 ≤ m) :
    (tchoukaillonWidthS i j m : ℤ) =
      ⌊((i : ℝ) + ∑ r ∈ Finset.Icc 1 m, (tchoukaillonWidthR i j r : ℝ)) / (2 * (m : ℝ)) +
        1 / 2⌋ := by
  symm
  rw [Int.floor_eq_iff]
  have hlin := congrArg (Int.cast (R := ℝ)) (tchoukaillonWidthS_mul_eq_add_remF i j m)
  push_cast at hlin ⊢
  obtain ⟨hF_low, hF_high⟩ := tchoukaillonRemF_bounds (i := i) (j := j) hm
  have hF_low_r : 1 - (m : ℝ) ≤ (tchoukaillonRemF i j m : ℝ) := by exact_mod_cast hF_low
  have hF_high_r : (tchoukaillonRemF i j m : ℝ) ≤ (m : ℝ) := by exact_mod_cast hF_high
  have hm_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hden : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  constructor
  · rw [← sub_le_iff_le_add, le_div_iff₀ hden]
    nlinarith
  · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hden]
    nlinarith

end Papers.arxiv_2608_17517

end
