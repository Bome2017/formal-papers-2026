module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Cavalagli, Alberto Bemporad, Mario
   Zanon, "Characterization and Computation of Feedback Nash Equilibria in Scalar Discounted
   N-Player Linear Quadratic Games", arXiv:2606.13087 (v1), https://arxiv.org/abs/2606.13087.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13087.SymmetricRootTrichotomy
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Scalar Discounted LQ Games: Outer-Root Counting and Equilibrium Finiteness

This module establishes exact outer-root counting and `Fintype` cardinality formulas for
non-symmetric feedback Nash equilibria (FNE) in symmetric scalar discounted $N$-player LQ games
under standard Lean axioms:

1. **Critical values, pivot threshold, and multiplicity definitions**: `symmPhiCritVal`,
   `symmPivotVal`, `symmOuterRootCount`, `activeRootThreshold`, and `paperMultiplicityFormula`.
2. **Exact outer-root bijection and finiteness**: `symmOuterRootEquivFin`,
   `nonSymmFNEFintype`, `nonSymmStableFNEFintype`, `card_nonSymm_isFNE_eq`,
   `card_nonSymm_isStableFNE_eq`, and `card_isStableFNE_eq_one_add`.

## Main declarations

- `symmPhiCritVal`, `symmPivotVal`, `symmOuterRootCount`, `activeRootThreshold`,
  `paperMultiplicityFormula`: critical values, pivot threshold, outer root counts, active index
  $\hat{p}$, and multiplicity formula $M$.
- `symmOuterRootEquivFin`, `nonSymmFNEFintype`, `nonSymmStableFNEFintype`: explicit finite
  equivalences for outer roots and non-symmetric (stable) FNE.
- `card_nonSymm_isFNE_eq`, `card_nonSymm_isStableFNE_eq`, `card_isStableFNE_eq_one_add`:
  exact cardinality formulas for non-symmetric FNE, non-symmetric stable FNE, and total stable
  FNE.

## Source correspondence

Anchored to Section 4 (`\label{sec:symmetric_setting}`, Eqs. `\ref{eq:cardinality}`--
`\ref{eq:condition_multiplicity}` and Theorem 4.2, unlabelled in `LQ_N_player.tex`,
lines 285--303) of `LQ_N_player.tex` (`arXiv:2606.13087v1`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13087

/-! ### Critical values, pivot threshold, and multiplicity formulas -/

section MultiplicityDefs

/-- Sign-adjusted critical value $\Phi_p(\bar{k}_p)\,\mathrm{sign}(-a)$. -/
def symmPhiCritVal (N p : ℕ) (a γ σ₀ : ℝ) : ℝ :=
  symmPhi N p a γ σ₀ (symmPhiCritPt N p a γ σ₀) * Real.sign (-a)

/-- Definitional identity for `symmPhiCritVal`. -/
theorem symmPhiCritVal_def (N p : ℕ) (a γ σ₀ : ℝ) :
    symmPhiCritVal N p a γ σ₀ =
      symmPhi N p a γ σ₀ (symmPhiCritPt N p a γ σ₀) * Real.sign (-a) := rfl

/-- Pivot threshold value $|a| - \sqrt{\sigma_0}(N - 1) - \sqrt{\sigma_0 + 1/\gamma}$, which
vanishes at the symmetric collapse boundary. -/
def symmPivotVal (N : ℕ) (a γ σ₀ : ℝ) : ℝ :=
  |a| - √σ₀ * ((N : ℝ) - 1) - √(σ₀ + 1 / γ)

/-- Definitional identity for `symmPivotVal`. -/
theorem symmPivotVal_def (N : ℕ) (a γ σ₀ : ℝ) :
    symmPivotVal N a γ σ₀ = |a| - √σ₀ * ((N : ℝ) - 1) - √(σ₀ + 1 / γ) := rfl

/-- Strict positivity of `symmPivotVal` characterizes the strict active-pair bound. -/
theorem symmPivotVal_pos_iff (N : ℕ) (a γ σ₀ : ℝ) :
    0 < symmPivotVal N a γ σ₀ ↔ √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / γ) < |a| := by
  rw [symmPivotVal_def]; constructor <;> intro h <;> linarith

/-- Nonnegativity of `symmPivotVal` characterizes the non-strict bound of
Eq. (`\ref{eq:N_even}`). -/
theorem symmPivotVal_nonneg_iff (N : ℕ) (a γ σ₀ : ℝ) :
    0 ≤ symmPivotVal N a γ σ₀ ↔ √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / γ) ≤ |a| := by
  rw [symmPivotVal_def]; constructor <;> intro h <;> linarith

/-- Vanishing of `symmPivotVal` characterizes the boundary equality
$|a| = \sqrt{\sigma_0}(N - 1) + \sqrt{\sigma_0 + 1/\gamma}$. -/
theorem symmPivotVal_eq_zero_iff (N : ℕ) (a γ σ₀ : ℝ) :
    symmPivotVal N a γ σ₀ = 0 ↔ |a| = √σ₀ * ((N : ℝ) - 1) + √(σ₀ + 1 / γ) := by
  rw [symmPivotVal_def]; constructor <;> intro h <;> linarith

/-- Relation between `symmPhiCritVal` and `symmPhiReduced` at the positive critical point. -/
theorem symmPhiCritVal_eq_neg_reduced {N p : ℕ} {a γ σ₀ tBar : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) (htBar : 0 < tBar)
    (hkBar : symmPhiCritPt N p a γ σ₀ = -Real.sign a * tBar) :
    symmPhiCritVal N p a γ σ₀ = -symmPhiReduced N p a γ σ₀ tBar := by
  rw [symmPhiCritVal_def, hkBar, symmPhi_mul_sign_neg_eq_neg_symmPhiReduced N p ha hγ hσ₀ htBar]

/-- Value of `symmPhiReduced` at $\sqrt{\sigma_0}$ equals `-symmPivotVal N a γ σ₀`. -/
theorem symmPhiReduced_sqrt_sigma_eq_neg_pivot (N p : ℕ) (a : ℝ) {γ σ₀ : ℝ}
    (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    symmPhiReduced N p a γ σ₀ (√σ₀) = -symmPivotVal N a γ σ₀ := by
  rw [symmPhiReduced_sqrt_sigma N p a hγ hσ₀, symmPivotVal_def]
  ring

/-- For even $N$ ($N \ge 2$), the midpoint critical value `symmPhiCritVal N (N / 2) a γ σ₀` equals
`symmPivotVal N a γ σ₀`. -/
theorem symmCritVal_even_mid_eq_pivot {N : ℕ} (hN : 2 ≤ N) (heven : Even N)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    symmPhiCritVal N (N / 2) a γ σ₀ = symmPivotVal N a γ σ₀ := by
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp heven
  have hm : 1 ≤ m := by omega
  have hhalf : 2 * m / 2 = m := Nat.mul_div_right m two_pos
  rw [hhalf, symmPhiCritVal_def, symmPhiCritPt_even_mid hm ha hγ hσ₀,
    symmPhi_at_neg_sign_sqrt (2 * m) m ha hγ hσ₀, symmPivotVal_def]

/-- For $1 \le p$ and $2p < N$, `symmPivotVal N a γ σ₀ < symmPhiCritVal N p a γ σ₀`. -/
theorem symmPivotVal_lt_critVal_of_two_mul_lt {N p : ℕ} (hp1 : 1 ≤ p) (hp2 : 2 * p < N)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    symmPivotVal N a γ σ₀ < symmPhiCritVal N p a γ σ₀ := by
  have hpN : p ≤ N - 1 := by omega
  obtain ⟨tBar, htBar_pos, htBar_deriv, hkBar_eq⟩ :=
    symmPhiCritPt_eq_neg_sign_mul hp1 hpN ha hγ hσ₀
  have hsqrt_pos : 0 < √σ₀ := Real.sqrt_pos.mpr hσ₀
  have hderiv_sqrt : symmPhiReducedDeriv N p σ₀ γ (√σ₀) < 0 := by
    rw [symmPhiReducedDeriv_sqrt_sigma N p hγ hσ₀]
    have hlt : 2 * (p : ℝ) < N := by exact_mod_cast hp2
    linarith
  have hne : √σ₀ ≠ tBar := fun heq ↦ by
    rw [heq, htBar_deriv] at hderiv_sqrt; exact lt_irrefl 0 hderiv_sqrt
  have hmin := symmPhiReduced_crit_strict_min hp1 hpN a hγ hσ₀ htBar_pos htBar_deriv hsqrt_pos hne
  have hpiv_eq := symmPhiReduced_sqrt_sigma_eq_neg_pivot N p a hγ hσ₀
  rw [symmPhiCritVal_eq_neg_reduced ha hγ hσ₀ htBar_pos hkBar_eq]
  linarith

/-- Exact number of outer roots $k$ ($\sqrt{\sigma_0} < |k|$) of $\Phi_p(k) = 0$ for
$1 \le p \le N - 1$, $a \ne 0$, $\gamma > 0$, and $\sigma_0 > 0$. -/
def symmOuterRootCount (N p : ℕ) (a γ σ₀ : ℝ) : ℕ :=
  if 2 * p < N then
    if 0 < symmPhiCritVal N p a γ σ₀ ∧ symmPivotVal N a γ σ₀ < 0 then 2
    else if 0 ≤ symmPhiCritVal N p a γ σ₀ then 1
    else 0
  else if 2 * p = N then
    if 0 < symmPhiCritVal N p a γ σ₀ then 1 else 0
  else
    if 0 < symmPhiCritVal N (N - p) a γ σ₀ ∧ 0 < symmPivotVal N a γ σ₀ then 1
    else 0

/-- Definitional identity for `symmOuterRootCount`. -/
theorem symmOuterRootCount_def (N p : ℕ) (a γ σ₀ : ℝ) :
    symmOuterRootCount N p a γ σ₀ =
      if 2 * p < N then
        if 0 < symmPhiCritVal N p a γ σ₀ ∧ symmPivotVal N a γ σ₀ < 0 then 2
        else if 0 ≤ symmPhiCritVal N p a γ σ₀ then 1
        else 0
      else if 2 * p = N then
        if 0 < symmPhiCritVal N p a γ σ₀ then 1 else 0
      else
        if 0 < symmPhiCritVal N (N - p) a γ σ₀ ∧ 0 < symmPivotVal N a γ σ₀ then 1
        else 0 := rfl

/-- Largest active bipartition index $\hat{p} \in \{0, \dots, \lfloor N/2 \rfloor\}$ satisfying
$\Phi_p(\bar{k}_p)\,\mathrm{sign}(-a) \ge 0$ (Eq. `\ref{eq:condition_multiplicity}`). -/
def activeRootThreshold (N : ℕ) (a γ σ₀ : ℝ) : ℕ :=
  ((Finset.Icc 1 (N / 2)).filter (fun p ↦ 0 ≤ symmPhiCritVal N p a γ σ₀)).sup id

/-- Definitional identity for `activeRootThreshold`. -/
theorem activeRootThreshold_def (N : ℕ) (a γ σ₀ : ℝ) :
    activeRootThreshold N a γ σ₀ =
      ((Finset.Icc 1 (N / 2)).filter (fun p ↦ 0 ≤ symmPhiCritVal N p a γ σ₀)).sup id := rfl

/-- Upper bound `activeRootThreshold N a γ σ₀ ≤ N / 2`. -/
theorem activeRootThreshold_le (N : ℕ) (a γ σ₀ : ℝ) :
    activeRootThreshold N a γ σ₀ ≤ N / 2 := by
  rw [activeRootThreshold_def]
  refine Finset.sup_le fun p hp ↦ ?_
  exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2

/-- Characterization of `1 ≤ p ≤ activeRootThreshold N a γ σ₀` via downward closedness of
`0 ≤ symmPhiCritVal N p a γ σ₀`. -/
theorem le_activeRootThreshold_iff {N p : ℕ} (hp1 : 1 ≤ p) {a γ σ₀ : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    p ≤ activeRootThreshold N a γ σ₀ ↔ p ≤ N / 2 ∧ 0 ≤ symmPhiCritVal N p a γ σ₀ := by
  rw [activeRootThreshold_def]
  refine ⟨fun hle ↦ ?_, fun ⟨hpN, hcrit⟩ ↦ ?_⟩
  · have hmem_nonempty :
        ((Finset.Icc 1 (N / 2)).filter (fun q ↦ 0 ≤ symmPhiCritVal N q a γ σ₀)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sup_empty, Nat.bot_eq_zero] at hle
      omega
    obtain ⟨q, hq_mem, hq_sup⟩ := Finset.exists_mem_eq_sup _ hmem_nonempty id
    obtain ⟨hq_icc, hq_crit⟩ := Finset.mem_filter.mp hq_mem
    obtain ⟨_, hqN⟩ := Finset.mem_Icc.mp hq_icc
    have hpq : p ≤ q := by simpa [hq_sup] using hle
    refine ⟨hpq.trans hqN, ?_⟩
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact hq_crit
    · exact (hq_crit.trans_lt (symmPhi_crit_strictAnti hp1 hlt hqN ha hγ hσ₀)).le
  · exact Finset.le_sup (f := id)
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp1, hpN⟩, hcrit⟩)

/-- Filter of `Finset.Icc 1 (N / 2)` by `0 ≤ symmPhiCritVal N p a γ σ₀` equals
`Finset.Icc 1 (activeRootThreshold N a γ σ₀)`. -/
theorem filter_critVal_eq_Icc_activeRootThreshold (N : ℕ) {a γ σ₀ : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    (Finset.Icc 1 (N / 2)).filter (fun p ↦ 0 ≤ symmPhiCritVal N p a γ σ₀) =
      Finset.Icc 1 (activeRootThreshold N a γ σ₀) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hp1, hpN⟩, hcrit⟩
    exact ⟨hp1, (le_activeRootThreshold_iff hp1 ha hγ hσ₀).mpr ⟨hpN, hcrit⟩⟩
  · rintro ⟨hp1, hp_le⟩
    obtain ⟨hpN, hcrit⟩ := (le_activeRootThreshold_iff hp1 ha hγ hσ₀).mp hp_le
    exact ⟨⟨hp1, hpN⟩, hcrit⟩

/-- Under the non-strict bound `√σ₀ * (N - 1) + √(σ₀ + 1 / γ) ≤ |a|`, `activeRootThreshold` attains
its maximum value `N / 2`. -/
theorem activeRootThreshold_eq_half_of_nonneg {N : ℕ} (hN : 2 ≤ N)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (hpiv : 0 ≤ symmPivotVal N a γ σ₀) :
    activeRootThreshold N a γ σ₀ = N / 2 := by
  have hm1 : 1 ≤ N / 2 := by omega
  refine le_antisymm (activeRootThreshold_le N a γ σ₀)
    ((le_activeRootThreshold_iff hm1 ha hγ hσ₀).mpr ⟨le_rfl, ?_⟩)
  rcases Nat.even_or_odd N with heven | hodd
  · rwa [symmCritVal_even_mid_eq_pivot hN heven ha hγ hσ₀]
  · have h2m : 2 * (N / 2) < N := by obtain ⟨k, rfl⟩ := hodd; omega
    exact hpiv.trans (symmPivotVal_lt_critVal_of_two_mul_lt hm1 h2m ha hγ hσ₀).le

/-- Paper multiplicity formula $M$ from Eq. (`\ref{eq:cardinality}`):
$M = 2 \sum_{z=1}^{\hat{p}} \binom{N}{z} -
\mathbf{1}_{\{N\text{ even},\,\hat{p} = N/2\}} \binom{N}{N/2}$. -/
def paperMultiplicityFormula (N : ℕ) (a γ σ₀ : ℝ) : ℕ :=
  let pHat := activeRootThreshold N a γ σ₀
  2 * (∑ z ∈ Finset.Icc 1 pHat, Nat.choose N z) -
    if Even N ∧ pHat = N / 2 then Nat.choose N (N / 2) else 0

/-- Definitional identity for `paperMultiplicityFormula`. -/
theorem paperMultiplicityFormula_def (N : ℕ) (a γ σ₀ : ℝ) :
    paperMultiplicityFormula N a γ σ₀ =
      2 * (∑ z ∈ Finset.Icc 1 (activeRootThreshold N a γ σ₀), Nat.choose N z) -
        if Even N ∧ activeRootThreshold N a γ σ₀ = N / 2 then Nat.choose N (N / 2) else 0 :=
  rfl

end MultiplicityDefs

end Papers.arxiv_2606_13087

end

/-! ### Exact outer-root equivalence and `Fintype` cardinality -/

public section

noncomputable section

namespace Papers.arxiv_2606_13087

section OuterRootCounting

lemma reduced_pos_roots_of_crit_pos {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N - 1)
    {a γ σ₀ tBar : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (htBar_pos : 0 < tBar)
    (hkBar_eq : symmPhiCritPt N q a γ σ₀ = -Real.sign a * tBar)
    (hcrit : 0 < symmPhiCritVal N q a γ σ₀) :
    ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ < tBar ∧ tBar < r₂ ∧
      symmPhiReduced N q a γ σ₀ r₁ = 0 ∧ symmPhiReduced N q a γ σ₀ r₂ = 0 ∧
      ∀ t : ℝ, 0 < t → (symmPhiReduced N q a γ σ₀ t = 0 ↔ t = r₁ ∨ t = r₂) := by
  have hN : 2 ≤ N := by omega
  have hcrit' : 0 < symmPhi N q a γ σ₀ (symmPhiCritPt N q a γ σ₀) * Real.sign (-a) := hcrit
  obtain ⟨k₁, k₂, hk₁_ne, hk₂_ne, _, hk₁_lt, hk₂_gt, hk₁_phi, hk₂_phi, hk_uniq⟩ :=
    symmPhi_two_roots_of_crit_pos hq1 hqN ha hγ hσ₀ hcrit'
  obtain ⟨hr₁_pos, hr₁_red, _⟩ :=
    symmPhi_nonzero_root_to_reduced hN hq1 hqN ha hγ hσ₀ hk₁_ne hk₁_phi
  obtain ⟨hr₂_pos, hr₂_red, _⟩ :=
    symmPhi_nonzero_root_to_reduced hN hq1 hqN ha hγ hσ₀ hk₂_ne hk₂_phi
  set s : ℝ := Real.sign a
  have hs_sq : s * s = 1 := sign_sq_of_ne_zero ha
  have hs_abs : |s| = 1 := by
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
      simp [s, Real.sign_of_neg, Real.sign_of_pos, *]
  have hs_ne : s ≠ 0 := abs_pos.mp (by rw [hs_abs]; exact zero_lt_one)
  have hkBar_abs : |symmPhiCritPt N q a γ σ₀| = tBar := by
    rw [hkBar_eq, abs_mul, abs_neg, hs_abs, one_mul, abs_of_pos htBar_pos]
  have hr₁_lt : -s * k₁ < tBar := by
    have h1 : |-s * k₁| = |k₁| := by rw [abs_mul, abs_neg, hs_abs, one_mul]
    rw [abs_of_pos hr₁_pos] at h1
    linarith
  have hr₂_gt : tBar < -s * k₂ := by
    have h1 : |-s * k₂| = |k₂| := by rw [abs_mul, abs_neg, hs_abs, one_mul]
    rw [abs_of_pos hr₂_pos] at h1
    linarith
  refine ⟨-s * k₁, -s * k₂, hr₁_pos, hr₁_lt, hr₂_gt, hr₁_red, hr₂_red, fun t ht_pos ↦ ?_⟩
  refine ⟨fun ht_red ↦ ?_, fun h_or ↦ by rcases h_or with rfl | rfl <;> assumption⟩
  have hk_ne : -s * t ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs_ne) ht_pos.ne'
  have hk_phi : symmPhi N q a γ σ₀ (-s * t) = 0 := by
    have hrel := sign_mul_symmPhi_eq_symmPhiReduced N q ha hγ hσ₀ ht_pos
    rw [ht_red] at hrel
    exact (mul_eq_zero.mp hrel).resolve_left hs_ne
  rcases hk_uniq (-s * t) hk_ne hk_phi with h_eq | h_eq
  · exact Or.inl <| calc
      t = (s * s) * t := by rw [hs_sq, one_mul]
      _ = -s * (-s * t) := by ring
      _ = -s * k₁ := by rw [h_eq]
  · exact Or.inr <| calc
      t = (s * s) * t := by rw [hs_sq, one_mul]
      _ = -s * (-s * t) := by ring
      _ = -s * k₂ := by rw [h_eq]

lemma sqrt_le_tBar_of_two_mul_le {N q : ℕ} (hq1 : 1 ≤ q) (hqN : q ≤ N - 1)
    (hq2 : 2 * q ≤ N) {γ σ₀ tBar : ℝ} (hγ : 0 < γ) (hσ₀ : 0 < σ₀)
    (htBar_pos : 0 < tBar) (htBar_deriv : symmPhiReducedDeriv N q σ₀ γ tBar = 0) :
    √σ₀ ≤ tBar := by
  by_contra! hlt
  have hderiv : symmPhiReducedDeriv N q σ₀ γ (√σ₀) ≤ 0 := by
    rw [symmPhiReducedDeriv_sqrt_sigma N q hγ hσ₀]
    have hle : 2 * (q : ℝ) ≤ N := by exact_mod_cast hq2
    linarith
  linarith [strictMonoOn_symmPhiReducedDeriv hq1 hqN hγ hσ₀ htBar_pos (Real.sqrt_pos.mpr hσ₀) hlt]

/-- Explicit bijection between outer roots `{k : ℝ // symmPhi N p a γ σ₀ k = 0 ∧ √σ₀ < |k|}`
and `Fin (symmOuterRootCount N p a γ σ₀)`. -/
def symmOuterRootEquivFin {N p : ℕ} (hp1 : 1 ≤ p) (hpN : p ≤ N - 1)
    {a γ σ₀ : ℝ} (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    {k : ℝ // symmPhi N p a γ σ₀ k = 0 ∧ √σ₀ < |k|} ≃
      Fin (symmOuterRootCount N p a γ σ₀) :=
  have hN : 2 ≤ N := by omega
  let eGt :
      {k : ℝ // symmPhi N p a γ σ₀ k = 0 ∧ √σ₀ < |k|} ≃
        {t : ℝ // √σ₀ < t ∧ symmPhiReduced N p a γ σ₀ t = 0} :=
    { toFun := fun k ↦ ⟨-Real.sign a * k.1, by
        have hk_ne : k.1 ≠ 0 := abs_pos.mp ((Real.sqrt_nonneg σ₀).trans_lt k.2.2)
        obtain ⟨ht_pos, ht_red, _⟩ :=
          symmPhi_nonzero_root_to_reduced hN hp1 hpN ha hγ hσ₀ hk_ne k.2.1
        have hs_abs : |Real.sign a| = 1 := by
          rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
            simp [Real.sign_of_neg, Real.sign_of_pos, *]
        have habs : |-Real.sign a * k.1| = |k.1| := by
          rw [abs_mul, abs_neg, hs_abs, one_mul]
        rw [abs_of_pos ht_pos] at habs
        exact ⟨habs ▸ k.2.2, ht_red⟩⟩
      invFun := fun t ↦ ⟨-Real.sign a * t.1, by
        have ht_pos : 0 < t.1 := (Real.sqrt_nonneg σ₀).trans_lt t.2.1
        have hs_abs : |Real.sign a| = 1 := by
          rcases lt_or_gt_of_ne ha with ha_neg | ha_pos <;>
            simp [Real.sign_of_neg, Real.sign_of_pos, *]
        have hs_ne : Real.sign a ≠ 0 := abs_pos.mp (by rw [hs_abs]; exact zero_lt_one)
        have hrel := sign_mul_symmPhi_eq_symmPhiReduced N p ha hγ hσ₀ ht_pos
        rw [t.2.2] at hrel
        refine ⟨(mul_eq_zero.mp hrel).resolve_left hs_ne, ?_⟩
        rw [abs_mul, abs_neg, hs_abs, one_mul, abs_of_pos ht_pos]
        exact t.2.1⟩
      left_inv := fun k ↦ Subtype.ext <| by
        calc -Real.sign a * (-Real.sign a * k.1)
            = (Real.sign a * Real.sign a) * k.1 := by ring
          _ = k.1 := by rw [sign_sq_of_ne_zero ha, one_mul]
      right_inv := fun t ↦ Subtype.ext <| by
        calc -Real.sign a * (-Real.sign a * t.1)
            = (Real.sign a * Real.sign a) * t.1 := by ring
          _ = t.1 := by rw [sign_sq_of_ne_zero ha, one_mul] }
  let eFin0 : ∀ {P : ℝ → Prop}, (∀ x, ¬ P x) → {x : ℝ // P x} ≃ Fin 0 := fun h ↦
    { toFun := fun x ↦ False.elim (h x.1 x.2)
      invFun := fun i ↦ Fin.elim0 i
      left_inv := fun x ↦ False.elim (h x.1 x.2)
      right_inv := fun i ↦ Fin.elim0 i }
  let eFin1 : ∀ {P : ℝ → Prop} (c : ℝ), (∀ x, P x ↔ x = c) → {x : ℝ // P x} ≃ Fin 1 :=
    fun c h ↦
      { toFun := fun _ ↦ ⟨0, zero_lt_one⟩
        invFun := fun _ ↦ ⟨c, (h c).mpr rfl⟩
        left_inv := fun x ↦ Subtype.ext ((h x.1).mp x.2).symm
        right_inv := fun i ↦ Fin.ext (by omega) }
  let eFin2 : ∀ {P : ℝ → Prop} (a₁ b₁ : ℝ), a₁ ≠ b₁ →
      (∀ x, P x ↔ x = a₁ ∨ x = b₁) → {x : ℝ // P x} ≃ Fin 2 := fun a₁ b₁ hab h ↦
    { toFun := fun x ↦ if x.1 = a₁ then ⟨0, by norm_num⟩ else ⟨1, by norm_num⟩
      invFun := fun i ↦
        if i.1 = 0 then ⟨a₁, (h a₁).mpr (Or.inl rfl)⟩ else ⟨b₁, (h b₁).mpr (Or.inr rfl)⟩
      left_inv := fun x ↦ Subtype.ext <| by
        rcases (h x.1).mp x.2 with hx | hx
        · simp only [hx, ↓reduceIte]
        · simp only [hx, hab.symm, ↓reduceIte, one_ne_zero]
      right_inv := fun i ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
        · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, hab.symm] }
  let eLe : ∀ (q : ℕ) (hq1 : 1 ≤ q) (hqN : q ≤ N - 1) (hq2 : 2 * q ≤ N),
      {t : ℝ // √σ₀ < t ∧ symmPhiReduced N q a γ σ₀ t = 0} ≃
        Fin (symmOuterRootCount N q a γ σ₀) := fun q hq1 hqN hq2 ↦
    let tBar := (existsUnique_symmPhiReducedCritPt hq1 hqN hγ hσ₀).exists.choose
    have htBar := (existsUnique_symmPhiReducedCritPt hq1 hqN hγ hσ₀).exists.choose_spec
    have htBar_pos : 0 < tBar := htBar.1
    have htBar_deriv : symmPhiReducedDeriv N q σ₀ γ tBar = 0 := htBar.2
    have hkBar_eq : symmPhiCritPt N q a γ σ₀ = -Real.sign a * tBar :=
      dite_eq_left ⟨hq1, hqN, ha, hγ, hσ₀⟩
    have hsqrt_le : √σ₀ ≤ tBar :=
      sqrt_le_tBar_of_two_mul_le hq1 hqN hq2 hγ hσ₀ htBar_pos htBar_deriv
    if hcrit_neg : symmPhiCritVal N q a γ σ₀ < 0 then
      have hnone : ∀ t : ℝ, ¬ (√σ₀ < t ∧ symmPhiReduced N q a γ σ₀ t = 0) :=
        fun t ⟨ht_gt, ht_red⟩ ↦ by
          have hpos : 0 < t := (Real.sqrt_nonneg σ₀).trans_lt ht_gt
          have hbar_pos : 0 < symmPhiReduced N q a γ σ₀ tBar := by
            rw [symmPhiCritVal_eq_neg_reduced ha hγ hσ₀ htBar_pos hkBar_eq] at hcrit_neg
            linarith
          linarith [symmPhiReduced_crit_le hq1 hqN a hγ hσ₀ htBar_pos htBar_deriv hpos]
      have h1 : ¬ (0 < symmPhiCritVal N q a γ σ₀) := not_lt.mpr hcrit_neg.le
      have h2 : ¬ (0 ≤ symmPhiCritVal N q a γ σ₀) := not_le.mpr hcrit_neg
      have hcount : symmOuterRootCount N q a γ σ₀ = 0 := by
        rw [symmOuterRootCount_def]
        by_cases hq : 2 * q < N
        · simp [hq, h1, h2]
        · have h2q : 2 * q = N := by omega
          simp [h2q, h1]
      (eFin0 hnone).trans (Equiv.cast (congrArg Fin hcount.symm))
    else if hcrit_zero : symmPhiCritVal N q a γ σ₀ = 0 then
      have hbar_red : symmPhiReduced N q a γ σ₀ tBar = 0 := by
        rw [symmPhiCritVal_eq_neg_reduced ha hγ hσ₀ htBar_pos hkBar_eq] at hcrit_zero
        linarith
      if hlt : 2 * q < N then
        have hsqrt_lt : √σ₀ < tBar := lt_of_le_of_ne hsqrt_le fun heq ↦ by
          have h1 : symmPhiReducedDeriv N q σ₀ γ (√σ₀) = 0 := heq ▸ htBar_deriv
          rw [symmPhiReducedDeriv_sqrt_sigma N q hγ hσ₀] at h1
          have h2 : 2 * (q : ℝ) < N := by exact_mod_cast hlt
          linarith
        have huniq : ∀ t : ℝ, (√σ₀ < t ∧ symmPhiReduced N q a γ σ₀ t = 0) ↔ t = tBar :=
          fun t ↦ by
            refine ⟨fun ⟨ht_gt, ht_red⟩ ↦ ?_, fun heq ↦ ⟨heq ▸ hsqrt_lt, heq ▸ hbar_red⟩⟩
            by_contra! hne
            have hpos : 0 < t := (Real.sqrt_nonneg σ₀).trans_lt ht_gt
            have hmin :=
              symmPhiReduced_crit_strict_min hq1 hqN a hγ hσ₀ htBar_pos htBar_deriv hpos hne
            linarith
        have hcount : symmOuterRootCount N q a γ σ₀ = 1 := by
          rw [symmOuterRootCount_def]; simp [hlt, hcrit_zero]
        (eFin1 tBar huniq).trans (Equiv.cast (congrArg Fin hcount.symm))
      else
        have h2q_eq : 2 * q = N := by omega
        have hsqrt_eq : √σ₀ = tBar := by
          refine (existsUnique_symmPhiReducedCritPt hq1 hqN hγ hσ₀).unique
            ⟨Real.sqrt_pos.mpr hσ₀, ?_⟩ ⟨htBar_pos, htBar_deriv⟩
          rw [symmPhiReducedDeriv_sqrt_sigma N q hγ hσ₀]
          have h1 : 2 * (q : ℝ) = N := by exact_mod_cast h2q_eq
          linarith
        have hnone : ∀ t : ℝ, ¬ (√σ₀ < t ∧ symmPhiReduced N q a γ σ₀ t = 0) :=
          fun t ⟨ht_gt, ht_red⟩ ↦ by
            have hpos : 0 < t := (Real.sqrt_nonneg σ₀).trans_lt ht_gt
            have hne : t ≠ tBar := by linarith
            have hmin :=
              symmPhiReduced_crit_strict_min hq1 hqN a hγ hσ₀ htBar_pos htBar_deriv hpos hne
            linarith
        have hcount : symmOuterRootCount N q a γ σ₀ = 0 := by
          rw [symmOuterRootCount_def]; simp [h2q_eq, hcrit_zero]
        (eFin0 hnone).trans (Equiv.cast (congrArg Fin hcount.symm))
    else
      have hcrit_pos : 0 < symmPhiCritVal N q a γ σ₀ :=
        lt_of_le_of_ne (not_lt.mp hcrit_neg) (Ne.symm hcrit_zero)
      let hex := reduced_pos_roots_of_crit_pos hq1 hqN ha hγ hσ₀ htBar_pos hkBar_eq hcrit_pos
      let r₁ := hex.choose
      let r₂ := hex.choose_spec.choose
      have hr_spec := hex.choose_spec.choose_spec
      have hr₁_pos : 0 < r₁ := hr_spec.1
      have hr₁_lt : r₁ < tBar := hr_spec.2.1
      have hr₂_gt : tBar < r₂ := hr_spec.2.2.1
      have hr₁_red : symmPhiReduced N q a γ σ₀ r₁ = 0 := hr_spec.2.2.2.1
      have hr₂_red : symmPhiReduced N q a γ σ₀ r₂ = 0 := hr_spec.2.2.2.2.1
      have hr_uniq : ∀ t : ℝ, 0 < t → (symmPhiReduced N q a γ σ₀ t = 0 ↔ t = r₁ ∨ t = r₂) :=
        hr_spec.2.2.2.2.2
      have hr₂_gt_sqrt : √σ₀ < r₂ := hsqrt_le.trans_lt hr₂_gt
      if hlt : 2 * q < N then
        have hsqrt_lt : √σ₀ < tBar := lt_of_le_of_ne hsqrt_le fun heq ↦ by
          have h1 : symmPhiReducedDeriv N q σ₀ γ (√σ₀) = 0 := heq ▸ htBar_deriv
          rw [symmPhiReducedDeriv_sqrt_sigma N q hγ hσ₀] at h1
          have h2 : 2 * (q : ℝ) < N := by exact_mod_cast hlt
          linarith
        have hanti := strictAntiOn_symmPhiReduced_Ioc hq1 hqN a hγ hσ₀ htBar_pos htBar_deriv
        have hpiv_iff : √σ₀ < r₁ ↔ symmPivotVal N a γ σ₀ < 0 := by
          have h1 : symmPhiReduced N q a γ σ₀ (√σ₀) = -symmPivotVal N a γ σ₀ :=
            symmPhiReduced_sqrt_sigma_eq_neg_pivot N q a hγ hσ₀
          refine ⟨fun hlt1 ↦ ?_, fun hpiv_neg ↦ ?_⟩
          · have hgt := hanti ⟨Real.sqrt_pos.mpr hσ₀, hsqrt_lt.le⟩ ⟨hr₁_pos, hr₁_lt.le⟩ hlt1
            linarith
          · by_contra! hle1
            rcases eq_or_lt_of_le hle1 with heq1 | hlt1
            · rw [← heq1, hr₁_red] at h1; linarith
            · have hgt := hanti ⟨hr₁_pos, hr₁_lt.le⟩ ⟨Real.sqrt_pos.mpr hσ₀, hsqrt_lt.le⟩ hlt1
              linarith
        if hpiv_neg : symmPivotVal N a γ σ₀ < 0 then
          have hr₁_gt_sqrt : √σ₀ < r₁ := hpiv_iff.mpr hpiv_neg
          have htwo : ∀ t : ℝ, (√σ₀ < t ∧ symmPhiReduced N q a γ σ₀ t = 0) ↔ t = r₁ ∨ t = r₂ :=
            fun t ↦ ⟨fun ⟨ht_gt, ht_red⟩ ↦
              (hr_uniq t ((Real.sqrt_nonneg σ₀).trans_lt ht_gt)).mp ht_red,
              fun h_or ↦ by rcases h_or with rfl | rfl <;> exact ⟨‹_›, ‹_›⟩⟩
          have hcount : symmOuterRootCount N q a γ σ₀ = 2 := by
            rw [symmOuterRootCount_def]; simp [hlt, hcrit_pos, hpiv_neg]
          (eFin2 r₁ r₂ (by linarith) htwo).trans (Equiv.cast (congrArg Fin hcount.symm))
        else
          have hr₁_not_gt : ¬ (√σ₀ < r₁) := fun h ↦ hpiv_neg (hpiv_iff.mp h)
          have hone : ∀ t : ℝ, (√σ₀ < t ∧ symmPhiReduced N q a γ σ₀ t = 0) ↔ t = r₂ :=
            fun t ↦ by
              refine ⟨fun ⟨ht_gt, ht_red⟩ ↦ ?_,
                fun heq ↦ ⟨heq ▸ hr₂_gt_sqrt, heq ▸ hr₂_red⟩⟩
              rcases (hr_uniq t ((Real.sqrt_nonneg σ₀).trans_lt ht_gt)).mp ht_red with rfl | rfl
              · exact absurd ht_gt hr₁_not_gt
              · rfl
          have hcount : symmOuterRootCount N q a γ σ₀ = 1 := by
            rw [symmOuterRootCount_def]; simp [hlt, hcrit_pos, hpiv_neg, hcrit_pos.le]
          (eFin1 r₂ hone).trans (Equiv.cast (congrArg Fin hcount.symm))
      else
        have h2q_eq : 2 * q = N := by omega
        have hsqrt_eq : √σ₀ = tBar := by
          refine (existsUnique_symmPhiReducedCritPt hq1 hqN hγ hσ₀).unique
            ⟨Real.sqrt_pos.mpr hσ₀, ?_⟩ ⟨htBar_pos, htBar_deriv⟩
          rw [symmPhiReducedDeriv_sqrt_sigma N q hγ hσ₀]
          have h1 : 2 * (q : ℝ) = N := by exact_mod_cast h2q_eq
          linarith
        have hr₁_not_gt : ¬ (√σ₀ < r₁) := by linarith
        have hone : ∀ t : ℝ, (√σ₀ < t ∧ symmPhiReduced N q a γ σ₀ t = 0) ↔ t = r₂ :=
          fun t ↦ by
            refine ⟨fun ⟨ht_gt, ht_red⟩ ↦ ?_, fun heq ↦ ⟨heq ▸ hr₂_gt_sqrt, heq ▸ hr₂_red⟩⟩
            rcases (hr_uniq t ((Real.sqrt_nonneg σ₀).trans_lt ht_gt)).mp ht_red with rfl | rfl
            · exact absurd ht_gt hr₁_not_gt
            · rfl
        have hcount : symmOuterRootCount N q a γ σ₀ = 1 := by
          rw [symmOuterRootCount_def]; simp [h2q_eq, hcrit_pos]
        (eFin1 r₂ hone).trans (Equiv.cast (congrArg Fin hcount.symm))
  eGt.trans <|
    if hle : 2 * p ≤ N then
      eLe p hp1 hpN hle
    else
      have hlt : N < 2 * p := by omega
      have hq1 : 1 ≤ N - p := by omega
      have hq2 : 2 * (N - p) < N := by omega
      let eInv :
          {t : ℝ // √σ₀ < t ∧ symmPhiReduced N p a γ σ₀ t = 0} ≃
            {u : ℝ // 0 < u ∧ u < √σ₀ ∧ symmPhiReduced N (N - p) a γ σ₀ u = 0} :=
        { toFun := fun t ↦ ⟨σ₀ / t.1, by
            have hsqrt_pos : 0 < √σ₀ := Real.sqrt_pos.mpr hσ₀
            have ht_pos : 0 < t.1 := hsqrt_pos.trans t.2.1
            refine ⟨div_pos hσ₀ ht_pos, ?_, ?_⟩
            · rw [div_lt_iff₀ ht_pos]
              calc σ₀ = √σ₀ * √σ₀ := (Real.mul_self_sqrt hσ₀.le).symm
                _ < √σ₀ * t.1 := mul_lt_mul_of_pos_left t.2.1 hsqrt_pos
            · have h1 := symmPhiReduced_div_eq (by omega : N - p ≤ N) a hγ hσ₀ ht_pos
              rw [Nat.sub_sub_self (by omega : p ≤ N)] at h1
              exact h1.trans t.2.2⟩
          invFun := fun u ↦ ⟨σ₀ / u.1, by
            have hsqrt_pos : 0 < √σ₀ := Real.sqrt_pos.mpr hσ₀
            refine ⟨?_, ?_⟩
            · rw [lt_div_iff₀ u.2.1]
              calc √σ₀ * u.1 < √σ₀ * √σ₀ := mul_lt_mul_of_pos_left u.2.2.1 hsqrt_pos
                _ = σ₀ := Real.mul_self_sqrt hσ₀.le
            · exact (symmPhiReduced_div_eq (by omega : p ≤ N) a hγ hσ₀ u.2.1).trans u.2.2.2⟩
          left_inv := fun t ↦ Subtype.ext (div_div_cancel₀ hσ₀.ne')
          right_inv := fun u ↦ Subtype.ext (div_div_cancel₀ hσ₀.ne') }
      let tBar :=
        (existsUnique_symmPhiReducedCritPt hq1 (by omega : N - p ≤ N - 1) hγ hσ₀).exists.choose
      have htBar :=
        (existsUnique_symmPhiReducedCritPt hq1 (by omega : N - p ≤ N - 1) hγ hσ₀).exists.choose_spec
      have htBar_pos : 0 < tBar := htBar.1
      have htBar_deriv : symmPhiReducedDeriv N (N - p) σ₀ γ tBar = 0 := htBar.2
      have hkBar_eq : symmPhiCritPt N (N - p) a γ σ₀ = -Real.sign a * tBar :=
        dite_eq_left ⟨hq1, by omega, ha, hγ, hσ₀⟩
      have hsqrt_le : √σ₀ ≤ tBar :=
        sqrt_le_tBar_of_two_mul_le hq1 (by omega) hq2.le hγ hσ₀ htBar_pos htBar_deriv
      have hsqrt_lt : √σ₀ < tBar := lt_of_le_of_ne hsqrt_le fun heq ↦ by
        have h1 : symmPhiReducedDeriv N (N - p) σ₀ γ (√σ₀) = 0 := heq ▸ htBar_deriv
        rw [symmPhiReducedDeriv_sqrt_sigma N (N - p) hγ hσ₀] at h1
        have h2 : 2 * ((N - p : ℕ) : ℝ) < N := by exact_mod_cast hq2
        linarith
      let eLt :
          {u : ℝ // 0 < u ∧ u < √σ₀ ∧ symmPhiReduced N (N - p) a γ σ₀ u = 0} ≃
            Fin (symmOuterRootCount N p a γ σ₀) :=
        if hboth : 0 < symmPhiCritVal N (N - p) a γ σ₀ ∧ 0 < symmPivotVal N a γ σ₀ then
          let hex := reduced_pos_roots_of_crit_pos
            hq1 (by omega) ha hγ hσ₀ htBar_pos hkBar_eq hboth.1
          let r₁ := hex.choose
          let r₂ := hex.choose_spec.choose
          have hr_spec := hex.choose_spec.choose_spec
          have hr₁_pos : 0 < r₁ := hr_spec.1
          have hr₁_lt : r₁ < tBar := hr_spec.2.1
          have hr₂_gt : tBar < r₂ := hr_spec.2.2.1
          have hr₁_red : symmPhiReduced N (N - p) a γ σ₀ r₁ = 0 := hr_spec.2.2.2.1
          have hr_uniq :
              ∀ t : ℝ, 0 < t → (symmPhiReduced N (N - p) a γ σ₀ t = 0 ↔ t = r₁ ∨ t = r₂) :=
            hr_spec.2.2.2.2.2
          have hanti :=
            strictAntiOn_symmPhiReduced_Ioc hq1 (by omega) a hγ hσ₀ htBar_pos htBar_deriv
          have h1 : symmPhiReduced N (N - p) a γ σ₀ (√σ₀) = -symmPivotVal N a γ σ₀ :=
            symmPhiReduced_sqrt_sigma_eq_neg_pivot N (N - p) a hγ hσ₀
          have hr₁_lt_sqrt : r₁ < √σ₀ := by
            by_contra! hle1
            rcases eq_or_lt_of_le hle1 with heq1 | hlt1
            · rw [heq1, hr₁_red] at h1; linarith [hboth.2]
            · have hgt := hanti ⟨Real.sqrt_pos.mpr hσ₀, hsqrt_lt.le⟩ ⟨hr₁_pos, hr₁_lt.le⟩ hlt1
              linarith [hboth.2]
          have hone :
              ∀ u : ℝ, (0 < u ∧ u < √σ₀ ∧ symmPhiReduced N (N - p) a γ σ₀ u = 0) ↔ u = r₁ :=
            fun u ↦ by
              refine ⟨fun ⟨hu_pos, hu_lt, hu_red⟩ ↦ ?_,
                fun heq ↦ ⟨heq ▸ hr₁_pos, heq ▸ hr₁_lt_sqrt, heq ▸ hr₁_red⟩⟩
              rcases (hr_uniq u hu_pos).mp hu_red with rfl | rfl
              · rfl
              · linarith
          have hcount : symmOuterRootCount N p a γ σ₀ = 1 := by
            rw [symmOuterRootCount_def]
            have h1' : ¬ (2 * p < N) := by omega
            have h2' : ¬ (2 * p = N) := by omega
            simp [h1', h2', hboth]
          (eFin1 r₁ hone).trans (Equiv.cast (congrArg Fin hcount.symm))
        else
          have hnone :
              ∀ u : ℝ, ¬ (0 < u ∧ u < √σ₀ ∧ symmPhiReduced N (N - p) a γ σ₀ u = 0) :=
            fun u ⟨hu_pos, hu_lt, hu_red⟩ ↦ by
              rcases le_or_gt (symmPhiCritVal N (N - p) a γ σ₀) 0 with hcrit_le | hcrit_pos
              · have hbar_nonneg : 0 ≤ symmPhiReduced N (N - p) a γ σ₀ tBar := by
                  rw [symmPhiCritVal_eq_neg_reduced ha hγ hσ₀ htBar_pos hkBar_eq] at hcrit_le
                  linarith
                have hne : u ≠ tBar := by linarith
                have hmin := symmPhiReduced_crit_strict_min
                  hq1 (by omega) a hγ hσ₀ htBar_pos htBar_deriv hu_pos hne
                linarith
              · have hpiv_le : symmPivotVal N a γ σ₀ ≤ 0 := by
                  by_contra! hpiv_pos
                  exact hboth ⟨hcrit_pos, hpiv_pos⟩
                have h1 : symmPhiReduced N (N - p) a γ σ₀ (√σ₀) = -symmPivotVal N a γ σ₀ :=
                  symmPhiReduced_sqrt_sigma_eq_neg_pivot N (N - p) a hγ hσ₀
                have hanti :=
                  strictAntiOn_symmPhiReduced_Ioc hq1 (by omega) a hγ hσ₀ htBar_pos htBar_deriv
                have hgt := hanti ⟨hu_pos, (hu_lt.trans hsqrt_lt).le⟩
                  ⟨Real.sqrt_pos.mpr hσ₀, hsqrt_lt.le⟩ hu_lt
                linarith
          have hcount : symmOuterRootCount N p a γ σ₀ = 0 := by
            rw [symmOuterRootCount_def]
            have h1' : ¬ (2 * p < N) := by omega
            have h2' : ¬ (2 * p = N) := by omega
            simp [h1', h2', hboth]
          (eFin0 hnone).trans (Equiv.cast (congrArg Fin hcount.symm))
      eInv.trans eLt

private noncomputable def outerTripleEquivSigmaFin (N : ℕ) {a γ σ₀ : ℝ}
    (ha : a ≠ 0) (hγ : 0 < γ) (hσ₀ : 0 < σ₀) :
    OuterSymmBranchTriple N a γ σ₀ ≃
      Σ p : Finset.Icc 1 (N - 1),
        {I : Finset (Fin N) // I.card = p.1} × Fin (symmOuterRootCount N p.1 a γ σ₀) where
  toFun x :=
    ⟨⟨x.1.1, Finset.mem_Icc.mpr ⟨x.2.1, x.2.2.1⟩⟩,
      ⟨x.1.2.1, symmOuterRootEquivFin x.2.1 x.2.2.1 ha hγ hσ₀ ⟨x.1.2.2, x.2.2.2.1, x.2.2.2.2⟩⟩⟩
  invFun y :=
    let hp := Finset.mem_Icc.mp y.1.2
    let k := (symmOuterRootEquivFin hp.1 hp.2 ha hγ hσ₀).symm y.2.2
    ⟨⟨y.1.1, ⟨y.2.1, k.1⟩⟩, hp.1, hp.2, k.2.1, k.2.2⟩
  left_inv x := by
    obtain ⟨⟨p, ⟨I, k⟩⟩, hp1, hpN, hphi, hk⟩ := x
    simp only [Equiv.symm_apply_apply]
  right_inv y := by
    rcases y with ⟨⟨p, hp⟩, ⟨I, i⟩⟩
    exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Equiv.apply_symm_apply _ i)))

/-- Explicit `Fintype` instance for non-symmetric FNE of a symmetric game with $N \ge 2$ and
$a \ne 0$. -/
@[instance_reducible]
def nonSymmFNEFintype {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) :
    Fintype {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} :=
  have hσ₀ : 0 < σ₀ := hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩
  let eSigma :
      OuterSymmBranchTriple N G.a G.γ σ₀ ≃
        Σ p : Finset.Icc 1 (N - 1),
          {I : Finset (Fin N) // I.card = p.1} × Fin (symmOuterRootCount N p.1 G.a G.γ σ₀) :=
    { toFun := fun x ↦
        ⟨⟨x.1.1, Finset.mem_Icc.mpr ⟨x.2.1, x.2.2.1⟩⟩,
          ⟨x.1.2.1,
            symmOuterRootEquivFin x.2.1 x.2.2.1 ha G.γ_pos hσ₀ ⟨x.1.2.2, x.2.2.2.1, x.2.2.2.2⟩⟩⟩
      invFun := fun y ↦
        let hp := Finset.mem_Icc.mp y.1.2
        let k := (symmOuterRootEquivFin hp.1 hp.2 ha G.γ_pos hσ₀).symm y.2.2
        ⟨⟨y.1.1, ⟨y.2.1, k.1⟩⟩, hp.1, hp.2, k.2.1, k.2.2⟩
      left_inv := fun x ↦ by
        obtain ⟨⟨p, ⟨I, k⟩⟩, hp1, hpN, hphi, hk⟩ := x
        simp only [Equiv.symm_apply_apply]
      right_inv := fun y ↦ by
        rcases y with ⟨⟨p, hp⟩, ⟨I, i⟩⟩
        exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (Equiv.apply_symm_apply _ i))) }
  Fintype.ofEquiv _ ((nonSymmFNEEquivOuterTriple hN G hσ ha).trans eSigma).symm

/-- Explicit `Fintype` instance for non-symmetric stable FNE of a symmetric game with $N \ge 2$ and
$a \ne 0$. -/
@[instance_reducible]
def nonSymmStableFNEFintype {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0) :
    Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} :=
  let _ := nonSymmFNEFintype hN G hσ ha
  let _ : DecidablePred (fun k : {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} ↦
      G.IsStableFNE k.1) := Classical.decPred _
  Fintype.ofEquiv
    {k : {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} // G.IsStableFNE k.1}
    { toFun := fun k ↦ ⟨k.1.1, k.2, k.1.2.2⟩
      invFun := fun k ↦ ⟨⟨k.1, k.2.1.1, k.2.2⟩, k.2.1⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }

/-- Exact cardinality of non-symmetric FNE for any symmetric $N$-player discounted LQ game with
$N \ge 2$ and $a \ne 0$. -/
theorem card_nonSymm_isFNE_eq {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    [Fintype {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsFNE kStar ∧ IsNonSymmProfile kStar} =
      ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ := by
  have hσ₀ : 0 < σ₀ := hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩
  have heq := Fintype.card_congr ((nonSymmFNEEquivOuterTriple hN G hσ ha).trans
    (outerTripleEquivSigmaFin N ha G.γ_pos hσ₀))
  rw [heq, Fintype.card_sigma]
  refine (Finset.sum_attach (Finset.Icc 1 (N - 1))
    (fun p ↦ Fintype.card ({I : Finset (Fin N) // I.card = p} ×
      Fin (symmOuterRootCount N p G.a G.γ σ₀)))).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin]

/-- Exact cardinality of non-symmetric stable FNE when $(1 - \gamma)^2 / (4\gamma^2) < \sigma_0$. -/
theorem card_nonSymm_isStableFNE_eq {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀)
    [Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} =
      ∑ p ∈ Finset.Icc 1 (N - 1), Nat.choose N p * symmOuterRootCount N p G.a G.γ σ₀ := by
  have hσ₀ : 0 < σ₀ := hσ ⟨0, by omega⟩ ▸ G.σ_pos ⟨0, by omega⟩
  have heq := Fintype.card_congr ((nonSymmStableFNEEquivOuterTriple hN G hσ ha hstab).trans
    (outerTripleEquivSigmaFin N ha G.γ_pos hσ₀))
  rw [heq, Fintype.card_sigma]
  refine (Finset.sum_attach (Finset.Icc 1 (N - 1))
    (fun p ↦ Fintype.card ({I : Finset (Fin N) // I.card = p} ×
      Fin (symmOuterRootCount N p G.a G.γ σ₀)))).trans ?_
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_finset_len, Fintype.card_fin]

/-- Under $(1 - \gamma)^2 / (4\gamma^2) < \sigma_0$, total stable FNE count equals
`1 + Fintype.card {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}`
(the unique symmetric stable FNE plus all non-symmetric stable FNE). -/
theorem card_isStableFNE_eq_one_add {N : ℕ} (hN : 2 ≤ N) (G : DiscountedLQGame N)
    {σ₀ : ℝ} (hσ : G.IsSymmetric σ₀) (ha : G.a ≠ 0)
    (hstab : (1 - G.γ) ^ 2 / (4 * G.γ ^ 2) < σ₀)
    [Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar}]
    [Fintype {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar}] :
    Fintype.card {kStar : Fin N → ℝ // G.IsStableFNE kStar} =
      1 + Fintype.card {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} := by
  classical
  obtain ⟨ks, hks_stab, hks_uniq⟩ := G.existsUnique_symm_isStableFNE (by omega) hσ ha hstab
  let e : {kStar : Fin N → ℝ // G.IsStableFNE kStar} ≃
      Unit ⊕ {kStar : Fin N → ℝ // G.IsStableFNE kStar ∧ IsNonSymmProfile kStar} :=
    { toFun := fun k ↦
        if h : IsNonSymmProfile k.1 then Sum.inr ⟨k.1, k.2, h⟩ else Sum.inl ()
      invFun := fun s ↦ match s with
        | Sum.inl () => ⟨fun _ ↦ ks, hks_stab⟩
        | Sum.inr k => ⟨k.1, k.2.1⟩
      left_inv := fun k ↦ by
        dsimp only
        split_ifs with h
        · rfl
        · obtain ⟨c, hc⟩ := (not_isNonSymmProfile_iff_exists_const k.1).mp h
          have hc_eq : c = ks := hks_uniq c (by simpa [← hc] using k.2)
          ext i
          rw [hc, hc_eq]
      right_inv := fun s ↦ by
        rcases s with ⟨⟩ | k
        · dsimp only
          split_ifs with h
          · exact absurd h (not_isNonSymmProfile_const N ks)
          · rfl
        · dsimp only
          split_ifs with h
          · rfl
          · exact absurd k.2.2 h }
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_unit]

end OuterRootCounting

end Papers.arxiv_2606_13087
