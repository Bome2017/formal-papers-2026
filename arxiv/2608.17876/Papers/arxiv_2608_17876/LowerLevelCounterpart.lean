module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, "Exact and Heuristic Methods
   for $\Gamma$-Robust Min-Max Problems", arXiv:2608.17876, https://arxiv.org/abs/2608.17876.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_17876.Defs
public import PaperLib.Optimization.Robust.BudgetedUncertainty.MaximizationReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Lower-Level $\Gamma$-Robust Counterpart Reformulation (Lemma 1)

Formalization of Lemma 1 of Yasmine Beck,
*Exact and Heuristic Methods for $\Gamma$-Robust Min-Max Problems* (`arXiv:2608.17876`),
establishing the polynomial-size Lee–Kwon decomposition of the $\Gamma$-robust lower-level
value function `\Phi_{\mathrm{rob}}(x)` (`GammaRobustMinMaxProblem.robustLowerVal`) into
deterministic lower-level subproblems `\Phi_\ell(x)` (`subprobValFun`) indexed by `\mathcal{L}`
(`leeKwonIndexSet`), bridged directly to `PaperLib.Optimization.BudgetedUncertainty`:

1. **Lee–Kwon index set and nonincreasing deviations**: `leeKwonIndexSet`
   (`\mathcal{L} = \{\Gamma+1, \Gamma+3, \dots, \Gamma+\gamma, n_y+1\}`), bijection with
   `Optimization.leeKwonIndices` (`leeKwonIndexSet_eq_image_leeKwonIndices`), exact cardinality
   formula `card_leeKwonIndexSet` via `Optimization.card_leeKwonIndices`, 1-based deviation lookup
   `devAt` with boundary `\Delta f_{n_y+1} = 0`, padded `Fin (nY + 1)` vector `padDev` with
   `antitone_padDev_iff`, and `IsNonincreasingDev` (equivalent to `\Delta f_i \ge \Delta f_{i+1}`
   with `\Delta f_{n_y+1} = 0` via `isNonincreasingDev_iff_succ_devAt`).
2. **Deterministic subproblem value functions (`\Phi_\ell(x)`)**: `subprobObj`,
   `GammaRobustMinMaxProblem.subprobValFun`, direct bridges
   `subprobObj_succ_eq_leeKwonMaxSubprobObj` and
   `GammaRobustMinMaxProblem.subprobValFun_succ_eq_leeKwonMaxSubprobVal` to
   `Optimization.leeKwonMaxSubprobObj` and `Optimization.leeKwonMaxSubprobVal`, coordinate
   dependence `subprobValFun_dependsOnlyOn`, and finite binary attainment
   `exists_isGreatest_subprobValFun`.
3. **Lee–Kwon / Bertsimas–Sim decomposition (`lemma_1`)**: weak duality
   `subprobObj_le_robustLowerObj` and `subprobValFun_le_robustLowerVal`, pointwise attainment
   `exists_mem_leeKwonIndexSet_robustLowerObj_le_subprobObj`, and exact decomposition
   `robustLowerVal_eq_max_subprobValFun` / `lemma_1` derived directly from
   `Optimization.sSup_sub_discreteBudgetMax_eq_sup'_leeKwonIndices` for all `\Gamma : \mathbb{N}`.

## Main declarations

- `leeKwonIndexSet`, `leeKwonIndexSet_eq_image_leeKwonIndices`,
  `mem_leeKwonIndexSet_iff_exists_odd`, `card_leeKwonIndexSet`, `devAt`, `padDev`,
  `antitone_padDev_iff`, `IsNonincreasingDev`, `isNonincreasingDev_iff_succ_devAt`.
- `subprobObj`, `subprobObj_eq_dotProduct_sub`, `subprobObj_succ_eq_leeKwonMaxSubprobObj`,
  `GammaRobustMinMaxProblem.subprobValFun`,
  `GammaRobustMinMaxProblem.subprobValFun_succ_eq_leeKwonMaxSubprobVal`,
  `GammaRobustMinMaxProblem.subprobValFun_dependsOnlyOn`,
  `GammaRobustMinMaxProblem.exists_isGreatest_subprobValFun`.
- `subprobObj_le_robustLowerObj`, `GammaRobustMinMaxProblem.subprobValFun_le_robustLowerVal`,
  `exists_mem_leeKwonIndexSet_robustLowerObj_le_subprobObj`,
  `GammaRobustMinMaxProblem.robustLowerVal_eq_max_subprobValFun`,
  `GammaRobustMinMaxProblem.lemma_1`.

## Source correspondence

Corresponds to Lemma 1 in Section 1 of
`exact-heuristic-gamma-robust-min-max.tex`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_17876

public section

open Optimization
open PaperLib
open PaperLib.Optimization
open scoped Matrix

/-! ### 1. Lee–Kwon index set and nonincreasing uncertainty deviations -/

section IndexSetAndDeviations

/-- The Lee–Kwon / Beck index set `\mathcal{L}` consisting of `nY + 1` together with all indices
`ℓ ∈ [Γ + 1, nY]` for which `ℓ - Γ` is odd. -/
def leeKwonIndexSet (nY Γ : ℕ) : Finset ℕ :=
  insert (nY + 1) ((Finset.Icc (Γ + 1) nY).filter fun ℓ ↦ Odd (ℓ - Γ))

lemma leeKwonIndexSet_def (nY Γ : ℕ) :
    leeKwonIndexSet nY Γ =
      insert (nY + 1) ((Finset.Icc (Γ + 1) nY).filter fun ℓ ↦ Odd (ℓ - Γ)) := by rfl

@[simp, grind =]
lemma mem_leeKwonIndexSet_iff {nY Γ ℓ : ℕ} :
    ℓ ∈ leeKwonIndexSet nY Γ ↔ ℓ = nY + 1 ∨ (Γ + 1 ≤ ℓ ∧ ℓ ≤ nY ∧ Odd (ℓ - Γ)) := by
  simp only [leeKwonIndexSet_def, Finset.mem_insert, Finset.mem_filter, Finset.mem_Icc]
  tauto

lemma nY_add_one_mem_leeKwonIndexSet (nY Γ : ℕ) : nY + 1 ∈ leeKwonIndexSet nY Γ :=
  mem_leeKwonIndexSet_iff.mpr (Or.inl rfl)

lemma leeKwonIndexSet_nonempty (nY Γ : ℕ) : (leeKwonIndexSet nY Γ).Nonempty :=
  ⟨nY + 1, nY_add_one_mem_leeKwonIndexSet nY Γ⟩

/-- Under `Γ ≤ nY`, `ℓ ∈ leeKwonIndexSet nY Γ` matches the source description
`ℓ = nY + 1` or `ℓ = Γ + γ` for an odd integer `γ` with `Γ + γ < nY + 1`. -/
theorem mem_leeKwonIndexSet_iff_exists_odd {nY Γ ℓ : ℕ} :
    ℓ ∈ leeKwonIndexSet nY Γ ↔
      ℓ = nY + 1 ∨ ∃ γ : ℕ, Odd γ ∧ Γ + γ < nY + 1 ∧ ℓ = Γ + γ := by
  rw [mem_leeKwonIndexSet_iff]
  constructor
  · rintro (rfl | ⟨hlo, hhi, hodd⟩)
    · exact Or.inl rfl
    · refine Or.inr ⟨ℓ - Γ, hodd, by omega, by omega⟩
  · rintro (rfl | ⟨γ, hodd, hlt, rfl⟩)
    · exact Or.inl rfl
    · obtain ⟨k, rfl⟩ := hodd
      refine Or.inr ⟨by omega, by omega, ?_⟩
      simp

lemma ge_add_one_of_mem_leeKwonIndexSet {nY Γ ℓ : ℕ} (hΓ : Γ ≤ nY)
    (hℓ : ℓ ∈ leeKwonIndexSet nY Γ) : Γ + 1 ≤ ℓ := by
  rcases mem_leeKwonIndexSet_iff.mp hℓ with rfl | ⟨hlo, _, _⟩
  · omega
  · exact hlo

lemma one_le_of_mem_leeKwonIndexSet_uncond {nY Γ ℓ : ℕ} (hℓ : ℓ ∈ leeKwonIndexSet nY Γ) :
    1 ≤ ℓ := by
  rcases mem_leeKwonIndexSet_iff.mp hℓ with rfl | ⟨hlo, _, _⟩ <;> omega

lemma one_le_of_mem_leeKwonIndexSet {nY Γ ℓ : ℕ} (_hΓ : Γ ≤ nY)
    (hℓ : ℓ ∈ leeKwonIndexSet nY Γ) : 1 ≤ ℓ :=
  one_le_of_mem_leeKwonIndexSet_uncond hℓ

lemma le_nY_add_one_of_mem_leeKwonIndexSet {nY Γ ℓ : ℕ} (hℓ : ℓ ∈ leeKwonIndexSet nY Γ) :
    ℓ ≤ nY + 1 := by
  rcases mem_leeKwonIndexSet_iff.mp hℓ with rfl | ⟨_, hhi, _⟩
  · exact le_rfl
  · exact Nat.le_succ_of_le hhi

/-- Direct bijection between the 1-based paper index set `leeKwonIndexSet nY Γ` and the 0-based
threshold index set `Optimization.leeKwonIndices nY Γ` via `k ↦ k.val + 1`. -/
theorem leeKwonIndexSet_eq_image_leeKwonIndices (nY Γ : ℕ) :
    leeKwonIndexSet nY Γ =
      (Optimization.leeKwonIndices nY Γ).image fun k : Fin (nY + 1) ↦ k.val + 1 := by
  ext ℓ
  rw [mem_leeKwonIndexSet_iff, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨hlo, hhi, hodd⟩)
    · exact ⟨⟨nY, Nat.lt_succ_self nY⟩, last_mem_leeKwonIndices nY Γ, rfl⟩
    · refine ⟨⟨ℓ - 1, by omega⟩, mem_leeKwonIndices_iff.mpr (Or.inr ?_), by dsimp; omega⟩
      obtain ⟨r, hr⟩ := hodd
      dsimp only
      exact ⟨by omega, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    rcases mem_leeKwonIndices_iff.mp hk with hlast | ⟨hlo, hhi, hev⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega, ⟨(k.val - Γ) / 2, by omega⟩⟩

/-- Exact cardinality of the Lee–Kwon index set: for `Γ ≤ nY`,
`(leeKwonIndexSet nY Γ).card = (nY - Γ + 1) / 2 + 1`. -/
theorem card_leeKwonIndexSet {nY Γ : ℕ} (hΓ : Γ ≤ nY) :
    (leeKwonIndexSet nY Γ).card = (nY - Γ + 1) / 2 + 1 := by
  rw [leeKwonIndexSet_eq_image_leeKwonIndices, Finset.card_image_of_injective _
    (fun k₁ k₂ h ↦ Fin.ext (by simpa using h)), Optimization.card_leeKwonIndices hΓ]

/-- Linear upper bound on the number of deterministic subproblems in `leeKwonIndexSet nY Γ`. -/
theorem card_leeKwonIndexSet_le {nY Γ : ℕ} (hΓ : Γ ≤ nY) :
    (leeKwonIndexSet nY Γ).card ≤ nY + 1 := by
  rw [card_leeKwonIndexSet hΓ]
  omega

/-- 1-based lookup of deviation coefficients `\Delta f_\ell` with sentinel
`\Delta f_{n_y + 1} = 0` (and `0` out of range). -/
def devAt {nY : ℕ} (Δf : Fin nY → ℝ) (ℓ : ℕ) : ℝ :=
  if ℓ = 0 then 0 else if h : ℓ - 1 < nY then Δf ⟨ℓ - 1, h⟩ else 0

lemma devAt_def {nY : ℕ} (Δf : Fin nY → ℝ) (ℓ : ℕ) :
    devAt Δf ℓ =
      if ℓ = 0 then 0 else if h : ℓ - 1 < nY then Δf ⟨ℓ - 1, h⟩ else 0 := by rfl

@[simp]
lemma devAt_zero {nY : ℕ} (Δf : Fin nY → ℝ) : devAt Δf 0 = 0 := by
  simp [devAt]

@[simp]
lemma devAt_add_one_fin {nY : ℕ} (Δf : Fin nY → ℝ) (i : Fin nY) :
    devAt Δf (i.1 + 1) = Δf i := by
  simp [devAt, i.isLt]

@[simp]
lemma devAt_of_le {nY : ℕ} (Δf : Fin nY → ℝ) {ℓ : ℕ} (hℓ : nY + 1 ≤ ℓ) :
    devAt Δf ℓ = 0 := by
  have h0 : ℓ ≠ 0 := by omega
  have hnot : ¬ (ℓ - 1 < nY) := by omega
  simp [devAt, h0, hnot]

lemma devAt_nY_add_one {nY : ℕ} (Δf : Fin nY → ℝ) : devAt Δf (nY + 1) = 0 :=
  devAt_of_le Δf le_rfl

/-- Hypothesis that the uncertainty deviations `Δf` are ordered nonincreasingly and
nonnegatively (`Δf₁ ≥ Δf₂ ≥ ... ≥ Δf_{n_y} ≥ 0`). -/
def IsNonincreasingDev {nY : ℕ} (Δf : Fin nY → ℝ) : Prop :=
  Antitone Δf ∧ ∀ i : Fin nY, 0 ≤ Δf i

lemma isNonincreasingDev_def {nY : ℕ} (Δf : Fin nY → ℝ) :
    IsNonincreasingDev Δf = (Antitone Δf ∧ ∀ i : Fin nY, 0 ≤ Δf i) := by rfl

@[simp, grind =]
lemma isNonincreasingDev_iff {nY : ℕ} {Δf : Fin nY → ℝ} :
    IsNonincreasingDev Δf ↔ Antitone Δf ∧ ∀ i : Fin nY, 0 ≤ Δf i := by rfl

/-- Exact equivalence between `IsNonincreasingDev Δf` and the paper's 1-based condition
`Δf_i ≥ Δf_{i+1}` for all `i ∈ [n_y]` with `Δf_{n_y + 1} := 0`. -/
theorem isNonincreasingDev_iff_succ_devAt {nY : ℕ} {Δf : Fin nY → ℝ} :
    IsNonincreasingDev Δf ↔ ∀ i : Fin nY, devAt Δf (i.1 + 2) ≤ devAt Δf (i.1 + 1) := by
  rw [isNonincreasingDev_iff]
  constructor
  · rintro ⟨hant, hnn⟩ i
    rw [devAt_add_one_fin]
    by_cases h : i.1 + 1 < nY
    · have hEq : devAt Δf (i.1 + 2) = Δf ⟨i.1 + 1, h⟩ := by
        simpa [Nat.add_assoc] using devAt_add_one_fin Δf ⟨i.1 + 1, h⟩
      rw [hEq]
      exact hant (Fin.mk_le_mk.mpr (Nat.le_succ i.1))
    · have hle : nY + 1 ≤ i.1 + 2 := by omega
      rw [devAt_of_le Δf hle]
      exact hnn i
  · intro hsucc
    have hstep : ∀ (k : ℕ) (hk : k < nY), ∀ (d : ℕ) (hd : k + d < nY),
        Δf ⟨k + d, hd⟩ ≤ Δf ⟨k, hk⟩ := by
      intro k hk d
      induction d with
      | zero => intro _; exact le_rfl
      | succ d ih =>
        intro hd
        have hprev : k + d < nY := by omega
        have hstep1 := hsucc ⟨k + d, hprev⟩
        rw [devAt_add_one_fin] at hstep1
        have hEq : devAt Δf ((k + d) + 2) = Δf ⟨k + (d + 1), hd⟩ := by
          simpa [Nat.add_assoc] using devAt_add_one_fin Δf ⟨k + (d + 1), hd⟩
        rw [hEq] at hstep1
        exact hstep1.trans (ih hprev)
    have hlast : ∀ k : ℕ, (hk : k < nY) → 0 ≤ Δf ⟨k, hk⟩ := by
      intro k hk
      cases nY with
      | zero => exact False.elim (Nat.not_lt_zero k hk)
      | succ m =>
        have hm : m < m + 1 := Nat.lt_succ_self m
        have hbot := hsucc ⟨m, hm⟩
        rw [devAt_add_one_fin Δf ⟨m, hm⟩, devAt_of_le Δf (show m + 1 + 1 ≤ m + 2 by omega)] at hbot
        have hle : m = k + (m - k) := by omega
        have hk_le := hstep k hk (m - k) (by omega)
        have hEq : (⟨k + (m - k), by omega⟩ : Fin (m + 1)) = ⟨m, hm⟩ := Fin.ext hle.symm
        rw [hEq] at hk_le
        exact hbot.trans hk_le
    refine ⟨fun i j hij ↦ ?_, fun i ↦ hlast i.1 i.2⟩
    have hle : j.1 = i.1 + (j.1 - i.1) := by omega
    have h := hstep i.1 i.2 (j.1 - i.1) (by omega)
    have hEq : (⟨i.1 + (j.1 - i.1), by omega⟩ : Fin nY) = j := Fin.ext hle.symm
    simpa [hEq] using h

lemma IsNonincreasingDev.devAt_nonneg {nY : ℕ} {Δf : Fin nY → ℝ}
    (hord : IsNonincreasingDev Δf) (ℓ : ℕ) : 0 ≤ devAt Δf ℓ := by
  have hnn := (isNonincreasingDev_iff.mp hord).2
  by_cases h₀ : ℓ = 0
  · simp [h₀]
  · by_cases h : ℓ - 1 < nY
    · simp only [devAt, h₀, ↓reduceDIte, h]
      exact hnn ⟨ℓ - 1, h⟩
    · simp [devAt, h₀, h]

lemma IsNonincreasingDev.devAt_le_of_lt {nY : ℕ} {Δf : Fin nY → ℝ}
    (hord : IsNonincreasingDev Δf) {i : Fin nY} {ℓ : ℕ} (hi : i.1 < ℓ) :
    devAt Δf ℓ ≤ Δf i := by
  obtain ⟨hant, hnn⟩ := isNonincreasingDev_iff.mp hord
  by_cases h₀ : ℓ = 0
  · omega
  · by_cases h : ℓ - 1 < nY
    · simp only [devAt, h₀, ↓reduceDIte, h]
      exact hant (Fin.mk_le_mk.mpr (by omega))
    · simp only [devAt, h₀, ↓reduceDIte, h]
      exact hnn i

lemma IsNonincreasingDev.le_devAt_of_ge {nY : ℕ} {Δf : Fin nY → ℝ}
    (hord : IsNonincreasingDev Δf) {i : Fin nY} {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hi : ℓ ≤ i.1 + 1) :
    Δf i ≤ devAt Δf ℓ := by
  have hant := (isNonincreasingDev_iff.mp hord).1
  have h₀ : ℓ ≠ 0 := by omega
  have h : ℓ - 1 < nY := by omega
  simp only [devAt, h₀, ↓reduceDIte, h]
  exact hant (Fin.mk_le_mk.mpr (by omega))

/-- Zero-padded deviation vector `Fin (nY + 1) → ℝ` appending the sentinel `0` at index `nY` to
bridge `Δf : Fin nY →
  ℝ` to `Optimization.leeKwonMaxSubprobObj` / `Optimization.leeKwonSubproblem`. -/
def padDev {nY : ℕ} (Δf : Fin nY → ℝ) : Fin (nY + 1) → ℝ :=
  fun k ↦ if h : k.val < nY then Δf ⟨k.val, h⟩ else 0

lemma padDev_def {nY : ℕ} (Δf : Fin nY → ℝ) :
    padDev Δf = fun k ↦ if h : k.val < nY then Δf ⟨k.val, h⟩ else 0 := by rfl

lemma padDev_apply {nY : ℕ} (Δf : Fin nY → ℝ) (k : Fin (nY + 1)) :
    padDev Δf k = if h : k.val < nY then Δf ⟨k.val, h⟩ else 0 := by rfl

@[simp]
lemma padDev_castSucc {nY : ℕ} (Δf : Fin nY → ℝ) (i : Fin nY) :
    padDev Δf i.castSucc = Δf i := by
  simp [padDev_apply, i.isLt]

@[simp]
lemma padDev_last {nY : ℕ} (Δf : Fin nY → ℝ) :
    padDev Δf ⟨nY, Nat.lt_succ_self nY⟩ = 0 := by
  simp [padDev_apply]

lemma padDev_eq_devAt_succ {nY : ℕ} (Δf : Fin nY → ℝ) (k : Fin (nY + 1)) :
    padDev Δf k = devAt Δf (k.val + 1) := by
  by_cases h : k.val < nY
  · simp [padDev_apply, devAt_def, h]
  · simp [padDev_apply, devAt_def, h]

/-- `padDev Δf` is antitone on `Fin (nY + 1)` if and only if `Δf` satisfies
`IsNonincreasingDev Δf`. -/
theorem antitone_padDev_iff {nY : ℕ} {Δf : Fin nY → ℝ} :
    Antitone (padDev Δf) ↔ IsNonincreasingDev Δf := by
  rw [isNonincreasingDev_iff]
  constructor
  · intro hant
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · have hle : i.castSucc ≤ j.castSucc :=
        Fin.le_def.mpr (by simpa [Fin.val_castSucc] using hij)
      simpa only [padDev_castSucc] using hant hle
    · have hle : i.castSucc ≤ ⟨nY, Nat.lt_succ_self nY⟩ :=
        Fin.le_def.mpr (by simp [Fin.val_castSucc])
      simpa only [padDev_castSucc, padDev_last] using hant hle
  · rintro ⟨hant, hnn⟩ k₁ k₂ hle
    by_cases h₁ : k₁.val < nY <;> by_cases h₂ : k₂.val < nY
    · simp only [padDev_apply, h₁, ↓reduceDIte, h₂]
      exact hant (Fin.mk_le_mk.mpr hle)
    · simp only [padDev_apply, h₁, ↓reduceDIte, h₂]
      exact hnn ⟨k₁.val, h₁⟩
    · exfalso
      have hk : k₁.val ≤ k₂.val := hle
      omega
    · simp [padDev_apply, h₁, h₂]

end IndexSetAndDeviations

/-! ### 2. Deterministic subproblem objective and optimal-value functions -/

section SubproblemObjective

/-- Objective of the deterministic `ℓ`-th lower-level subproblem at `y : Fin nY → ℝ`:
`-Γ * Δf_ℓ + ∑_{i < ℓ} (f_i - Δf_i + Δf_ℓ) y_i + ∑_{i ≥ ℓ} f_i y_i`. -/
def subprobObj {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ ℓ : ℕ) (y : Fin nY → ℝ) : ℝ :=
  -(Γ : ℝ) * devAt Δf ℓ +
    ((∑ i ∈ Finset.univ.filter fun i : Fin nY ↦ i.1 < ℓ, (f i - Δf i + devAt Δf ℓ) * y i) +
      ∑ i ∈ Finset.univ.filter fun i : Fin nY ↦ ℓ ≤ i.1, f i * y i)

lemma subprobObj_def {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ ℓ : ℕ) (y : Fin nY → ℝ) :
    subprobObj f Δf Γ ℓ y =
      -(Γ : ℝ) * devAt Δf ℓ +
        ((∑ i ∈ Finset.univ.filter fun i : Fin nY ↦ i.1 < ℓ, (f i - Δf i + devAt Δf ℓ) * y i) +
          ∑ i ∈ Finset.univ.filter fun i : Fin nY ↦ ℓ ≤ i.1, f i * y i) := by rfl

/-- Reformulation of `subprobObj` as `f ⬝ᵥ y` minus the Bertsimas–Sim dual penalty
`Γ * Δf_ℓ + ∑_{i < ℓ} (Δf_i - Δf_ℓ) y_i`. -/
theorem subprobObj_eq_dotProduct_sub {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ ℓ : ℕ) (y : Fin nY → ℝ) :
    subprobObj f Δf Γ ℓ y =
      f ⬝ᵥ y -
        ((Γ : ℝ) * devAt Δf ℓ +
          ∑ i ∈ Finset.univ.filter fun i : Fin nY ↦ i.1 < ℓ, (Δf i - devAt Δf ℓ) * y i) := by
  let S₁ : Finset (Fin nY) := Finset.univ.filter fun i : Fin nY ↦ i.1 < ℓ
  let S₂ : Finset (Fin nY) := Finset.univ.filter fun i : Fin nY ↦ ℓ ≤ i.1
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    have h1 := (Finset.mem_filter.mp hi₁).2
    have h2 := (Finset.mem_filter.mp hi₂).2
    omega
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext i
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  have hsplit : f ⬝ᵥ y = (∑ i ∈ S₁, f i * y i) + ∑ i ∈ S₂, f i * y i := by
    rw [← Finset.sum_union hdisj, hunion]
    rfl
  have hS₁ : ∑ i ∈ S₁, (f i - Δf i + devAt Δf ℓ) * y i =
      (∑ i ∈ S₁, f i * y i) - ∑ i ∈ S₁, (Δf i - devAt Δf ℓ) * y i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [subprobObj_def]
  change -(Γ : ℝ) * devAt Δf ℓ +
      ((∑ i ∈ S₁, (f i - Δf i + devAt Δf ℓ) * y i) + ∑ i ∈ S₂, f i * y i) =
    f ⬝ᵥ y - ((Γ : ℝ) * devAt Δf ℓ + ∑ i ∈ S₁, (Δf i - devAt Δf ℓ) * y i)
  rw [hS₁, hsplit]
  ring

/-- Explicit closed form of `subprobObj` at index `nY + 1`. -/
@[simp]
theorem subprobObj_nY_add_one {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ : ℕ) (y : Fin nY → ℝ) :
    subprobObj f Δf Γ (nY + 1) y = f ⬝ᵥ y - ∑ i : Fin nY, Δf i * y i := by
  rw [subprobObj_eq_dotProduct_sub, devAt_nY_add_one, mul_zero, zero_add]
  have hfilt : (Finset.univ.filter fun i : Fin nY ↦ i.1 < nY + 1) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  rw [hfilt]
  simp only [sub_zero]

private lemma subprobObj_of_nY_add_one_le {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ : ℕ)
    {ℓ : ℕ} (hℓ : nY + 1 ≤ ℓ) (y : Fin nY → ℝ) :
    subprobObj f Δf Γ ℓ y = subprobObj f Δf Γ (nY + 1) y := by
  rw [subprobObj_eq_dotProduct_sub, subprobObj_nY_add_one, devAt_of_le Δf hℓ, mul_zero, zero_add]
  have hfilt : (Finset.univ.filter fun i : Fin nY ↦ i.1 < ℓ) = Finset.univ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact lt_of_lt_of_le i.isLt (Nat.le_trans (Nat.le_succ nY) hℓ)
  rw [hfilt]
  simp only [sub_zero]

/-- Exact identification of `subprobObj f Δf Γ (k.val + 1) y` with
`Optimization.leeKwonMaxSubprobObj nY (fun y' ↦ f ⬝ᵥ y') (padDev Δf) (fun y' ↦ y') Γ k y`. -/
theorem subprobObj_succ_eq_leeKwonMaxSubprobObj {nY : ℕ} (f Δf : Fin nY → ℝ) (Γ : ℕ)
    (k : Fin (nY + 1)) (y : Fin nY → ℝ) :
    subprobObj f Δf Γ (k.val + 1) y =
      leeKwonMaxSubprobObj nY (fun y' ↦ f ⬝ᵥ y') (padDev Δf) (fun y' ↦ y') Γ k y := by
  rw [subprobObj_eq_dotProduct_sub, leeKwonMaxSubprobObj_eq_sub, padDev_eq_devAt_succ Δf k]
  have hsum :
      (∑ i ∈ Finset.univ.filter fun i : Fin nY ↦ i.1 < k.val + 1,
        (Δf i - devAt Δf (k.val + 1)) * y i) =
      ∑ i : Fin nY,
        (if i.val < k.val then padDev Δf i.castSucc - devAt Δf (k.val + 1) else 0) * y i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hik : i.val < k.val
    · have hlt : i.val < k.val + 1 := Nat.lt_succ_of_lt hik
      simp [hik, hlt, padDev_castSucc]
    · by_cases heq : i.val = k.val
      · have hk_lt : k.val < nY := heq ▸ i.isLt
        have hlt : i.val < k.val + 1 := by omega
        have hi_eq : i = ⟨k.val, hk_lt⟩ := Fin.ext heq
        have hdev : devAt Δf (k.val + 1) = Δf i := by
          simpa [hi_eq] using devAt_add_one_fin Δf ⟨k.val, hk_lt⟩
        simp [hik, hlt, hdev]
      · have hnlt : ¬ i.val < k.val + 1 := by omega
        simp [hik, hnlt]
  rw [hsum]

end SubproblemObjective

namespace GammaRobustMinMaxProblem

section SubproblemVal

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

private lemma finite_lower_of_binary (hbin : P.HasBinaryLowerDomain)
    (x : (Fin nC ⊕ Fin nD) → ℝ) : (P.Y x).Finite := by
  have hsub : P.Y x ⊆ {y : Fin nY → ℝ | ∀ i : Fin nY, y i ∈ ({0, 1} : Set ℝ)} := by
    intro y hy i
    exact (isBinary_iff (y i)).mp ((hasBinaryLowerDomain_iff P).mp hbin x y hy i)
  exact (Set.Finite.pi' fun _ ↦ (Set.finite_singleton (1 : ℝ)).insert 0).subset hsub

/-- Deterministic `ℓ`-th lower-level subproblem optimal-value function `\Phi_\ell(x)`. -/
noncomputable def subprobValFun (Γ ℓ : ℕ) (x : (Fin nC ⊕ Fin nD) → ℝ) : ℝ :=
  sSup (subprobObj P.f P.Δf Γ ℓ '' P.Y x)

lemma subprobValFun_def (Γ ℓ : ℕ) (x : (Fin nC ⊕ Fin nD) → ℝ) :
    P.subprobValFun Γ ℓ x = sSup (subprobObj P.f P.Δf Γ ℓ '' P.Y x) := by rfl

/-- Exact identification of `P.subprobValFun Γ (k.val + 1) x` with
`Optimization.leeKwonMaxSubprobVal`. -/
theorem subprobValFun_succ_eq_leeKwonMaxSubprobVal (Γ : ℕ) (k : Fin (nY + 1))
    (x : (Fin nC ⊕ Fin nD) → ℝ) :
    P.subprobValFun Γ (k.val + 1) x =
      leeKwonMaxSubprobVal nY (P.Y x) (fun y ↦ P.f ⬝ᵥ y) (padDev P.Δf) (fun y ↦ y) Γ k := by
  have hfun : subprobObj P.f P.Δf Γ (k.val + 1) =
      leeKwonMaxSubprobObj nY (fun y ↦ P.f ⬝ᵥ y) (padDev P.Δf) (fun y ↦ y) Γ k :=
    funext fun y ↦ subprobObj_succ_eq_leeKwonMaxSubprobObj P.f P.Δf Γ k y
  rw [subprobValFun_def, leeKwonMaxSubprobVal_def, hfun]

/-- If `DependsOnlyOn P.Y I`, then every deterministic subproblem value function
`P.subprobValFun Γ ℓ` depends only on `I`. -/
theorem subprobValFun_dependsOnlyOn (Γ ℓ : ℕ) {I : Set (Fin nC ⊕ Fin nD)}
    (hdep : DependsOnlyOn P.Y I) : DependsOnlyOn (P.subprobValFun Γ ℓ) I := by
  rw [dependsOnlyOn_iff]
  intro x x' hagree
  rw [subprobValFun_def, subprobValFun_def, hdep.eq_of_agree_on hagree]

/-- Under `HasBinaryLowerDomain` and `(P.Y x).Nonempty`, `P.subprobValFun Γ ℓ x` is attained by
some `y ∈ P.Y x` and is the greatest subproblem value on `P.Y x`. -/
theorem exists_isGreatest_subprobValFun (hbin : P.HasBinaryLowerDomain) {Γ ℓ : ℕ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : (P.Y x).Nonempty) :
    ∃ y ∈ P.Y x, subprobObj P.f P.Δf Γ ℓ y = P.subprobValFun Γ ℓ x ∧
      IsGreatest (subprobObj P.f P.Δf Γ ℓ '' P.Y x) (P.subprobValFun Γ ℓ x) := by
  have himg_fin : (subprobObj P.f P.Δf Γ ℓ '' P.Y x).Finite :=
    (P.finite_lower_of_binary hbin x).image _
  have himg_ne : (subprobObj P.f P.Δf Γ ℓ '' P.Y x).Nonempty := hx.image _
  obtain ⟨r, hr_mem, hr_max⟩ :=
    himg_fin.toFinset.exists_max_image id (himg_fin.toFinset_nonempty.mpr himg_ne)
  have hr_in : r ∈ subprobObj P.f P.Δf Γ ℓ '' P.Y x := himg_fin.mem_toFinset.mp hr_mem
  have hgreat : IsGreatest (subprobObj P.f P.Δf Γ ℓ '' P.Y x) r :=
    ⟨hr_in, fun z hz ↦ hr_max z (himg_fin.mem_toFinset.mpr hz)⟩
  have hsup : P.subprobValFun Γ ℓ x = r := by
    rw [subprobValFun_def]
    exact hgreat.csSup_eq
  obtain ⟨y, hy, hyr⟩ := hr_in
  exact ⟨y, hy, hyr.trans hsup.symm, hsup ▸ hgreat⟩

/-- Whenever `P.HasBinaryLowerDomain`, every `y ∈ P.Y x` satisfies
`subprobObj P.f P.Δf Γ ℓ y ≤ P.subprobValFun Γ ℓ x`. -/
theorem subprobObj_le_subprobValFun (hbin : P.HasBinaryLowerDomain) {Γ ℓ : ℕ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} {y : Fin nY → ℝ} (hy : y ∈ P.Y x) :
    subprobObj P.f P.Δf Γ ℓ y ≤ P.subprobValFun Γ ℓ x := by
  obtain ⟨_, _, _, hgreat⟩ := P.exists_isGreatest_subprobValFun hbin (Γ := Γ) (ℓ := ℓ) ⟨y, hy⟩
  exact hgreat.2 ⟨y, hy, rfl⟩

/-- If `(P.Y x).Nonempty` and every `y ∈ P.Y x` satisfies `subprobObj P.f P.Δf Γ ℓ y ≤ r`, then
`P.subprobValFun Γ ℓ x ≤ r`. -/
theorem subprobValFun_le_of_forall {Γ ℓ : ℕ} {x : (Fin nC ⊕ Fin nD) → ℝ} {r : ℝ}
    (hne : (P.Y x).Nonempty) (hle : ∀ y ∈ P.Y x, subprobObj P.f P.Δf Γ ℓ y ≤ r) :
    P.subprobValFun Γ ℓ x ≤ r := by
  rw [subprobValFun_def]
  exact csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hle y hy)

end SubproblemVal

end GammaRobustMinMaxProblem

/-! ### 3. Weak duality and exact Lee–Kwon / Beck lower-level decomposition (Lemma 1) -/

section Lemma1Proof

/-- Pointwise weak duality for each deterministic subproblem objective via
`Optimization.leeKwonMaxSubprobObj_le_sub_discreteBudgetMax`. -/
theorem subprobObj_le_robustLowerObj {nY : ℕ} {f Δf : Fin nY → ℝ} (hord : IsNonincreasingDev Δf)
    (Γ : ℕ) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {y : Fin nY → ℝ} (hy : IsBinaryVec y) :
    subprobObj f Δf Γ ℓ y ≤ robustLowerObj f Δf Γ y := by
  have hpt : ∀ k : Fin (nY + 1), subprobObj f Δf Γ (k.val + 1) y ≤ robustLowerObj f Δf Γ y := by
    intro k
    rw [subprobObj_succ_eq_leeKwonMaxSubprobObj, robustLowerObj_apply]
    simpa only [padDev_castSucc] using
      leeKwonMaxSubprobObj_le_sub_discreteBudgetMax (fun y' : Fin nY → ℝ ↦ f ⬝ᵥ y')
        (antitone_padDev_iff.mpr hord) (padDev_last Δf) (l := fun y' ↦ y') hy Γ k
  by_cases hle : ℓ ≤ nY + 1
  · let k : Fin (nY + 1) := ⟨ℓ - 1, by omega⟩
    have hk_eq : k.val + 1 = ℓ := by dsimp [k]; omega
    exact hk_eq ▸ hpt k
  · rw [subprobObj_of_nY_add_one_le f Δf Γ (by omega) y]
    exact hpt ⟨nY, Nat.lt_succ_self nY⟩

namespace GammaRobustMinMaxProblem

/-- Weak duality at the optimal-value level: for any `1 ≤ ℓ`, `P.subprobValFun Γ ℓ x` is a lower
bound on `P.robustLowerVal Γ x`, derived from `Optimization.leeKwonMaxSubprobVal_le_sSup`. -/
theorem subprobValFun_le_robustLowerVal {nC nD nY m : ℕ}
    (P : GammaRobustMinMaxProblem nC nD nY m) (hbin : P.HasBinaryLowerDomain)
    (hord : IsNonincreasingDev P.Δf) {Γ ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : (P.Y x).Nonempty) :
    P.subprobValFun Γ ℓ x ≤ P.robustLowerVal Γ x := by
  have hbdd : BddAbove ((fun y ↦ P.f ⬝ᵥ y -
      discreteBudgetMax Γ (fun i ↦ padDev P.Δf i.castSucc * y i)) '' P.Y x) :=
    ((P.finite_lower_of_binary hbin x).image _).bddAbove
  have hval_le : ∀ k : Fin (nY + 1), P.subprobValFun Γ (k.val + 1) x ≤ P.robustLowerVal Γ x := by
    intro k
    rw [P.subprobValFun_succ_eq_leeKwonMaxSubprobVal, P.robustLowerVal_def]
    simpa only [robustLowerObj_apply, padDev_castSucc] using
      leeKwonMaxSubprobVal_le_sSup hx (fun y ↦ P.f ⬝ᵥ y) (antitone_padDev_iff.mpr hord)
        (padDev_last P.Δf) (l := fun y ↦ y)
        (fun y hy ↦ (hasBinaryLowerDomain_iff P).mp hbin x y hy) Γ k hbdd
  by_cases hle : ℓ ≤ nY + 1
  · let k : Fin (nY + 1) := ⟨ℓ - 1, by omega⟩
    have hk_eq : k.val + 1 = ℓ := by dsimp [k]; omega
    exact hk_eq ▸ hval_le k
  · have hfun : subprobObj P.f P.Δf Γ ℓ = subprobObj P.f P.Δf Γ (nY + 1) :=
      funext fun y ↦ subprobObj_of_nY_add_one_le P.f P.Δf Γ (by omega) y
    rw [P.subprobValFun_def, hfun, ← P.subprobValFun_def]
    exact hval_le ⟨nY, Nat.lt_succ_self nY⟩

end GammaRobustMinMaxProblem

/-- Pointwise attainment of the Lee–Kwon / Bertsimas–Sim decomposition on a fixed binary vector
`y`, derived directly from `Optimization.exists_mem_leeKwonIndices_le_leeKwonMaxSubprobObj`. -/
theorem exists_mem_leeKwonIndexSet_robustLowerObj_le_subprobObj {nY : ℕ}
    {f Δf : Fin nY → ℝ} (hord : IsNonincreasingDev Δf) {Γ : ℕ}
    {y : Fin nY → ℝ} (hy : IsBinaryVec y) :
    ∃ ℓ ∈ leeKwonIndexSet nY Γ, robustLowerObj f Δf Γ y ≤ subprobObj f Δf Γ ℓ y := by
  obtain ⟨k, hk_mem, hk_le⟩ :=
    exists_mem_leeKwonIndices_le_leeKwonMaxSubprobObj (fun y' : Fin nY → ℝ ↦ f ⬝ᵥ y')
      (antitone_padDev_iff.mpr hord) (padDev_last Δf) (l := fun y' ↦ y') hy Γ
  refine ⟨k.val + 1, ?_, ?_⟩
  · rw [leeKwonIndexSet_eq_image_leeKwonIndices]
    exact Finset.mem_image_of_mem _ hk_mem
  · rw [subprobObj_succ_eq_leeKwonMaxSubprobObj]
    simpa only [robustLowerObj_apply, padDev_castSucc] using hk_le

end Lemma1Proof

namespace GammaRobustMinMaxProblem

section Lemma1Main

variable {nC nD nY m : ℕ} (P : GammaRobustMinMaxProblem nC nD nY m)

/-- **Lee–Kwon / Beck lower-level decomposition (general `(P.Y x).Nonempty` form)**:
for any `x` with `(P.Y x).Nonempty`, binary lower-level variables, nonincreasing nonnegative
deviations `P.Δf`, and `Γ : ℕ`, `P.robustLowerVal Γ x` equals the maximum of
`P.subprobValFun Γ ℓ x` over `ℓ ∈ leeKwonIndexSet nY Γ`, derived directly from
`Optimization.sSup_sub_discreteBudgetMax_eq_sup'_leeKwonIndices`. -/
theorem robustLowerVal_eq_max_subprobValFun (hbin : P.HasBinaryLowerDomain)
    (hord : IsNonincreasingDev P.Δf) {Γ : ℕ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : (P.Y x).Nonempty) :
    P.robustLowerVal Γ x =
      (leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ)
        fun ℓ ↦ P.subprobValFun Γ ℓ x := by
  have hbdd : ∀ k ∈ leeKwonIndices nY Γ,
      BddAbove (leeKwonMaxSubprobObj nY (fun y ↦ P.f ⬝ᵥ y) (padDev P.Δf) (fun y ↦ y) Γ k ''
        P.Y x) :=
    fun _ _ ↦ ((P.finite_lower_of_binary hbin x).image _).bddAbove
  have hred := sSup_sub_discreteBudgetMax_eq_sup'_leeKwonIndices hx (fun y ↦ P.f ⬝ᵥ y)
    (antitone_padDev_iff.mpr hord) (padDev_last P.Δf) (l := fun y ↦ y)
    (fun y hy ↦ (hasBinaryLowerDomain_iff P).mp hbin x y hy) Γ hbdd
  have hrob : P.robustLowerVal Γ x =
      sSup ((fun y ↦ P.f ⬝ᵥ y - discreteBudgetMax Γ (fun i ↦ padDev P.Δf i.castSucc * y i)) ''
        P.Y x) := by
    rw [P.robustLowerVal_def]
    simp only [robustLowerObj_apply, padDev_castSucc]
  have hsup : ((leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ)
      fun ℓ ↦ P.subprobValFun Γ ℓ x) =
      (leeKwonIndices nY Γ).sup' (leeKwonIndices_nonempty nY Γ) fun k ↦
        leeKwonMaxSubprobVal nY (P.Y x) (fun y ↦ P.f ⬝ᵥ y) (padDev P.Δf) (fun y ↦ y) Γ k := by
    refine le_antisymm (Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_) (Finset.sup'_le _ _ fun k hk ↦ ?_)
    · rw [leeKwonIndexSet_eq_image_leeKwonIndices] at hℓ
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hℓ
      rw [P.subprobValFun_succ_eq_leeKwonMaxSubprobVal]
      exact Finset.le_sup' (fun j ↦ leeKwonMaxSubprobVal nY (P.Y x)
        (fun y ↦ P.f ⬝ᵥ y) (padDev P.Δf) (fun y ↦ y) Γ j) hk
    · rw [← P.subprobValFun_succ_eq_leeKwonMaxSubprobVal]
      exact Finset.le_sup' (fun ℓ ↦ P.subprobValFun Γ ℓ x)
        (leeKwonIndexSet_eq_image_leeKwonIndices nY Γ ▸ Finset.mem_image_of_mem _ hk)
  rw [hrob, hsup]
  exact hred

/-- For any upper-level feasible `x ∈ P.feasUpper` under `HasNonemptyLowerLevel`, binary
lower-level variables, nonincreasing nonnegative deviations `P.Δf`, and `Γ : ℕ`,
`P.robustLowerVal Γ x` equals `max_{ℓ ∈ leeKwonIndexSet nY Γ} P.subprobValFun Γ ℓ x`. -/
theorem lemma_1 (hbin : P.HasBinaryLowerDomain) (hne : P.HasNonemptyLowerLevel)
    (hord : IsNonincreasingDev P.Δf) {Γ : ℕ}
    {x : (Fin nC ⊕ Fin nD) → ℝ} (hx : x ∈ P.feasUpper) :
    P.robustLowerVal Γ x =
      (leeKwonIndexSet nY Γ).sup' (leeKwonIndexSet_nonempty nY Γ)
        fun ℓ ↦ P.subprobValFun Γ ℓ x :=
  P.robustLowerVal_eq_max_subprobValFun hbin hord ((hasNonemptyLowerLevel_iff P).mp hne x hx)

end Lemma1Main

end GammaRobustMinMaxProblem

end

end Papers.arxiv_2608_17876
