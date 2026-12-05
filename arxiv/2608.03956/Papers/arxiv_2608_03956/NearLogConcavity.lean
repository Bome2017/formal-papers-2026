module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Levent Ali Mengütürk, "From Triangular
   Array Progression to Near-Log-Concave State Transitions", arXiv:2608.03956,
   https://arxiv.org/abs/2608.03956. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2608_03956.ArrayProgression

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Near-Log-Concavity, Log-Concavity Deviation, and Row-Product Asymptotics

This module formalizes the near-log-concavity framework, the logarithmic log-concavity deviation
functional $\Theta$, and the row-product ratio asymptotics for $\mathcal{T}$ and $\mathcal{T}^{(y)}$
from Levent Ali Mengütürk's preprint *From Triangular Array Progression to Near-Log-Concave State
Transitions* (`arXiv:2608.03956`), proved entirely under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `IsNearLogConcaveFin`, `isNearLogConcaveFin_def`, `isNearLogConcaveFin_iff`,
  `isNearLogConcaveFin_zero_iff`, `isNearLogConcaveFin_mono`: finite near-log-concavity of degree
  $r$, equivalence with `IsLogConcaveFin` at $r = 0$, and monotonicity in the degree $r$.
* `triRowReal`, `triRowReal_isLogConcaveFin_of_le_four`, `triRowReal_isNearLogConcaveFin_zero`,
  `triRowReal_logConcave_breaks_at_four`, `triRowReal_isNearLogConcaveFin_one`,
  `triArray_logConcave_sign_consistent`: log-concavity of rows $2 \le n \le 4$ of $\mathcal{T}$,
  failure of log-concavity exclusively at column $j = 4$ for all $n \ge 5$, degree-$1$
  near-log-concavity for $n \ge 5$, and columnwise sign consistency across rows.
* `logConcavityDevAt`, `logConcavityDev`, `logConcavityDev_nonneg`, `logConcavityDev_eq_zero_iff`,
  `scaledTriRow`, `scaledTriRow_isNearLogConcaveFin_one`, `logConcavityDev_scaledTriRow_eq`,
  `tendsto_logConcavityDev_scaledTriRow`, `tendsto_logConcavityDev_triRowReal`: log-concavity
  deviation functional $\Theta$, zero characterization, exact closed form on
  $\mathcal{T}^{(y)}_{n,*}$ ($n \ge 5$), and convergence to $\log(4/3)$ as $n \to \infty$.
* `triRowProd`, `triRowProdRatio`, `scaledTriRowProd`, `scaledTriRowProdRatio`,
  `tendsto_triRowProdRatio`, `scaledTriRowProdRatio_eq`, `tendsto_scaledTriRowProdRatio`,
  `tendsto_probTriRowProdRatio`, `eventually_scaledTriRowProdRatio_lt_one`,
  `tendsto_scaledTriRowProdRatio_sqrt_two`: row-product sequences $S_n, S^{(y)}_n$, ratios
  $\phi_n, \phi^{(y)}_n$, convergence $\phi_n \to 2$ and $\phi^{(y)}_n \to y^2 / 2$, asymptotic
  log-concavity for $0 < y < \sqrt{2}$, and boundary convergence $\phi^{(\sqrt{2})}_n \to 1$.

## Source correspondence

Source file: `Triangular_Array_Progression.tex` (Section 2):

* `\label{nearlogconcave}`: `IsNearLogConcaveFin`, `isNearLogConcaveFin_def`,
  `isNearLogConcaveFin_iff`, `isNearLogConcaveFin_zero_iff`, `isNearLogConcaveFin_mono`.
* `\label{propnearlogconcave}`: `triRowReal`, `triRowReal_isLogConcaveFin_of_le_four`,
  `triRowReal_isNearLogConcaveFin_zero`, `triRowReal_logConcave_breaks_at_four`,
  `triRowReal_isNearLogConcaveFin_one`, `triArray_logConcave_sign_consistent`.
* `\label{differentialmetricfunction}`, `\label{differentialmetricfunctionsummation}`,
  `\label{logconcavecorrection}`: `logConcavityDevAt`, `logConcavityDev`,
  `logConcavityDev_nonneg`, `logConcavityDev_eq_zero_iff`, `tendsto_logConcavityDev_triRowReal`.
* `\label{producsequence}`, `\label{asymptoticproposition}`: `triRowProd`, `triRowProdRatio`,
  `tendsto_triRowProdRatio`.
* `\label{scaledarrayprogressopn}`, `\label{logconcavecorrectionnormalised}`,
  `\label{producsequencegeneral}`, `\label{asymptitcgeneraltvalue}`: `scaledTriRow`,
  `scaledTriRow_isNearLogConcaveFin_one`, `logConcavityDev_scaledTriRow_eq`,
  `tendsto_logConcavityDev_scaledTriRow`, `scaledTriRowProd`, `scaledTriRowProdRatio`,
  `scaledTriRowProdRatio_eq`, `tendsto_scaledTriRowProdRatio`, `tendsto_probTriRowProdRatio`,
  `eventually_scaledTriRowProdRatio_lt_one`, `tendsto_scaledTriRowProdRatio_sqrt_two`.
-/

@[expose] public section

namespace Papers.arxiv_2608_03956

/-! ### 1. Near-Log-Concave Finite Sequences -/

section NearLogConcave

/-- A finite sequence $\eta : \mathrm{Fin}\,(n + 1) \to \mathbb{R}$ ($n \ge 2$) is
*near-log-concave of degree $r$* ($0 \le r \le n - 2$) if there exists a subset
$\mathcal{I}_n^{(r)} \subseteq \{1, \dots, n - 1\}$ of cardinality $n - r - 1$ on which
$\eta_{i - 1} \eta_{i + 1} \le \eta_i^2$. -/
def IsNearLogConcaveFin {n : ℕ} (η : Fin (n + 1) → ℝ) (r : ℕ) : Prop :=
  2 ≤ n ∧ r ≤ n - 2 ∧
    ∃ I : Finset (Fin (n + 1)),
      (∀ i ∈ I, 1 ≤ i.1 ∧ i.1 ≤ n - 1) ∧
      I.card = n - r - 1 ∧
      ∀ i ∈ I, (hi1 : 1 ≤ i.1) → (hin : i.1 ≤ n - 1) →
        η ⟨i.1 - 1, by omega⟩ * η ⟨i.1 + 1, by omega⟩ ≤ η i ^ 2

/-- Definitional equation for `IsNearLogConcaveFin`. -/
lemma isNearLogConcaveFin_def {n : ℕ} (η : Fin (n + 1) → ℝ) (r : ℕ) :
    IsNearLogConcaveFin η r = (2 ≤ n ∧ r ≤ n - 2 ∧
      ∃ I : Finset (Fin (n + 1)),
        (∀ i ∈ I, 1 ≤ i.1 ∧ i.1 ≤ n - 1) ∧
        I.card = n - r - 1 ∧
        ∀ i ∈ I, (hi1 : 1 ≤ i.1) → (hin : i.1 ≤ n - 1) →
          η ⟨i.1 - 1, by omega⟩ * η ⟨i.1 + 1, by omega⟩ ≤ η i ^ 2) := rfl

/-- Characterization of `IsNearLogConcaveFin`. -/
@[simp, grind =]
lemma isNearLogConcaveFin_iff {n : ℕ} {η : Fin (n + 1) → ℝ} {r : ℕ} :
    IsNearLogConcaveFin η r ↔ 2 ≤ n ∧ r ≤ n - 2 ∧
      ∃ I : Finset (Fin (n + 1)),
        (∀ i ∈ I, 1 ≤ i.1 ∧ i.1 ≤ n - 1) ∧
        I.card = n - r - 1 ∧
        ∀ i ∈ I, (hi1 : 1 ≤ i.1) → (hin : i.1 ≤ n - 1) →
          η ⟨i.1 - 1, by omega⟩ * η ⟨i.1 + 1, by omega⟩ ≤ η i ^ 2 := Iff.rfl

/-- Interior index set $\{i \in \mathrm{Fin}\,(n + 1) \mid 1 \le i \le n - 1\}$. -/
def interiorFinset (n : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i : Fin (n + 1) ↦ 1 ≤ i.1 ∧ i.1 ≤ n - 1

/-- Membership in `interiorFinset n`. -/
@[simp, grind =]
lemma mem_interiorFinset {n : ℕ} {i : Fin (n + 1)} :
    i ∈ interiorFinset n ↔ 1 ≤ i.1 ∧ i.1 ≤ n - 1 := by
  simp [interiorFinset]

/-- The cardinality of `interiorFinset n` is `n - 1` for `1 ≤ n`. -/
lemma card_interiorFinset {n : ℕ} (hn : 1 ≤ n) :
    (interiorFinset n).card = n - 1 := by
  have hbij : (interiorFinset n).card = (Finset.univ : Finset (Fin (n - 1))).card := by
    refine Finset.card_bij (fun (i : Fin (n + 1)) hi ↦
        (⟨i.1 - 1, by
          rw [mem_interiorFinset] at hi
          omega⟩ : Fin (n - 1)))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ ?_)
      (fun k _ ↦
        ⟨⟨k.1 + 1, by omega⟩,
          mem_interiorFinset.mpr ⟨by dsimp; omega, by have := k.isLt; dsimp; omega⟩,
          Fin.ext (by dsimp)⟩)
    · rw [mem_interiorFinset] at ha hb
      have hval : a.1 - 1 = b.1 - 1 := congrArg Fin.val hab
      exact Fin.ext (by omega)
  rw [hbij, Finset.card_univ, Fintype.card_fin]

/-- Near-log-concavity of degree `0` is equivalent to log-concavity for `2 ≤ n`. -/
theorem isNearLogConcaveFin_zero_iff {n : ℕ} {η : Fin (n + 1) → ℝ} (hn : 2 ≤ n) :
    IsNearLogConcaveFin η 0 ↔ IsLogConcaveFin η := by
  rw [isNearLogConcaveFin_iff, isLogConcaveFin_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, I, hI_mem, hI_card, hI_lc⟩ k hk
    have hsub : I ⊆ interiorFinset n := fun i hi ↦ mem_interiorFinset.mpr (hI_mem i hi)
    have heq : I = interiorFinset n :=
      Finset.eq_of_subset_of_card_le hsub (by rw [card_interiorFinset (by omega), hI_card]; rfl)
    have hk_mem : (⟨k + 1, by omega⟩ : Fin (n + 1)) ∈ I := by
      rw [heq, mem_interiorFinset]
      dsimp
      omega
    have hstep := hI_lc ⟨k + 1, by omega⟩ hk_mem (by dsimp; omega) (by dsimp; omega)
    simpa only [Nat.add_sub_cancel] using hstep
  · intro hlc
    refine ⟨hn, by omega, interiorFinset n, fun _ hi ↦ mem_interiorFinset.mp hi, ?_, ?_⟩
    · rw [card_interiorFinset (by omega)]
      rfl
    · intro i _ hi1 hin
      have hk : (i.1 - 1) + 2 < n + 1 := by omega
      have hstep := hlc (i.1 - 1) hk
      have hi0 : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
      have hi2 : (⟨i.1 - 1 + 2, hk⟩ : Fin (n + 1)) = ⟨i.1 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hi0, hi2] at hstep
      exact hstep

/-- Near-log-concavity is monotone in the degree parameter `r`: if `η` is near-log-concave of
degree `r₁` and `r₁ ≤ r₂ ≤ n - 2`, then `η` is near-log-concave of degree `r₂`. -/
theorem isNearLogConcaveFin_mono {n r₁ r₂ : ℕ} {η : Fin (n + 1) → ℝ}
    (h : IsNearLogConcaveFin η r₁) (hr12 : r₁ ≤ r₂) (hr2 : r₂ ≤ n - 2) :
    IsNearLogConcaveFin η r₂ := by
  obtain ⟨hn, _, I, hI_mem, hI_card, hI_lc⟩ := h
  have hle : n - r₂ - 1 ≤ I.card := by omega
  obtain ⟨J, hJI, hJ_card⟩ := Finset.exists_subset_card_eq hle
  exact ⟨hn, hr2, J, fun i hi ↦ hI_mem i (hJI hi), hJ_card,
    fun i hi hi1 hin ↦ hI_lc i (hJI hi) hi1 hin⟩

end NearLogConcave

/-! ### 2. Near-Log-Concavity of the Triangular Array Rows -/

section TriRowNearLogConcave

/-- Row `n` of `triArray` as a real-valued finite sequence `Fin (n + 1) → ℝ`. -/
def triRowReal (n : ℕ) : Fin (n + 1) → ℝ := fun k ↦ (triArray n (k.1 + 1) : ℝ)

@[simp, grind =]
lemma triRowReal_apply (n : ℕ) (k : Fin (n + 1)) :
    triRowReal n k = (triArray n (k.1 + 1) : ℝ) := rfl

/-- Every entry of `triRowReal n` is strictly positive. -/
lemma triRowReal_pos (n : ℕ) (k : Fin (n + 1)) : 0 < triRowReal n k := by
  rw [triRowReal_apply]
  exact_mod_cast triArray_pos (by omega) (by omega)

/-- Rows `2 ≤ n ≤ 4` of `triArray` are log-concave. -/
theorem triRowReal_isLogConcaveFin_of_le_four {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    IsLogConcaveFin (triRowReal n) := by
  intro k hk
  rw [triRowReal_apply, triRowReal_apply, triRowReal_apply]
  dsimp only
  rcases (by omega : n = 2 ∨ n = 3 ∨ n = 4) with rfl | rfl | rfl
  · obtain rfl : k = 0 := by omega
    rw [triArray_col_one, triArray_two_two, triArray_superdiag 2]
    norm_num
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · rw [triArray_col_one, triArray_col_two (by omega), triArray_three_three]
      norm_num
    · rw [triArray_col_two (by omega), triArray_three_three, triArray_superdiag 3]
      norm_num
  · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
    · rw [triArray_col_one, triArray_col_two (by omega), triArray_col_three (by omega)]
      norm_num
    · rw [triArray_col_two (by omega), triArray_col_three (by omega),
        triArray_col_ge_four (n := 4) (j := 4) le_rfl le_rfl]
      norm_num
    · rw [triArray_col_three (by omega),
        triArray_col_ge_four (n := 4) (j := 4) le_rfl le_rfl, triArray_superdiag 4]
      norm_num

/-- Rows `2 ≤ n ≤ 4` of `triArray` are near-log-concave of degree `0`. -/
theorem triRowReal_isNearLogConcaveFin_zero {n : ℕ} (hn2 : 2 ≤ n) (hn4 : n ≤ 4) :
    IsNearLogConcaveFin (triRowReal n) 0 :=
  (isNearLogConcaveFin_zero_iff hn2).mpr (triRowReal_isLogConcaveFin_of_le_four hn2 hn4)

/-- Closed-form real expressions for columns `3`, `4`, and `5` of `triArray n` when `5 ≤ n`. -/
private lemma triArray_cols_three_four_five {n : ℕ} (hn : 5 ≤ n) :
    (triArray n 3 : ℝ) = 7 + 2 * ((n : ℝ) - 5) ∧
      (triArray n 4 : ℝ) = 8 + 3 * ((n : ℝ) - 5) ∧
      (triArray n 5 : ℝ) = 10 + 6 * ((n : ℝ) - 5) := by
  have h3 : (triArray n 3 : ℝ) = 2 * (n : ℝ) - 3 := by
    rw [triArray_col_three (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have h4 : (triArray n 4 : ℝ) = 5 + 3 * ((n : ℝ) - 4) := by
    rw [triArray_col_ge_four (by omega : 4 ≤ 4) (by omega : 4 ≤ n), Nat.sub_self, pow_zero,
      mul_one]
    push_cast
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have h5 : (triArray n 5 : ℝ) = (5 + 3 * ((n : ℝ) - 5)) * 2 := by
    rw [triArray_col_ge_four (by omega : 4 ≤ 5) (by omega : 5 ≤ n), show 5 - 4 = 1 by rfl,
      pow_one]
    push_cast
    rw [Nat.cast_sub hn]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- For every `5 ≤ n`, log-concavity of `triRowReal n` breaks strictly at column `j = 4`
(index `3`), where $\mathcal{T}_{n,4}^2 < \mathcal{T}_{n,3} \mathcal{T}_{n,5}$. -/
theorem triRowReal_logConcave_breaks_at_four {n : ℕ} (hn : 5 ≤ n) :
    (triArray n 4 : ℝ) ^ 2 < (triArray n 3 : ℝ) * (triArray n 5 : ℝ) := by
  obtain ⟨h3, h4, h5⟩ := triArray_cols_three_four_five hn
  have hx : (0 : ℝ) ≤ (n : ℝ) - 5 := by
    have : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [h3, h4, h5]
  nlinarith

/-- Log-concavity of `triArray m` at every interior column `1 ≤ i ≤ m - 1` with `i ≠ 3` for
`5 ≤ m`. -/
private lemma triArray_interior_logConcave {m i : ℕ} (hm : 5 ≤ m) (hi1 : 1 ≤ i) (him : i ≤ m - 1)
    (hi3 : i ≠ 3) :
    (triArray m i : ℝ) * (triArray m (i + 2) : ℝ) ≤ (triArray m (i + 1) : ℝ) ^ 2 := by
  rcases (by omega : i = 1 ∨ i = 2 ∨ 4 ≤ i) with rfl | rfl | hi4
  · rw [triArray_col_one, triArray_col_two (by omega), triArray_col_three (by omega),
      Nat.cast_one, one_mul, Nat.cast_sub (by omega)]
    push_cast
    have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · rw [triArray_col_two (by omega), triArray_col_three (by omega),
      triArray_col_ge_four (by omega : 4 ≤ 4) (by omega : 4 ≤ m), Nat.sub_self, pow_zero,
      mul_one, Nat.cast_sub (by omega : 3 ≤ 2 * m)]
    push_cast
    rw [Nat.cast_sub (by omega : 4 ≤ m)]
    push_cast
    have hm5 : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    nlinarith
  · have hlc := subTriRow_isLogConcaveFin (by omega : 2 ≤ m - 3) (i - 4) (by omega)
    rw [subTriRow_apply, subTriRow_apply, subTriRow_apply, subTriArray_apply,
      subTriArray_apply, subTriArray_apply] at hlc
    have hm_eq : m - 3 + 3 = m := by omega
    have hc1 : i - 4 + 1 + 3 = i := by omega
    have hc2 : i - 4 + 2 + 3 = i + 1 := by omega
    have hc3 : i - 4 + 3 + 3 = i + 2 := by omega
    rw [hm_eq, hc1, hc2, hc3] at hlc
    exact_mod_cast hlc

/-- For every `5 ≤ n`, `triRowReal n` is near-log-concave of degree `1` with witness index set
$\mathcal{I}_n^{(1)} = \{1, \dots, n - 1\} \setminus \{3\}$ (excluding column $j = 4$). -/
theorem triRowReal_isNearLogConcaveFin_one {n : ℕ} (hn : 5 ≤ n) :
    IsNearLogConcaveFin (triRowReal n) 1 := by
  let i₄ : Fin (n + 1) := ⟨3, by omega⟩
  let I : Finset (Fin (n + 1)) := (interiorFinset n).erase i₄
  refine ⟨by omega, by omega, I, ?_, ?_, ?_⟩
  · intro i hi
    exact mem_interiorFinset.mp (Finset.mem_of_mem_erase hi)
  · have hmem : i₄ ∈ interiorFinset n := by
      rw [mem_interiorFinset]
      dsimp [i₄]
      omega
    rw [Finset.card_erase_of_mem hmem, card_interiorFinset (by omega)]
  · intro i hi hi1 hin
    have hne : i ≠ i₄ := Finset.ne_of_mem_erase hi
    have hne3 : i.1 ≠ 3 := fun h ↦ hne (Fin.ext h)
    rw [triRowReal_apply, triRowReal_apply, triRowReal_apply]
    have hc1 : (⟨i.1 - 1, by omega⟩ : Fin (n + 1)).1 + 1 = i.1 := by dsimp; omega
    have hc3 : (⟨i.1 + 1, by omega⟩ : Fin (n + 1)).1 + 1 = i.1 + 2 := rfl
    simp only [hc1, hc3]
    exact triArray_interior_logConcave hn hi1 hin hne3

/-- Sign consistency of the log-concavity differences
$\mathcal{T}_{n, i + 1}^2 - \mathcal{T}_{n, i} \mathcal{T}_{n, i + 2}$ across rows $n \ge 5$ and
$n + k$ ($k \ge 0$) for all $1 \le i \le n - 1$. -/
theorem triArray_logConcave_sign_consistent {n k i : ℕ} (hn : 5 ≤ n) (hi1 : 1 ≤ i)
    (hin : i ≤ n - 1) :
    0 ≤ ((triArray n (i + 1) : ℝ) ^ 2 - (triArray n i : ℝ) * (triArray n (i + 2) : ℝ)) *
      ((triArray (n + k) (i + 1) : ℝ) ^ 2 -
        (triArray (n + k) i : ℝ) * (triArray (n + k) (i + 2) : ℝ)) := by
  by_cases hi3 : i = 3
  · subst hi3
    have hneg1 : (triArray n 4 : ℝ) ^ 2 - (triArray n 3 : ℝ) * (triArray n 5 : ℝ) < 0 :=
      sub_neg.mpr (triRowReal_logConcave_breaks_at_four hn)
    have hneg2 :
        (triArray (n + k) 4 : ℝ) ^ 2 - (triArray (n + k) 3 : ℝ) * (triArray (n + k) 5 : ℝ) < 0 :=
      sub_neg.mpr (triRowReal_logConcave_breaks_at_four (by omega))
    exact mul_nonneg_of_nonpos_of_nonpos hneg1.le hneg2.le
  · have h1 := sub_nonneg.mpr (triArray_interior_logConcave (m := n) hn hi1 hin hi3)
    have h2 :=
      sub_nonneg.mpr (triArray_interior_logConcave (m := n + k) (by omega) hi1 (by omega) hi3)
    exact mul_nonneg h1 h2

end TriRowNearLogConcave

/-! ### 3. Log-Concavity Deviation Functional Θ and Limit log(4/3) -/

section LogConcavityDeviation

/-- Local log-concavity deviation $\Theta_i(\eta) = \max(\log \eta_{i-1} + \log \eta_{i+1} -
2 \log \eta_i, 0)$ at interior index $1 \le i \le n - 1$ (and $0$ at boundary indices). -/
noncomputable def logConcavityDevAt {n : ℕ} (η : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : 1 ≤ i.1 ∧ i.1 ≤ n - 1 then
    max (Real.log (η ⟨i.1 - 1, by omega⟩) + Real.log (η ⟨i.1 + 1, by omega⟩) -
      2 * Real.log (η i)) 0
  else 0

/-- Total log-concavity deviation $\Theta(\eta) = \sum_{i=1}^{n-1} \Theta_i(\eta)$ under
logarithmic scaling. -/
noncomputable def logConcavityDev {n : ℕ} (η : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i ∈ interiorFinset n, logConcavityDevAt η i

/-- Every local term `logConcavityDevAt η i` is nonnegative. -/
lemma logConcavityDevAt_nonneg {n : ℕ} (η : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    0 ≤ logConcavityDevAt η i := by
  rw [logConcavityDevAt]
  split_ifs
  · exact le_max_right _ _
  · exact le_rfl

/-- Total log-concavity deviation `logConcavityDev η` is nonnegative. -/
theorem logConcavityDev_nonneg {n : ℕ} (η : Fin (n + 1) → ℝ) : 0 ≤ logConcavityDev η :=
  Finset.sum_nonneg fun i _ ↦ logConcavityDevAt_nonneg η i

/-- Characterization of log-concavity via vanishing of `logConcavityDev` for strictly positive
sequences of length `n + 1 ≥ 3`. -/
theorem logConcavityDev_eq_zero_iff {n : ℕ} {η : Fin (n + 1) → ℝ} (hn : 2 ≤ n)
    (hη : ∀ k, 0 < η k) :
    logConcavityDev η = 0 ↔ IsLogConcaveFin η := by
  rw [logConcavityDev, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ logConcavityDevAt_nonneg η i),
    isLogConcaveFin_iff]
  have hterm : ∀ i : Fin (n + 1), (hi1 : 1 ≤ i.1) → (hin : i.1 ≤ n - 1) →
      (logConcavityDevAt η i = 0 ↔
        η ⟨i.1 - 1, by omega⟩ * η ⟨i.1 + 1, by omega⟩ ≤ η i ^ 2) := by
    intro i hi1 hin
    rw [logConcavityDevAt]
    split_ifs with h
    · rw [max_eq_right_iff, sub_nonpos]
      have ha : 0 < η ⟨i.1 - 1, by omega⟩ := hη _
      have hb : 0 < η i := hη _
      have hc : 0 < η ⟨i.1 + 1, by omega⟩ := hη _
      rw [← Real.log_mul ha.ne' hc.ne', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ← Real.log_pow, Real.log_le_log_iff (mul_pos ha hc) (sq_pos_of_pos hb)]
    · exact absurd ⟨hi1, hin⟩ h
  refine ⟨fun h k hk ↦ ?_, fun hlc i hi ↦ ?_⟩
  · have hi_mem : (⟨k + 1, by omega⟩ : Fin (n + 1)) ∈ interiorFinset n := by
      rw [mem_interiorFinset]
      dsimp
      omega
    have h0 := (hterm ⟨k + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).mp (h _ hi_mem)
    simpa only [Nat.add_sub_cancel] using h0
  · rw [mem_interiorFinset] at hi
    refine (hterm i hi.1 hi.2).mpr ?_
    have hk : (i.1 - 1) + 2 < n + 1 := by omega
    have hstep := hlc (i.1 - 1) hk
    have hi0 : (⟨i.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by dsimp; omega)
    have hi2 : (⟨i.1 - 1 + 2, hk⟩ : Fin (n + 1)) = ⟨i.1 + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hi0, hi2] at hstep
    exact hstep

/-- Row `n` of the scaled array $\mathcal{T}^{(y)}$ as a finite sequence `Fin (n + 1) → ℝ`. -/
noncomputable def scaledTriRow (y : ℝ) (n : ℕ) : Fin (n + 1) → ℝ :=
  fun k ↦ scaledTriArray y n (k.1 + 1)

@[simp, grind =]
lemma scaledTriRow_apply (y : ℝ) (n : ℕ) (k : Fin (n + 1)) :
    scaledTriRow y n k = scaledTriArray y n (k.1 + 1) := rfl

/-- Positivity of every entry of `scaledTriRow y n` when `0 < y`. -/
lemma scaledTriRow_pos {y : ℝ} (hy : 0 < y) (n : ℕ) (k : Fin (n + 1)) :
    0 < scaledTriRow y n k :=
  scaledTriArray_pos hy (by omega) (by omega)

/-- For `0 < y` and `5 ≤ n`, `scaledTriRow y n` is near-log-concave of degree `1` with witness
index set excluding column $j = 4$ (index `3`). -/
theorem scaledTriRow_isNearLogConcaveFin_one {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 5 ≤ n) :
    IsNearLogConcaveFin (scaledTriRow y n) 1 := by
  obtain ⟨_, _, I, hI_mem, hI_card, hI_lc⟩ := triRowReal_isNearLogConcaveFin_one hn
  refine ⟨by omega, by omega, I, hI_mem, hI_card, fun i hi hi1 hin ↦ ?_⟩
  have hbase := hI_lc i hi hi1 hin
  rw [scaledTriRow_apply, scaledTriRow_apply, scaledTriRow_apply, scaledTriArray_def,
    scaledTriArray_def, scaledTriArray_def]
  rw [triRowReal_apply, triRowReal_apply, triRowReal_apply] at hbase
  have hmul := mul_le_mul_of_nonneg_left hbase (sq_nonneg ((y / 2) ^ n))
  have hc : 0 < (y / 2) ^ n := by positivity
  linarith [show ((y / 2) ^ n * (triArray n (i.1 - 1 + 1) : ℝ)) *
      ((y / 2) ^ n * (triArray n (i.1 + 1 + 1) : ℝ)) =
      ((y / 2) ^ n) ^ 2 * ((triArray n (i.1 - 1 + 1) : ℝ) *
        (triArray n (i.1 + 1 + 1) : ℝ)) by ring,
    show ((y / 2) ^ n * (triArray n (i.1 + 1) : ℝ)) ^ 2 =
      ((y / 2) ^ n) ^ 2 * (triArray n (i.1 + 1) : ℝ) ^ 2 by ring]

/-- Closed form of the log-concavity deviation $\Theta(\mathcal{T}^{(y)}_{n,*})$ for `0 < y` and
`5 ≤ n`. -/
theorem logConcavityDev_scaledTriRow_eq {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 5 ≤ n) :
    logConcavityDev (scaledTriRow y n) =
      Real.log (((7 + 2 * ((n : ℝ) - 5)) * (10 + 6 * ((n : ℝ) - 5))) /
        (8 + 3 * ((n : ℝ) - 5)) ^ 2) := by
  let i₄ : Fin (n + 1) := ⟨3, by omega⟩
  have hi₄_mem : i₄ ∈ interiorFinset n := by
    rw [mem_interiorFinset]
    dsimp [i₄]
    omega
  have hsum : logConcavityDev (scaledTriRow y n) = logConcavityDevAt (scaledTriRow y n) i₄ := by
    rw [logConcavityDev]
    refine Finset.sum_eq_single i₄ (fun i hi hne ↦ ?_) (fun hnot ↦ absurd hi₄_mem hnot)
    rw [mem_interiorFinset] at hi
    rw [logConcavityDevAt]
    split_ifs
    · rw [max_eq_right_iff, sub_nonpos]
      have ha := scaledTriRow_pos hy n ⟨i.1 - 1, by omega⟩
      have hb := scaledTriRow_pos hy n i
      have hc := scaledTriRow_pos hy n ⟨i.1 + 1, by omega⟩
      rw [← Real.log_mul ha.ne' hc.ne', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        ← Real.log_pow, Real.log_le_log_iff (mul_pos ha hc) (sq_pos_of_pos hb)]
      obtain ⟨_, _, I, hI_mem, hI_card, hI_lc⟩ := scaledTriRow_isNearLogConcaveFin_one hy hn
      have hsub : I ⊆ interiorFinset n := fun x hx ↦ mem_interiorFinset.mpr (hI_mem x hx)
      have hi_in_I : i ∈ I := by
        by_contra hnot
        have hsub' : I ⊆ (interiorFinset n).erase i := Finset.subset_erase.mpr ⟨hsub, hnot⟩
        have heq : I = (interiorFinset n).erase i :=
          Finset.eq_of_subset_of_card_le hsub'
            (by rw [Finset.card_erase_of_mem (mem_interiorFinset.mpr hi),
              card_interiorFinset (by omega), hI_card])
        have hi₄_in_I : i₄ ∈ I := by
          rw [heq, Finset.mem_erase]
          exact ⟨hne.symm, hi₄_mem⟩
        have h4 := hI_lc i₄ hi₄_in_I (by dsimp [i₄]; omega) (by dsimp [i₄]; omega)
        have hbr := triRowReal_logConcave_breaks_at_four hn
        rw [scaledTriRow_apply, scaledTriRow_apply, scaledTriRow_apply, scaledTriArray_def,
          scaledTriArray_def, scaledTriArray_def] at h4
        dsimp [i₄] at h4
        have hc_pos : 0 < ((y / 2) ^ n) ^ 2 := by positivity
        have hmul := mul_lt_mul_of_pos_left hbr hc_pos
        linarith [show ((y / 2) ^ n) ^ 2 * (triArray n 4 : ℝ) ^ 2 =
            ((y / 2) ^ n * (triArray n 4 : ℝ)) ^ 2 by ring,
          show ((y / 2) ^ n) ^ 2 * ((triArray n 3 : ℝ) * (triArray n 5 : ℝ)) =
            ((y / 2) ^ n * (triArray n 3 : ℝ)) * ((y / 2) ^ n * (triArray n 5 : ℝ)) by ring]
      exact hI_lc i hi_in_I hi.1 hi.2
  rw [hsum, logConcavityDevAt]
  split_ifs with h
  swap
  · exact absurd ⟨by dsimp [i₄]; omega, by dsimp [i₄]; omega⟩ h
  rw [scaledTriRow_apply, scaledTriRow_apply, scaledTriRow_apply]
  have hc1 : (⟨i₄.1 - 1, by omega⟩ : Fin (n + 1)).1 + 1 = 3 := by dsimp [i₄]
  have hc2 : i₄.1 + 1 = 4 := rfl
  simp only [hc1, hc2, scaledTriArray_def]
  have hscale_pos : 0 < (y / 2) ^ n := by positivity
  have ha_pos : (0 : ℝ) < (triArray n 3 : ℝ) := by exact_mod_cast triArray_pos (by omega) (by omega)
  have hb_pos : (0 : ℝ) < (triArray n 4 : ℝ) := by exact_mod_cast triArray_pos (by omega) (by omega)
  have hc_pos : (0 : ℝ) < (triArray n 5 : ℝ) := by exact_mod_cast triArray_pos (by omega) (by omega)
  rw [Real.log_mul hscale_pos.ne' ha_pos.ne', Real.log_mul hscale_pos.ne' hc_pos.ne',
    Real.log_mul hscale_pos.ne' hb_pos.ne']
  have hcancel : Real.log ((y / 2) ^ n) + Real.log (triArray n 3 : ℝ) +
      (Real.log ((y / 2) ^ n) + Real.log (triArray n 5 : ℝ)) -
      2 * (Real.log ((y / 2) ^ n) + Real.log (triArray n 4 : ℝ)) =
      Real.log (((triArray n 3 : ℝ) * (triArray n 5 : ℝ)) / (triArray n 4 : ℝ) ^ 2) := by
    rw [Real.log_div (mul_pos ha_pos hc_pos).ne' (sq_pos_of_pos hb_pos).ne',
      Real.log_mul ha_pos.ne' hc_pos.ne']
    simp only [Real.log_pow, Nat.cast_ofNat]
    ring
  rw [hcancel]
  have hbr := triRowReal_logConcave_breaks_at_four hn
  have hge1 : 1 ≤ ((triArray n 3 : ℝ) * (triArray n 5 : ℝ)) / (triArray n 4 : ℝ) ^ 2 :=
    (one_le_div (sq_pos_of_pos hb_pos)).mpr hbr.le
  rw [max_eq_left (Real.log_nonneg hge1)]
  obtain ⟨h3, h4, h5⟩ := triArray_cols_three_four_five hn
  rw [h3, h4, h5]

/-- Asymptotic convergence of the log-concavity deviation $\Theta(\mathcal{T}^{(y)}_{n,*})$ to
$\log(4/3)$ as $n \to \infty$ for every $y > 0$. -/
theorem tendsto_logConcavityDev_scaledTriRow {y : ℝ} (hy : 0 < y) :
    Filter.Tendsto (fun n ↦ logConcavityDev (scaledTriRow y n)) Filter.atTop
      (nhds (Real.log (4 / 3))) := by
  let f : ℕ → ℝ := fun n ↦
    ((7 + 2 * ((n : ℝ) - 5)) * (10 + 6 * ((n : ℝ) - 5))) / (8 + 3 * ((n : ℝ) - 5)) ^ 2
  have hev : (fun n ↦ logConcavityDev (scaledTriRow y n)) =ᶠ[Filter.atTop]
      fun n ↦ Real.log (f n) := by
    refine Filter.eventually_atTop.mpr ⟨5, fun n hn ↦ ?_⟩
    exact logConcavityDev_scaledTriRow_eq hy hn
  rw [Filter.tendsto_congr' hev]
  have hx_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) - 5) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-5) tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 5)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hx_top
  have hlim_f : Filter.Tendsto f Filter.atTop (nhds (4 / 3)) := by
    let g : ℕ → ℝ := fun n ↦
      ((7 * ((n : ℝ) - 5)⁻¹ + 2) * (10 * ((n : ℝ) - 5)⁻¹ + 6)) /
        (8 * ((n : ℝ) - 5)⁻¹ + 3) ^ 2
    have hfg : f =ᶠ[Filter.atTop] g := by
      refine Filter.eventually_atTop.mpr ⟨6, fun n hn ↦ ?_⟩
      have hx_ne : (n : ℝ) - 5 ≠ 0 := by
        have : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      dsimp only [f, g]
      field_simp [hx_ne]
    rw [Filter.tendsto_congr' hfg]
    have hnum1 : Filter.Tendsto (fun n : ℕ ↦ 7 * ((n : ℝ) - 5)⁻¹ + 2) Filter.atTop (nhds 2) := by
      simpa using (hinv.const_mul 7).add_const 2
    have hnum2 : Filter.Tendsto (fun n : ℕ ↦ 10 * ((n : ℝ) - 5)⁻¹ + 6) Filter.atTop (nhds 6) := by
      simpa using (hinv.const_mul 10).add_const 6
    have hden : Filter.Tendsto (fun n : ℕ ↦ (8 * ((n : ℝ) - 5)⁻¹ + 3) ^ 2)
        Filter.atTop (nhds 9) := by
      have hden0 : Filter.Tendsto (fun n : ℕ ↦ 8 * ((n : ℝ) - 5)⁻¹ + 3)
          Filter.atTop (nhds 3) := by
        simpa using (hinv.const_mul 8).add_const 3
      simpa [show (3 : ℝ) ^ 2 = 9 by norm_num] using hden0.pow 2
    have hquot : Filter.Tendsto g Filter.atTop (nhds ((2 * 6) / 9)) :=
      (hnum1.mul hnum2).div hden (by norm_num)
    simpa [show (2 * 6 : ℝ) / 9 = 4 / 3 by norm_num] using hquot
  exact (Real.continuousAt_log (by norm_num : (4 / 3 : ℝ) ≠ 0)).tendsto.comp hlim_f

/-- Asymptotic convergence of the log-concavity deviation $\Theta(\mathcal{T}_{n,*})$ to
$\log(4/3)$ as $n \to \infty$. -/
theorem tendsto_logConcavityDev_triRowReal :
    Filter.Tendsto (fun n ↦ logConcavityDev (triRowReal n)) Filter.atTop
      (nhds (Real.log (4 / 3))) := by
  have heq : (fun n ↦ logConcavityDev (triRowReal n)) =
      fun n ↦ logConcavityDev (scaledTriRow 2 n) := by
    ext n
    congr 1
    ext k
    simp [triRowReal, scaledTriRow, scaledTriArray_def]
  rw [heq]
  exact tendsto_logConcavityDev_scaledTriRow zero_lt_two

end LogConcavityDeviation

/-! ### 4. Row-Product Ratios and Asymptotics -/

section RowProducts

/-- Product $S_n = \prod_{j=1}^{n+1} \mathcal{T}_{n,j}$ of all entries in row `n` of
`triArray`. -/
noncomputable def triRowProd (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 (n + 1), (triArray n j : ℝ)

/-- Second-order log-concavity ratio $\phi_n = S_{n-1} S_{n+1} / S_n^2$ for row products of
`triArray`. -/
noncomputable def triRowProdRatio (n : ℕ) : ℝ :=
  triRowProd (n - 1) * triRowProd (n + 1) / (triRowProd n) ^ 2

/-- Product $S^{(y)}_n = \prod_{j=1}^{n+1} \mathcal{T}^{(y)}_{n,j}$ of all entries in row `n` of
`scaledTriArray y`. -/
noncomputable def scaledTriRowProd (y : ℝ) (n : ℕ) : ℝ :=
  ∏ j ∈ Finset.Icc 1 (n + 1), scaledTriArray y n j

/-- Second-order log-concavity ratio $\phi^{(y)}_n = S^{(y)}_{n-1} S^{(y)}_{n+1} / (S^{(y)}_n)^2$
for row products of `scaledTriArray y`. -/
noncomputable def scaledTriRowProdRatio (y : ℝ) (n : ℕ) : ℝ :=
  scaledTriRowProd y (n - 1) * scaledTriRowProd y (n + 1) / (scaledTriRowProd y n) ^ 2

/-- Positivity of the tail product $\prod_{j=a}^{b} \mathcal{T}_{m,j}$ when $1 \le a$ and
$b \le m + 1$. -/
private lemma tailProd_pos {m a b : ℕ} (ha : 1 ≤ a) (hb : b ≤ m + 1) :
    0 < ∏ j ∈ Finset.Icc a b, (triArray m j : ℝ) := by
  refine Finset.prod_pos fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  exact_mod_cast triArray_pos (by omega) (by omega)

/-- Shift doubling relation for tail products starting at column `a + 1` (`4 ≤ a`, `a + 1 ≤ m`):
$\prod_{j=a+1}^{m+1} \mathcal{T}_{m, j} = 2^{m - a} \prod_{j=a}^{m} \mathcal{T}_{m - 1, j}$. -/
private lemma tailProd_shift_general {m a : ℕ} (ha : 4 ≤ a) (ham : a + 1 ≤ m) :
    ∏ j ∈ Finset.Icc (a + 1) (m + 1), (triArray m j : ℝ) =
      (2 : ℝ) ^ (m - a) * ∏ j ∈ Finset.Icc a m, (triArray (m - 1) j : ℝ) := by
  have hreindex : ∏ j ∈ Finset.Icc (a + 1) (m + 1), (triArray m j : ℝ) =
      ∏ j ∈ Finset.Icc a m, (triArray m (j + 1) : ℝ) := by
    refine Finset.prod_nbij (fun j ↦ j - 1) (fun j hj ↦ ?_) (fun x hx y hy hxy ↦ ?_)
      (fun k hk ↦ ⟨k + 1, ?_, rfl⟩) (fun j hj ↦ ?_)
    · simp only [Finset.mem_Icc] at hj ⊢; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hx hy; dsimp at hxy; omega
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega
    · simp only [Finset.mem_Icc] at hj
      rw [show j - 1 + 1 = j by omega]
  rw [hreindex]
  have hpoint : ∀ j ∈ Finset.Icc a m,
      (triArray m (j + 1) : ℝ) =
        (if j = m then (1 : ℝ) else 2) * (triArray (m - 1) j : ℝ) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rcases eq_or_lt_of_le hj.2 with rfl | hjm
    · have hj_eq : triArray (j - 1) j = 1 := by
        have h := triArray_superdiag (j - 1)
        rwa [show j - 1 + 1 = j by omega] at h
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), triArray_superdiag, hj_eq,
        Nat.cast_one, one_mul]
    · rw [ite_eq_right_iff.mpr (by omega)]
      have hstep := subTriArray_step (by omega : 2 ≤ m - 3) (by omega : 2 ≤ j - 2)
        (by omega : j - 2 ≤ m - 3)
      rw [subTriArray_apply, subTriArray_apply] at hstep
      have h1 : m - 3 + 3 = m := by omega
      have h2 : j - 2 + 3 = j + 1 := by omega
      have h3 : m - 3 - 1 + 3 = m - 1 := by omega
      have h4 : j - 2 - 1 + 3 = j := by omega
      rw [h1, h2, h3, h4] at hstep
      exact_mod_cast hstep
  rw [Finset.prod_congr rfl hpoint, Finset.prod_mul_distrib]
  congr 1
  have hsplit : Finset.Icc a m = insert m (Finset.Icc a (m - 1)) := by
    ext k
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
    ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), one_mul]
  have hconst : ∀ j ∈ Finset.Icc a (m - 1), (if j = m then (1 : ℝ) else 2) = 2 := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    exact ite_eq_right_iff.mpr (by omega)
  rw [Finset.prod_congr rfl hconst, Finset.prod_const, Nat.card_Icc]
  congr 1
  omega

/-- Product splitting of `triRowProd (n - 1)` for `6 ≤ n` into the first three columns and the
tail $\prod_{j=4}^n \mathcal{T}_{n-1, j}$. -/
private lemma triRowProd_sub_one_split {n : ℕ} (hn : 6 ≤ n) :
    triRowProd (n - 1) =
      ((5 + ((n : ℝ) - 6)) * (7 + 2 * ((n : ℝ) - 6))) *
        ∏ j ∈ Finset.Icc 4 n, (triArray (n - 1) j : ℝ) := by
  rw [triRowProd, show n - 1 + 1 = n by omega]
  have hI : Finset.Icc 1 n = insert 1 (insert 2 (insert 3 (Finset.Icc 4 n))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hI, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  rw [triArray_col_one, triArray_col_two (by omega), triArray_col_three (by omega),
    Nat.cast_one, one_mul]
  simp only [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub (by omega : 3 ≤ 2 * (n - 1)),
    Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Product splitting of `triRowProd n` for `6 ≤ n` into the first four columns and the tail
$\prod_{j=5}^{n+1} \mathcal{T}_{n, j}$. -/
private lemma triRowProd_split {n : ℕ} (hn : 6 ≤ n) :
    triRowProd n =
      ((6 + ((n : ℝ) - 6)) * (9 + 2 * ((n : ℝ) - 6)) * (11 + 3 * ((n : ℝ) - 6))) *
        ∏ j ∈ Finset.Icc 5 (n + 1), (triArray n j : ℝ) := by
  rw [triRowProd]
  have hI : Finset.Icc 1 (n + 1) =
      insert 1 (insert 2 (insert 3 (insert 4 (Finset.Icc 5 (n + 1))))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hI, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  rw [triArray_col_one, triArray_col_two (by omega), triArray_col_three (by omega),
    triArray_col_ge_four (by omega : 4 ≤ 4) (by omega : 4 ≤ n), Nat.sub_self, pow_zero, mul_one,
    Nat.cast_one, one_mul]
  simp only [Nat.cast_sub (by omega : 3 ≤ 2 * n), Nat.cast_sub (by omega : 4 ≤ n),
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Product splitting of `triRowProd (n + 1)` for `6 ≤ n` into the first five columns and the tail
$\prod_{j=6}^{n+2} \mathcal{T}_{n+1, j}$. -/
private lemma triRowProd_add_one_split {n : ℕ} (hn : 6 ≤ n) :
    triRowProd (n + 1) =
      ((7 + ((n : ℝ) - 6)) * (11 + 2 * ((n : ℝ) - 6)) * (14 + 3 * ((n : ℝ) - 6)) *
        (22 + 6 * ((n : ℝ) - 6))) *
        ∏ j ∈ Finset.Icc 6 (n + 2), (triArray (n + 1) j : ℝ) := by
  rw [triRowProd]
  have hI : Finset.Icc 1 (n + 2) =
      insert 1 (insert 2 (insert 3 (insert 4 (insert 5 (Finset.Icc 6 (n + 2)))))) := by
    ext j
    simp only [Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hI, Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
  rw [triArray_col_one, triArray_col_two (by omega), triArray_col_three (by omega),
    triArray_col_ge_four (by omega : 4 ≤ 4) (by omega : 4 ≤ n + 1),
    triArray_col_ge_four (by omega : 4 ≤ 5) (by omega : 5 ≤ n + 1),
    Nat.sub_self, pow_zero, mul_one, show 5 - 4 = 1 by rfl, pow_one,
    Nat.cast_one, one_mul]
  simp only [Nat.cast_sub (by omega : 3 ≤ 2 * (n + 1)),
    Nat.cast_sub (by omega : 4 ≤ n + 1), Nat.cast_sub (by omega : 5 ≤ n + 1),
    Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Exact rational expression for `triRowProdRatio n` when `6 ≤ n` after tail cancellation. -/
private lemma triRowProdRatio_eq_of_six_le {n : ℕ} (hn : 6 ≤ n) :
    triRowProdRatio n =
      (((5 + ((n : ℝ) - 6)) * (7 + 2 * ((n : ℝ) - 6))) *
        ((7 + ((n : ℝ) - 6)) * (11 + 2 * ((n : ℝ) - 6)) * (14 + 3 * ((n : ℝ) - 6)) *
          (22 + 6 * ((n : ℝ) - 6)))) /
        ((6 + ((n : ℝ) - 6)) * (9 + 2 * ((n : ℝ) - 6)) * (11 + 3 * ((n : ℝ) - 6))) ^ 2 := by
  rw [triRowProdRatio, triRowProd_sub_one_split hn, triRowProd_split hn,
    triRowProd_add_one_split hn]
  have hs5 : ∏ j ∈ Finset.Icc 5 (n + 1), (triArray n j : ℝ) =
      (2 : ℝ) ^ (n - 4) * ∏ j ∈ Finset.Icc 4 n, (triArray (n - 1) j : ℝ) :=
    tailProd_shift_general (m := n) (a := 4) le_rfl (by omega)
  have hs6 : ∏ j ∈ Finset.Icc 6 (n + 2), (triArray (n + 1) j : ℝ) =
      (2 : ℝ) ^ (n - 4) * ∏ j ∈ Finset.Icc 5 (n + 1), (triArray n j : ℝ) := by
    have h := tailProd_shift_general (m := n + 1) (a := 5) (by omega) (by omega)
    simp only [Nat.add_sub_cancel, show n + 1 + 1 = n + 2 by omega] at h
    exact h
  have hs4_pos : 0 < ∏ j ∈ Finset.Icc 4 n, (triArray (n - 1) j : ℝ) :=
    tailProd_pos (by omega) (by omega)
  rw [hs6, hs5]
  field_simp [hs4_pos.ne']

/-- Asymptotic convergence of the row-product ratio $\phi_n \to 2$ as $n \to \infty$. -/
theorem tendsto_triRowProdRatio :
    Filter.Tendsto triRowProdRatio Filter.atTop (nhds 2) := by
  let g : ℕ → ℝ := fun n ↦
    (((5 * ((n : ℝ) - 6)⁻¹ + 1) * (7 * ((n : ℝ) - 6)⁻¹ + 2)) *
      ((7 * ((n : ℝ) - 6)⁻¹ + 1) * (11 * ((n : ℝ) - 6)⁻¹ + 2) *
        (14 * ((n : ℝ) - 6)⁻¹ + 3) * (22 * ((n : ℝ) - 6)⁻¹ + 6))) /
      ((6 * ((n : ℝ) - 6)⁻¹ + 1) * (9 * ((n : ℝ) - 6)⁻¹ + 2) *
        (11 * ((n : ℝ) - 6)⁻¹ + 3)) ^ 2
  have hev : triRowProdRatio =ᶠ[Filter.atTop] g := by
    refine Filter.eventually_atTop.mpr ⟨7, fun n hn ↦ ?_⟩
    rw [triRowProdRatio_eq_of_six_le (by omega)]
    have hx_ne : (n : ℝ) - 6 ≠ 0 := by
      have : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    dsimp only [g]
    field_simp [hx_ne]
  rw [Filter.tendsto_congr' hev]
  have hx_top : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) - 6) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (-6) tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) - 6)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hx_top
  have hlin : ∀ a b : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ a * ((n : ℝ) - 6)⁻¹ + b) Filter.atTop (nhds b) := fun a b ↦ by
    simpa using (hinv.const_mul a).add_const b
  have hnum : Filter.Tendsto
      (fun n : ℕ ↦ ((5 * ((n : ℝ) - 6)⁻¹ + 1) * (7 * ((n : ℝ) - 6)⁻¹ + 2)) *
        ((7 * ((n : ℝ) - 6)⁻¹ + 1) * (11 * ((n : ℝ) - 6)⁻¹ + 2) *
          (14 * ((n : ℝ) - 6)⁻¹ + 3) * (22 * ((n : ℝ) - 6)⁻¹ + 6)))
      Filter.atTop (nhds ((1 * 2) * (1 * 2 * 3 * 6))) :=
    ((hlin 5 1).mul (hlin 7 2)).mul
      ((((hlin 7 1).mul (hlin 11 2)).mul (hlin 14 3)).mul (hlin 22 6))
  have hden : Filter.Tendsto
      (fun n : ℕ ↦ ((6 * ((n : ℝ) - 6)⁻¹ + 1) * (9 * ((n : ℝ) - 6)⁻¹ + 2) *
        (11 * ((n : ℝ) - 6)⁻¹ + 3)) ^ 2)
      Filter.atTop (nhds ((1 * 2 * 3) ^ 2)) :=
    (((hlin 6 1).mul (hlin 9 2)).mul (hlin 11 3)).pow 2
  have hquot : Filter.Tendsto g Filter.atTop
      (nhds (((1 * 2) * (1 * 2 * 3 * 6)) / ((1 * 2 * 3) ^ 2))) :=
    hnum.div hden (by norm_num)
  convert hquot using 2
  norm_num

/-- Factoring `scaledTriRowProd y n` into `(y / 2) ^ (n * (n + 1)) * triRowProd n`. -/
private lemma scaledTriRowProd_eq (y : ℝ) (n : ℕ) :
    scaledTriRowProd y n = (y / 2) ^ (n * (n + 1)) * triRowProd n := by
  simp_rw [scaledTriRowProd, scaledTriArray_def]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    show n + 1 + 1 - 1 = n + 1 by omega, ← pow_mul, triRowProd]

/-- Exact scaling relation $\phi^{(y)}_n = (y^2 / 4) \phi_n$ for `y ≠ 0` and `1 ≤ n`. -/
theorem scaledTriRowProdRatio_eq {y : ℝ} (hy : y ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    scaledTriRowProdRatio y n = (y ^ 2 / 4) * triRowProdRatio n := by
  rw [scaledTriRowProdRatio, scaledTriRowProd_eq, scaledTriRowProd_eq, scaledTriRowProd_eq,
    triRowProdRatio]
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1]
  have hexp : (n - 1) * n + (n + 1) * (n + 2) = 2 * (n * (n + 1)) + 2 := by
    zify [hn]
    ring
  have hy2 : y / 2 ≠ 0 := div_ne_zero hy two_ne_zero
  have hpow_ne : (y / 2) ^ (n * (n + 1)) ≠ 0 := pow_ne_zero _ hy2
  have hpow_combine : (y / 2) ^ ((n - 1) * n) * (y / 2) ^ ((n + 1) * (n + 2)) =
      ((y / 2) ^ (n * (n + 1))) ^ 2 * (y ^ 2 / 4) := by
    rw [← pow_add, hexp, pow_add, pow_mul', show (y / 2) ^ 2 = y ^ 2 / 4 by ring]
  calc ((y / 2) ^ ((n - 1) * n) * triRowProd (n - 1)) *
        ((y / 2) ^ ((n + 1) * (n + 2)) * triRowProd (n + 1)) /
        ((y / 2) ^ (n * (n + 1)) * triRowProd n) ^ 2
      = (((y / 2) ^ ((n - 1) * n) * (y / 2) ^ ((n + 1) * (n + 2))) *
          (triRowProd (n - 1) * triRowProd (n + 1))) /
          (((y / 2) ^ (n * (n + 1))) ^ 2 * (triRowProd n) ^ 2) := by ring
    _ = ((((y / 2) ^ (n * (n + 1))) ^ 2 * (y ^ 2 / 4)) *
          (triRowProd (n - 1) * triRowProd (n + 1))) /
          (((y / 2) ^ (n * (n + 1))) ^ 2 * (triRowProd n) ^ 2) := by rw [hpow_combine]
    _ = (y ^ 2 / 4) * (triRowProd (n - 1) * triRowProd (n + 1) / (triRowProd n) ^ 2) := by
          field_simp [hpow_ne]

/-- Asymptotic convergence of the scaled row-product ratio $\phi^{(y)}_n \to y^2 / 2$ as
$n \to \infty$ for every $y \ne 0$. -/
theorem tendsto_scaledTriRowProdRatio {y : ℝ} (hy : y ≠ 0) :
    Filter.Tendsto (scaledTriRowProdRatio y) Filter.atTop (nhds (y ^ 2 / 2)) := by
  have hev : scaledTriRowProdRatio y =ᶠ[Filter.atTop]
      fun n ↦ (y ^ 2 / 4) * triRowProdRatio n :=
    Filter.eventually_atTop.mpr ⟨1, fun _ hn ↦ scaledTriRowProdRatio_eq hy hn⟩
  rw [Filter.tendsto_congr' hev]
  convert tendsto_triRowProdRatio.const_mul (y ^ 2 / 4) using 2
  ring

/-- For the probability-normalized array $\mathcal{T}^{(1)}$, the row-product ratio satisfies
$\phi^{(1)}_n \to 1 / 2$ as $n \to \infty$. -/
theorem tendsto_probTriRowProdRatio :
    Filter.Tendsto (scaledTriRowProdRatio 1) Filter.atTop (nhds (1 / 2)) := by
  simpa using tendsto_scaledTriRowProdRatio one_ne_zero

/-- For $0 < y < \sqrt{2}$, the row-product sequence $\{S^{(y)}_n\}$ eventually satisfies
$\phi^{(y)}_n < 1$ (asymptotic log-concavity). -/
theorem eventually_scaledTriRowProdRatio_lt_one {y : ℝ} (hy0 : 0 < y) (hy2 : y < Real.sqrt 2) :
    ∀ᶠ n in Filter.atTop, scaledTriRowProdRatio y n < 1 := by
  have hsq : y ^ 2 < 2 := by
    have hmul : y * y < Real.sqrt 2 * Real.sqrt 2 := mul_self_lt_mul_self hy0.le hy2
    simpa [sq, Real.mul_self_sqrt zero_le_two] using hmul
  exact (tendsto_order.mp (tendsto_scaledTriRowProdRatio hy0.ne')).2 1 (by linarith)

/-- At the critical threshold $y = \sqrt{2}$, the row-product ratio satisfies
$\phi^{(\sqrt{2})}_n \to 1$ as $n \to \infty$. -/
theorem tendsto_scaledTriRowProdRatio_sqrt_two :
    Filter.Tendsto (scaledTriRowProdRatio (Real.sqrt 2)) Filter.atTop (nhds 1) := by
  have hne : Real.sqrt 2 ≠ 0 := by positivity
  simpa [Real.sq_sqrt zero_le_two] using tendsto_scaledTriRowProdRatio hne

end RowProducts

end Papers.arxiv_2608_03956
