module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augustine L. Mahu, Benoît F. Sehba, Cecilia
   D. Williams, "On some inequalities for weighted products and ratios of the sine function",
   arXiv:2607.26092 (v1), https://arxiv.org/abs/2607.26092. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Papers.arxiv_2607_26092.Preliminaries

/-!
# The Reflection-Substitution Method and General Weighted Sine Bounds

This module formalizes Section 3 (`\label{sec:method}`) of Mahu, Sehba, and Williams
(`arXiv:2607.26092v1`), developing the coordinatewise reflection-substitution method for weighted
products and weighted ratios of $\sin(\pi x_i)$:

1. **Reflection sets and upper weighted reflection means** (`\label{def:upper-reflection}`):
   for weights $\alpha_1, \dots, \alpha_n > 0$, points $x_1, \dots, x_n \in (0, 1)$, and a subset
   $E \subseteq \{0, \dots, n-1\}$, the selected angle $a_i$ equals $1 - x_i$ for $i \in E$ and
   $x_i$ for $i \notin E$, and the weighted reflection mean is
   $$M_E(\vec{x}) = \frac{1}{\alpha}\sum_{i=1}^n \alpha_i a_i =
     \frac{\sum_{i=1}^n \alpha_i x_i - \sum_{i \in E} \alpha_i(2x_i - 1)}{\alpha}.$$
2. **General upper bound for weighted sine products** (`\label{thm:upper-main}` and
   `\eqref{eq:prodineqsine}`): whenever $M_E(\vec{x}) \in (0, 1)$,
   $$\prod_{i=1}^n \sin^{\alpha_i}(\pi x_i) \le \sin^\alpha(\pi M_E(\vec{x})).$$
3. **Reflection pairs and lower weighted reflection means** (`\label{def:lower-reflection}`):
   splitting indices into $\mathcal{I} = \{0, \dots, k-1\}$ and $\mathcal{J} = \{k, \dots, n-1\}$
   with excess weight
   $\alpha = \sum_{i \in \mathcal{I}} \alpha_i - \sum_{j \in \mathcal{J}} \alpha_j > 0$
   and subsets $E \subseteq \mathcal{I}$, $F \subseteq \mathcal{J}$, the weighted reflection mean is
   $$M_{E,F}(\vec{x}) = \frac{\sum_{i \in \mathcal{I}} \alpha_i x_i -
     \sum_{i \in E} \alpha_i(2x_i - 1) - \sum_{j \in \mathcal{J}} \alpha_j x_j +
     \sum_{j \in F} \alpha_j(2x_j - 1)}{\alpha}.$$
4. **General lower bound for weighted sine ratios** (`\label{thm:lower-main}`, repaired for
   $k = 1$, plus proportional-splitting multi-numerator corollary): for $k = 1$ ($\mathcal{I} =
   \{0\}$, $\mathcal{J} = \{1, \dots, n-1\}$) and $M_{E,F}(\vec{x}) \in (0, 1)$,
   $$\sin^\alpha(\pi M_{E,F}(\vec{x})) \le
     \frac{\sin^{\alpha_1}(\pi x_1)}{\prod_{j=2}^n \sin^{\alpha_j}(\pi x_j)}.$$
5. **Complementary pairing and $2^{n-1}$ distinct bounds** (`\label{rmk:counting}`):
   replacing $E$ by $\mathcal{N} \setminus E$ (resp. $(E, F)$ by
   $(\mathcal{I} \setminus E, \mathcal{J} \setminus F)$) maps $M$ to $1 - M$, pairing the $2^n$
   reflection choices into $2^{n-1}$ complementary pairs of equal sine value.

## Main declarations

- `Papers.«arxiv-2607.26092».selectedAngle`,
  `Papers.«arxiv-2607.26092».upperReflectionMean`,
  `Papers.«arxiv-2607.26092».upperReflectionMean_eq_sub`,
  `Papers.«arxiv-2607.26092».upperReflectionMean_mem_Ioo`: reflection sets and weighted means
  (`\label{def:upper-reflection}`).
- `Papers.«arxiv-2607.26092».prod_sin_pi_rpow_le_upperReflectionMean`,
  `Papers.«arxiv-2607.26092».prod_sin_rpow_le_sin_weighted_sum`: general upper bound for weighted
  sine products (`\label{thm:upper-main}`) and classical sine-concavity inequality
  (`\eqref{eq:prodineqsine}`).
- `Papers.«arxiv-2607.26092».numIndices`, `Papers.«arxiv-2607.26092».denIndices`,
  `Papers.«arxiv-2607.26092».lowerExcessWeight`,
  `Papers.«arxiv-2607.26092».lowerReflectionMean`,
  `Papers.«arxiv-2607.26092».lowerReflectionMean_eq_sub`: reflection pairs and lower weighted
  reflection means (`\label{def:lower-reflection}`).
- `Papers.«arxiv-2607.26092».lowerReflectionMean_rpow_le_div_prod_sin_pi`,
  `Papers.«arxiv-2607.26092».prod_lowerReflectionMean_rpow_le_div_prod_sin_pi`: repaired $k = 1$
  lower bound (`\label{thm:lower-main}`) and proportional-splitting extension for $1 \le k < n$.
- `Papers.«arxiv-2607.26092».upperReflectionMean_compl`,
  `Papers.«arxiv-2607.26092».sin_pi_upperReflectionMean_compl`,
  `Papers.«arxiv-2607.26092».lowerReflectionMean_compl`,
  `Papers.«arxiv-2607.26092».sin_pi_lowerReflectionMean_compl`,
  `Papers.«arxiv-2607.26092».card_reflectionSets_notMem_zero`: complementary reflection pairing
  (`\label{rmk:counting}`).

## Source correspondence

- `\label{def:upper-reflection}` (`\eqref{eq:Mdef}`): `selectedAngle`, `upperReflectionMean`,
  `upperReflectionMean_eq_sub`.
- `\label{thm:upper-main}` (`\eqref{eq:upperbound}`): `prod_sin_pi_rpow_le_upperReflectionMean`.
- `\eqref{eq:prodineqsine}`: `prod_sin_rpow_le_sin_weighted_sum`.
- `\label{def:lower-reflection}` (`\eqref{eq:MEFdef}`): `numIndices`, `denIndices`,
  `lowerExcessWeight`, `lowerReflectionMean`, `lowerReflectionMean_eq_sub`.
- `\label{thm:lower-main}` (`\eqref{eq:genineq}`): `lowerReflectionMean_rpow_le_div_prod_sin_pi`.
- `\label{rmk:counting}`: `upperReflectionMean_compl`, `sin_pi_upperReflectionMean_compl`,
  `lowerReflectionMean_compl`, `sin_pi_lowerReflectionMean_compl`,
  `card_reflectionSets_notMem_zero`.
-/

@[expose] public section

namespace Papers.arxiv_2607_26092

open MeasureTheory Set
open scoped BigOperators

/-! ### Reflection Sets and Upper Weighted Means -/

section UpperReflection

/-- Angle selected at coordinate `i` by a reflection set `E`: `1 - x i` if `i ∈ E`, and `x i`
otherwise (`\label{def:upper-reflection}`). -/
noncomputable def selectedAngle {n : ℕ} (E : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i ∈ E then 1 - x i else x i

/-- Definitional unfolding of `selectedAngle`. -/
theorem selectedAngle_def {n : ℕ} (E : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    selectedAngle E x i = if i ∈ E then 1 - x i else x i := rfl

@[simp]
theorem selectedAngle_of_mem {n : ℕ} {E : Finset (Fin n)} {x : Fin n → ℝ} {i : Fin n}
    (hi : i ∈ E) : selectedAngle E x i = 1 - x i := by
  simp only [selectedAngle_def, hi, ↓reduceIte]

@[simp]
theorem selectedAngle_of_notMem {n : ℕ} {E : Finset (Fin n)} {x : Fin n → ℝ} {i : Fin n}
    (hi : i ∉ E) : selectedAngle E x i = x i := by
  simp only [selectedAngle_def, hi, ↓reduceIte]

theorem selectedAngle_empty {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    selectedAngle ∅ x i = x i :=
  selectedAngle_of_notMem (Finset.notMem_empty i)

/-- Every selected angle lies in `(0, 1)` when `x i ∈ (0, 1)`. -/
theorem selectedAngle_mem_Ioo {n : ℕ} (E : Finset (Fin n)) {x : Fin n → ℝ} {i : Fin n}
    (hx : x i ∈ Ioo 0 1) : selectedAngle E x i ∈ Ioo 0 1 := by
  by_cases hi : i ∈ E
  · rw [selectedAngle_of_mem hi]
    exact ⟨sub_pos.mpr hx.2, sub_lt_self 1 hx.1⟩
  · rw [selectedAngle_of_notMem hi]
    exact hx

/-- Complementing the reflection set replaces each selected angle `a_i` by `1 - a_i`. -/
theorem selectedAngle_compl {n : ℕ} (E : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    selectedAngle (Finset.univ \ E) x i = 1 - selectedAngle E x i := by
  by_cases hi : i ∈ E
  · have hnot : i ∉ Finset.univ \ E := by simp [hi]
    rw [selectedAngle_of_notMem hnot, selectedAngle_of_mem hi]
    ring
  · have hmem : i ∈ Finset.univ \ E := by simp [hi]
    rw [selectedAngle_of_mem hmem, selectedAngle_of_notMem hi]

/-- Each selected angle equals either `x i` or `1 - x i`. -/
theorem selectedAngle_eq_or {n : ℕ} (E : Finset (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    selectedAngle E x i = x i ∨ selectedAngle E x i = 1 - x i := by
  by_cases hi : i ∈ E
  · exact Or.inr (selectedAngle_of_mem hi)
  · exact Or.inl (selectedAngle_of_notMem hi)

/-- Weighted reflection mean `M_E(x) = (1 / α) * ∑ i, α i * a i`
(`\label{def:upper-reflection}`). -/
noncomputable def upperReflectionMean {n : ℕ} (α : Fin n → ℝ) (E : Finset (Fin n))
    (x : Fin n → ℝ) : ℝ :=
  (∑ i, α i * selectedAngle E x i) / (∑ i, α i)

/-- Definitional unfolding of `upperReflectionMean`. -/
theorem upperReflectionMean_def {n : ℕ} (α : Fin n → ℝ) (E : Finset (Fin n)) (x : Fin n → ℝ) :
    upperReflectionMean α E x = (∑ i, α i * selectedAngle E x i) / (∑ i, α i) := rfl

/-- Expanded formula `\eqref{eq:Mdef}` for the weighted reflection mean:
`M_E(x) = (∑ i, α i * x i - ∑ i ∈ E, α i * (2 * x i - 1)) / (∑ i, α i)`. -/
theorem upperReflectionMean_eq_sub {n : ℕ} (α : Fin n → ℝ) (E : Finset (Fin n)) (x : Fin n → ℝ) :
    upperReflectionMean α E x =
      ((∑ i, α i * x i) - ∑ i ∈ E, α i * (2 * x i - 1)) / (∑ i, α i) := by
  rw [upperReflectionMean_def]
  congr 1
  rw [eq_sub_iff_add_eq, ← Finset.sum_sdiff (Finset.subset_univ E)]
  have h1 : ∑ i ∈ Finset.univ \ E, α i * selectedAngle E x i =
      ∑ i ∈ Finset.univ \ E, α i * x i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [selectedAngle_of_notMem (Finset.mem_sdiff.mp hi).2]
  have h2 : ∑ i ∈ E, α i * selectedAngle E x i = ∑ i ∈ E, α i * (1 - x i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [selectedAngle_of_mem hi]
  rw [h1, h2, ← Finset.sum_sdiff (Finset.subset_univ E), add_comm (∑ i ∈ Finset.univ \ E, _),
    add_right_comm, add_comm _ (∑ i ∈ Finset.univ \ E, _), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Complementing `E` sends `M_E(x)` to `1 - M_E(x)` (`\label{rmk:counting}`). -/
theorem upperReflectionMean_compl {n : ℕ} {α : Fin n → ℝ} (hα : ∑ i, α i ≠ 0)
    (E : Finset (Fin n)) (x : Fin n → ℝ) :
    upperReflectionMean α (Finset.univ \ E) x = 1 - upperReflectionMean α E x := by
  rw [upperReflectionMean_def, upperReflectionMean_def, one_sub_div hα]
  congr 1
  have hsum :
      (∑ i, α i * selectedAngle (Finset.univ \ E) x i) + (∑ i, α i * selectedAngle E x i) =
        ∑ i, α i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [selectedAngle_compl]
    ring
  linarith

/-- Complementary reflection sets yield the same sine value
`sin(π * M_{N \ E}(x)) = sin(π * M_E(x))` (`\label{rmk:counting}`). -/
theorem sin_pi_upperReflectionMean_compl {n : ℕ} {α : Fin n → ℝ} (hα : ∑ i, α i ≠ 0)
    (E : Finset (Fin n)) (x : Fin n → ℝ) :
    Real.sin (Real.pi * upperReflectionMean α (Finset.univ \ E) x) =
      Real.sin (Real.pi * upperReflectionMean α E x) := by
  rw [upperReflectionMean_compl hα, mul_sub, mul_one, Real.sin_pi_sub]

/-- For `n > 0`, positive weights `α i > 0`, and `x i ∈ (0, 1)`, the weighted reflection mean
automatically lies in `(0, 1)`. -/
theorem upperReflectionMean_mem_Ioo {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    (E : Finset (Fin n)) {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Ioo 0 1) :
    upperReflectionMean α E x ∈ Ioo 0 1 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hA : 0 < ∑ i : Fin n, α i := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  rw [upperReflectionMean_def]
  refine ⟨div_pos ?_ hA, (div_lt_one hA).mpr ?_⟩
  · refine Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty
    exact mul_pos (hα i) (selectedAngle_mem_Ioo E (hx i)).1
  · refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ ?_
    exact mul_lt_of_lt_one_right (hα i) (selectedAngle_mem_Ioo E (hx i)).2

/-- Among the `2 ^ n` subsets of `Fin n` (`n ≥ 1`), exactly `2 ^ (n - 1)` omit `0`, forming a
canonical system of representatives for the complementary pairs `{E, N \ E}`
(`\label{rmk:counting}`). -/
theorem card_reflectionSets_notMem_zero {n : ℕ} (hn : 0 < n) :
    (Finset.univ.filter (fun E : Finset (Fin n) ↦ (⟨0, hn⟩ : Fin n) ∉ E)).card = 2 ^ (n - 1) := by
  let z : Fin n := ⟨0, hn⟩
  have heq :
      Finset.univ.filter (fun E : Finset (Fin n) ↦ z ∉ E) =
        (Finset.univ.erase z).powerset := by
    ext E
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powerset,
      Finset.subset_erase, Finset.subset_univ]
  rw [heq, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ z),
    Finset.card_univ, Fintype.card_fin]

end UpperReflection

/-! ### General Upper Bound for Weighted Sine Products -/

section UpperMainTheorem

private lemma sin_pi_pos_of_mem_Ioo {u : ℝ} (hu : u ∈ Ioo 0 1) :
    0 < Real.sin (Real.pi * u) :=
  Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hu.1) (mul_lt_of_lt_one_right Real.pi_pos hu.2)

private lemma integrableOn_Ioo_beta_refl {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (-a)) (Ioo 0 1) volume :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).1
    (intervalIntegrable_beta_refl ha0 ha1)

private lemma integrable_piecewise_Ioo {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioo 0 1) volume) :
    Integrable (fun t : ℝ ↦ if t ∈ Ioo (0 : ℝ) 1 then g t else 1)
      (volume.restrict (Ioo 0 1)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  have hcongr :
      (fun t : ℝ ↦ if t ∈ Ioo (0 : ℝ) 1 then g t else 1) =
        (Ioo (0 : ℝ) 1).indicator g + (Ioo (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
    ext t
    rw [Pi.add_apply]
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · simp only [ht, ↓reduceIte, Set.indicator_of_mem,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr ht), add_zero]
    · rw [ite_eq_right (fun h ↦ absurd h ht), Set.indicator_of_notMem ht,
        Set.indicator_of_mem (Set.mem_compl ht), zero_add]
  rw [hcongr]
  exact (hg.integrable_indicator measurableSet_Ioo).integrableOn.add
    ((integrable_const (μ := volume.restrict (Ioo (0 : ℝ) 1)) (1 : ℝ)).indicator
      measurableSet_Ioo.compl)

private lemma setIntegral_Ioo_beta_refl {x a : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (ha : a = x ∨ a = 1 - x) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (-a) = Real.pi / Real.sin (Real.pi * x) := by
  rw [integral_Ioc_eq_integral_Ioo.symm, ← intervalIntegral.integral_of_le zero_le_one]
  exact integral_beta_refl_eq_pi_div_sin hx0 hx1 ha

private lemma prod_rpow_of_nonneg' {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma rpow_sum_of_pos' {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a) (w : ι → ℝ) :
    a ^ (∑ i ∈ s, w i) = ∏ i ∈ s, a ^ w i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, Real.rpow_add ha, ih]

/-- **Main upper bound theorem for weighted sine products** (`\label{thm:upper-main}`):
for positive weights `α i > 0`, angles `x i ∈ (0, 1)`, and any reflection set `E` with
`0 < M_E(x) < 1`,
`∏ i, sin(π * x i) ^ α i ≤ sin(π * M_E(x)) ^ (∑ i, α i)`. -/
theorem prod_sin_pi_rpow_le_upperReflectionMean {n : ℕ} {α : Fin n → ℝ} (hα : ∀ i, 0 < α i)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Ioo 0 1) (E : Finset (Fin n))
    (hM : upperReflectionMean α E x ∈ Ioo 0 1) :
    ∏ i, Real.sin (Real.pi * x i) ^ α i ≤
      Real.sin (Real.pi * upperReflectionMean α E x) ^ (∑ i, α i) := by
  have hn : 0 < n := by
    by_contra! h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
    subst hn0
    have hM0 : upperReflectionMean α E x = 0 := by simp [upperReflectionMean_def]
    linarith [hM.1]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set A : ℝ := ∑ i : Fin n, α i
  have hA : 0 < A := Finset.sum_pos (fun i _ ↦ hα i) Finset.univ_nonempty
  set M : ℝ := upperReflectionMean α E x
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with hn1 | hn2
  · have hn_eq : n = 1 := hn1.symm
    subst hn_eq
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
      ext i
      fin_cases i
      simp
    have hA_eq : A = α 0 := by simp [A]
    have hM_eq : M = selectedAngle E x 0 := by
      simp [M, upperReflectionMean_def, (hα 0).ne']
    rw [huniv, Finset.prod_singleton, hA_eq, hM_eq]
    rcases selectedAngle_eq_or E x 0 with h0 | h1
    · rw [h0]
    · rw [h1, mul_sub, mul_one, Real.sin_pi_sub]
  · let p : Fin n → ℝ := fun i ↦ A / α i
    have hp_gt : ∀ i : Fin n, 1 < p i := by
      intro i
      rw [one_lt_div (hα i)]
      have herase_nonempty : (Finset.univ.erase i).Nonempty := by
        obtain ⟨j, hj⟩ : ∃ j : Fin n, j ≠ i := by
          by_cases hi0 : i = ⟨0, hn⟩
          · exact ⟨⟨1, hn2⟩, fun h ↦ by simp [hi0] at h⟩
          · exact ⟨⟨0, hn⟩, Ne.symm hi0⟩
        exact ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩
      have herase_pos : 0 < ∑ j ∈ Finset.univ.erase i, α j :=
        Finset.sum_pos (fun j _ ↦ hα j) herase_nonempty
      have hsplit := Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)
      linarith
    have hp_sum : ∑ i : Fin n, 1 / p i = 1 := by
      have hterm : ∀ i : Fin n, 1 / p i = α i / A := fun i ↦ by
        simp only [p, one_div, inv_div]
      simp_rw [hterm, ← Finset.sum_div]
      exact div_self hA.ne'
    let a : Fin n → ℝ := fun i ↦ selectedAngle E x i
    have ha_Ioo : ∀ i, a i ∈ Ioo 0 1 := fun i ↦ selectedAngle_mem_Ioo E (hx i)
    let μ : Measure ℝ := volume.restrict (Ioo 0 1)
    let f : Fin n → ℝ → ℝ := fun i t ↦
      if t ∈ Ioo (0 : ℝ) 1 then (t ^ (a i - 1) * (1 - t) ^ (-a i)) ^ (1 / p i) else 1
    have hf_meas : ∀ i, Measurable (f i) := by
      intro i
      refine Measurable.ite measurableSet_Ioo ?_ measurable_const
      exact ((measurable_id.pow_const _).mul
        ((measurable_const.sub measurable_id).pow_const _)).pow_const _
    have hf_pos : ∀ i t, 0 < f i t := by
      intro i t
      dsimp only [f]
      split_ifs with ht
      · exact Real.rpow_pos_of_pos
          (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)) _
      · exact zero_lt_one
    have hf_int : ∀ i, Integrable (fun t ↦ f i t ^ p i) μ := by
      intro i
      have hfun : (fun t ↦ f i t ^ p i) =
          (fun t ↦ if t ∈ Ioo (0 : ℝ) 1 then t ^ (a i - 1) * (1 - t) ^ (-a i) else 1) := by
        ext t
        dsimp only [f]
        by_cases ht : t ∈ Ioo (0 : ℝ) 1
        · simp only [ht, ↓reduceIte]
          rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg ht.1.le _)
            (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)),
            one_div_mul_cancel (zero_lt_one.trans (hp_gt i)).ne', Real.rpow_one]
        · simp only [ht, ↓reduceIte, Real.one_rpow]
      rw [hfun]
      exact integrable_piecewise_Ioo (integrableOn_Ioo_beta_refl (ha_Ioo i).1 (ha_Ioo i).2)
    have hholder := integral_prod_le_prod_integral_rpow Finset.univ
      (fun i _ ↦ hf_meas i) (fun i _ t ↦ hf_pos i t) (fun i _ ↦ hp_gt i) hp_sum
      (fun i _ ↦ hf_int i)
    have hprod_eq :
        ∫ t, ∏ i, f i t ∂μ = ∫ t in Ioo (0 : ℝ) 1, t ^ (M - 1) * (1 - t) ^ (-M) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have hterm : ∀ i,
          f i t = t ^ ((a i - 1) * (1 / p i)) * (1 - t) ^ ((-a i) * (1 / p i)) := by
        intro i
        dsimp only [f]
        simp only [ht, ↓reduceIte]
        rw [Real.mul_rpow (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _),
          ← Real.rpow_mul ht.1.le, ← Real.rpow_mul h1t.le]
      simp_rw [hterm, Finset.prod_mul_distrib,
        ← Real.rpow_sum_of_pos ht.1, ← Real.rpow_sum_of_pos h1t]
      congr 2
      · have hsum1 : ∑ i : Fin n, (a i - 1) * (1 / p i) = M - 1 := by
          have hexp : ∀ i : Fin n, (a i - 1) * (1 / p i) = (α i * a i) / A - α i / A := by
            intro i
            simp only [p]
            field_simp [hA.ne', (hα i).ne']
          have hAA : (∑ i : Fin n, α i) / A = 1 := div_self hA.ne'
          rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_sub_distrib,
            ← Finset.sum_div, ← Finset.sum_div, hAA]
          rfl
        exact hsum1
      · have hsum2 : ∑ i : Fin n, (-a i) * (1 / p i) = -M := by
          have hexp : ∀ i : Fin n, (-a i) * (1 / p i) = -((α i * a i) / A) := by
            intro i
            simp only [p]
            field_simp [hA.ne', (hα i).ne']
          rw [Finset.sum_congr rfl fun i _ ↦ hexp i, Finset.sum_neg_distrib, ← Finset.sum_div]
          rfl
        exact hsum2
    have hfactor_eq : ∀ i : Fin n,
        ∫ t, f i t ^ p i ∂μ = Real.pi / Real.sin (Real.pi * x i) := by
      intro i
      have hcongr : ∫ t, f i t ^ p i ∂μ =
          ∫ t in Ioo (0 : ℝ) 1, t ^ (a i - 1) * (1 - t) ^ (-a i) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        dsimp only [f]
        simp only [ht, ↓reduceIte]
        rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)),
          one_div_mul_cancel (zero_lt_one.trans (hp_gt i)).ne', Real.rpow_one]
      rw [hcongr]
      exact setIntegral_Ioo_beta_refl (hx i).1 (hx i).2 (selectedAngle_eq_or E x i)
    rw [hprod_eq, setIntegral_Ioo_beta_refl hM.1 hM.2 (Or.inl rfl)] at hholder
    simp_rw [hfactor_eq] at hholder
    have hsinM_pos : 0 < Real.sin (Real.pi * M) := sin_pi_pos_of_mem_Ioo hM
    have hsinx_pos : ∀ i, 0 < Real.sin (Real.pi * x i) := fun i ↦ sin_pi_pos_of_mem_Ioo (hx i)
    have hpow := Real.rpow_le_rpow (div_nonneg Real.pi_pos.le hsinM_pos.le) hholder hA.le
    rw [Real.div_rpow Real.pi_pos.le hsinM_pos.le,
      prod_rpow_of_nonneg' Finset.univ
        (fun i _ ↦ Real.rpow_nonneg (div_nonneg Real.pi_pos.le (hsinx_pos i).le) _) A] at hpow
    have hrhs_simpl :
        ∏ i : Fin n, ((Real.pi / Real.sin (Real.pi * x i)) ^ (1 / p i)) ^ A =
          Real.pi ^ A / ∏ i : Fin n, Real.sin (Real.pi * x i) ^ α i := by
      have hterm : ∀ i : Fin n,
          ((Real.pi / Real.sin (Real.pi * x i)) ^ (1 / p i)) ^ A =
            Real.pi ^ α i / Real.sin (Real.pi * x i) ^ α i := by
        intro i
        rw [← Real.rpow_mul (div_nonneg Real.pi_pos.le (hsinx_pos i).le),
          Real.div_rpow Real.pi_pos.le (hsinx_pos i).le]
        congr 2 <;> · simp only [p]; field_simp [hA.ne', (hα i).ne']
      simp_rw [hterm, Finset.prod_div_distrib, ← rpow_sum_of_pos' Finset.univ Real.pi_pos α]
      rfl
    rw [hrhs_simpl] at hpow
    have hpiA_pos : 0 < Real.pi ^ A := Real.rpow_pos_of_pos Real.pi_pos A
    have hprod_sin_pos : 0 < ∏ i : Fin n, Real.sin (Real.pi * x i) ^ α i :=
      Finset.prod_pos fun i _ ↦ Real.rpow_pos_of_pos (hsinx_pos i) (α i)
    have hsinMA_pos : 0 < Real.sin (Real.pi * M) ^ A := Real.rpow_pos_of_pos hsinM_pos A
    rw [div_le_div_iff₀ hsinMA_pos hprod_sin_pos] at hpow
    exact le_of_mul_le_mul_left hpow hpiA_pos

/-- **Classical sine-concavity inequality** (`\eqref{eq:prodineqsine}`): for `θ i ∈ (0, π)` and
`α i > 0` (`n ≥ 1`), `∏ i, sin(θ i) ^ α i ≤ sin(∑ i, (α i / α) * θ i) ^ α` where
`α = ∑ i, α i`. -/
theorem prod_sin_rpow_le_sin_weighted_sum {n : ℕ} (hn : 0 < n) {α : Fin n → ℝ}
    (hα : ∀ i, 0 < α i) {θ : Fin n → ℝ} (hθ : ∀ i, θ i ∈ Ioo 0 Real.pi) :
    ∏ i, Real.sin (θ i) ^ α i ≤
      Real.sin (∑ i, (α i / (∑ j, α j)) * θ i) ^ (∑ j, α j) := by
  let x : Fin n → ℝ := fun i ↦ θ i / Real.pi
  have hx : ∀ i, x i ∈ Ioo 0 1 := fun i ↦
    ⟨div_pos (hθ i).1 Real.pi_pos, (div_lt_one Real.pi_pos).mpr (hθ i).2⟩
  have hM : upperReflectionMean α ∅ x ∈ Ioo 0 1 := upperReflectionMean_mem_Ioo hn hα ∅ hx
  have hmain := prod_sin_pi_rpow_le_upperReflectionMean hα hx ∅ hM
  have hlhs : ∏ i, Real.sin (Real.pi * x i) ^ α i = ∏ i, Real.sin (θ i) ^ α i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [x, mul_div_cancel₀ _ Real.pi_pos.ne']
  have harg : Real.pi * upperReflectionMean α ∅ x = ∑ i, (α i / (∑ j, α j)) * θ i := by
    rw [upperReflectionMean_def]
    simp only [selectedAngle_empty, x, mul_div_assoc', Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [Real.pi_pos.ne']
  rwa [hlhs, harg] at hmain

end UpperMainTheorem

/-! ### Reflection Pairs and Lower Bound for Weighted Sine Ratios -/

section LowerReflection

/-- Numerator index set `I = {0, ..., k - 1}` inside `Fin n` (`\label{def:lower-reflection}`). -/
def numIndices (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ i.val < k)

/-- Denominator index set `J = {k, ..., n - 1}` inside `Fin n` (`\label{def:lower-reflection}`). -/
def denIndices (n k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ k ≤ i.val)

/-- Definitional unfolding of `numIndices`. -/
theorem numIndices_def (n k : ℕ) :
    numIndices n k = Finset.univ.filter (fun i ↦ i.val < k) := rfl

/-- Definitional unfolding of `denIndices`. -/
theorem denIndices_def (n k : ℕ) :
    denIndices n k = Finset.univ.filter (fun i ↦ k ≤ i.val) := rfl

/-- For `k = 1` and `n > 0`, `numIndices n 1` is the singleton `{0}`. -/
theorem numIndices_one_eq_singleton {n : ℕ} (hn : 0 < n) :
    numIndices n 1 = {⟨0, hn⟩} := by
  ext i
  simp only [numIndices_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    Fin.ext_iff]
  omega

/-- For `k = 1` and `n > 0`, `denIndices n 1` is `univ.erase 0`. -/
theorem denIndices_one_eq_erase {n : ℕ} (hn : 0 < n) :
    denIndices n 1 = Finset.univ.erase ⟨0, hn⟩ := by
  ext ⟨val, hval⟩
  simp only [denIndices_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
    ne_eq, and_true]
  constructor
  · intro h1 h0
    have hv : val = 0 := congrArg Fin.val h0
    omega
  · intro h0
    have hv : val ≠ 0 := fun h ↦ h0 (Fin.ext h)
    omega

/-- Excess weight `α = ∑ i ∈ I, α i - ∑ j ∈ J, α j` (`\label{def:lower-reflection}`). -/
noncomputable def lowerExcessWeight {n : ℕ} (α : Fin n → ℝ) (k : ℕ) : ℝ :=
  (∑ i ∈ numIndices n k, α i) - (∑ j ∈ denIndices n k, α j)

/-- Definitional unfolding of `lowerExcessWeight`. -/
theorem lowerExcessWeight_def {n : ℕ} (α : Fin n → ℝ) (k : ℕ) :
    lowerExcessWeight α k = (∑ i ∈ numIndices n k, α i) - (∑ j ∈ denIndices n k, α j) := rfl

/-- Weighted reflection mean `M_{E,F}(x)` associated with a reflection pair `(E, F)`
(`\label{def:lower-reflection}`). -/
noncomputable def lowerReflectionMean {n : ℕ} (α : Fin n → ℝ) (k : ℕ)
    (E F : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  ((∑ i ∈ numIndices n k, α i * selectedAngle E x i) -
    (∑ j ∈ denIndices n k, α j * selectedAngle F x j)) / lowerExcessWeight α k

/-- Definitional unfolding of `lowerReflectionMean`. -/
theorem lowerReflectionMean_def {n : ℕ} (α : Fin n → ℝ) (k : ℕ)
    (E F : Finset (Fin n)) (x : Fin n → ℝ) :
    lowerReflectionMean α k E F x =
      ((∑ i ∈ numIndices n k, α i * selectedAngle E x i) -
        (∑ j ∈ denIndices n k, α j * selectedAngle F x j)) / lowerExcessWeight α k := rfl

private lemma sum_selectedAngle_subset {n : ℕ} (α : Fin n → ℝ) {S T : Finset (Fin n)}
    (hST : S ⊆ T) (x : Fin n → ℝ) :
    ∑ i ∈ T, α i * selectedAngle S x i =
      (∑ i ∈ T, α i * x i) - ∑ i ∈ S, α i * (2 * x i - 1) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_sdiff hST]
  have h1 : ∑ i ∈ T \ S, α i * selectedAngle S x i = ∑ i ∈ T \ S, α i * x i := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [selectedAngle_of_notMem (Finset.mem_sdiff.mp hi).2]
  have h2 : ∑ i ∈ S, α i * selectedAngle S x i = ∑ i ∈ S, α i * (1 - x i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [selectedAngle_of_mem hi]
  rw [h1, h2, ← Finset.sum_sdiff hST, add_comm (∑ i ∈ T \ S, _),
    add_right_comm, add_comm _ (∑ i ∈ T \ S, _), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Expanded formula `\eqref{eq:MEFdef}` for `M_{E,F}(x)` when `E ⊆ I` and `F ⊆ J`. -/
theorem lowerReflectionMean_eq_sub {n : ℕ} (α : Fin n → ℝ) (k : ℕ) {E F : Finset (Fin n)}
    (hE : E ⊆ numIndices n k) (hF : F ⊆ denIndices n k) (x : Fin n → ℝ) :
    lowerReflectionMean α k E F x =
      ((∑ i ∈ numIndices n k, α i * x i) - (∑ i ∈ E, α i * (2 * x i - 1)) -
        (∑ j ∈ denIndices n k, α j * x j) + (∑ j ∈ F, α j * (2 * x j - 1))) /
        lowerExcessWeight α k := by
  rw [lowerReflectionMean_def, sum_selectedAngle_subset α hE x, sum_selectedAngle_subset α hF x]
  congr 1
  ring

/-- Complementing `(E, F)` to `(I \ E, J \ F)` sends `M_{E,F}(x)` to `1 - M_{E,F}(x)`
(`\label{rmk:counting}`). -/
theorem lowerReflectionMean_compl {n : ℕ} {α : Fin n → ℝ} {k : ℕ}
    (hα : lowerExcessWeight α k ≠ 0) (E F : Finset (Fin n)) (x : Fin n → ℝ) :
    lowerReflectionMean α k (numIndices n k \ E) (denIndices n k \ F) x =
      1 - lowerReflectionMean α k E F x := by
  rw [lowerReflectionMean_def, lowerReflectionMean_def, one_sub_div hα]
  congr 1
  have hnum :
      (∑ i ∈ numIndices n k, α i * selectedAngle (numIndices n k \ E) x i) +
        (∑ i ∈ numIndices n k, α i * selectedAngle E x i) =
        ∑ i ∈ numIndices n k, α i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    by_cases hmem : i ∈ E
    · have hnot : i ∉ numIndices n k \ E := by simp [hmem]
      rw [selectedAngle_of_notMem hnot, selectedAngle_of_mem hmem]
      ring
    · have hmem' : i ∈ numIndices n k \ E := Finset.mem_sdiff.mpr ⟨hi, hmem⟩
      rw [selectedAngle_of_mem hmem', selectedAngle_of_notMem hmem]
      ring
  have hden :
      (∑ j ∈ denIndices n k, α j * selectedAngle (denIndices n k \ F) x j) +
        (∑ j ∈ denIndices n k, α j * selectedAngle F x j) =
        ∑ j ∈ denIndices n k, α j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    by_cases hmem : j ∈ F
    · have hnot : j ∉ denIndices n k \ F := by simp [hmem]
      rw [selectedAngle_of_notMem hnot, selectedAngle_of_mem hmem]
      ring
    · have hmem' : j ∈ denIndices n k \ F := Finset.mem_sdiff.mpr ⟨hj, hmem⟩
      rw [selectedAngle_of_mem hmem', selectedAngle_of_notMem hmem]
      ring
  rw [lowerExcessWeight_def]
  linarith

/-- Complementary reflection pairs yield the same sine value (`\label{rmk:counting}`). -/
theorem sin_pi_lowerReflectionMean_compl {n : ℕ} {α : Fin n → ℝ} {k : ℕ}
    (hα : lowerExcessWeight α k ≠ 0) (E F : Finset (Fin n)) (x : Fin n → ℝ) :
    Real.sin (Real.pi * lowerReflectionMean α k (numIndices n k \ E) (denIndices n k \ F) x) =
      Real.sin (Real.pi * lowerReflectionMean α k E F x) := by
  rw [lowerReflectionMean_compl hα, mul_sub, mul_one, Real.sin_pi_sub]

/-- **Main lower bound theorem for weighted sine ratios** (`\label{thm:lower-main}`, repaired for
`k = 1`): for `n ≥ 2`, positive weights `α i > 0` with `α₀ - ∑_{j=1}^{n-1} α_j > 0`,
`x i ∈ (0, 1)`, and any reflection pair `(E, F)` with `0 < M_{E,F}(x) < 1`,
`sin(π * M_{E,F}(x)) ^ α ≤ sin(π * x₀) ^ α₀ / ∏_{j=1}^{n-1} sin(π * x_j) ^ α_j`. -/
theorem lowerReflectionMean_rpow_le_div_prod_sin_pi {n : ℕ} (hn : 2 ≤ n)
    {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hα_pos : 0 < lowerExcessWeight α 1)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Ioo 0 1) {E F : Finset (Fin n)}
    (hM : lowerReflectionMean α 1 E F x ∈ Ioo 0 1) :
    Real.sin (Real.pi * lowerReflectionMean α 1 E F x) ^ lowerExcessWeight α 1 ≤
      (∏ i ∈ numIndices n 1, Real.sin (Real.pi * x i) ^ α i) /
        (∏ j ∈ denIndices n 1, Real.sin (Real.pi * x j) ^ α j) := by
  have hn0 : 0 < n := by omega
  let i₀ : Fin n := ⟨0, hn0⟩
  have hnum : numIndices n 1 = {i₀} := numIndices_one_eq_singleton hn0
  have hden : denIndices n 1 = Finset.univ.erase i₀ := denIndices_one_eq_erase hn0
  set A : ℝ := lowerExcessWeight α 1
  have hA_eq : A = α i₀ - ∑ j ∈ Finset.univ.erase i₀, α j := by
    change lowerExcessWeight α 1 = _
    rw [lowerExcessWeight_def, hnum, hden, Finset.sum_singleton]
  have herase_nonempty : (Finset.univ.erase i₀).Nonempty := by
    refine ⟨⟨1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩⟩
    simp [i₀] at h
  have herase_pos : 0 < ∑ j ∈ Finset.univ.erase i₀, α j :=
    Finset.sum_pos (fun j _ ↦ hα j) herase_nonempty
  have hA_lt : A < α i₀ := by linarith
  set M : ℝ := lowerReflectionMean α 1 E F x
  let p : Fin n → ℝ := fun i ↦ if i = i₀ then A / α i₀ else -(A / α i)
  have hp_i₀ : 0 < p i₀ ∧ p i₀ < 1 := by
    simp only [p, ite_true]
    exact ⟨div_pos hα_pos (hα i₀), (div_lt_one (hα i₀)).mpr hA_lt⟩
  have hp_neg : ∀ i ∈ (Finset.univ : Finset (Fin n)), i ≠ i₀ → p i < 0 := by
    intro i _ hi
    dsimp only [p]
    simp only [hi, ↓reduceIte]
    exact neg_lt_zero.mpr (div_pos hα_pos (hα i))
  have hp_ne : ∀ i : Fin n, p i ≠ 0 := by
    intro i
    by_cases hi : i = i₀
    · rw [hi]; exact hp_i₀.1.ne'
    · exact (hp_neg i (Finset.mem_univ i) hi).ne
  have hp_sum : ∑ i ∈ (Finset.univ : Finset (Fin n)), 1 / p i = 1 := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ 1 / p i) (Finset.mem_univ i₀)]
    have h1 : 1 / p i₀ = α i₀ / A := by simp [p, one_div, inv_div]
    have h2 : ∑ j ∈ Finset.univ.erase i₀, 1 / p j = -(∑ j ∈ Finset.univ.erase i₀, α j) / A := by
      have hterm : ∀ j ∈ Finset.univ.erase i₀, 1 / p j = -(α j / A) := by
        intro j hj
        have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
        dsimp only [p]
        simp only [hj_ne, ↓reduceIte, one_div, inv_neg, inv_div]
      rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib, ← Finset.sum_div, neg_div]
    rw [h1, h2, ← add_div, ← sub_eq_add_neg, ← hA_eq, div_self hα_pos.ne']
  let angle : Fin n → ℝ := fun i ↦ if i = i₀ then selectedAngle E x i₀ else selectedAngle F x i
  have hangle_Ioo : ∀ i, angle i ∈ Ioo 0 1 := by
    intro i
    dsimp only [angle]
    split_ifs <;> exact selectedAngle_mem_Ioo _ (hx _)
  have hangle_or : ∀ i, angle i = x i ∨ angle i = 1 - x i := by
    intro i
    dsimp only [angle]
    split_ifs with hi
    · rw [hi]; exact selectedAngle_eq_or E x i₀
    · exact selectedAngle_eq_or F x i
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let f : Fin n → ℝ → ℝ := fun i t ↦
    if t ∈ Ioo (0 : ℝ) 1 then (t ^ (angle i - 1) * (1 - t) ^ (-angle i)) ^ (1 / p i) else 1
  have hf_meas : ∀ i, Measurable (f i) := by
    intro i
    refine Measurable.ite measurableSet_Ioo ?_ measurable_const
    exact ((measurable_id.pow_const _).mul
      ((measurable_const.sub measurable_id).pow_const _)).pow_const _
  have hf_pos : ∀ i t, 0 < f i t := by
    intro i t
    dsimp only [f]
    split_ifs with ht
    · exact Real.rpow_pos_of_pos
        (mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr ht.2) _)) _
    · exact zero_lt_one
  have hf_int : ∀ i, Integrable (fun t ↦ f i t ^ p i) μ := by
    intro i
    have hfun : (fun t ↦ f i t ^ p i) =
        (fun t ↦ if t ∈ Ioo (0 : ℝ) 1 then t ^ (angle i - 1) * (1 - t) ^ (-angle i) else 1) := by
      ext t
      dsimp only [f]
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · simp only [ht, ↓reduceIte]
        rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg ht.1.le _)
          (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)),
          one_div_mul_cancel (hp_ne i), Real.rpow_one]
      · simp only [ht, ↓reduceIte, Real.one_rpow]
    rw [hfun]
    exact integrable_piecewise_Ioo (integrableOn_Ioo_beta_refl (hangle_Ioo i).1 (hangle_Ioo i).2)
  have hprod_congr_Ioo : ∀ t ∈ Ioo (0 : ℝ) 1,
      ∏ i : Fin n, f i t = t ^ (M - 1) * (1 - t) ^ (-M) := by
    intro t ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hterm : ∀ i,
        f i t = t ^ ((angle i - 1) * (1 / p i)) * (1 - t) ^ ((-angle i) * (1 / p i)) := by
      intro i
      dsimp only [f]
      simp only [ht, ↓reduceIte]
      rw [Real.mul_rpow (Real.rpow_nonneg ht.1.le _) (Real.rpow_nonneg h1t.le _),
        ← Real.rpow_mul ht.1.le, ← Real.rpow_mul h1t.le]
    have hM_eq : M =
        (α i₀ * angle i₀ - ∑ j ∈ Finset.univ.erase i₀, α j * angle j) / A := by
      simp only [M, lowerReflectionMean_def, hnum, hden, Finset.sum_singleton, angle, ite_true]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_ne := Finset.ne_of_mem_erase hj
      simp only [hj_ne, ↓reduceIte]
    simp_rw [hterm, Finset.prod_mul_distrib,
      ← Real.rpow_sum_of_pos ht.1, ← Real.rpow_sum_of_pos h1t]
    congr 2
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h1 : (angle i₀ - 1) * (1 / p i₀) = (α i₀ * angle i₀ - α i₀) / A := by
        simp only [p, ite_true]
        field_simp [hα_pos.ne', (hα i₀).ne']
      have h2 : ∑ j ∈ Finset.univ.erase i₀, (angle j - 1) * (1 / p j) =
          (-(∑ j ∈ Finset.univ.erase i₀, α j * angle j) +
            ∑ j ∈ Finset.univ.erase i₀, α j) / A := by
        have ht2 : ∀ j ∈ Finset.univ.erase i₀,
            (angle j - 1) * (1 / p j) = (-(α j * angle j) + α j) / A := by
          intro j hj
          have hj_ne := Finset.ne_of_mem_erase hj
          dsimp only [p]
          simp only [hj_ne, ↓reduceIte]
          field_simp [hα_pos.ne', (hα j).ne']
          ring
        rw [Finset.sum_congr rfl ht2, ← Finset.sum_div, Finset.sum_add_distrib,
          Finset.sum_neg_distrib]
      rw [h1, h2, hM_eq]
      field_simp [hα_pos.ne']
      rw [hA_eq]
      ring
    · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
      have h1 : (-angle i₀) * (1 / p i₀) = -(α i₀ * angle i₀) / A := by
        simp only [p, ite_true]
        field_simp [hα_pos.ne', (hα i₀).ne']
      have h2 : ∑ j ∈ Finset.univ.erase i₀, (-angle j) * (1 / p j) =
          (∑ j ∈ Finset.univ.erase i₀, α j * angle j) / A := by
        have ht2 : ∀ j ∈ Finset.univ.erase i₀,
            (-angle j) * (1 / p j) = (α j * angle j) / A := by
          intro j hj
          have hj_ne := Finset.ne_of_mem_erase hj
          dsimp only [p]
          simp only [hj_ne, ↓reduceIte]
          field_simp [hα_pos.ne', (hα j).ne']
        rw [Finset.sum_congr rfl ht2, ← Finset.sum_div]
      rw [h1, h2, hM_eq]
      field_simp [hα_pos.ne']
      ring
  have hprod_int : Integrable (fun t ↦ ∏ i : Fin n, f i t) μ := by
    have hfun : (fun t ↦ ∏ i : Fin n, f i t) =
        (fun t ↦ if t ∈ Ioo (0 : ℝ) 1 then t ^ (M - 1) * (1 - t) ^ (-M) else 1) := by
      ext t
      by_cases ht : t ∈ Ioo (0 : ℝ) 1
      · simp only [ht, ↓reduceIte]
        exact hprod_congr_Ioo t ht
      · simp only [ht, ↓reduceIte]
        exact Finset.prod_eq_one fun i _ ↦ by dsimp only [f]; simp only [ht, ↓reduceIte]
    rw [hfun]
    exact integrable_piecewise_Ioo (integrableOn_Ioo_beta_refl hM.1 hM.2)
  have hrev := prod_integral_rpow_le_integral_prod Finset.univ (Finset.mem_univ i₀)
    (fun i _ ↦ hf_meas i) (fun i _ t ↦ hf_pos i t) hp_i₀ hp_neg hp_sum
    (fun i _ ↦ hf_int i) hprod_int
  have hprod_eq :
      ∫ t, ∏ i, f i t ∂μ = ∫ t in Ioo (0 : ℝ) 1, t ^ (M - 1) * (1 - t) ^ (-M) :=
    setIntegral_congr_fun measurableSet_Ioo hprod_congr_Ioo
  have hfactor_eq : ∀ i : Fin n,
      ∫ t, f i t ^ p i ∂μ = Real.pi / Real.sin (Real.pi * x i) := by
    intro i
    have hcongr : ∫ t, f i t ^ p i ∂μ =
        ∫ t in Ioo (0 : ℝ) 1, t ^ (angle i - 1) * (1 - t) ^ (-angle i) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
      dsimp only [f]
      simp only [ht, ↓reduceIte]
      rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg ht.1.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr ht.2.le) _)),
        one_div_mul_cancel (hp_ne i), Real.rpow_one]
    rw [hcongr]
    exact setIntegral_Ioo_beta_refl (hx i).1 (hx i).2 (hangle_or i)
  rw [hprod_eq, setIntegral_Ioo_beta_refl hM.1 hM.2 (Or.inl rfl)] at hrev
  simp_rw [hfactor_eq] at hrev
  have hsinM_pos : 0 < Real.sin (Real.pi * M) := sin_pi_pos_of_mem_Ioo hM
  have hsinx_pos : ∀ i, 0 < Real.sin (Real.pi * x i) := fun i ↦ sin_pi_pos_of_mem_Ioo (hx i)
  have hlhs_nonneg : 0 ≤ ∏ i : Fin n, (Real.pi / Real.sin (Real.pi * x i)) ^ (1 / p i) :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (div_nonneg Real.pi_pos.le (hsinx_pos i).le) _
  have hpow := Real.rpow_le_rpow hlhs_nonneg hrev hα_pos.le
  rw [Real.div_rpow Real.pi_pos.le hsinM_pos.le,
    prod_rpow_of_nonneg' Finset.univ
      (fun i _ ↦ Real.rpow_nonneg (div_nonneg Real.pi_pos.le (hsinx_pos i).le) _) A] at hpow
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)] at hpow
  have hi₀_pow :
      ((Real.pi / Real.sin (Real.pi * x i₀)) ^ (1 / p i₀)) ^ A =
        Real.pi ^ α i₀ / Real.sin (Real.pi * x i₀) ^ α i₀ := by
    rw [← Real.rpow_mul (div_nonneg Real.pi_pos.le (hsinx_pos i₀).le),
      Real.div_rpow Real.pi_pos.le (hsinx_pos i₀).le]
    congr 2 <;> · simp only [p, ite_true]; field_simp [hα_pos.ne', (hα i₀).ne']
  have herase_pow :
      ∏ j ∈ Finset.univ.erase i₀, ((Real.pi / Real.sin (Real.pi * x j)) ^ (1 / p j)) ^ A =
        (∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * x j) ^ α j) /
          (∏ j ∈ Finset.univ.erase i₀, Real.pi ^ α j) := by
    have hterm : ∀ j ∈ Finset.univ.erase i₀,
        ((Real.pi / Real.sin (Real.pi * x j)) ^ (1 / p j)) ^ A =
          Real.sin (Real.pi * x j) ^ α j / Real.pi ^ α j := by
      intro j hj
      have hj_ne := Finset.ne_of_mem_erase hj
      have hexp : 1 / p j * A = -α j := by
        dsimp only [p]
        simp only [hj_ne, ↓reduceIte]
        field_simp [hα_pos.ne', (hα j).ne']
      rw [← Real.rpow_mul (div_nonneg Real.pi_pos.le (hsinx_pos j).le),
        Real.div_rpow Real.pi_pos.le (hsinx_pos j).le, hexp,
        Real.rpow_neg Real.pi_pos.le, Real.rpow_neg (hsinx_pos j).le,
        div_eq_mul_inv, inv_inv, mul_comm, ← div_eq_mul_inv]
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
  rw [hi₀_pow, herase_pow, div_mul_div_comm] at hpow
  have hpi_split : Real.pi ^ α i₀ / ∏ j ∈ Finset.univ.erase i₀, Real.pi ^ α j = Real.pi ^ A := by
    rw [← rpow_sum_of_pos' (Finset.univ.erase i₀) Real.pi_pos α,
      ← Real.rpow_sub Real.pi_pos, hA_eq]
  have hrearr :
      Real.pi ^ α i₀ * (∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * x j) ^ α j) /
        (Real.sin (Real.pi * x i₀) ^ α i₀ * ∏ j ∈ Finset.univ.erase i₀, Real.pi ^ α j) =
        Real.pi ^ A * ((∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * x j) ^ α j) /
          Real.sin (Real.pi * x i₀) ^ α i₀) := by
    rw [← hpi_split]
    ring
  rw [hrearr] at hpow
  have hpiA_pos : 0 < Real.pi ^ A := Real.rpow_pos_of_pos Real.pi_pos A
  have hle_inv :
      (∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * x j) ^ α j) /
          Real.sin (Real.pi * x i₀) ^ α i₀ ≤
        1 / Real.sin (Real.pi * M) ^ A := by
    have h1 : Real.pi ^ A *
        ((∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * x j) ^ α j) /
          Real.sin (Real.pi * x i₀) ^ α i₀) ≤
        Real.pi ^ A * (1 / Real.sin (Real.pi * M) ^ A) := by
      simpa only [mul_one_div] using hpow
    exact le_of_mul_le_mul_left h1 hpiA_pos
  have hsini₀_pos : 0 < Real.sin (Real.pi * x i₀) ^ α i₀ :=
    Real.rpow_pos_of_pos (hsinx_pos i₀) (α i₀)
  have hprod_den_pos : 0 < ∏ j ∈ Finset.univ.erase i₀, Real.sin (Real.pi * x j) ^ α j :=
    Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hsinx_pos j) (α j)
  have hsinMA_pos : 0 < Real.sin (Real.pi * M) ^ A := Real.rpow_pos_of_pos hsinM_pos A
  rw [hnum, hden, Finset.prod_singleton]
  rw [div_le_div_iff₀ hsini₀_pos hsinMA_pos, one_mul] at hle_inv
  exact (le_div_iff₀' hprod_den_pos).mpr hle_inv

/-- **Proportional-splitting lower bound for multi-numerator sine ratios (`1 ≤ k < n`)**:
when `k ≥ 2`, the single-sine bound of `\label{thm:lower-main}` can fail, but splitting each
denominator weight `α j` proportionally across `i ∈ numIndices n k` (`α_{i,j} = (α i / S_num) * α j`
where `S_num = ∑ i ∈ numIndices n k, α i`) reduces the ratio to a product of `k` single-numerator
(`k = 1`) ratios. -/
theorem prod_lowerReflectionMean_rpow_le_div_prod_sin_pi {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n)
    {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) (hα_pos : 0 < lowerExcessWeight α k)
    {x : Fin n → ℝ} (hx : ∀ i, x i ∈ Ioo 0 1)
    (e : Fin n → Bool) (F : Fin n → Finset (Fin n))
    (hM : ∀ i ∈ numIndices n k,
      ((∑ r ∈ numIndices n k, α r) * (if e i then 1 - x i else x i) -
        ∑ j ∈ denIndices n k, α j * selectedAngle (F i) x j) / lowerExcessWeight α k ∈ Ioo 0 1) :
    ∏ i ∈ numIndices n k,
        Real.sin (Real.pi *
          (((∑ r ∈ numIndices n k, α r) * (if e i then 1 - x i else x i) -
            ∑ j ∈ denIndices n k, α j * selectedAngle (F i) x j) /
            lowerExcessWeight α k)) ^
          ((α i / (∑ r ∈ numIndices n k, α r)) * lowerExcessWeight α k) ≤
      (∏ i ∈ numIndices n k, Real.sin (Real.pi * x i) ^ α i) /
        (∏ j ∈ denIndices n k, Real.sin (Real.pi * x j) ^ α j) := by
  let S : ℝ := ∑ r ∈ numIndices n k, α r
  have hnum_ne : (numIndices n k).Nonempty := by
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [numIndices_def, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hS : 0 < S := Finset.sum_pos (fun r _ ↦ hα r) hnum_ne
  let m : ℕ := 1 + (n - k)
  have hm : 2 ≤ m := by omega
  let denEmb : Fin (n - k) ↪ Fin n :=
    ⟨fun j ↦ ⟨k + j.val, by omega⟩, fun a b h ↦ by
      have hv : k + a.val = k + b.val := congrArg Fin.val h
      exact Fin.ext (by omega)⟩
  have hden_map : denIndices n k = (Finset.univ : Finset (Fin (n - k))).map denEmb := by
    ext ⟨r, hr_lt⟩
    simp only [denIndices_def, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · intro hr
      refine ⟨⟨r - k, by omega⟩, ?_⟩
      apply Fin.ext
      change k + (r - k) = r
      omega
    · rintro ⟨⟨j, hj⟩, h⟩
      have hv : k + j = r := congrArg Fin.val h
      omega
  have hsingle : ∀ i ∈ numIndices n k,
      Real.sin (Real.pi *
        ((S * (if e i then 1 - x i else x i) -
          ∑ j ∈ denIndices n k, α j * selectedAngle (F i) x j) /
          lowerExcessWeight α k)) ^ ((α i / S) * lowerExcessWeight α k) ≤
        Real.sin (Real.pi * x i) ^ α i /
          ∏ j ∈ denIndices n k, Real.sin (Real.pi * x j) ^ ((α i / S) * α j) := by
    intro i hi
    let w : Fin m → ℝ :=
      fun u ↦ if u.val = 0 then α i else (α i / S) * α (denEmb ⟨u.val - 1, by omega⟩)
    let y : Fin m → ℝ :=
      fun u ↦ if u.val = 0 then x i else x (denEmb ⟨u.val - 1, by omega⟩)
    have hw_pos : ∀ u : Fin m, 0 < w u := by
      intro u
      dsimp only [w]
      split_ifs
      · exact hα i
      · exact mul_pos (div_pos (hα i) hS) (hα _)
    have hy_Ioo : ∀ u : Fin m, y u ∈ Ioo 0 1 := by
      intro u
      dsimp only [y]
      split_ifs
      · exact hx i
      · exact hx _
    have hnum_m : numIndices m 1 = {⟨0, by omega⟩} := numIndices_one_eq_singleton (by omega)
    have hden_m : denIndices m 1 = Finset.univ.erase ⟨0, by omega⟩ :=
      denIndices_one_eq_erase (by omega)
    let emb1 : Fin (n - k) ↪ Fin m :=
      ⟨fun j ↦ ⟨j.val + 1, by omega⟩, fun a b h ↦ by
        have hv : a.val + 1 = b.val + 1 := congrArg Fin.val h
        exact Fin.ext (by omega)⟩
    have hden_m_map : denIndices m 1 = (Finset.univ : Finset (Fin (n - k))).map emb1 := by
      ext ⟨u, hu_lt⟩
      simp only [hden_m, Finset.mem_erase, ne_eq, Finset.mem_univ, and_true, true_and,
        Finset.mem_map]
      constructor
      · intro hu
        have hu0 : u ≠ 0 := fun h0 ↦ hu (Fin.ext h0)
        refine ⟨⟨u - 1, by omega⟩, ?_⟩
        apply Fin.ext
        change (u - 1) + 1 = u
        omega
      · rintro ⟨⟨j, hj⟩, h⟩
        have hv : j + 1 = u := congrArg Fin.val h
        intro h0
        have hu0 : u = 0 := congrArg Fin.val h0
        omega
    have hw_emb1 : ∀ j : Fin (n - k), w (emb1 j) = (α i / S) * α (denEmb j) := by
      intro j
      have hne : (emb1 j).val ≠ 0 := by change j.val + 1 ≠ 0; omega
      dsimp only [w]
      simp only [hne, ↓reduceIte]
      rfl
    have hy_emb1 : ∀ j : Fin (n - k), y (emb1 j) = x (denEmb j) := by
      intro j
      have hne : (emb1 j).val ≠ 0 := by change j.val + 1 ≠ 0; omega
      dsimp only [y]
      simp only [hne, ↓reduceIte]
      rfl
    have hw_den_sum : ∑ u ∈ denIndices m 1, w u = (α i / S) * ∑ j ∈ denIndices n k, α j := by
      rw [hden_m_map, Finset.sum_map, hden_map, Finset.sum_map, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ hw_emb1 j
    have hw_excess : lowerExcessWeight w 1 = (α i / S) * lowerExcessWeight α k := by
      rw [lowerExcessWeight_def, hnum_m, Finset.sum_singleton, hw_den_sum, lowerExcessWeight_def]
      have h0 : w ⟨0, by omega⟩ = α i := rfl
      rw [h0]
      change α i - (α i / S) * ∑ j ∈ denIndices n k, α j =
        (α i / S) * (S - ∑ j ∈ denIndices n k, α j)
      field_simp [hS.ne']
    have hw_excess_pos : 0 < lowerExcessWeight w 1 := by
      rw [hw_excess]
      exact mul_pos (div_pos (hα i) hS) hα_pos
    let E' : Finset (Fin m) := if e i then {⟨0, by omega⟩} else ∅
    let F' : Finset (Fin m) :=
      ((Finset.univ : Finset (Fin (n - k))).filter (fun j ↦ denEmb j ∈ F i)).map emb1
    have hmean_eq : lowerReflectionMean w 1 E' F' y =
        (S * (if e i then 1 - x i else x i) -
          ∑ j ∈ denIndices n k, α j * selectedAngle (F i) x j) / lowerExcessWeight α k := by
      rw [lowerReflectionMean_def, hnum_m, Finset.sum_singleton, hw_excess]
      have hnum_term : w ⟨0, by omega⟩ * selectedAngle E' y ⟨0, by omega⟩ =
          α i * (if e i then 1 - x i else x i) := by
        have hw0 : w ⟨0, by omega⟩ = α i := rfl
        rw [hw0]
        congr 1
        by_cases hei : e i = true
        · simp [E', selectedAngle, y, hei]
        · simp [E', selectedAngle, y, hei]
      have hden_term : ∑ u ∈ denIndices m 1, w u * selectedAngle F' y u =
          (α i / S) * ∑ j ∈ denIndices n k, α j * selectedAngle (F i) x j := by
        rw [hden_m_map, Finset.sum_map, hden_map, Finset.sum_map, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hmem_iff : emb1 j ∈ F' ↔ denEmb j ∈ F i := by
          simp only [F', Finset.mem_map, EmbeddingLike.apply_eq_iff_eq, Finset.mem_filter,
            Finset.mem_univ, true_and, exists_eq_right]
        have hang : selectedAngle F' y (emb1 j) = selectedAngle (F i) x (denEmb j) := by
          simp only [selectedAngle_def, hmem_iff, hy_emb1 j]
        rw [hw_emb1 j, hang]
        ring
      rw [hnum_term, hden_term]
      have h1 : α i * (if e i then 1 - x i else x i) =
          (α i / S) * (S * (if e i then 1 - x i else x i)) := by
        field_simp [hS.ne']
      rw [h1, ← mul_sub, mul_div_mul_left _ _ (div_pos (hα i) hS).ne']
    have hM' : lowerReflectionMean w 1 E' F' y ∈ Ioo 0 1 := by
      rw [hmean_eq]
      exact hM i hi
    have hbound :=
      lowerReflectionMean_rpow_le_div_prod_sin_pi hm hw_pos hw_excess_pos hy_Ioo hM'
    rw [hmean_eq, hw_excess, hnum_m, Finset.prod_singleton] at hbound
    have hy0 : y ⟨0, by omega⟩ = x i := rfl
    have hw0 : w ⟨0, by omega⟩ = α i := rfl
    rw [hy0, hw0] at hbound
    have hden_prod :
        ∏ u ∈ denIndices m 1, Real.sin (Real.pi * y u) ^ w u =
          ∏ j ∈ denIndices n k, Real.sin (Real.pi * x j) ^ ((α i / S) * α j) := by
      rw [hden_m_map, Finset.prod_map, hden_map, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hw_emb1 j, hy_emb1 j]
    rwa [hden_prod] at hbound
  calc
    ∏ i ∈ numIndices n k,
        Real.sin (Real.pi *
          (((∑ r ∈ numIndices n k, α r) * (if e i then 1 - x i else x i) -
            ∑ j ∈ denIndices n k, α j * selectedAngle (F i) x j) /
            lowerExcessWeight α k)) ^
          ((α i / (∑ r ∈ numIndices n k, α r)) * lowerExcessWeight α k)
        ≤ ∏ i ∈ numIndices n k,
            (Real.sin (Real.pi * x i) ^ α i /
              ∏ j ∈ denIndices n k, Real.sin (Real.pi * x j) ^ ((α i / S) * α j)) :=
          prod_le_prod_of_nonneg (numIndices n k)
            (fun i hi ↦ Real.rpow_nonneg (sin_pi_pos_of_mem_Ioo (hM i hi)).le _) hsingle
    _ = (∏ i ∈ numIndices n k, Real.sin (Real.pi * x i) ^ α i) /
          ∏ i ∈ numIndices n k, ∏ j ∈ denIndices n k,
            Real.sin (Real.pi * x j) ^ ((α i / S) * α j) := by
          rw [Finset.prod_div_distrib]
    _ = (∏ i ∈ numIndices n k, Real.sin (Real.pi * x i) ^ α i) /
          ∏ j ∈ denIndices n k, Real.sin (Real.pi * x j) ^ α j := by
          congr 1
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          rw [← Real.rpow_sum_of_pos (sin_pi_pos_of_mem_Ioo (hx j))]
          congr 1
          have hterm : ∀ i ∈ numIndices n k, (α i / S) * α j = (α i * α j) / S := fun i _ ↦ by
            ring
          rw [Finset.sum_congr rfl hterm, ← Finset.sum_div, ← Finset.sum_mul,
            mul_div_cancel_left₀ _ hS.ne']

end LowerReflection

end Papers.arxiv_2607_26092
