module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dawid Tarłowski, "The equality cases
   $P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures", arXiv:2608.24948,
   https://arxiv.org/abs/2608.24948. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.TreeMeasure
public import Mathlib.Data.Tree.Basic
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2608_24948.WordsAndSubwords

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Deconvolved Measures, Growth Trees, and Stopped Walk Representation

This module formalizes the deconvolved sum-of-digits measures $P_t$, the recursively grown
binary trees $T_w$, the canonical fair Bernoulli sequence space and simple random walk, tree
stopping times $\tau_T$, and Tarłowski's representation theorem identifying $P_w$ with the law
of the random walk stopped at $\tau_{T_w}$ for Dawid Tarłowski's paper *The equality cases
$P_t(\mathbb{N})=\tfrac12$ for the deconvolved sum-of-digits measures* (`arXiv:2608.24948`),
under standard Lean axioms.

## Main declarations

- `shiftMeasure`, `phiMeasure`, `deconvMeasure`, `wordMeasure`: integer shift operator $\sigma_d$,
  symmetric step operator $\Phi(\mu, \nu) = \tfrac12\sigma_{-1}\mu + \tfrac12\sigma_1\nu$,
  recursive measure family $\{P_t\}_{t \ge 1}$, and word-indexed measures $P_w = P_{(1w1)_2}$.
- `growthTree`: recursively grown binary tree $T_w$ and its height formula.
- `shiftSeq`, `consSeq`, `measurePreserving_shiftSeq`: one-step shift and prepend calculus on
  `(ℕ → Fin 2, ProbabilityTheory.fairBernoulliTreeMeasure)`, including the product decomposition
  under `ω ↦ (ω 0, shiftSeq ω)`.
- `stepSign`, `walkStep`, `walk`: simple random walk $S_n(\omega) = \sum_{k < n} (2\omega_k - 1)$
  and its identification with `wordBalance (ProbabilityTheory.prefixList n ω)`.
- `treeStoppingTime`, `isStoppingTime_treeStoppingTime`, `treeLaw`, `treeLaw_growthTree`: tree
  stopping time $\tau_T$, stopped walk law $\mathcal{E}(T) = \mathcal{L}(S_{\tau_T})$, and the
  tree representation theorem $\mathcal{E}(T_w) = P_w$.

## Source correspondence

- `main2.tex`:
  - Introduction & Section 2.3 (measures $P_t$, shifts $\sigma_d$, and $\Phi$):
    `shiftMeasure`, `phiMeasure`, `deconvMeasure`, `wordMeasure`.
  - Section 2.4 (binary trees $T_w$): `growthTree`, `growthTree_nil`, `growthTree_append_zero`,
    `growthTree_append_one`, `height_growthTree`.
  - Section 2.5 (canonical sequence space and simple random walk): `shiftSeq`,
    `measurePreserving_shiftSeq`, `stepSign`, `walkStep`, `walk`,
    `walk_eq_wordBalance_prefixList`.
  - Section 2.6 (tree stopping times and representation of $P_w$): `treeStoppingTime`,
    `isStoppingTime_treeStoppingTime`, `treeLaw`, `treeLaw_nil`, `treeLaw_node`,
    `treeLaw_growthTree`.

## Formalization Notes

None.
-/

@[expose] public section

open BinaryTree MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

namespace Papers.arxiv_2608_24948

/-! ### Shift operator, step operator, and deconvolved measures -/

/-- Integer shift $\sigma_d \mu$ pushing a measure $\mu$ on $\mathbb{Z}$ forward by `+ d`. -/
noncomputable def shiftMeasure (d : ℤ) (μ : Measure ℤ) : Measure ℤ :=
  μ.map (· + d)

lemma shiftMeasure_def (d : ℤ) (μ : Measure ℤ) : shiftMeasure d μ = μ.map (· + d) := rfl

lemma shiftMeasure_apply (d : ℤ) (μ : Measure ℤ) (s : Set ℤ) :
    shiftMeasure d μ s = μ ((· + d) ⁻¹' s) :=
  Measure.map_apply (measurable_add_const d) MeasurableSet.of_discrete

@[simp, grind =]
lemma shiftMeasure_singleton (d : ℤ) (μ : Measure ℤ) (k : ℤ) :
    shiftMeasure d μ {k} = μ {k - d} := by
  rw [shiftMeasure_apply]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  omega

@[simp, grind =]
lemma shiftMeasure_dirac (d x : ℤ) :
    shiftMeasure d (Measure.dirac x) = Measure.dirac (x + d) := by
  rw [shiftMeasure_def, Measure.map_dirac' (measurable_add_const d)]

@[simp]
lemma shiftMeasure_zero_shift (μ : Measure ℤ) : shiftMeasure 0 μ = μ := by
  simp [shiftMeasure_def]

lemma shiftMeasure_add_shift (d₁ d₂ : ℤ) (μ : Measure ℤ) :
    shiftMeasure (d₁ + d₂) μ = shiftMeasure d₁ (shiftMeasure d₂ μ) := by
  rw [shiftMeasure_def, shiftMeasure_def, shiftMeasure_def,
    Measure.map_map (measurable_add_const d₁) (measurable_add_const d₂)]
  congr 1
  ext x
  simp only [Function.comp_apply]
  omega

@[simp]
lemma shiftMeasure_zero_measure (d : ℤ) : shiftMeasure d 0 = 0 := by
  simp [shiftMeasure_def]

@[simp]
lemma shiftMeasure_add (d : ℤ) (μ ν : Measure ℤ) :
    shiftMeasure d (μ + ν) = shiftMeasure d μ + shiftMeasure d ν :=
  Measure.map_add μ ν (measurable_add_const d)

@[simp]
lemma shiftMeasure_smul (d : ℤ) (c : ℝ≥0∞) (μ : Measure ℤ) :
    shiftMeasure d (c • μ) = c • shiftMeasure d μ :=
  Measure.map_smul c (measurable_add_const d).aemeasurable

lemma shiftMeasure_real_apply (d : ℤ) (μ : Measure ℤ) (s : Set ℤ) :
    (shiftMeasure d μ).real s = μ.real ((· + d) ⁻¹' s) := by
  rw [Measure.real, shiftMeasure_apply, Measure.real]

lemma shiftMeasure_real_singleton (d : ℤ) (μ : Measure ℤ) (k : ℤ) :
    (shiftMeasure d μ).real {k} = μ.real {k - d} := by
  rw [Measure.real, shiftMeasure_singleton, Measure.real]

lemma shiftMeasure_Ici (d : ℤ) (μ : Measure ℤ) (k : ℤ) :
    shiftMeasure d μ (Set.Ici k) = μ (Set.Ici (k - d)) := by
  rw [shiftMeasure_apply]
  congr 1
  ext x
  simp only [Set.mem_preimage, Set.mem_Ici]
  omega

lemma shiftMeasure_real_Ici (d : ℤ) (μ : Measure ℤ) (k : ℤ) :
    (shiftMeasure d μ).real (Set.Ici k) = μ.real (Set.Ici (k - d)) := by
  rw [Measure.real, shiftMeasure_Ici, Measure.real]

lemma shiftMeasure_conv_left (d : ℤ) (μ ν : Measure ℤ) :
    shiftMeasure d μ ∗ ν = shiftMeasure d (μ ∗ ν) := by
  rw [shiftMeasure_def, Measure.conv]
  conv_lhs =>
    arg 2; arg 2
    rw [← Measure.map_id (μ := ν)]
  rw [Measure.map_prod_map μ ν (measurable_add_const d) measurable_id,
    Measure.map_map (by fun_prop) (by fun_prop),
    shiftMeasure_def, Measure.conv,
    Measure.map_map (measurable_add_const d) (by fun_prop)]
  congr 1
  ext ⟨x, y⟩
  simp [add_right_comm]

lemma shiftMeasure_conv_right (d : ℤ) (μ ν : Measure ℤ) :
    μ ∗ shiftMeasure d ν = shiftMeasure d (μ ∗ ν) := by
  rw [Measure.conv_comm, shiftMeasure_conv_left, Measure.conv_comm]

/-- Shifting a probability measure produces a probability measure. -/
instance instIsProbabilityMeasure_shiftMeasure (d : ℤ) (μ : Measure ℤ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (shiftMeasure d μ) :=
  ⟨by rw [shiftMeasure_def, Measure.map_apply (measurable_add_const d) .univ,
    Set.preimage_univ, measure_univ]⟩

lemma isProbabilityMeasure_shiftMeasure (d : ℤ) (μ : Measure ℤ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (shiftMeasure d μ) :=
  inferInstance

/-- Step operator $\Phi(\mu, \nu) = \tfrac{1}{2}\sigma_{-1}\mu + \tfrac{1}{2}\sigma_{1}\nu$
on integer measures. -/
noncomputable def phiMeasure (μ ν : Measure ℤ) : Measure ℤ :=
  ((1 / 2 : ℝ≥0∞) • shiftMeasure (-1) μ) + ((1 / 2 : ℝ≥0∞) • shiftMeasure 1 ν)

lemma phiMeasure_def (μ ν : Measure ℤ) :
    phiMeasure μ ν =
      ((1 / 2 : ℝ≥0∞) • shiftMeasure (-1) μ) + ((1 / 2 : ℝ≥0∞) • shiftMeasure 1 ν) :=
  rfl

/-- Convex step `phiMeasure μ ν` of two probability measures is a probability measure. -/
instance instIsProbabilityMeasure_phiMeasure (μ ν : Measure ℤ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (phiMeasure μ ν) := by
  refine ⟨?_⟩
  simp [phiMeasure_def, one_div, ENNReal.inv_two_add_inv_two]

lemma isProbabilityMeasure_phiMeasure (μ ν : Measure ℤ)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (phiMeasure μ ν) :=
  inferInstance

lemma phiMeasure_apply (μ ν : Measure ℤ) (s : Set ℤ) :
    phiMeasure μ ν s =
      (1 / 2 : ℝ≥0∞) * shiftMeasure (-1) μ s + (1 / 2 : ℝ≥0∞) * shiftMeasure 1 ν s := by
  rw [phiMeasure_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

@[simp, grind =]
lemma phiMeasure_apply_singleton (μ ν : Measure ℤ) (k : ℤ) :
    phiMeasure μ ν {k} = (1 / 2 : ℝ≥0∞) * μ {k + 1} + (1 / 2 : ℝ≥0∞) * ν {k - 1} := by
  rw [phiMeasure_apply, shiftMeasure_singleton, shiftMeasure_singleton]
  ring_nf

lemma phiMeasure_Ici (μ ν : Measure ℤ) (k : ℤ) :
    phiMeasure μ ν (Set.Ici k) =
      (1 / 2 : ℝ≥0∞) * μ (Set.Ici (k + 1)) + (1 / 2 : ℝ≥0∞) * ν (Set.Ici (k - 1)) := by
  rw [phiMeasure_apply, shiftMeasure_Ici, shiftMeasure_Ici]
  ring_nf

lemma phiMeasure_real_Ici (μ ν : Measure ℤ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (k : ℤ) :
    (phiMeasure μ ν).real (Set.Ici k) =
      (1 / 2 : ℝ) * μ.real (Set.Ici (k + 1)) + (1 / 2 : ℝ) * ν.real (Set.Ici (k - 1)) := by
  have h1 : (1 / 2 : ℝ≥0∞) * μ (Set.Ici (k + 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top μ _)
  have h2 : (1 / 2 : ℝ≥0∞) * ν (Set.Ici (k - 1)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (measure_ne_top ν _)
  rw [Measure.real, phiMeasure_Ici, ENNReal.toReal_add h1 h2, ENNReal.toReal_mul,
    ENNReal.toReal_mul]
  simp [Measure.real]

lemma phiMeasure_Ici_zero (μ ν : Measure ℤ) :
    phiMeasure μ ν (Set.Ici 0) =
      (1 / 2 : ℝ≥0∞) * μ (Set.Ici 1) + (1 / 2 : ℝ≥0∞) * ν (Set.Ici (-1)) := by
  simpa using phiMeasure_Ici μ ν 0

lemma phiMeasure_real_Ici_zero (μ ν : Measure ℤ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (phiMeasure μ ν).real (Set.Ici 0) =
      (1 / 2 : ℝ) * μ.real (Set.Ici 1) + (1 / 2 : ℝ) * ν.real (Set.Ici (-1)) := by
  simpa using phiMeasure_real_Ici μ ν 0

lemma phiMeasure_conv_left (μ ν ρ : Measure ℤ) :
    phiMeasure μ ν ∗ ρ = phiMeasure (μ ∗ ρ) (ν ∗ ρ) := by
  rw [phiMeasure_def, Measure.add_conv, Measure.conv_smul_left, Measure.conv_smul_left,
    shiftMeasure_conv_left, shiftMeasure_conv_left, phiMeasure_def]

/-- Deconvolved sum-of-digits measure $P_t$ on $\mathbb{Z}$ for $t \in \mathbb{N}$
($P_0 = P_1 = \delta_0$, $P_{2t} = P_t$, and $P_{2t+1} = \Phi(P_{t+1}, P_t)$ for $t \ge 1$). -/
noncomputable def deconvMeasure (t : ℕ) : Measure ℤ :=
  match t with
  | 0 => Measure.dirac 0
  | 1 => Measure.dirac 0
  | n + 2 =>
    if (n + 2) % 2 = 0 then deconvMeasure ((n + 2) / 2)
    else phiMeasure (deconvMeasure ((n + 2) / 2 + 1)) (deconvMeasure ((n + 2) / 2))
termination_by t
decreasing_by all_goals omega

@[simp]
lemma deconvMeasure_zero : deconvMeasure 0 = Measure.dirac 0 := by
  rw [deconvMeasure]

@[simp]
lemma deconvMeasure_one : deconvMeasure 1 = Measure.dirac 0 := by
  rw [deconvMeasure]

lemma deconvMeasure_two_mul {t : ℕ} (ht : 1 ≤ t) :
    deconvMeasure (2 * t) = deconvMeasure t := by
  rcases t with _ | k
  · omega
  · have hmod : (2 * k + 2) % 2 = 0 := by omega
    have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
    conv_lhs => rw [show 2 * (k + 1) = 2 * k + 2 by omega, deconvMeasure]
    simp [hmod, hdiv]

lemma deconvMeasure_two_mul_add_one {t : ℕ} (ht : 1 ≤ t) :
    deconvMeasure (2 * t + 1) = phiMeasure (deconvMeasure (t + 1)) (deconvMeasure t) := by
  rcases t with _ | k
  · omega
  · have hmod : (2 * k + 1 + 2) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
    conv_lhs => rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, deconvMeasure]
    simp [hdiv]

@[simp]
lemma deconvMeasure_two : deconvMeasure 2 = Measure.dirac 0 := by
  simpa using deconvMeasure_two_mul (t := 1) le_rfl

@[simp]
lemma deconvMeasure_three :
    deconvMeasure 3 = phiMeasure (Measure.dirac 0) (Measure.dirac 0) := by
  simpa using deconvMeasure_two_mul_add_one (t := 1) le_rfl

/-- Each deconvolved measure `deconvMeasure t` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasure_deconvMeasure (t : ℕ) :
    IsProbabilityMeasure (deconvMeasure t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases t with _ | _ | t
    · rw [deconvMeasure_zero]; infer_instance
    · rw [deconvMeasure_one]; infer_instance
    · rcases Nat.even_or_odd' (t + 2) with ⟨k, hk | hk⟩
      · have hk1 : 1 ≤ k := by omega
        rw [hk, deconvMeasure_two_mul hk1]
        exact ih k (by omega)
      · have hk1 : 1 ≤ k := by omega
        rw [hk, deconvMeasure_two_mul_add_one hk1]
        have := ih (k + 1) (by omega)
        have := ih k (by omega)
        infer_instance

/-- Word-indexed deconvolved measure $P_w = P_{(1w1)_2}$ for $w \in \{0, 1\}^\star$. -/
noncomputable def wordMeasure (w : List (Fin 2)) : Measure ℤ :=
  deconvMeasure (oddCode w)

lemma wordMeasure_def (w : List (Fin 2)) : wordMeasure w = deconvMeasure (oddCode w) := rfl

/-- Each word measure `wordMeasure w` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasure_wordMeasure (w : List (Fin 2)) :
    IsProbabilityMeasure (wordMeasure w) := by
  rw [wordMeasure_def]
  infer_instance

lemma deconvMeasure_odd_eq_wordMeasure {t : ℕ} (ht : Odd t ∧ 3 ≤ t) :
    deconvMeasure t = wordMeasure (oddCodeEquiv.symm ⟨t, ht⟩) := by
  rw [wordMeasure_def, oddCode_oddCodeEquiv_symm]

lemma wordMeasure_nil : wordMeasure [] = phiMeasure (Measure.dirac 0) (Measure.dirac 0) := by
  simp [wordMeasure_def]

lemma wordMeasure_nil_real_Ici_zero : (wordMeasure []).real (Set.Ici 0) = 1 / 2 := by
  rw [wordMeasure_nil, phiMeasure_real_Ici_zero]
  simp [Measure.real]

private lemma dirac_zero_real_Ici (k : ℤ) :
    (Measure.dirac (0 : ℤ)).real (Set.Ici k) = if k ≤ 0 then 1 else 0 := by
  split_ifs with hk
  · simp [Measure.real, hk]
  · simp [Measure.real, hk]

private lemma deconvMeasure_step_real_Ici {t : ℕ} (ht : 1 ≤ t) (k : ℤ) :
    (deconvMeasure (2 * t + 1)).real (Set.Ici k) =
      (1 / 2 : ℝ) * (deconvMeasure (t + 1)).real (Set.Ici (k + 1)) +
        (1 / 2 : ℝ) * (deconvMeasure t).real (Set.Ici (k - 1)) := by
  rw [deconvMeasure_two_mul_add_one ht, phiMeasure_real_Ici]

private lemma deconvMeasure_three_real_Ici (k : ℤ) :
    (deconvMeasure 3).real (Set.Ici k) =
      (1 / 2 : ℝ) * (if k + 1 ≤ 0 then 1 else 0) +
        (1 / 2 : ℝ) * (if k - 1 ≤ 0 then 1 else 0) := by
  rw [deconvMeasure_three, phiMeasure_real_Ici, dirac_zero_real_Ici, dirac_zero_real_Ici]

lemma wordMeasure_zeroOne_real_Ici_zero : (wordMeasure [0, 1]).real (Set.Ici 0) = 5 / 8 := by
  have h5 (k : ℤ) : (deconvMeasure 5).real (Set.Ici k) =
      (1 / 2 : ℝ) * (deconvMeasure 3).real (Set.Ici (k + 1)) +
        (1 / 2 : ℝ) * (if k - 1 ≤ 0 then 1 else 0) := by
    rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, deconvMeasure_step_real_Ici (by omega),
      show (2 + 1 : ℕ) = 3 by rfl, deconvMeasure_two, dirac_zero_real_Ici]
  have h6 (k : ℤ) : (deconvMeasure 6).real (Set.Ici k) = (deconvMeasure 3).real (Set.Ici k) := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, deconvMeasure_two_mul (by omega)]
  rw [wordMeasure_def, oddCode_zeroOne, show (11 : ℕ) = 2 * 5 + 1 by rfl,
    deconvMeasure_step_real_Ici (by omega), show (5 + 1 : ℕ) = 6 by rfl, h6, h5]
  simp only [deconvMeasure_three_real_Ici]
  norm_num

lemma wordMeasure_oneZeroOne_real_Ici_zero :
    (wordMeasure [1, 0, 1]).real (Set.Ici 0) = 1 / 2 := by
  have h4 (k : ℤ) :
      (deconvMeasure 4).real (Set.Ici k) = if k ≤ 0 then 1 else 0 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, deconvMeasure_two_mul (by omega),
      deconvMeasure_two, dirac_zero_real_Ici]
  have h6 (k : ℤ) : (deconvMeasure 6).real (Set.Ici k) = (deconvMeasure 3).real (Set.Ici k) := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, deconvMeasure_two_mul (by omega)]
  have h7 (k : ℤ) : (deconvMeasure 7).real (Set.Ici k) =
      (1 / 2 : ℝ) * (deconvMeasure 4).real (Set.Ici (k + 1)) +
        (1 / 2 : ℝ) * (deconvMeasure 3).real (Set.Ici (k - 1)) := by
    rw [show (7 : ℕ) = 2 * 3 + 1 by rfl, deconvMeasure_step_real_Ici (by omega),
      show (3 + 1 : ℕ) = 4 by rfl]
  have h13 (k : ℤ) : (deconvMeasure 13).real (Set.Ici k) =
      (1 / 2 : ℝ) * (deconvMeasure 7).real (Set.Ici (k + 1)) +
        (1 / 2 : ℝ) * (deconvMeasure 6).real (Set.Ici (k - 1)) := by
    rw [show (13 : ℕ) = 2 * 6 + 1 by rfl, deconvMeasure_step_real_Ici (by omega),
      show (6 + 1 : ℕ) = 7 by rfl]
  have h14 (k : ℤ) :
      (deconvMeasure 14).real (Set.Ici k) = (deconvMeasure 7).real (Set.Ici k) := by
    rw [show (14 : ℕ) = 2 * 7 by rfl, deconvMeasure_two_mul (by omega)]
  rw [wordMeasure_def, oddCode_oneZeroOne, show (27 : ℕ) = 2 * 13 + 1 by rfl,
    deconvMeasure_step_real_Ici (by omega), show (13 + 1 : ℕ) = 14 by rfl, h14, h13]
  simp only [h7, h6, h4, deconvMeasure_three_real_Ici]
  norm_num

/-! ### Recursively grown binary trees -/

/-- Recursively grown binary tree $T_w$ encoding the odd integer $(1w1)_2$. -/
def growthTree (w : List (Fin 2)) : BinaryTree Unit :=
  w.foldl (fun T a ↦ if a = 0 then T △ T.right else T.left △ T) (.nil △ .nil)

lemma growthTree_def (w : List (Fin 2)) :
    growthTree w =
      w.foldl (fun T a ↦ if a = 0 then T △ T.right else T.left △ T) (.nil △ .nil) :=
  rfl

/-- Base growth tree $T_\varepsilon = [\bullet, \bullet]$ encoding $t = 3$. -/
@[simp, grind =]
lemma growthTree_nil : growthTree [] = .nil △ .nil := rfl

lemma growthTree_append_singleton (w : List (Fin 2)) (a : Fin 2) :
    growthTree (w ++ [a]) =
      if a = 0 then growthTree w △ (growthTree w).right
      else (growthTree w).left △ growthTree w := by
  simp [growthTree_def, List.foldl_append]

/-- Left growth step $T_{w0} = [T_w, T_w^+]$. -/
@[simp, grind =]
lemma growthTree_append_zero (w : List (Fin 2)) :
    growthTree (w ++ [0]) = growthTree w △ (growthTree w).right := by
  simp [growthTree_append_singleton]

/-- Right growth step $T_{w1} = [T_w^-, T_w]$. -/
@[simp, grind =]
lemma growthTree_append_one (w : List (Fin 2)) :
    growthTree (w ++ [1]) = (growthTree w).left △ growthTree w := by
  simp [growthTree_append_singleton]

lemma left_growthTree_nil : (growthTree []).left = .nil := rfl
lemma right_growthTree_nil : (growthTree []).right = .nil := rfl

lemma left_growthTree_append_zero (w : List (Fin 2)) :
    (growthTree (w ++ [0])).left = growthTree w := by
  simp

lemma right_growthTree_append_zero (w : List (Fin 2)) :
    (growthTree (w ++ [0])).right = (growthTree w).right := by
  simp

lemma left_growthTree_append_one (w : List (Fin 2)) :
    (growthTree (w ++ [1])).left = (growthTree w).left := by
  simp

lemma right_growthTree_append_one (w : List (Fin 2)) :
    (growthTree (w ++ [1])).right = growthTree w := by
  simp

lemma growthTree_ne_nil (w : List (Fin 2)) : growthTree w ≠ .nil := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a _ =>
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;> simp

private lemma height_left_le (T : BinaryTree Unit) : T.left.height ≤ T.height := by
  cases T with
  | nil => simp
  | node _ l r => simp; omega

private lemma height_right_le (T : BinaryTree Unit) : T.right.height ≤ T.height := by
  cases T with
  | nil => simp
  | node _ l r => simp; omega

/-- Depth of the growth tree $T_w$ equals $|w| + 1$. -/
@[simp, grind =]
lemma height_growthTree (w : List (Fin 2)) : (growthTree w).height = w.length + 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · rw [growthTree_append_zero, List.length_append, List.length_singleton, BinaryTree.height,
        Nat.max_eq_left (height_right_le (growthTree w)), ih]
    · rw [growthTree_append_one, List.length_append, List.length_singleton, BinaryTree.height,
        Nat.max_eq_right (height_left_le (growthTree w)), ih]

/-! ### One-sided sequence space and simple random walk -/

/-- Left shift $\theta(\omega)_k = \omega_{k+1}$ on binary sequences $\mathbb{N} \to \{0,1\}$. -/
def shiftSeq (ω : ℕ → Fin 2) : ℕ → Fin 2 :=
  fun k ↦ ω (k + 1)

lemma shiftSeq_def (ω : ℕ → Fin 2) : shiftSeq ω = fun k ↦ ω (k + 1) := rfl

@[simp, grind =]
lemma shiftSeq_apply (ω : ℕ → Fin 2) (k : ℕ) : shiftSeq ω k = ω (k + 1) := rfl

@[fun_prop]
lemma measurable_shiftSeq : Measurable shiftSeq :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (k + 1)

/-- Prepending a binary digit $a \in \{0,1\}$ to a sequence $\omega \in \{0,1\}^{\mathbb{N}}$. -/
def consSeq (a : Fin 2) (ω : ℕ → Fin 2) : ℕ → Fin 2
  | 0 => a
  | k + 1 => ω k

lemma consSeq_def (a : Fin 2) (ω : ℕ → Fin 2) :
    consSeq a ω = fun k ↦ match k with | 0 => a | k + 1 => ω k := by
  funext k
  cases k <;> rfl

@[simp, grind =]
lemma consSeq_zero (a : Fin 2) (ω : ℕ → Fin 2) : consSeq a ω 0 = a := rfl

@[simp, grind =]
lemma consSeq_succ (a : Fin 2) (ω : ℕ → Fin 2) (k : ℕ) : consSeq a ω (k + 1) = ω k := rfl

@[simp, grind =]
lemma shiftSeq_consSeq (a : Fin 2) (ω : ℕ → Fin 2) : shiftSeq (consSeq a ω) = ω := rfl

@[simp]
lemma consSeq_eval_zero_shiftSeq (ω : ℕ → Fin 2) : consSeq (ω 0) (shiftSeq ω) = ω := by
  funext k
  cases k <;> rfl

@[fun_prop]
lemma measurable_consSeq (a : Fin 2) : Measurable (consSeq a) := by
  refine Measurable.of_eval fun k ↦ ?_
  cases k with
  | zero => exact measurable_const
  | succ k => exact measurable_pi_apply k

lemma prefixList_succ_shiftSeq (n : ℕ) (ω : ℕ → Fin 2) :
    ProbabilityTheory.prefixList (n + 1) ω =
      ω 0 :: ProbabilityTheory.prefixList n (shiftSeq ω) := by
  rw [ProbabilityTheory.prefixList_def, List.ofFn_succ, ProbabilityTheory.prefixList_def]
  rfl

lemma wordCylinder_cons (a : Fin 2) (w : List (Fin 2)) :
    ProbabilityTheory.wordCylinder (a :: w) =
      {ω : ℕ → Fin 2 | ω 0 = a} ∩ shiftSeq ⁻¹' ProbabilityTheory.wordCylinder w := by
  ext ω
  simp only [ProbabilityTheory.mem_wordCylinder_iff, List.length_cons, prefixList_succ_shiftSeq,
    List.cons.injEq, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]

private lemma fairBernoulliTreeMeasure_two_smul_restrict_map_shiftSeq (a : Fin 2) :
    (2 : ℝ≥0∞) •
        (ProbabilityTheory.fairBernoulliTreeMeasure.restrict {ω : ℕ → Fin 2 | ω 0 = a}).map
          shiftSeq =
      ProbabilityTheory.fairBernoulliTreeMeasure := by
  refine ProbabilityTheory.eq_treePathMeasure_of_forall_wordCylinder
    ProbabilityTheory.fairBernoulliTransition_nonneg
    ProbabilityTheory.fairBernoulliTransition_sum fun w ↦ ?_
  rw [smul_apply, smul_eq_mul,
    Measure.map_apply measurable_shiftSeq (ProbabilityTheory.measurableSet_wordCylinder w),
    Measure.restrict_apply ((ProbabilityTheory.measurableSet_wordCylinder w).preimage
      measurable_shiftSeq),
    Set.inter_comm, ← wordCylinder_cons a w,
    ProbabilityTheory.fairBernoulliTreeMeasure_wordCylinder, List.length_cons, pow_succ',
    ENNReal.ofReal_mul (by positivity)]
  have hww :
      ProbabilityTheory.wordWeight ProbabilityTheory.fairBernoulliTransition w =
        (1 / 2 : ℝ) ^ w.length := by
    rw [← ProbabilityTheory.treePathMeasure_real_wordCylinder
        ProbabilityTheory.fairBernoulliTransition
        ProbabilityTheory.fairBernoulliTransition_nonneg
        ProbabilityTheory.fairBernoulliTransition_sum w]
    exact ProbabilityTheory.fairBernoulliTreeMeasure_real_wordCylinder w
  rw [hww, ← mul_assoc]
  have h2 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / 2 : ℝ) = 1 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  rw [h2, one_mul]

lemma fairBernoulliTreeMeasure_restrict_eval_zero (a : Fin 2) :
    ProbabilityTheory.fairBernoulliTreeMeasure.restrict {ω : ℕ → Fin 2 | ω 0 = a} =
      (1 / 2 : ℝ≥0∞) • ProbabilityTheory.fairBernoulliTreeMeasure.map (consSeq a) := by
  have hstep :
      (ProbabilityTheory.fairBernoulliTreeMeasure.restrict {ω : ℕ → Fin 2 | ω 0 = a}).map
          shiftSeq =
        (1 / 2 : ℝ≥0∞) • ProbabilityTheory.fairBernoulliTreeMeasure := by
    have h := congrArg ((1 / 2 : ℝ≥0∞) • ·)
      (fairBernoulliTreeMeasure_two_smul_restrict_map_shiftSeq a)
    have hhalf : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
      rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
    rw [smul_smul, hhalf, one_smul] at h
    exact h
  ext s hs
  have hinter : s ∩ {ω : ℕ → Fin 2 | ω 0 = a} =
      shiftSeq ⁻¹' (consSeq a ⁻¹' s) ∩ {ω : ℕ → Fin 2 | ω 0 = a} := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨hωs, rfl⟩
      exact ⟨by simpa using hωs, rfl⟩
    · rintro ⟨hωs, h0⟩
      refine ⟨?_, h0⟩
      simpa [← h0] using hωs
  rw [Measure.restrict_apply hs, hinter,
    ← Measure.restrict_apply ((hs.preimage (measurable_consSeq a)).preimage measurable_shiftSeq),
    ← Measure.map_apply measurable_shiftSeq (hs.preimage (measurable_consSeq a)), hstep,
    smul_apply, smul_apply, Measure.map_apply (measurable_consSeq a) hs]

lemma fairBernoulliTreeMeasure_inter_eval_zero_shiftSeq (a : Fin 2) {s : Set (ℕ → Fin 2)}
    (hs : MeasurableSet s) :
    ProbabilityTheory.fairBernoulliTreeMeasure
        ({ω : ℕ → Fin 2 | ω 0 = a} ∩ shiftSeq ⁻¹' s) =
      (1 / 2 : ℝ≥0∞) * ProbabilityTheory.fairBernoulliTreeMeasure s := by
  rw [Set.inter_comm, ← Measure.restrict_apply (hs.preimage measurable_shiftSeq),
    fairBernoulliTreeMeasure_restrict_eval_zero a, smul_apply,
    Measure.map_apply (measurable_consSeq a) (hs.preimage measurable_shiftSeq),
    Set.preimage_preimage]
  have hpre : (fun ω ↦ shiftSeq (consSeq a ω)) ⁻¹' s = s := by
    ext ω
    simp
  rw [hpre, smul_eq_mul]

lemma fairBernoulliTreeMeasure_eq_half_map_consSeq :
    ProbabilityTheory.fairBernoulliTreeMeasure =
      (1 / 2 : ℝ≥0∞) • ProbabilityTheory.fairBernoulliTreeMeasure.map (consSeq 0) +
        (1 / 2 : ℝ≥0∞) • ProbabilityTheory.fairBernoulliTreeMeasure.map (consSeq 1) := by
  have hs0 : MeasurableSet ({ω : ℕ → Fin 2 | ω 0 = 0} : Set (ℕ → Fin 2)) :=
    (measurableSet_singleton 0).preimage (measurable_pi_apply 0)
  have hcompl : ({ω : ℕ → Fin 2 | ω 0 = 0} : Set (ℕ → Fin 2))ᶜ =
      {ω : ℕ → Fin 2 | ω 0 = 1} := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    have h := (ω 0).isLt
    omega
  ext s hs
  rw [add_apply, ← fairBernoulliTreeMeasure_restrict_eval_zero 0,
    ← fairBernoulliTreeMeasure_restrict_eval_zero 1, ← hcompl,
    Measure.restrict_apply hs, Measure.restrict_apply hs,
    ← Set.sdiff_eq, measure_inter_add_sdiff s hs0]

/-- The one-step left shift preserves `ProbabilityTheory.fairBernoulliTreeMeasure`. -/
lemma measurePreserving_shiftSeq :
    MeasurePreserving shiftSeq ProbabilityTheory.fairBernoulliTreeMeasure
      ProbabilityTheory.fairBernoulliTreeMeasure := by
  refine ⟨measurable_shiftSeq, ?_⟩
  conv_lhs => rw [fairBernoulliTreeMeasure_eq_half_map_consSeq]
  rw [Measure.map_add _ _ measurable_shiftSeq,
    Measure.map_smul _ measurable_shiftSeq.aemeasurable,
    Measure.map_smul _ measurable_shiftSeq.aemeasurable,
    Measure.map_map measurable_shiftSeq (measurable_consSeq 0),
    Measure.map_map measurable_shiftSeq (measurable_consSeq 1)]
  have h0 : shiftSeq ∘ consSeq 0 = id := by ext ω; simp
  have h1 : shiftSeq ∘ consSeq 1 = id := by ext ω; simp
  rw [h0, h1, Measure.map_id, ← add_smul, one_div, ENNReal.inv_two_add_inv_two, one_smul]

/-- Under `ω ↦ (ω 0, shiftSeq ω)`, `ProbabilityTheory.fairBernoulliTreeMeasure` decomposes as
the product of the fair coin law on `Fin 2` and `ProbabilityTheory.fairBernoulliTreeMeasure`. -/
lemma fairBernoulliTreeMeasure_map_eval_zero_shiftSeq :
    ProbabilityTheory.fairBernoulliTreeMeasure.map (fun ω ↦ (ω 0, shiftSeq ω)) =
      (((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : Fin 2) +
          (1 / 2 : ℝ≥0∞) • Measure.dirac (1 : Fin 2))).prod
        ProbabilityTheory.fairBernoulliTreeMeasure := by
  have hm : Measurable (fun ω : ℕ → Fin 2 ↦ (ω 0, shiftSeq ω)) :=
    (measurable_pi_apply 0).prodMk measurable_shiftSeq
  conv_lhs => rw [fairBernoulliTreeMeasure_eq_half_map_consSeq]
  rw [Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
    Measure.map_smul _ hm.aemeasurable,
    Measure.map_map hm (measurable_consSeq 0), Measure.map_map hm (measurable_consSeq 1)]
  have hp0 : (fun ω : ℕ → Fin 2 ↦ (ω 0, shiftSeq ω)) ∘ consSeq 0 = Prod.mk 0 := by
    ext ω <;> simp
  have hp1 : (fun ω : ℕ → Fin 2 ↦ (ω 0, shiftSeq ω)) ∘ consSeq 1 = Prod.mk 1 := by
    ext ω <;> simp
  rw [hp0, hp1, Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left,
    Measure.dirac_prod, Measure.dirac_prod]

lemma fairBernoulliTreeMeasure_apply_split {s : Set (ℕ → Fin 2)} (hs : MeasurableSet s) :
    ProbabilityTheory.fairBernoulliTreeMeasure s =
      (1 / 2 : ℝ≥0∞) * ProbabilityTheory.fairBernoulliTreeMeasure (consSeq 0 ⁻¹' s) +
        (1 / 2 : ℝ≥0∞) * ProbabilityTheory.fairBernoulliTreeMeasure (consSeq 1 ⁻¹' s) := by
  conv_lhs => rw [fairBernoulliTreeMeasure_eq_half_map_consSeq]
  rw [add_apply, smul_apply, smul_apply,
    Measure.map_apply (measurable_consSeq 0) hs, Measure.map_apply (measurable_consSeq 1) hs,
    smul_eq_mul, smul_eq_mul]

lemma fairBernoulliTreeMeasure_real_split {s : Set (ℕ → Fin 2)} (hs : MeasurableSet s) :
    ProbabilityTheory.fairBernoulliTreeMeasure.real s =
      (1 / 2 : ℝ) * ProbabilityTheory.fairBernoulliTreeMeasure.real (consSeq 0 ⁻¹' s) +
        (1 / 2 : ℝ) * ProbabilityTheory.fairBernoulliTreeMeasure.real (consSeq 1 ⁻¹' s) := by
  have h0 : (1 / 2 : ℝ≥0∞) * ProbabilityTheory.fairBernoulliTreeMeasure (consSeq 0 ⁻¹' s) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp)
      (measure_ne_top ProbabilityTheory.fairBernoulliTreeMeasure _)
  have h1 : (1 / 2 : ℝ≥0∞) * ProbabilityTheory.fairBernoulliTreeMeasure (consSeq 1 ⁻¹' s) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp)
      (measure_ne_top ProbabilityTheory.fairBernoulliTreeMeasure _)
  rw [Measure.real, fairBernoulliTreeMeasure_apply_split hs, ENNReal.toReal_add h0 h1,
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp [Measure.real]

lemma fairBernoulliTreeMeasure_lintegral_split {f : (ℕ → Fin 2) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂ProbabilityTheory.fairBernoulliTreeMeasure =
      (1 / 2 : ℝ≥0∞) * ∫⁻ ω, f (consSeq 0 ω) ∂ProbabilityTheory.fairBernoulliTreeMeasure +
        (1 / 2 : ℝ≥0∞) * ∫⁻ ω, f (consSeq 1 ω) ∂ProbabilityTheory.fairBernoulliTreeMeasure := by
  conv_lhs => rw [fairBernoulliTreeMeasure_eq_half_map_consSeq]
  rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_map hf (measurable_consSeq 0), lintegral_map hf (measurable_consSeq 1),
    smul_eq_mul, smul_eq_mul]

lemma fairBernoulliTreeMeasure_map_split {β : Type*} [MeasurableSpace β]
    {g : (ℕ → Fin 2) → β} (hg : Measurable g) :
    ProbabilityTheory.fairBernoulliTreeMeasure.map g =
      (1 / 2 : ℝ≥0∞) •
          ProbabilityTheory.fairBernoulliTreeMeasure.map (fun ω ↦ g (consSeq 0 ω)) +
        (1 / 2 : ℝ≥0∞) •
          ProbabilityTheory.fairBernoulliTreeMeasure.map (fun ω ↦ g (consSeq 1 ω)) := by
  conv_lhs => rw [fairBernoulliTreeMeasure_eq_half_map_consSeq]
  rw [Measure.map_add _ _ hg, Measure.map_smul _ hg.aemeasurable,
    Measure.map_smul _ hg.aemeasurable,
    Measure.map_map hg (measurable_consSeq 0), Measure.map_map hg (measurable_consSeq 1)]
  rfl

/-- Signed step $\chi(a) = 2a - 1 \in \{-1, 1\}$ associated with a binary digit $a \in \{0,1\}$. -/
def stepSign (a : Fin 2) : ℤ := 2 * (a : ℤ) - 1

lemma stepSign_def (a : Fin 2) : stepSign a = 2 * (a : ℤ) - 1 := rfl
@[simp, grind =] lemma stepSign_zero : stepSign 0 = -1 := rfl
@[simp, grind =] lemma stepSign_one : stepSign 1 = 1 := rfl

lemma stepSign_eq_ite (a : Fin 2) : stepSign a = if a = 1 then 1 else -1 := by
  fin_cases a <;> rfl

/-- Single random walk increment $\xi_{k+1}(\omega) = \chi(\omega_k)$ at step `k`. -/
def walkStep (k : ℕ) (ω : ℕ → Fin 2) : ℤ := stepSign (ω k)

lemma walkStep_def (k : ℕ) (ω : ℕ → Fin 2) : walkStep k ω = stepSign (ω k) := rfl

@[fun_prop]
lemma measurable_walkStep (k : ℕ) : Measurable (walkStep k) :=
  Measurable.of_discrete.comp (measurable_pi_apply k)

@[simp, grind =]
lemma walkStep_succ_shiftSeq (k : ℕ) (ω : ℕ → Fin 2) :
    walkStep (k + 1) ω = walkStep k (shiftSeq ω) :=
  rfl

/-- Simple random walk $S_n(\omega) = \sum_{k < n} (2\omega_k - 1)$ on binary sequences. -/
def walk (n : ℕ) (ω : ℕ → Fin 2) : ℤ := ∑ k ∈ Finset.range n, walkStep k ω

lemma walk_def (n : ℕ) (ω : ℕ → Fin 2) :
    walk n ω = ∑ k ∈ Finset.range n, walkStep k ω :=
  rfl

@[simp, grind =]
lemma walk_zero (ω : ℕ → Fin 2) : walk 0 ω = 0 := by
  simp [walk_def]

lemma walk_succ (n : ℕ) (ω : ℕ → Fin 2) : walk (n + 1) ω = walk n ω + walkStep n ω := by
  simp [walk_def, Finset.sum_range_succ]

lemma walk_succ_shiftSeq (n : ℕ) (ω : ℕ → Fin 2) :
    walk (n + 1) ω = stepSign (ω 0) + walk n (shiftSeq ω) := by
  rw [walk_def, Finset.sum_range_succ', walkStep_def, add_comm]
  rfl

lemma walk_consSeq (a : Fin 2) (n : ℕ) (ω : ℕ → Fin 2) :
    walk (n + 1) (consSeq a ω) = stepSign a + walk n ω := by
  rw [walk_succ_shiftSeq, consSeq_zero, shiftSeq_consSeq]

/-- After `n` steps, the simple random walk equals the balance of the length-`n` prefix word. -/
lemma walk_eq_wordBalance_prefixList (n : ℕ) (ω : ℕ → Fin 2) :
    walk n ω = wordBalance (ProbabilityTheory.prefixList n ω) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [walk_succ, ProbabilityTheory.prefixList_succ, wordBalance_append, ih, walkStep_def]
    have hsingle : wordBalance [ω n] = stepSign (ω n) := by
      rcases (by omega : ω n = 0 ∨ ω n = 1) with h | h <;> simp [h]
    rw [hsingle]

lemma walk_eq_wordBalance_of_mem_wordCylinder {u : List (Fin 2)} {ω : ℕ → Fin 2}
    (hω : ω ∈ ProbabilityTheory.wordCylinder u) :
    walk u.length ω = wordBalance u := by
  rw [walk_eq_wordBalance_prefixList, ProbabilityTheory.mem_wordCylinder_iff.mp hω]

@[fun_prop]
lemma measurable_walk (n : ℕ) : Measurable (walk n) := by
  rw [show walk n = fun ω ↦ ∑ k ∈ Finset.range n, walkStep k ω from rfl]
  exact Finset.measurable_sum _ fun k _ ↦ measurable_walkStep k

lemma stronglyMeasurable_walk_prefixFiltration (n : ℕ) :
    StronglyMeasurable[ProbabilityTheory.prefixFiltration (Fin 2) n] (walk n) := by
  have h : walk n = fun ω ↦ wordBalance (ProbabilityTheory.prefixList n ω) := by
    ext ω
    exact walk_eq_wordBalance_prefixList n ω
  rw [h]
  exact ProbabilityTheory.stronglyMeasurable_comp_prefixList n wordBalance

/-! ### Tree stopping times and Tarłowski's representation theorem -/

/-- Stopping time $\tau_T(\omega)$ measuring the exit depth of $\omega$ in a binary tree `T`. -/
def treeStoppingTime : BinaryTree Unit → (ℕ → Fin 2) → ℕ
  | .nil, _ => 0
  | .node _ l r, ω =>
    1 + if ω 0 = 0 then treeStoppingTime l (shiftSeq ω) else treeStoppingTime r (shiftSeq ω)

lemma treeStoppingTime_def (T : BinaryTree Unit) (ω : ℕ → Fin 2) :
    treeStoppingTime T ω =
      match T with
      | .nil => 0
      | .node _ l r =>
        1 + if ω 0 = 0 then treeStoppingTime l (shiftSeq ω)
          else treeStoppingTime r (shiftSeq ω) := by
  cases T <;> rfl

@[simp, grind =]
lemma treeStoppingTime_nil (ω : ℕ → Fin 2) : treeStoppingTime .nil ω = 0 := rfl

@[simp, grind =]
lemma treeStoppingTime_node (l r : BinaryTree Unit) (ω : ℕ → Fin 2) :
    treeStoppingTime (l △ r) ω =
      1 + if ω 0 = 0 then treeStoppingTime l (shiftSeq ω) else treeStoppingTime r (shiftSeq ω) :=
  rfl

lemma treeStoppingTime_node_consSeq (l r : BinaryTree Unit) (a : Fin 2) (ω : ℕ → Fin 2) :
    treeStoppingTime (l △ r) (consSeq a ω) =
      1 + if a = 0 then treeStoppingTime l ω else treeStoppingTime r ω := by
  rw [treeStoppingTime_node, consSeq_zero, shiftSeq_consSeq]

lemma one_le_treeStoppingTime_growthTree (w : List (Fin 2)) (ω : ℕ → Fin 2) :
    1 ≤ treeStoppingTime (growthTree w) ω := by
  have hne := growthTree_ne_nil w
  rw [← BinaryTree.left_node_right_eq_self hne, treeStoppingTime_node]
  omega

lemma treeStoppingTime_le_height (T : BinaryTree Unit) (ω : ℕ → Fin 2) :
    treeStoppingTime T ω ≤ T.height := by
  induction T using BinaryTree.unitRecOn generalizing ω with
  | base => simp
  | ind l r ihl ihr =>
    rw [treeStoppingTime_node, BinaryTree.height]
    have hl := ihl (shiftSeq ω)
    have hr := ihr (shiftSeq ω)
    split_ifs <;> omega

lemma treeStoppingTime_growthTree_le (w : List (Fin 2)) (ω : ℕ → Fin 2) :
    treeStoppingTime (growthTree w) ω ≤ w.length + 1 :=
  (treeStoppingTime_le_height (growthTree w) ω).trans_eq (height_growthTree w)

lemma treeStoppingTime_eq_of_prefixList_eq_of_le {T : BinaryTree Unit} {n : ℕ}
    {ω₁ ω₂ : ℕ → Fin 2} (hle : treeStoppingTime T ω₁ ≤ n)
    (hpre : ProbabilityTheory.prefixList n ω₁ = ProbabilityTheory.prefixList n ω₂) :
    treeStoppingTime T ω₁ = treeStoppingTime T ω₂ := by
  induction T using BinaryTree.unitRecOn generalizing n ω₁ ω₂ with
  | base => simp
  | ind l r ihl ihr =>
    rcases n with _ | k
    · simp at hle
    · rw [prefixList_succ_shiftSeq, prefixList_succ_shiftSeq] at hpre
      injection hpre with h0 htail
      rw [treeStoppingTime_node, treeStoppingTime_node, ← h0]
      split_ifs with h
      · have hle' : treeStoppingTime l (shiftSeq ω₁) ≤ k := by
          rw [treeStoppingTime_node] at hle
          split_ifs at hle
          omega
        rw [ihl hle' htail]
      · have hle' : treeStoppingTime r (shiftSeq ω₁) ≤ k := by
          rw [treeStoppingTime_node] at hle
          split_ifs at hle
          omega
        rw [ihr hle' htail]

lemma treeStoppingTime_eq_of_prefixList_eq (T : BinaryTree Unit) {ω₁ ω₂ : ℕ → Fin 2}
    (hpre : ProbabilityTheory.prefixList T.height ω₁ =
      ProbabilityTheory.prefixList T.height ω₂) :
    treeStoppingTime T ω₁ = treeStoppingTime T ω₂ :=
  treeStoppingTime_eq_of_prefixList_eq_of_le (treeStoppingTime_le_height T ω₁) hpre

@[fun_prop]
lemma measurable_treeStoppingTime (T : BinaryTree Unit) : Measurable (treeStoppingTime T) := by
  induction T using BinaryTree.unitRecOn with
  | base =>
    change Measurable (fun _ : ℕ → Fin 2 ↦ (0 : ℕ))
    exact measurable_const
  | ind l r ihl ihr =>
    have hs0 : MeasurableSet ({ω : ℕ → Fin 2 | ω 0 = 0} : Set (ℕ → Fin 2)) :=
      (measurableSet_singleton 0).preimage (measurable_pi_apply 0)
    have hite : Measurable (fun ω : ℕ → Fin 2 ↦
        if ω 0 = 0 then treeStoppingTime l (shiftSeq ω) else treeStoppingTime r (shiftSeq ω)) :=
      Measurable.ite hs0 (ihl.comp measurable_shiftSeq) (ihr.comp measurable_shiftSeq)
    exact measurable_const.add hite

/-- Every tree exit time `treeStoppingTime T` is a stopping time for
`ProbabilityTheory.prefixFiltration (Fin 2)`. -/
lemma isStoppingTime_treeStoppingTime (T : BinaryTree Unit) :
    MeasureTheory.IsStoppingTime (ProbabilityTheory.prefixFiltration (Fin 2))
      (fun ω ↦ (treeStoppingTime T ω : WithTop ℕ)) := by
  intro i
  rw [ProbabilityTheory.prefixFiltration_apply]
  refine ⟨{w : List (Fin 2) | ∃ ω, ProbabilityTheory.prefixList i ω = w ∧
      treeStoppingTime T ω ≤ i}, trivial, ?_⟩
  ext ω₁
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [← WithTop.coe_natCast (treeStoppingTime T ω₁), Nat.cast_id, WithTop.coe_le_coe]
  constructor
  · rintro ⟨ω₂, hpre, hle⟩
    rwa [← treeStoppingTime_eq_of_prefixList_eq_of_le hle hpre]
  · intro hle
    exact ⟨ω₁, rfl, hle⟩

@[fun_prop]
lemma measurable_walk_treeStoppingTime (T : BinaryTree Unit) :
    Measurable (fun ω ↦ walk (treeStoppingTime T ω) ω) := by
  intro s _
  have hpre : (fun ω ↦ walk (treeStoppingTime T ω) ω) ⁻¹' s =
      ⋃ n : ℕ, {ω : ℕ → Fin 2 | treeStoppingTime T ω = n} ∩ (walk n) ⁻¹' s := by
    ext ω
    simp
  rw [hpre]
  refine MeasurableSet.iUnion fun n ↦ MeasurableSet.inter ?_ ?_
  · exact (measurableSet_singleton n).preimage (measurable_treeStoppingTime T)
  · exact MeasurableSet.of_discrete.preimage (measurable_walk n)

/-- Law $\mathcal{E}(T) = \mathcal{L}(S_{\tau_T})$ of the simple random walk stopped at the
exit time $\tau_T$ of a binary tree `T`. -/
noncomputable def treeLaw (T : BinaryTree Unit) : Measure ℤ :=
  Measure.map (fun ω ↦ walk (treeStoppingTime T ω) ω) ProbabilityTheory.fairBernoulliTreeMeasure

lemma treeLaw_def (T : BinaryTree Unit) :
    treeLaw T = Measure.map (fun ω ↦ walk (treeStoppingTime T ω) ω)
      ProbabilityTheory.fairBernoulliTreeMeasure :=
  rfl

/-- The stopped walk law `treeLaw T` is a probability measure on `ℤ`. -/
instance instIsProbabilityMeasure_treeLaw (T : BinaryTree Unit) :
    IsProbabilityMeasure (treeLaw T) :=
  ⟨by rw [treeLaw_def, Measure.map_apply (measurable_walk_treeStoppingTime T) .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Base tree law $\mathcal{E}(\bullet) = \delta_0$. -/
@[simp]
lemma treeLaw_nil : treeLaw .nil = Measure.dirac 0 := by
  rw [treeLaw_def]
  simp only [treeStoppingTime_nil, walk_zero]
  rw [Measure.map_const, measure_univ, one_smul]

/-- Tree-law recurrence $\mathcal{E}([l, r]) = \Phi(\mathcal{E}(l), \mathcal{E}(r))$. -/
@[simp]
lemma treeLaw_node (l r : BinaryTree Unit) :
    treeLaw (l △ r) = phiMeasure (treeLaw l) (treeLaw r) := by
  rw [treeLaw_def, fairBernoulliTreeMeasure_map_split (measurable_walk_treeStoppingTime (l △ r))]
  have h0 : (fun ω ↦ walk (treeStoppingTime (l △ r) (consSeq 0 ω)) (consSeq 0 ω)) =
      (· + (-1 : ℤ)) ∘ (fun ω ↦ walk (treeStoppingTime l ω) ω) := by
    ext ω
    simp only [treeStoppingTime_node_consSeq, ↓reduceIte, Function.comp_apply]
    rw [Nat.add_comm 1 _, walk_consSeq, stepSign_zero, add_comm]
  have h1 : (fun ω ↦ walk (treeStoppingTime (l △ r) (consSeq 1 ω)) (consSeq 1 ω)) =
      (· + (1 : ℤ)) ∘ (fun ω ↦ walk (treeStoppingTime r ω) ω) := by
    ext ω
    simp only [treeStoppingTime_node_consSeq, one_ne_zero, ↓reduceIte, Function.comp_apply]
    rw [Nat.add_comm 1 _, walk_consSeq, stepSign_one, add_comm]
  rw [h0, h1, ← Measure.map_map (measurable_add_const (-1)) (measurable_walk_treeStoppingTime l),
    ← Measure.map_map (measurable_add_const 1) (measurable_walk_treeStoppingTime r),
    ← shiftMeasure_def, ← shiftMeasure_def, ← treeLaw_def, ← treeLaw_def, phiMeasure_def]

private lemma treeLaw_growthTree_triple (w : List (Fin 2)) :
    treeLaw (growthTree w) = wordMeasure w ∧
      treeLaw (growthTree w).left = deconvMeasure (oddPrefixCode w + 1) ∧
      treeLaw (growthTree w).right = deconvMeasure (oddPrefixCode w) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨?_, ?_, ?_⟩
    · rw [growthTree_nil, treeLaw_node, treeLaw_nil, wordMeasure_nil]
    · simp
    · simp
  | append_singleton w a ih =>
    rcases ih with ⟨ih_self, ih_left, ih_right⟩
    have hp : 1 ≤ oddPrefixCode w := one_le_oddPrefixCode w
    rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl
    · have hleft' : treeLaw (growthTree w) = deconvMeasure (oddPrefixCode (w ++ [0]) + 1) := by
        rw [ih_self, wordMeasure_def, oddCode_eq_two_mul_oddPrefixCode_add_one,
          oddPrefixCode_append_zero]
      have hright' : treeLaw (growthTree w).right = deconvMeasure (oddPrefixCode (w ++ [0])) := by
        rw [ih_right, oddPrefixCode_append_zero, deconvMeasure_two_mul hp]
      refine ⟨?_, ?_, ?_⟩
      · rw [growthTree_append_zero, treeLaw_node, hleft', hright', wordMeasure_def,
          oddCode_eq_two_mul_oddPrefixCode_add_one,
          deconvMeasure_two_mul_add_one (one_le_oddPrefixCode (w ++ [0]))]
      · simpa [growthTree_append_zero] using hleft'
      · simpa [growthTree_append_zero] using hright'
    · have hleft' :
          treeLaw (growthTree w).left = deconvMeasure (oddPrefixCode (w ++ [1]) + 1) := by
        rw [ih_left, oddPrefixCode_append_one,
          show 2 * oddPrefixCode w + 1 + 1 = 2 * (oddPrefixCode w + 1) by omega,
          deconvMeasure_two_mul (by omega)]
      have hright' : treeLaw (growthTree w) = deconvMeasure (oddPrefixCode (w ++ [1])) := by
        rw [ih_self, wordMeasure_def, oddCode_eq_two_mul_oddPrefixCode_add_one,
          oddPrefixCode_append_one]
      refine ⟨?_, ?_, ?_⟩
      · rw [growthTree_append_one, treeLaw_node, hleft', hright', wordMeasure_def,
          oddCode_eq_two_mul_oddPrefixCode_add_one,
          deconvMeasure_two_mul_add_one (one_le_oddPrefixCode (w ++ [1]))]
      · simpa [growthTree_append_one] using hleft'
      · simpa [growthTree_append_one] using hright'

/-- Tarłowski's tree representation theorem: the law $\mathcal{E}(T_w)$ of the random walk
stopped at $\tau_{T_w}$ equals the deconvolved measure $P_w = P_{(1w1)_2}$. -/
lemma treeLaw_growthTree (w : List (Fin 2)) : treeLaw (growthTree w) = wordMeasure w :=
  (treeLaw_growthTree_triple w).1

lemma treeLaw_growthTree_left (w : List (Fin 2)) :
    treeLaw (growthTree w).left = deconvMeasure (oddPrefixCode w + 1) :=
  (treeLaw_growthTree_triple w).2.1

lemma treeLaw_growthTree_right (w : List (Fin 2)) :
    treeLaw (growthTree w).right = deconvMeasure (oddPrefixCode w) :=
  (treeLaw_growthTree_triple w).2.2

end Papers.arxiv_2608_24948
