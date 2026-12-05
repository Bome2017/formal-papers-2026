module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Growing Alphabets in
   Canonical Shuffle Experiments: Likelihood-Ratio Laws, Estimation Bounds, and Low-Budget
   Equivariant Design", arXiv:2603.18080 (v2), https://arxiv.org/abs/2603.18080v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_18080.OrbitTemplates
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.Compact

/-!
# Singleton GRR Template and Global Template Slope Optimization

This module formalizes the template-optimization core of Section 11
of Alex Shvets, *"Growing Alphabets in Canonical Shuffle Experiments: Likelihood-Ratio Laws,
Estimation Bounds, and Low-Budget Equivariant Design"* (`arXiv:2603.18080v2`) under standard Lean
axioms (Theorem 11.3 and Remark 11.4 follow in `Papers/arxiv_2603_18080/EquivariantOptMain.lean`):

1. **Singleton GRR template and two-level subset-selection formulas**
   (`SingletonTemplateAndTwoLevel`): the singleton GRR template $a_\ast$ (`singGRRTemplate`),
   its invariants $A, B$, and excess $E_d$ (`tmplA`, `tmplB`,
   `tmplExcess`), together with the two-level signal, budget, slope, derivative, and maximum
   formulas (`twoLevelSignal`, `twoLevelBudget`, `twoLevel_slope_properties`,
   `\label{eq:two-level-sc}`–`\label{eq:two-level-max}`).
2. **Global template slope optimization** (`TemplateSlopeOptimization`): for $d \ge 3$ and any
positive template
   $a : \mathrm{Fin}\,d \to \mathbb{R}$ summing to $d$, interior KKT stationarity and
   depressed-cubic monotonicity prove that `tmplExcess d a` is nonnegative (`tmplExcess_nonneg`)
   and vanishes on informative templates ($B > d$) if and only if $a$ is a coordinate permutation
   of `singGRRTemplate d` (`tmplExcess_eq_zero_iff_perm_singGRRTemplate`,
   `template_slope_le_and_eq_iff`).
3. **Two-level reduction at fixed second moment** (`TwoLevelFixedSecondMoment`, Lemma 11.2): for
$d \ge 2$ and $B > d$ with the fixed-second-moment slice
   $\mathcal{K}_B$ (`fixedSecondMomentSlice`) nonempty, `tmplA` attains its minimum on
   $\mathcal{K}_B$, every minimizer takes at most two distinct coordinate values, and consequently
   $\sum_{i=1}^d 1/a_i \ge s/\alpha + (d - s)/\beta$ for some $s \in \{1, \dots, d - 1\}$ and
   $\alpha > \beta > 0$ matching the first and second moments (`two_level_template_reduction`).

## Main declarations

- `Papers.arxiv_2603_18080.singGRRTemplate`, `Papers.arxiv_2603_18080.tmplA`,
  `Papers.arxiv_2603_18080.tmplB`, `Papers.arxiv_2603_18080.tmplExcess`
- `Papers.arxiv_2603_18080.singGRRTemplate_invariants`,
  `Papers.arxiv_2603_18080.twoLevelSignal`, `Papers.arxiv_2603_18080.twoLevelBudget`,
  `Papers.arxiv_2603_18080.twoLevel_slope_properties`
- `Papers.arxiv_2603_18080.tmplExcess_nonneg`,
  `Papers.arxiv_2603_18080.tmplExcess_eq_zero_iff_perm_singGRRTemplate`,
  `Papers.arxiv_2603_18080.template_slope_le_and_eq_iff`
- `Papers.arxiv_2603_18080.fixedSecondMomentSlice`,
  `Papers.arxiv_2603_18080.two_level_template_reduction`

## Source correspondence

- `04__.tex` (`arXiv:2603.18080v2`), Section 11
  (Lemma 11.2 `\label{lem:two-level-template}` and Equations
  `\label{eq:grr-template}`–`\label{eq:orbit-global-slope}` in the proof of
  `\label{thm:equivariant-opt}`).
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Finset
open scoped BigOperators

namespace Papers.arxiv_2603_18080

/-! ### Singleton GRR Template and Two-Level Subset-Selection Formulas -/

section SingletonTemplateAndTwoLevel

/-- Singleton GRR template $a_\ast$:
$a_{\ast, 0} = \frac{d \sqrt{d - 1}}{\sqrt{d - 1} + d - 1}$ and
$a_{\ast, x} = \frac{d}{\sqrt{d - 1} + d - 1}$ for $x \ne 0$. -/
noncomputable def singGRRTemplate (d : ℕ) (x : Fin d) : ℝ :=
  if x.1 = 0 then (d : ℝ) * lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
  else (d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1)

lemma singGRRTemplate_def (d : ℕ) :
    singGRRTemplate d = fun x : Fin d ↦
      if x.1 = 0 then (d : ℝ) * lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
      else (d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1) := by
  rfl

@[simp, grind =]
lemma singGRRTemplate_apply (d : ℕ) (x : Fin d) :
    singGRRTemplate d x =
      if x.1 = 0 then (d : ℝ) * lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1)
      else (d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1) := by
  rfl

/-- Reciprocal sum $A(a) := \sum_{i=1}^d 1 / a_i$ of a template vector $a : \mathrm{Fin}\,d \to
\mathbb{R}$. -/
noncomputable def tmplA {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, 1 / a i

lemma tmplA_def {d : ℕ} (a : Fin d → ℝ) :
    tmplA a = ∑ i : Fin d, 1 / a i := by
  rfl

@[simp, grind =]
lemma tmplA_apply {d : ℕ} (a : Fin d → ℝ) :
    tmplA a = ∑ i : Fin d, 1 / a i := by
  rfl

/-- Squared Euclidean norm $B(a) := \sum_{i=1}^d a_i^2$ of a template vector
$a : \mathrm{Fin}\,d \to \mathbb{R}$. -/
noncomputable def tmplB {d : ℕ} (a : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (a i) ^ 2

lemma tmplB_def {d : ℕ} (a : Fin d → ℝ) :
    tmplB a = ∑ i : Fin d, (a i) ^ 2 := by
  rfl

@[simp, grind =]
lemma tmplB_apply {d : ℕ} (a : Fin d → ℝ) :
    tmplB a = ∑ i : Fin d, (a i) ^ 2 := by
  rfl

/-- Linearized slope excess
$E_d(a) := A(a) B(a) - (d + 2 \sqrt{d - 1}) B(a) + 2 d \sqrt{d - 1}$, satisfying
$E_d(a) = (A(a) B(a) - d^2) - (d + 2 \sqrt{d - 1})(B(a) - d)$. -/
noncomputable def tmplExcess (d : ℕ) (a : Fin d → ℝ) : ℝ :=
  tmplA a * tmplB a - ((d : ℝ) + 2 * lambdaThreshold d) * tmplB a +
    2 * (d : ℝ) * lambdaThreshold d

lemma tmplExcess_def (d : ℕ) (a : Fin d → ℝ) :
    tmplExcess d a =
      tmplA a * tmplB a - ((d : ℝ) + 2 * lambdaThreshold d) * tmplB a +
        2 * (d : ℝ) * lambdaThreshold d := by
  rfl

lemma tmplExcess_eq_sub (d : ℕ) (a : Fin d → ℝ) :
    tmplExcess d a =
      (tmplA a * tmplB a - (d : ℝ) ^ 2) -
        ((d : ℝ) + 2 * lambdaThreshold d) * (tmplB a - (d : ℝ)) := by
  rw [tmplExcess_def]
  ring

lemma tmplA_perm {d : ℕ} (a : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    tmplA (fun x ↦ a (σ x)) = tmplA a := by
  simp only [tmplA_def]
  exact Equiv.sum_comp σ (fun x ↦ 1 / a x)

lemma tmplB_perm {d : ℕ} (a : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    tmplB (fun x ↦ a (σ x)) = tmplB a := by
  simp only [tmplB_def]
  exact Equiv.sum_comp σ (fun x ↦ (a x) ^ 2)

@[simp]
lemma tmplExcess_perm (d : ℕ) (a : Fin d → ℝ) (σ : Equiv.Perm (Fin d)) :
    tmplExcess d (fun x ↦ a (σ x)) = tmplExcess d a := by
  simp only [tmplExcess_def, tmplA_perm, tmplB_perm]

@[simp]
lemma tmplExcess_ones (d : ℕ) :
    tmplExcess d (fun _ : Fin d ↦ (1 : ℝ)) = 0 := by
  simp only [tmplExcess_def, tmplA_def, tmplB_def, one_div_one, one_pow,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  ring

lemma le_tmplB_of_sum_eq {d : ℕ} {a : Fin d → ℝ} (hsum : ∑ i : Fin d, a i = (d : ℝ)) :
    (d : ℝ) ≤ tmplB a := by
  have hdiff : tmplB a - (d : ℝ) = ∑ i : Fin d, (a i - 1) ^ 2 := by
    have hterm : ∀ i : Fin d, (a i - 1) ^ 2 = (a i) ^ 2 - 2 * a i + 1 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← tmplB_def, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    ring
  have hnn : 0 ≤ ∑ i : Fin d, (a i - 1) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

lemma tmplB_eq_iff_forall_eq_one {d : ℕ} {a : Fin d → ℝ} (hsum : ∑ i : Fin d, a i = (d : ℝ)) :
    tmplB a = (d : ℝ) ↔ ∀ i : Fin d, a i = 1 := by
  have hdiff : tmplB a - (d : ℝ) = ∑ i : Fin d, (a i - 1) ^ 2 := by
    have hterm : ∀ i : Fin d, (a i - 1) ^ 2 = (a i) ^ 2 - 2 * a i + 1 := fun _ ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← tmplB_def, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    ring
  rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp [sub_eq_zero]

private lemma sum_fin_split_zero {d : ℕ} (hd : 1 ≤ d) {f : Fin d → ℝ} {v₀ v₁ : ℝ}
    (h0 : f ⟨0, by omega⟩ = v₀) (h1 : ∀ x : Fin d, x.1 ≠ 0 → f x = v₁) :
    ∑ x : Fin d, f x = v₀ + ((d : ℝ) - 1) * v₁ := by
  let z0 : Fin d := ⟨0, by omega⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ z0), h0]
  have hcongr : ∑ x ∈ Finset.univ.erase z0, f x = ∑ _x ∈ Finset.univ.erase z0, v₁ :=
    Finset.sum_congr rfl fun x hx ↦ h1 x (fun hx0 ↦ (Finset.mem_erase.mp hx).1 (Fin.ext hx0))
  rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ z0),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]

/-- Positivity of `singGRRTemplate d x` for $d \ge 3$. -/
theorem singGRRTemplate_pos {d : ℕ} (hd : 3 ≤ d) (x : Fin d) :
    0 < singGRRTemplate d x := by
  have hls : 1 < lambdaThreshold d := one_lt_lambdaThreshold hd
  have hden : 0 < lambdaThreshold d + (d : ℝ) - 1 := grrDen_pos (by omega) (by linarith)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [singGRRTemplate_apply]
  split_ifs <;> positivity

/-- Normalization $\sum_{x=1}^d a_{\ast, x} = d$ for `singGRRTemplate d`. -/
theorem sum_singGRRTemplate {d : ℕ} (hd : 3 ≤ d) :
    ∑ x : Fin d, singGRRTemplate d x = (d : ℝ) := by
  have hls : 1 < lambdaThreshold d := one_lt_lambdaThreshold hd
  have hden : lambdaThreshold d + (d : ℝ) - 1 ≠ 0 := (grrDen_pos (by omega) (by linarith)).ne'
  rw [sum_fin_split_zero (by omega : 1 ≤ d)
    (v₀ := (d : ℝ) * lambdaThreshold d / (lambdaThreshold d + (d : ℝ) - 1))
    (v₁ := (d : ℝ) / (lambdaThreshold d + (d : ℝ) - 1))
    (by simp [singGRRTemplate_apply])
    (fun x hx ↦ by simp [singGRRTemplate_apply, hx])]
  field_simp
  ring

/-- Invariants $A, B$, excess $= 0$, and optimal slope $1 / (d + 2 \sqrt{d - 1})$ of
`singGRRTemplate d`. -/
theorem singGRRTemplate_invariants {d : ℕ} (hd : 3 ≤ d) :
    (d : ℝ) < tmplB (singGRRTemplate d) ∧
    tmplExcess d (singGRRTemplate d) = 0 ∧
    (tmplB (singGRRTemplate d) - (d : ℝ)) /
        (tmplA (singGRRTemplate d) * tmplB (singGRRTemplate d) - (d : ℝ) ^ 2) =
      1 / ((d : ℝ) + 2 * lambdaThreshold d) := by
  set k := lambdaThreshold d
  have hk1 : 1 < k := one_lt_lambdaThreshold hd
  have hk0 : k ≠ 0 := by linarith
  have hk_sq : k ^ 2 = (d : ℝ) - 1 := sq_lambdaThreshold (by omega)
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hden_pos : 0 < k + (d : ℝ) - 1 := grrDen_pos (by omega) (by linarith)
  have hden : k + (d : ℝ) - 1 ≠ 0 := hden_pos.ne'
  have hA : tmplA (singGRRTemplate d) =
      (k + (d : ℝ) - 1) * (1 + ((d : ℝ) - 1) * k) / ((d : ℝ) * k) := by
    rw [tmplA_def, sum_fin_split_zero (by omega : 1 ≤ d)
      (v₀ := (k + (d : ℝ) - 1) / ((d : ℝ) * k))
      (v₁ := (k + (d : ℝ) - 1) / (d : ℝ))
      (by simp [singGRRTemplate_apply, k])
      (fun x hx ↦ by simp [singGRRTemplate_apply, hx, k])]
    field_simp
  have hB : tmplB (singGRRTemplate d) =
      (d : ℝ) ^ 2 * (k ^ 2 + (d : ℝ) - 1) / (k + (d : ℝ) - 1) ^ 2 := by
    rw [tmplB_def, sum_fin_split_zero (by omega : 1 ≤ d)
      (v₀ := ((d : ℝ) * k / (k + (d : ℝ) - 1)) ^ 2)
      (v₁ := ((d : ℝ) / (k + (d : ℝ) - 1)) ^ 2)
      (by simp [singGRRTemplate_apply, k])
      (fun x hx ↦ by simp [singGRRTemplate_apply, hx, k])]
    field_simp
    ring
  have hB_gt : (d : ℝ) < tmplB (singGRRTemplate d) := by
    rw [hB, lt_div_iff₀ (sq_pos_of_pos hden_pos)]
    have hdiff : (d : ℝ) ^ 2 * (k ^ 2 + (d : ℝ) - 1) - (d : ℝ) * (k + (d : ℝ) - 1) ^ 2 =
        (d : ℝ) * ((d : ℝ) - 1) * (k - 1) ^ 2 := by
      rw [show (d : ℝ) = k ^ 2 + 1 by linarith]
      ring
    have hpos : 0 < (d : ℝ) * ((d : ℝ) - 1) * (k - 1) ^ 2 :=
      mul_pos (mul_pos (by linarith) (by linarith)) (sq_pos_of_pos (by linarith))
    linarith
  have hex : tmplExcess d (singGRRTemplate d) = 0 := by
    rw [tmplExcess_def]
    change tmplA (singGRRTemplate d) * tmplB (singGRRTemplate d) -
        ((d : ℝ) + 2 * k) * tmplB (singGRRTemplate d) + 2 * (d : ℝ) * k = 0
    rw [hA, hB]
    field_simp
    rw [show (d : ℝ) = k ^ 2 + 1 by linarith]
    ring
  have hAB_eq : tmplA (singGRRTemplate d) * tmplB (singGRRTemplate d) - (d : ℝ) ^ 2 =
      ((d : ℝ) + 2 * k) * (tmplB (singGRRTemplate d) - (d : ℝ)) := by
    have := tmplExcess_eq_sub d (singGRRTemplate d)
    linarith
  refine ⟨hB_gt, hex, ?_⟩
  rw [hAB_eq]
  have hB_sub_ne : tmplB (singGRRTemplate d) - (d : ℝ) ≠ 0 := sub_ne_zero.mpr hB_gt.ne'
  have hdk_ne : (d : ℝ) + 2 * k ≠ 0 := by linarith
  field_simp

/-- Two-level subset-selection signal $S_s(\lambda)$. -/
noncomputable def twoLevelSignal (d s : ℕ) (lam : ℝ) : ℝ :=
  (s : ℝ) * ((d : ℝ) - (s : ℝ)) * (lam - 1) ^ 2 /
    (((d : ℝ) - 1) * ((d : ℝ) + (s : ℝ) * (lam - 1)) ^ 2)

lemma twoLevelSignal_def (d s : ℕ) (lam : ℝ) :
    twoLevelSignal d s lam =
      (s : ℝ) * ((d : ℝ) - (s : ℝ)) * (lam - 1) ^ 2 /
        (((d : ℝ) - 1) * ((d : ℝ) + (s : ℝ) * (lam - 1)) ^ 2) := by
  rfl

/-- Two-level subset-selection budget $C_s(\lambda)$. -/
noncomputable def twoLevelBudget (d s : ℕ) (lam : ℝ) : ℝ :=
  (s : ℝ) * ((d : ℝ) - (s : ℝ)) * (lam - 1) ^ 2 * (lam + 1) /
    (lam * ((d : ℝ) - 1) * ((d : ℝ) + (s : ℝ) * (lam - 1)))

lemma twoLevelBudget_def (d s : ℕ) (lam : ℝ) :
    twoLevelBudget d s lam =
      (s : ℝ) * ((d : ℝ) - (s : ℝ)) * (lam - 1) ^ 2 * (lam + 1) /
        (lam * ((d : ℝ) - 1) * ((d : ℝ) + (s : ℝ) * (lam - 1))) := by
  rfl

/-- Equations `\label{eq:two-level-slope}`, and
`\label{eq:two-level-max}`: exact slope, derivative, and global bound for two-level templates. -/
theorem twoLevel_slope_properties {d s : ℕ} (hd : 3 ≤ d) (hs1 : 1 ≤ s) (hsd : s < d)
    {lam : ℝ} (hlam : 1 < lam) :
    0 < twoLevelBudget d s lam ∧
    twoLevelSignal d s lam / twoLevelBudget d s lam =
      lam / ((lam + 1) * ((d : ℝ) + (s : ℝ) * (lam - 1))) ∧
    HasDerivAt (fun t : ℝ ↦ t / ((t + 1) * ((d : ℝ) + (s : ℝ) * (t - 1))))
      (((d : ℝ) - (s : ℝ) - (s : ℝ) * lam ^ 2) /
        ((lam + 1) ^ 2 * ((d : ℝ) + (s : ℝ) * (lam - 1)) ^ 2)) lam ∧
    twoLevelSignal d s lam / twoLevelBudget d s lam ≤
      1 / ((d : ℝ) + 2 * lambdaThreshold d) ∧
    (twoLevelSignal d s lam / twoLevelBudget d s lam =
      1 / ((d : ℝ) + 2 * lambdaThreshold d) ↔ s = 1 ∧ lam = lambdaThreshold d) := by
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hs1' : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hsd' : (s : ℝ) ≤ (d : ℝ) - 1 := by
    have : (s : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hsd
    linarith
  have hden_pos : 0 < (d : ℝ) + (s : ℝ) * (lam - 1) := by nlinarith
  have hC_pos : 0 < twoLevelBudget d s lam := by
    rw [twoLevelBudget_def]
    refine div_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith))
      (sq_pos_of_pos (by linarith))) (by linarith))
      (mul_pos (mul_pos (by linarith) (by linarith)) hden_pos)
  have hslope : twoLevelSignal d s lam / twoLevelBudget d s lam =
      lam / ((lam + 1) * ((d : ℝ) + (s : ℝ) * (lam - 1))) := by
    rw [twoLevelSignal_def, twoLevelBudget_def]
    have hs_ne : (s : ℝ) ≠ 0 := by linarith
    have hds_ne : (d : ℝ) - (s : ℝ) ≠ 0 := by linarith
    have hl1_ne : lam - 1 ≠ 0 := by linarith
    have hl_ne : lam ≠ 0 := by linarith
    have hd1_ne : (d : ℝ) - 1 ≠ 0 := by linarith
    have hl_add_ne : lam + 1 ≠ 0 := by linarith
    have hden_ne : (d : ℝ) + (s : ℝ) * (lam - 1) ≠ 0 := hden_pos.ne'
    field_simp
  have hderiv : HasDerivAt (fun t : ℝ ↦ t / ((t + 1) * ((d : ℝ) + (s : ℝ) * (t - 1))))
      (((d : ℝ) - (s : ℝ) - (s : ℝ) * lam ^ 2) /
        ((lam + 1) ^ 2 * ((d : ℝ) + (s : ℝ) * (lam - 1)) ^ 2)) lam := by
    have hd_den := ((hasDerivAt_id' lam).add_const 1).fun_mul
      ((hasDerivAt_const lam (d : ℝ)).fun_add
        (((hasDerivAt_id' lam).sub_const 1).const_mul (s : ℝ)))
    have hden0 : (lam + 1) * ((d : ℝ) + (s : ℝ) * (lam - 1)) ≠ 0 :=
      (mul_pos (by linarith) hden_pos).ne'
    convert (hasDerivAt_id' lam).fun_div hd_den hden0 using 1
    ring
  set k := lambdaThreshold d
  have hk1 : 1 < k := one_lt_lambdaThreshold hd
  have hk_sq : k ^ 2 = (d : ℝ) - 1 := sq_lambdaThreshold (by omega)
  have hgap : (lam + 1) * ((d : ℝ) + (s : ℝ) * (lam - 1)) - lam * ((d : ℝ) + 2 * k) =
      (((s : ℝ) * lam - k) ^ 2 + ((s : ℝ) - 1) * ((d : ℝ) - 1 - (s : ℝ))) / (s : ℝ) := by
    have hs_ne : (s : ℝ) ≠ 0 := by linarith
    field_simp
    nlinarith [hk_sq]
  have hterm1 : 0 ≤ ((s : ℝ) * lam - k) ^ 2 := sq_nonneg _
  have hterm2 : 0 ≤ ((s : ℝ) - 1) * ((d : ℝ) - 1 - (s : ℝ)) :=
    mul_nonneg (by linarith) (by linarith)
  have hgap_nn : 0 ≤ (lam + 1) * ((d : ℝ) + (s : ℝ) * (lam - 1)) - lam * ((d : ℝ) + 2 * k) := by
    rw [hgap]
    exact div_nonneg (add_nonneg hterm1 hterm2) (by linarith)
  have hle : twoLevelSignal d s lam / twoLevelBudget d s lam ≤ 1 / ((d : ℝ) + 2 * k) := by
    rw [hslope, div_le_div_iff₀ (mul_pos (by linarith) hden_pos) (by linarith)]
    linarith
  refine ⟨hC_pos, hslope, hderiv, hle, ?_⟩
  rw [hslope, div_eq_div_iff (mul_pos (by linarith) hden_pos).ne'
    (by linarith : (d : ℝ) + 2 * k ≠ 0)]
  constructor
  · intro heq
    have hz : ((s : ℝ) * lam - k) ^ 2 + ((s : ℝ) - 1) * ((d : ℝ) - 1 - (s : ℝ)) = 0 := by
      have hs_ne : (s : ℝ) ≠ 0 := by linarith
      have hg0 : (lam + 1) * ((d : ℝ) + (s : ℝ) * (lam - 1)) - lam * ((d : ℝ) + 2 * k) = 0 := by
        linarith
      rw [hgap, div_eq_zero_iff] at hg0
      exact hg0.resolve_right hs_ne
    have hz1 : ((s : ℝ) * lam - k) ^ 2 = 0 := by linarith
    have hz2 : ((s : ℝ) - 1) * ((d : ℝ) - 1 - (s : ℝ)) = 0 := by linarith
    have hslam : (s : ℝ) * lam = k := sub_eq_zero.mp (sq_eq_zero_iff.mp hz1)
    rcases mul_eq_zero.mp hz2 with hs_eq1 | hs_eqd1
    · have hs_nat : s = 1 := by exact_mod_cast (show (s : ℝ) = 1 by linarith)
      refine ⟨hs_nat, ?_⟩
      subst hs_nat
      simpa using hslam
    · exfalso
      have hs_val : (s : ℝ) = (d : ℝ) - 1 := by linarith
      rw [hs_val] at hslam
      have : k ^ 2 < ((d : ℝ) - 1) ^ 2 := by
        rw [hk_sq]
        nlinarith
      have : ((d : ℝ) - 1) ^ 2 < ((d : ℝ) - 1) ^ 2 * lam ^ 2 := by
        have hsq1 : 1 < lam ^ 2 := by nlinarith
        nlinarith
      nlinarith [sq_nonneg ((d : ℝ) - 1)]
  · rintro ⟨rfl, rfl⟩
    simp only [Nat.cast_one, one_mul]
    nlinarith [hk_sq]

end SingletonTemplateAndTwoLevel

/-! ### Global Template Slope Optimization via KKT Stationarity -/

section TemplateSlopeOptimization

/-- Depressed-cubic derivative test: for $B > 0$ and any $c \in \mathbb{R}$, the function
$g(x) = -B / x^2 + c x$ takes each value at most twice on $(0, \infty)$ (equivalently, any
three positive numbers $x, y, z > 0$ with $g(x) = g(y) = g(z)$ cannot be pairwise distinct). -/
private lemma eq_or_eq_of_kkt_cubic {B c x y z : ℝ} (hB : 0 < B)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxy : -B / x ^ 2 + c * x = -B / y ^ 2 + c * y)
    (hxz : -B / x ^ 2 + c * x = -B / z ^ 2 + c * z) :
    x = y ∨ x = z ∨ y = z := by
  let g : ℝ → ℝ := fun t ↦ -B / t ^ 2 + c * t
  have hg_deriv : ∀ t : ℝ, 0 < t → HasDerivAt g (2 * B / t ^ 3 + c) t := fun t ht ↦ by
    have ht0 : t ^ 2 ≠ 0 := (sq_pos_of_pos ht).ne'
    have h1 := ((hasDerivAt_const t (-B)).fun_div ((hasDerivAt_id' t).fun_pow 2) ht0).fun_add
      ((hasDerivAt_id' t).const_mul c)
    convert h1 using 1
    simp only [Nat.reduceSub, pow_one, zero_mul, zero_sub]
    push_cast
    field_simp [ht.ne']
  rcases le_or_gt 0 c with hc_nn | hc_neg
  · have hmono : StrictMonoOn g (Set.Ioi 0) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi 0)
        (fun t ht ↦ (hg_deriv t (Set.mem_Ioi.mp ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (by rw [interior_Ioi] at ht; exact ht)).hasDerivWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ioi] at ht
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hdiv : 0 < 2 * B / t ^ 3 := div_pos (by linarith) (pow_pos ht_pos 3)
      linarith
    exact Or.inl (hmono.injOn hx hy hxy)
  · have hc_pos : 0 < -c := by linarith
    have hratio_pos : 0 < 2 * B / (-c) := div_pos (by linarith) hc_pos
    let x₀ : ℝ := (2 * B / (-c)) ^ ((1 : ℝ) / 3)
    have hx₀_pos : 0 < x₀ := Real.rpow_pos_of_pos hratio_pos _
    have hx₀_cube : x₀ ^ 3 = 2 * B / (-c) := by
      change ((2 * B / (-c)) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 * B / (-c)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le]
      norm_num
    have hmono : StrictMonoOn g (Set.Ioc 0 x₀) := by
      refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioc 0 x₀)
        (fun t ht ↦ (hg_deriv t ht.1).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (by rw [interior_Ioc] at ht; exact ht.1)).hasDerivWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ioc] at ht
      have ht_pos : 0 < t := ht.1
      have ht_lt : t < x₀ := ht.2
      have hcube_lt : t ^ 3 < x₀ ^ 3 := by
        have hsq_lt : t ^ 2 < x₀ ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos ht_pos]
      rw [hx₀_cube, lt_div_iff₀ hc_pos] at hcube_lt
      have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
      rw [show 2 * B / t ^ 3 + c = (2 * B - (-c) * t ^ 3) / t ^ 3 by field_simp; ring]
      exact div_pos (by linarith) ht3_pos
    have hanti : StrictAntiOn g (Set.Ici x₀) := by
      refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici x₀)
        (fun t ht ↦ (hg_deriv t (lt_of_lt_of_le hx₀_pos ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (by
          rw [interior_Ici] at ht
          exact lt_trans hx₀_pos ht)).hasDerivWithinAt)
        fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have ht_gt : x₀ < t := Set.mem_Ioi.mp ht
      have ht_pos : 0 < t := lt_trans hx₀_pos ht_gt
      have hcube_gt : x₀ ^ 3 < t ^ 3 := by
        have hsq_gt : x₀ ^ 2 < t ^ 2 := by nlinarith
        nlinarith [sq_pos_of_pos hx₀_pos]
      rw [hx₀_cube, div_lt_iff₀ hc_pos] at hcube_gt
      have ht3_pos : 0 < t ^ 3 := pow_pos ht_pos 3
      rw [show 2 * B / t ^ 3 + c = (2 * B - (-c) * t ^ 3) / t ^ 3 by field_simp; ring]
      exact div_neg_of_neg_of_pos (by linarith) ht3_pos
    rcases le_or_gt x x₀ with hxx | hxx <;>
      rcases le_or_gt y x₀ with hyx | hyx <;>
      rcases le_or_gt z x₀ with hzx | hzx
    · exact Or.inl (hmono.injOn ⟨hx, hxx⟩ ⟨hy, hyx⟩ hxy)
    · exact Or.inl (hmono.injOn ⟨hx, hxx⟩ ⟨hy, hyx⟩ hxy)
    · exact Or.inr (Or.inl (hmono.injOn ⟨hx, hxx⟩ ⟨hz, hzx⟩ hxz))
    · exact Or.inr (Or.inr (hanti.injOn (le_of_lt hyx) (le_of_lt hzx) (hxy.symm.trans hxz)))
    · exact Or.inr (Or.inr (hmono.injOn ⟨hy, hyx⟩ ⟨hz, hzx⟩ (hxy.symm.trans hxz)))
    · exact Or.inr (Or.inl (hanti.injOn (le_of_lt hxx) (le_of_lt hzx) hxz))
    · exact Or.inl (hanti.injOn (le_of_lt hxx) (le_of_lt hyx) hxy)
    · exact Or.inl (hanti.injOn (le_of_lt hxx) (le_of_lt hyx) hxy)

/-- Exact excess evaluation for any non-constant template taking at most two distinct values. -/
private lemma tmplExcess_two_values {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha_pos : ∀ i, 0 < a i) (hsum : ∑ i : Fin d, a i = (d : ℝ))
    (hcard_le : ∀ x y z : Fin d, a x = a y ∨ a x = a z ∨ a y = a z)
    (hB_gt : (d : ℝ) < tmplB a) :
    0 ≤ tmplExcess d a ∧
      (tmplExcess d a = 0 ↔ ∃ σ : Equiv.Perm (Fin d), a = fun x ↦ singGRRTemplate d (σ x)) := by
  classical
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, ∀ j : Fin d, a j ≤ a i₀ := by
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ a hne
    exact ⟨i₀, fun j ↦ hmax j (Finset.mem_univ j)⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, ∀ j : Fin d, a j₀ ≤ a j := by
    obtain ⟨j₀, -, hmin⟩ := Finset.exists_min_image Finset.univ a hne
    exact ⟨j₀, fun j ↦ hmin j (Finset.mem_univ j)⟩
  set α := a i₀
  set β := a j₀
  have hβ_pos : 0 < β := ha_pos j₀
  have hβ_lt_α : β < α := by
    by_contra hle
    have hall_eq : ∀ i : Fin d, a i = α := fun i ↦ le_antisymm (hi₀ i) (by linarith [hj₀ i])
    have hsum_eq : ∑ i : Fin d, a i = (d : ℝ) * α := by
      simp_rw [hall_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα1 : α = 1 := mul_left_cancel₀ hd0 (by linarith)
    have hB_eq : tmplB a = (d : ℝ) := (tmplB_eq_iff_forall_eq_one hsum).mpr fun i ↦ by
      rw [hall_eq i, hα1]
    linarith
  have htwo : ∀ i : Fin d, a i = α ∨ a i = β := fun i ↦ by
    rcases hcard_le i i₀ j₀ with h1 | h2 | h3
    · exact Or.inl h1
    · exact Or.inr h2
    · exfalso; linarith
  let S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d ↦ a i = α)
  let s : ℕ := S.card
  have hi₀_mem : i₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have hj₀_nmem : j₀ ∉ S := fun hm ↦ hβ_lt_α.ne (Finset.mem_filter.mp hm).2
  have hs1 : 1 ≤ s := Finset.card_pos.mpr ⟨i₀, hi₀_mem⟩
  have hsd : s < d := by
    have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ S, fun heq ↦ hj₀_nmem (heq ▸ Finset.mem_univ j₀)⟩)
    simpa [s] using hlt
  have hval : ∀ i : Fin d, a i = if i ∈ S then α else β := fun i ↦ by
    by_cases hi : i ∈ S
    · simp [(Finset.mem_filter.mp hi).2, hi]
    · rcases htwo i with hα | hβ
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hα⟩) hi
      · simp [hβ, hi]
  have hsum_f : ∀ f : ℝ → ℝ, ∑ i : Fin d, f (a i) =
      (s : ℝ) * f α + ((d : ℝ) - (s : ℝ)) * f β := fun f ↦ by
    have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin d ↦ a i = α) (fun i ↦ f (a i))
    rw [← hsplit]
    have h1 : ∑ i ∈ S, f (a i) = (s : ℝ) * f α := by
      rw [Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2],
        Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ a i = α), f (a i) =
        ((d : ℝ) - (s : ℝ)) * f β := by
      have hcongr : ∑ i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ a i = α), f (a i) =
          ∑ _i ∈ Finset.univ.filter (fun i : Fin d ↦ ¬ a i = α), f β :=
        Finset.sum_congr rfl fun i hi ↦ by
          rcases htwo i with hα | hβ
          · exact absurd hα (Finset.mem_filter.mp hi).2
          · rw [hβ]
      have hcard_c : (Finset.univ.filter (fun i : Fin d ↦ ¬ a i = α)).card = d - s := by
        have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (fun i : Fin d ↦ a i = α)
        simp only [Finset.card_univ, Fintype.card_fin] at hc
        change s + (Finset.univ.filter (fun i : Fin d ↦ ¬ a i = α)).card = d at hc
        omega
      rw [hcongr, Finset.sum_const, hcard_c, nsmul_eq_mul, Nat.cast_sub hsd.le]
    rw [h1, h2]
  set lam := α / β
  have hlam1 : 1 < lam := (one_lt_div hβ_pos).mpr hβ_lt_α
  have hα_eq : α = lam * β := by dsimp [lam]; rw [div_mul_cancel₀ _ hβ_pos.ne']
  have hden_pos : 0 < (d : ℝ) + (s : ℝ) * (lam - 1) := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith
  have hβ_val : β = (d : ℝ) / ((d : ℝ) + (s : ℝ) * (lam - 1)) := by
    have h1 := hsum_f id
    simp only [id_eq, hsum, hα_eq] at h1
    have h2 : (d : ℝ) = β * ((d : ℝ) + (s : ℝ) * (lam - 1)) := by linarith
    exact (eq_div_iff hden_pos.ne').mpr h2.symm
  have hα_val : α = (d : ℝ) * lam / ((d : ℝ) + (s : ℝ) * (lam - 1)) := by
    rw [hα_eq, hβ_val]
    ring
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hA_val : tmplA a =
      ((d : ℝ) + (s : ℝ) * (lam - 1)) * ((s : ℝ) + ((d : ℝ) - (s : ℝ)) * lam) /
        ((d : ℝ) * lam) := by
    rw [tmplA_def, hsum_f (fun t ↦ 1 / t), hα_val, hβ_val]
    have hl0 : lam ≠ 0 := by linarith
    have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hden0 : (d : ℝ) + (s : ℝ) * (lam - 1) ≠ 0 := hden_pos.ne'
    field_simp
  have hB_val : tmplB a =
      (d : ℝ) ^ 2 * ((s : ℝ) * lam ^ 2 + ((d : ℝ) - (s : ℝ))) /
        ((d : ℝ) + (s : ℝ) * (lam - 1)) ^ 2 := by
    rw [tmplB_def, hsum_f (fun t ↦ t ^ 2), hα_val, hβ_val]
    have hden0 : (d : ℝ) + (s : ℝ) * (lam - 1) ≠ 0 := hden_pos.ne'
    field_simp
  have hS_eq : (tmplB a - (d : ℝ)) / ((d : ℝ) * ((d : ℝ) - 1)) = twoLevelSignal d s lam := by
    rw [hB_val, twoLevelSignal_def]
    have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have hden0 : (d : ℝ) + (s : ℝ) * (lam - 1) ≠ 0 := hden_pos.ne'
    field_simp
    ring
  have hC_eq : (tmplA a * tmplB a - (d : ℝ) ^ 2) / ((d : ℝ) * ((d : ℝ) - 1)) =
      twoLevelBudget d s lam := by
    rw [hA_val, hB_val, twoLevelBudget_def]
    have hd0 : (d : ℝ) ≠ 0 := hd_pos.ne'
    have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
    have hl0 : lam ≠ 0 := by linarith
    have hden0 : (d : ℝ) + (s : ℝ) * (lam - 1) ≠ 0 := hden_pos.ne'
    field_simp
    ring
  obtain ⟨hC_pos, -, -, hslope_le, hslope_eq_iff⟩ := twoLevel_slope_properties hd hs1 hsd hlam1
  set k := lambdaThreshold d
  have hk1 : 1 < k := one_lt_lambdaThreshold hd
  have hdd1_pos : 0 < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
  have hex_rel : tmplExcess d a =
      (d : ℝ) * ((d : ℝ) - 1) *
        (twoLevelBudget d s lam - ((d : ℝ) + 2 * k) * twoLevelSignal d s lam) := by
    have hB_rel : tmplB a - (d : ℝ) = (d : ℝ) * ((d : ℝ) - 1) * twoLevelSignal d s lam := by
      linarith [(div_eq_iff hdd1_pos.ne').mp hS_eq]
    have hAB_rel : tmplA a * tmplB a - (d : ℝ) ^ 2 =
        (d : ℝ) * ((d : ℝ) - 1) * twoLevelBudget d s lam := by
      linarith [(div_eq_iff hdd1_pos.ne').mp hC_eq]
    rw [tmplExcess_eq_sub, hB_rel, hAB_rel]
    change (d : ℝ) * ((d : ℝ) - 1) * twoLevelBudget d s lam -
        ((d : ℝ) + 2 * k) * ((d : ℝ) * ((d : ℝ) - 1) * twoLevelSignal d s lam) = _
    ring
  have hbud_ge : ((d : ℝ) + 2 * k) * twoLevelSignal d s lam ≤ twoLevelBudget d s lam := by
    have h1 := (div_le_div_iff₀ hC_pos (by linarith : 0 < (d : ℝ) + 2 * k)).mp hslope_le
    linarith
  refine ⟨by rw [hex_rel]; exact mul_nonneg hdd1_pos.le (sub_nonneg.mpr hbud_ge), ?_⟩
  constructor
  · intro hex0
    have hsub0 : twoLevelBudget d s lam - ((d : ℝ) + 2 * k) * twoLevelSignal d s lam = 0 := by
      rw [hex_rel, mul_eq_zero] at hex0
      exact hex0.resolve_left hdd1_pos.ne'
    have hsl_eq : twoLevelSignal d s lam / twoLevelBudget d s lam = 1 / ((d : ℝ) + 2 * k) := by
      rw [div_eq_div_iff hC_pos.ne' (by linarith : (d : ℝ) + 2 * k ≠ 0)]
      linarith
    obtain ⟨hs_eq1, hlam_eq⟩ := hslope_eq_iff.mp hsl_eq
    obtain ⟨i_star, hS_sing⟩ : ∃ i_star : Fin d, S = {i_star} := Finset.card_eq_one.mp hs_eq1
    let σ := Equiv.swap i_star ⟨0, by omega⟩
    refine ⟨σ, funext fun x ↦ ?_⟩
    simp only [hval x, singGRRTemplate_apply, hS_sing, Finset.mem_singleton]
    have hden_eq : (d : ℝ) + (s : ℝ) * (lam - 1) = k + (d : ℝ) - 1 := by
      rw [hs_eq1, hlam_eq]
      push_cast
      ring
    by_cases hx : x = i_star
    · subst hx
      simp only [↓reduceIte, σ, Equiv.swap_apply_left, hα_val]
      rw [hden_eq, hlam_eq]
    · have hσx : (σ x).1 ≠ 0 := by
        intro h0
        have hσ_eq : σ x = ⟨0, by omega⟩ := Fin.ext h0
        have hx_eq : x = i_star :=
          σ.injective (hσ_eq.trans (Equiv.swap_apply_left i_star ⟨0, by omega⟩).symm)
        exact hx hx_eq
      simp only [hx, hσx, ↓reduceIte, hβ_val]
      rw [hden_eq]
  · rintro ⟨σ, rfl⟩
    rw [tmplExcess_perm]
    exact (singGRRTemplate_invariants hd).2.1

private lemma continuous_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_sum_finset {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {t : Set X} {f : ι → X → ℝ} (hf : ∀ i ∈ s, ContinuousOn (f i) t) :
    ContinuousOn (fun x ↦ ∑ i ∈ s, f i x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def kktDelta (d : ℕ) : ℝ :=
  1 / (2 * ((d : ℝ) + 2 * lambdaThreshold d + 1))

private def kktCompactSlice (d : ℕ) : Set (Fin d → ℝ) :=
  {a | (∀ i : Fin d, kktDelta d ≤ a i ∧ a i ≤ (d : ℝ)) ∧ ∑ i : Fin d, a i = (d : ℝ)}

/-- Interior KKT structural lemma: on the compact simplex slice `kktCompactSlice d`, any global
minimizer $a^\star$ of `tmplExcess d` satisfies $E_d(a^\star) \le 0$ and takes at most two
distinct coordinate values. -/
private lemma isMinOn_tmplExcess_two_values {d : ℕ} (hd : 3 ≤ d) :
    (∀ a : Fin d → ℝ, (∀ i, 0 < a i) → ∑ i, a i = (d : ℝ) →
      a ∉ kktCompactSlice d → 0 < tmplExcess d a) ∧
    (∃ a_min ∈ kktCompactSlice d, IsMinOn (tmplExcess d) (kktCompactSlice d) a_min) ∧
    (∀ a_star ∈ kktCompactSlice d, IsMinOn (tmplExcess d) (kktCompactSlice d) a_star →
      tmplExcess d a_star ≤ 0 ∧
      ∀ x y z : Fin d, a_star x = a_star y ∨ a_star x = a_star z ∨ a_star y = a_star z) := by
  set k := lambdaThreshold d
  set δ := kktDelta d
  have hk1 : 1 < k := one_lt_lambdaThreshold hd
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hδ_den_pos : 0 < 2 * ((d : ℝ) + 2 * k + 1) := by linarith
  have hδ_pos : 0 < δ := one_div_pos.mpr hδ_den_pos
  have hδ_lt_one : δ < 1 := by
    change 1 / (2 * ((d : ℝ) + 2 * k + 1)) < 1
    rw [div_lt_one hδ_den_pos]
    linarith
  have hones_mem : (fun _ : Fin d ↦ (1 : ℝ)) ∈ kktCompactSlice d :=
    ⟨fun _ ↦ ⟨hδ_lt_one.le, by linarith⟩, by simp⟩
  have hout : ∀ a : Fin d → ℝ, (∀ i, 0 < a i) → ∑ i, a i = (d : ℝ) →
      a ∉ kktCompactSlice d → 0 < tmplExcess d a := by
    intro a ha_pos hsum hnotK
    have hex_small : ∃ i₀ : Fin d, a i₀ < δ := by
      by_contra hall_ge
      push Not at hall_ge
      apply hnotK
      refine ⟨fun i ↦ ⟨hall_ge i, ?_⟩, hsum⟩
      have hle_sum : a i ≤ ∑ j : Fin d, a j :=
        Finset.single_le_sum (fun j _ ↦ (ha_pos j).le) (Finset.mem_univ i)
      linarith
    obtain ⟨i₀, hi₀⟩ := hex_small
    have hinv_gt : 1 / δ < 1 / a i₀ := one_div_lt_one_div_of_lt (ha_pos i₀) hi₀
    have h1_div_δ : 1 / δ = 2 * ((d : ℝ) + 2 * k + 1) := one_div_one_div _
    have hA_gt : 2 * ((d : ℝ) + 2 * k + 1) < tmplA a := by
      rw [← h1_div_δ, tmplA_def]
      have hle_sum : 1 / a i₀ ≤ ∑ j : Fin d, 1 / a j :=
        Finset.single_le_sum (fun j _ ↦ (one_div_pos.mpr (ha_pos j)).le) (Finset.mem_univ i₀)
      linarith
    have hB_ge : (d : ℝ) ≤ tmplB a := le_tmplB_of_sum_eq hsum
    have hB_pos : 0 < tmplB a := by linarith
    rw [tmplExcess_def]
    change 0 < tmplA a * tmplB a - ((d : ℝ) + 2 * k) * tmplB a + 2 * (d : ℝ) * k
    nlinarith
  have hK_compact : IsCompact (kktCompactSlice d) := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.Icc δ (d : ℝ)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed : IsClosed {a : Fin d → ℝ | ∑ i : Fin d, a i = (d : ℝ)} :=
      isClosed_eq (continuous_sum_finset _ fun i _ ↦ continuous_apply i) continuous_const
    have hK_eq : kktCompactSlice d = (Set.univ.pi fun _ : Fin d ↦ Set.Icc δ (d : ℝ)) ∩
        {a : Fin d → ℝ | ∑ i : Fin d, a i = (d : ℝ)} := by
      ext a
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun i _ ↦ h1 i, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨fun i ↦ h1 i trivial, h2⟩⟩
    rw [hK_eq]
    exact hbox.inter_right hclosed
  have hcont_A : ContinuousOn tmplA (kktCompactSlice d) := by
    rw [show tmplA = fun a : Fin d → ℝ ↦ ∑ i : Fin d, 1 / a i from rfl]
    exact continuousOn_sum_finset _ fun i _ ↦
      continuousOn_const.div (continuous_apply i).continuousOn fun a ha ↦
        (lt_of_lt_of_le hδ_pos (ha.1 i).1).ne'
  have hcont_B : ContinuousOn tmplB (kktCompactSlice d) := by
    rw [show tmplB = fun a : Fin d → ℝ ↦ ∑ i : Fin d, (a i) ^ 2 from rfl]
    exact (continuous_sum_finset _ fun i _ ↦ (continuous_apply i).pow 2).continuousOn
  have hcont_E : ContinuousOn (tmplExcess d) (kktCompactSlice d) := by
    rw [show tmplExcess d = fun a ↦
      tmplA a * tmplB a - ((d : ℝ) + 2 * k) * tmplB a + 2 * (d : ℝ) * k from rfl]
    exact ((hcont_A.mul hcont_B).sub (continuousOn_const.mul hcont_B)).add continuousOn_const
  obtain ⟨a_min, ha_min_mem, ha_min_min⟩ :=
    hK_compact.exists_isMinOn ⟨_, hones_mem⟩ hcont_E
  refine ⟨hout, ⟨a_min, ha_min_mem, ha_min_min⟩, fun a_star ha_mem ha_min ↦ ?_⟩
  have hex_le : tmplExcess d a_star ≤ 0 := by
    have hle1 : tmplExcess d a_star ≤ tmplExcess d (fun _ ↦ 1) := ha_min hones_mem
    rwa [tmplExcess_ones] at hle1
  refine ⟨hex_le, ?_⟩
  have ha_pos : ∀ i : Fin d, 0 < a_star i := fun i ↦ lt_of_lt_of_le hδ_pos (ha_mem.1 i).1
  have ha_gt_δ : ∀ i : Fin d, δ < a_star i := fun i ↦ by
    refine lt_of_le_of_ne (ha_mem.1 i).1 fun heq ↦ ?_
    have h1_div_δ : 1 / δ = 2 * ((d : ℝ) + 2 * k + 1) := one_div_one_div _
    have hA_ge : 2 * ((d : ℝ) + 2 * k + 1) ≤ tmplA a_star := by
      rw [← h1_div_δ, heq, tmplA_def]
      exact Finset.single_le_sum (fun j _ ↦ (one_div_pos.mpr (ha_pos j)).le) (Finset.mem_univ i)
    have hB_ge : (d : ℝ) ≤ tmplB a_star := le_tmplB_of_sum_eq ha_mem.2
    have hE_pos : 0 < tmplExcess d a_star := by
      rw [tmplExcess_def]
      change 0 < tmplA a_star * tmplB a_star - ((d : ℝ) + 2 * k) * tmplB a_star + 2 * (d : ℝ) * k
      nlinarith
    linarith
  have ha_lt_d : ∀ i : Fin d, a_star i < (d : ℝ) := fun i ↦ by
    have hcard_er : 2 ≤ (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      omega
    have hsum_er : (2 : ℝ) * δ ≤ ∑ j ∈ Finset.univ.erase i, a_star j := by
      calc (2 : ℝ) * δ ≤ ((Finset.univ.erase i).card : ℝ) * δ := by
            gcongr; exact_mod_cast hcard_er
        _ = ∑ _j ∈ Finset.univ.erase i, δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.univ.erase i, a_star j :=
            Finset.sum_le_sum fun j _ ↦ (ha_mem.1 j).1
    have htot := Finset.add_sum_erase Finset.univ a_star (Finset.mem_univ i)
    rw [ha_mem.2] at htot
    linarith
  let c_star : ℝ := 2 * (tmplA a_star - ((d : ℝ) + 2 * k))
  have hkkt : ∀ i j : Fin d,
      -tmplB a_star / (a_star i) ^ 2 + c_star * a_star i =
        -tmplB a_star / (a_star j) ^ 2 + c_star * a_star j := fun i j ↦ by
    by_cases hij : i = j
    · rw [hij]
    · have hji : j ≠ i := Ne.symm hij
      let path : ℝ → Fin d → ℝ := fun t u ↦
        a_star u + if u = i then t else if u = j then -t else 0
      let φ : ℝ → ℝ := fun t ↦ tmplExcess d (path t)
      let ε := min (min (a_star i - δ) ((d : ℝ) - a_star i))
                   (min (a_star j - δ) ((d : ℝ) - a_star j))
      have hε_pos : 0 < ε := by
        refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;>
          linarith [ha_gt_δ i, ha_lt_d i, ha_gt_δ j, ha_lt_d j]
      have hpath_mem : ∀ t : ℝ, |t| < ε → path t ∈ kktCompactSlice d := fun t ht ↦ by
        have h1 : |t| < a_star i - δ :=
          lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_left _ _))
        have h2 : |t| < (d : ℝ) - a_star i :=
          lt_of_lt_of_le ht (le_trans (min_le_left _ _) (min_le_right _ _))
        have h3 : |t| < a_star j - δ :=
          lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
        have h4 : |t| < (d : ℝ) - a_star j :=
          lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
        obtain ⟨ht_lo1, ht_hi1⟩ := abs_lt.mp h1
        obtain ⟨ht_lo2, ht_hi2⟩ := abs_lt.mp h2
        obtain ⟨ht_lo3, ht_hi3⟩ := abs_lt.mp h3
        obtain ⟨ht_lo4, ht_hi4⟩ := abs_lt.mp h4
        refine ⟨fun u ↦ ?_, ?_⟩
        · dsimp [path]
          by_cases hui : u = i
          · subst hui; simp only [↓reduceIte]; constructor <;> linarith
          · by_cases huj : u = j
            · subst huj; simp only [hui, ↓reduceIte]; constructor <;> linarith
            · simp only [hui, huj, ↓reduceIte, add_zero]; exact ha_mem.1 u
        · dsimp [path]
          rw [Finset.sum_add_distrib, ha_mem.2]
          have hpert : (∑ u : Fin d, if u = i then t else if u = j then -t else 0) = 0 := by
            rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
              ← Finset.add_sum_erase (Finset.univ.erase i) _
                (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
            have hrest : ∑ u ∈ (Finset.univ.erase i).erase j,
                (if u = i then t else if u = j then -t else 0) = 0 :=
              Finset.sum_eq_zero fun u hu ↦ by
                have huj : u ≠ j := (Finset.mem_erase.mp hu).1
                have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
                simp [hui, huj]
            simp [hji, hrest]
          linarith
      have hpath0 : path 0 = a_star := by ext u; simp [path]
      have hloc : IsLocalMin φ 0 := by
        rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff]
        refine ⟨ε, hε_pos, fun t ht ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at ht
        change tmplExcess d (path 0) ≤ tmplExcess d (path t)
        rw [hpath0]
        exact ha_min (hpath_mem t ht)
      let δ_dir : Fin d → ℝ := fun u ↦ if u = i then 1 else if u = j then -1 else 0
      have hpath_deriv : ∀ u : Fin d, HasDerivAt (fun t ↦ path t u) (δ_dir u) 0 := fun u ↦ by
        dsimp [path, δ_dir]
        by_cases hui : u = i
        · subst hui; simp only [↓reduceIte]
          simpa using (hasDerivAt_const (0 : ℝ) (a_star u)).fun_add (hasDerivAt_id' 0)
        · by_cases huj : u = j
          · subst huj; simp only [hui, ↓reduceIte]
            simpa using (hasDerivAt_const (0 : ℝ) (a_star u)).fun_add (hasDerivAt_id' 0).fun_neg
          · simp only [hui, huj, ↓reduceIte, add_zero]
            exact hasDerivAt_const 0 (a_star u)
      have hA_deriv : HasDerivAt (fun t ↦ tmplA (path t))
          (∑ u : Fin d, -δ_dir u / (a_star u) ^ 2) 0 := by
        have hterm : ∀ u ∈ (Finset.univ : Finset (Fin d)),
            HasDerivAt (fun t ↦ 1 / path t u) (-δ_dir u / (a_star u) ^ 2) 0 := fun u _ ↦ by
          have hu0 : path 0 u ≠ 0 := by rw [hpath0]; exact (ha_pos u).ne'
          convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div (hpath_deriv u) hu0 using 1
          rw [hpath0]; ring
        convert HasDerivAt.sum hterm using 1
        ext t; simp
      have hB_deriv : HasDerivAt (fun t ↦ tmplB (path t))
          (∑ u : Fin d, 2 * a_star u * δ_dir u) 0 := by
        have hterm : ∀ u ∈ (Finset.univ : Finset (Fin d)),
            HasDerivAt (fun t ↦ (path t u) ^ 2) (2 * a_star u * δ_dir u) 0 := fun u _ ↦ by
          convert (hpath_deriv u).fun_pow 2 using 1
          simp only [Nat.reduceSub, pow_one, hpath0]; push_cast; ring
        convert HasDerivAt.sum hterm using 1
        ext t; simp
      have hsum_inv : (∑ u : Fin d, -δ_dir u / (a_star u) ^ 2) =
          -1 / (a_star i) ^ 2 + 1 / (a_star j) ^ 2 := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        have hrest : ∑ u ∈ (Finset.univ.erase i).erase j, -δ_dir u / (a_star u) ^ 2 = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            have huj : u ≠ j := (Finset.mem_erase.mp hu).1
            have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
            simp [δ_dir, hui, huj]
        simp only [δ_dir, ↓reduceIte, hji, hrest, add_zero]
        ring
      have hsum_lin : (∑ u : Fin d, 2 * a_star u * δ_dir u) = 2 * a_star i - 2 * a_star j := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          ← Finset.add_sum_erase (Finset.univ.erase i) _
            (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)]
        have hrest : ∑ u ∈ (Finset.univ.erase i).erase j, 2 * a_star u * δ_dir u = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            have huj : u ≠ j := (Finset.mem_erase.mp hu).1
            have hui : u ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
            simp [δ_dir, hui, huj]
        simp only [δ_dir, ↓reduceIte, hji, hrest, add_zero]
        ring
      rw [hsum_inv] at hA_deriv
      rw [hsum_lin] at hB_deriv
      have hφ_deriv : HasDerivAt φ
          ((-1 / (a_star i) ^ 2 + 1 / (a_star j) ^ 2) * tmplB a_star +
            tmplA a_star * (2 * a_star i - 2 * a_star j) -
            ((d : ℝ) + 2 * k) * (2 * a_star i - 2 * a_star j)) 0 := by
        have h1 := ((hA_deriv.fun_mul hB_deriv).fun_sub
          (hB_deriv.const_mul ((d : ℝ) + 2 * k))).add_const (2 * (d : ℝ) * k)
        convert h1 using 1
        · ext t; simp [φ, tmplExcess_def, k]
        · rw [hpath0]
      have hzero : (-1 / (a_star i) ^ 2 + 1 / (a_star j) ^ 2) * tmplB a_star +
          tmplA a_star * (2 * a_star i - 2 * a_star j) -
          ((d : ℝ) + 2 * k) * (2 * a_star i - 2 * a_star j) = 0 := by
        rw [← hφ_deriv.deriv]
        exact hloc.deriv_eq_zero
      dsimp [c_star]
      have hrew : (-tmplB a_star / (a_star i) ^ 2 +
            2 * (tmplA a_star - ((d : ℝ) + 2 * k)) * a_star i) -
          (-tmplB a_star / (a_star j) ^ 2 +
            2 * (tmplA a_star - ((d : ℝ) + 2 * k)) * a_star j) =
          (-1 / (a_star i) ^ 2 + 1 / (a_star j) ^ 2) * tmplB a_star +
            tmplA a_star * (2 * a_star i - 2 * a_star j) -
            ((d : ℝ) + 2 * k) * (2 * a_star i - 2 * a_star j) := by
        ring
      linarith
  have hB_pos : 0 < tmplB a_star := by
    have := le_tmplB_of_sum_eq ha_mem.2
    linarith
  intro x y z
  exact eq_or_eq_of_kkt_cubic hB_pos (ha_pos x) (ha_pos y) (ha_pos z) (hkkt x y) (hkkt x z)

/-- **Global template excess nonnegativity**:
for $d \ge 3$ and every positive vector $a : \mathrm{Fin}\,d \to \mathbb{R}$ summing to $d$,
`0 ≤ tmplExcess d a`, i.e., $(B(a) - d)(d + 2 \sqrt{d - 1}) \le A(a) B(a) - d^2$. -/
theorem tmplExcess_nonneg {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha_pos : ∀ i : Fin d, 0 < a i) (hsum : ∑ i : Fin d, a i = (d : ℝ)) :
    0 ≤ tmplExcess d a := by
  obtain ⟨hout, ⟨a_min, ha_min_mem, ha_min_min⟩, hkkt⟩ := isMinOn_tmplExcess_two_values hd
  by_cases haK : a ∈ kktCompactSlice d
  · refine le_trans ?_ (ha_min_min haK)
    obtain ⟨-, htwo⟩ := hkkt a_min ha_min_mem ha_min_min
    have hmin_pos : ∀ i : Fin d, 0 < a_min i := fun i ↦ by
      have hδ_pos : 0 < kktDelta d := by
        dsimp [kktDelta]
        have := one_lt_lambdaThreshold hd
        have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        positivity
      exact lt_of_lt_of_le hδ_pos (ha_min_mem.1 i).1
    rcases eq_or_lt_of_le (le_tmplB_of_sum_eq ha_min_mem.2) with hB_eq | hB_gt
    · have hall1 := (tmplB_eq_iff_forall_eq_one ha_min_mem.2).mp hB_eq.symm
      rw [show a_min = fun _ ↦ 1 from funext hall1, tmplExcess_ones]
    · exact (tmplExcess_two_values hd hmin_pos ha_min_mem.2 htwo hB_gt).1
  · exact (hout a ha_pos hsum haK).le

/-- **Informative template equality characterization**: for $d \ge 3$ and any positive template
$a$ summing to $d$ with
$B(a) > d$, `tmplExcess d a = 0` holds if and only if $a$ is a coordinate permutation of
`singGRRTemplate d`. -/
theorem tmplExcess_eq_zero_iff_perm_singGRRTemplate {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha_pos : ∀ i : Fin d, 0 < a i) (hsum : ∑ i : Fin d, a i = (d : ℝ))
    (hB_gt : (d : ℝ) < tmplB a) :
    tmplExcess d a = 0 ↔ ∃ σ : Equiv.Perm (Fin d), a = fun x ↦ singGRRTemplate d (σ x) := by
  constructor
  · intro hex0
    obtain ⟨hout, -, hkkt⟩ := isMinOn_tmplExcess_two_values hd
    have haK : a ∈ kktCompactSlice d := by
      by_contra hnotK
      linarith [hout a ha_pos hsum hnotK]
    have ha_min : IsMinOn (tmplExcess d) (kktCompactSlice d) a := fun b hb ↦ by
      rw [hex0]
      have hb_pos : ∀ i : Fin d, 0 < b i := fun i ↦ by
        have hδ_pos : 0 < kktDelta d := by
          dsimp [kktDelta]
          have := one_lt_lambdaThreshold hd
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
          positivity
        exact lt_of_lt_of_le hδ_pos (hb.1 i).1
      exact tmplExcess_nonneg hd hb_pos hb.2
    obtain ⟨-, htwo⟩ := hkkt a haK ha_min
    exact (tmplExcess_two_values hd ha_pos hsum htwo hB_gt).2.mp hex0
  · rintro ⟨σ, rfl⟩
    rw [tmplExcess_perm]
    exact (singGRRTemplate_invariants hd).2.1

/-- Direct slope inequality on any informative positive template ($B(a) > d$):
$(B(a) - d) / (A(a) B(a) - d^2) \le 1 / (d + 2 \sqrt{d - 1})$, with equality iff $a$ is a
coordinate permutation of `singGRRTemplate d`. -/
theorem template_slope_le_and_eq_iff {d : ℕ} (hd : 3 ≤ d) {a : Fin d → ℝ}
    (ha_pos : ∀ i : Fin d, 0 < a i) (hsum : ∑ i : Fin d, a i = (d : ℝ))
    (hB_gt : (d : ℝ) < tmplB a) :
    (tmplB a - (d : ℝ)) / (tmplA a * tmplB a - (d : ℝ) ^ 2) ≤
      1 / ((d : ℝ) + 2 * lambdaThreshold d) ∧
    ((tmplB a - (d : ℝ)) / (tmplA a * tmplB a - (d : ℝ) ^ 2) =
      1 / ((d : ℝ) + 2 * lambdaThreshold d) ↔
        ∃ σ : Equiv.Perm (Fin d), a = fun x ↦ singGRRTemplate d (σ x)) := by
  have hk1 := one_lt_lambdaThreshold hd
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdk_pos : 0 < (d : ℝ) + 2 * lambdaThreshold d := by linarith
  have hex_nn := tmplExcess_nonneg hd ha_pos hsum
  have hex_sub := tmplExcess_eq_sub d a
  have hAB_gt : 0 < tmplA a * tmplB a - (d : ℝ) ^ 2 := by
    have : 0 < ((d : ℝ) + 2 * lambdaThreshold d) * (tmplB a - (d : ℝ)) :=
      mul_pos hdk_pos (sub_pos.mpr hB_gt)
    linarith
  refine ⟨?_, ?_⟩
  · rw [div_le_div_iff₀ hAB_gt hdk_pos]
    linarith
  · rw [div_eq_div_iff hAB_gt.ne' hdk_pos.ne',
      ← tmplExcess_eq_zero_iff_perm_singGRRTemplate hd ha_pos hsum hB_gt]
    constructor <;> intro h <;> linarith

end TemplateSlopeOptimization

/-! ### Two-Level Reduction at Fixed Second Moment (Lemma 11.2) -/

section TwoLevelFixedSecondMoment

/-- The fixed-second-moment positive template slice
$\mathcal K_B = \{a \in (0,\infty)^d : \sum_{i=1}^d a_i = d,\; \sum_{i=1}^d a_i^2 = B\}$
(Lemma 11.2). -/
def fixedSecondMomentSlice (d : ℕ) (B : ℝ) : Set (Fin d → ℝ) :=
  {a | (∀ i : Fin d, 0 < a i) ∧ ∑ i : Fin d, a i = (d : ℝ) ∧ tmplB a = B}

/-- Membership characterization of `fixedSecondMomentSlice d B`. -/
lemma mem_fixedSecondMomentSlice {d : ℕ} {B : ℝ} {a : Fin d → ℝ} :
    a ∈ fixedSecondMomentSlice d B ↔
      (∀ i : Fin d, 0 < a i) ∧ ∑ i : Fin d, a i = (d : ℝ) ∧ tmplB a = B := by
  rfl

private lemma sum_fin_three_split {d : ℕ} {x y z : Fin d}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (f : Fin d → ℝ) :
    ∑ i : Fin d, f i =
      f x + f y + f z + ∑ i ∈ ((Finset.univ.erase x).erase y).erase z, f i := by
  have hy_mem : y ∈ Finset.univ.erase x :=
    Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_univ y⟩
  have hz_mem : z ∈ (Finset.univ.erase x).erase y :=
    Finset.mem_erase.mpr ⟨hyz.symm, Finset.mem_erase.mpr ⟨hxz.symm, Finset.mem_univ z⟩⟩
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ x),
    ← Finset.add_sum_erase (Finset.univ.erase x) f hy_mem,
    ← Finset.add_sum_erase ((Finset.univ.erase x).erase y) f hz_mem]
  ring

private lemma exists_isMinOn_tmplA_fixedSecondMomentSlice {d : ℕ} {B : ℝ}
    (hne : (fixedSecondMomentSlice d B).Nonempty) :
    ∃ a_star ∈ fixedSecondMomentSlice d B,
      IsMinOn tmplA (fixedSecondMomentSlice d B) a_star := by
  obtain ⟨a₀, ha₀_pos, ha₀_sum, ha₀_B⟩ := hne
  set M₀ := tmplA a₀
  have hM₀_nn : 0 ≤ M₀ :=
    Finset.sum_nonneg fun i _ ↦ (one_div_pos.mpr (ha₀_pos i)).le
  set δ := 1 / (M₀ + 1)
  have hM₀_add_pos : 0 < M₀ + 1 := by linarith
  have hδ_pos : 0 < δ := one_div_pos.mpr hM₀_add_pos
  let K' : Set (Fin d → ℝ) :=
    {a | (∀ i : Fin d, δ ≤ a i ∧ a i ≤ (d : ℝ)) ∧ ∑ i : Fin d, a i = (d : ℝ) ∧ tmplB a = B}
  have ha₀_K' : a₀ ∈ K' := by
    refine ⟨fun i ↦ ⟨?_, ?_⟩, ha₀_sum, ha₀_B⟩
    · have hle : 1 / a₀ i ≤ M₀ :=
        Finset.single_le_sum (fun j _ ↦ (one_div_pos.mpr (ha₀_pos j)).le) (Finset.mem_univ i)
      have h1 : 1 ≤ M₀ * a₀ i := by
        have := (div_le_iff₀ (ha₀_pos i)).mp hle
        linarith
      rw [show δ = 1 / (M₀ + 1) from rfl, div_le_iff₀ hM₀_add_pos]
      nlinarith [ha₀_pos i]
    · have hle : a₀ i ≤ ∑ j : Fin d, a₀ j :=
        Finset.single_le_sum (fun j _ ↦ (ha₀_pos j).le) (Finset.mem_univ i)
      linarith
  have hK'_sub : K' ⊆ fixedSecondMomentSlice d B := fun a ha ↦
    ⟨fun i ↦ lt_of_lt_of_le hδ_pos (ha.1 i).1, ha.2.1, ha.2.2⟩
  have hK'_compact : IsCompact K' := by
    have hbox : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.Icc δ (d : ℝ)) :=
      isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed1 : IsClosed {a : Fin d → ℝ | ∑ i : Fin d, a i = (d : ℝ)} :=
      isClosed_eq (continuous_sum_finset _ fun i _ ↦ continuous_apply i) continuous_const
    have hclosed2 : IsClosed {a : Fin d → ℝ | tmplB a = B} :=
      isClosed_eq (continuous_sum_finset _ fun i _ ↦ (continuous_apply i).pow 2) continuous_const
    have hK'_eq : K' = (Set.univ.pi fun _ : Fin d ↦ Set.Icc δ (d : ℝ)) ∩
        ({a : Fin d → ℝ | ∑ i : Fin d, a i = (d : ℝ)} ∩
          {a : Fin d → ℝ | tmplB a = B}) := by
      ext a
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨fun i _ ↦ h1 i, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨fun i ↦ h1 i trivial, h2, h3⟩⟩
    rw [hK'_eq]
    exact hbox.inter_right (hclosed1.inter hclosed2)
  have hcont_A : ContinuousOn tmplA K' := by
    rw [show tmplA = fun a : Fin d → ℝ ↦ ∑ i : Fin d, 1 / a i from rfl]
    exact continuousOn_sum_finset _ fun i _ ↦
      continuousOn_const.div (continuous_apply i).continuousOn fun a ha ↦
        (lt_of_lt_of_le hδ_pos (ha.1 i).1).ne'
  obtain ⟨a_star, ha_star_K', ha_star_min⟩ :=
    hK'_compact.exists_isMinOn ⟨a₀, ha₀_K'⟩ hcont_A
  refine ⟨a_star, hK'_sub ha_star_K', fun a ha ↦ ?_⟩
  by_cases haK' : a ∈ K'
  · exact ha_star_min haK'
  · have hex_small : ∃ i₀ : Fin d, a i₀ < δ := by
      by_contra hall_ge
      push Not at hall_ge
      apply haK'
      refine ⟨fun i ↦ ⟨hall_ge i, ?_⟩, ha.2.1, ha.2.2⟩
      have hle_sum : a i ≤ ∑ j : Fin d, a j :=
        Finset.single_le_sum (fun j _ ↦ (ha.1 j).le) (Finset.mem_univ i)
      linarith [ha.2.1]
    obtain ⟨i₀, hi₀⟩ := hex_small
    have hinv_gt : 1 / δ < 1 / a i₀ := one_div_lt_one_div_of_lt (ha.1 i₀) hi₀
    have h1_div_δ : 1 / δ = M₀ + 1 := one_div_one_div _
    have hle_A : 1 / a i₀ ≤ tmplA a :=
      Finset.single_le_sum (fun j _ ↦ (one_div_pos.mpr (ha.1 j)).le) (Finset.mem_univ i₀)
    have hmin_a₀ : tmplA a_star ≤ M₀ := ha_star_min ha₀_K'
    change tmplA a_star ≤ tmplA a
    linarith

private lemma isMinOn_tmplA_not_three_lt {d : ℕ} {B : ℝ} {a_star : Fin d → ℝ}
    (ha_mem : a_star ∈ fixedSecondMomentSlice d B)
    (hmin : IsMinOn tmplA (fixedSecondMomentSlice d B) a_star)
    {x y z : Fin d} (hxy : a_star x < a_star y) (hyz : a_star y < a_star z) : False := by
  have hxz : a_star x < a_star z := lt_trans hxy hyz
  have hx_ne_y : x ≠ y := fun h ↦ by rw [h] at hxy; exact lt_irrefl _ hxy
  have hx_ne_z : x ≠ z := fun h ↦ by rw [h] at hxz; exact lt_irrefl _ hxz
  have hy_ne_z : y ≠ z := fun h ↦ by rw [h] at hyz; exact lt_irrefl _ hyz
  set p := a_star x
  set q := a_star y
  set r := a_star z
  have hp : 0 < p := ha_mem.1 x
  have hq : 0 < q := ha_mem.1 y
  have hr : 0 < r := ha_mem.1 z
  have hrq : 0 < r - q := sub_pos.mpr hyz
  set S₃ := p + q + r
  set Q₃ := p ^ 2 + q ^ 2 + r ^ 2
  let u : ℝ → ℝ := fun t ↦ p + t
  let D : ℝ → ℝ := fun t ↦ 2 * (Q₃ - (u t) ^ 2) - (S₃ - u t) ^ 2
  let v : ℝ → ℝ := fun t ↦ (S₃ - u t - Real.sqrt (D t)) / 2
  let w : ℝ → ℝ := fun t ↦ (S₃ - u t + Real.sqrt (D t)) / 2
  let path : ℝ → Fin d → ℝ := fun t i ↦
    if i = x then u t else if i = y then v t else if i = z then w t else a_star i
  let R : Finset (Fin d) := ((Finset.univ.erase x).erase y).erase z
  have hu0 : u 0 = p := by simp [u]
  have hD0 : D 0 = (r - q) ^ 2 := by dsimp [D, u, S₃, Q₃]; ring
  have hD0_pos : 0 < D 0 := by rw [hD0]; exact sq_pos_of_pos hrq
  have hsqrtD0 : Real.sqrt (D 0) = r - q := by
    rw [hD0, Real.sqrt_sq hrq.le]
  have hv0 : v 0 = q := by dsimp [v]; rw [hu0, hsqrtD0]; dsimp [S₃]; ring
  have hw0 : w 0 = r := by dsimp [w]; rw [hu0, hsqrtD0]; dsimp [S₃]; ring
  have hpath0 : path 0 = a_star := by
    ext i
    dsimp [path]
    split_ifs with h1 h2 h3
    · subst h1; exact hu0
    · subst h2; exact hv0
    · subst h3; exact hw0
    · rfl
  have hsum_path : ∀ (g : ℝ → ℝ) (t : ℝ),
      ∑ i : Fin d, g (path t i) = g (u t) + g (v t) + g (w t) + ∑ i ∈ R, g (a_star i) := by
    intro g t
    rw [sum_fin_three_split hx_ne_y hx_ne_z hy_ne_z]
    have hx_val : path t x = u t := by simp [path]
    have hy_val : path t y = v t := by simp [path, hx_ne_y.symm]
    have hz_val : path t z = w t := by simp [path, hx_ne_z.symm, hy_ne_z.symm]
    have hR : ∑ i ∈ R, g (path t i) = ∑ i ∈ R, g (a_star i) :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hiz : i ≠ z := (Finset.mem_erase.mp hi).1
        have hiy : i ≠ y := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hix : i ≠ x :=
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).2).1
        simp [path, hix, hiy, hiz]
    rw [hx_val, hy_val, hz_val, hR]
  have hsum_star : ∀ g : ℝ → ℝ,
      ∑ i : Fin d, g (a_star i) = g p + g q + g r + ∑ i ∈ R, g (a_star i) := fun g ↦
    sum_fin_three_split hx_ne_y hx_ne_z hy_ne_z (fun i ↦ g (a_star i))
  have hu_cont : Continuous u := continuous_const.add continuous_id
  have hD_cont : Continuous D :=
    ((continuous_const.sub (hu_cont.pow 2)).const_mul 2).sub
      ((continuous_const.sub hu_cont).pow 2)
  have hv_cont : Continuous v :=
    ((continuous_const.sub hu_cont).sub (Real.continuous_sqrt.comp hD_cont)).div_const 2
  have hw_cont : Continuous w :=
    ((continuous_const.sub hu_cont).add (Real.continuous_sqrt.comp hD_cont)).div_const 2
  have hD_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < D t :=
    hD_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hD0_pos)
  have hu_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < u t :=
    hu_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hu0]; exact hp))
  have hv_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < v t :=
    hv_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hv0]; exact hq))
  have hw_ev : ∀ᶠ t in nhds (0 : ℝ), 0 < w t :=
    hw_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds (by rw [hw0]; exact hr))
  have hpath_ev : ∀ᶠ t in nhds (0 : ℝ), path t ∈ fixedSecondMomentSlice d B := by
    filter_upwards [hD_ev, hu_ev, hv_ev, hw_ev] with t hDt hut hvt hwt
    refine ⟨fun i ↦ ?_, ?_, ?_⟩
    · dsimp [path]
      split_ifs
      · exact hut
      · exact hvt
      · exact hwt
      · exact ha_mem.1 i
    · rw [hsum_path (fun s ↦ s) t, ← ha_mem.2.1, hsum_star (fun s ↦ s)]
      have h3 : u t + v t + w t = p + q + r := by dsimp [v, w, S₃]; ring
      linarith
    · rw [tmplB_def, hsum_path (fun s ↦ s ^ 2) t, ← ha_mem.2.2, tmplB_def,
        hsum_star (fun s ↦ s ^ 2)]
      have hsq : Real.sqrt (D t) ^ 2 = D t := Real.sq_sqrt hDt.le
      have h3 : (u t) ^ 2 + (v t) ^ 2 + (w t) ^ 2 = p ^ 2 + q ^ 2 + r ^ 2 := by
        have hcalc : (v t) ^ 2 + (w t) ^ 2 = ((S₃ - u t) ^ 2 + Real.sqrt (D t) ^ 2) / 2 := by
          dsimp [v, w]; ring
        rw [hsq] at hcalc
        dsimp [D, S₃, Q₃] at hcalc ⊢
        linarith
      linarith
  have hloc : IsLocalMin (fun t ↦ tmplA (path t)) 0 := by
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hpath_ev] with t ht
    change tmplA (path 0) ≤ tmplA (path t)
    rw [hpath0]
    exact hmin ht
  have hu_deriv : HasDerivAt u 1 0 := by
    simpa using (hasDerivAt_const (0 : ℝ) p).fun_add (hasDerivAt_id' (0 : ℝ))
  have hD_deriv : HasDerivAt D (2 * (q + r - 2 * p)) 0 := by
    have hu_sq : HasDerivAt (fun t ↦ (u t) ^ 2) (2 * p) 0 := by
      convert hu_deriv.fun_pow 2 using 1
      simp only [Nat.reduceSub, pow_one, hu0]
      push_cast
      ring
    have h1 : HasDerivAt (fun t ↦ 2 * (Q₃ - (u t) ^ 2)) (2 * -(2 * p)) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) Q₃).fun_sub hu_sq).const_mul 2
    have h2 : HasDerivAt (fun t ↦ (S₃ - u t) ^ 2) (2 * (S₃ - p) * -1) 0 := by
      have hsub : HasDerivAt (fun t ↦ S₃ - u t) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) S₃).fun_sub hu_deriv
      convert hsub.fun_pow 2 using 1
      simp only [Nat.reduceSub, pow_one, hu0]
      push_cast
      ring
    convert h1.fun_sub h2 using 1
    dsimp [S₃]
    ring
  have hsqrtD_deriv : HasDerivAt (fun t ↦ Real.sqrt (D t)) ((q + r - 2 * p) / (r - q)) 0 := by
    convert hD_deriv.sqrt hD0_pos.ne' using 1
    rw [hsqrtD0]
    field_simp [hrq.ne']
  have hv_deriv : HasDerivAt v ((p - r) / (r - q)) 0 := by
    have hnum : HasDerivAt (fun t ↦ S₃ - u t - Real.sqrt (D t))
        (0 - 1 - (q + r - 2 * p) / (r - q)) 0 :=
      ((hasDerivAt_const (0 : ℝ) S₃).fun_sub hu_deriv).fun_sub hsqrtD_deriv
    convert hnum.div_const 2 using 1
    field_simp [hrq.ne']
    ring
  have hw_deriv : HasDerivAt w ((q - p) / (r - q)) 0 := by
    have hnum : HasDerivAt (fun t ↦ S₃ - u t + Real.sqrt (D t))
        (0 - 1 + (q + r - 2 * p) / (r - q)) 0 :=
      ((hasDerivAt_const (0 : ℝ) S₃).fun_sub hu_deriv).fun_add hsqrtD_deriv
    convert hnum.div_const 2 using 1
    field_simp [hrq.ne']
    ring
  have hinv_u : HasDerivAt (fun t ↦ 1 / u t) (-1 / p ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hu_deriv
      (by rw [hu0]; exact hp.ne') using 1
    rw [hu0]; ring
  have hinv_v : HasDerivAt (fun t ↦ 1 / v t) (-((p - r) / (r - q)) / q ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hv_deriv
      (by rw [hv0]; exact hq.ne') using 1
    rw [hv0]; ring
  have hinv_w : HasDerivAt (fun t ↦ 1 / w t) (-((q - p) / (r - q)) / r ^ 2) 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_div hw_deriv
      (by rw [hw0]; exact hr.ne') using 1
    rw [hw0]; ring
  have hφ_eq : (fun t ↦ tmplA (path t)) =
      fun t ↦ 1 / u t + 1 / v t + 1 / w t + ∑ i ∈ R, 1 / a_star i := by
    ext t
    exact hsum_path (fun s ↦ 1 / s) t
  have hφ_deriv : HasDerivAt (fun t ↦ tmplA (path t))
      (-1 / p ^ 2 + -((p - r) / (r - q)) / q ^ 2 + -((q - p) / (r - q)) / r ^ 2) 0 := by
    rw [hφ_eq]
    exact ((hinv_u.fun_add hinv_v).fun_add hinv_w).add_const _
  have hzero : -1 / p ^ 2 + -((p - r) / (r - q)) / q ^ 2 +
      -((q - p) / (r - q)) / r ^ 2 = 0 := by
    rw [← hφ_deriv.deriv]
    exact hloc.deriv_eq_zero
  have hpoly_zero :
      (r - q) * q ^ 2 * r ^ 2 + (p - r) * p ^ 2 * r ^ 2 + (q - p) * p ^ 2 * q ^ 2 = 0 := by
    have hmul : (-(r - q) * p ^ 2 * q ^ 2 * r ^ 2) *
        (-1 / p ^ 2 + -((p - r) / (r - q)) / q ^ 2 + -((q - p) / (r - q)) / r ^ 2) = 0 := by
      rw [hzero, mul_zero]
    have hident : (-(r - q) * p ^ 2 * q ^ 2 * r ^ 2) *
        (-1 / p ^ 2 + -((p - r) / (r - q)) / q ^ 2 + -((q - p) / (r - q)) / r ^ 2) =
        (r - q) * q ^ 2 * r ^ 2 + (p - r) * p ^ 2 * r ^ 2 + (q - p) * p ^ 2 * q ^ 2 := by
      field_simp [hp.ne', hq.ne', hr.ne', hrq.ne']
      ring
    linarith
  have hfact : (r - q) * q ^ 2 * r ^ 2 + (p - r) * p ^ 2 * r ^ 2 + (q - p) * p ^ 2 * q ^ 2 =
      (q - p) * (r - p) * (r - q) * (p * q + p * r + q * r) := by
    ring
  have hpos : 0 < (q - p) * (r - p) * (r - q) * (p * q + p * r + q * r) := by
    have hqp : 0 < q - p := sub_pos.mpr hxy
    have hrp : 0 < r - p := sub_pos.mpr hxz
    have hsym : 0 < p * q + p * r + q * r := by positivity
    positivity
  linarith

private lemma isMinOn_tmplA_two_values {d : ℕ} {B : ℝ} {a_star : Fin d → ℝ}
    (ha_mem : a_star ∈ fixedSecondMomentSlice d B)
    (hmin : IsMinOn tmplA (fixedSecondMomentSlice d B) a_star) :
    ∀ x y z : Fin d, a_star x = a_star y ∨ a_star x = a_star z ∨ a_star y = a_star z := by
  intro x y z
  by_contra h
  push Not at h
  obtain ⟨hxy, hxz, hyz⟩ := h
  rcases lt_or_gt_of_ne hxy with hxy | hyx
  · rcases lt_or_gt_of_ne hyz with hyz | hzy
    · exact isMinOn_tmplA_not_three_lt ha_mem hmin hxy hyz
    · rcases lt_or_gt_of_ne hxz with hxz | hzx
      · exact isMinOn_tmplA_not_three_lt ha_mem hmin hxz hzy
      · exact isMinOn_tmplA_not_three_lt ha_mem hmin hzx hxy
  · rcases lt_or_gt_of_ne hxz with hxz | hzx
    · exact isMinOn_tmplA_not_three_lt ha_mem hmin hyx hxz
    · rcases lt_or_gt_of_ne hyz with hyz | hzy
      · exact isMinOn_tmplA_not_three_lt ha_mem hmin hyz hzx
      · exact isMinOn_tmplA_not_three_lt ha_mem hmin hzy hyx

/-- **Two-level reduction at fixed second moment** (Lemma 11.2):
for $d \ge 2$ and $B > d$ with $\mathcal K_B$ nonempty:
(1) `tmplA` attains its minimum on `fixedSecondMomentSlice d B`;
(2) every minimizer $a^\star$ of `tmplA` on `fixedSecondMomentSlice d B` takes at most two
    distinct coordinate values;
(3) consequently, there exist $s \in \{1, \dots, d - 1\}$ and $\alpha > \beta > 0$ with
    $s\alpha + (d - s)\beta = d$ and $s\alpha^2 + (d - s)\beta^2 = B$ such that every
    $a \in \mathcal K_B$ satisfies $\sum_i 1/a_i \ge s/\alpha + (d - s)/\beta$. -/
theorem two_level_template_reduction {d : ℕ} (hd : 2 ≤ d) {B : ℝ} (hB : (d : ℝ) < B)
    (hne : (fixedSecondMomentSlice d B).Nonempty) :
    (∃ a_star ∈ fixedSecondMomentSlice d B,
      IsMinOn tmplA (fixedSecondMomentSlice d B) a_star) ∧
    (∀ a_star ∈ fixedSecondMomentSlice d B,
      IsMinOn tmplA (fixedSecondMomentSlice d B) a_star →
      ∀ x y z : Fin d, a_star x = a_star y ∨ a_star x = a_star z ∨ a_star y = a_star z) ∧
    (∃ (s : ℕ) (α β : ℝ), 1 ≤ s ∧ s ≤ d - 1 ∧ 0 < β ∧ β < α ∧
      (s : ℝ) * α + ((d - s : ℕ) : ℝ) * β = (d : ℝ) ∧
      (s : ℝ) * α ^ 2 + ((d - s : ℕ) : ℝ) * β ^ 2 = B ∧
      ∀ a ∈ fixedSecondMomentSlice d B,
        (s : ℝ) / α + ((d - s : ℕ) : ℝ) / β ≤ tmplA a) := by
  obtain ⟨a_star, ha_mem, ha_min⟩ := exists_isMinOn_tmplA_fixedSecondMomentSlice hne
  refine ⟨⟨a_star, ha_mem, ha_min⟩,
    fun a' ha' hmin' ↦ isMinOn_tmplA_two_values ha' hmin', ?_⟩
  have htwo := isMinOn_tmplA_two_values ha_mem ha_min
  have hnot_const : ∃ i₀ i₁ : Fin d, a_star i₀ ≠ a_star i₁ := by
    by_contra hconst
    push Not at hconst
    let z0 : Fin d := ⟨0, by omega⟩
    have hsum_c : ∑ i : Fin d, a_star i = (d : ℝ) * a_star z0 := by
      have hcongr : ∑ i : Fin d, a_star i = ∑ _i : Fin d, a_star z0 :=
        Finset.sum_congr rfl fun i _ ↦ hconst i z0
      rw [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    have hz0_one : a_star z0 = 1 := by
      have : (d : ℝ) * a_star z0 = (d : ℝ) * 1 := by linarith [ha_mem.2.1]
      exact mul_left_cancel₀ hd_pos.ne' this
    have hall_one : ∀ i : Fin d, a_star i = 1 := fun i ↦ by rw [hconst i z0, hz0_one]
    have hB_eq : tmplB a_star = (d : ℝ) :=
      (tmplB_eq_iff_forall_eq_one ha_mem.2.1).mpr hall_one
    linarith [ha_mem.2.2]
  obtain ⟨i₀, i₁, hne_val⟩ := hnot_const
  set α := max (a_star i₀) (a_star i₁)
  set β := min (a_star i₀) (a_star i₁)
  have hβ_pos : 0 < β := lt_min (ha_mem.1 i₀) (ha_mem.1 i₁)
  have hβα : β < α := by
    dsimp [α, β]
    rcases lt_or_gt_of_ne hne_val with hlt | hgt
    · rwa [min_eq_left hlt.le, max_eq_right hlt.le]
    · rwa [min_eq_right hgt.le, max_eq_left hgt.le]
  have hvals : ∀ i : Fin d, a_star i = α ∨ a_star i = β := fun i ↦ by
    have h3 := htwo i₀ i₁ i
    rcases h3 with h01 | h0i | h1i
    · exact (hne_val h01).elim
    · rcases le_total (a_star i₀) (a_star i₁) with hle | hle
      · right; rw [← h0i]; exact (min_eq_left hle).symm
      · left; rw [← h0i]; exact (max_eq_left hle).symm
    · rcases le_total (a_star i₀) (a_star i₁) with hle | hle
      · left; rw [← h1i]; exact (max_eq_right hle).symm
      · right; rw [← h1i]; exact (min_eq_right hle).symm
  classical
  let S : Finset (Fin d) := Finset.univ.filter (fun i ↦ a_star i = α)
  set s := S.card
  have hS_ne : S.Nonempty := by
    rcases le_total (a_star i₀) (a_star i₁) with hle | hle
    · exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (max_eq_right hle).symm⟩⟩
    · exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (max_eq_left hle).symm⟩⟩
  have hSc_ne : Sᶜ.Nonempty := by
    rcases le_total (a_star i₀) (a_star i₁) with hle | hle
    · refine ⟨i₀, Finset.mem_compl.mpr ?_⟩
      intro hmem
      have h0α : a_star i₀ = α := (Finset.mem_filter.mp hmem).2
      have h0β : a_star i₀ = β := (min_eq_left hle).symm
      linarith
    · refine ⟨i₁, Finset.mem_compl.mpr ?_⟩
      intro hmem
      have h1α : a_star i₁ = α := (Finset.mem_filter.mp hmem).2
      have h1β : a_star i₁ = β := (min_eq_right hle).symm
      linarith
  have hcard_sum : s + Sᶜ.card = d := by
    simp [s, Fintype.card_fin]
  have hs_ge : 1 ≤ s := Finset.card_pos.mpr hS_ne
  have hSc_ge : 1 ≤ Sᶜ.card := Finset.card_pos.mpr hSc_ne
  have hs_le : s ≤ d - 1 := by omega
  have hSc_card : Sᶜ.card = d - s := by omega
  have hsplit : ∀ g : ℝ → ℝ,
      ∑ i : Fin d, g (a_star i) = (s : ℝ) * g α + ((d - s : ℕ) : ℝ) * g β := fun g ↦ by
    rw [← Finset.sum_add_sum_compl S]
    have hS_sum : ∑ i ∈ S, g (a_star i) = (s : ℝ) * g α := by
      have hcongr : ∑ i ∈ S, g (a_star i) = ∑ _i ∈ S, g α :=
        Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hSc_sum : ∑ i ∈ Sᶜ, g (a_star i) = ((d - s : ℕ) : ℝ) * g β := by
      have hcongr : ∑ i ∈ Sᶜ, g (a_star i) = ∑ _i ∈ Sᶜ, g β :=
        Finset.sum_congr rfl fun i hi ↦ by
          have hne_α : a_star i ≠ α := fun h ↦
            Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          rcases hvals i with hα | hβ
          · exact (hne_α hα).elim
          · rw [hβ]
      rw [hcongr, Finset.sum_const, hSc_card, nsmul_eq_mul]
    rw [hS_sum, hSc_sum]
  refine ⟨s, α, β, hs_ge, hs_le, hβ_pos, hβα, ?_, ?_, ?_⟩
  · have := hsplit (fun t ↦ t)
    linarith [ha_mem.2.1]
  · have := hsplit (fun t ↦ t ^ 2)
    rw [← tmplB_def, ha_mem.2.2] at this
    linarith
  · intro a ha
    have hA_eq : tmplA a_star = (s : ℝ) / α + ((d - s : ℕ) : ℝ) / β := by
      rw [tmplA_def, hsplit (fun t ↦ 1 / t), mul_one_div, mul_one_div]
    rw [← hA_eq]
    exact ha_min ha

/-- Non-vacuity witness for `two_level_template_reduction`: for every $d \ge 3$, the singleton
GRR template `singGRRTemplate d` lies in `fixedSecondMomentSlice d (tmplB (singGRRTemplate d))`
with strict second-moment excess $d < B$. -/
theorem singGRRTemplate_mem_fixedSecondMomentSlice {d : ℕ} (hd : 3 ≤ d) :
    (d : ℝ) < tmplB (singGRRTemplate d) ∧
      singGRRTemplate d ∈ fixedSecondMomentSlice d (tmplB (singGRRTemplate d)) :=
  ⟨(singGRRTemplate_invariants hd).1,
    singGRRTemplate_pos hd, sum_singGRRTemplate hd, rfl⟩

end TwoLevelFixedSecondMoment

end Papers.arxiv_2603_18080
