module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Han Huang, Argyrios Gerogiannis,
   Subhonmesh Bose, Venugopal V. Veeravalli, "Learning Where to Look: UCB-Driven Controlled
   Sensing for Quickest Change Detection", arXiv:2603.28563 (v1),
   https://arxiv.org/abs/2603.28563. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Sequential.InformationBound
public import Mathlib.Probability.Process.HittingTime
public import Papers.arxiv_2603_28563.SampleSpace
public import Papers.arxiv_2603_28563.UCBPolicy

/-!
# PA-UCB-GLR Procedure for Unknown Distributions

This module formalizes the Bernoulli generalized likelihood ratio (GLR) change-point statistic,
normalized per-arm GLR rewards, GLR increment empirical variance, and the Per-Action UCB-GLR
(`PA-UCB-GLR`) online controlled-sensing procedure from Section 5 of *Learning Where to Look:
UCB-Driven Controlled Sensing for Quickest Change Detection* (`arXiv:2603.28563v1`). All
results in this module are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2603_28563.segMean`, `Papers.arxiv_2603_28563.segEmpMean`,
  `Papers.arxiv_2603_28563.bernoulliKL`, `Papers.arxiv_2603_28563.bernoulliGLR`: segment
  empirical means, Bernoulli Kullback–Leibler divergence, Bernoulli GLR statistic, nonnegativity
  on $[0, 1]$-valued sequences, vanishing on constant sequences, and prefix measurability.
* `Papers.arxiv_2603_28563.normGLRReward`, `Papers.arxiv_2603_28563.glrIncrement`,
  `Papers.arxiv_2603_28563.glrIncMean`, `Papers.arxiv_2603_28563.glrIncVar`: normalized GLR
  reward, consecutive GLR increments, telescoping increment mean, nonnegativity of the empirical
  increment variance, and prefix measurability.
* `Papers.arxiv_2603_28563.paUcbGlrIndex`, `Papers.arxiv_2603_28563.paUcbGlrAction`,
  `Papers.arxiv_2603_28563.paUcbGlrPolicy`, `Papers.arxiv_2603_28563.paUcbGlrStat`,
  `Papers.arxiv_2603_28563.paUcbGlrStoppingTime`: variance-adaptive UCB index, online
  `PA-UCB-GLR` causal control policy, per-action GLR stopping statistic, and filtration stopping
  time property.

## Source correspondence

From `arxiv.tex` (`arXiv:2603.28563v1`, Section 5):

*  (Bernoulli GLR statistic): `segMean`, `segEmpMean`,
  `segEmpMean_one_eq_segMean`, `segEmpMean_succ_eq_segMean`, `bernoulliKL`, `bernoulliGLR`,
  `bernoulliGLR_eq_oneIndexed`, `bernoulliGLR_nonneg`, `bernoulliGLR_eq_zero_of_const`,
  `measurable_bernoulliGLR`.
*  (normalized reward and GLR increment empirical variance): `normGLRReward`,
  `glrIncrement`, `glrIncMean`, `glrIncMean_eq_div`, `glrIncVar`, `glrIncVar_nonneg`.
*  (`PA-UCB-GLR` procedure): `totalPullCount`, `armSamples`,
  `armStream`, `glrStepReward`, `glrWindowMean`, `glrWindowVar`, `paUcbGlrIndex`,
  `paUcbGlrArmIndex`, `paUcbGlrNextAction`, `paUcbGlrAction`, `measurable_paUcbGlrAction`,
  `paUcbGlrPolicy`, `paUcbGlrStat`, `paUcbGlrStoppingTime`,
  `isStoppingTime_paUcbGlrStoppingTime`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_28563

/-! ### Segment Empirical Means and Bernoulli KL Divergence -/

section SegmentMeansAndKL

/-- Empirical mean of sequence `x : ℕ → ℝ` over the half-open index segment `[s, m)`, defaulting
to `0` when `m ≤ s`. -/
noncomputable def segMean (x : ℕ → ℝ) (s m : ℕ) : ℝ :=
  if m ≤ s then 0 else (∑ t ∈ Finset.Ico s m, x t) / ((m - s : ℕ) : ℝ)

lemma segMean_def (x : ℕ → ℝ) (s m : ℕ) :
    segMean x s m = if m ≤ s then 0 else (∑ t ∈ Finset.Ico s m, x t) / ((m - s : ℕ) : ℝ) :=
  rfl

@[simp]
lemma segMean_of_le (x : ℕ → ℝ) {s m : ℕ} (h : m ≤ s) : segMean x s m = 0 :=
  ite_eq_left h

lemma segMean_self (x : ℕ → ℝ) (m : ℕ) : segMean x m m = 0 :=
  segMean_of_le x le_rfl

lemma segMean_of_lt (x : ℕ → ℝ) {s m : ℕ} (h : s < m) :
    segMean x s m = (∑ t ∈ Finset.Ico s m, x t) / ((m - s : ℕ) : ℝ) :=
  ite_eq_right (not_le.mpr h)

lemma segMean_congr {x₁ x₂ : ℕ → ℝ} {s m : ℕ} (h : ∀ t ∈ Finset.Ico s m, x₁ t = x₂ t) :
    segMean x₁ s m = segMean x₂ s m := by
  simp only [segMean]
  split_ifs
  · rfl
  · rw [Finset.sum_congr rfl h]

lemma segMean_const (c : ℝ) {s m : ℕ} (h : s < m) : segMean (fun _ ↦ c) s m = c := by
  rw [segMean_of_lt _ h, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    mul_div_cancel_left₀ c (Nat.cast_ne_zero.mpr (Nat.sub_pos_of_lt h).ne')]

lemma segMean_nonneg {x : ℕ → ℝ} {s m : ℕ} (hx : ∀ t ∈ Finset.Ico s m, 0 ≤ x t) :
    0 ≤ segMean x s m := by
  by_cases h : m ≤ s
  · rw [segMean_of_le x h]
  · rw [segMean_of_lt x (not_le.mp h)]
    exact div_nonneg (Finset.sum_nonneg hx) (Nat.cast_nonneg _)

lemma segMean_le_one {x : ℕ → ℝ} {s m : ℕ} (hx : ∀ t ∈ Finset.Ico s m, x t ≤ 1) :
    segMean x s m ≤ 1 := by
  by_cases h : m ≤ s
  · rw [segMean_of_le x h]; exact zero_le_one
  · have hlt : s < m := not_le.mp h
    have hpos : (0 : ℝ) < ((m - s : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hlt)
    rw [segMean_of_lt x hlt, div_le_one hpos]
    calc ∑ t ∈ Finset.Ico s m, x t
        ≤ ∑ _t ∈ Finset.Ico s m, (1 : ℝ) := Finset.sum_le_sum hx
      _ = ((m - s : ℕ) : ℝ) := by simp [Nat.card_Ico]

/-- When `s < m` and all entries of `x` on `[s, m)` lie in `[0, 1]`, `segMean x s m` lies in
`[0, 1]`. -/
theorem segMean_mem_Icc {x : ℕ → ℝ} {s m : ℕ} (_h : s < m)
    (hx : ∀ t ∈ Finset.Ico s m, x t ∈ Set.Icc 0 1) :
    segMean x s m ∈ Set.Icc 0 1 :=
  ⟨segMean_nonneg fun t ht ↦ (hx t ht).1, segMean_le_one fun t ht ↦ (hx t ht).2⟩

/-- One-indexed segment empirical mean $\hat\mu_{t_1:t_2} = \frac{1}{t_2 - t_1 + 1}
\sum_{t=t_1}^{t_2} x_t$, defaulting to `0` when `t₂ < t₁`. -/
noncomputable def segEmpMean (x : ℕ → ℝ) (t₁ t₂ : ℕ) : ℝ :=
  if t₂ < t₁ then 0 else (∑ t ∈ Finset.Icc t₁ t₂, x t) / ((t₂ - t₁ + 1 : ℕ) : ℝ)

lemma segEmpMean_def (x : ℕ → ℝ) (t₁ t₂ : ℕ) :
    segEmpMean x t₁ t₂ =
      if t₂ < t₁ then 0 else (∑ t ∈ Finset.Icc t₁ t₂, x t) / ((t₂ - t₁ + 1 : ℕ) : ℝ) :=
  rfl

@[simp]
lemma segEmpMean_of_lt (x : ℕ → ℝ) {t₁ t₂ : ℕ} (h : t₂ < t₁) : segEmpMean x t₁ t₂ = 0 :=
  ite_eq_left h

lemma segEmpMean_of_le (x : ℕ → ℝ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    segEmpMean x t₁ t₂ = (∑ t ∈ Finset.Icc t₁ t₂, x t) / ((t₂ - t₁ + 1 : ℕ) : ℝ) :=
  ite_eq_right (not_lt.mpr h)

private lemma segEmpMean_succ_eq_segMean_aux (x : ℕ → ℝ) (s m : ℕ) :
    segEmpMean (fun t ↦ x (t - 1)) (s + 1) m = segMean x s m := by
  by_cases hsm : m ≤ s
  · rw [segEmpMean_of_lt _ (Nat.lt_succ_of_le hsm), segMean_of_le _ hsm]
  · have hlt : s < m := not_le.mp hsm
    rw [segEmpMean_of_le _ (Nat.succ_le_of_lt hlt), segMean_of_lt _ hlt]
    have hden : m - (s + 1) + 1 = m - s := by omega
    rw [hden]
    congr 1
    refine Finset.sum_bij (fun t _ ↦ t - 1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro t ht; rw [Finset.mem_Icc] at ht; rw [Finset.mem_Ico]; omega
    · intro t₁ ht₁ t₂ ht₂ h; rw [Finset.mem_Icc] at ht₁ ht₂; omega
    · intro u hu; rw [Finset.mem_Ico] at hu
      exact ⟨u + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Bridge between one-indexed `segEmpMean` on `[1, m]` and zero-indexed `segMean` on `[0, m)`. -/
theorem segEmpMean_one_eq_segMean (x : ℕ → ℝ) (m : ℕ) :
    segEmpMean (fun t ↦ x (t - 1)) 1 m = segMean x 0 m :=
  segEmpMean_succ_eq_segMean_aux x 0 m

/-- Bridge between one-indexed `segEmpMean` on `[s + 1, m]` and zero-indexed `segMean` on
`[s, m)` for `1 ≤ s`. -/
theorem segEmpMean_succ_eq_segMean (x : ℕ → ℝ) {s : ℕ} (_hs : 1 ≤ s) (m : ℕ) :
    segEmpMean (fun t ↦ x (t - 1)) (s + 1) m = segMean x s m :=
  segEmpMean_succ_eq_segMean_aux x s m

/-- Bernoulli Kullback–Leibler divergence $\mathrm{kl}(p, q) = p \log(p/q) +
(1 - p)\log((1 - p)/(1 - q))$. -/
noncomputable def bernoulliKL (p q : ℝ) : ℝ := InformationTheory.binaryKLDiv p q

lemma bernoulliKL_def (p q : ℝ) : bernoulliKL p q = InformationTheory.binaryKLDiv p q := rfl

lemma bernoulliKL_eq_log (p q : ℝ) :
    bernoulliKL p q = p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := rfl

@[simp, grind =]
lemma bernoulliKL_self (q : ℝ) : bernoulliKL q q = 0 :=
  InformationTheory.binaryKLDiv_self q

@[simp, grind =]
lemma bernoulliKL_zero_left (q : ℝ) : bernoulliKL 0 q = -Real.log (1 - q) :=
  InformationTheory.binaryKLDiv_zero_left q

@[simp, grind =]
lemma bernoulliKL_one_left (q : ℝ) : bernoulliKL 1 q = -Real.log q :=
  InformationTheory.binaryKLDiv_one_left q

/-- Nonnegativity of `bernoulliKL p q` for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
theorem bernoulliKL_nonneg {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 ≤ bernoulliKL p q :=
  InformationTheory.binaryKLDiv_nonneg hp hq

/-- Characterization of `bernoulliKL p q = 0` for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
theorem bernoulliKL_eq_zero_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    bernoulliKL p q = 0 ↔ p = q :=
  InformationTheory.binaryKLDiv_eq_zero_iff hp hq

/-- Strict positivity of `bernoulliKL p q` for `p ∈ [0, 1]` and `q ∈ (0, 1)`. -/
theorem bernoulliKL_pos_iff {p q : ℝ} (hp : p ∈ Set.Icc 0 1) (hq : q ∈ Set.Ioo 0 1) :
    0 < bernoulliKL p q ↔ p ≠ q :=
  InformationTheory.binaryKLDiv_pos_iff hp hq

/-- Joint Borel measurability of `(p, q) ↦ bernoulliKL p q` on `ℝ × ℝ`. -/
theorem measurable_bernoulliKL : Measurable (Function.uncurry bernoulliKL) := by
  change Measurable (fun p : ℝ × ℝ ↦
    p.1 * Real.log (p.1 / p.2) + (1 - p.1) * Real.log ((1 - p.1) / (1 - p.2)))
  fun_prop

end SegmentMeansAndKL

/-! ### Bernoulli Generalized Likelihood Ratio (GLR) Statistic -/

section BernoulliGLR

/-- Bernoulli generalized likelihood ratio (GLR) change-point statistic
$\mathrm{GLR}(m) = \max_{1 \le s < m} \{ s\,\mathrm{kl}(\hat\mu_{0:s}, \hat\mu_{0:m}) +
(m - s)\,\mathrm{kl}(\hat\mu_{s:m}, \hat\mu_{0:m}) \}$ on zero-indexed observations `x : ℕ → ℝ`
(defaulting to `0` for `m ≤ 1`). -/
noncomputable def bernoulliGLR (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  if h : (Finset.Ioo 0 m).Nonempty then
    (Finset.Ioo 0 m).sup' h (fun s ↦
      (s : ℝ) * bernoulliKL (segMean x 0 s) (segMean x 0 m) +
        ((m - s : ℕ) : ℝ) * bernoulliKL (segMean x s m) (segMean x 0 m))
  else 0

lemma bernoulliGLR_def (x : ℕ → ℝ) (m : ℕ) :
    bernoulliGLR x m =
      if h : (Finset.Ioo 0 m).Nonempty then
        (Finset.Ioo 0 m).sup' h (fun s ↦
          (s : ℝ) * bernoulliKL (segMean x 0 s) (segMean x 0 m) +
            ((m - s : ℕ) : ℝ) * bernoulliKL (segMean x s m) (segMean x 0 m))
      else 0 :=
  rfl

lemma bernoulliGLR_of_le_one (x : ℕ → ℝ) {m : ℕ} (hm : m ≤ 1) : bernoulliGLR x m = 0 := by
  have hemp : ¬ (Finset.Ioo 0 m).Nonempty := by
    rintro ⟨s, hs⟩; rw [Finset.mem_Ioo] at hs; omega
  exact dite_eq_right hemp

@[simp]
lemma bernoulliGLR_zero (x : ℕ → ℝ) : bernoulliGLR x 0 = 0 :=
  bernoulliGLR_of_le_one x (by decide)

@[simp]
lemma bernoulliGLR_one (x : ℕ → ℝ) : bernoulliGLR x 1 = 0 :=
  bernoulliGLR_of_le_one x le_rfl

lemma bernoulliGLR_of_one_lt (x : ℕ → ℝ) {m : ℕ} (hm : 1 < m) :
    bernoulliGLR x m =
      (Finset.Ioo 0 m).sup' ⟨1, Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, hm⟩⟩ (fun s ↦
        (s : ℝ) * bernoulliKL (segMean x 0 s) (segMean x 0 m) +
          ((m - s : ℕ) : ℝ) * bernoulliKL (segMean x s m) (segMean x 0 m)) :=
  dite_eq_left ⟨1, Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, hm⟩⟩

/-- Expression of `bernoulliGLR` in terms of one-indexed segment empirical means `segEmpMean`. -/
theorem bernoulliGLR_eq_oneIndexed (x : ℕ → ℝ) (m : ℕ) :
    bernoulliGLR x m =
      if h : (Finset.Ioo 0 m).Nonempty then
        (Finset.Ioo 0 m).sup' h (fun s ↦
          (s : ℝ) * bernoulliKL (segEmpMean (fun t ↦ x (t - 1)) 1 s)
            (segEmpMean (fun t ↦ x (t - 1)) 1 m) +
          ((m - s : ℕ) : ℝ) * bernoulliKL (segEmpMean (fun t ↦ x (t - 1)) (s + 1) m)
            (segEmpMean (fun t ↦ x (t - 1)) 1 m))
      else 0 := by
  simp only [bernoulliGLR]
  split_ifs with h
  · refine Finset.sup'_congr h rfl fun s hs ↦ ?_
    have hs1 : 1 ≤ s := (Finset.mem_Ioo.mp hs).1
    rw [segEmpMean_one_eq_segMean, segEmpMean_one_eq_segMean, segEmpMean_succ_eq_segMean x hs1 m]
  · rfl

/-- `bernoulliGLR x m` depends only on the first `m` entries `x 0, ..., x (m - 1)`. -/
theorem bernoulliGLR_congr {x₁ x₂ : ℕ → ℝ} {m : ℕ} (h : ∀ t < m, x₁ t = x₂ t) :
    bernoulliGLR x₁ m = bernoulliGLR x₂ m := by
  simp only [bernoulliGLR]
  split_ifs with hne
  · refine Finset.sup'_congr hne rfl fun s hs ↦ ?_
    have hsm : s < m := (Finset.mem_Ioo.mp hs).2
    have h0s : segMean x₁ 0 s = segMean x₂ 0 s :=
      segMean_congr fun t ht ↦ h t ((Finset.mem_Ico.mp ht).2.trans hsm)
    have hsm_seg : segMean x₁ s m = segMean x₂ s m :=
      segMean_congr fun t ht ↦ h t (Finset.mem_Ico.mp ht).2
    have h0m : segMean x₁ 0 m = segMean x₂ 0 m :=
      segMean_congr fun t ht ↦ h t (Finset.mem_Ico.mp ht).2
    rw [h0s, hsm_seg, h0m]
  · rfl

/-- `bernoulliGLR x m` vanishes whenever `x` is constant on `{0, ..., m - 1}`. -/
theorem bernoulliGLR_eq_zero_of_const (c : ℝ) (x : ℕ → ℝ) (m : ℕ) (h : ∀ t < m, x t = c) :
    bernoulliGLR x m = 0 := by
  by_cases hm : m ≤ 1
  · exact bernoulliGLR_of_le_one x hm
  · have hm1 : 1 < m := not_le.mp hm
    rw [bernoulliGLR_of_one_lt x hm1]
    have h0m : segMean x 0 m = c := by
      rw [segMean_congr (x₂ := fun _ ↦ c) fun t ht ↦ h t (Finset.mem_Ico.mp ht).2,
        segMean_const c (Nat.zero_lt_of_lt hm1)]
    have hzero : ∀ s ∈ Finset.Ioo 0 m,
        (s : ℝ) * bernoulliKL (segMean x 0 s) (segMean x 0 m) +
          ((m - s : ℕ) : ℝ) * bernoulliKL (segMean x s m) (segMean x 0 m) = 0 := by
      intro s hs
      obtain ⟨hs0, hsm⟩ := Finset.mem_Ioo.mp hs
      have h0s : segMean x 0 s = c := by
        rw [segMean_congr (x₂ := fun _ ↦ c) fun t ht ↦ h t ((Finset.mem_Ico.mp ht).2.trans hsm),
          segMean_const c hs0]
      have hsm_eq : segMean x s m = c := by
        rw [segMean_congr (x₂ := fun _ ↦ c) fun t ht ↦ h t (Finset.mem_Ico.mp ht).2,
          segMean_const c hsm]
      rw [h0s, hsm_eq, h0m, bernoulliKL_self, mul_zero, mul_zero, add_zero]
    have h1_mem : 1 ∈ Finset.Ioo 0 m := Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, hm1⟩
    exact le_antisymm (Finset.sup'_le _ _ fun s hs ↦ le_of_eq (hzero s hs))
      (le_of_eq_of_le (hzero 1 h1_mem).symm (Finset.le_sup' (fun s : ℕ ↦
        (s : ℝ) * bernoulliKL (segMean x 0 s) (segMean x 0 m) +
          ((m - s : ℕ) : ℝ) * bernoulliKL (segMean x s m) (segMean x 0 m)) h1_mem))

/-- Nonnegativity of `bernoulliGLR x m` for any sequence `x` with `x t ∈ [0, 1]` for `t < m`. -/
theorem bernoulliGLR_nonneg {x : ℕ → ℝ} {m : ℕ} (hx : ∀ t < m, x t ∈ Set.Icc 0 1) :
    0 ≤ bernoulliGLR x m := by
  by_cases hm : m ≤ 1
  · rw [bernoulliGLR_of_le_one x hm]
  · have hm1 : 1 < m := not_le.mp hm
    have hm0 : 0 < m := Nat.zero_lt_of_lt hm1
    have hq_mem : segMean x 0 m ∈ Set.Icc 0 1 :=
      segMean_mem_Icc hm0 fun t ht ↦ hx t (Finset.mem_Ico.mp ht).2
    by_cases hq0 : segMean x 0 m = 0
    · rw [segMean_of_lt x hm0, div_eq_zero_iff] at hq0
      have hsum0 : ∑ t ∈ Finset.Ico 0 m, x t = 0 :=
        hq0.resolve_right (Nat.cast_ne_zero.mpr hm0.ne')
      have hx0 : ∀ t < m, x t = 0 := fun t ht ↦
        (Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦
          (hx s (Finset.mem_Ico.mp hs).2).1).mp hsum0 t (Finset.mem_Ico.mpr ⟨Nat.zero_le t, ht⟩)
      rw [bernoulliGLR_eq_zero_of_const 0 x m hx0]
    · by_cases hq1 : segMean x 0 m = 1
      · rw [segMean_of_lt x hm0, div_eq_one_iff_eq (Nat.cast_ne_zero.mpr hm0.ne')] at hq1
        have hsum1 : ∑ t ∈ Finset.Ico 0 m, (1 - x t) = 0 := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico,
            nsmul_eq_mul, mul_one, hq1, sub_self]
        have hx1 : ∀ t < m, x t = 1 := fun t ht ↦ by
          have hsub := (Finset.sum_eq_zero_iff_of_nonneg fun s hs ↦
            sub_nonneg.mpr (hx s (Finset.mem_Ico.mp hs).2).2).mp hsum1 t
            (Finset.mem_Ico.mpr ⟨Nat.zero_le t, ht⟩)
          linarith
        rw [bernoulliGLR_eq_zero_of_const 1 x m hx1]
      · have hq_ioo : segMean x 0 m ∈ Set.Ioo 0 1 :=
          ⟨lt_of_le_of_ne hq_mem.1 (Ne.symm hq0), lt_of_le_of_ne hq_mem.2 hq1⟩
        have h1_mem : 1 ∈ Finset.Ioo 0 m := Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, hm1⟩
        have hp1 : segMean x 0 1 ∈ Set.Icc 0 1 :=
          segMean_mem_Icc Nat.zero_lt_one fun t ht ↦ hx t ((Finset.mem_Ico.mp ht).2.trans hm1)
        have hp2 : segMean x 1 m ∈ Set.Icc 0 1 :=
          segMean_mem_Icc hm1 fun t ht ↦ hx t (Finset.mem_Ico.mp ht).2
        have hterm : 0 ≤ ((1 : ℕ) : ℝ) * bernoulliKL (segMean x 0 1) (segMean x 0 m) +
            ((m - 1 : ℕ) : ℝ) * bernoulliKL (segMean x 1 m) (segMean x 0 m) :=
          add_nonneg (mul_nonneg (Nat.cast_nonneg 1) (bernoulliKL_nonneg hp1 hq_ioo))
            (mul_nonneg (Nat.cast_nonneg _) (bernoulliKL_nonneg hp2 hq_ioo))
        rw [bernoulliGLR_of_one_lt x hm1]
        exact hterm.trans (Finset.le_sup' (fun s : ℕ ↦
          (s : ℝ) * bernoulliKL (segMean x 0 s) (segMean x 0 m) +
            ((m - s : ℕ) : ℝ) * bernoulliKL (segMean x s m) (segMean x 0 m)) h1_mem)

private lemma measurable_finset_sum_custom {Ω : Type*} {𝒢 : MeasurableSpace Ω} {ι : Type*}
    (S : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ i ∈ S, Measurable[𝒢] (f i)) :
    Measurable[𝒢] (fun ω ↦ ∑ i ∈ S, f i ω) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      ext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma measurable_finset_sup'_custom {Ω : Type*} {𝒢 : MeasurableSpace Ω} {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) (f : ι → Ω → ℝ) (hf : ∀ i ∈ S, Measurable[𝒢] (f i)) :
    Measurable[𝒢] (fun ω ↦ S.sup' hS (fun i ↦ f i ω)) := by
  induction hS using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a s ha hs ih =>
    have hsup : (fun ω ↦ (s.cons a ha).sup' ⟨a, Finset.mem_cons_self a s⟩ (fun i ↦ f i ω)) =
        fun ω ↦ f a ω ⊔ s.sup' hs (fun i ↦ f i ω) := by
      ext ω; exact Finset.sup'_cons _ _
    rw [hsup]
    exact (hf a (Finset.mem_cons_self a s)).sup
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma measurable_segMean_of_mem {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {s m : ℕ} (hX : ∀ t ∈ Finset.Ico s m, Measurable[𝒢] (X t)) :
    Measurable[𝒢] (fun ω ↦ segMean (fun t ↦ X t ω) s m) := by
  by_cases h : m ≤ s
  · have heq : (fun ω ↦ segMean (fun t ↦ X t ω) s m) = fun _ ↦ 0 :=
      funext fun ω ↦ segMean_of_le _ h
    rw [heq]; exact measurable_const
  · have hlt : s < m := not_le.mp h
    have heq : (fun ω ↦ segMean (fun t ↦ X t ω) s m) =
        fun ω ↦ (∑ t ∈ Finset.Ico s m, X t ω) * (((m - s : ℕ) : ℝ)⁻¹) := by
      ext ω; rw [segMean_of_lt _ hlt, div_eq_mul_inv]
    rw [heq]
    exact (measurable_finset_sum_custom (Finset.Ico s m) X hX).mul_const _

/-- Prefix measurability of `bernoulliGLR`: if `X t` is `𝒢`-measurable for all `t < m`, then
`ω ↦ bernoulliGLR (fun t ↦ X t ω) m` is `𝒢`-measurable. -/
theorem measurable_bernoulliGLR_of_lt {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {m : ℕ} (hX : ∀ t < m, Measurable[𝒢] (X t)) :
    Measurable[𝒢] (fun ω ↦ bernoulliGLR (fun t ↦ X t ω) m) := by
  by_cases hm : m ≤ 1
  · have heq : (fun ω ↦ bernoulliGLR (fun t ↦ X t ω) m) = fun _ ↦ 0 :=
      funext fun ω ↦ bernoulliGLR_of_le_one _ hm
    rw [heq]; exact measurable_const
  · have hm1 : 1 < m := not_le.mp hm
    have hne : (Finset.Ioo 0 m).Nonempty := ⟨1, Finset.mem_Ioo.mpr ⟨Nat.zero_lt_one, hm1⟩⟩
    have heq : (fun ω ↦ bernoulliGLR (fun t ↦ X t ω) m) =
        fun ω ↦ (Finset.Ioo 0 m).sup' hne (fun s ↦
          (s : ℝ) * bernoulliKL (segMean (fun t ↦ X t ω) 0 s) (segMean (fun t ↦ X t ω) 0 m) +
            ((m - s : ℕ) : ℝ) *
              bernoulliKL (segMean (fun t ↦ X t ω) s m) (segMean (fun t ↦ X t ω) 0 m)) := by
      ext ω; exact bernoulliGLR_of_one_lt _ hm1
    rw [heq]
    have h0m : Measurable[𝒢] (fun ω ↦ segMean (fun t ↦ X t ω) 0 m) :=
      measurable_segMean_of_mem fun t ht ↦ hX t (Finset.mem_Ico.mp ht).2
    refine measurable_finset_sup'_custom (Finset.Ioo 0 m) hne _ fun s hs ↦ ?_
    have hsm : s < m := (Finset.mem_Ioo.mp hs).2
    have h0s : Measurable[𝒢] (fun ω ↦ segMean (fun t ↦ X t ω) 0 s) :=
      measurable_segMean_of_mem fun t ht ↦ hX t ((Finset.mem_Ico.mp ht).2.trans hsm)
    have hsm_seg : Measurable[𝒢] (fun ω ↦ segMean (fun t ↦ X t ω) s m) :=
      measurable_segMean_of_mem fun t ht ↦ hX t (Finset.mem_Ico.mp ht).2
    have hkl1 : Measurable[𝒢]
        (fun ω ↦ bernoulliKL (segMean (fun t ↦ X t ω) 0 s) (segMean (fun t ↦ X t ω) 0 m)) :=
      measurable_bernoulliKL.comp (h0s.prodMk h0m)
    have hkl2 : Measurable[𝒢]
        (fun ω ↦ bernoulliKL (segMean (fun t ↦ X t ω) s m) (segMean (fun t ↦ X t ω) 0 m)) :=
      measurable_bernoulliKL.comp (hsm_seg.prodMk h0m)
    exact (hkl1.const_mul (s : ℝ)).add (hkl2.const_mul ((m - s : ℕ) : ℝ))

/-- Ambient Borel measurability of `x ↦ bernoulliGLR x m` on `ℕ → ℝ`. -/
theorem measurable_bernoulliGLR (m : ℕ) : Measurable (fun x : ℕ → ℝ ↦ bernoulliGLR x m) :=
  measurable_bernoulliGLR_of_lt fun t _ ↦ measurable_pi_apply t

end BernoulliGLR

/-! ### Normalized GLR Reward, GLR Increments, and Empirical Increment Variance -/

section GLRRewardAndVariance

/-- Normalized GLR reward $R(m) = \mathrm{GLR}(m) / m$ (defaulting to `0` at `m = 0`). -/
noncomputable def normGLRReward (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else bernoulliGLR x m / (m : ℝ)

lemma normGLRReward_def (x : ℕ → ℝ) (m : ℕ) :
    normGLRReward x m = if m = 0 then 0 else bernoulliGLR x m / (m : ℝ) := rfl

@[simp]
lemma normGLRReward_zero (x : ℕ → ℝ) : normGLRReward x 0 = 0 := ite_eq_left rfl

lemma normGLRReward_of_ne_zero (x : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0) :
    normGLRReward x m = bernoulliGLR x m / (m : ℝ) := ite_eq_right hm

lemma normGLRReward_of_pos (x : ℕ → ℝ) {m : ℕ} (hm : 0 < m) :
    normGLRReward x m = bernoulliGLR x m / (m : ℝ) := normGLRReward_of_ne_zero x hm.ne'

/-- `normGLRReward x m` depends only on `x 0, ..., x (m - 1)`. -/
theorem normGLRReward_congr {x₁ x₂ : ℕ → ℝ} {m : ℕ} (h : ∀ t < m, x₁ t = x₂ t) :
    normGLRReward x₁ m = normGLRReward x₂ m := by
  simp only [normGLRReward, bernoulliGLR_congr h]

/-- Nonnegativity of `normGLRReward x m` when `x t ∈ [0, 1]` for `t < m`. -/
theorem normGLRReward_nonneg {x : ℕ → ℝ} {m : ℕ} (hx : ∀ t < m, x t ∈ Set.Icc 0 1) :
    0 ≤ normGLRReward x m := by
  by_cases hm : m = 0
  · rw [hm, normGLRReward_zero]
  · rw [normGLRReward_of_ne_zero x hm]
    exact div_nonneg (bernoulliGLR_nonneg hx) (Nat.cast_nonneg m)

/-- Prefix measurability of `normGLRReward`. -/
theorem measurable_normGLRReward_of_lt {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {m : ℕ} (hX : ∀ t < m, Measurable[𝒢] (X t)) :
    Measurable[𝒢] (fun ω ↦ normGLRReward (fun t ↦ X t ω) m) := by
  by_cases hm : m = 0
  · subst hm
    have heq : (fun ω ↦ normGLRReward (fun t ↦ X t ω) 0) = fun _ ↦ 0 :=
      funext fun _ ↦ normGLRReward_zero _
    rw [heq]; exact measurable_const
  · have heq : (fun ω ↦ normGLRReward (fun t ↦ X t ω) m) =
        fun ω ↦ bernoulliGLR (fun t ↦ X t ω) m * ((m : ℝ)⁻¹) := by
      ext ω; rw [normGLRReward_of_ne_zero _ hm, div_eq_mul_inv]
    rw [heq]
    exact (measurable_bernoulliGLR_of_lt hX).mul_const _

/-- Ambient Borel measurability of `x ↦ normGLRReward x m` on `ℕ → ℝ`. -/
theorem measurable_normGLRReward (m : ℕ) : Measurable (fun x : ℕ → ℝ ↦ normGLRReward x m) :=
  measurable_normGLRReward_of_lt fun t _ ↦ measurable_pi_apply t

/-- Consecutive GLR increment $\Delta G(m) = \mathrm{GLR}(m) - \mathrm{GLR}(m - 1)$. -/
noncomputable def glrIncrement (x : ℕ → ℝ) (m : ℕ) : ℝ :=
  bernoulliGLR x m - bernoulliGLR x (m - 1)

lemma glrIncrement_def (x : ℕ → ℝ) (m : ℕ) :
    glrIncrement x m = bernoulliGLR x m - bernoulliGLR x (m - 1) := rfl

@[simp]
lemma glrIncrement_zero (x : ℕ → ℝ) : glrIncrement x 0 = 0 := by simp [glrIncrement]

@[simp]
lemma glrIncrement_one (x : ℕ → ℝ) : glrIncrement x 1 = 0 := by simp [glrIncrement]

/-- `glrIncrement x m` depends only on `x 0, ..., x (m - 1)`. -/
theorem glrIncrement_congr {x₁ x₂ : ℕ → ℝ} {m : ℕ} (h : ∀ t < m, x₁ t = x₂ t) :
    glrIncrement x₁ m = glrIncrement x₂ m := by
  simp only [glrIncrement]
  rw [bernoulliGLR_congr h,
    bernoulliGLR_congr fun t ht ↦ h t (lt_of_lt_of_le ht (Nat.sub_le m 1))]

/-- Prefix measurability of `glrIncrement`. -/
theorem measurable_glrIncrement_of_lt {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {m : ℕ} (hX : ∀ t < m, Measurable[𝒢] (X t)) :
    Measurable[𝒢] (fun ω ↦ glrIncrement (fun t ↦ X t ω) m) :=
  (measurable_bernoulliGLR_of_lt hX).sub
    (measurable_bernoulliGLR_of_lt fun t ht ↦ hX t (lt_of_lt_of_le ht (Nat.sub_le m 1)))

/-- Ambient Borel measurability of `x ↦ glrIncrement x m` on `ℕ → ℝ`. -/
theorem measurable_glrIncrement (m : ℕ) : Measurable (fun x : ℕ → ℝ ↦ glrIncrement x m) :=
  measurable_glrIncrement_of_lt fun t _ ↦ measurable_pi_apply t

/-- Empirical mean of GLR increments $\overline{\Delta G}(L) = \frac{1}{L - 1}
\sum_{m=2}^{L} \Delta G(m)$ (defaulting to `0` for `L ≤ 1`). -/
noncomputable def glrIncMean (x : ℕ → ℝ) (L : ℕ) : ℝ :=
  if L ≤ 1 then 0 else (∑ m ∈ Finset.Icc 2 L, glrIncrement x m) / ((L - 1 : ℕ) : ℝ)

lemma glrIncMean_def (x : ℕ → ℝ) (L : ℕ) :
    glrIncMean x L =
      if L ≤ 1 then 0 else (∑ m ∈ Finset.Icc 2 L, glrIncrement x m) / ((L - 1 : ℕ) : ℝ) :=
  rfl

lemma glrIncMean_of_le_one (x : ℕ → ℝ) {L : ℕ} (hL : L ≤ 1) : glrIncMean x L = 0 :=
  ite_eq_left hL

@[simp]
lemma glrIncMean_zero (x : ℕ → ℝ) : glrIncMean x 0 = 0 := glrIncMean_of_le_one x (by decide)

@[simp]
lemma glrIncMean_one (x : ℕ → ℝ) : glrIncMean x 1 = 0 := glrIncMean_of_le_one x le_rfl

/-- Telescoping sum of GLR increments $\sum_{m=2}^{L} \Delta G(m) = \mathrm{GLR}(L)$ for `1 ≤ L`. -/
theorem sum_glrIncrement_Icc (x : ℕ → ℝ) {L : ℕ} (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Icc 2 L, glrIncrement x m = bernoulliGLR x L := by
  induction L, hL using Nat.le_induction with
  | base =>
    have hemp : Finset.Icc 2 1 = ∅ := by ext m; simp
    rw [hemp, Finset.sum_empty, bernoulliGLR_one]
  | succ k hk ih =>
    have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 2 k := by simp
    rw [hIcc, Finset.sum_insert hnot, ih, glrIncrement_def, Nat.add_sub_cancel]
    ring

/-- Telescoping evaluation $\overline{\Delta G}(L) = \mathrm{GLR}(L) / (L - 1)$ for `2 ≤ L`. -/
theorem glrIncMean_eq_div (x : ℕ → ℝ) {L : ℕ} (hL : 2 ≤ L) :
    glrIncMean x L = bernoulliGLR x L / ((L - 1 : ℕ) : ℝ) := by
  rw [glrIncMean_def, ite_eq_right (not_le.mpr (lt_of_lt_of_le Nat.one_lt_two hL)),
    sum_glrIncrement_Icc x (le_trans (by decide : 1 ≤ 2) hL)]

/-- `glrIncMean x L` depends only on `x 0, ..., x (L - 1)`. -/
theorem glrIncMean_congr {x₁ x₂ : ℕ → ℝ} {L : ℕ} (h : ∀ t < L, x₁ t = x₂ t) :
    glrIncMean x₁ L = glrIncMean x₂ L := by
  simp only [glrIncMean]
  split_ifs
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    exact glrIncrement_congr fun t ht ↦ h t (lt_of_lt_of_le ht (Finset.mem_Icc.mp hm).2)

/-- Prefix measurability of `glrIncMean`. -/
theorem measurable_glrIncMean_of_lt {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {L : ℕ} (hX : ∀ t < L, Measurable[𝒢] (X t)) :
    Measurable[𝒢] (fun ω ↦ glrIncMean (fun t ↦ X t ω) L) := by
  by_cases hL : L ≤ 1
  · have heq : (fun ω ↦ glrIncMean (fun t ↦ X t ω) L) = fun _ ↦ 0 :=
      funext fun _ ↦ glrIncMean_of_le_one _ hL
    rw [heq]; exact measurable_const
  · have h2 : 2 ≤ L := by omega
    have heq : (fun ω ↦ glrIncMean (fun t ↦ X t ω) L) =
        fun ω ↦ bernoulliGLR (fun t ↦ X t ω) L * (((L - 1 : ℕ) : ℝ)⁻¹) := by
      ext ω; rw [glrIncMean_eq_div _ h2, div_eq_mul_inv]
    rw [heq]
    exact (measurable_bernoulliGLR_of_lt hX).mul_const _

/-- Ambient Borel measurability of `x ↦ glrIncMean x L` on `ℕ → ℝ`. -/
theorem measurable_glrIncMean (L : ℕ) : Measurable (fun x : ℕ → ℝ ↦ glrIncMean x L) :=
  measurable_glrIncMean_of_lt fun t _ ↦ measurable_pi_apply t

/-- Empirical variance of GLR increments $\widehat{\sigma}^2(L) = \frac{1}{L - 2}
\sum_{m=2}^{L} (\Delta G(m) - \overline{\Delta G}(L))^2$ (defaulting to `0` for `L ≤ 2`). -/
noncomputable def glrIncVar (x : ℕ → ℝ) (L : ℕ) : ℝ :=
  if L ≤ 2 then 0
  else (∑ m ∈ Finset.Icc 2 L, (glrIncrement x m - glrIncMean x L) ^ 2) / ((L - 2 : ℕ) : ℝ)

lemma glrIncVar_def (x : ℕ → ℝ) (L : ℕ) :
    glrIncVar x L =
      if L ≤ 2 then 0
      else (∑ m ∈ Finset.Icc 2 L, (glrIncrement x m - glrIncMean x L) ^ 2) / ((L - 2 : ℕ) : ℝ) :=
  rfl

lemma glrIncVar_of_le_two (x : ℕ → ℝ) {L : ℕ} (hL : L ≤ 2) : glrIncVar x L = 0 :=
  ite_eq_left hL

@[simp]
lemma glrIncVar_zero (x : ℕ → ℝ) : glrIncVar x 0 = 0 := glrIncVar_of_le_two x (by decide)

@[simp]
lemma glrIncVar_one (x : ℕ → ℝ) : glrIncVar x 1 = 0 := glrIncVar_of_le_two x (by decide)

@[simp]
lemma glrIncVar_two (x : ℕ → ℝ) : glrIncVar x 2 = 0 := glrIncVar_of_le_two x le_rfl

/-- Nonnegativity of the empirical GLR increment variance `glrIncVar x L` for all `x` and `L`. -/
theorem glrIncVar_nonneg (x : ℕ → ℝ) (L : ℕ) : 0 ≤ glrIncVar x L := by
  by_cases hL : L ≤ 2
  · rw [glrIncVar_of_le_two x hL]
  · rw [glrIncVar_def, ite_eq_right hL]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)

/-- `glrIncVar x L` depends only on `x 0, ..., x (L - 1)`. -/
theorem glrIncVar_congr {x₁ x₂ : ℕ → ℝ} {L : ℕ} (h : ∀ t < L, x₁ t = x₂ t) :
    glrIncVar x₁ L = glrIncVar x₂ L := by
  simp only [glrIncVar]
  split_ifs
  · rfl
  · rw [glrIncMean_congr h]
    congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [glrIncrement_congr fun t ht ↦ h t (lt_of_lt_of_le ht (Finset.mem_Icc.mp hm).2)]

/-- Prefix measurability of `glrIncVar`. -/
theorem measurable_glrIncVar_of_lt {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} {L : ℕ} (hX : ∀ t < L, Measurable[𝒢] (X t)) :
    Measurable[𝒢] (fun ω ↦ glrIncVar (fun t ↦ X t ω) L) := by
  by_cases hL : L ≤ 2
  · have heq : (fun ω ↦ glrIncVar (fun t ↦ X t ω) L) = fun _ ↦ 0 :=
      funext fun _ ↦ glrIncVar_of_le_two _ hL
    rw [heq]; exact measurable_const
  · have heq : (fun ω ↦ glrIncVar (fun t ↦ X t ω) L) =
        fun ω ↦ (∑ m ∈ Finset.Icc 2 L,
          (glrIncrement (fun t ↦ X t ω) m - glrIncMean (fun t ↦ X t ω) L) ^ 2) *
          (((L - 2 : ℕ) : ℝ)⁻¹) := by
      ext ω; rw [glrIncVar_def, ite_eq_right hL, div_eq_mul_inv]
    rw [heq]
    have hmean := measurable_glrIncMean_of_lt hX
    refine (measurable_finset_sum_custom (Finset.Icc 2 L) _ fun m hm ↦ ?_).mul_const _
    have hinc := measurable_glrIncrement_of_lt
      (fun t ht ↦ hX t (lt_of_lt_of_le ht (Finset.mem_Icc.mp hm).2))
    exact (hinc.sub hmean).pow_const 2

/-- Ambient Borel measurability of `x ↦ glrIncVar x L` on `ℕ → ℝ`. -/
theorem measurable_glrIncVar (L : ℕ) : Measurable (fun x : ℕ → ℝ ↦ glrIncVar x L) :=
  measurable_glrIncVar_of_lt fun t _ ↦ measurable_pi_apply t

end GLRRewardAndVariance

/-! ### Per-Arm Sample Extraction and Windowed GLR-UCB Quantities -/

section PerArmStreamsAndUCB

/-- Total cumulative pulls $L_a(n)$ of arm `a : Fin K` over `[0, n)` (never reset across
windows). -/
def totalPullCount {K : ℕ} (act : ℕ → Fin K) (n : ℕ) (a : Fin K) : ℕ :=
  pullCount act 0 n a

lemma totalPullCount_def {K : ℕ} (act : ℕ → Fin K) (n : ℕ) (a : Fin K) :
    totalPullCount act n a = pullCount act 0 n a := rfl

@[simp]
lemma totalPullCount_zero {K : ℕ} (act : ℕ → Fin K) (a : Fin K) :
    totalPullCount act 0 a = 0 := pullCount_self act 0 a

@[simp]
lemma totalPullCount_succ {K : ℕ} (act : ℕ → Fin K) (n : ℕ) (a : Fin K) :
    totalPullCount act (n + 1) a = totalPullCount act n a + if act n = a then 1 else 0 :=
  pullCount_succ_of_le act (Nat.zero_le n) a

lemma totalPullCount_mono {K : ℕ} (act : ℕ → Fin K) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (a : Fin K) :
    totalPullCount act n₁ a ≤ totalPullCount act n₂ a := pullCount_mono act 0 h a

lemma totalPullCount_le {K : ℕ} (act : ℕ → Fin K) (n : ℕ) (a : Fin K) :
    totalPullCount act n a ≤ n := by
  simpa [totalPullCount] using pullCount_le_sub act 0 n a

lemma totalPullCount_congr {K : ℕ} {act₁ act₂ : ℕ → Fin K} {n : ℕ}
    (h : ∀ t < n, act₁ t = act₂ t) (a : Fin K) :
    totalPullCount act₁ n a = totalPullCount act₂ n a := by
  simp only [totalPullCount, pullCount_def]
  congr 1; refine Finset.filter_congr fun t ht ↦ ?_
  rw [h t (Finset.mem_Ico.mp ht).2]

/-- Chronological list of scalar observations collected from arm `a : Fin K` during `[0, n)`. -/
def armSamples {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (n : ℕ) (a : Fin K) : List ℝ :=
  (List.range n).filterMap (fun t ↦ if act t = a then some (y t) else none)

lemma armSamples_def {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (n : ℕ) (a : Fin K) :
    armSamples act y n a =
      (List.range n).filterMap (fun t ↦ if act t = a then some (y t) else none) := rfl

@[simp]
lemma armSamples_zero {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (a : Fin K) :
    armSamples act y 0 a = [] := rfl

@[simp]
lemma armSamples_succ {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (n : ℕ) (a : Fin K) :
    armSamples act y (n + 1) a = armSamples act y n a ++ if act n = a then [y n] else [] := by
  simp only [armSamples, List.range_succ, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil]
  split_ifs <;> simp

/-- The length of `armSamples act y n a` equals `totalPullCount act n a`. -/
theorem length_armSamples {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (n : ℕ) (a : Fin K) :
    (armSamples act y n a).length = totalPullCount act n a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [armSamples_succ, List.length_append, ih, totalPullCount_succ]
    split_ifs <;> simp

/-- For `n₁ ≤ n₂`, `armSamples act y n₁ a` is a prefix of `armSamples act y n₂ a`. -/
theorem armSamples_isPrefix {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) (a : Fin K) :
    armSamples act y n₁ a <+: armSamples act y n₂ a := by
  induction n₂, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ k hk ih => rw [armSamples_succ]; exact ih.trans (List.prefix_append _ _)

lemma armSamples_congr {K : ℕ} {act₁ act₂ : ℕ → Fin K} {y₁ y₂ : ℕ → ℝ} {n : ℕ}
    (h : ∀ t < n, act₁ t = act₂ t ∧ y₁ t = y₂ t) (a : Fin K) :
    armSamples act₁ y₁ n a = armSamples act₂ y₂ n a := by
  simp only [armSamples]
  refine List.filterMap_congr fun t ht ↦ ?_
  obtain ⟨hact, hy⟩ := h t (List.mem_range.mp ht)
  rw [hact, hy]

lemma armSamples_eq_of_forall_ne {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) {n₁ n₂ : ℕ}
    (hn : n₁ ≤ n₂) (a : Fin K) (hne : ∀ t ∈ Finset.Ico n₁ n₂, act t ≠ a) :
    armSamples act y n₂ a = armSamples act y n₁ a := by
  induction n₂, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [armSamples_succ, ite_eq_right (hne k (Finset.mem_Ico.mpr ⟨hk, Nat.lt_succ_self k⟩)),
      List.append_nil]
    exact ih fun t ht ↦ hne t (Finset.Ico_subset_Ico_right (Nat.le_succ k) ht)

/-- Zero-indexed observation stream `m ↦ (armSamples act y n a).getD m 0` for arm `a` up to
horizon `n`. -/
def armStream {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (n : ℕ) (a : Fin K) (m : ℕ) : ℝ :=
  (armSamples act y n a).getD m 0

lemma armStream_def {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (n : ℕ) (a : Fin K) (m : ℕ) :
    armStream act y n a m = (armSamples act y n a).getD m 0 := rfl

private lemma list_getD_append {α : Type*} (d : α) :
    ∀ (l₁ l₂ : List α) (m : ℕ), m < l₁.length → (l₁ ++ l₂).getD m d = l₁.getD m d
  | [], _, _, hm => absurd hm (by simp)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, l₂, m + 1, hm => list_getD_append d xs l₂ m (Nat.lt_of_succ_lt_succ hm)

/-- Prefix stability of `armStream`: for `n₁ ≤ n₂` and `m < totalPullCount act n₁ a`,
`armStream act y n₂ a m = armStream act y n₁ a m`. -/
theorem armStream_eq_of_le {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) {n₁ n₂ m : ℕ}
    (hn : n₁ ≤ n₂) (a : Fin K) (hm : m < totalPullCount act n₁ a) :
    armStream act y n₂ a m = armStream act y n₁ a m := by
  obtain ⟨rest, hrest⟩ := armSamples_isPrefix act y hn a
  simp only [armStream, ← hrest]
  rw [← length_armSamples act y n₁ a] at hm
  exact list_getD_append 0 _ _ m hm

lemma armStream_congr {K : ℕ} {act₁ act₂ : ℕ → Fin K} {y₁ y₂ : ℕ → ℝ} {n : ℕ}
    (h : ∀ t < n, act₁ t = act₂ t ∧ y₁ t = y₂ t) (a : Fin K) (m : ℕ) :
    armStream act₁ y₁ n a m = armStream act₂ y₂ n a m := by
  simp only [armStream, armSamples_congr h a]

private lemma list_getD_of_lt {α : Type*} (d : α) :
    ∀ (l : List α) (m : ℕ) (hm : m < l.length), l.getD m d = l[m]
  | [], _, hm => absurd hm (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: xs, m + 1, hm => list_getD_of_lt d xs m (Nat.lt_of_succ_lt_succ hm)

private lemma list_getD_of_ge {α : Type*} :
    ∀ (l : List α) (d : α) {m : ℕ}, l.length ≤ m → l.getD m d = d
  | [], _, _, _ => rfl
  | _ :: _, d, 0, hm => absurd hm (by simp)
  | _ :: xs, d, m + 1, hm => list_getD_of_ge xs d (Nat.le_of_succ_le_succ hm)

private lemma list_getD_map {α β : Type*} (f : α → β) (d : β) :
    ∀ (l : List α) (m : ℕ) (hm : m < l.length), (l.map f).getD m d = f l[m]
  | [], _, hm => absurd hm (by simp)
  | _ :: _, 0, _ => rfl
  | _ :: xs, m + 1, hm => list_getD_map f d xs m (Nat.lt_of_succ_lt_succ hm)

/-- When all observations `y t` (`t < n`) lie in `[0, 1]`, every entry of `armStream act y n a`
lies in `[0, 1]`. -/
theorem armStream_mem_Icc {K : ℕ} (act : ℕ → Fin K) {y : ℕ → ℝ} {n : ℕ}
    (hy : ∀ t < n, y t ∈ Set.Icc 0 1) (a : Fin K) (m : ℕ) :
    armStream act y n a m ∈ Set.Icc 0 1 := by
  by_cases hm : m < (armSamples act y n a).length
  · have hmem : (armSamples act y n a)[m] ∈
        (List.range n).filterMap (fun t ↦ if act t = a then some (y t) else none) :=
      List.getElem_mem hm
    rw [armStream_def, list_getD_of_lt 0 (armSamples act y n a) m hm]
    rw [List.mem_filterMap] at hmem
    obtain ⟨t, ht_range, ht_eq⟩ := hmem
    split_ifs at ht_eq
    rw [← Option.some.inj ht_eq]
    exact hy t (List.mem_range.mp ht_range)
  · rw [armStream_def, list_getD_of_ge _ _ (not_lt.mp hm)]
    exact ⟨le_rfl, zero_le_one⟩

/-- Normalized GLR reward $R_{A_t} = G_{A_t}(L_{A_t}) / L_{A_t}$ computed at step `t` after
pulling arm `act t` and observing `y t`. -/
noncomputable def glrStepReward {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (t : ℕ) : ℝ :=
  normGLRReward (armStream act y (t + 1) (act t)) (totalPullCount act (t + 1) (act t))

lemma glrStepReward_def {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (t : ℕ) :
    glrStepReward act y t =
      normGLRReward (armStream act y (t + 1) (act t)) (totalPullCount act (t + 1) (act t)) :=
  rfl

lemma glrStepReward_congr {K : ℕ} {act₁ act₂ : ℕ → Fin K} {y₁ y₂ : ℕ → ℝ} {t : ℕ}
    (h : ∀ s ≤ t, act₁ s = act₂ s ∧ y₁ s = y₂ s) :
    glrStepReward act₁ y₁ t = glrStepReward act₂ y₂ t := by
  have hlt : ∀ s < t + 1, act₁ s = act₂ s ∧ y₁ s = y₂ s :=
    fun s hs ↦ h s (Nat.lt_succ_iff.mp hs)
  have hact_t : act₁ t = act₂ t := (h t le_rfl).1
  simp only [glrStepReward, hact_t]
  rw [totalPullCount_congr (fun s hs ↦ (hlt s hs).1) (act₂ t)]
  exact normGLRReward_congr fun m _ ↦ armStream_congr hlt (act₂ t) m

/-- Nonnegativity of `glrStepReward act y t` when `y s ∈ [0, 1]` for all `s ≤ t`. -/
theorem glrStepReward_nonneg {K : ℕ} (act : ℕ → Fin K) {y : ℕ → ℝ} {t : ℕ}
    (hy : ∀ s ≤ t, y s ∈ Set.Icc 0 1) :
    0 ≤ glrStepReward act y t :=
  normGLRReward_nonneg fun m _ ↦
    armStream_mem_Icc act (fun s hs ↦ hy s (Nat.lt_succ_iff.mp hs)) (act t) m

/-- Prefix stability of `glrStepReward`: for `t + 1 ≤ n`, `glrStepReward act y t` equals the
normalized GLR reward evaluated on the horizon-`n` arm stream `armStream act y n (act t)`. -/
theorem glrStepReward_eq_of_le {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) {t n : ℕ}
    (ht : t + 1 ≤ n) :
    glrStepReward act y t =
      normGLRReward (armStream act y n (act t)) (totalPullCount act (t + 1) (act t)) :=
  normGLRReward_congr fun _ hm ↦ (armStream_eq_of_le act y ht (act t) hm).symm

/-- Empirical mean $\widehat{\mu}_a$ of normalized GLR rewards for arm `a` over the window
`[m₀, n)` (defaulting to `0` when unpulled in `[m₀, n)`). -/
noncomputable def glrWindowMean {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (m₀ n : ℕ)
    (a : Fin K) : ℝ :=
  if pullCount act m₀ n a = 0 then 0
  else (∑ t ∈ Finset.Ico m₀ n, if act t = a then glrStepReward act y t else 0) /
    (pullCount act m₀ n a : ℝ)

lemma glrWindowMean_def {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (m₀ n : ℕ) (a : Fin K) :
    glrWindowMean act y m₀ n a =
      if pullCount act m₀ n a = 0 then 0
      else (∑ t ∈ Finset.Ico m₀ n, if act t = a then glrStepReward act y t else 0) /
        (pullCount act m₀ n a : ℝ) :=
  rfl

/-- Bridge connecting `glrWindowMean` to `empMean` with per-step reward `glrStepReward`. -/
lemma glrWindowMean_eq_empMean {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (m₀ n : ℕ) (a : Fin K) :
    glrWindowMean act y m₀ n a = empMean act (fun _ t ↦ glrStepReward act y t) m₀ n a := rfl

@[simp]
lemma glrWindowMean_of_pullCount_eq_zero {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (m₀ n : ℕ)
    (a : Fin K) (h : pullCount act m₀ n a = 0) :
    glrWindowMean act y m₀ n a = 0 :=
  ite_eq_left h

lemma glrWindowMean_congr {K : ℕ} {act₁ act₂ : ℕ → Fin K} {y₁ y₂ : ℕ → ℝ} {m₀ n : ℕ}
    (h : ∀ t < n, act₁ t = act₂ t ∧ y₁ t = y₂ t) (a : Fin K) :
    glrWindowMean act₁ y₁ m₀ n a = glrWindowMean act₂ y₂ m₀ n a := by
  have hcnt : pullCount act₁ m₀ n a = pullCount act₂ m₀ n a := by
    simp only [pullCount_def]
    congr 1; refine Finset.filter_congr fun t ht ↦ ?_
    rw [(h t (Finset.mem_Ico.mp ht).2).1]
  simp only [glrWindowMean, hcnt]
  split_ifs
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htn : t < n := (Finset.mem_Ico.mp ht).2
    rw [(h t htn).1, glrStepReward_congr fun s hs ↦ h s (lt_of_le_of_lt hs htn)]

/-- Windowed GLR increment empirical variance $\widehat{\sigma}^2_a$ for arm `a` at step `n`
with window start `m₀`: `0` if arm `a` has not been pulled in `[m₀, n)`, and
`glrIncVar (armStream act y n a) (totalPullCount act n a)` otherwise. -/
noncomputable def glrWindowVar {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (m₀ n : ℕ)
    (a : Fin K) : ℝ :=
  if pullCount act m₀ n a = 0 then 0
  else glrIncVar (armStream act y n a) (totalPullCount act n a)

lemma glrWindowVar_def {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (m₀ n : ℕ) (a : Fin K) :
    glrWindowVar act y m₀ n a =
      if pullCount act m₀ n a = 0 then 0
      else glrIncVar (armStream act y n a) (totalPullCount act n a) :=
  rfl

@[simp]
lemma glrWindowVar_of_pullCount_eq_zero {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (m₀ n : ℕ)
    (a : Fin K) (h : pullCount act m₀ n a = 0) :
    glrWindowVar act y m₀ n a = 0 :=
  ite_eq_left h

/-- Nonnegativity of `glrWindowVar`. -/
theorem glrWindowVar_nonneg {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) (m₀ n : ℕ) (a : Fin K) :
    0 ≤ glrWindowVar act y m₀ n a := by
  by_cases h : pullCount act m₀ n a = 0
  · rw [glrWindowVar_of_pullCount_eq_zero act y m₀ n a h]
  · rw [glrWindowVar_def, ite_eq_right h]
    exact glrIncVar_nonneg _ _

lemma glrWindowVar_congr {K : ℕ} {act₁ act₂ : ℕ → Fin K} {y₁ y₂ : ℕ → ℝ} {m₀ n : ℕ}
    (h : ∀ t < n, act₁ t = act₂ t ∧ y₁ t = y₂ t) (a : Fin K) :
    glrWindowVar act₁ y₁ m₀ n a = glrWindowVar act₂ y₂ m₀ n a := by
  have hcnt : pullCount act₁ m₀ n a = pullCount act₂ m₀ n a := by
    simp only [pullCount_def]
    congr 1; refine Finset.filter_congr fun t ht ↦ ?_
    rw [(h t (Finset.mem_Ico.mp ht).2).1]
  simp only [glrWindowVar, hcnt]
  split_ifs
  · rfl
  · rw [totalPullCount_congr (fun t ht ↦ (h t ht).1) a]
    exact glrIncVar_congr fun m _ ↦ armStream_congr h a m

/-- Equivalence with the stateful update rule: when `m₀ ≤ n` and arm `a` is pulled at least once
in `[m₀, n)`, `glrWindowVar act y m₀ n a` equals the empirical GLR increment variance computed at
the most recent step `t ∈ [m₀, n)` where `act t = a`. -/
theorem glrWindowVar_eq_last_pull {K : ℕ} (act : ℕ → Fin K) (y : ℕ → ℝ) {m₀ n : ℕ}
    (_hm : m₀ ≤ n) (a : Fin K) (hpos : pullCount act m₀ n a ≠ 0) :
    ∃ t ∈ Finset.Ico m₀ n, act t = a ∧
      (∀ s ∈ Finset.Ico (t + 1) n, act s ≠ a) ∧
      glrWindowVar act y m₀ n a =
        glrIncVar (armStream act y (t + 1) a) (totalPullCount act (t + 1) a) := by
  let S := (Finset.Ico m₀ n).filter (fun s ↦ act s = a)
  have hS : S.Nonempty := Finset.card_ne_zero.mp hpos
  let t := S.max' hS
  obtain ⟨ht_ico, ht_act⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
  have hno : ∀ s ∈ Finset.Ico (t + 1) n, act s ≠ a := by
    intro s hs hact
    have hs_ico : s ∈ Finset.Ico m₀ n :=
      Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ht_ico).1.trans
        (Nat.le_of_succ_le (Finset.mem_Ico.mp hs).1), (Finset.mem_Ico.mp hs).2⟩
    exact not_le_of_gt (Finset.mem_Ico.mp hs).1
      (Finset.le_max' S s (Finset.mem_filter.mpr ⟨hs_ico, hact⟩))
  have htn : t + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_Ico.mp ht_ico).2
  have hsamp : armSamples act y n a = armSamples act y (t + 1) a :=
    armSamples_eq_of_forall_ne act y htn a hno
  have htot : totalPullCount act n a = totalPullCount act (t + 1) a := by
    rw [← length_armSamples act y n a, ← length_armSamples act y (t + 1) a, hsamp]
  have hstream : armStream act y n a = armStream act y (t + 1) a := by
    ext m; simp only [armStream, hsamp]
  refine ⟨t, ht_ico, ht_act, hno, ?_⟩
  rw [glrWindowVar_def, ite_eq_right hpos, htot, hstream]

/-- Variance-adaptive UCB index $\widehat{\mu}_a + \sqrt{(2\,\widehat{\sigma}_a^2 \log W)/N_a}$
in `WithTop ℝ`, taking the value `⊤` when `N_a = 0`. -/
noncomputable def paUcbGlrIndex (W N_a : ℕ) (mu_hat sigma_hat_sq : ℝ) : WithTop ℝ :=
  if N_a = 0 then ⊤
  else ↑(mu_hat + Real.sqrt (2 * sigma_hat_sq * Real.log (W : ℝ) / (N_a : ℝ)))

lemma paUcbGlrIndex_def (W N_a : ℕ) (mu_hat sigma_hat_sq : ℝ) :
    paUcbGlrIndex W N_a mu_hat sigma_hat_sq =
      if N_a = 0 then ⊤
      else ↑(mu_hat + Real.sqrt (2 * sigma_hat_sq * Real.log (W : ℝ) / (N_a : ℝ))) :=
  rfl

@[simp]
lemma paUcbGlrIndex_of_zero (W : ℕ) (mu_hat sigma_hat_sq : ℝ) :
    paUcbGlrIndex W 0 mu_hat sigma_hat_sq = ⊤ :=
  ite_eq_left rfl

lemma paUcbGlrIndex_of_eq_zero (W : ℕ) {N_a : ℕ} (h : N_a = 0) (mu_hat sigma_hat_sq : ℝ) :
    paUcbGlrIndex W N_a mu_hat sigma_hat_sq = ⊤ :=
  ite_eq_left h

lemma paUcbGlrIndex_of_ne_zero (W : ℕ) {N_a : ℕ} (h : N_a ≠ 0) (mu_hat sigma_hat_sq : ℝ) :
    paUcbGlrIndex W N_a mu_hat sigma_hat_sq =
      ↑(mu_hat + Real.sqrt (2 * sigma_hat_sq * Real.log (W : ℝ) / (N_a : ℝ))) :=
  ite_eq_right h

/-- Per-arm `PA-UCB-GLR` index at step `n` with window length `W`. -/
noncomputable def paUcbGlrArmIndex {K : ℕ} (W : ℕ) (act : ℕ → Fin K) (y : ℕ → ℝ) (n : ℕ)
    (a : Fin K) : WithTop ℝ :=
  let m₀ := (n / W) * W
  paUcbGlrIndex W (pullCount act m₀ n a) (glrWindowMean act y m₀ n a)
    (glrWindowVar act y m₀ n a)

lemma paUcbGlrArmIndex_def {K : ℕ} (W : ℕ) (act : ℕ → Fin K) (y : ℕ → ℝ) (n : ℕ) (a : Fin K) :
    paUcbGlrArmIndex W act y n a =
      let m₀ := (n / W) * W
      paUcbGlrIndex W (pullCount act m₀ n a) (glrWindowMean act y m₀ n a)
        (glrWindowVar act y m₀ n a) :=
  rfl

lemma paUcbGlrArmIndex_congr {K : ℕ} (W : ℕ) {act₁ act₂ : ℕ → Fin K} {y₁ y₂ : ℕ → ℝ} {n : ℕ}
    (h : ∀ t < n, act₁ t = act₂ t ∧ y₁ t = y₂ t) (a : Fin K) :
    paUcbGlrArmIndex W act₁ y₁ n a = paUcbGlrArmIndex W act₂ y₂ n a := by
  have hcnt : pullCount act₁ ((n / W) * W) n a = pullCount act₂ ((n / W) * W) n a := by
    simp only [pullCount_def]
    congr 1; refine Finset.filter_congr fun t ht ↦ ?_
    rw [(h t (Finset.mem_Ico.mp ht).2).1]
  dsimp only [paUcbGlrArmIndex]
  rw [hcnt, glrWindowMean_congr h a, glrWindowVar_congr h a]

/-- Deterministic `PA-UCB-GLR` arm selection rule at step `n` from past actions `act` and scalar
observations `y`. -/
noncomputable def paUcbGlrNextAction {K : ℕ} [NeZero K] (W : ℕ) (act : ℕ → Fin K) (y : ℕ → ℝ)
    (n : ℕ) : Fin K :=
  ucbArgmax (paUcbGlrArmIndex W act y n)

lemma paUcbGlrNextAction_def {K : ℕ} [NeZero K] (W : ℕ) (act : ℕ → Fin K) (y : ℕ → ℝ)
    (n : ℕ) :
    paUcbGlrNextAction W act y n = ucbArgmax (paUcbGlrArmIndex W act y n) := rfl

/-- `paUcbGlrNextAction W act y n` depends only on `act t` and `y t` for `t < n`. -/
theorem paUcbGlrNextAction_congr {K : ℕ} [NeZero K] (W : ℕ) {act₁ act₂ : ℕ → Fin K}
    {y₁ y₂ : ℕ → ℝ} {n : ℕ} (h : ∀ t < n, act₁ t = act₂ t ∧ y₁ t = y₂ t) :
    paUcbGlrNextAction W act₁ y₁ n = paUcbGlrNextAction W act₂ y₂ n := by
  simp only [paUcbGlrNextAction]
  congr 1 with a
  exact paUcbGlrArmIndex_congr W h a

private def padAct {K : ℕ} [NeZero K] (n : ℕ) (v : Fin n → Fin K) (t : ℕ) : Fin K :=
  if h : t < n then v ⟨t, h⟩ else 0

private def padRew (n : ℕ) (u : Fin n → ℝ) (t : ℕ) : ℝ :=
  if h : t < n then u ⟨t, h⟩ else 0

private lemma filterMap_if_some_eq {α β : Type*} (p : α → Bool) (g : α → β) (l : List α) :
    l.filterMap (fun t ↦ if p t then some (g t) else none) = (l.filter p).map g := by
  induction l with
  | nil => rfl
  | cons x xs ih => by_cases hx : p x = true <;> simp [hx, ih]

private lemma measurable_armStream_padRew {K n : ℕ} [NeZero K] (v : Fin n → Fin K) (k : ℕ)
    (hk : k ≤ n) (b : Fin K) (m : ℕ) :
    Measurable (fun u : Fin n → ℝ ↦ armStream (padAct n v) (padRew n u) k b m) := by
  let idx := (List.range k).filter (fun t ↦ decide (padAct n v t = b))
  have hsamp : ∀ u : Fin n → ℝ,
      armSamples (padAct n v) (padRew n u) k b = idx.map (padRew n u) := fun u ↦ by
    simpa [armSamples, idx] using
      filterMap_if_some_eq (fun t ↦ decide (padAct n v t = b)) (padRew n u) (List.range k)
  by_cases hm : m < idx.length
  · have ht_lt : idx[m] < n := by
      have hmem : idx[m] ∈ idx := List.getElem_mem hm
      exact lt_of_lt_of_le (List.mem_range.mp (List.mem_filter.mp hmem).1) hk
    have heq : (fun u : Fin n → ℝ ↦ armStream (padAct n v) (padRew n u) k b m) =
        fun u : Fin n → ℝ ↦ u ⟨idx[m], ht_lt⟩ := by
      ext u
      rw [armStream_def, hsamp u, list_getD_map (padRew n u) 0 idx m hm]
      simp only [padRew, dite_eq_left ht_lt]
    rw [heq]; exact measurable_pi_apply _
  · have heq : (fun u : Fin n → ℝ ↦ armStream (padAct n v) (padRew n u) k b m) = fun _ ↦ 0 := by
      ext u
      rw [armStream_def, hsamp u, list_getD_of_ge _ 0 (by simpa using not_lt.mp hm)]
    rw [heq]; exact measurable_const

private lemma measurable_glrWindowMean_padRew {K n : ℕ} [NeZero K] (v : Fin n → Fin K)
    (m₀ : ℕ) (a : Fin K) :
    Measurable (fun u : Fin n → ℝ ↦ glrWindowMean (padAct n v) (padRew n u) m₀ n a) := by
  by_cases hcnt : pullCount (padAct n v) m₀ n a = 0
  · have heq : (fun u : Fin n → ℝ ↦ glrWindowMean (padAct n v) (padRew n u) m₀ n a) =
        fun _ ↦ 0 :=
      funext fun u ↦ glrWindowMean_of_pullCount_eq_zero _ _ m₀ n a hcnt
    rw [heq]; exact measurable_const
  · have heq : (fun u : Fin n → ℝ ↦ glrWindowMean (padAct n v) (padRew n u) m₀ n a) =
        fun u ↦ (∑ t ∈ Finset.Ico m₀ n,
          if padAct n v t = a then glrStepReward (padAct n v) (padRew n u) t else 0) *
          ((pullCount (padAct n v) m₀ n a : ℝ)⁻¹) := by
      ext u; rw [glrWindowMean_def, ite_eq_right hcnt, div_eq_mul_inv]
    rw [heq]
    refine (measurable_finset_sum_custom (Finset.Ico m₀ n) _ fun t ht ↦ ?_).mul_const _
    by_cases hact : padAct n v t = a
    · simp only [hact, ↓reduceIte]
      have ht1 : t + 1 ≤ n := Nat.succ_le_of_lt (Finset.mem_Ico.mp ht).2
      exact measurable_normGLRReward_of_lt fun m _ ↦
        measurable_armStream_padRew v (t + 1) ht1 (padAct n v t) m
    · simp only [hact, ↓reduceIte]; exact measurable_const

private lemma measurable_glrWindowVar_padRew {K n : ℕ} [NeZero K] (v : Fin n → Fin K)
    (m₀ : ℕ) (a : Fin K) :
    Measurable (fun u : Fin n → ℝ ↦ glrWindowVar (padAct n v) (padRew n u) m₀ n a) := by
  by_cases hcnt : pullCount (padAct n v) m₀ n a = 0
  · have heq : (fun u : Fin n → ℝ ↦ glrWindowVar (padAct n v) (padRew n u) m₀ n a) =
        fun _ ↦ 0 :=
      funext fun u ↦ glrWindowVar_of_pullCount_eq_zero _ _ m₀ n a hcnt
    rw [heq]; exact measurable_const
  · have heq : (fun u : Fin n → ℝ ↦ glrWindowVar (padAct n v) (padRew n u) m₀ n a) =
        fun u ↦ glrIncVar (armStream (padAct n v) (padRew n u) n a)
          (totalPullCount (padAct n v) n a) := by
      ext u; rw [glrWindowVar_def, ite_eq_right hcnt]
    rw [heq]
    exact measurable_glrIncVar_of_lt fun m _ ↦ measurable_armStream_padRew v n le_rfl a m

private lemma measurableSet_const_iff {α : Type*} [MeasurableSpace α] (P : α → Prop)
    (c : Bool) (hc : ∀ x, P x ↔ c = true) : MeasurableSet {x | P x} := by
  have heq : {x | P x} = if c = true then Set.univ else ∅ := by
    ext x; simp only [Set.mem_ofPred_eq, hc x]; by_cases hct : c = true <;> simp [hct]
  rw [heq]; split_ifs <;> simp

private lemma measurableSet_paUcbGlrArmIndex_rel {K n : ℕ} [NeZero K] (W : ℕ) (v : Fin n → Fin K)
    (b a : Fin K) (R_wt : WithTop ℝ → WithTop ℝ → Prop) (R_real : ℝ → ℝ → Prop)
    (h_coe : ∀ x y : ℝ, R_wt ↑x ↑y ↔ R_real x y)
    (h_tt : ∃ c : Bool, R_wt ⊤ ⊤ ↔ c = true)
    (h_tc : ∃ c : Bool, ∀ y : ℝ, R_wt ⊤ ↑y ↔ c = true)
    (h_ct : ∃ c : Bool, ∀ x : ℝ, R_wt ↑x ⊤ ↔ c = true)
    (h_meas : ∀ f g : (Fin n → ℝ) → ℝ, Measurable f → Measurable g →
      MeasurableSet {u | R_real (f u) (g u)}) :
    MeasurableSet {u : Fin n → ℝ |
      R_wt (paUcbGlrArmIndex W (padAct n v) (padRew n u) n b)
        (paUcbGlrArmIndex W (padAct n v) (padRew n u) n a)} := by
  let m₀ := (n / W) * W
  have hidx : ∀ (u : Fin n → ℝ) (c : Fin K),
      paUcbGlrArmIndex W (padAct n v) (padRew n u) n c =
        paUcbGlrIndex W (pullCount (padAct n v) m₀ n c)
          (glrWindowMean (padAct n v) (padRew n u) m₀ n c)
          (glrWindowVar (padAct n v) (padRew n u) m₀ n c) := fun _ _ ↦ rfl
  by_cases hb : pullCount (padAct n v) m₀ n b = 0 <;>
    by_cases ha : pullCount (padAct n v) m₀ n a = 0
  · obtain ⟨c, hc⟩ := h_tt
    refine measurableSet_const_iff _ c fun u ↦ ?_
    rw [hidx u b, hidx u a, paUcbGlrIndex_of_eq_zero W hb, paUcbGlrIndex_of_eq_zero W ha]
    exact hc
  · obtain ⟨c, hc⟩ := h_tc
    refine measurableSet_const_iff _ c fun u ↦ ?_
    rw [hidx u b, hidx u a, paUcbGlrIndex_of_eq_zero W hb, paUcbGlrIndex_of_ne_zero W ha]
    exact hc _
  · obtain ⟨c, hc⟩ := h_ct
    refine measurableSet_const_iff _ c fun u ↦ ?_
    rw [hidx u b, hidx u a, paUcbGlrIndex_of_ne_zero W hb, paUcbGlrIndex_of_eq_zero W ha]
    exact hc _
  · let armVal : Fin K → (Fin n → ℝ) → ℝ := fun c u ↦
      glrWindowMean (padAct n v) (padRew n u) m₀ n c +
        Real.sqrt (2 * glrWindowVar (padAct n v) (padRew n u) m₀ n c * Real.log (W : ℝ) /
          (pullCount (padAct n v) m₀ n c : ℝ))
    have harm_meas : ∀ c : Fin K, Measurable (armVal c) := fun c ↦ by
      have hm := measurable_glrWindowMean_padRew v m₀ c
      have hv := measurable_glrWindowVar_padRew v m₀ c
      dsimp only [armVal]; fun_prop
    have heq : {u : Fin n → ℝ |
        R_wt (paUcbGlrArmIndex W (padAct n v) (padRew n u) n b)
          (paUcbGlrArmIndex W (padAct n v) (padRew n u) n a)} =
        {u | R_real (armVal b u) (armVal a u)} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      rw [hidx u b, hidx u a, paUcbGlrIndex_of_ne_zero W hb, paUcbGlrIndex_of_ne_zero W ha]
      exact h_coe _ _
    rw [heq]
    exact h_meas _ _ (harm_meas b) (harm_meas a)

private lemma measurable_fin_history_comp {Ω β : Type*} [MeasurableSpace β]
    {𝒢 : MeasurableSpace Ω} {K n : ℕ} {act : ℕ → Ω → Fin K} {y : ℕ → Ω → ℝ}
    (hact : ∀ t < n, Measurable[𝒢] (act t)) (hy : ∀ t < n, Measurable[𝒢] (y t))
    (G : (Fin n → Fin K) → (Fin n → ℝ) → β) (hG : ∀ v, Measurable (G v)) :
    Measurable[𝒢] (fun ω ↦ G (fun i : Fin n ↦ act i.1 ω) (fun i : Fin n ↦ y i.1 ω)) := by
  let V : Ω → (Fin n → Fin K) := fun ω i ↦ act i.1 ω
  let U : Ω → (Fin n → ℝ) := fun ω i ↦ y i.1 ω
  have hU_meas : Measurable[𝒢] U :=
    @Measurable.of_eval Ω (Fin n) (fun _ ↦ ℝ) 𝒢 _ U fun i ↦ hy i.1 i.2
  intro s hs
  have hpre : (fun ω ↦ G (V ω) (U ω)) ⁻¹' s =
      ⋃ v : Fin n → Fin K, (⋂ i : Fin n, act i.1 ⁻¹' {v i}) ∩ (U ⁻¹' (G v ⁻¹' s)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_singleton_iff]
    exact ⟨fun h ↦ ⟨V ω, fun _ ↦ rfl, h⟩, fun ⟨v, hv, h⟩ ↦ by
      have hv_eq : V ω = v := funext hv
      rwa [hv_eq]⟩
  rw [hpre]
  exact MeasurableSet.iUnion fun v ↦
    MeasurableSet.inter
      (MeasurableSet.iInter fun i ↦ (hact i.1 i.2) (measurableSet_singleton _))
      (hU_meas (hG v hs))

/-- Measurability of `paUcbGlrNextAction` with respect to any $\sigma$-algebra `𝒢` making all
strictly prior actions `act t` and rewards `y t` (`t < n`) measurable. -/
theorem measurable_paUcbGlrNextAction {K : ℕ} [NeZero K] {Ω : Type*} {𝒢 : MeasurableSpace Ω}
    (W n : ℕ) {act : ℕ → Ω → Fin K} {y : ℕ → Ω → ℝ}
    (hact : ∀ t < n, Measurable[𝒢] (act t)) (hy : ∀ t < n, Measurable[𝒢] (y t)) :
    Measurable[𝒢] (fun ω ↦ paUcbGlrNextAction W (fun t ↦ act t ω) (fun t ↦ y t ω) n) := by
  let F : (Fin n → Fin K) → (Fin n → ℝ) → Fin K :=
    fun v u ↦ paUcbGlrNextAction W (padAct n v) (padRew n u) n
  have hcomp : (fun ω ↦ paUcbGlrNextAction W (fun t ↦ act t ω) (fun t ↦ y t ω) n) =
      fun ω ↦ F (fun i : Fin n ↦ act i.1 ω) (fun i : Fin n ↦ y i.1 ω) := by
    refine funext fun ω ↦ paUcbGlrNextAction_congr W fun t ht ↦ ?_
    simp [padAct, padRew, dite_eq_left ht]
  rw [hcomp]
  refine measurable_fin_history_comp (K := K) hact hy F fun v s hs ↦ ?_
  have hpre : F v ⁻¹' s = ⋃ a ∈ s, F v ⁻¹' {a} := by ext u; simp
  rw [hpre]
  refine MeasurableSet.biUnion (Set.to_countable s) fun a _ ↦ ?_
  have hset : F v ⁻¹' {a} =
      (⋂ b : Fin K, {u | paUcbGlrArmIndex W (padAct n v) (padRew n u) n b ≤
        paUcbGlrArmIndex W (padAct n v) (padRew n u) n a}) ∩
        (⋂ b : Fin K, ⋂ (_ : b < a), {u | paUcbGlrArmIndex W (padAct n v) (padRew n u) n b <
          paUcbGlrArmIndex W (padAct n v) (padRew n u) n a}) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_singleton_iff, F, paUcbGlrNextAction_def,
      ucbArgmax_eq_iff, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  refine MeasurableSet.inter (MeasurableSet.iInter fun b ↦ ?_)
    (MeasurableSet.iInter fun b ↦ MeasurableSet.iInter fun _ ↦ ?_)
  · exact measurableSet_paUcbGlrArmIndex_rel W v b a (· ≤ ·) (· ≤ ·)
      (fun _ _ ↦ WithTop.coe_le_coe) ⟨true, by simp⟩ ⟨false, fun _ ↦ by simp⟩
      ⟨true, fun _ ↦ by simp⟩ (fun _ _ hf hg ↦ measurableSet_le hf hg)
  · exact measurableSet_paUcbGlrArmIndex_rel W v b a (· < ·) (· < ·)
      (fun _ _ ↦ WithTop.coe_lt_coe) ⟨false, by simp⟩ ⟨false, fun _ ↦ by simp⟩
      ⟨true, fun _ ↦ by simp [WithTop.coe_lt_top]⟩ (fun _ _ hf hg ↦ measurableSet_lt hf hg)

end PerArmStreamsAndUCB

/-! ### Online PA-UCB-GLR Control Policy and Stopping Time -/

section OnlinePAUCBGLR

/-- Online `PA-UCB-GLR` arm-selection trajectory `A_n(ω)` with window length `W` and scalar
observation map `f : α → ℝ`. -/
noncomputable def paUcbGlrAction {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ)
    (n : ℕ) (ω : SampleSpace α K) : Fin K :=
  paUcbGlrNextAction W
    (fun t ↦ if t < n then paUcbGlrAction K W f t ω else 0)
    (fun t ↦ if t < n then f (ω (t, paUcbGlrAction K W f t ω)) else 0)
    n
termination_by n

/-- Unfolding equation for `paUcbGlrAction` in terms of its own past trajectory. -/
theorem paUcbGlrAction_eq {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ)
    (n : ℕ) (ω : SampleSpace α K) :
    paUcbGlrAction K W f n ω =
      paUcbGlrNextAction W
        (fun t ↦ paUcbGlrAction K W f t ω)
        (fun t ↦ f (ω (t, paUcbGlrAction K W f t ω)))
        n := by
  rw [paUcbGlrAction]
  exact paUcbGlrNextAction_congr W fun t ht ↦ ⟨ite_eq_left ht, ite_eq_left ht⟩

@[simp]
lemma paUcbGlrAction_zero {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ) (ω : SampleSpace α K) :
    paUcbGlrAction K W f 0 ω = 0 := by
  rw [paUcbGlrAction_eq, paUcbGlrNextAction_def]
  have htop : paUcbGlrArmIndex W (fun t ↦ paUcbGlrAction K W f t ω)
      (fun t ↦ f (ω (t, paUcbGlrAction K W f t ω))) 0 = fun _ ↦ ⊤ := by
    ext a; simp [paUcbGlrArmIndex]
  rw [htop, ucbArgmax_const]

/-- Deterministic initial exploration: during the first `min K W` steps (`n < K` and `n < W`),
`paUcbGlrAction` explores arms `0, 1, ..., n` in index order. -/
theorem paUcbGlrAction_of_lt_min {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ)
    {n : ℕ} (hnK : n < K) (hnW : n < W) (ω : SampleSpace α K) :
    paUcbGlrAction K W f n ω = ⟨n, hnK⟩ := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    let act := fun t ↦ paUcbGlrAction K W f t ω
    let y := fun t ↦ f (ω (t, act t))
    have hm₀ : (n / W) * W = 0 := by rw [Nat.div_eq_of_lt hnW, zero_mul]
    rw [paUcbGlrAction_eq, paUcbGlrNextAction_def, ucbArgmax_eq_iff]
    have hzero_n : pullCount act 0 n ⟨n, hnK⟩ = 0 := by
      rw [pullCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht hact
      have htn : t < n := (Finset.mem_Ico.mp ht).2
      have heq_t : act t = ⟨t, lt_trans htn hnK⟩ := ih t htn (lt_trans htn hnK) (lt_trans htn hnW)
      exact htn.ne (congrArg Fin.val (heq_t.symm.trans hact))
    have htop_n : paUcbGlrArmIndex W act y n ⟨n, hnK⟩ = ⊤ := by
      simp [paUcbGlrArmIndex, hm₀, hzero_n]
    refine ⟨fun b ↦ htop_n ▸ le_top, fun b hb ↦ ?_⟩
    have hbn : b.1 < n := hb
    have hpull_b : pullCount act 0 n b ≠ 0 := by
      rw [pullCount_def, Finset.card_ne_zero]
      refine ⟨b.1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, hbn⟩, ?_⟩⟩
      exact (ih b.1 hbn b.2 (lt_trans hbn hnW)).trans (Fin.ext rfl)
    rw [paUcbGlrArmIndex_def]
    dsimp only
    rw [hm₀, paUcbGlrIndex_of_ne_zero W hpull_b, htop_n]
    exact WithTop.coe_lt_top _

/-- Filtration causality of `paUcbGlrAction`: for every `n`, `paUcbGlrAction K W f n` is
measurable with respect to `obsFiltrationAux (paUcbGlrAction K W f) n`. -/
theorem measurable_paUcbGlrAction {α : Type*} [MeasurableSpace α] (K W : ℕ) [NeZero K]
    {f : α → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable[obsFiltrationAux (paUcbGlrAction K W f) n] (paUcbGlrAction K W f n) := by
  let act := paUcbGlrAction K W f
  let ℱ := obsFiltrationAux act
  induction n using Nat.strongRecOn with
  | ind n ih =>
    change Measurable[ℱ n] (act n)
    have heq : act n =
        fun ω ↦ paUcbGlrNextAction W (fun t ↦ act t ω) (fun t ↦ f (ω (t, act t ω))) n :=
      funext (paUcbGlrAction_eq K W f n)
    rw [heq]
    refine measurable_paUcbGlrNextAction W n
      (fun t ht ↦ (ih t ht).mono (obsFiltrationAux_mono act ht.le) le_rfl)
      (fun t ht ↦ ?_)
    have hobs_t : Measurable[ℱ (t + 1)] (fun ω : SampleSpace α K ↦ ω (t, act t ω)) :=
      Measurable.of_comap_le le_sup_right
    exact (hf.comp hobs_t).mono (obsFiltrationAux_mono act ht) le_rfl

/-- Causal `ControlPolicy` packaged from `paUcbGlrAction K W f` for a measurable observation map
`f : α → ℝ`. -/
noncomputable def paUcbGlrPolicy {α : Type*} [MeasurableSpace α] (K W : ℕ) [NeZero K]
    (f : α → ℝ) (hf : Measurable f) : ControlPolicy α K where
  action := paUcbGlrAction K W f
  adapted := measurable_paUcbGlrAction K W hf

lemma paUcbGlrPolicy_action {α : Type*} [MeasurableSpace α] (K W : ℕ) [NeZero K]
    (f : α → ℝ) (hf : Measurable f) (n : ℕ) :
    (paUcbGlrPolicy K W f hf).action n = paUcbGlrAction K W f n := rfl

/-- Per-action GLR detection statistic $\max_{a \in [K]} G_a(L_a(n))$ after `n` steps of
`paUcbGlrAction K W f`. -/
noncomputable def paUcbGlrStat {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ)
    (n : ℕ) (ω : SampleSpace α K) : ℝ :=
  let act := fun t ↦ paUcbGlrAction K W f t ω
  let y := fun t ↦ f (ω (t, act t))
  Finset.univ.sup' Finset.univ_nonempty fun a : Fin K ↦
    bernoulliGLR (armStream act y n a) (totalPullCount act n a)

lemma paUcbGlrStat_def {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ)
    (n : ℕ) (ω : SampleSpace α K) :
    paUcbGlrStat K W f n ω =
      let act := fun t ↦ paUcbGlrAction K W f t ω
      let y := fun t ↦ f (ω (t, act t))
      Finset.univ.sup' Finset.univ_nonempty fun a : Fin K ↦
        bernoulliGLR (armStream act y n a) (totalPullCount act n a) :=
  rfl

@[simp]
lemma paUcbGlrStat_zero {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ) (ω : SampleSpace α K) :
    paUcbGlrStat K W f 0 ω = 0 := by simp [paUcbGlrStat]

@[simp]
lemma paUcbGlrStat_one {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ) (ω : SampleSpace α K) :
    paUcbGlrStat K W f 1 ω = 0 := by
  let act := fun t ↦ paUcbGlrAction K W f t ω
  let y := fun t ↦ f (ω (t, act t))
  have hzero : ∀ a ∈ (Finset.univ : Finset (Fin K)),
      bernoulliGLR (armStream act y 1 a) (totalPullCount act 1 a) = 0 := fun a _ ↦
    bernoulliGLR_of_le_one _ (totalPullCount_le act 1 a)
  obtain ⟨a₀, _⟩ := Finset.univ_nonempty (α := Fin K)
  dsimp only [paUcbGlrStat]
  exact le_antisymm (Finset.sup'_le _ _ fun a ha ↦ le_of_eq (hzero a ha))
    (le_of_eq_of_le (hzero a₀ (Finset.mem_univ a₀)).symm
      (Finset.le_sup' (fun a : Fin K ↦
        bernoulliGLR (armStream act y 1 a) (totalPullCount act 1 a)) (Finset.mem_univ a₀)))

/-- Nonnegativity of `paUcbGlrStat K W f n ω` whenever `f (ω (t, a)) ∈ [0, 1]` for all `t < n`
and `a`. -/
theorem paUcbGlrStat_nonneg {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ) {n : ℕ}
    {ω : SampleSpace α K} (hf : ∀ t < n, ∀ a : Fin K, f (ω (t, a)) ∈ Set.Icc 0 1) :
    0 ≤ paUcbGlrStat K W f n ω := by
  let act := fun t ↦ paUcbGlrAction K W f t ω
  let y := fun t ↦ f (ω (t, act t))
  have hy : ∀ t < n, y t ∈ Set.Icc 0 1 := fun t ht ↦ hf t ht (act t)
  obtain ⟨a₀, _⟩ := Finset.univ_nonempty (α := Fin K)
  have h0 : 0 ≤ bernoulliGLR (armStream act y n a₀) (totalPullCount act n a₀) :=
    bernoulliGLR_nonneg fun m _ ↦ armStream_mem_Icc act hy a₀ m
  exact h0.trans (Finset.le_sup' (fun a : Fin K ↦
    bernoulliGLR (armStream act y n a) (totalPullCount act n a)) (Finset.mem_univ a₀))

private lemma measurable_arm_glr_at_n {α : Type*} [MeasurableSpace α] (K W : ℕ) [NeZero K]
    {f : α → ℝ} (hf : Measurable f) (n : ℕ) (a : Fin K) :
    Measurable[(paUcbGlrPolicy K W f hf).filtration n] (fun ω : SampleSpace α K ↦
      bernoulliGLR (armStream (fun t ↦ paUcbGlrAction K W f t ω)
        (fun t ↦ f (ω (t, paUcbGlrAction K W f t ω))) n a)
        (totalPullCount (fun t ↦ paUcbGlrAction K W f t ω) n a)) := by
  let ℱ := (paUcbGlrPolicy K W f hf).filtration
  let act := paUcbGlrAction K W f
  let y : ℕ → SampleSpace α K → ℝ := fun t ω ↦ f (ω (t, act t ω))
  let G : (Fin n → Fin K) → (Fin n → ℝ) → ℝ := fun v u ↦
    bernoulliGLR (armStream (padAct n v) (padRew n u) n a) (totalPullCount (padAct n v) n a)
  have hcomp : (fun ω : SampleSpace α K ↦
      bernoulliGLR (armStream (fun t ↦ act t ω) (fun t ↦ y t ω) n a)
        (totalPullCount (fun t ↦ act t ω) n a)) =
      fun ω ↦ G (fun i : Fin n ↦ act i.1 ω) (fun i : Fin n ↦ y i.1 ω) := by
    ext ω
    have hcongr : ∀ t < n,
        act t ω = padAct n (fun i : Fin n ↦ act i.1 ω) t ∧
          y t ω = padRew n (fun i : Fin n ↦ y i.1 ω) t :=
      fun t ht ↦ ⟨by simp [padAct, dite_eq_left ht], by simp [padRew, dite_eq_left ht]⟩
    dsimp only [G]
    rw [totalPullCount_congr (fun t ht ↦ (hcongr t ht).1) a]
    exact bernoulliGLR_congr fun m _ ↦ armStream_congr hcongr a m
  have hact_meas : ∀ t < n, Measurable[ℱ n] (act t) := fun t ht ↦
    (measurable_paUcbGlrAction K W hf t).mono (ℱ.mono ht.le) le_rfl
  have hy_meas : ∀ t < n, Measurable[ℱ n] (y t) := fun t ht ↦ by
    have hobs : Measurable[obsFiltrationAux act (t + 1)]
        (fun ω : SampleSpace α K ↦ ω (t, act t ω)) :=
      Measurable.of_comap_le le_sup_right
    exact (hf.comp hobs).mono (obsFiltrationAux_mono act ht) le_rfl
  rw [hcomp]
  exact measurable_fin_history_comp hact_meas hy_meas G fun v ↦
    measurable_bernoulliGLR_of_lt fun m _ ↦ measurable_armStream_padRew v n le_rfl a m

/-- Filtration measurability of `paUcbGlrStat K W f n` with respect to
`(paUcbGlrPolicy K W f hf).filtration n`. -/
theorem measurable_paUcbGlrStat {α : Type*} [MeasurableSpace α] (K W : ℕ) [NeZero K]
    {f : α → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable[(paUcbGlrPolicy K W f hf).filtration n] (paUcbGlrStat K W f n) :=
  measurable_finset_sup'_custom Finset.univ Finset.univ_nonempty _ fun a _ ↦
    measurable_arm_glr_at_n K W hf n a

/-- Adaptedness of `paUcbGlrStat K W f` to `(paUcbGlrPolicy K W f hf).filtration`. -/
theorem adapted_paUcbGlrStat {α : Type*} [MeasurableSpace α] (K W : ℕ) [NeZero K]
    {f : α → ℝ} (hf : Measurable f) :
    Adapted (paUcbGlrPolicy K W f hf).filtration (paUcbGlrStat K W f) :=
  measurable_paUcbGlrStat K W hf

/-- Stopping time $\tau_b = \inf \{ n \ge 1 : \max_{a \in [K]} G_a(L_a(n)) \ge b \}$ of the
`PA-UCB-GLR` procedure with threshold `b : ℝ`. -/
noncomputable def paUcbGlrStoppingTime {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ)
    (b : ℝ) : SampleSpace α K → WithTop ℕ :=
  MeasureTheory.hittingAfter (paUcbGlrStat K W f) (Set.Ici b) 1

lemma paUcbGlrStoppingTime_def {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ) (b : ℝ) :
    paUcbGlrStoppingTime K W f b =
      MeasureTheory.hittingAfter (paUcbGlrStat K W f) (Set.Ici b) 1 := rfl

/-- `paUcbGlrStoppingTime` is always at least `1`. -/
theorem le_paUcbGlrStoppingTime {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ) (b : ℝ)
    (ω : SampleSpace α K) :
    (1 : WithTop ℕ) ≤ paUcbGlrStoppingTime K W f b ω :=
  MeasureTheory.le_hittingAfter ω

/-- Characterization of `paUcbGlrStoppingTime K W f b ω ≤ n` via threshold crossing in `1 .. n`. -/
theorem paUcbGlrStoppingTime_le_iff {α : Type*} (K W : ℕ) [NeZero K] (f : α → ℝ) (b : ℝ)
    (ω : SampleSpace α K) (n : ℕ) :
    paUcbGlrStoppingTime K W f b ω ≤ (n : WithTop ℕ) ↔
      ∃ j ∈ Set.Icc 1 n, b ≤ paUcbGlrStat K W f j ω :=
  MeasureTheory.hittingAfter_le_iff

/-- For positive threshold `0 < b`, `paUcbGlrStoppingTime K W f b` coincides with the hitting time
starting from `0` since `paUcbGlrStat K W f 0 ω = 0 < b`. -/
theorem paUcbGlrStoppingTime_eq_hittingAfter_zero_of_pos {α : Type*} (K W : ℕ) [NeZero K]
    (f : α → ℝ) {b : ℝ} (hb : 0 < b) :
    paUcbGlrStoppingTime K W f b =
      MeasureTheory.hittingAfter (paUcbGlrStat K W f) (Set.Ici b) 0 := by
  ext ω
  simp only [paUcbGlrStoppingTime_def, MeasureTheory.hittingAfter_def]
  have heq : {i : ℕ | 1 ≤ i ∧ paUcbGlrStat K W f i ω ∈ Set.Ici b} =
      {i : ℕ | 0 ≤ i ∧ paUcbGlrStat K W f i ω ∈ Set.Ici b} := by
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_Ici, Nat.zero_le, true_and, and_iff_right_iff_imp]
    intro hi
    by_contra hi0
    have h0 : i = 0 := by omega
    subst h0
    rw [paUcbGlrStat_zero] at hi
    linarith
  have hex : (∃ j, 1 ≤ j ∧ paUcbGlrStat K W f j ω ∈ Set.Ici b) ↔
      (∃ j, 0 ≤ j ∧ paUcbGlrStat K W f j ω ∈ Set.Ici b) := by
    constructor
    · rintro ⟨j, _, hj⟩; exact ⟨j, Nat.zero_le j, hj⟩
    · rintro ⟨j, hj0, hj⟩
      have hj1 : j ∈ {i : ℕ | 1 ≤ i ∧ paUcbGlrStat K W f i ω ∈ Set.Ici b} := by
        rw [heq]; exact ⟨hj0, hj⟩
      exact ⟨j, hj1⟩
  by_cases h1 : ∃ j, 1 ≤ j ∧ paUcbGlrStat K W f j ω ∈ Set.Ici b
  · have h0 : ∃ j, 0 ≤ j ∧ paUcbGlrStat K W f j ω ∈ Set.Ici b := hex.mp h1
    rw [ite_eq_left h1, ite_eq_left h0, heq]
  · have h0 : ¬ ∃ j, 0 ≤ j ∧ paUcbGlrStat K W f j ω ∈ Set.Ici b := fun h ↦ h1 (hex.mpr h)
    rw [ite_eq_right h1, ite_eq_right h0]

/-- `paUcbGlrStoppingTime K W f b` is a stopping time with respect to the observation filtration
`(paUcbGlrPolicy K W f hf).filtration`. -/
theorem isStoppingTime_paUcbGlrStoppingTime {α : Type*} [MeasurableSpace α] (K W : ℕ) [NeZero K]
    (f : α → ℝ) (hf : Measurable f) (b : ℝ) :
    IsStoppingTime (paUcbGlrPolicy K W f hf).filtration (paUcbGlrStoppingTime K W f b) :=
  (adapted_paUcbGlrStat K W hf).isStoppingTime_hittingAfter measurableSet_Ici

end OnlinePAUCBGLR

end Papers.arxiv_2603_28563
