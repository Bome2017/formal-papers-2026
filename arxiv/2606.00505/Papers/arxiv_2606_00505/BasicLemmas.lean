module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Wai Lee, "Prescribed realisation of
   longest runs in continued fractions", arXiv:2606.00505, https://arxiv.org/abs/2606.00505.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_00505.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.NumberTheory.DiophantineApproximation.KaufmanMeasure.Frostman
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Basic Lemmas for Continued-Fraction Runs, Prefix Maps, and Dimension Bounds

Formalizes Lemmas 1–6 and the Jarník–Hensley limit for Ying Wai Lee,
*Prescribed realisation of longest runs in continued fractions* (`arXiv:2606.00505`, Section 3):

1. `continuant_append_bounds` (Lemma 1)
2. `goldenRatio_pow_le_continuant`, `continuant_replicate_le_metallicMean_pow`
   (Lemma 2)
3. `hasDerivAt_prefixMap`, `abs_deriv_prefixMap_bounds`, `bilipschitz_prefixMap`,
   `dimH_image_prefixMap` (Lemma 3)
4. `wordCyl_inter_boundedSet_eq_image`, `dimH_wordCyl_inter_boundedSet`
   (Lemma 4)
5. `dimH_le_div_of_holder_surjective`, `dimH_le_div_of_holderOn_surjective`
   (Lemma 5)
6. `tendsto_admissible_add_mul_div` (Lemma 6)
7. `tendsto_dimH_boundedSet_one`: unconditional proof under standard Lean axioms of
   $\lim_{B \to \infty} \dim_H \mathcal{F}_B = 1$ via Kaufman's Frostman measures.

## Main declarations

- `Papers.arxiv_2606_00505.continuant_append_bounds`
- `Papers.arxiv_2606_00505.goldenRatio_pow_le_continuant`
- `Papers.arxiv_2606_00505.continuant_replicate_le_metallicMean_pow`
- `Papers.arxiv_2606_00505.hasDerivAt_prefixMap`
- `Papers.arxiv_2606_00505.abs_deriv_prefixMap_bounds`
- `Papers.arxiv_2606_00505.bilipschitz_prefixMap`
- `Papers.arxiv_2606_00505.dimH_image_prefixMap`
- `Papers.arxiv_2606_00505.erratum_cylinder_closure_counterexample`
- `Papers.arxiv_2606_00505.wordCyl_inter_boundedSet_eq_image`
- `Papers.arxiv_2606_00505.dimH_wordCyl_inter_boundedSet`
- `Papers.arxiv_2606_00505.dimH_le_div_of_holderOn_surjective`
- `Papers.arxiv_2606_00505.dimH_le_div_of_holder_surjective`
- `Papers.arxiv_2606_00505.tendsto_admissible_add_mul_div`
- `Papers.arxiv_2606_00505.tendsto_dimH_boundedSet_one`

## Source correspondence

`main.tex` (`arXiv:2606.00505`), Section 3:
Lemmas 1–6 (`\label{lem:continuant-concatenation}` through
`\label{lem:fixed-multiple-self-neglecting}`), plus the Jarník–Hensley limit
$\lim_{B \to \infty} \dim_H \mathcal{F}_B = 1$.

## Formalization Notes

In `main.tex` (lines 196–200), $\mathcal{I}(\omega)$ is defined as
$\bigcap_{i=1}^n \overline{\{x \in [0, 1) \setminus \mathbb{Q} : a_i(x) = \omega_i\}}$ with the
closure inside the intersection. For $\omega = [2, 1]$, $1 / 2$ belongs to that intersection whereas
$T_{[2, 1]}([0, 1]) = [1 / 3, 2 / 5]$ omits $1 / 2$ (`erratum_cylinder_closure_counterexample`),
contradicting Lemma 3. Taking the closure outside the intersection recovers
`GenContFract.closedCylinder` and validates Lemma 3.
-/

public section

open Filter GenContFract MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_00505

/-! ### Lemmas 1–6 and the Jarník–Hensley Limit -/

section BasicLemmas

/-- **Lemma 1**: for words `u, v` of positive integers,
$K(u) K(v) \le K(u v) \le 2 K(u) K(v)$. -/
theorem continuant_append_bounds {u v : List ℕ} (hu : ∀ d ∈ u, 1 ≤ d) (hv : ∀ d ∈ v, 1 ≤ d) :
    continuant u * continuant v ≤ continuant (u ++ v) ∧
      continuant (u ++ v) ≤ 2 * (continuant u * continuant v) :=
  ⟨continuant_mul_continuant_le_append (fun _ _ ↦ Nat.zero_le _) (fun _ _ ↦ Nat.zero_le _),
    continuant_append_le_two_mul hu hv⟩

private lemma goldenRatio_pow_le_fib_add_two (k : ℕ) :
    Real.goldenRatio ^ k ≤ (Nat.fib (k + 2) : ℝ) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp
    · norm_num [Real.goldenRatio]
      nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hpow : Real.goldenRatio ^ (m + 2) =
          Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by
        calc Real.goldenRatio ^ (m + 2)
            = Real.goldenRatio ^ m * Real.goldenRatio ^ 2 := by ring
          _ = Real.goldenRatio ^ m * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
          _ = Real.goldenRatio ^ (m + 1) + Real.goldenRatio ^ m := by ring
      have hfib : Nat.fib (m + 4) = Nat.fib (m + 3) + Nat.fib (m + 2) := by
        rw [show m + 4 = (m + 2) + 2 by omega, Nat.fib_add_two, add_comm]
      rw [hpow, hfib, Nat.cast_add]
      linarith

/-- **Lemma 2, part 1**: for every `ω : List ℕ` with entries
`≥ 1`, $\varphi^{\mathrm{len}(\omega) - 1} \le K(\omega)$. -/
theorem goldenRatio_pow_le_continuant {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) :
    Real.goldenRatio ^ (ω.length - 1) ≤ ((continuant ω : ℕ) : ℝ) := by
  cases hlen : ω.length with
  | zero =>
    have hempty : ω = [] := List.length_eq_zero_iff.mp hlen
    subst hempty
    simp
  | succ k =>
    rw [Nat.add_sub_cancel]
    have hfib : (Nat.fib (ω.length + 1) : ℝ) ≤ ((continuant ω : ℕ) : ℝ) := by
      exact_mod_cast fib_succ_le_continuant (R := ℕ) hω
    rw [hlen] at hfib
    exact (goldenRatio_pow_le_fib_add_two k).trans hfib

/-- **Lemma 2, part 2**: for `lam n : ℕ`,
$K(\lambda^n) \le \tau_\lambda^n$ (valid for all `λ : ℕ`, generalizing `1 ≤ λ`). -/
theorem continuant_replicate_le_metallicMean_pow (lam n : ℕ) :
    ((continuant (List.replicate n lam) : ℕ) : ℝ) ≤ (metallicMean lam) ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · rw [List.replicate_one, continuant_singleton, pow_one]
      exact (lt_metallicMean (lam : ℝ)).le
    · have ih1 := ih (m + 1) (by omega)
      have ih0 := ih m (by omega)
      have hlam0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg lam
      have hpow : (metallicMean lam : ℝ) ^ (m + 2) =
          (lam : ℝ) * (metallicMean lam) ^ (m + 1) + (metallicMean lam) ^ m := by
        calc (metallicMean lam : ℝ) ^ (m + 2)
            = (metallicMean lam) ^ 2 * (metallicMean lam) ^ m := by ring
          _ = ((lam : ℝ) * metallicMean lam + 1) * (metallicMean lam) ^ m := by
              rw [metallicMean_sq]
          _ = (lam : ℝ) * (metallicMean lam) ^ (m + 1) + (metallicMean lam) ^ m := by ring
      have hstep : continuant (List.replicate (m + 2) lam) =
          lam * continuant (List.replicate (m + 1) lam) + continuant (List.replicate m lam) := by
        rw [List.replicate_succ, List.replicate_succ, continuant_cons_cons, ← List.replicate_succ]
      rw [hstep, Nat.cast_add, Nat.cast_mul, show m + 1 + 1 = m + 2 from rfl, hpow]
      exact add_le_add (mul_le_mul_of_nonneg_left ih1 hlam0) ih0

/-- **Lemma 3, derivative identity**: `prefixMap ω` is
differentiable on `[0, 1]` with derivative $(-1)^n / (q_n + \xi q_{n-1})^2$. -/
theorem hasDerivAt_prefixMap {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (prefixMap ω)
      ((-1 : ℝ) ^ ω.length /
        ((cfDenSeq (wordToSeq ω) ω.length : ℝ) +
          ξ * (cfDenPrev (wordToSeq ω) ω.length : ℝ)) ^ 2) ξ := by
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  set n : ℕ := ω.length
  set p : ℝ := (cfNumSeqInt 0 (wordToSeq ω) n : ℝ)
  set p' : ℝ := (cfNumZeroPrev (wordToSeq ω) n : ℝ)
  set q : ℝ := (cfDenSeq (wordToSeq ω) n : ℝ)
  set q' : ℝ := (cfDenPrev (wordToSeq ω) n : ℝ)
  have hden_pos : 0 < q + ξ * q' := cylinderParamEval_den_pos ha hξ.1
  have hnum_d : HasDerivAt (fun t : ℝ ↦ p + t * p') p' ξ := by
    simpa using (hasDerivAt_id ξ).mul_const p' |>.const_add p
  have hden_d : HasDerivAt (fun t : ℝ ↦ q + t * q') q' ξ := by
    simpa using (hasDerivAt_id ξ).mul_const q' |>.const_add q
  have hdiv := hnum_d.div hden_d hden_pos.ne'
  have hcassini : (cfNumZeroPrev (wordToSeq ω) n : ℝ) * (cfDenSeq (wordToSeq ω) n : ℝ) -
      (cfNumSeqInt 0 (wordToSeq ω) n : ℝ) * (cfDenPrev (wordToSeq ω) n : ℝ) = (-1 : ℝ) ^ n := by
    exact_mod_cast cfNumZeroPrev_mul_cfDenSeq_sub (wordToSeq ω) n
  have hcassini' : p' * q - p * q' = (-1 : ℝ) ^ n := hcassini
  have hfun_eq : prefixMap ω = fun t ↦ (p + t * p') / (q + t * q') := by
    ext t; rw [prefixMap_def, cylinderParamEval_def]
  rw [hfun_eq]
  convert hdiv using 1
  have hden_ne : q + ξ * q' ≠ 0 := hden_pos.ne'
  field_simp
  linarith [hcassini']

/-- **Lemma 3, derivative bounds**: on `[0, 1]`,
$\frac{1}{4 K(\omega)^2} \le |T_\omega'(\xi)| \le \frac{1}{K(\omega)^2}$. -/
theorem abs_deriv_prefixMap_bounds {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) {ξ : ℝ}
    (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) :
    1 / (4 * ((continuant ω : ℕ) : ℝ) ^ 2) ≤ |deriv (prefixMap ω) ξ| ∧
      |deriv (prefixMap ω) ξ| ≤ 1 / ((continuant ω : ℕ) : ℝ) ^ 2 := by
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  rw [(hasDerivAt_prefixMap hω hξ).deriv]
  have hq_eq : (cfDenSeq (wordToSeq ω) ω.length : ℝ) = ((continuant ω : ℕ) : ℝ) := by
    rw [continuant_eq_cfDenSeq_wordToSeq]
  have hq_pos : (0 : ℝ) < ((continuant ω : ℕ) : ℝ) := Nat.cast_pos.mpr (continuant_word_pos hω)
  have hqp_nonneg : (0 : ℝ) ≤ cfDenPrev (wordToSeq ω) ω.length := Nat.cast_nonneg _
  have hqp_le : (cfDenPrev (wordToSeq ω) ω.length : ℝ) ≤ ((continuant ω : ℕ) : ℝ) := by
    rw [← hq_eq]
    exact_mod_cast cfDenPrev_le_cfDenSeq ha
  set D : ℝ := ((continuant ω : ℕ) : ℝ) + ξ * (cfDenPrev (wordToSeq ω) ω.length : ℝ)
  have hD_lo : ((continuant ω : ℕ) : ℝ) ≤ D := by
    dsimp only [D]
    linarith [mul_nonneg hξ.1 hqp_nonneg]
  have hD_hi : D ≤ 2 * ((continuant ω : ℕ) : ℝ) := by
    dsimp only [D]
    have hmul : ξ * (cfDenPrev (wordToSeq ω) ω.length : ℝ) ≤ 1 * ((continuant ω : ℕ) : ℝ) :=
      mul_le_mul hξ.2 hqp_le hqp_nonneg zero_le_one
    linarith
  have habs : |(-1 : ℝ) ^ ω.length /
      ((cfDenSeq (wordToSeq ω) ω.length : ℝ) +
        ξ * (cfDenPrev (wordToSeq ω) ω.length : ℝ)) ^ 2| = 1 / D ^ 2 := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_sq, hq_eq]
  rw [habs]
  constructor
  · exact one_div_le_one_div_of_le (sq_pos_of_pos (lt_of_lt_of_le hq_pos hD_lo)) (by nlinarith)
  · exact one_div_le_one_div_of_le (by positivity) (by nlinarith)

/-- **Lemma 3, bi-Lipschitz property**: on `[0, 1]`,
`|ξ₁ - ξ₂| / (4 K(ω)^2) ≤ |T_ω(ξ₁) - T_ω(ξ₂)| ≤ |ξ₁ - ξ₂| / K(ω)^2`. -/
theorem bilipschitz_prefixMap {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) {ξ₁ ξ₂ : ℝ}
    (hξ₁ : ξ₁ ∈ Set.Icc (0 : ℝ) 1) (hξ₂ : ξ₂ ∈ Set.Icc (0 : ℝ) 1) :
    |ξ₁ - ξ₂| / (4 * ((continuant ω : ℕ) : ℝ) ^ 2) ≤ |prefixMap ω ξ₁ - prefixMap ω ξ₂| ∧
      |prefixMap ω ξ₁ - prefixMap ω ξ₂| ≤ |ξ₁ - ξ₂| / ((continuant ω : ℕ) : ℝ) ^ 2 := by
  have ha : ∀ j, 1 ≤ j → j ≤ ω.length → 1 ≤ wordToSeq ω j :=
    fun _ hj _ ↦ wordToSeq_one_le hω hj
  have hq_eq : (cfDenSeq (wordToSeq ω) ω.length : ℝ) = ((continuant ω : ℕ) : ℝ) := by
    rw [continuant_eq_cfDenSeq_wordToSeq]
  have hq_pos : (0 : ℝ) < ((continuant ω : ℕ) : ℝ) := Nat.cast_pos.mpr (continuant_word_pos hω)
  have hqp_nonneg : (0 : ℝ) ≤ cfDenPrev (wordToSeq ω) ω.length := Nat.cast_nonneg _
  have hqp_le : (cfDenPrev (wordToSeq ω) ω.length : ℝ) ≤ ((continuant ω : ℕ) : ℝ) := by
    rw [← hq_eq]; exact_mod_cast cfDenPrev_le_cfDenSeq ha
  set D₁ : ℝ := ((continuant ω : ℕ) : ℝ) + ξ₁ * (cfDenPrev (wordToSeq ω) ω.length : ℝ)
  set D₂ : ℝ := ((continuant ω : ℕ) : ℝ) + ξ₂ * (cfDenPrev (wordToSeq ω) ω.length : ℝ)
  have hD₁_lo : ((continuant ω : ℕ) : ℝ) ≤ D₁ := by
    dsimp [D₁]; linarith [mul_nonneg hξ₁.1 hqp_nonneg]
  have hD₂_lo : ((continuant ω : ℕ) : ℝ) ≤ D₂ := by
    dsimp [D₂]; linarith [mul_nonneg hξ₂.1 hqp_nonneg]
  have hD₁_hi : D₁ ≤ 2 * ((continuant ω : ℕ) : ℝ) := by
    dsimp [D₁]; linarith [mul_le_mul hξ₁.2 hqp_le hqp_nonneg zero_le_one]
  have hD₂_hi : D₂ ≤ 2 * ((continuant ω : ℕ) : ℝ) := by
    dsimp [D₂]; linarith [mul_le_mul hξ₂.2 hqp_le hqp_nonneg zero_le_one]
  have hD₁_pos : 0 < D₁ := lt_of_lt_of_le hq_pos hD₁_lo
  have hD₂_pos : 0 < D₂ := lt_of_lt_of_le hq_pos hD₂_lo
  have habs : |prefixMap ω ξ₁ - prefixMap ω ξ₂| = |ξ₁ - ξ₂| / (D₁ * D₂) := by
    rw [prefixMap_sub hω hξ₁.1 hξ₂.1, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, hq_eq, abs_of_pos (mul_pos hD₁_pos hD₂_pos)]
  rw [habs]
  constructor
  · exact div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hD₁_pos hD₂_pos) (by nlinarith)
  · exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

/-- **Lemma 3, Hausdorff dimension invariance**:
for every `S ⊆ [0, 1]`, `dimH (prefixMap ω '' S) = dimH S`. -/
theorem dimH_image_prefixMap {ω : List ℕ} (hω : ∀ d ∈ ω, 1 ≤ d) {S : Set ℝ}
    (hS : S ⊆ Set.Icc (0 : ℝ) 1) :
    dimH (prefixMap ω '' S) = dimH S := by
  have hq_pos : (0 : ℝ) < ((continuant ω : ℕ) : ℝ) := Nat.cast_pos.mpr (continuant_word_pos hω)
  let K₁ : ℝ≥0 := ⟨1 / ((continuant ω : ℕ) : ℝ) ^ 2, by positivity⟩
  let K₂ : ℝ≥0 := ⟨4 * ((continuant ω : ℕ) : ℝ) ^ 2, by positivity⟩
  have hLip : LipschitzOnWith K₁ (prefixMap ω) (Set.Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have hK₁ : (K₁ : ℝ) = 1 / ((continuant ω : ℕ) : ℝ) ^ 2 := rfl
    rw [Real.dist_eq, Real.dist_eq, hK₁, one_div, mul_comm, ← div_eq_mul_inv]
    exact (bilipschitz_prefixMap hω hx hy).2
  have hAnti : AntilipschitzWith K₂ (Set.domRestrict (Set.Icc (0 : ℝ) 1) (prefixMap ω)) := by
    rw [antilipschitzWith_iff_le_mul_dist]
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hlo := (bilipschitz_prefixMap hω hx hy).1
    have hmul :
        |x - y| ≤ (4 * ((continuant ω : ℕ) : ℝ) ^ 2) * |prefixMap ω x - prefixMap ω y| := by
      rwa [div_le_iff₀ (by positivity), mul_comm] at hlo
    have hK₂ : (K₂ : ℝ) = 4 * ((continuant ω : ℕ) : ℝ) ^ 2 := rfl
    rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, Set.domRestrict_apply, Set.domRestrict_apply,
      hK₂]
    exact hmul
  have hle : dimH (prefixMap ω '' S) ≤ dimH S :=
    (hLip.mono hS).dimH_image_le
  have hge : dimH S ≤ dimH (prefixMap ω '' S) := by
    let S' : Set (Set.Icc (0 : ℝ) 1) := ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) ⁻¹' S
    have hS_img : ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) '' S' = S := by
      ext y; simp only [Set.mem_image, S', Set.mem_preimage, Subtype.exists, Set.mem_Icc,
        exists_and_right, exists_eq_right]
      exact ⟨fun h ↦ h.2, fun hy ↦ ⟨hS hy, hy⟩⟩
    have hIso_dom : Isometry ((↑) : Set.Icc (0 : ℝ) 1 → ℝ) := isometry_subtype_coe
    have hdimS' : dimH S' = dimH S := by
      rw [← hS_img, hIso_dom.dimH_image]
    have h_comp_img : prefixMap ω '' S =
        Set.domRestrict (Set.Icc (0 : ℝ) 1) (prefixMap ω) '' S' := by
      ext y
      simp only [Set.mem_image, S', Set.mem_preimage, Subtype.exists, Set.mem_Icc,
        Set.domRestrict_apply]
      exact ⟨fun ⟨x, hx, heq⟩ ↦ ⟨x, hS hx, hx, heq⟩, fun ⟨x, _, hx, heq⟩ ↦ ⟨x, hx, heq⟩⟩
    rw [← hdimS', h_comp_img]
    exact hAnti.le_dimH_image S'
  exact le_antisymm hle hge

/-- **Source Erratum 1** (`main.tex`, lines 196–200): defining $\mathcal{I}(\omega)$ with closure
inside the intersection gives `1/2 ∈ ⋂ i, closure {x ∈ [0, 1) \ ℚ : a_{i+1}(x) = [2, 1]_i}`
while `prefixMap [2, 1] '' [0, 1] = [1/3, 2/5]` does not contain `1/2`. -/
theorem erratum_cylinder_closure_counterexample :
    let ω : List ℕ := [2, 1]
    (1 / 2 : ℝ) ∈ ⋂ i : Fin ω.length,
        closure {x ∈ Set.Ico (0 : ℝ) 1 | Irrational x ∧ cfDigit x (i + 1) = ω[i]} ∧
      (1 / 2 : ℝ) ∉ prefixMap ω '' Set.Icc (0 : ℝ) 1 := by
  dsimp only
  have hω : ∀ d ∈ ([2, 1] : List ℕ), 1 ≤ d := by decide
  constructor
  · rw [Set.mem_iInter]
    intro i
    fin_cases i
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨x, hirr, hlo, hhi⟩ := exists_irrational_btwn
        (max_lt (by norm_num : (1 / 3 : ℝ) < 1 / 2) (by linarith : 1 / 2 - ε < 1 / 2))
      have hx13 : (1 / 3 : ℝ) < x := (le_max_left _ _).trans_lt hlo
      have hx_pos : (0 : ℝ) < x := by linarith
      have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx_pos.le, by linarith⟩
      have hd1 : cfDigit x 1 = 2 := by
        have hfl : gaussDigit x = 2 := by
          rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]
          constructor
          · rw [← one_div, le_div_iff₀ hx_pos]; norm_num; linarith
          · rw [← one_div, div_lt_iff₀ hx_pos]; norm_num; linarith
        rw [cfDigit_succ, Function.iterate_zero_apply, hfl]; rfl
      refine ⟨x, ⟨hx01, hirr, hd1⟩, ?_⟩
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hhi)]
      linarith [(le_max_right _ _).trans_lt hlo]
    · rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨x, hirr, hlo, hhi⟩ := exists_irrational_btwn
        (lt_min (by norm_num : (1 / 2 : ℝ) < 2 / 3) (by linarith : 1 / 2 < 1 / 2 + ε))
      have hx23 : x < (2 / 3 : ℝ) := hhi.trans_le (min_le_left _ _)
      have hx_pos : (0 : ℝ) < x := by linarith
      have hx01 : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx_pos.le, by linarith⟩
      have hd1 : gaussDigit x = 1 := by
        rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]
        constructor
        · rw [← one_div, le_div_iff₀ hx_pos]; norm_num; linarith
        · rw [← one_div, div_lt_iff₀ hx_pos]; norm_num; linarith
      have hgm : gaussMap x = x⁻¹ - 1 := by
        rw [gaussMap_eq_fract_inv, Int.fract]
        rw [← gaussDigit_eq_floor_inv, hd1]; norm_num
      have hgm_lo : (1 / 2 : ℝ) < gaussMap x := by
        rw [hgm, ← one_div]
        have hlt : (3 / 2 : ℝ) < 1 / x := by rw [lt_div_iff₀ hx_pos]; linarith
        linarith
      have hgm_pos : 0 < gaussMap x := by linarith
      have hgm_hi : gaussMap x < 1 := (gaussMap_mem_Ico x).2
      have hd2 : gaussDigit (gaussMap x) = 1 := by
        rw [gaussDigit_eq_floor_inv, Int.floor_eq_iff]
        constructor
        · rw [← one_div, le_div_iff₀ hgm_pos]; norm_num; linarith
        · rw [← one_div, div_lt_iff₀ hgm_pos]; norm_num; linarith
      have hcf2 : cfDigit x 2 = 1 := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, cfDigit_succ, Function.iterate_one, hd2]; rfl
      refine ⟨x, ⟨hx01, hirr, hcf2⟩, ?_⟩
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlo), neg_sub]
      linarith [hhi.trans_le (min_le_right _ _)]
  · rw [prefixMap_image_Icc hω, wordCyl_def]
    have hc1 : wordToSeq [2, 1] 1 = 2 := wordToSeq_getElem [2, 1] (i := 0) (by decide)
    have hc2 : wordToSeq [2, 1] 2 = 1 := wordToSeq_getElem [2, 1] (i := 1) (by decide)
    have hq2 : cfDenSeq (wordToSeq [2, 1]) 2 = 3 := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, cfDenSeq_add_two, cfDenSeq_one, cfDenSeq_zero, hc1, hc2]
    have hp2 : cfNumSeqInt 0 (wordToSeq [2, 1]) 2 = 1 := by
      rw [show (2 : ℕ) = 0 + 2 from rfl, cfNumSeqInt_add_two, cfNumSeqInt_one, cfNumSeqInt_zero,
        hc2]
      simp
    have hcyl : closedCylinder (wordToSeq [2, 1]) 2 = Set.Icc (1 / 3 : ℝ) (2 / 5) := by
      rw [closedCylinder_def, cylinderLeft_of_even _ even_two, cylinderRight_of_even _ even_two,
        cfNumZeroPrev_eq_sub_one _ (by omega), cfDenPrev_eq_sub_one _ (by omega),
        show (2 : ℕ) - 1 = 1 from rfl, cfNumSeqInt_one, cfDenSeq_one, hp2, hq2, hc1]
      norm_num
    change (1 / 2 : ℝ) ∉ closedCylinder (wordToSeq [2, 1]) 2
    rw [hcyl]
    norm_num

/-- **Lemma 4, set identity**: for `ν : List ℕ` with
entries in `{1, …, B}`, $\mathcal{I}(\nu) \cap \mathcal{F}_B = T_\nu(\mathcal{F}_B)$. -/
theorem wordCyl_inter_boundedSet_eq_image {B : ℕ} {ν : List ℕ}
    (hν : ∀ d ∈ ν, 1 ≤ d ∧ d ≤ B) :
    wordCyl ν ∩ boundedSet B = prefixMap ν '' boundedSet B := by
  ext x
  constructor
  · rintro ⟨hx_cyl, hx_mem⟩
    rw [mem_boundedSet_iff] at hx_mem
    rcases hx_mem with ⟨hx01, hirr, hdig⟩
    have hpre := (mem_wordCyl_iff_of_irrational (fun d hd ↦ (hν d hd).1) hx01 hirr).mp hx_cyl
    let ξ : ℝ := gaussMap^[ν.length] x
    have hdig_pos : ∀ n, 1 ≤ n → 1 ≤ cfDigit x n :=
      (irrational_iff_forall_one_le_cfDigit hx01).mp hirr
    have hξ01 : ξ ∈ Set.Ico (0 : ℝ) 1 := iterate_gaussMap_mem_Ico hx01 ν.length
    have hξ_dig_eq : ∀ n, 1 ≤ n → cfDigit ξ n = cfDigit x (ν.length + n) := by
      intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [cfDigit_succ, show ν.length + (m + 1) = (ν.length + m) + 1 by omega,
        cfDigit_succ, ← Function.iterate_add_apply, add_comm m ν.length]
    have hξ_pos : ∀ n, 1 ≤ n → 1 ≤ cfDigit ξ n := fun n hn ↦ by
      rw [hξ_dig_eq n hn]; exact hdig_pos (ν.length + n) (by omega)
    have hξ_irr : Irrational ξ := (irrational_iff_forall_one_le_cfDigit hξ01).mpr hξ_pos
    have hξ_mem : ξ ∈ boundedSet B := mem_boundedSet_iff.mpr ⟨hξ01, hξ_irr, fun n hn ↦ by
      rw [hξ_dig_eq n hn]; exact hdig (ν.length + n) (by omega)⟩
    refine ⟨ξ, hξ_mem, ?_⟩
    have ha : ∀ j, 1 ≤ j → j ≤ ν.length → 1 ≤ wordToSeq ν j :=
      fun _ hj _ ↦ wordToSeq_one_le (fun d hd ↦ (hν d hd).1) hj
    have hmap :
        ((List.range ν.length).map fun i ↦ (wordToSeq ν (i + 1) : ℝ)) =
          ((List.range ν.length).map fun i ↦ (cfDigit x (i + 1) : ℝ)) := by
      apply List.map_congr_left
      intro i hi
      have hil : i < ν.length := List.mem_range.mp hi
      rw [wordToSeq_getElem ν hil, hpre i hil]
    rw [prefixMap_def, cylinderParamEval_eq_foldr ha hξ01.1, hmap]
    exact (eq_foldr_gaussBranch_cfDigit hx01 ν.length).symm
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨?_, prefixMap_mem_boundedSet hν hξ⟩
    rw [← prefixMap_image_Icc (fun d hd ↦ (hν d hd).1)]
    exact Set.mem_image_of_mem _ (Set.Ico_subset_Icc_self (mem_boundedSet_iff.mp hξ).1)

/-- **Lemma 4, dimension identity**:
$\dim_H \mathcal{F}_B = \dim_H (\mathcal{I}(\nu) \cap \mathcal{F}_B)$. -/
theorem dimH_wordCyl_inter_boundedSet {B : ℕ} {ν : List ℕ}
    (hν : ∀ d ∈ ν, 1 ≤ d ∧ d ≤ B) :
    dimH (boundedSet B) = dimH (wordCyl ν ∩ boundedSet B) := by
  rw [wordCyl_inter_boundedSet_eq_image hν, dimH_image_prefixMap (fun d hd ↦ (hν d hd).1)]
  exact fun _ hx ↦ Set.Ico_subset_Icc_self (mem_boundedSet_iff.mp hx).1

/-- **Lemma 5, subset form**: if `g` maps `A`
surjectively onto `B` and is `α`-Hölder on `A` (`0 < α`, generalizing `0 < α ≤ 1`), then
$\dim_H B \le \dim_H A / \alpha$. -/
theorem dimH_le_div_of_holderOn_surjective {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
    {g : X → Y} {A : Set X} {B : Set Y} {C α : ℝ} (hα0 : 0 < α) (hC : 0 < C)
    (hsurj : B ⊆ g '' A) (hholder : ∀ x₁ ∈ A, ∀ x₂ ∈ A, edist (g x₁) (g x₂) ≤
      ENNReal.ofReal C * edist x₁ x₂ ^ α) :
    dimH B ≤ dimH A / ENNReal.ofReal α := by
  let C_nn : ℝ≥0 := ⟨C, hC.le⟩
  let r_nn : ℝ≥0 := ⟨α, hα0.le⟩
  have hr_pos : 0 < r_nn := Subtype.mk_lt_mk.mpr hα0
  have hHolderOn : HolderOnWith C_nn r_nn g A := by
    intro x₁ hx₁ x₂ hx₂
    have h1 := hholder x₁ hx₁ x₂ hx₂
    rwa [ENNReal.ofReal_eq_coe_nnreal hC.le] at h1
  calc dimH B ≤ dimH (g '' A) := dimH_mono hsurj
    _ ≤ dimH A / (r_nn : ℝ≥0∞) := hHolderOn.dimH_image_le hr_pos
    _ = dimH A / ENNReal.ofReal α := by
        dsimp only [r_nn]
        rw [ENNReal.ofReal_eq_coe_nnreal hα0.le]
        rfl

/-- **Lemma 5**: metric-space formulation for a
surjective `α`-Hölder map `g : X → Y` (`0 < α`, generalizing `0 < α ≤ 1`). -/
theorem dimH_le_div_of_holder_surjective {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    {g : X → Y} {C α : ℝ} (hα0 : 0 < α) (hC : 0 < C)
    (hsurj : Function.Surjective g)
    (hholder : ∀ x₁ x₂ : X, dist (g x₁) (g x₂) ≤ C * dist x₁ x₂ ^ α) :
    dimH (Set.univ : Set Y) ≤ dimH (Set.univ : Set X) / ENNReal.ofReal α := by
  refine dimH_le_div_of_holderOn_surjective (g := g) hα0 hC (fun y _ ↦ ?_)
    fun x₁ _ x₂ _ ↦ ?_
  · obtain ⟨x, rfl⟩ := hsurj y
    exact ⟨x, Set.mem_univ x, rfl⟩
  · rw [edist_dist, edist_dist]
    calc ENNReal.ofReal (dist (g x₁) (g x₂))
        ≤ ENNReal.ofReal (C * dist x₁ x₂ ^ α) := ENNReal.ofReal_le_ofReal (hholder x₁ x₂)
      _ = ENNReal.ofReal C * ENNReal.ofReal (dist x₁ x₂ ^ α) := ENNReal.ofReal_mul hC.le
      _ = ENNReal.ofReal C * ENNReal.ofReal (dist x₁ x₂) ^ α := by
          rw [← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hα0.le]

/-- **Lemma 6**: if `f` is admissible, then
$\lim_{n \to \infty} f(n + C f(n)) / f(n) = 1$ for every integer `C ≥ 1`. -/
theorem tendsto_admissible_add_mul_div {f : ℕ → ℕ} (hf : IsAdmissible f) :
    ∀ C : ℕ, 1 ≤ C → Tendsto (fun n ↦ (f (n + C * f n) : ℝ) / (f n : ℝ)) atTop (𝓝 1) := by
  intro C hC
  induction C with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa using hf.selfNeglecting
    · have ihk := ih (Nat.pos_of_ne_zero hk0)
      have hm_top : Tendsto (fun n ↦ n + k * f n) atTop atTop :=
        tendsto_atTop_mono (fun n ↦ Nat.le_add_right n (k * f n)) tendsto_id
      have hself_m :
          Tendsto (fun n ↦ (f ((n + k * f n) + f (n + k * f n)) : ℝ) /
            (f (n + k * f n) : ℝ)) atTop (𝓝 1) :=
        hf.selfNeglecting.comp hm_top
      have hprod :
          Tendsto (fun n ↦
              ((f ((n + k * f n) + f (n + k * f n)) : ℝ) / (f (n + k * f n) : ℝ)) *
                ((f (n + k * f n) : ℝ) / (f n : ℝ)))
            atTop (𝓝 (1 * 1)) :=
        hself_m.mul ihk
      rw [one_mul] at hprod
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ihk hprod ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hfn_pos : (0 : ℝ) ≤ f n := Nat.cast_nonneg _
        have hmono : f (n + k * f n) ≤ f (n + (k + 1) * f n) :=
          hf.mono (by omega) (by rw [add_mul, one_mul, ← add_assoc]; exact Nat.le_add_right _ _)
        exact div_le_div_of_nonneg_right (by exact_mod_cast hmono) hfn_pos
      · filter_upwards [eventually_ge_atTop 1] with n hn
        have hfn_pos : (0 : ℝ) < f n := Nat.cast_pos.mpr (hf.one_le hn)
        have hfm_pos : (0 : ℝ) < f (n + k * f n) := Nat.cast_pos.mpr (hf.one_le (by omega))
        have hfn_le : f n ≤ f (n + k * f n) := hf.mono hn (Nat.le_add_right _ _)
        have hmono : f (n + (k + 1) * f n) ≤ f ((n + k * f n) + f (n + k * f n)) :=
          hf.mono (by omega)
            (by rw [add_mul, one_mul, ← add_assoc]; exact Nat.add_le_add_left hfn_le _)
        calc (f (n + (k + 1) * f n) : ℝ) / (f n : ℝ)
            ≤ (f ((n + k * f n) + f (n + k * f n)) : ℝ) / (f n : ℝ) :=
              div_le_div_of_nonneg_right (by exact_mod_cast hmono) hfn_pos.le
          _ = ((f ((n + k * f n) + f (n + k * f n)) : ℝ) / (f (n + k * f n) : ℝ)) *
                ((f (n + k * f n) : ℝ) / (f n : ℝ)) := by
              rw [div_mul_div_cancel₀ hfm_pos.ne']

/-- **Jarník–Hensley limit**: $\lim_{B \to \infty} \dim_H \mathcal{F}_B = 1$, proved under
standard Lean axioms via Kaufman's Frostman measures. -/
theorem tendsto_dimH_boundedSet_one :
    Tendsto (fun B : ℕ ↦ dimH (boundedSet B)) atTop (𝓝 (1 : ℝ≥0∞)) := by
  have hle1 : ∀ B : ℕ, dimH (boundedSet B) ≤ (1 : ℝ≥0∞) := fun B ↦
    (dimH_mono (Set.subset_univ _)).trans_eq Real.dimH_univ
  refine ENNReal.tendsto_nhds_of_Icc fun ε hε ↦ ?_
  rcases eq_or_ne ε ⊤ with rfl | hε_top
  · exact Eventually.of_forall fun B ↦ ⟨by simp, by simp⟩
  have hlt1 : (1 : ℝ≥0∞) - ε < 1 := ENNReal.sub_lt_self (by norm_num) (by norm_num) hε.ne'
  let ϱ' : ℝ := max (1 / 2) (((1 : ℝ≥0∞) - ε).toReal)
  have hϱ'_mem : ϱ' ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) ?_⟩
    have hto := (ENNReal.toReal_lt_toReal (lt_trans hlt1 ENNReal.one_lt_top).ne
      ENNReal.one_ne_top).mpr hlt1
    simpa using hto
  obtain ⟨ℓ, hℓ, hprob⟩ :=
    PaperLib.DiophantineApproximation.exists_halfLen_kaufmanWordProb_le hϱ'_mem
  have hℓ1 : 1 ≤ ℓ := by omega
  have hFrost :
      IsFrostmanMeasure (PaperLib.DiophantineApproximation.kaufmanMeasure ℓ) ϱ'
        (ENNReal.ofReal
          (8 * (PaperLib.DiophantineApproximation.kaufmanScaleFactor ℓ : ℝ) ^ 2)) 1 :=
    PaperLib.DiophantineApproximation.isFrostmanMeasure_kaufmanMeasure hℓ hϱ'_mem hprob
  have hprob_μ :
      IsProbabilityMeasure (PaperLib.DiophantineApproximation.kaufmanMeasure ℓ) :=
    PaperLib.DiophantineApproximation.isProbabilityMeasure_kaufmanMeasure hℓ1
  have hμ_supp :
      PaperLib.DiophantineApproximation.kaufmanMeasure ℓ
        (PaperLib.DiophantineApproximation.kaufmanSupport ℓ) ≠ 0 := by
    have hcomp :
        PaperLib.DiophantineApproximation.kaufmanMeasure ℓ
            (PaperLib.DiophantineApproximation.kaufmanSupport ℓ) +
          PaperLib.DiophantineApproximation.kaufmanMeasure ℓ
            (PaperLib.DiophantineApproximation.kaufmanSupport ℓ)ᶜ = 1 := by
      rw [← measure_union disjoint_compl_right
        (PaperLib.DiophantineApproximation.isCompact_kaufmanSupport hℓ1
          ).isClosed.measurableSet.compl,
        Set.union_compl_self, measure_univ]
    rw [PaperLib.DiophantineApproximation.kaufmanMeasure_compl_kaufmanSupport hℓ1,
      add_zero] at hcomp
    simp [hcomp]
  have hdim_supp :
      ENNReal.ofReal ϱ' ≤ dimH (PaperLib.DiophantineApproximation.kaufmanSupport ℓ) :=
    hFrost.ofReal_le_dimH hμ_supp
  have hsub_to_B :
      ∀ B, 4 * ℓ ≤ B → PaperLib.DiophantineApproximation.kaufmanSupport ℓ ⊆ boundedSet B := by
    intro B hB x hx
    rw [PaperLib.DiophantineApproximation.kaufmanSupport_def] at hx
    rcases hx with ⟨ω, rfl⟩
    have ha : ∀ i, 1 ≤ i →
        1 ≤ PaperLib.DiophantineApproximation.kaufmanFlattenDigits ω i :=
      fun _ hi ↦ PaperLib.DiophantineApproximation.kaufmanFlattenDigits_one_le ω hi
    rw [PaperLib.DiophantineApproximation.kaufmanEval_def, mem_boundedSet_iff]
    refine ⟨⟨(infEvalInt_zero_pos ha).le, infEvalInt_zero_lt_one ha⟩,
      irrational_infEvalInt 0 ha, fun n hn ↦ ⟨?_, ?_⟩⟩
    · rw [cfDigit_infEvalInt_zero ha hn]; exact ha n hn
    · rw [cfDigit_infEvalInt_zero ha hn]
      exact (PaperLib.DiophantineApproximation.kaufmanFlattenDigits_le hℓ1 ω n).trans hB
  filter_upwards [eventually_ge_atTop (4 * ℓ)] with B hB
  have hdim_B : ENNReal.ofReal ϱ' ≤ dimH (boundedSet B) :=
    hdim_supp.trans (dimH_mono (hsub_to_B B hB))
  have hlo : (1 : ℝ≥0∞) - ε ≤ ENNReal.ofReal ϱ' := by
    rw [← ENNReal.ofReal_toReal (lt_trans hlt1 ENNReal.one_lt_top).ne]
    exact ENNReal.ofReal_le_ofReal (le_max_right _ _)
  exact ⟨hlo.trans hdim_B, (hle1 B).trans (le_add_of_nonneg_right bot_le)⟩

end BasicLemmas

end Papers.arxiv_2606_00505
