module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shisheng Li, "Unit fractions with semiprime
   denominators: an elementary proof of Erdős Problem #306", arXiv:2609.32140,
   https://arxiv.org/abs/2609.32140. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_32140.FourierTable
public import Papers.arxiv_2609_32140.MinorArcs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Major-Arc Positivity and Existence of Modular Subgraphs

This module formalizes Section 7 (`sec:major`, Proposition `\ref{prop:major}`) and completes the
proof of Proposition `\ref{prop:core}` from Section 4 of Shisheng Li, *Unit fractions with
semiprime denominators: an elementary proof of Erdős Problem #306* (`arXiv:2609.32140`).

## Main declarations

- `majorArcCosProd`, `majorArcCosProd_def`, `majorArcCosProd_zero`, `majorArcCosProd_neg`,
  `majorArcCosProd_pos`: the real cosine product `P(M) = ∏_{n ∈ A(Y)} cos (π M / n)`, which is
  even, equals `1` at `M = 0`, and is strictly positive for all `|M| ≤ y^7`.
- `fourierCoeff_eq_stdExp_mul_majorArcCosProd`: phase factorization
  `φ(M) = e(M μ(Y)) * P(M)`.
- `majorArcSum`, `majorArcSum_def`, `majorArcSum_eq_real`, `majorArcSum_ge_inv_graphMod`:
  major-arc sum `Σ_maj = (1 / L) ∑_{|M| ≤ y^7} e(-M τ) φ(M)`, paired over `±M` into a real
  sum and shown to satisfy `Σ_maj ≥ 1 / L`.
- `exists_subset_modEq_int`: Proposition `\ref{prop:core}`, combining major-arc positivity with the
  minor-arc bound (`sum_minor_arcs_le_half`) to show `N > 0` and produce a subgraph
  `S ⊆ edgeSet b y Y` whose reciprocal sum is congruent to `a / b` modulo `1`.

## Source correspondence

- Section 7 (`sec:major`): `majorArcCosProd`, `fourierCoeff_eq_stdExp_mul_majorArcCosProd`,
  `majorArcSum_eq_real`, and `majorArcSum_ge_inv_graphMod` formalize Steps 1–4 of Proposition
  `\ref{prop:major}`.
- Section 4 (`prop:core`) & Section 9 (end of proof): `exists_subset_modEq_int` formalizes
  Proposition `\ref{prop:core}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_32140

open Finset

/-! ### Major-arc cosine product and phase factorization -/

/-- The real cosine product `P(M) = ∏_{n ∈ edgeSet b y Y} cos (π M / n)`. -/
noncomputable def majorArcCosProd (b y Y : ℕ) (M : ℤ) : ℝ :=
  ∏ n ∈ edgeSet b y Y, Real.cos (Real.pi * (M : ℝ) / n)

/-- Definitional unfolding lemma for `majorArcCosProd`. -/
theorem majorArcCosProd_def (b y Y : ℕ) (M : ℤ) :
    majorArcCosProd b y Y M = ∏ n ∈ edgeSet b y Y, Real.cos (Real.pi * (M : ℝ) / n) := rfl

/-- At `M = 0`, the major-arc cosine product equals `1`. -/
@[simp]
theorem majorArcCosProd_zero (b y Y : ℕ) : majorArcCosProd b y Y 0 = 1 := by
  simp [majorArcCosProd_def]

/-- Evenness of the major-arc cosine product: `P(-M) = P(M)`. -/
theorem majorArcCosProd_neg (b y Y : ℕ) (M : ℤ) :
    majorArcCosProd b y Y (-M) = majorArcCosProd b y Y M := by
  rw [majorArcCosProd_def, majorArcCosProd_def]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have harg : Real.pi * ((-M : ℤ) : ℝ) / n = -(Real.pi * (M : ℝ) / n) := by
    push_cast
    ring
  rw [harg, Real.cos_neg]

/-- Positivity of `majorArcCosProd b y Y M` for all `|M| ≤ y ^ 7` once `2 ≤ y`. -/
theorem majorArcCosProd_pos {b y Y : ℕ} (hy : 2 ≤ y) {M : ℤ} (hM : |M| ≤ (y : ℤ) ^ 7) :
    0 < majorArcCosProd b y Y M := by
  rw [majorArcCosProd_def]
  refine Finset.prod_pos fun n hn ↦ ?_
  rcases mem_edgeSet_iff.mp hn with ⟨v, hv, u, hu, rfl⟩
  have hv_ge2 : 2 ≤ v := (prime_of_mem_smallSide hv).two_le
  have hu_gt : y ^ 8 < u := (mem_largeSide_iff.mp hu).1
  have hvu_gt : 2 * y ^ 8 < v * u := by nlinarith
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
  have hvu_pos : (0 : ℝ) < ((v * u : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < v * u)
  have hvu_r : 2 * (y : ℝ) ^ 8 < ((v * u : ℕ) : ℝ) := by exact_mod_cast hvu_gt
  have hM_r : |(M : ℝ)| ≤ (y : ℝ) ^ 7 := by exact_mod_cast hM
  have habs_lt : |Real.pi * (M : ℝ) / ((v * u : ℕ) : ℝ)| < Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hvu_pos]
    have h1 : Real.pi * |(M : ℝ)| / ((v * u : ℕ) : ℝ) ≤
        Real.pi * (y : ℝ) ^ 7 / (2 * (y : ℝ) ^ 8) := by
      gcongr
    have h2 : Real.pi * (y : ℝ) ^ 7 / (2 * (y : ℝ) ^ 8) = Real.pi / (2 * (y : ℝ)) := by
      have hy_ne : (y : ℝ) ≠ 0 := hy_pos.ne'
      field_simp
    have h3 : Real.pi / (2 * (y : ℝ)) < Real.pi / 2 := by
      have hy1 : (1 : ℝ) < y := by exact_mod_cast (by omega : 1 < y)
      exact div_lt_div_of_pos_left Real.pi_pos zero_lt_two (by linarith)
    linarith
  rcases abs_lt.mp habs_lt with ⟨hlt1, hlt2⟩
  exact Real.cos_pos_of_mem_Ioo ⟨hlt1, hlt2⟩

/-- Phase factorization of the Fourier coefficient:
`fourierCoeff b y Y M = stdExp (M * halfGraphMass b y Y) * majorArcCosProd b y Y M`. -/
theorem fourierCoeff_eq_stdExp_mul_majorArcCosProd (b y Y : ℕ) (M : ℤ) :
    fourierCoeff b y Y M =
      stdExp ((M : ℝ) * halfGraphMass b y Y) * (majorArcCosProd b y Y M : ℂ) := by
  rw [fourierCoeff_def, majorArcCosProd_def]
  have hfac : ∀ n ∈ edgeSet b y Y,
      (1 + stdExp ((M : ℝ) / n)) / 2 =
        stdExp ((M : ℝ) / (2 * n)) * (Real.cos (Real.pi * (M : ℝ) / n) : ℂ) := by
    intro n _
    have h := one_add_stdExp_eq ((M : ℝ) / n)
    have hdiv1 : ((M : ℝ) / n) / 2 = (M : ℝ) / (2 * n) := by ring
    have hdiv2 : Real.pi * ((M : ℝ) / n) = Real.pi * (M : ℝ) / n := by ring
    rw [h, hdiv1, ← Complex.ofReal_mul, hdiv2, Complex.ofReal_cos]
    push_cast
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Complex.ofReal_prod]
  congr 1
  have hsum_exp :
      (∏ n ∈ edgeSet b y Y, stdExp ((M : ℝ) / (2 * n))) =
        stdExp (∑ n ∈ edgeSet b y Y, (M : ℝ) / (2 * n)) := by
    induction edgeSet b y Y using Finset.induction with
    | empty => simp
    | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, stdExp_add, ih]
  rw [hsum_exp]
  congr 1
  rw [halfGraphMass_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-! ### Major-arc sum pairing and positivity -/

/-- Major-arc contribution `Σ_maj` to the normalized subgraph count. -/
noncomputable def majorArcSum (a b y Y : ℕ) : ℂ :=
  (1 / (graphMod b y Y : ℂ)) *
    ∑ M ∈ Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7),
      stdExp (-((M : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y M

/-- Definitional unfolding lemma for `majorArcSum`. -/
theorem majorArcSum_def (a b y Y : ℕ) :
    majorArcSum a b y Y =
      (1 / (graphMod b y Y : ℂ)) *
        ∑ M ∈ Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7),
          stdExp (-((M : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y M := rfl

private lemma sum_Icc_neg_to_pos {E : Type*} [AddCommMonoid E] {B : ℤ} (hB : 0 ≤ B)
    (g : ℤ → E) :
    ∑ M ∈ Finset.Icc (-B) B, g M =
      g 0 + ∑ M ∈ Finset.Icc 1 B, (g M + g (-M)) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-B) B := Finset.mem_Icc.mpr ⟨by omega, hB⟩
  rw [← Finset.add_sum_erase (Finset.Icc (-B) B) g h0_mem]
  congr 1
  have hsplit :=
    (Finset.sum_filter_add_sum_filter_not ((Finset.Icc (-B) B).erase 0) (fun M : ℤ ↦ 0 < M) g).symm
  have hpos_set : ((Finset.Icc (-B) B).erase 0).filter (fun M : ℤ ↦ 0 < M) = Finset.Icc 1 B := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
    omega
  have hneg_set :
      ((Finset.Icc (-B) B).erase 0).filter (fun M : ℤ ↦ ¬ (0 < M)) = Finset.Icc (-B) (-1) := by
    ext M
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Icc]
    omega
  have hneg_sum : ∑ M ∈ Finset.Icc (-B) (-1), g M = ∑ M ∈ Finset.Icc 1 B, g (-M) := by
    refine Finset.sum_bij (fun M _ ↦ -M) ?_ ?_ ?_ ?_
    · intro M hM
      rw [Finset.mem_Icc] at hM ⊢
      omega
    · intro M₁ _ M₂ _ h
      omega
    · intro M hM
      rw [Finset.mem_Icc] at hM
      exact ⟨-M, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩
    · intro M _
      rw [neg_neg]
  rw [hpos_set, hneg_set, hneg_sum] at hsplit
  rw [hsplit, Finset.sum_add_distrib]

/-- Real paired representation of `majorArcSum a b y Y`. -/
theorem majorArcSum_eq_real (a b y Y : ℕ) :
    majorArcSum a b y Y =
      (((1 / (graphMod b y Y : ℝ)) *
        (1 + 2 * ∑ M ∈ Finset.Icc 1 ((y : ℤ) ^ 7),
          Real.cos (2 * Real.pi * (M : ℝ) * (halfGraphMass b y Y - (a : ℝ) / b)) *
            majorArcCosProd b y Y M) : ℝ) : ℂ) := by
  set beta : ℝ := halfGraphMass b y Y - (a : ℝ) / b
  have hterm : ∀ M : ℤ,
      stdExp (-((M : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y M =
        stdExp ((M : ℝ) * beta) * (majorArcCosProd b y Y M : ℂ) := by
    intro M
    rw [fourierCoeff_eq_stdExp_mul_majorArcCosProd, ← mul_assoc, ← stdExp_add]
    congr 2
    dsimp only [beta]
    ring
  simp_rw [majorArcSum_def, hterm]
  have hB : (0 : ℤ) ≤ (y : ℤ) ^ 7 := by positivity
  rw [sum_Icc_neg_to_pos hB
    (fun M : ℤ ↦ stdExp ((M : ℝ) * beta) * (majorArcCosProd b y Y M : ℂ))]
  have hzero : stdExp (((0 : ℤ) : ℝ) * beta) * (majorArcCosProd b y Y 0 : ℂ) =
      ((1 : ℝ) : ℂ) := by
    simp
  have hpair : ∀ M : ℤ,
      stdExp ((M : ℝ) * beta) * (majorArcCosProd b y Y M : ℂ) +
        stdExp (((-M : ℤ) : ℝ) * beta) * (majorArcCosProd b y Y (-M) : ℂ) =
        ((2 * (Real.cos (2 * Real.pi * (M : ℝ) * beta) * majorArcCosProd b y Y M) : ℝ) : ℂ) := by
    intro M
    rw [majorArcCosProd_neg]
    have hneg_arg : (((-M : ℤ) : ℝ) * beta) = -((M : ℝ) * beta) := by
      push_cast
      ring
    rw [hneg_arg, ← add_mul, stdExp_add_neg]
    have h2pi : 2 * Real.pi * ((M : ℝ) * beta) = 2 * Real.pi * (M : ℝ) * beta := by ring
    rw [h2pi]
    push_cast
    ring
  rw [hzero]
  simp_rw [hpair, ← Complex.ofReal_sum, ← Finset.mul_sum, ← Complex.ofReal_add]
  have hdiv : (1 : ℂ) / (graphMod b y Y : ℂ) = ((1 / (graphMod b y Y : ℝ) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hdiv, ← Complex.ofReal_mul]

/-- Major-arc lower bound (Proposition `\ref{prop:major}`): when `2 ≤ y`,
`2 * smallRecipSum b y < y`, and
`|halfGraphMass b y Y - a / b| ≤ smallRecipSum b y / (2 * y ^ 8)`, `majorArcSum a b y Y` is
real and at least `1 / graphMod b y Y`. -/
theorem majorArcSum_ge_inv_graphMod {a b y Y : ℕ} (hy : 2 ≤ y)
    (hsmall_lt : 2 * smallRecipSum b y < y)
    (hbeta : |halfGraphMass b y Y - (a : ℝ) / b| ≤ smallRecipSum b y / (2 * (y : ℝ) ^ 8)) :
    ∃ r : ℝ, majorArcSum a b y Y = (r : ℂ) ∧ 1 / (graphMod b y Y : ℝ) ≤ r := by
  refine ⟨(1 / (graphMod b y Y : ℝ)) *
      (1 + 2 * ∑ M ∈ Finset.Icc 1 ((y : ℤ) ^ 7),
        Real.cos (2 * Real.pi * (M : ℝ) * (halfGraphMass b y Y - (a : ℝ) / b)) *
          majorArcCosProd b y Y M),
    majorArcSum_eq_real a b y Y, ?_⟩
  have hL_pos : (0 : ℝ) < graphMod b y Y := Nat.cast_pos.mpr (graphMod_pos b y Y)
  have hsum_nonneg :
      0 ≤ ∑ M ∈ Finset.Icc 1 ((y : ℤ) ^ 7),
        Real.cos (2 * Real.pi * (M : ℝ) * (halfGraphMass b y Y - (a : ℝ) / b)) *
          majorArcCosProd b y Y M := by
    refine Finset.sum_nonneg fun M hM ↦ ?_
    rw [Finset.mem_Icc] at hM
    have hM_abs : |M| ≤ (y : ℤ) ^ 7 := abs_le.mpr ⟨by omega, hM.2⟩
    have hP_pos : 0 < majorArcCosProd b y Y M := majorArcCosProd_pos hy hM_abs
    have hy_pos : (0 : ℝ) < y := by exact_mod_cast (by omega : 0 < y)
    have hy_ne : (y : ℝ) ≠ 0 := hy_pos.ne'
    have hM_r : |(M : ℝ)| ≤ (y : ℝ) ^ 7 := by exact_mod_cast hM_abs
    have hang_lt : |2 * Real.pi * (M : ℝ) * (halfGraphMass b y Y - (a : ℝ) / b)| < Real.pi / 2 := by
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hdiv_half : smallRecipSum b y / (y : ℝ) < 1 / 2 := by
        rw [div_lt_div_iff₀ hy_pos zero_lt_two]
        linarith
      calc
        |2 * Real.pi * (M : ℝ) * (halfGraphMass b y Y - (a : ℝ) / b)|
            = (2 * Real.pi) * |(M : ℝ)| * |halfGraphMass b y Y - (a : ℝ) / b| := by
                rw [abs_mul, abs_mul, abs_of_pos h2pi_pos]
        _ ≤ (2 * Real.pi) * (y : ℝ) ^ 7 * (smallRecipSum b y / (2 * (y : ℝ) ^ 8)) := by
            gcongr
        _ = Real.pi * (smallRecipSum b y / (y : ℝ)) := by
            field_simp
        _ < Real.pi * (1 / 2 : ℝ) := mul_lt_mul_of_pos_left hdiv_half Real.pi_pos
        _ = Real.pi / 2 := by ring
    rcases abs_lt.mp hang_lt with ⟨hlt1, hlt2⟩
    have hcos_pos : 0 < Real.cos (2 * Real.pi * (M : ℝ) * (halfGraphMass b y Y - (a : ℝ) / b)) :=
      Real.cos_pos_of_mem_Ioo ⟨hlt1, hlt2⟩
    exact mul_nonneg hcos_pos.le hP_pos.le
  calc
    1 / (graphMod b y Y : ℝ)
        = (1 / (graphMod b y Y : ℝ)) * 1 := (mul_one _).symm
    _ ≤ (1 / (graphMod b y Y : ℝ)) *
          (1 + 2 * ∑ M ∈ Finset.Icc 1 ((y : ℤ) ^ 7),
            Real.cos (2 * Real.pi * (M : ℝ) * (halfGraphMass b y Y - (a : ℝ) / b)) *
              majorArcCosProd b y Y M) := by
        gcongr
        linarith

/-! ### Existence of a modular subgraph (Proposition 4.2) -/

/-- Existence of a subgraph `S ⊆ edgeSet b y Y` whose reciprocal sum is congruent to `a / b`
modulo `1` (Proposition `\ref{prop:core}`): for `0 < a`, squarefree `b`, and `(a : ℝ) / b ≤ eta`,
there exists a threshold `y₀ ≥ 12` (depending only on `a` and `b`) such that for every `y ≥ y₀`
there is a prime `Y ∈ (y ^ 8, y ^ 9]` with `halfGraphMass b y Y ≤ a / b` and a subset
`S ⊆ edgeSet b y Y` satisfying `(∑ n ∈ S, 1 / n) - a / b ∈ ℤ`. -/
theorem exists_subset_modEq_int {a b : ℕ} (ha : 0 < a) (hb : Squarefree b)
    (htau : (a : ℝ) / b ≤ eta) :
    ∃ y₀ : ℕ, 12 ≤ y₀ ∧ ∀ y : ℕ, y₀ ≤ y →
      ∃ Y : ℕ, Y.Prime ∧ y ^ 8 < Y ∧ Y ≤ y ^ 9 ∧
        halfGraphMass b y Y ≤ (a : ℝ) / b ∧
        ∃ S ⊆ edgeSet b y Y, ∃ k : ℤ, (∑ n ∈ S, (1 : ℚ) / n) - (a : ℚ) / b = k := by
  obtain ⟨y₁, hy₁, hprod_small⟩ := exists_two_mul_pow_seven_lt_prod_smallSide
  obtain ⟨y₂, htune⟩ := exists_tuning_prime ha hb htau
  obtain ⟨y₃, hy₃, hminor⟩ := sum_minor_arcs_le_half ha hb
  have hb_pos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
  let U_b : ℝ := 3 / 2 + b
  let K_small : ℕ := Nat.ceil (2 * U_b) + 1
  refine ⟨max (max y₁ y₂) (max (max y₃ (b + 1)) K_small),
    le_trans hy₁ (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun y hy ↦ ?_⟩
  have hy_y1 : y₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hy_y2 : y₂ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hy_y3 : y₃ ≤ y :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hy)
  have hy_b1 : b + 1 ≤ y :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_trans (le_max_right _ _) hy)
  have hy_K : K_small ≤ y := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hy)
  have hy2 : 2 ≤ y := by omega
  have hbf : ∀ r ∈ b.primeFactors, r < y := fun r hr ↦
    lt_of_le_of_lt (Nat.le_of_dvd hb_pos (Nat.dvd_of_mem_primeFactors hr)) (by omega)
  obtain ⟨Y, hY_prime, hy8_lt, hY_le, hbeta_nn, hbeta_le, _, hcardU⟩ := htune y hy_y2
  refine ⟨Y, hY_prime, hy8_lt, hY_le, by linarith, ?_⟩
  rw [← validSubgraphCount_pos_iff_exists_subset]
  set L := graphMod b y Y
  have hL_pos : 0 < L := graphMod_pos b y Y
  have hL_r_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL_pos
  have hprod_lt_L : 2 * y ^ 7 + 1 < L := by
    have h1 : 2 * y ^ 7 + 1 < ∏ v ∈ smallSide b y, v := hprod_small y hy_y1 b
    have h2 : 1 ≤ ∏ u ∈ largeSide y Y, u :=
      Finset.one_le_prod fun u hu ↦ (prime_of_mem_largeSide hu).pos
    have h3 : ∏ v ∈ smallSide b y, v ≤ L := by
      dsimp only [L]
      rw [← mul_one (∏ v ∈ smallSide b y, v), graphMod_eq_mul_prod hy2 hbf]
      exact Nat.mul_le_mul_left _ h2
    omega
  have hsmall_lt : 2 * smallRecipSum b y < y := by
    have hsub_Icc : b.primeFactors ⊆ Finset.Icc 1 b := fun r hr ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hr).pos,
        Nat.le_of_dvd hb_pos (Nat.dvd_of_mem_primeFactors hr)⟩
    have hsum_b : ∑ r ∈ b.primeFactors, (1 : ℝ) / r ≤ (b : ℝ) := by
      calc
        ∑ r ∈ b.primeFactors, (1 : ℝ) / r
            ≤ ∑ _r ∈ b.primeFactors, (1 : ℝ) := by
                refine Finset.sum_le_sum fun r hr ↦ ?_
                have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.prime_of_mem_primeFactors hr).pos
                exact div_le_one_of_le₀ hr1 (by positivity)
        _ = (b.primeFactors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (b : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub_Icc).trans_eq (Nat.card_Icc 1 b)
    have hle_Ub : smallRecipSum b y ≤ U_b := by
      have hbase := smallRecipSum_le b y
      dsimp only [U_b]
      linarith
    have hK_le : 2 * U_b < (y : ℝ) := by
      have h1 : 2 * U_b ≤ (Nat.ceil (2 * U_b) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (2 * U_b) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast hy_K
      linarith
    linarith
  have habs_beta : |halfGraphMass b y Y - (a : ℝ) / b| ≤ smallRecipSum b y / (2 * (y : ℝ) ^ 8) := by
    rw [abs_sub_comm, abs_of_nonneg hbeta_nn]
    exact hbeta_le
  obtain ⟨r_maj, hr_maj_eq, hr_maj_ge⟩ :=
    majorArcSum_ge_inv_graphMod hy2 hsmall_lt habs_beta
  have hmin_bound : ‖∑ h ∈ (freqRange L).filter (fun h : ℤ ↦ (y : ℤ) ^ 7 < |h|),
      stdExp (-((h : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y h‖ ≤ 1 / 2 := by
    calc
      ‖∑ h ∈ (freqRange L).filter (fun h : ℤ ↦ (y : ℤ) ^ 7 < |h|),
          stdExp (-((h : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y h‖
          ≤ ∑ h ∈ (freqRange L).filter (fun h : ℤ ↦ (y : ℤ) ^ 7 < |h|),
              ‖stdExp (-((h : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y h‖ :=
              norm_sum_le _ _
      _ = ∑ h ∈ (freqRange L).filter (fun h : ℤ ↦ (y : ℤ) ^ 7 < |h|),
            ‖fourierCoeff b y Y h‖ := by
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            rw [norm_mul, norm_stdExp, one_mul]
      _ ≤ 1 / 2 := hminor y hy_y3 Y hY_le hcardU hy2 hbf
  have hfilt_maj :
      (freqRange L).filter (fun h : ℤ ↦ |h| ≤ (y : ℤ) ^ 7) =
        Finset.Icc (-(y : ℤ) ^ 7) ((y : ℤ) ^ 7) := by
    ext h
    rw [Finset.mem_filter, Finset.mem_Icc, mem_freqRange_iff_real hL_pos]
    have hL_gt : (2 * (y : ℝ) ^ 7 + 1) < (L : ℝ) := by exact_mod_cast hprod_lt_L
    constructor
    · rintro ⟨_, habs⟩
      exact abs_le.mp habs
    · rintro ⟨hlo, hhi⟩
      refine ⟨?_, abs_le.mpr ⟨hlo, hhi⟩⟩
      have hlo_r : -((y : ℝ) ^ 7) ≤ (h : ℝ) := by exact_mod_cast hlo
      have hhi_r : (h : ℝ) ≤ (y : ℝ) ^ 7 := by exact_mod_cast hhi
      exact ⟨by linarith, by linarith⟩
  have hsplit_sum :
      ((validSubgraphCount a b y Y : ℂ) / (2 : ℂ) ^ (edgeSet b y Y).card) =
        majorArcSum a b y Y +
          (1 / (L : ℂ)) *
            ∑ h ∈ (freqRange L).filter (fun h : ℤ ↦ (y : ℤ) ^ 7 < |h|),
              stdExp (-((h : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y h := by
    rw [validSubgraphCount_div_pow_eq hb hy2 hbf]
    have hpart := (Finset.sum_filter_add_sum_filter_not (freqRange L)
      (fun h : ℤ ↦ |h| ≤ (y : ℤ) ^ 7)
      (fun h : ℤ ↦ stdExp (-((h : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y h)).symm
    have hnot : (freqRange L).filter (fun h : ℤ ↦ ¬ (|h| ≤ (y : ℤ) ^ 7)) =
        (freqRange L).filter (fun h : ℤ ↦ (y : ℤ) ^ 7 < |h|) := by
      ext h
      simp only [Finset.mem_filter, not_le]
    rw [hfilt_maj, hnot] at hpart
    rw [hpart, mul_add, majorArcSum_def]
  set minSum : ℂ :=
    ∑ h ∈ (freqRange L).filter (fun h : ℤ ↦ (y : ℤ) ^ 7 < |h|),
      stdExp (-((h : ℝ) * ((a : ℝ) / b))) * fourierCoeff b y Y h
  have hre_eq :
      ((validSubgraphCount a b y Y : ℝ) / (2 : ℝ) ^ (edgeSet b y Y).card) =
        r_maj + ((1 / (L : ℂ)) * minSum).re := by
    have hre := congrArg Complex.re hsplit_sum
    have hlhs : ((validSubgraphCount a b y Y : ℂ) / (2 : ℂ) ^ (edgeSet b y Y).card).re =
        (validSubgraphCount a b y Y : ℝ) / (2 : ℝ) ^ (edgeSet b y Y).card := by
      have hdiv_c : ((validSubgraphCount a b y Y : ℂ) / (2 : ℂ) ^ (edgeSet b y Y).card) =
          (((validSubgraphCount a b y Y : ℝ) / (2 : ℝ) ^ (edgeSet b y Y).card : ℝ) : ℂ) := by
        push_cast
        rfl
      rw [hdiv_c, Complex.ofReal_re]
    rw [hlhs, Complex.add_re, hr_maj_eq, Complex.ofReal_re] at hre
    exact hre
  have hre_min : -((1 / (L : ℂ)) * minSum).re ≤ 1 / (2 * (L : ℝ)) := by
    calc
      -((1 / (L : ℂ)) * minSum).re
          ≤ |((1 / (L : ℂ)) * minSum).re| := neg_le_abs _
      _ ≤ ‖(1 / (L : ℂ)) * minSum‖ := Complex.abs_re_le_norm _
      _ = (1 / (L : ℝ)) * ‖minSum‖ := by
          have hinv_c : (1 / (L : ℂ)) = ((1 / (L : ℝ) : ℝ) : ℂ) := by
            push_cast
            rfl
          rw [norm_mul, hinv_c, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / (L : ℝ)) * (1 / 2 : ℝ) := by
          gcongr
      _ = 1 / (2 * (L : ℝ)) := by ring
  have hdiv_pos : 0 < (validSubgraphCount a b y Y : ℝ) / (2 : ℝ) ^ (edgeSet b y Y).card := by
    have hr_maj_ge' : 1 / (L : ℝ) ≤ r_maj := hr_maj_ge
    have hL2_pos : 0 < 1 / (2 * (L : ℝ)) := by positivity
    have hsub_eq : 1 / (L : ℝ) - 1 / (2 * (L : ℝ)) = 1 / (2 * (L : ℝ)) := by
      have hL_ne : (L : ℝ) ≠ 0 := hL_r_pos.ne'
      field_simp
      ring
    linarith
  have hcnt_pos : (0 : ℝ) < validSubgraphCount a b y Y :=
    (div_pos_iff_of_pos_right (by positivity)).mp hdiv_pos
  exact_mod_cast hcnt_pos

end Papers.arxiv_2609_32140
