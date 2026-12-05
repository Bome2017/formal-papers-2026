module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yong Jiao, Sijie Luo, and Lian Wu,
   "The Sharp Scale Inequality for the Schatten Trace Class", arXiv:2610.21445,
   https://arxiv.org/abs/2610.21445. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.MetricCotype
public import Papers.arxiv_2610_21445.FiniteDimScale
public import Papers.arxiv_2610_21445.FiniteRankApprox

/-!
# Sharp Metric Cotype 2 Scale Inequality for the Schatten Trace Class `S₁`

Formalization of Step III of Theorem `\label{thm:main}`, Corollary
`\label{cor:scale}`, and the optimal scaling bounds `√n / 32 ≤
m₂(S₁; n, 32) ≤ 4 √n` from Yong Jiao, Sijie Luo, and Lian Wu, *The Sharp Scale Inequality for
the Schatten Trace Class* (`arXiv:2610.21445`).

## Main declarations

- **Step III & Main Theorem**:
  `schattenTraceClass_sharp_scale_sqrt_le`, `schattenTraceClass_sharp_scale_sq_le`,
  `schattenTraceClass_lp_two_sharp_scale_sqrt_le`, `schattenTraceClass_lp_two_sharp_scale_sq_le`.
- **Corollary `\label{cor:scale}` & optimal scaling**:
  `three_mul_sqrt_seventy_add_six_le`, `schattenTraceClass_scale_32_sqrt_le`,
  `hasMetricCotypeAt_traceClass_32`, `exists_even_scale_le_four_mul_sqrt`,
  `hasMetricCotype_traceClass_32`, `metricCotypeConst_traceClass_le_32`,
  `hasSharpMetricCotype_traceClass`, `schattenTraceClass_lp_two_scale_necessity`,
  `metricCotypeScale_traceClass_lp_two_bounds`.
- **Rank-one orthogonal projection witness (`\label{cor:scale}` proof)**:
  `rankOneProjectionFamily_torus_identities`.

## Source correspondence

Corresponds to `Schatten-class-geometry-JLW.tex`, Section 1
(Theorem `\label{thm:main}`) and Section 6 (`\label{full proof}`, Step III
`\label{finite version}`, Corollary `\label{cor:scale}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_21445

open Finset InnerProductSpace PaperLib TauCeti
open scoped BigOperators ENNReal NNReal InnerProductSpace Matrix

/-! ### 1. Step III: Infinite-Dimensional Sharp Scale Inequality for `S₁(H)` -/

section MainTheorem

private lemma norm_sq_sub_norm_sq_le_of_approx {E : Type*} [NormedAddCommGroup E]
    {a b c d : E} {δ : ℝ} (hδ : 0 < δ) (hac : ‖a - c‖ < δ) (hbd : ‖b - d‖ < δ) :
    ‖a - b‖ ^ 2 ≤ ‖c - d‖ ^ 2 + 4 * δ * ‖c - d‖ + 4 * δ ^ 2 := by
  have hdiff : ‖(a - b) - (c - d)‖ ≤ 2 * δ := by
    calc ‖(a - b) - (c - d)‖
        = ‖(a - c) - (b - d)‖ := by congr 1; abel
      _ ≤ ‖a - c‖ + ‖b - d‖ := norm_sub_le _ _
      _ ≤ δ + δ := by linarith
      _ = 2 * δ := by ring
  have h1 : ‖a - b‖ ≤ ‖c - d‖ + 2 * δ := by
    calc ‖a - b‖
        = ‖(c - d) + ((a - b) - (c - d))‖ := by congr 1; abel
      _ ≤ ‖c - d‖ + ‖(a - b) - (c - d)‖ := norm_add_le _ _
      _ ≤ ‖c - d‖ + 2 * δ := by linarith
  have hsq : ‖a - b‖ ^ 2 ≤ (‖c - d‖ + 2 * δ) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    exact h1
  linarith [show (‖c - d‖ + 2 * δ) ^ 2 = ‖c - d‖ ^ 2 + 4 * δ * ‖c - d‖ + 4 * δ ^ 2 by ring]

private lemma sqrt_expect_sq_le_add_of_le {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hab : ∀ i, a i ≤ b i + δ) :
    √(𝔼 i : ι, a i ^ 2) ≤ √(𝔼 i : ι, b i ^ 2) + δ := by
  have hpt (i : ι) : a i ^ 2 ≤ (b i + δ) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (ha i), abs_of_nonneg (add_nonneg (hb i) hδ)]
    exact hab i
  have hexp : 𝔼 i : ι, a i ^ 2 ≤ (√(𝔼 i : ι, b i ^ 2) + δ) ^ 2 := by
    have h1 : 𝔼 i : ι, a i ^ 2 ≤ 𝔼 i : ι, (b i + δ) ^ 2 :=
      Finset.expect_le_expect fun i _ ↦ hpt i
    have hcs : (𝔼 i : ι, b i) ^ 2 ≤ 𝔼 i : ι, b i ^ 2 := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
      have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      rw [div_pow, div_le_div_iff₀ (sq_pos_of_pos hcard_pos) hcard_pos]
      have hsum_cs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := b)
      simp only [Finset.card_univ] at hsum_cs
      nlinarith
    have hmean_le : 𝔼 i : ι, b i ≤ √(𝔼 i : ι, b i ^ 2) :=
      Real.le_sqrt_of_sq_le hcs
    have hexpand : 𝔼 i : ι, (b i + δ) ^ 2 =
        (𝔼 i : ι, b i ^ 2) + 2 * δ * (𝔼 i : ι, b i) + δ ^ 2 := by
      simp_rw [add_sq]
      rw [Finset.expect_add_distrib, Finset.expect_add_distrib]
      have hmid : 𝔼 i : ι, 2 * b i * δ = 2 * δ * 𝔼 i : ι, b i := by
        have hrew : (fun i : ι ↦ 2 * b i * δ) = (fun i : ι ↦ (2 * δ) * b i) :=
          funext fun i ↦ by ring
        rw [hrew, ← Finset.mul_expect]
      have hconst : 𝔼 _i : ι, δ ^ 2 = δ ^ 2 := by
        rw [Fintype.expect_eq_sum_div_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
      rw [hmid, hconst]
    have hsq_rhs : √(𝔼 i : ι, b i ^ 2) ^ 2 = 𝔼 i : ι, b i ^ 2 :=
      Real.sq_sqrt (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hexp⟩

private lemma fin_l2_triangle {n : ℕ} (a b c : Fin n → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (hc : ∀ j, 0 ≤ c j)
    (hle : ∀ j, a j ≤ b j + c j) :
    √(∑ j : Fin n, a j ^ 2) ≤ √(∑ j : Fin n, b j ^ 2) + √(∑ j : Fin n, c j ^ 2) := by
  have hsum_le : ∑ j : Fin n, a j ^ 2 ≤ ∑ j : Fin n, (b j + c j) ^ 2 := by
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (ha j), abs_of_nonneg (add_nonneg (hb j) (hc j))]
    exact hle j
  have hcs : ∑ j : Fin n, b j * c j ≤ √(∑ j : Fin n, b j ^ 2) * √(∑ j : Fin n, c j ^ 2) := by
    have hcs_sq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) b c
    have hB : 0 ≤ ∑ j : Fin n, b j ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have h1 := Real.le_sqrt_of_sq_le hcs_sq
    rwa [Real.sqrt_mul hB] at h1
  have hexp : ∑ j : Fin n, (b j + c j) ^ 2 =
      (∑ j : Fin n, b j ^ 2) + 2 * (∑ j : Fin n, b j * c j) + (∑ j : Fin n, c j ^ 2) := by
    have h1 : ∀ j : Fin n, (b j + c j) ^ 2 = b j ^ 2 + 2 * (b j * c j) + c j ^ 2 :=
      fun j ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hB_sq : √(∑ j : Fin n, b j ^ 2) ^ 2 = ∑ j : Fin n, b j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hC_sq : √(∑ j : Fin n, c j ^ 2) ^ 2 = ∑ j : Fin n, c j ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith

private lemma sqrt_sum_expect_sq_le_add_of_le {n : ℕ} {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b : Fin n → ι → ℝ) (ha : ∀ j i, 0 ≤ a j i) (hb : ∀ j i, 0 ≤ b j i)
    {δ : ℝ} (hδ : 0 ≤ δ) (hab : ∀ j i, a j i ≤ b j i + δ) :
    √(∑ j : Fin n, 𝔼 i : ι, a j i ^ 2) ≤
      √(∑ j : Fin n, 𝔼 i : ι, b j i ^ 2) + √(n : ℝ) * δ := by
  let sa : Fin n → ℝ := fun j ↦ √(𝔼 i : ι, a j i ^ 2)
  let sb : Fin n → ℝ := fun j ↦ √(𝔼 i : ι, b j i ^ 2)
  let sc : Fin n → ℝ := fun _ ↦ δ
  have htri := fin_l2_triangle sa sb sc (fun _ ↦ Real.sqrt_nonneg _)
    (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ hδ)
    (fun j ↦ sqrt_expect_sq_le_add_of_le (a j) (b j) (ha j) (hb j) hδ (hab j))
  have ha_sq : ∑ j : Fin n, sa j ^ 2 = ∑ j : Fin n, 𝔼 i : ι, a j i ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  have hb_sq : ∑ j : Fin n, sb j ^ 2 = ∑ j : Fin n, 𝔼 i : ι, b j i ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  have hc_norm : √(∑ j : Fin n, sc j ^ 2) = √(n : ℝ) * δ := by
    simp only [sc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq hδ]
  rw [← ha_sq, ← hb_sq, ← hc_norm]
  exact htri

private lemma approx_scale_combine {Lf LfN Rf RfN K rn δ ε : ℝ}
    (hK : 0 ≤ K)
    (h1 : Lf ≤ LfN + rn * (2 * δ))
    (h2 : LfN ≤ K * RfN)
    (h3 : RfN ≤ Rf + 2 * δ)
    (h4 : rn * (2 * δ) + K * (2 * δ) ≤ ε) :
    Lf ≤ K * Rf + ε := by
  nlinarith

private lemma approx_eps_budget {rn K ε : ℝ} (hrn : 0 ≤ rn) (hK : 0 ≤ K) (hε : 0 < ε) :
    0 < ε / (2 * (rn + K + 1)) ∧
      rn * (2 * (ε / (2 * (rn + K + 1)))) + K * (2 * (ε / (2 * (rn + K + 1)))) ≤ ε := by
  have hD_pos : 0 < 2 * (rn + K + 1) := by linarith
  have hδ : 0 < ε / (2 * (rn + K + 1)) := div_pos hε hD_pos
  refine ⟨hδ, ?_⟩
  have h1 :
      rn * (2 * (ε / (2 * (rn + K + 1)))) + K * (2 * (ε / (2 * (rn + K + 1)))) =
        (2 * (rn + K)) * (ε / (2 * (rn + K + 1))) := by ring
  rw [h1]
  have hle : 2 * (rn + K) ≤ 2 * (rn + K + 1) := by linarith
  calc (2 * (rn + K)) * (ε / (2 * (rn + K + 1)))
      ≤ (2 * (rn + K + 1)) * (ε / (2 * (rn + K + 1))) :=
        mul_le_mul_of_nonneg_right hle hδ.le
    _ = ε := mul_div_cancel₀ ε hD_pos.ne'

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma traceClass_matrix_approx_bounds {d : ℕ}
    (ι : EuclideanSpace ℂ (Fin d) →ₗᵢ[ℂ] H)
    (f₁ f₂ : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier)
    (A₁ A₂ : Matrix (Fin d) (Fin d) ℂ) {δ : ℝ}
    (h₁ : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H
      (f₁.1 - (matrixToTraceClass ι A₁).1)).toReal < δ)
    (h₂ : ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H
      (f₂.1 - (matrixToTraceClass ι A₂).1)).toReal < δ) :
    ‖f₁ - f₂‖ ≤ Matrix.schattenNorm 1 (A₁ - A₂) + 2 * δ ∧
      Matrix.schattenNorm 1 (A₁ - A₂) ≤ ‖f₁ - f₂‖ + 2 * δ := by
  have h₁' : ‖f₁ - matrixToTraceClass ι A₁‖ < δ := by
    rwa [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.toContinuousLinearMap_sub]
  have h₂' : ‖f₂ - matrixToTraceClass ι A₂‖ < δ := by
    rwa [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.toContinuousLinearMap_sub]
  have hdiff :
      ‖(f₁ - f₂) - (matrixToTraceClass ι A₁ - matrixToTraceClass ι A₂)‖ ≤ 2 * δ := by
    calc ‖(f₁ - f₂) - (matrixToTraceClass ι A₁ - matrixToTraceClass ι A₂)‖
        = ‖(f₁ - matrixToTraceClass ι A₁) - (f₂ - matrixToTraceClass ι A₂)‖ := by
          congr 1; abel
      _ ≤ ‖f₁ - matrixToTraceClass ι A₁‖ + ‖f₂ - matrixToTraceClass ι A₂‖ :=
          norm_sub_le _ _
      _ ≤ δ + δ := add_le_add h₁'.le h₂'.le
      _ = 2 * δ := by ring
  rw [← matrixToTraceClass_sub] at hdiff
  refine ⟨?_, ?_⟩
  · have htri : ‖f₁ - f₂‖ ≤
        ‖matrixToTraceClass ι (A₁ - A₂)‖ +
          ‖(f₁ - f₂) - matrixToTraceClass ι (A₁ - A₂)‖ := by
      calc ‖f₁ - f₂‖
          = ‖matrixToTraceClass ι (A₁ - A₂) +
              ((f₁ - f₂) - matrixToTraceClass ι (A₁ - A₂))‖ := by
            congr 1; abel
        _ ≤ ‖matrixToTraceClass ι (A₁ - A₂)‖ +
              ‖(f₁ - f₂) - matrixToTraceClass ι (A₁ - A₂)‖ :=
            norm_add_le _ _
    rw [norm_matrixToTraceClass] at htri
    linarith
  · have htri : ‖matrixToTraceClass ι (A₁ - A₂)‖ ≤
        ‖f₁ - f₂‖ +
          ‖(f₁ - f₂) - matrixToTraceClass ι (A₁ - A₂)‖ := by
      calc ‖matrixToTraceClass ι (A₁ - A₂)‖
          = ‖(f₁ - f₂) -
              ((f₁ - f₂) - matrixToTraceClass ι (A₁ - A₂))‖ := by
            congr 1; abel
        _ ≤ ‖f₁ - f₂‖ +
              ‖(f₁ - f₂) - matrixToTraceClass ι (A₁ - A₂)‖ :=
            norm_sub_le _ _
    rw [norm_matrixToTraceClass] at htri
    linarith

/-- **Main Theorem (`\label{thm:main}`, square-root form)**: for every `n : ℕ`, every even
`m ≥ 2` (in particular `m ≥ 4`), and every mapping `f : (Fin n → ZMod m) → S₁(H)`,
`√(∑ j, 𝔼_x ‖f(x + (m/2) e_j) - f(x)‖₁²) ≤ (3 √70 m + 6 √n) √(𝔼_{x,ε} ‖f(x + ε) - f(x)‖₁²)`. -/
theorem schattenTraceClass_sharp_scale_sqrt_le {n m : ℕ} [NeZero m] (_hm : 2 ≤ m)
    (hm_even : Even m)
    (f : (Fin n → ZMod m) → ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier) :
    √(∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
        ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ 2) ≤
      (3 * √70 * (m : ℝ) + 6 * √(n : ℝ)) *
        √(𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hK : 0 ≤ 3 * √70 * (m : ℝ) + 6 * √(n : ℝ) := by positivity
  have hbudget := approx_eps_budget (Real.sqrt_nonneg (n : ℝ)) hK hε
  obtain ⟨d, ι, A, hA⟩ := exists_matrix_approx_gauge_of_finite_traceClass f hbudget.1
  have : Nonempty ({-1, 0, 1} : Finset ℤ) := ⟨⟨0, by simp⟩⟩
  exact approx_scale_combine hK
    (sqrt_sum_expect_sq_le_add_of_le _ _
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ Matrix.schattenNorm_nonneg 1 _) (by positivity)
      (fun j x ↦ (traceClass_matrix_approx_bounds ι _ _ _ _ (hA _) (hA _)).1))
    (finite_dim_matrix_sharp_scale_sqrt_le_of_forall_mem hm_even _ _
      (fun x ↦ Finset.mem_univ x) (fun p ↦ Finset.mem_univ p) A)
    (sqrt_expect_sq_le_add_of_le _ _
      (fun _ ↦ Matrix.schattenNorm_nonneg 1 _) (fun _ ↦ norm_nonneg _) (by positivity)
      (fun p ↦ (traceClass_matrix_approx_bounds ι _ _ _ _ (hA _) (hA _)).2))
    hbudget.2

/-- **Main Theorem**: for every `n ≥ 1`, every even
`m ≥ 4`, and every mapping `f : (Fin n → ZMod m) → S₁(H)`,
`∑ j, 𝔼_x ‖f(x + (m/2) e_j) - f(x)‖₁² ≤ (3 √70 m + 6 √n)² 𝔼_{x,ε} ‖f(x + ε) - f(x)‖₁²`. -/
theorem schattenTraceClass_sharp_scale_sq_le {n m : ℕ} [NeZero m] (_hn : 1 ≤ n) (hm : 4 ≤ m)
    (hm_even : Even m)
    (f : (Fin n → ZMod m) → ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier) :
    ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
        ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ 2 ≤
      (3 * √70 * (m : ℝ) + 6 * √(n : ℝ)) ^ 2 *
        𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2 := by
  have hm2 : 2 ≤ m := by omega
  have hsqrt := schattenTraceClass_sharp_scale_sqrt_le hm2 hm_even f
  set L : ℝ := ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
    ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ 2
  set R : ℝ := 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
    ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2
  set K : ℝ := 3 * √70 * (m : ℝ) + 6 * √(n : ℝ)
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hR_nn : 0 ≤ R := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hK_nn : 0 ≤ K := by positivity
  have hsq : √L ^ 2 ≤ (K * √R) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (mul_nonneg hK_nn (Real.sqrt_nonneg _))]
    exact hsqrt
  rw [Real.sq_sqrt hL_nn, mul_pow, Real.sq_sqrt hR_nn] at hsq
  exact hsq

/-- **Theorem `\label{thm:main}` on `S₁ = B₁(ℓ²(ℕ, ℂ))` (square-root form)**. -/
theorem schattenTraceClass_lp_two_sharp_scale_sqrt_le {n m : ℕ} [NeZero m] (_hn : 1 ≤ n)
    (hm : 4 ≤ m) (hm_even : Even m)
    (f : (Fin n → ZMod m) →
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge
        (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).Carrier) :
    √(∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
        ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ 2) ≤
      (3 * √70 * (m : ℝ) + 6 * √(n : ℝ)) *
        √(𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2) :=
  schattenTraceClass_sharp_scale_sqrt_le (by omega) hm_even f

/-- **Theorem `\label{thm:main}` on `S₁ = B₁(ℓ²(ℕ, ℂ))` (squared form)**. -/
theorem schattenTraceClass_lp_two_sharp_scale_sq_le {n m : ℕ} [NeZero m] (hn : 1 ≤ n) (hm : 4 ≤ m)
    (hm_even : Even m)
    (f : (Fin n → ZMod m) →
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge
        (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).Carrier) :
    ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
        ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ 2 ≤
      (3 * √70 * (m : ℝ) + 6 * √(n : ℝ)) ^ 2 *
        𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2 :=
  schattenTraceClass_sharp_scale_sq_le hn hm hm_even f

end MainTheorem

/-! ### 2. Corollary 6.1: Optimal Scaling Parameter and Necessity Lower Bound -/

section CorollaryScale

/-- Numerical constant estimate `3 √70 + 6 ≤ 32` (`70 < (26 / 3)²`). -/
theorem three_mul_sqrt_seventy_add_six_le : 3 * √70 + 6 ≤ (32 : ℝ) := by
  have h1 : √70 ≤ 26 / 3 := by
    rw [Real.sqrt_le_iff]
    norm_num
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Corollary `\label{cor:scale}`, upper bound (square-root form)**: if `m ≥ √n` is even and
`m ≥ 4`, then every `f : (Fin n → ZMod m) → S₁(H)` satisfies the metric cotype `2` inequality with
constant `32 m`. -/
theorem schattenTraceClass_scale_32_sqrt_le {n m : ℕ} [NeZero m] (hm : 4 ≤ m) (hm_even : Even m)
    (hmn : √(n : ℝ) ≤ (m : ℝ))
    (f : (Fin n → ZMod m) → ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier) :
    √(∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
        ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ 2) ≤
      32 * (m : ℝ) *
        √(𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
          ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2) := by
  have hmain := schattenTraceClass_sharp_scale_sqrt_le (by omega) hm_even f
  have hR_nn : 0 ≤ √(𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
      ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2) := Real.sqrt_nonneg _
  have hconst : 3 * √70 * (m : ℝ) + 6 * √(n : ℝ) ≤ 32 * (m : ℝ) := by
    have h6 : 6 * √(n : ℝ) ≤ 6 * (m : ℝ) := by linarith
    have h32 := three_mul_sqrt_seventy_add_six_le
    nlinarith [show (0 : ℝ) ≤ (m : ℝ) from Nat.cast_nonneg m]
  exact hmain.trans (mul_le_mul_of_nonneg_right hconst hR_nn)

/-- **Corollary `\label{cor:scale}`, upper bound (`Metric.HasMetricCotypeAt`)**: if `1 ≤ n`,
`4 ≤ m`, `Even m`, and `√n ≤ m`, then `S₁(H)` has metric cotype `2` with constant `32` at
`(n, m)`. -/
theorem hasMetricCotypeAt_traceClass_32 {n m : ℕ} (hn : 1 ≤ n) (hm : 4 ≤ m) (hm_even : Even m)
    (hmn : √(n : ℝ) ≤ (m : ℝ)) :
    Metric.HasMetricCotypeAt
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier 2 32 n m := by
  have : NeZero m := ⟨by omega⟩
  refine Metric.HasMetricCotypeAt.mk' hn (by omega) hm_even (by norm_num) (by norm_num) fun f ↦ ?_
  have hsqrt := schattenTraceClass_scale_32_sqrt_le hm hm_even hmn f
  simp only [dist_eq_norm, Real.rpow_two, Metric.metricCotypeAntipodalShift_def]
  set L : ℝ := ∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
    ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ 2
  set R : ℝ := 𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
    ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2
  have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hR_nn : 0 ≤ R := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  have hsq : √L ^ 2 ≤ (32 * (m : ℝ) * √R) ^ 2 := by
    refine sq_le_sq.mpr ?_
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
    exact hsqrt
  rw [Real.sq_sqrt hL_nn] at hsq
  simpa [mul_pow, Real.sq_sqrt hR_nn] using hsq

/-- Existence of an even side length `m ≥ max(4, √n)` with `m ≤ 4 √n` for every `n ≥ 1`. -/
theorem exists_even_scale_le_four_mul_sqrt {n : ℕ} (hn : 1 ≤ n) :
    ∃ m : ℕ, Even m ∧ 4 ≤ m ∧ √(n : ℝ) ≤ (m : ℝ) ∧ (m : ℝ) ≤ 4 * √(n : ℝ) := by
  let k : ℕ := ⌈√(n : ℝ) / 2⌉₊
  let m : ℕ := max 4 (2 * k)
  refine ⟨m, ?_, le_max_left 4 (2 * k), ?_, ?_⟩
  · by_cases h4 : 4 ≤ 2 * k
    · dsimp only [m]; rw [max_eq_right h4]; exact even_two_mul k
    · dsimp only [m]; rw [max_eq_left (by omega)]; decide
  · have hk : √(n : ℝ) / 2 ≤ (k : ℝ) := Nat.le_ceil _
    have hm_ge : (2 * k : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_max_right 4 (2 * k)
    linarith
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    have hsqrt1 : (1 : ℝ) ≤ √(n : ℝ) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt hn1
    by_cases h4 : 4 ≤ 2 * k
    · have hm_eq : (m : ℝ) = 2 * (k : ℝ) := by
        have : m = 2 * k := max_eq_right h4
        exact_mod_cast this
      have hk_lt : (k : ℝ) < √(n : ℝ) / 2 + 1 := Nat.ceil_lt_add_one (by positivity)
      linarith
    · have hm_eq : (m : ℝ) = 4 := by
        have : m = 4 := max_eq_left (by omega)
        exact_mod_cast this
      linarith

/-- `S₁(H)` has metric cotype `2` with constant `32`. -/
theorem hasMetricCotype_traceClass_32 :
    Metric.HasMetricCotype
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier 2 32 := by
  rw [Metric.hasMetricCotype_iff]
  refine ⟨by norm_num, by norm_num, fun n hn ↦ ?_⟩
  obtain ⟨m, hm_even, hm4, hmn, _⟩ := exists_even_scale_le_four_mul_sqrt hn
  exact ⟨m, hasMetricCotypeAt_traceClass_32 hn hm4 hm_even hmn⟩

/-- The optimal metric cotype `2` constant of `S₁(H)` is at most `32`. -/
theorem metricCotypeConst_traceClass_le_32 :
    Metric.metricCotypeConst
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier 2 ≤ 32 :=
  Metric.metricCotypeConst_le (Γ := 32) (by
    simpa using (hasMetricCotype_traceClass_32 (H := H)))

/-- **Optimal sharp metric cotype `2` for `S₁(H)`**: `m₂(S₁(H); n, 32) ≤ ⌊4 √n⌋` for every `n ≥ 1`,
and `Metric.HasSharpMetricCotype S₁(H) 2` holds with `Γ = 32` and `K = 4`. -/
theorem hasSharpMetricCotype_traceClass :
    Metric.HasSharpMetricCotype
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier 2 := by
  rw [Metric.hasSharpMetricCotype_iff]
  refine ⟨by norm_num, 32, by norm_num, 4, by norm_num, fun n hn ↦ ?_⟩
  obtain ⟨m, hm_even, hm4, hmn, hm_le⟩ := exists_even_scale_le_four_mul_sqrt hn
  refine ⟨m, hasMetricCotypeAt_traceClass_32 hn hm4 hm_even hmn, ?_⟩
  have hsqrt_eq : (n : ℝ) ^ (1 / (2 : ℝ)) = √(n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
  rwa [hsqrt_eq]

/-- **Corollary `\label{cor:scale}`, necessity lower bound**:
if `C > 0` and even `l ≥ 4` satisfy the metric cotype `2` inequality with prefactor `C l` on
`S₁ = B₁(ℓ²(ℕ, ℂ))`, then `l ≥ √n / (C √(1 - 3⁻ⁿ)) ≥ √n / C`. -/
theorem schattenTraceClass_lp_two_scale_necessity {n l : ℕ} [NeZero l] (hn : 1 ≤ n) (hl : 4 ≤ l)
    (hl_even : Even l) {C : ℝ} (hC : 0 < C)
    (hineq : ∀ f : (Fin n → ZMod l) →
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge
          (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).Carrier,
      √(∑ j : Fin n, 𝔼 x : Fin n → ZMod l,
          ‖f (x + Pi.single j ((l / 2 : ℕ) : ZMod l)) - f x‖ ^ 2) ≤
        C * (l : ℝ) *
          √(𝔼 p : (Fin n → ZMod l) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
            ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2)) :
    √(n : ℝ) / C ≤ √(n : ℝ) / (C * √(1 - (3 : ℝ)⁻¹ ^ n)) ∧
      √(n : ℝ) / (C * √(1 - (3 : ℝ)⁻¹ ^ n)) ≤ (l : ℝ) := by
  let S₁ := ((OperatorIdealFamily.traceClass ℂ).operatorGauge
    (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).Carrier
  have hmc : Metric.HasMetricCotypeAt S₁ 2 C n l := by
    refine Metric.HasMetricCotypeAt.mk' hn (by omega) hl_even (by norm_num) hC.le fun f ↦ ?_
    have hs := hineq f
    simp only [dist_eq_norm, Real.rpow_two, Metric.metricCotypeAntipodalShift_def]
    set L : ℝ := ∑ j : Fin n, 𝔼 x : Fin n → ZMod l,
      ‖f (x + Pi.single j ((l / 2 : ℕ) : ZMod l)) - f x‖ ^ 2
    set R : ℝ := 𝔼 p : (Fin n → ZMod l) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
      ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    have hR_nn : 0 ≤ R := Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
    have hsq : √L ^ 2 ≤ (C * (l : ℝ) * √R) ^ 2 := by
      refine sq_le_sq.mpr ?_
      rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity)]
      exact hs
    rw [Real.sq_sqrt hL_nn] at hsq
    simpa [mul_pow, Real.sq_sqrt hR_nn] using hsq
  have hdist : ∃ a b : S₁, 0 < dist a b := by
    obtain ⟨_, _, _, _, e₀, e₁, _, _, _, _, _, _, hdist2⟩ :=
      exists_noncommuting_traceClass_lp_two
    refine ⟨rankOneTraceClass e₀ e₀, rankOneTraceClass e₁ e₁, ?_⟩
    rw [dist_eq_norm, hdist2]
    norm_num
  have hsharp_lb := hmc.rpow_div_mul_le_of_exists_dist_pos hdist
  have hsqrt_n : (n : ℝ) ^ (1 / (2 : ℝ)) = √(n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
  have hsqrt_fac : (1 - (3 : ℝ)⁻¹ ^ n) ^ (1 / (2 : ℝ)) = √(1 - (3 : ℝ)⁻¹ ^ n) :=
    (Real.sqrt_eq_rpow _).symm
  rw [hsqrt_n, hsqrt_fac] at hsharp_lb
  have hfac_pos : 0 < 1 - (3 : ℝ)⁻¹ ^ n :=
    sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hn))
  have hfac_lt_one : 1 - (3 : ℝ)⁻¹ ^ n < 1 := by
    have : (0 : ℝ) < (3 : ℝ)⁻¹ ^ n := by positivity
    linarith
  have hsqrt_fac_pos : 0 < √(1 - (3 : ℝ)⁻¹ ^ n) := Real.sqrt_pos.2 hfac_pos
  have hsqrt_fac_le_one : √(1 - (3 : ℝ)⁻¹ ^ n) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one, by linarith⟩
  refine ⟨?_, hsharp_lb⟩
  exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _)
    (mul_pos hC hsqrt_fac_pos)
    (mul_le_of_le_one_right hC.le hsqrt_fac_le_one)

/-- **Optimal two-sided scaling bounds (`√n / 32 ≤ m₂(S₁; n, 32) ≤ 4 √n`)** for `S₁ = B₁(ℓ²(ℕ, ℂ))`
and every `n ≥ 1`. -/
theorem metricCotypeScale_traceClass_lp_two_bounds {n : ℕ} (hn : 1 ≤ n) :
    let S₁ := ((OperatorIdealFamily.traceClass ℂ).operatorGauge
      (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).Carrier
    (⌈√(n : ℝ) / 32⌉₊ : ℕ∞) ≤ Metric.metricCotypeScale S₁ 2 n 32 ∧
      Metric.metricCotypeScale S₁ 2 n 32 ≤ ⌊4 * √(n : ℝ)⌋₊ := by
  intro S₁
  have hdist : ∃ a b : S₁, 0 < dist a b := by
    obtain ⟨_, _, _, _, e₀, e₁, _, _, _, _, _, _, hdist2⟩ :=
      exists_noncommuting_traceClass_lp_two
    refine ⟨rankOneTraceClass e₀ e₀, rankOneTraceClass e₁ e₁, ?_⟩
    rw [dist_eq_norm, hdist2]
    norm_num
  have hlb := Metric.ceil_rpow_div_le_metricCotypeScale_of_exists_dist_pos
    (q := 2) (n := n) (Γ := 32) hdist
  have hsqrt_n : (n : ℝ) ^ (1 / (2 : ℝ)) = √(n : ℝ) := (Real.sqrt_eq_rpow (n : ℝ)).symm
  rw [hsqrt_n] at hlb
  refine ⟨hlb, ?_⟩
  obtain ⟨m, hm_even, hm4, hmn, hm_le⟩ := exists_even_scale_le_four_mul_sqrt hn
  exact (Metric.metricCotypeScale_le (hasMetricCotypeAt_traceClass_32 hn hm4 hm_even hmn)).trans
    (Nat.cast_le.2 (Nat.le_floor hm_le))

/-! ### 3. Explicit Orthogonal Rank-One Projection Witness from Corollary 6.1 -/

private lemma zmod_half_ne_zero_of_even {m : ℕ} (hm : 2 ≤ m) (hm_even : Even m) :
    ((m / 2 : ℕ) : ZMod m) ≠ 0 := by
  obtain ⟨k, rfl⟩ := hm_even
  have hk_pos : 0 < k := by omega
  have hhalf : (k + k) / 2 = k := by omega
  rw [hhalf, ne_eq, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt hk_pos (by omega)

private lemma intCast_ternary_eq_zero_iff_of_two_le {m : ℕ} (hm : 2 ≤ m)
    (c : ({-1, 0, 1} : Finset ℤ)) : ((c : ℤ) : ZMod m) = 0 ↔ (c : ℤ) = 0 := by
  rcases c with ⟨c, hc⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · constructor
    · intro h
      have h1 : ((1 : ℕ) : ZMod m) = 0 := by
        calc ((1 : ℕ) : ZMod m) = -((-1 : ℤ) : ZMod m) := by norm_num
          _ = 0 := by rw [h, neg_zero]
      rw [ZMod.natCast_eq_zero_iff] at h1
      exact absurd h1 (Nat.not_dvd_of_pos_of_lt one_pos (by omega))
    · intro h; norm_num at h
  · simp
  · constructor
    · intro h
      have h1 : ((1 : ℕ) : ZMod m) = 0 := by simpa using h
      rw [ZMod.natCast_eq_zero_iff] at h1
      exact absurd h1 (Nat.not_dvd_of_pos_of_lt one_pos (by omega))
    · intro h; norm_num at h

/-- **Explicit rank-one projection witness (`\label{cor:scale}` proof)**: assigning mutually
orthogonal unit rank-one projections `f(x) = rankOneTraceClass (u x) (u x)` on `ℓ²(ℕ, ℂ)` to the
points of `(Fin n → ZMod m)` (`Even m`, `4 ≤ m`) yields exact trace distance `2` between distinct
points, long-shift squared sum `4 n`, and ternary-shift squared expectation `4 (1 - 3⁻ⁿ)`. -/
theorem rankOneProjectionFamily_torus_identities {n m : ℕ} (hm : 4 ≤ m) (hm_even : Even m) :
    have : NeZero m := ⟨by omega⟩
    ∃ f : (Fin n → ZMod m) →
        ((OperatorIdealFamily.traceClass ℂ).operatorGauge
          (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).Carrier,
      (∀ x y : Fin n → ZMod m, x ≠ y → ‖f x - f y‖ = 2) ∧
      (∑ j : Fin n, 𝔼 x : Fin n → ZMod m,
        ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ 2 = 4 * (n : ℝ)) ∧
      (𝔼 p : (Fin n → ZMod m) × (Fin n → ({-1, 0, 1} : Finset ℤ)),
        ‖f (Metric.metricCotypeTernaryShift p.1 p.2) - f p.1‖ ^ 2 =
          4 * (1 - (3 : ℝ)⁻¹ ^ n)) := by
  have hm_nz : NeZero m := ⟨by omega⟩
  obtain ⟨u, hu⟩ := exists_orthonormal_family_lp_two (α := Fin n → ZMod m)
  let f : (Fin n → ZMod m) →
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge
        (lp (fun _ : ℕ ↦ ℂ) 2) (lp (fun _ : ℕ ↦ ℂ) 2)).Carrier :=
    fun x ↦ rankOneTraceClass (u x) (u x)
  have hdist2 (x y : Fin n → ZMod m) (hxy : x ≠ y) : ‖f x - f y‖ = 2 :=
    norm_rankOneTraceClass_sub_self_eq_two (hu.1 x) (hu.1 y) (hu.2 hxy)
  have hshift_eq (s : Fin n → ZMod m) (hs : s ≠ 0) :
      𝔼 x : Fin n → ZMod m, ‖f (x + s) - f x‖ ^ 2 = 4 := by
    have hpt (x : Fin n → ZMod m) : ‖f (x + s) - f x‖ ^ 2 = 4 := by
      have hne : x + s ≠ x := fun h ↦ hs (by simpa using h)
      rw [hdist2 (x + s) x hne]
      norm_num
    simp [hpt]
  refine ⟨f, hdist2, ?_, ?_⟩
  · have hcoord (j : Fin n) :
        𝔼 x : Fin n → ZMod m, ‖f (x + Pi.single j ((m / 2 : ℕ) : ZMod m)) - f x‖ ^ 2 = 4 := by
      refine hshift_eq _ fun h ↦ zmod_half_ne_zero_of_even (by omega) hm_even ?_
      simpa using congrFun h j
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  · rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_comm]
    let ε₀ : Fin n → ({-1, 0, 1} : Finset ℤ) := fun _ ↦ ⟨0, by simp⟩
    have hinner (ε : Fin n → ({-1, 0, 1} : Finset ℤ)) :
        𝔼 x : Fin n → ZMod m, ‖f (Metric.metricCotypeTernaryShift x ε) - f x‖ ^ 2 =
          if ε = ε₀ then 0 else 4 := by
      let s : Fin n → ZMod m := fun j ↦ ((ε j : ℤ) : ZMod m)
      have hsh (x : Fin n → ZMod m) : Metric.metricCotypeTernaryShift x ε = x + s := by
        rw [Metric.metricCotypeTernaryShift_def]
        rfl
      simp_rw [hsh]
      by_cases hε : ε = ε₀
      · subst hε
        have hs0 : s = 0 := funext fun j ↦ by simp [s, ε₀]
        simp [hs0]
      · have hs_ne : s ≠ 0 := fun hs0 ↦ hε <| funext fun j ↦ by
          have hj : ((ε j : ℤ) : ZMod m) = 0 := congrFun hs0 j
          exact Subtype.ext ((intCast_ternary_eq_zero_iff_of_two_le (by omega) (ε j)).1 hj)
        simp only [hε, ↓reduceIte]
        exact hshift_eq s hs_ne
    simp_rw [hinner, Fintype.expect_eq_sum_div_card]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ε₀)]
    simp only [↓reduceIte, zero_add]
    have hcard : Fintype.card (Fin n → ({-1, 0, 1} : Finset ℤ)) = 3 ^ n := by
      have hc : ({-1, 0, 1} : Finset ℤ).card = 3 := by decide
      rw [Fintype.card_fun, Fintype.card_coe, hc, Fintype.card_fin]
    have hsum_erase :
        ∑ ε ∈ Finset.univ.erase ε₀, (if ε = ε₀ then (0 : ℝ) else 4) =
          (((3 ^ n - 1 : ℕ) : ℝ)) * 4 := by
      have hcongr :
          ∑ ε ∈ Finset.univ.erase ε₀, (if ε = ε₀ then (0 : ℝ) else 4) =
            ∑ _ε ∈ Finset.univ.erase ε₀, (4 : ℝ) :=
        Finset.sum_congr rfl fun ε hε ↦ by simp only [(Finset.mem_erase.1 hε).1, ↓reduceIte]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ ε₀),
        Finset.card_univ, hcard, nsmul_eq_mul]
    rw [hsum_erase, hcard, Nat.cast_pow, Nat.cast_ofNat]
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
    have hpow_ge : 1 ≤ 3 ^ n := Nat.one_le_pow n 3 (by norm_num)
    rw [Nat.cast_sub hpow_ge, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hfrac : ((3 : ℝ) ^ n - 1) / (3 : ℝ) ^ n = 1 - (3 : ℝ)⁻¹ ^ n := by
      rw [inv_pow, sub_div, div_self h3pos.ne', one_div]
    calc (((3 : ℝ) ^ n - 1) * 4) / (3 : ℝ) ^ n
        = 4 * (((3 : ℝ) ^ n - 1) / (3 : ℝ) ^ n) := by ring
      _ = 4 * (1 - (3 : ℝ)⁻¹ ^ n) := by rw [hfrac]

end CorollaryScale

end Papers.arxiv_2610_21445
