module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Bickford, "$\varrho$: The Self-Referential Fixed Point of the Complex Exponential",
arXiv:2606.01668v1 (2026-06-01), https://arxiv.org/abs/2606.01668v1.
Original paper copyright (c) 2026 Michael Bickford, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2606_01668.OctonionicSphere
public import Papers.arxiv_2606_01668.TransposeAndHyperop

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Errata Witnesses and Sharp Repaired Statements

Formal counterexample witnesses on genuine canonical carriers (with all standing assumptions
satisfied) and sharp repaired theorems for the six statement discrepancies identified in Michael
Bickford, *$\varrho$: The Self-Referential Fixed Point of the Complex Exponential*
(`arXiv:2606.01668`, https://arxiv.org/abs/2606.01668,
`varrho-paper-draft.tex`).

## Main declarations

1. **Numerical precision in `thm:existence` (`L98–100, L117`)**:
   `Papers.arxiv_2606_01668.erratum_existence_approx` (combining
   `Papers.arxiv_2606_01668.paper_approx_discrepancy` with certified 14-digit bounds).
2. **Fixed-point index range of $T_\varrho$ (Section 5 Properties, `L205`)**:
   `Papers.arxiv_2606_01668.erratum_transpose_fixed_pt_k_two` (`k = 2` counterexample +
   `k ∈ {-1, 0, 1}` repair).
3. **Global vs. local divergence of $\exp^n$ (Corollary 3, Section 7, `L266`)**:
   `Papers.arxiv_2606_01668.erratum_exp_global_divergence` (`ϱ + 2πi` counterexample + local
   neighborhood repair).
4. **Rounded vs. truncated prefix of $\Re(\varrho)\,\pi$ (`thm:gap`, `L322`)**:
   `Papers.arxiv_2606_01668.erratum_gap_rounding_vs_truncation`
   (`0.9994395 < Re(ϱ) * π < 0.99943965 < 0.99944`).
5. **Subleading asymptotic term of $E_n$ (`thm:spectrum`, `L343`, and Open Question 3, `L486`)**:
   `Papers.arxiv_2606_01668.erratum_spectrum_subleading_term` (`2πn < E_n` and `E_n - 2πn → 0`,
   plus unconditional existence and uniqueness for every `n ≥ 1`).
6. **Genericity vs. Cayley condition for maximal octonionic associator (Corollary 6, Section 11,
   `L386, L390`)**:
   `Papers.arxiv_2606_01668.erratum_octonion_orthogonal_generic_associator`,
   `Papers.arxiv_2606_01668.erratum_octonion_orthogonal_family`.

## Source correspondence

- `thm:existence` (`L98–100, L117`): `Papers.arxiv_2606_01668.erratum_existence_approx`.
- Section 5 Properties (`L205`): `Papers.arxiv_2606_01668.erratum_transpose_fixed_pt_k_two`.
- Section 7 Corollary 3 (`L266`): `Papers.arxiv_2606_01668.erratum_exp_global_divergence`.
- Section 9 `thm:gap` (`L322`): `Papers.arxiv_2606_01668.erratum_gap_rounding_vs_truncation`.
- Section 10 `thm:spectrum` (`L343`, `L486`):
  `Papers.arxiv_2606_01668.erratum_spectrum_subleading_term`.
- Section 11 Corollary 6 (`L386, L390`):
  `Papers.arxiv_2606_01668.erratum_octonion_orthogonal_generic_associator`,
  `Papers.arxiv_2606_01668.erratum_octonion_orthogonal_family`.
-/

@[expose] public section

namespace Papers.arxiv_2606_01668

section ComplexErrata

open Complex Filter
open scoped InnerProductSpace Topology

/-- **Erratum 1 (`thm:existence`, `L98–100, L117`)**: the printed approximation
`0.31813150520473746 + 1.3372357014306598 * I` and modulus `1.374557010743673` lie strictly below
the certified root `varrho` and yield `‖exp z - z‖ > 10⁻¹⁴`, repaired by the certified 14-digit
enclosures. -/
theorem erratum_existence_approx :
    let z : ℂ := ⟨31813150520473746 / 10 ^ 17, 13372357014306598 / 10 ^ 16⟩
    (z.re < varrho.re ∧ z.im < varrho.im ∧
      (1374557010743673 / 10 ^ 15 : ℝ) < ‖varrho‖ ∧ (1 / 10 ^ 14 : ℝ) < ‖exp z - z‖) ∧
      ((0.31813150520476 : ℝ) < varrho.re ∧ varrho.re < (0.31813150520477 : ℝ) ∧
       (1.33723570143068 : ℝ) < varrho.im ∧ varrho.im < (1.33723570143069 : ℝ) ∧
       (1.37455701074370 : ℝ) < ‖varrho‖ ∧ ‖varrho‖ < (1.37455701074372 : ℝ)) :=
  ⟨paper_approx_discrepancy, varrho_re_gt_d14, varrho_re_lt_d14, varrho_im_gt_d14,
    varrho_im_lt_d14, norm_varrho_gt_d14, norm_varrho_lt_d14⟩

/-- **Erratum 2 (Section 5 Properties, `L205`)**: at `k = 2`,
`w₂ = exp (2 * π * I * 2 / (varrho - 1))` lies in `slitPlane` and satisfies `w₂ ^ varrho ≠ w₂`;
repaired characterization restricts `k` to `{-1, 0, 1}`. -/
theorem erratum_transpose_fixed_pt_k_two :
    (let w₂ := exp (2 * Real.pi * I * 2 / (varrho - 1));
      w₂ ∈ slitPlane ∧ ‖w₂ ^ varrho‖ < ‖w₂‖ ∧ w₂ ^ varrho ≠ w₂) ∧
      (∀ w : ℂ, w ≠ 0 → (w ^ varrho = w ↔ ∃ k : ℤ, (k = -1 ∨ k = 0 ∨ k = 1) ∧
        w = exp (2 * Real.pi * I * k / (varrho - 1)))) :=
  ⟨cpow_varrho_k_two_counterexample, fun _ hw ↦ cpow_varrho_eq_self_iff hw⟩

/-- **Erratum 3 (Corollary 3, Section 7, `L266`)**: `varrho + 2 * π * I ≠ varrho` maps directly
to `varrho` under every positive iterate of `Complex.exp` (contradicting global divergence for all
`z ≠ varrho`); repaired local escape holds on a neighborhood of `varrho`. -/
theorem erratum_exp_global_divergence :
    (varrho + 2 * Real.pi * I ≠ varrho ∧
      (∀ n : ℕ, 1 ≤ n → exp^[n] (varrho + 2 * Real.pi * I) = varrho) ∧
      varrho + 2 * Real.pi * I ∈ Dynamics.attractingBasin exp varrho) ∧
      (∃ r > 0, ∀ z ∈ Metric.ball varrho r, z ≠ varrho →
        ∃ n : ℕ, exp^[n] z ∉ Metric.ball varrho r) :=
  ⟨exp_iterate_varrho_add_two_pi_I, exists_ball_exp_escape_varrho⟩

/-- **Erratum 4 (Section 9 `thm:gap`, `L322`)**: the reported decimal `0.99944...` is rounded to
5 places rather than truncated; in fact `0.9994395 < Re(ϱ) * π < 0.99943965 < 0.99944`
(with `0.0005603 < 1 - Re(ϱ) * π < 0.00056045`). -/
theorem erratum_gap_rounding_vs_truncation :
    (0.9994395 : ℝ) < varrho.re * Real.pi ∧
      varrho.re * Real.pi < (0.99943965 : ℝ) ∧
      varrho.re * Real.pi < (0.99944 : ℝ) ∧
      (0.0005603 : ℝ) < 1 - varrho.re * Real.pi ∧
      1 - varrho.re * Real.pi < (0.00056045 : ℝ) := by
  have hmul : varrho.re * Real.pi < (0.31813150520477 : ℝ) * 3.14159265358979323847 :=
    mul_lt_mul varrho_re_lt_d14 Real.pi_lt_d20.le Real.pi_pos (by norm_num)
  have hlt65 : varrho.re * Real.pi < (0.99943965 : ℝ) :=
    hmul.trans (by norm_num)
  exact ⟨varrho_re_mul_pi_bounds.1, hlt65, hlt65.trans (by norm_num), varrho_gap_bounds.1,
    varrho_gap_bounds.2⟩

/-- **Erratum 5 (Section 10 `thm:spectrum`, `L343`, and Open Question 3, `L486`)**: for every
`n ≥ 1`, the principal-strip solution `spectrumSol n` exists uniquely, satisfies
`2 * π * n < ‖exp (spectrumSol n)‖` strictly, and obeys `‖exp (spectrumSol n)‖ - 2 * π * n → 0`
(refuting the negative subleading term `Eₙ ≈ 2πn - 0.92`). -/
theorem erratum_spectrum_subleading_term :
    (∀ n : ℕ, 1 ≤ n → ∃! z : ℂ, 0 < z.im ∧ z.im < Real.pi ∧ spectrumEq n z) ∧
      (∀ n : ℕ, 1 ≤ n → 2 * Real.pi * n < ‖exp (spectrumSol n)‖) ∧
      Tendsto (fun n : ℕ ↦ ‖exp (spectrumSol n)‖ - 2 * Real.pi * n) atTop (𝓝 0) :=
  ⟨fun _ hn ↦ existsUnique_spectrumEq_in_strip hn,
    fun _ hn ↦ two_pi_mul_lt_norm_exp_spectrumSol hn,
    tendsto_norm_exp_spectrumSol_sub⟩

end ComplexErrata

section OctonionErrata

open TauCeti TauCeti.CayleyDickson TauCeti.DivisionOctonionReal
open Octonion.SphericalGeometry Octonion.TwistAngle
open scoped InnerProductSpace Topology

/-- **Erratum 6a (Corollary 6, Section 11, `L386, L390`)**: concrete pairwise orthogonal,
non-associative unit triple `(U, V, W)` on `S^6` (`U = i`, `V = j`, `W = (k + ℓ) / √2`) whose
associator norm equals `√2 < 2` (hence `‖[ϱ_U, ϱ_V, ϱ_W]‖ = √2 * Im(ϱ)^3 < 2 * Im(ϱ)^3`),
showing that pairwise orthogonality plus non-associativity does not force maximal associator
magnitude `2 * Im(ϱ)^3`, paired with the sharp Cayley-locus characterization. -/
theorem erratum_octonion_orthogonal_generic_associator :
    let U : imaginary ℝ := stdImI
    let V : imaginary ℝ := stdImJ
    let W : imaginary ℝ := (Real.sqrt 2)⁻¹ • (imaginaryCross stdImI stdImJ + stdDoublingUnit)
    (‖U‖ = 1 ∧ ‖V‖ = 1 ∧ ‖W‖ = 1 ∧
      ⟪U, V⟫_ℝ = 0 ∧ ⟪U, W⟫_ℝ = 0 ∧ ⟪V, W⟫_ℝ = 0 ∧
      associatorImag U V W ≠ 0 ∧
      ‖associatorImag U V W‖ = Real.sqrt 2 ∧
      ‖associatorImag U V W‖ < 2 ∧
      ‖associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W)‖ =
        Real.sqrt 2 * varrho.im ^ 3 ∧
      ‖associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W)‖ <
        2 * varrho.im ^ 3) ∧
      (∀ A B C : imaginary ℝ, ‖A‖ = 1 → ‖B‖ = 1 → ‖C‖ = 1 →
        ⟪A, B⟫_ℝ = 0 → ⟪A, C⟫_ℝ = 0 → ⟪B, C⟫_ℝ = 0 →
        (‖associator (varrhoSpherePt A) (varrhoSpherePt B) (varrhoSpherePt C)‖ =
          2 * varrho.im ^ 3 ↔ C ∈ (quatSubalgebraImag A B)ᗮ)) := by
  intro U V W
  obtain ⟨hi, hj, hl, hij, hil, hjl, _, _, _, _, _⟩ := stdCayleyTriple_invariants
  obtain ⟨hk_norm, hI4_k, _, _, _⟩ := stdAssociativeTriple_invariants
  have hik : ⟪stdImI, imaginaryCross stdImI stdImJ⟫_ℝ = 0 :=
    inner_self_imaginaryCross_left stdImI stdImJ
  have hjk : ⟪stdImJ, imaginaryCross stdImI stdImJ⟫_ℝ = 0 :=
    inner_self_imaginaryCross_right stdImI stdImJ
  have hkl : ⟪imaginaryCross stdImI stdImJ, stdDoublingUnit⟫_ℝ = 0 := by
    rw [← scalarThreeForm_def]
    exact stdCayleyTriple_invariants.2.2.2.2.2.2.1
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsum_sq : ‖imaginaryCross stdImI stdImJ + stdDoublingUnit‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, hk_norm, hl, hkl]
    norm_num
  have hsum_norm : ‖imaginaryCross stdImI stdImJ + stdDoublingUnit‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (imaginaryCross stdImI stdImJ + stdDoublingUnit)), hsum_sq]
  have hW_norm : ‖W‖ = 1 := by
    dsimp only [W]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsqrt2_pos.le), hsum_norm,
      inv_mul_cancel₀ hsqrt2_pos.ne']
  have hUW : ⟪U, W⟫_ℝ = 0 := by
    dsimp only [U, W]
    rw [real_inner_smul_right, inner_add_right, hik, hil, add_zero, mul_zero]
  have hVW : ⟪V, W⟫_ℝ = 0 := by
    dsimp only [V, W]
    rw [real_inner_smul_right, inner_add_right, hjk, hjl, add_zero, mul_zero]
  have hI4_W : scalarThreeForm U V W = (Real.sqrt 2)⁻¹ := by
    dsimp only [U, V, W]
    rw [scalarThreeForm_smul_right, scalarThreeForm_add_right, hI4_k,
      stdCayleyTriple_invariants.2.2.2.2.2.2.1, add_zero, mul_one]
  have hassoc_norm : ‖associatorImag U V W‖ = Real.sqrt 2 := by
    rw [norm_associatorImag_of_pairwise_orthogonal hi hj hW_norm hij hUW hVW, hI4_W, inv_pow,
      Real.sq_sqrt zero_le_two]
    have hhalf : (1 - (2 : ℝ)⁻¹ : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    rw [hhalf]
    have hsq : (2 * Real.sqrt (2⁻¹ : ℝ)) ^ 2 = (Real.sqrt 2) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt zero_le_two]
      norm_num
    exact (sq_eq_sq₀ (by positivity) hsqrt2_pos.le).mp hsq
  have hassoc_ne : associatorImag U V W ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hassoc_norm
    linarith
  have hsqrt_lt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' zero_lt_two]
    norm_num
  have hassoc_lt2 : ‖associatorImag U V W‖ < 2 := hassoc_norm.trans_lt hsqrt_lt2
  have him3_pos : 0 < varrho.im ^ 3 := pow_pos varrho_im_pos 3
  have hsph_norm :
      ‖associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W)‖ =
        Real.sqrt 2 * varrho.im ^ 3 := by
    rw [norm_associator_varrhoSpherePt, hassoc_norm, mul_comm]
  have hsph_lt :
      ‖associator (varrhoSpherePt U) (varrhoSpherePt V) (varrhoSpherePt W)‖ <
        2 * varrho.im ^ 3 := by
    rw [hsph_norm]
    exact mul_lt_mul_of_pos_right hsqrt_lt2 him3_pos
  exact ⟨⟨hi, hj, hW_norm, hij, hUW, hVW, hassoc_ne, hassoc_norm, hassoc_lt2, hsph_norm, hsph_lt⟩,
    fun A B C hA hB hC hAB hAC hBC ↦
      norm_associator_varrhoSpherePt_eq_two_mul_iff hA hB hC hAB hAC hBC⟩

/-- **Erratum 6b (1-parameter family inside `{i, j}ᗮ ∩ S^6`)**: for every `t : ℝ`,
`W(t) := cos t • ℓ + sin t • (i × j)` is a unit vector orthogonal to both `stdImI` and `stdImJ`,
yet `‖[ϱ_i, ϱ_j, ϱ_{W(t)}]‖ = 2 * |cos t| * Im(ϱ)^3`, so the maximal value `2 * Im(ϱ)^3` is
attained only on the measure-zero Cayley locus `sin t = 0` (`cos t = ±1`), while strictly smaller
for every generic point with `sin t ≠ 0` (and still non-associative whenever `cos t ≠ 0`). -/
theorem erratum_octonion_orthogonal_family (t : ℝ) :
    let W : imaginary ℝ :=
      Real.cos t • stdDoublingUnit + Real.sin t • imaginaryCross stdImI stdImJ
    ‖W‖ = 1 ∧ ⟪stdImI, W⟫_ℝ = 0 ∧ ⟪stdImJ, W⟫_ℝ = 0 ∧
      ‖associator (varrhoSpherePt stdImI) (varrhoSpherePt stdImJ) (varrhoSpherePt W)‖ =
        2 * |Real.cos t| * varrho.im ^ 3 ∧
      (‖associator (varrhoSpherePt stdImI) (varrhoSpherePt stdImJ) (varrhoSpherePt W)‖ =
        2 * varrho.im ^ 3 ↔ Real.sin t = 0) := by
  intro W
  obtain ⟨hi, hj, hl, hij, hil, hjl, _, _, _, _, _⟩ := stdCayleyTriple_invariants
  obtain ⟨hk_norm, hI4_k, _, _, _⟩ := stdAssociativeTriple_invariants
  have hik : ⟪stdImI, imaginaryCross stdImI stdImJ⟫_ℝ = 0 :=
    inner_self_imaginaryCross_left stdImI stdImJ
  have hjk : ⟪stdImJ, imaginaryCross stdImI stdImJ⟫_ℝ = 0 :=
    inner_self_imaginaryCross_right stdImI stdImJ
  have hkl : ⟪imaginaryCross stdImI stdImJ, stdDoublingUnit⟫_ℝ = 0 := by
    rw [← scalarThreeForm_def]
    exact stdCayleyTriple_invariants.2.2.2.2.2.2.1
  have hlk : ⟪stdDoublingUnit, imaginaryCross stdImI stdImJ⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact hkl
  have hW_norm : ‖W‖ = 1 := by
    have hsq : ‖W‖ ^ 2 = 1 ^ 2 := by
      dsimp only [W]
      rw [norm_add_sq_real, norm_smul, norm_smul, hl, hk_norm, mul_one, mul_one,
        Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, hlk, mul_zero, mul_zero, mul_zero, add_zero, one_pow]
      exact Real.cos_sq_add_sin_sq t
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hUW : ⟪stdImI, W⟫_ℝ = 0 := by
    dsimp only [W]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hil, hik]
    ring
  have hVW : ⟪stdImJ, W⟫_ℝ = 0 := by
    dsimp only [W]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hjl, hjk]
    ring
  have hI4_W : scalarThreeForm stdImI stdImJ W = Real.sin t := by
    dsimp only [W]
    rw [scalarThreeForm_add_right, scalarThreeForm_smul_right, scalarThreeForm_smul_right,
      stdCayleyTriple_invariants.2.2.2.2.2.2.1, hI4_k]
    ring
  have hassoc :
      ‖associatorImag stdImI stdImJ W‖ = 2 * |Real.cos t| := by
    have htrig : 1 - Real.sin t ^ 2 = Real.cos t ^ 2 :=
      (eq_sub_of_add_eq' (Real.sin_sq_add_cos_sq t)).symm
    rw [norm_associatorImag_of_pairwise_orthogonal hi hj hW_norm hij hUW hVW, hI4_W,
      htrig, Real.sqrt_sq_eq_abs]
  have hsph :
      ‖associator (varrhoSpherePt stdImI) (varrhoSpherePt stdImJ) (varrhoSpherePt W)‖ =
        2 * |Real.cos t| * varrho.im ^ 3 := by
    rw [norm_associator_varrhoSpherePt, hassoc]
    ring
  have him3_ne : (2 * varrho.im ^ 3 : ℝ) ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero 3 varrho_im_pos.ne')
  refine ⟨hW_norm, hUW, hVW, hsph, ?_⟩
  have hiff :
      2 * |Real.cos t| * varrho.im ^ 3 = 2 * varrho.im ^ 3 ↔ |Real.cos t| = 1 := by
    constructor
    · intro h
      exact mul_right_cancel₀ him3_ne (by linarith)
    · intro h
      rw [h]
      ring
  rw [hsph, hiff]
  constructor
  · intro hcos
    have hcos_sq : Real.cos t ^ 2 = 1 := by
      rw [← sq_abs, hcos, one_pow]
    have hsin : Real.sin t ^ 2 = 0 := by linarith [Real.sin_sq_add_cos_sq t]
    exact sq_eq_zero_iff.mp hsin
  · intro hsin
    have hsin0 : Real.sin t ^ 2 = 0 := by rw [hsin, zero_pow two_ne_zero]
    have hcos_sq : Real.cos t ^ 2 = 1 := by linarith [Real.sin_sq_add_cos_sq t]
    have habs_sq : |Real.cos t| ^ 2 = 1 ^ 2 := by rw [sq_abs, hcos_sq, one_pow]
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp habs_sq

end OctonionErrata

end Papers.arxiv_2606_01668

end
