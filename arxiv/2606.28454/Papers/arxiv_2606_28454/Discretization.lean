module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marouan Mizmizi, Sanzhar Yergaliev, "From
   Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight Near-Field MIMO",
   arXiv:2606.28454 (v1), https://arxiv.org/abs/2606.28454. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28454.ClosedForm
public import Papers.arxiv_2606_28454.Eigenbound
public import Papers.arxiv_2606_28454.Model
public import Papers.arxiv_2606_28454.Oscillatory

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Array Discretization, Nyquist Sampling, and Grating Foci

Formalization under standard Lean axioms of Proposition 1(a) (`prop:amplitude`), Eqs.
`eq:gfoc-sum` and `eq:gff-sum`, and Proposition S1 (`prop:sampling`) of Marouan Mizmizi and
Sanzhar Yergaliev, *From Focusing to Con-Focusing: Optimal Power Transfer in Line-of-Sight
Near-Field MIMO* (`arXiv:2606.28454v1`).

## Source correspondence

- `main.tex`, Section III.C (`eq:gfoc-sum`, `eq:gff-sum`, `prop:amplitude`(a)):
  `discreteFocusingField`, `discreteFocusingGain`, `discreteSteeringField`, `discreteSteeringGain`,
  `NyquistSampled`.
- `supplementary.tex`, Appendix C (`prop:sampling`): `nyquistSampled_iff_spacing`,
  `nyquistSampled_equal_iff`, `nyquistSampled_of_half_wavelength`,
  `abs_discreteFocusingGain_sub_continuous_le`, `abs_discreteSteeringGain_sub_continuous_le`,
  `rel_discreteFocusingGain_sub_continuous_le`, `rel_discreteSteeringGain_sub_continuous_le`,
  `exists_grating_focus_of_violated_nyquist`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_28454

/-! ### Part 1: Discrete Focusing and Steering Sums (`eq:gfoc-sum`, `eq:gff-sum`) -/

private lemma norm_exp_neg_I_real (θ : ℝ) : ‖Complex.exp (-Complex.I * (θ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (θ : ℂ) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring]
  exact Complex.norm_exp_I_mul_ofReal (-θ)

private lemma abs_le_half {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) : |t| ≤ 1 / 2 :=
  abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma norm_integral_Icc_half_le {f : ℝ → ℂ} {B : ℝ}
    (h : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ‖f t‖ ≤ B) :
    ‖∫ t in (-1 / 2 : ℝ)..(1 / 2), f t‖ ≤ B := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1 / 2) (b := 1 / 2) (C := B)
    fun t ht ↦ h t (Ioc_subset_Icc_self (uIoc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) ▸ ht))
  rwa [show |(1 / 2 : ℝ) - (-1 / 2)| = 1 by norm_num, mul_one] at h1

private lemma norm_exp_I_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp (Complex.I * (θ₁ : ℂ)) - Complex.exp (Complex.I * (θ₂ : ℂ))‖ ≤ |θ₁ - θ₂| := by
  have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * (s : ℂ)))
      (Complex.I * Complex.exp (Complex.I * (t : ℂ))) t := fun t ↦ by
    simpa [mul_comm] using ((hasDerivAt_id t).ofReal_comp.const_mul Complex.I).cexp
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.I * Complex.exp (Complex.I * (t : ℂ))).intervalIntegrable _ _)]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) fun t _ ↦ by
    rw [norm_mul, Complex.norm_I, Complex.norm_exp_I_mul_ofReal, mul_one]).trans_eq (one_mul _)

private lemma abs_norm_sq_sub_norm_sq_le_two_mul {z w : ℂ} {E : ℝ}
    (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hzw : ‖z - w‖ ≤ E) : |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ 2 * E := by
  rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
  exact mul_le_mul (by linarith) ((abs_norm_sub_norm_le z w).trans hzw) (abs_nonneg _) zero_le_two

private lemma abs_norm_sq_sub_norm_sq_le_rel {E : Type*} [SeminormedAddCommGroup E] {z w : E}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : ‖z - w‖ ≤ δ * ‖w‖) :
    |‖z‖ ^ 2 - ‖w‖ ^ 2| ≤ (2 + δ) * δ * ‖w‖ ^ 2 := by
  have hab : |‖z‖ - ‖w‖| ≤ δ * ‖w‖ := (abs_norm_sub_norm_le z w).trans h
  have hsum : ‖z‖ + ‖w‖ ≤ (2 + δ) * ‖w‖ := by linarith [(abs_le.mp hab).2]
  rw [show ‖z‖ ^ 2 - ‖w‖ ^ 2 = (‖z‖ + ‖w‖) * (‖z‖ - ‖w‖) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg z) (norm_nonneg w))]
  exact (mul_le_mul hsum hab (abs_nonneg _) (by positivity)).trans_eq (by ring)

/-- Discrete-array focusing field sum (`eq:gfoc-sum`):
$\frac{1}{NM} \sum_{n,m} e^{i k x_n y_m / D}$ on centered uniform linear arrays. -/
def discreteFocusingField (L : LinearApertureLink) (N M : ℕ) : ℂ :=
  ((1 / ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ) * ∑ n : Fin N, ∑ m : Fin M,
    Complex.exp (Complex.I * ((wavenumber L * uniformGridNode L.txApertureLen N n *
      uniformGridNode L.rxApertureLen M m / L.distance : ℝ) : ℂ))

/-- Discrete-array normalized focusing power gain (`eq:gfoc-sum`). -/
def discreteFocusingGain (L : LinearApertureLink) (N M : ℕ) : ℝ := ‖discreteFocusingField L N M‖ ^ 2

theorem discreteFocusingGain_eq_div_sq (L : LinearApertureLink) (N M : ℕ) :
    discreteFocusingGain L N M = ‖∑ n : Fin N, ∑ m : Fin M, Complex.exp (Complex.I *
      ((wavenumber L * uniformGridNode L.txApertureLen N n * uniformGridNode L.rxApertureLen M m /
        L.distance : ℝ) : ℂ))‖ ^ 2 / ((N : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
  rw [discreteFocusingGain, discreteFocusingField, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow]; ring

/-- Discrete-array steering field sum (`eq:gff-sum`):
$\frac{1}{NM} \sum_{n,m} e^{-i k (x_n - y_m)^2 / (2D)}$ on centered uniform linear arrays. -/
def discreteSteeringField (L : LinearApertureLink) (N M : ℕ) : ℂ :=
  ((1 / ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ) * ∑ n : Fin N, ∑ m : Fin M,
    Complex.exp (-Complex.I * ((wavenumber L * (uniformGridNode L.txApertureLen N n -
      uniformGridNode L.rxApertureLen M m) ^ 2 / (2 * L.distance) : ℝ) : ℂ))

/-- Discrete-array normalized steering power gain (`eq:gff-sum`). -/
def discreteSteeringGain (L : LinearApertureLink) (N M : ℕ) : ℝ := ‖discreteSteeringField L N M‖ ^ 2

theorem discreteSteeringGain_eq_div_sq (L : LinearApertureLink) (N M : ℕ) :
    discreteSteeringGain L N M = ‖∑ n : Fin N, ∑ m : Fin M, Complex.exp (-Complex.I *
      ((wavenumber L * (uniformGridNode L.txApertureLen N n -
        uniformGridNode L.rxApertureLen M m) ^ 2 / (2 * L.distance) : ℝ) : ℂ))‖ ^ 2 /
      ((N : ℝ) ^ 2 * (M : ℝ) ^ 2) := by
  rw [discreteSteeringGain, discreteSteeringField, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_pow]; ring

/-- Paraxial quadratic focused transmit weight. -/
def paraxialFocusedTxWeight (L : LinearApertureLink) (N x : ℝ) : ℂ := ((1 / Real.sqrt N : ℝ) : ℂ) *
  Complex.exp (Complex.I * ((wavenumber L * (L.distance + x ^ 2 / (2 * L.distance)) : ℝ) : ℂ))

/-- Paraxial quadratic focused receive weight. -/
def paraxialFocusedRxWeight (L : LinearApertureLink) (M y : ℝ) : ℂ := ((1 / Real.sqrt M : ℝ) : ℂ) *
  Complex.exp (-Complex.I * ((wavenumber L * (L.distance + y ^ 2 / (2 * L.distance)) : ℝ) : ℂ))

theorem norm_paraxialFocusedTxWeight (L : LinearApertureLink) (N x : ℝ) :
    ‖paraxialFocusedTxWeight L N x‖ = 1 / Real.sqrt N := by
  rw [paraxialFocusedTxWeight, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg N))]

theorem norm_paraxialFocusedRxWeight (L : LinearApertureLink) (M y : ℝ) :
    ‖paraxialFocusedRxWeight L M y‖ = 1 / Real.sqrt M := by
  rw [paraxialFocusedRxWeight, norm_mul, norm_exp_neg_I_real, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg M))]

private lemma discreteGain_eq_arrayGain_helper (L : LinearApertureLink) (N M : ℕ)
    (wt : Fin N → ℂ) (wr : Fin M → ℂ) (c : ℂ) (hc : ‖c‖ = 1) (g : Fin N → Fin M → ℂ)
    (hterm : ∀ (m : Fin M) (n : Fin N), star (wr m) * fresnelChannelMatrix L
      (uniformGridNode L.txApertureLen N) (uniformGridNode L.rxApertureLen M) m n * wt n =
      (((1 / (Real.sqrt N * Real.sqrt M) : ℝ) : ℂ) * c) * g n m) :
    ‖∑ n : Fin N, ∑ m : Fin M, g n m‖ ^ 2 / ((N : ℝ) ^ 2 * (M : ℝ) ^ 2) =
      arrayGain (fresnelChannelMatrix L (uniformGridNode L.txApertureLen N)
        (uniformGridNode L.rxApertureLen M)) wt wr := by
  by_cases hNM : N = 0 ∨ M = 0
  · rcases hNM with rfl | rfl <;> simp [arrayGain_def]
  push Not at hNM
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNM.1)
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hNM.2)
  rw [arrayGain_def, Finset.sum_comm]; simp_rw [hterm, ← Finset.mul_sum]
  rw [norm_mul, norm_mul, hc, mul_one, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    mul_pow, one_div, inv_pow, mul_pow, Real.sq_sqrt hN.le, Real.sq_sqrt hM.le]
  field_simp [hN.ne', hM.ne']

/-- Exact connection between `discreteFocusingGain` and `arrayGain` on `fresnelChannelMatrix`. -/
theorem discreteFocusingGain_eq_arrayGain_fresnelChannelMatrix (L : LinearApertureLink) (N M : ℕ) :
    discreteFocusingGain L N M = arrayGain (fresnelChannelMatrix L
      (uniformGridNode L.txApertureLen N) (uniformGridNode L.rxApertureLen M))
      (fun n ↦ paraxialFocusedTxWeight L N (uniformGridNode L.txApertureLen N n))
      (fun m ↦ paraxialFocusedRxWeight L M (uniformGridNode L.rxApertureLen M m)) := by
  rw [discreteFocusingGain_eq_div_sq]
  refine discreteGain_eq_arrayGain_helper L N M _ _
    (Complex.exp (Complex.I * ((wavenumber L * L.distance : ℝ) : ℂ)))
    (Complex.norm_exp_I_mul_ofReal _) _ fun m n ↦ ?_
  rw [paraxialFocusedRxWeight, fresnelChannelMatrix_apply, paraxialFocusedTxWeight, star_mul,
    Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
  have hmul : ∀ a b c d e : ℂ, b * a * c * (d * e) = (a * d) * (b * c * e) := fun _ _ _ _ _ ↦ by
    ring
  rw [hmul, ← Complex.exp_add, ← Complex.exp_add,
    mul_assoc (((1 / (Real.sqrt N * Real.sqrt M) : ℝ) : ℂ)), ← Complex.exp_add]
  congr 1; · push_cast; ring
  · congr 1; push_cast; ring

/-- Exact connection between `discreteSteeringGain` and `arrayGain` on `fresnelChannelMatrix`. -/
theorem discreteSteeringGain_eq_arrayGain_fresnelChannelMatrix (L : LinearApertureLink) (N M : ℕ) :
    discreteSteeringGain L N M = arrayGain (fresnelChannelMatrix L
      (uniformGridNode L.txApertureLen N) (uniformGridNode L.rxApertureLen M))
      (fun _ ↦ steeringTxWeight N) (fun _ ↦ steeringRxWeight M) := by
  rw [discreteSteeringGain_eq_div_sq]
  refine discreteGain_eq_arrayGain_helper L N M _ _
    (Complex.exp (-Complex.I * ((wavenumber L * L.distance : ℝ) : ℂ)))
    (norm_exp_neg_I_real _) _ fun m n ↦ ?_
  set x := uniformGridNode L.txApertureLen N n; set y := uniformGridNode L.rxApertureLen M m
  rw [steeringRxWeight_def, fresnelChannelMatrix_apply, steeringTxWeight_def, Complex.star_def,
    Complex.conj_ofReal, show Complex.exp (-Complex.I * ((wavenumber L * (L.distance +
      x ^ 2 / (2 * L.distance) + y ^ 2 / (2 * L.distance) - x * y / L.distance) : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * ((wavenumber L * L.distance : ℝ) : ℂ)) * Complex.exp (-Complex.I *
        ((wavenumber L * (x - y) ^ 2 / (2 * L.distance) : ℝ) : ℂ)) by
    rw [← Complex.exp_add]; congr 1
    rw [show L.distance + x ^ 2 / (2 * L.distance) + y ^ 2 / (2 * L.distance) - x * y / L.distance =
      L.distance + (x - y) ^ 2 / (2 * L.distance) by field_simp [L.distance_ne_zero]; ring]
    push_cast; ring]; push_cast; ring

private lemma sum_inv_sqrt_sq_le_one {k : ℕ} (hk : 0 < k) (w : Fin k → ℂ)
    (hw : ∀ i, ‖w i‖ = 1 / Real.sqrt k) : ∑ i : Fin k, ‖w i‖ ^ 2 ≤ 1 := by
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  simp_rw [hw, div_pow, one_pow, Real.sq_sqrt hkr.le, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hkr.ne', le_rfl]

theorem discreteFocusingGain_le_discreteEigenbound (L : LinearApertureLink) (N M : ℕ) :
    discreteFocusingGain L N M ≤ discreteEigenbound (fresnelChannelMatrix L
      (uniformGridNode L.txApertureLen N) (uniformGridNode L.rxApertureLen M)) := by
  by_cases hNM : N = 0 ∨ M = 0
  · rcases hNM with rfl | rfl <;>
      simp [discreteFocusingGain, discreteFocusingField, discreteEigenbound_def]
  push Not at hNM; rw [discreteFocusingGain_eq_arrayGain_fresnelChannelMatrix]
  exact arrayGain_le_discreteEigenbound _ _ _
    (sum_inv_sqrt_sq_le_one (Nat.pos_of_ne_zero hNM.1) _ fun _ ↦ norm_paraxialFocusedTxWeight _ _ _)
    (sum_inv_sqrt_sq_le_one (Nat.pos_of_ne_zero hNM.2) _ fun _ ↦ norm_paraxialFocusedRxWeight _ _ _)

theorem discreteSteeringGain_le_discreteEigenbound (L : LinearApertureLink) (N M : ℕ) :
    discreteSteeringGain L N M ≤ discreteEigenbound (fresnelChannelMatrix L
      (uniformGridNode L.txApertureLen N) (uniformGridNode L.rxApertureLen M)) := by
  by_cases hNM : N = 0 ∨ M = 0
  · rcases hNM with rfl | rfl <;>
      simp [discreteSteeringGain, discreteSteeringField, discreteEigenbound_def]
  push Not at hNM; rw [discreteSteeringGain_eq_arrayGain_fresnelChannelMatrix]
  exact arrayGain_le_discreteEigenbound _ _ _
    (sum_inv_sqrt_sq_le_one (Nat.pos_of_ne_zero hNM.1) _ fun _ ↦ norm_steeringTxWeight _)
    (sum_inv_sqrt_sq_le_one (Nat.pos_of_ne_zero hNM.2) _ fun _ ↦ norm_steeringRxWeight _)

theorem discreteFocusingGain_le_one (L : LinearApertureLink) (N M : ℕ) :
    discreteFocusingGain L N M ≤ 1 :=
  (discreteFocusingGain_le_discreteEigenbound L N M).trans (discreteEigenbound_le_one _ fun _ _ ↦ by
    rw [fresnelChannelMatrix_apply]; exact (norm_exp_neg_I_real _).le)

theorem norm_discreteFocusingField_le_one (L : LinearApertureLink) (N M : ℕ) :
    ‖discreteFocusingField L N M‖ ≤ 1 := by
  nlinarith [norm_nonneg (discreteFocusingField L N M), discreteFocusingGain_le_one L N M,
    show discreteFocusingGain L N M = ‖discreteFocusingField L N M‖ ^ 2 from rfl]

theorem discreteSteeringGain_le_one (L : LinearApertureLink) (N M : ℕ) :
    discreteSteeringGain L N M ≤ 1 :=
  (discreteSteeringGain_le_discreteEigenbound L N M).trans (discreteEigenbound_le_one _ fun _ _ ↦ by
    rw [fresnelChannelMatrix_apply]; exact (norm_exp_neg_I_real _).le)

theorem norm_discreteSteeringField_le_one (L : LinearApertureLink) (N M : ℕ) :
    ‖discreteSteeringField L N M‖ ≤ 1 := by
  nlinarith [norm_nonneg (discreteSteeringField L N M), discreteSteeringGain_le_one L N M,
    show discreteSteeringGain L N M = ‖discreteSteeringField L N M‖ ^ 2 from rfl]

/-! ### Part 2: Nyquist Sampling Condition, Quadrature Convergence, and Grating Foci -/

/-- Inter-element spacing $d_{\mathrm{t}} = L_{\mathrm{t}} / (N - 1)$ on the transmit ULA. -/
def txSpacing (L : LinearApertureLink) (N : ℕ) : ℝ := L.txApertureLen / ((N : ℝ) - 1)
/-- Inter-element spacing $d_{\mathrm{r}} = L_{\mathrm{r}} / (M - 1)$ on the receive ULA. -/
def rxSpacing (L : LinearApertureLink) (M : ℕ) : ℝ := L.rxApertureLen / ((M : ℝ) - 1)

theorem txSpacing_pos (L : LinearApertureLink) {N : ℕ} (hN : 2 ≤ N) : 0 < txSpacing L N :=
  div_pos L.txApertureLen_pos (by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith)
theorem rxSpacing_pos (L : LinearApertureLink) {M : ℕ} (hM : 2 ≤ M) : 0 < rxSpacing L M :=
  div_pos L.rxApertureLen_pos (by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith)

/-- Above-Nyquist sampling condition (`prop:sampling`, `supplementary.tex:211-214`). -/
def NyquistSampled (L : LinearApertureLink) (N M : ℕ) : Prop :=
  2 ≤ N ∧ 2 ≤ M ∧ txFresnelNumber L + fresnelNumber L < (N : ℝ) - 1 ∧
    rxFresnelNumber L + fresnelNumber L < (M : ℝ) - 1

theorem nyquistSampled_def (L : LinearApertureLink) (N M : ℕ) :
    NyquistSampled L N M ↔ 2 ≤ N ∧ 2 ≤ M ∧ txFresnelNumber L + fresnelNumber L < (N : ℝ) - 1 ∧
      rxFresnelNumber L + fresnelNumber L < (M : ℝ) - 1 := by rw [NyquistSampled]

/-- Equivalence between `NyquistSampled` and spatial sampling rates exceeding
$(L_{\mathrm{t}} + L_{\mathrm{r}}) / (\lambda D)$. -/
theorem nyquistSampled_iff_spacing (L : LinearApertureLink) (N M : ℕ) :
    NyquistSampled L N M ↔ 2 ≤ N ∧ 2 ≤ M ∧
      (L.txApertureLen + L.rxApertureLen) / (L.wavelength * L.distance) < 1 / txSpacing L N ∧
      (L.txApertureLen + L.rxApertureLen) / (L.wavelength * L.distance) < 1 / rxSpacing L M := by
  rw [nyquistSampled_def]; refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [txSpacing, rxSpacing, one_div_div, one_div_div, lt_div_iff₀ L.txApertureLen_pos,
    lt_div_iff₀ L.rxApertureLen_pos, txFresnelNumber_def, rxFresnelNumber_def, fresnelNumber_def,
    show (L.txApertureLen + L.rxApertureLen) / (L.wavelength * L.distance) * L.txApertureLen =
      L.txApertureLen ^ 2 / (L.wavelength * L.distance) +
        L.txApertureLen * L.rxApertureLen / (L.wavelength * L.distance) by
      field_simp [L.wavelength_ne_zero, L.distance_ne_zero],
    show (L.txApertureLen + L.rxApertureLen) / (L.wavelength * L.distance) * L.rxApertureLen =
      L.rxApertureLen ^ 2 / (L.wavelength * L.distance) +
        L.txApertureLen * L.rxApertureLen / (L.wavelength * L.distance) by
      field_simp [L.wavelength_ne_zero, L.distance_ne_zero]; ring]

/-- Equal-aperture specialization (`main.tex:898`): $N - 1 > 2 N_{\mathrm{F}}$ and
$M - 1 > 2 N_{\mathrm{F}}$. -/
theorem nyquistSampled_equal_iff (L : LinearApertureLink) (heq : L.txApertureLen = L.rxApertureLen)
    (N M : ℕ) :
    NyquistSampled L N M ↔ 2 ≤ N ∧ 2 ≤ M ∧
      2 * fresnelNumber L < (N : ℝ) - 1 ∧ 2 * fresnelNumber L < (M : ℝ) - 1 := by
  rw [nyquistSampled_def, show txFresnelNumber L = fresnelNumber L by
      rw [txFresnelNumber_def, fresnelNumber_def, heq, sq],
    show rxFresnelNumber L = fresnelNumber L by
      rw [rxFresnelNumber_def, fresnelNumber_def, heq, sq], two_mul]

/-- Half-wavelength arrays automatically satisfy `NyquistSampled` under the paraxial condition
$L_{\mathrm{t}} + L_{\mathrm{r}} < 2 D$ (`main.tex:911-912`, `supplementary.tex:234-236`). -/
theorem nyquistSampled_of_half_wavelength (L : LinearApertureLink) {N M : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M)
    (hdt : txSpacing L N ≤ L.wavelength / 2) (hdr : rxSpacing L M ≤ L.wavelength / 2)
    (hpar : L.txApertureLen + L.rxApertureLen < 2 * L.distance) :
    NyquistSampled L N M := by
  rw [nyquistSampled_iff_spacing]; have hlam := L.wavelength_pos
  have h1 : (L.txApertureLen + L.rxApertureLen) / (L.wavelength * L.distance) <
      2 / L.wavelength := by
    rw [div_lt_div_iff₀ (mul_pos hlam L.distance_pos) hlam]; nlinarith
  exact ⟨hN, hM, h1.trans_le (by rw [div_le_div_iff₀ hlam (txSpacing_pos L hN)]; linarith),
    h1.trans_le (by rw [div_le_div_iff₀ hlam (rxSpacing_pos L hM)]; linarith)⟩

/-- Every fixed link `L` is above-Nyquist sampled for all sufficiently large `N, M`. -/
theorem exists_nyquistSampled_atTop (L : LinearApertureLink) :
    ∃ K : ℕ, ∀ {N M : ℕ}, K ≤ N → K ≤ M → NyquistSampled L N M := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt
    (max (txFresnelNumber L + fresnelNumber L + 1) (rxFresnelNumber L + fresnelNumber L + 1))
  refine ⟨max 2 K₀, fun {N M} hN hM ↦ ⟨(le_max_left 2 K₀).trans hN, (le_max_left 2 K₀).trans hM,
    ?_, ?_⟩⟩
  · have : (K₀ : ℝ) ≤ N := by exact_mod_cast (le_max_right 2 K₀).trans hN
    linarith [(le_max_left _ _).trans_lt hK₀]
  · have : (K₀ : ℝ) ≤ M := by exact_mod_cast (le_max_right 2 K₀).trans hM
    linarith [(le_max_right _ _).trans_lt hK₀]

private lemma uniformGridNode_one_mem_bin {k : ℕ} (hk : 2 ≤ k) (i : ℕ) (hi : i < k) :
    uniformGridNode 1 k ⟨i, hi⟩ ∈
      Icc (-1 / 2 + (i : ℝ) / (k : ℝ)) (-1 / 2 + ((i + 1 : ℕ) : ℝ) / (k : ℝ)) := by
  rw [uniformGridNode_eq_of_two_le hk, mul_one]
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hi_le : (i : ℝ) ≤ (k : ℝ) - 1 := by
    have : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_pred_of_lt hi)
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at this
  have hlo := div_le_div_of_nonneg_left (Nat.cast_nonneg i) hk1 (by linarith : (k : ℝ) - 1 ≤ k)
  have hdiff : (i : ℝ) / ((k : ℝ) - 1) - (i : ℝ) / (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [show (i : ℝ) / ((k : ℝ) - 1) - (i : ℝ) / (k : ℝ) = (i : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) by
      field_simp [hk_pos.ne', hk1.ne']; ring,
      div_le_div_iff₀ (mul_pos hk_pos hk1) hk_pos]
    nlinarith
  have : ((i + 1 : ℕ) : ℝ) / (k : ℝ) = (i : ℝ) / (k : ℝ) + 1 / (k : ℝ) := by push_cast; ring
  exact ⟨by linarith, by linarith⟩

private lemma norm_uniformGrid_sum_sub_double_integral_le {f : ℝ → ℝ → ℂ} {L₁ L₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hf_cont : Continuous (Function.uncurry f))
    (hf_lip : ∀ u₁ v₁ u₂ v₂ : ℝ, u₁ ∈ Icc (-1 / 2 : ℝ) (1 / 2) → v₁ ∈ Icc (-1 / 2 : ℝ) (1 / 2) →
      u₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2) → v₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2) →
        ‖f u₁ v₁ - f u₂ v₂‖ ≤ L₁ * |u₁ - u₂| + L₂ * |v₂ - v₁|)
    {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ‖((1 / ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ) *
        (∑ n : Fin N, ∑ m : Fin M, f (uniformGridNode 1 N n) (uniformGridNode 1 M m)) -
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v‖ ≤
      L₁ / (N : ℝ) + L₂ / (M : ℝ) := by
  have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hMr : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let a : ℕ → ℕ → ℝ := fun k i ↦ -1 / 2 + (i : ℝ) / (k : ℝ)
  have ha_sub : ∀ {k : ℕ} (i : ℕ), a k (i + 1) - a k i = 1 / (k : ℝ) := fun i ↦ by
    dsimp [a]; push_cast; ring
  have ha_split : ∀ {g : ℝ → ℂ}, Continuous g → ∀ {k : ℕ} (hk : 0 < (k : ℝ)),
      ∫ t in (-1 / 2 : ℝ)..(1 / 2), g t = ∑ i : Fin k, ∫ t in (a k i)..(a k (i + 1)), g t :=
    fun {g} hg {k} hk ↦ by
      have hs := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := a k) (n := k)
        fun i _ ↦ hg.intervalIntegrable _ _
      rw [show a k 0 = -1 / 2 by simp [a],
        show a k k = 1 / 2 by dsimp [a]; rw [div_self hk.ne']; norm_num] at hs
      rw [← hs, ← Fin.sum_univ_eq_sum_range]
  have hf_u : ∀ u : ℝ, Continuous (f u) := fun u ↦
    hf_cont.comp (continuous_const.prodMk continuous_id)
  set E : ℝ := L₁ / (N : ℝ) + L₂ / (M : ℝ)
  have hcell : ∀ (n : Fin N) (m : Fin M),
      ‖((1 / ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ) * f (uniformGridNode 1 N n) (uniformGridNode 1 M m) -
        ∫ u in (a N n)..(a N (n + 1)), ∫ v in (a M m)..(a M (m + 1)), f u v‖ ≤
        E / ((N : ℝ) * (M : ℝ)) := fun n m ↦ by
    have hc : (((1 / ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ) *
        f (uniformGridNode 1 N n) (uniformGridNode 1 M m)) = ∫ _u in (a N n)..(a N (n + 1)),
          ∫ _v in (a M m)..(a M (m + 1)), f (uniformGridNode 1 N n) (uniformGridNode 1 M m) := by
      simp only [intervalIntegral.integral_const, ha_sub, Complex.real_smul, ← mul_assoc]
      congr 1; push_cast; ring
    rw [hc, ← intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
        hf_cont _ _).intervalIntegrable (μ := volume) _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E * (1 / (M : ℝ)))
      fun u hu ↦ ?_).trans_eq (by rw [ha_sub, abs_of_pos (div_pos one_pos hNr)]; ring)
    rw [uIoc_of_le (by linarith [ha_sub (k := N) n, div_pos one_pos hNr])] at hu
    rw [← intervalIntegral.integral_sub (f := fun _ ↦ f (uniformGridNode 1 N n)
      (uniformGridNode 1 M m)) intervalIntegrable_const ((hf_u u).intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := E) fun v hv ↦ ?_).trans
      (by rw [ha_sub, abs_of_pos (div_pos one_pos hMr)])
    rw [uIoc_of_le (by linarith [ha_sub (k := M) m, div_pos one_pos hMr])] at hv
    have hun := uniformGridNode_one_mem_bin hN n.1 n.2
    have hvm := uniformGridNode_one_mem_bin hM m.1 m.2; dsimp only [a] at hu hv
    have hdu : |uniformGridNode 1 N n - u| ≤ 1 / (N : ℝ) := by
      have : ((n + 1 : ℕ) : ℝ) / (N : ℝ) - (n : ℝ) / (N : ℝ) = 1 / (N : ℝ) := by push_cast; ring
      exact abs_le.mpr ⟨by linarith [hun.1, hu.2], by linarith [hun.2, hu.1]⟩
    have hdv : |v - uniformGridNode 1 M m| ≤ 1 / (M : ℝ) := by
      have : ((m + 1 : ℕ) : ℝ) / (M : ℝ) - (m : ℝ) / (M : ℝ) = 1 / (M : ℝ) := by push_cast; ring
      exact abs_le.mpr ⟨by linarith [hvm.2, hv.1], by linarith [hvm.1, hv.2]⟩
    have hdivN : ((n + 1 : ℕ) : ℝ) / (N : ℝ) ≤ 1 :=
      (div_le_one hNr).mpr (by exact_mod_cast Nat.succ_le_of_lt n.2)
    have hdivM : ((m + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 :=
      (div_le_one hMr).mpr (by exact_mod_cast Nat.succ_le_of_lt m.2)
    refine (hf_lip _ _ _ _ (by simpa [neg_div] using uniformGridNode_mem_Icc zero_le_one N n)
      (by simpa [neg_div] using uniformGridNode_mem_Icc zero_le_one M m)
      ⟨by linarith [hu.1, div_nonneg (Nat.cast_nonneg (n : ℕ)) hNr.le], by linarith [hu.2, hdivN]⟩
      ⟨by linarith [hv.1, div_nonneg (Nat.cast_nonneg (m : ℕ)) hMr.le],
        by linarith [hv.2, hdivM]⟩).trans ?_
    dsimp only [E]; rw [div_eq_mul_one_div L₁, div_eq_mul_one_div L₂]
    exact add_le_add (mul_le_mul_of_nonneg_left hdu hL₁) (mul_le_mul_of_nonneg_left hdv hL₂)
  have hf_int_c := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hf_cont (-1 / 2) (1 / 2)
  rw [Finset.mul_sum, ha_split hf_int_c hNr, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun n _ ↦
    show ‖_‖ ≤ E / (N : ℝ) from ?_).trans_eq (by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp [hNr.ne'])
  rw [Finset.mul_sum]; simp_rw [fun u : ℝ ↦ ha_split (hf_u u) hMr]
  rw [intervalIntegral.integral_finsetSum (μ := volume) fun m _ ↦
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume)
      hf_cont _ _).intervalIntegrable (μ := volume) _ _, ← Finset.sum_sub_distrib]
  exact (norm_sum_le _ _).trans <| (Finset.sum_le_sum fun m _ ↦ hcell n m).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hNr.ne', hMr.ne'])

private lemma uniformGridNode_eq_one_mul (len : ℝ) (k : ℕ) (i : Fin k) :
    uniformGridNode len k i = uniformGridNode 1 k i * len := by
  rw [uniformGridNode_def, uniformGridNode_def]; split_ifs <;> ring

theorem focusingAmp_pos_of_nonneg {NF : ℝ} (hNF : 0 ≤ NF) : 0 < focusingAmp NF :=
  hNF.eq_or_lt.elim (fun h ↦ by simp [← h]) focusingAmp_pos_of_pos
theorem focusingGain_pos_of_nonneg {NF : ℝ} (hNF : 0 ≤ NF) : 0 < focusingGain NF := by
  rw [focusingGain_def]; exact sq_pos_of_pos (focusingAmp_pos_of_nonneg hNF)
theorem eigenboundCont_pos {NF : ℝ} (hNF : 0 ≤ NF) : 0 < eigenboundCont NF :=
  (focusingGain_pos_of_nonneg hNF).trans_le
    (by rw [← continuousGain_focusing_eq]; exact continuousGain_le_eigenboundCont NF 0 0 0 0)

/-- Field-level discretization error bound for focusing. -/
theorem norm_discreteFocusingField_sub_continuous_le (L : LinearApertureLink) {N M : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ‖discreteFocusingField L N M - (focusingAmp (fresnelNumber L) : ℂ)‖ ≤
      Real.pi * fresnelNumber L * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
  let f : ℝ → ℝ → ℂ := fun u v ↦
    Complex.exp (Complex.I * ((2 * Real.pi * fresnelNumber L * u * v : ℝ) : ℂ))
  have hdisc : discreteFocusingField L N M = ((1 / ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ) *
      ∑ n : Fin N, ∑ m : Fin M, f (uniformGridNode 1 N n) (uniformGridNode 1 M m) := by
    rw [discreteFocusingField]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [f]; congr 2; rw [uniformGridNode_eq_one_mul L.txApertureLen N n,
      uniformGridNode_eq_one_mul L.rxApertureLen M m, wavenumber_def, fresnelNumber_def]
    field_simp [L.distance_ne_zero, L.wavelength_ne_zero]
  have hcont : (focusingAmp (fresnelNumber L) : ℂ) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v := by
    rw [← fieldIntegral_focusing_eq, fieldIntegral_def]
    exact intervalIntegral.integral_congr fun _ _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by
      dsimp only [f]; rw [residualPhaseWithOffset_zero, residualPhase_focusing]
  rw [hdisc, hcont]
  have hNF_nn : 0 ≤ Real.pi * fresnelNumber L := mul_nonneg Real.pi_pos.le (fresnelNumber_nonneg L)
  refine (norm_uniformGrid_sum_sub_double_integral_le hNF_nn hNF_nn
    (by unfold Function.uncurry; dsimp only [f]; fun_prop) (fun u₁ v₁ u₂ v₂ _ hv₁ hu₂ _ ↦ ?_)
    hN hM).trans_eq (by ring)
  dsimp only [f]; refine (norm_exp_I_sub_le _ _).trans ?_
  rw [show 2 * Real.pi * fresnelNumber L * u₁ * v₁ - 2 * Real.pi * fresnelNumber L * u₂ * v₂ =
      (2 * Real.pi * fresnelNumber L) * (v₁ * (u₁ - u₂) + u₂ * (v₁ - v₂)) by ring,
    abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * Real.pi * fresnelNumber L), abs_sub_comm v₂ v₁]
  have h1 : |v₁ * (u₁ - u₂) + u₂ * (v₁ - v₂)| ≤ |v₁| * |u₁ - u₂| + |u₂| * |v₁ - v₂| := by
    simpa [abs_mul] using abs_add_le (v₁ * (u₁ - u₂)) (u₂ * (v₁ - v₂))
  have := abs_le_half hv₁; have := abs_le_half hu₂
  have h2 : |v₁| * |u₁ - u₂| + |u₂| * |v₁ - v₂| ≤ (1 / 2) * |u₁ - u₂| + (1 / 2) * |v₁ - v₂| := by
    gcongr
  nlinarith

/-- Gain-level discretization error bound for focusing. -/
theorem abs_discreteFocusingGain_sub_continuous_le (L : LinearApertureLink) {N M : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) :
    |discreteFocusingGain L N M - focusingGain (fresnelNumber L)| ≤
      2 * Real.pi * fresnelNumber L * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
  have hIc_nn := (focusingAmp_pos_of_nonneg (fresnelNumber_nonneg L)).le
  have hIc_norm : ‖(focusingAmp (fresnelNumber L) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hIc_nn]
    nlinarith [show focusingAmp (fresnelNumber L) ^ 2 ≤ 1 by
      rw [← focusingGain_def, ← continuousGain_focusing_eq]; exact continuousGain_le_one _ _ _ _ _]
  rw [discreteFocusingGain, focusingGain_def,
    ← show ‖(focusingAmp (fresnelNumber L) : ℂ)‖ ^ 2 = focusingAmp (fresnelNumber L) ^ 2 by
      rw [Complex.norm_real, Real.norm_of_nonneg hIc_nn]]
  exact (abs_norm_sq_sub_norm_sq_le_two_mul (norm_discreteFocusingField_le_one L N M)
    hIc_norm (norm_discreteFocusingField_sub_continuous_le L hN hM)).trans_eq (by ring)

/-- Field-level discretization error bound for steering with Nyquist bandwidth numbers. -/
theorem norm_discreteSteeringField_sub_continuous_le (L : LinearApertureLink) {N M : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) :
    ‖discreteSteeringField L N M - steeringAmp (fresnelNumber L) (apertureRatio L)‖ ≤
      Real.pi * ((txFresnelNumber L + fresnelNumber L) / (N : ℝ) +
        (rxFresnelNumber L + fresnelNumber L) / (M : ℝ)) := by
  let ψ : ℝ → ℝ → ℝ := fun u v ↦
    -(wavenumber L * (L.txApertureLen * u - L.rxApertureLen * v) ^ 2 / (2 * L.distance))
  let f : ℝ → ℝ → ℂ := fun u v ↦ Complex.exp (Complex.I * ((ψ u v : ℝ) : ℂ))
  have hdisc : discreteSteeringField L N M = ((1 / ((N : ℝ) * (M : ℝ)) : ℝ) : ℂ) *
      ∑ n : Fin N, ∑ m : Fin M, f (uniformGridNode 1 N n) (uniformGridNode 1 M m) := by
    rw [discreteSteeringField]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [f, ψ]; rw [uniformGridNode_eq_one_mul L.txApertureLen N n,
      uniformGridNode_eq_one_mul L.rxApertureLen M m]; congr 1; push_cast; ring
  have hcont : steeringAmp (fresnelNumber L) (apertureRatio L) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2), ∫ v in (-1 / 2 : ℝ)..(1 / 2), f u v := by
    rw [← fieldIntegral_steering_eq, fieldIntegral_def]
    refine intervalIntegral.integral_congr fun u _ ↦ intervalIntegral.integral_congr fun v _ ↦ ?_
    dsimp only [f, ψ]; rw [residualPhaseWithOffset_zero, residualPhase_def, wavenumber_def,
      txFresnelNumber_def, rxFresnelNumber_def, fresnelNumber_def]
    congr 2; exact_mod_cast (by
      field_simp [L.distance_ne_zero, L.wavelength_ne_zero]; ring :
        -(2 * Real.pi / L.wavelength * (L.txApertureLen * u - L.rxApertureLen * v) ^ 2 /
          (2 * L.distance)) =
          -Real.pi * (L.txApertureLen ^ 2 / (L.wavelength * L.distance)) * u ^ 2 +
            -Real.pi * (L.rxApertureLen ^ 2 / (L.wavelength * L.distance)) * v ^ 2 +
            2 * Real.pi * (L.txApertureLen * L.rxApertureLen / (L.wavelength * L.distance)) *
              u * v).symm
  rw [hdisc, hcont]
  set L₁ : ℝ := Real.pi * (txFresnelNumber L + fresnelNumber L)
  set L₂ : ℝ := Real.pi * (rxFresnelNumber L + fresnelNumber L)
  have hL₁ : 0 ≤ L₁ := by positivity [Real.pi_pos, txFresnelNumber_nonneg L, fresnelNumber_nonneg L]
  have hL₂ : 0 ≤ L₂ := by positivity [Real.pi_pos, rxFresnelNumber_nonneg L, fresnelNumber_nonneg L]
  refine (norm_uniformGrid_sum_sub_double_integral_le hL₁ hL₂
    (by unfold Function.uncurry; dsimp only [f, ψ]; fun_prop)
    (fun u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ ↦ ?_) hN hM).trans_eq (by ring)
  dsimp only [f, ψ]; refine (norm_exp_I_sub_le _ _).trans ?_
  have hLt := L.txApertureLen_pos.le; have hLr := L.rxApertureLen_pos.le
  set s₁ := L.txApertureLen * u₁ - L.rxApertureLen * v₁
  set s₂ := L.txApertureLen * u₂ - L.rxApertureLen * v₂
  have hs : ∀ u v, u ∈ Icc (-1 / 2 : ℝ) (1 / 2) → v ∈ Icc (-1 / 2 : ℝ) (1 / 2) →
      |L.txApertureLen * u - L.rxApertureLen * v| ≤ (L.txApertureLen + L.rxApertureLen) / 2 :=
    fun u v hu hv ↦ by
      have hsub : |L.txApertureLen * u - L.rxApertureLen * v| ≤
          L.txApertureLen * |u| + L.rxApertureLen * |v| := by
        simpa [abs_mul, abs_of_nonneg hLt, abs_of_nonneg hLr] using
          abs_sub (L.txApertureLen * u) (L.rxApertureLen * v)
      nlinarith [abs_le_half hu, abs_le_half hv]
  have hsum : |s₁ + s₂| ≤ L.txApertureLen + L.rxApertureLen :=
    (abs_add_le s₁ s₂).trans (by linarith [hs u₁ v₁ hu₁ hv₁, hs u₂ v₂ hu₂ hv₂])
  have hdif : |s₁ - s₂| ≤ L.txApertureLen * |u₁ - u₂| + L.rxApertureLen * |v₁ - v₂| := by
    rw [show s₁ - s₂ = L.txApertureLen * (u₁ - u₂) - L.rxApertureLen * (v₁ - v₂) by ring]
    simpa [abs_mul, abs_of_nonneg hLt, abs_of_nonneg hLr] using
      abs_sub (L.txApertureLen * (u₁ - u₂)) (L.rxApertureLen * (v₁ - v₂))
  have hkD : 0 ≤ wavenumber L / (2 * L.distance) :=
    div_nonneg (wavenumber_nonneg L) (by positivity [L.distance_pos])
  rw [show -(wavenumber L * s₁ ^ 2 / (2 * L.distance)) -
        -(wavenumber L * s₂ ^ 2 / (2 * L.distance)) =
      -(wavenumber L / (2 * L.distance)) * ((s₁ + s₂) * (s₁ - s₂)) by ring,
    abs_mul, abs_neg, abs_of_nonneg hkD, abs_mul, abs_sub_comm v₂ v₁]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hsum hdif (abs_nonneg _)
    (add_nonneg hLt hLr)) hkD).trans_eq ?_
  dsimp only [L₁, L₂]; rw [wavenumber_def, txFresnelNumber_def, rxFresnelNumber_def,
    fresnelNumber_def]; field_simp [L.distance_ne_zero, L.wavelength_ne_zero]; ring

/-- Gain-level discretization error bound for steering. -/
theorem abs_discreteSteeringGain_sub_continuous_le (L : LinearApertureLink) {N M : ℕ}
    (hN : 2 ≤ N) (hM : 2 ≤ M) :
    |discreteSteeringGain L N M - steeringGain (fresnelNumber L) (apertureRatio L)| ≤
      2 * Real.pi * ((txFresnelNumber L + fresnelNumber L) / (N : ℝ) +
        (rxFresnelNumber L + fresnelNumber L) / (M : ℝ)) := by
  have hIc_le : ‖steeringAmp (fresnelNumber L) (apertureRatio L)‖ ≤ 1 := by
    nlinarith [norm_nonneg (steeringAmp (fresnelNumber L) (apertureRatio L)),
      show ‖steeringAmp (fresnelNumber L) (apertureRatio L)‖ ^ 2 ≤ 1 by
        rw [← steeringGain_def, ← continuousGain_steering_eq]
        exact continuousGain_le_one _ _ _ _ _]
  rw [discreteSteeringGain, steeringGain_def]
  exact (abs_norm_sq_sub_norm_sq_le_two_mul (norm_discreteSteeringField_le_one L N M)
    hIc_le (norm_discreteSteeringField_sub_continuous_le L hN hM)).trans_eq (by ring)

/-! ### Uniform Lower Bounds on Continuous Gains, Relative Quadrature Error, and Grating Foci -/

theorem focusingAmp_ge_inv_six_max {NF : ℝ} (hNF : 0 ≤ NF) :
    1 / (6 * max 1 NF) ≤ focusingAmp NF := by
  have hge3 : ∀ x : ℝ, 3 ≤ x → 1 / (2 * x) ≤ focusingAmp x := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith
    have hy_pos : 0 < Real.pi * x / 2 := by positivity
    have hSi : 1 ≤ Real.sineIntegral (Real.pi * x / 2) := by
      have habs := (abs_le.mp (Real.abs_sineIntegral_sub_pi_div_two_le hy_pos)).1
      have hsmall : 2 / (Real.pi * x / 2) < 4 / 9 := by
        rw [div_lt_div_iff₀ hy_pos (by norm_num : (0 : ℝ) < 9)]; nlinarith [Real.pi_gt_three]
      linarith [Real.pi_gt_three]
    rw [focusingAmp_of_ne_zero hx_pos.ne']
    exact (by ring : 1 / (2 * x) = 2 / (4 * x) * 1).trans_le
      (mul_le_mul (div_le_div_of_nonneg_left zero_le_two (mul_pos Real.pi_pos hx_pos)
        (by nlinarith [Real.pi_lt_four])) hSi zero_le_one (by positivity))
  rcases le_or_gt 3 NF with h3 | h3
  · rw [max_eq_right (by linarith : 1 ≤ NF)]
    exact (div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)).trans (hge3 NF h3)
  · exact (div_le_div_of_nonneg_left zero_le_one (by norm_num : (0 : ℝ) < 6)
      (by linarith [le_max_left (1 : ℝ) NF])).trans
      ((by linarith [hge3 3 le_rfl] : (1 / 6 : ℝ) ≤ focusingAmp 3).trans
        (strictAntiOn_focusingAmp.antitoneOn hNF (show (3 : ℝ) ∈ Ici 0 by norm_num) h3.le))

private lemma fresnelS_lower_bounds :
    (∀ z : ℝ, 0 ≤ z → z ≤ 1 / 2 → 0 ≤ Real.fresnelS z) ∧
      (∀ z : ℝ, 1 / 2 ≤ z → (1 / 24 : ℝ) ≤ Real.fresnelS z) := by
  have hsin_c : Continuous fun t : ℝ ↦ Real.sin (Real.pi / 2 * t ^ 2) := by fun_prop
  have h01 : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x ^ 3 / 3 ≤ Real.fresnelS x := fun x hx0 hx1 ↦ by
    rw [Real.fresnelS_def]
    have h := intervalIntegral.integral_mono_on (μ := volume) hx0
      ((continuous_pow 2).intervalIntegrable 0 x) (hsin_c.intervalIntegrable 0 x) fun t ht ↦ by
        have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2, hx1]
        have hm := Real.mul_le_sin (by positivity : 0 ≤ Real.pi / 2 * t ^ 2)
          (by nlinarith [Real.pi_pos, ht2])
        rwa [show 2 / Real.pi * (Real.pi / 2 * t ^ 2) = t ^ 2 by field_simp [Real.pi_pos.ne']] at hm
    rw [integral_pow] at h; norm_num at h; exact h
  have h12 : ∀ z : ℝ, 1 / 2 ≤ z → z ≤ Real.sqrt 2 → Real.fresnelS (1 / 2) ≤ Real.fresnelS z :=
    fun z hz0 hz2 ↦ by
      rw [Real.fresnelS_def, Real.fresnelS_def]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hsin_c.intervalIntegrable 0 (1 / 2)) (hsin_c.intervalIntegrable (1 / 2) z)
      have hnn : 0 ≤ ∫ t in (1 / 2 : ℝ)..z, Real.sin (Real.pi / 2 * t ^ 2) :=
        intervalIntegral.integral_nonneg (μ := volume) hz0 fun t ht ↦
          Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by
            have ht2 : t ^ 2 ≤ 2 := by
              simpa [Real.sq_sqrt zero_le_two] using
                pow_le_pow_left₀ (by linarith [ht.1]) (ht.2.trans hz2) 2
            nlinarith [Real.pi_pos, ht2])
      linarith
  have hge2 : ∀ x : ℝ, 2 ≤ x → (1 / 6 : ℝ) ≤ Real.fresnelS x := fun x hx ↦ by
    have him : |1 / 2 - Real.fresnelS x| ≤ 2 / (Real.pi * x) := by
      rw [show 1 / 2 - Real.fresnelS x = (fresnelF x - (1 - Complex.I) / 2).im by
        rw [fresnelF_def]; simp [sub_div]; ring]
      exact (Complex.abs_im_le_norm _).trans (norm_fresnelF_sub_limit_le (by linarith))
    have hsm : 2 / (Real.pi * x) < 1 / 3 := by
      rw [div_lt_div_iff₀ (mul_pos Real.pi_pos (by linarith)) (by norm_num : (0 : ℝ) < 3)]
      nlinarith [Real.pi_gt_three]
    linarith [(abs_le.mp him).2]
  have hdec2 : ∀ z : ℝ, Real.sqrt 2 ≤ z → z ≤ 2 → Real.fresnelS 2 ≤ Real.fresnelS z :=
    fun z hz2 hz3 ↦ by
      rw [Real.fresnelS_def, Real.fresnelS_def]
      have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hsin_c.intervalIntegrable 0 z) (hsin_c.intervalIntegrable z 2)
      have h := intervalIntegral.integral_nonneg (μ := volume) hz3
        fun t (ht : t ∈ Icc z (2 : ℝ)) ↦ show 0 ≤ -Real.sin (Real.pi / 2 * t ^ 2) by
          rw [← Real.sin_sub_pi]
          have ht2_lo : 2 ≤ t ^ 2 := by
            simpa [Real.sq_sqrt zero_le_two] using
              pow_le_pow_left₀ (Real.sqrt_nonneg 2) (hz2.trans ht.1) 2
          have ht2_hi : t ^ 2 ≤ 4 := by nlinarith [ht.2, hz2.trans ht.1, Real.sqrt_nonneg 2]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos, ht2_lo])
            (by nlinarith [Real.pi_pos, ht2_hi])
      rw [intervalIntegral.integral_neg, neg_nonneg] at h; linarith
  refine ⟨fun z hz0 hz1 ↦ (by positivity : 0 ≤ z ^ 3 / 3).trans (h01 z hz0 (by linarith)),
    fun z hz ↦ ?_⟩
  rcases le_or_gt z (Real.sqrt 2) with hz2 | hz2
  · exact (by norm_num : (1 / 24 : ℝ) = (1 / 2 : ℝ) ^ 3 / 3).trans_le
      ((h01 (1 / 2) (by norm_num) (by norm_num)).trans (h12 z hz hz2))
  · rcases le_or_gt z 2 with hz3 | hz3
    · exact (by norm_num : (1 / 24 : ℝ) ≤ 1 / 6).trans ((hge2 2 le_rfl).trans (hdec2 z hz2.le hz3))
    · exact (by norm_num : (1 / 24 : ℝ) ≤ 1 / 6).trans (hge2 z hz3.le)

private lemma mul_steeringPhi_half_sq_sub_eq_integral {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ((b ^ 2 / 2 : ℝ) : ℂ) * steeringPhi (b ^ 2 / 2) -
        ((a ^ 2 / 2 : ℝ) : ℂ) * steeringPhi (a ^ 2 / 2) = ∫ z in a..b, fresnelF z := by
  let Φ : ℝ → ℂ := fun z ↦ ((z ^ 2 / 2 : ℝ) : ℂ) * steeringPhi (z ^ 2 / 2)
  have hΦ_cont : ContinuousOn Φ (Icc a b) :=
    (by fun_prop : Continuous fun z : ℝ ↦ ((z ^ 2 / 2 : ℝ) : ℂ)).continuousOn.mul
      (continuousOn_steeringPhi_Ici.comp
        (by fun_prop : Continuous fun z : ℝ ↦ z ^ 2 / 2).continuousOn
        fun _ _ ↦ show (0 : ℝ) ≤ _ by positivity)
  have hΦ_deriv : ∀ z ∈ Ioo a b, HasDerivAt Φ (fresnelF z) z := fun z hz ↦ by
    have hz_pos : 0 < z := ha.trans_lt hz.1
    refine ((hasDerivAt_mul_steeringPhi (by positivity : 0 < z ^ 2 / 2)).scomp z
      (((hasDerivAt_pow 2 z).div_const 2).congr_deriv (by ring))).congr_deriv ?_
    rw [show Real.sqrt (2 * (z ^ 2 / 2)) = z by
        rw [show 2 * (z ^ 2 / 2) = z ^ 2 by ring, Real.sqrt_sq hz_pos.le],
      Complex.real_smul, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz_pos.ne')]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hΦ_cont hΦ_deriv
    (continuous_fresnelF.intervalIntegrable a b)).symm

private lemma norm_steeringAmp_ge_of_pos {NF ρ : ℝ} (hNF : 0 < NF) (hρ : 0 < ρ) :
    min (1 / 2) (1 / (48 * Real.sqrt (2 * nuPlusParam NF ρ))) ≤ ‖steeringAmp NF ρ‖ := by
  set νm := nuMinusParam NF ρ; set νp := nuPlusParam NF ρ
  have hνm_nn : 0 ≤ νm := nuMinusParam_nonneg hNF.le hρ
  have hsub : νp - νm = NF := nuPlusParam_sub_nuMinusParam NF ρ
  set zm := Real.sqrt (2 * νm); set zp := Real.sqrt (2 * νp)
  have hzm_nn : 0 ≤ zm := Real.sqrt_nonneg _
  have hzm_le : zm ≤ zp := Real.sqrt_le_sqrt (by linarith)
  have hzp_pos : 0 < zp := Real.sqrt_pos.mpr (by linarith)
  have hzm_sq : zm ^ 2 / 2 = νm := by dsimp [zm]; rw [Real.sq_sqrt (by positivity)]; ring
  have hzp_sq : zp ^ 2 / 2 = νp := by dsimp [zp]; rw [Real.sq_sqrt (by linarith)]; ring
  have hint_eq : steeringAmp NF ρ = (((∫ z in zm..zp, Real.fresnelC z) / NF : ℝ) : ℂ) -
      Complex.I * (((∫ z in zm..zp, Real.fresnelS z) / NF : ℝ) : ℂ) := by
    rw [steeringAmp_of_ne_zero hNF.ne']
    change (((νp : ℝ) : ℂ) * steeringPhi νp - ((νm : ℝ) : ℂ) * steeringPhi νm) / (NF : ℂ) = _
    rw [← hzp_sq, ← hzm_sq, mul_steeringPhi_half_sq_sub_eq_integral hzm_nn hzm_le]
    simp_rw [fresnelF_def]
    have hC : IntervalIntegrable (fun z : ℝ ↦ (Real.fresnelC z : ℂ)) volume zm zp :=
      (Complex.continuous_ofReal.comp Real.continuous_fresnelC).intervalIntegrable zm zp
    have hS : IntervalIntegrable (fun z : ℝ ↦ Complex.I * (Real.fresnelS z : ℂ)) volume zm zp :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        Real.continuous_fresnelS)).intervalIntegrable zm zp
    rw [intervalIntegral.integral_sub hC hS, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, sub_div, mul_div_assoc,
      ← Complex.ofReal_div, ← Complex.ofReal_div]
  rcases le_or_gt νp (1 / 4) with hsmall | hlarge
  · refine (min_le_left _ _).trans ?_
    have hint_C := intervalIntegral.integral_mono_on (μ := volume) (f := fun z : ℝ ↦ z / 2) hzm_le
      ((continuous_id.div_const 2).intervalIntegrable zm zp)
      (Real.continuous_fresnelC.intervalIntegrable zm zp) fun z hz ↦ by
        have hz2 : z ^ 2 ≤ 1 / 2 := by
          have := pow_le_pow_left₀ (hzm_nn.trans hz.1) hz.2 2; nlinarith [hzp_sq, hsmall]
        rw [Real.fresnelC_def]
        have hint := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ ↦ (1 / 2 : ℝ))
          (hzm_nn.trans hz.1) intervalIntegrable_const
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.cos (Real.pi / 2 * t ^ 2)).intervalIntegrable
            0 z) fun t ht ↦ by
              have ht2 : t ^ 2 ≤ 1 / 2 := by nlinarith [ht.1, ht.2, hz2]
              rw [← Real.cos_pi_div_three]
              exact Real.strictAntiOn_cos.antitoneOn
                ⟨by positivity, by nlinarith [Real.pi_pos, ht2]⟩
                ⟨by positivity, by linarith [Real.pi_pos]⟩ (by nlinarith [Real.pi_pos, ht2])
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint; linarith
    have hlin : ∫ z in zm..zp, z / 2 = NF / 2 := by
      rw [intervalIntegral.integral_div, integral_id]
      linear_combination (1 / 2) * hzp_sq - (1 / 2) * hzm_sq + (1 / 2) * hsub
    exact (show (1 / 2 : ℝ) ≤ (steeringAmp NF ρ).re by
      rw [show (steeringAmp NF ρ).re = (∫ z in zm..zp, Real.fresnelC z) / NF by rw [hint_eq]; simp,
        le_div_iff₀ hNF]; linarith).trans (Complex.re_le_norm _)
  · refine (min_le_right _ _).trans ?_
    set a : ℝ := max zm (1 / 2)
    have hhalf_lt : 1 / 2 < zp := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    have hlen : NF / (2 * zp) ≤ zp - a := by
      rw [div_le_iff₀ (by positivity)]
      rcases le_or_gt (1 / 2) zm with h12 | h12
      · rw [show a = zm from max_eq_left h12]; nlinarith [hzp_sq, hzm_sq, hsub]
      · rw [show a = 1 / 2 from max_eq_right h12.le]
        rcases le_or_gt NF (1 / 4) with _ | _ <;> nlinarith [hzp_sq, hzm_nn, hsub, hlarge]
    have hS1 : 0 ≤ ∫ z in zm..a, Real.fresnelS z := by
      rcases le_or_gt (1 / 2) zm with h12 | h12
      · rw [show a = zm from max_eq_left h12, intervalIntegral.integral_same]
      · exact intervalIntegral.integral_nonneg (μ := volume) (le_max_left _ _) fun z hz ↦
          fresnelS_lower_bounds.1 z (hzm_nn.trans hz.1) (hz.2.trans_eq (max_eq_right h12.le))
    have hS2 : (zp - a) * (1 / 24) ≤ ∫ z in a..zp, Real.fresnelS z := by
      have h := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ : ℝ ↦ (1 / 24 : ℝ))
        (max_le hzm_le hhalf_lt.le) intervalIntegrable_const
        (Real.continuous_fresnelS.intervalIntegrable a zp)
        fun z hz ↦ fresnelS_lower_bounds.2 z ((le_max_right _ _).trans hz.1)
      rwa [intervalIntegral.integral_const, smul_eq_mul] at h
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (Real.continuous_fresnelS.intervalIntegrable zm a)
      (Real.continuous_fresnelS.intervalIntegrable a zp)
    have him : 1 / (48 * zp) ≤ -(steeringAmp NF ρ).im := by
      rw [show -(steeringAmp NF ρ).im = (∫ z in zm..zp, Real.fresnelS z) / NF by rw [hint_eq]; simp,
        le_div_iff₀ hNF, ← hsplit]
      have : 1 / (48 * zp) * NF = (NF / (2 * zp)) * (1 / 24) := by field_simp [hzp_pos.ne']; ring
      nlinarith
    exact him.trans ((le_abs_self _).trans (by rw [abs_neg]; exact Complex.abs_im_le_norm _))

/-- Strict positivity of the continuous-aperture steering gain for all `NF ≥ 0` and `ρ > 0`. -/
theorem steeringGain_pos {NF ρ : ℝ} (hNF : 0 ≤ NF) (hρ : 0 < ρ) : 0 < steeringGain NF ρ := by
  rcases hNF.eq_or_lt with rfl | hpos
  · simp
  · rw [steeringGain_def]
    have hnu : 0 < nuPlusParam NF ρ := by
      linarith [nuMinusParam_nonneg hpos.le hρ, nuPlusParam_sub_nuMinusParam NF ρ]
    exact sq_pos_of_pos ((lt_min (by norm_num) (div_pos one_pos (mul_pos (by norm_num)
      (Real.sqrt_pos.mpr (mul_pos two_pos hnu))))).trans_le (norm_steeringAmp_ge_of_pos hpos hρ))

/-- Uniform physical lower bound on the continuous steering field amplitude across all links `L`. -/
theorem norm_steeringAmp_ge_min (L : LinearApertureLink) :
    (1 / 96 : ℝ) * min 1
        (Real.sqrt (L.wavelength * L.distance) / max L.txApertureLen L.rxApertureLen) ≤
      ‖steeringAmp (fresnelNumber L) (apertureRatio L)‖ := by
  refine (le_min ((mul_le_of_le_one_right (by norm_num) (min_le_left _ _)).trans (by norm_num))
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans ?_)).trans
    (norm_steeringAmp_ge_of_pos (fresnelNumber_pos L) (apertureRatio_pos L))
  set M := max L.txApertureLen L.rxApertureLen
  have hM_pos : 0 < M := L.txApertureLen_pos.trans_le (le_max_left _ _)
  have hlamD : 0 < L.wavelength * L.distance := mul_pos L.wavelength_pos L.distance_pos
  have hnu : 2 * nuPlusParam (fresnelNumber L) (apertureRatio L) ≤
      (2 * M / Real.sqrt (L.wavelength * L.distance)) ^ 2 := by
    rw [← nuPlus_eq_nuPlusParam, nuPlus_def, div_pow, Real.sq_sqrt hlamD.le, mul_div_assoc',
      div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) L.wavelength_pos) L.distance_pos) hlamD]
    have := pow_le_pow_left₀ (by positivity [L.txApertureLen_pos, L.rxApertureLen_pos])
      (show L.txApertureLen + L.rxApertureLen ≤ 2 * M by
        linarith [le_max_left L.txApertureLen L.rxApertureLen,
          le_max_right L.txApertureLen L.rxApertureLen]) 2
    nlinarith
  have hnu_pos : 0 < Real.sqrt (2 * nuPlusParam (fresnelNumber L) (apertureRatio L)) := by
    rw [← nuPlus_eq_nuPlusParam]; exact Real.sqrt_pos.mpr (mul_pos two_pos (nuPlus_pos L))
  rw [show (1 / 96 : ℝ) * (Real.sqrt (L.wavelength * L.distance) / M) =
      1 / (48 * (2 * M / Real.sqrt (L.wavelength * L.distance))) by
    field_simp [hM_pos.ne', (Real.sqrt_pos.mpr hlamD).ne']; ring]
  exact div_le_div_of_nonneg_left zero_le_one (mul_pos (by norm_num) hnu_pos)
    (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hnu).trans_eq (Real.sqrt_sq (by positivity)))
      (by norm_num))

/-- Proposition 1(a) / Proposition S1 (`prop:amplitude`(a), `prop:sampling`) for focusing. -/
theorem rel_discreteFocusingGain_sub_continuous_le (L : LinearApertureLink) :
    ∃ C > 0, ∀ {N M : ℕ}, NyquistSampled L N M →
      |discreteFocusingGain L N M - focusingGain (fresnelNumber L)| ≤
        C * (1 / (N : ℝ) + 1 / (M : ℝ)) * focusingGain (fresnelNumber L) := by
  have hG := focusingGain_pos_of_nonneg (fresnelNumber_nonneg L)
  exact ⟨2 * Real.pi * fresnelNumber L / focusingGain (fresnelNumber L),
    div_pos (mul_pos (mul_pos two_pos Real.pi_pos) (fresnelNumber_pos L)) hG,
    fun {N M} hnyq ↦ (abs_discreteFocusingGain_sub_continuous_le L hnyq.1 hnyq.2.1).trans_eq
      (by field_simp [hG.ne'])⟩

/-- Proposition 1(a) / Proposition S1 (`prop:amplitude`(a), `prop:sampling`) for steering. -/
theorem rel_discreteSteeringGain_sub_continuous_le (L : LinearApertureLink) :
    ∃ C > 0, ∀ {N M : ℕ}, NyquistSampled L N M →
      |discreteSteeringGain L N M - steeringGain (fresnelNumber L) (apertureRatio L)| ≤
        C * (1 / (N : ℝ) + 1 / (M : ℝ)) * steeringGain (fresnelNumber L) (apertureRatio L) := by
  have hG := steeringGain_pos (fresnelNumber_nonneg L) (apertureRatio_pos L)
  set B := max (txFresnelNumber L + fresnelNumber L) (rxFresnelNumber L + fresnelNumber L)
  have hB : 0 < B :=
    (add_pos (txFresnelNumber_pos L) (fresnelNumber_pos L)).trans_le (le_max_left _ _)
  refine ⟨2 * Real.pi * B / steeringGain (fresnelNumber L) (apertureRatio L),
    div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hB) hG, fun {N M} hnyq ↦
      (abs_discreteSteeringGain_sub_continuous_le L hnyq.1 hnyq.2.1).trans ?_⟩
  have hle : (txFresnelNumber L + fresnelNumber L) / (N : ℝ) +
      (rxFresnelNumber L + fresnelNumber L) / (M : ℝ) ≤ B * (1 / (N : ℝ) + 1 / (M : ℝ)) := by
    rw [mul_add, mul_one_div, mul_one_div]
    exact add_le_add (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg N))
      (div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg M))
  exact (mul_le_mul_of_nonneg_left hle (mul_nonneg zero_le_two Real.pi_pos.le)).trans_eq
    (by field_simp [hG.ne'])

/-- Equal-aperture link family exhibiting simultaneous focusing and steering grating (alias) foci
at $N = M = 2k + 1$ when `NyquistSampled` is violated (`supplementary.tex:214-216`). -/
def gratingFocusLink (k : ℕ) (hk : 1 ≤ k) : LinearApertureLink where
  txApertureLen := 2 * (k : ℝ); rxApertureLen := 2 * (k : ℝ); distance := 1; wavelength := 1 / 2
  txApertureLen_pos := by have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity
  rxApertureLen_pos := by have : (0 : ℝ) < k := Nat.cast_pos.mpr hk; positivity
  distance_pos := one_pos; wavelength_pos := by norm_num

/-- **Grating-focus aliasing failure below Nyquist (`prop:amplitude`(a), `prop:sampling`)**:
for every $\varepsilon > 0$, there exists an equal-aperture link `L` and array sizes `N, M ≥ 2`
violating `NyquistSampled L N M` for which both discrete sums reach gain `1` while both
continuous gains lie strictly below $\varepsilon$. -/
theorem exists_grating_focus_of_violated_nyquist {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : LinearApertureLink) (N M : ℕ), L.txApertureLen = L.rxApertureLen ∧ 2 ≤ N ∧ 2 ≤ M ∧
      ¬ NyquistSampled L N M ∧ discreteFocusingGain L N M = 1 ∧ discreteSteeringGain L N M = 1 ∧
      focusingGain (fresnelNumber L) < ε ∧
      steeringGain (fresnelNumber L) (apertureRatio L) < ε := by
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ε⁻¹
  set k : ℕ := max 1 k₀; have hk1 : 1 ≤ k := le_max_left 1 k₀
  have hk_gt : ε⁻¹ < (k : ℝ) := hk₀.trans_le (Nat.cast_le.mpr (le_max_right 1 k₀))
  let L := gratingFocusLink k hk1; set N : ℕ := 2 * k + 1; have hN2 : 2 ≤ N := by omega
  have hNF : fresnelNumber L = 8 * (k : ℝ) ^ 2 := by
    rw [fresnelNumber_def]; dsimp [L, gratingFocusLink]; ring
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hN1 : (N : ℝ) - 1 = 2 * (k : ℝ) := by dsimp [N]; push_cast; ring
  have hnode : ∀ n : Fin N, uniformGridNode (2 * (k : ℝ)) N n = (n : ℝ) - (k : ℝ) := fun n ↦ by
    rw [uniformGridNode_eq_of_two_le hN2, hN1]; field_simp [hk_pos.ne']; ring
  have hexp_int : ∀ z : ℤ, Complex.exp (Complex.I * ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ)) = 1 :=
    fun z ↦ by
      rw [show Complex.I * ((2 * Real.pi * (z : ℝ) : ℝ) : ℂ) =
        (z : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I z
  have hinv_lt : (fresnelNumber L)⁻¹ < ε := by
    rw [hNF, inv_lt_comm₀ (by positivity) hε]; nlinarith
  have hone : ((1 / ((N : ℝ) * (N : ℝ)) : ℝ) : ℂ) * ((N : ℂ) * (N : ℂ)) = 1 := by
    have : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [this]
  have hw : wavenumber L = 4 * Real.pi := by rw [wavenumber_def]; dsimp [L, gratingFocusLink]; ring
  refine ⟨L, N, N, rfl, hN2, hN2,
    by rw [nyquistSampled_equal_iff L rfl N N, hNF]; rintro ⟨_, _, hlt, _⟩; nlinarith, ?_, ?_,
    (by rw [← continuousGain_focusing_eq]; exact
      (continuousGain_le_inv_fresnelNumber (fresnelNumber_pos L) 0 0 0 0).trans_lt hinv_lt),
    (by rw [← continuousGain_steering_eq]; exact
      (continuousGain_le_inv_fresnelNumber (fresnelNumber_pos L) _ _ 0 0).trans_lt hinv_lt)⟩
  · rw [discreteFocusingGain, discreteFocusingField]
    simp_rw [show ∀ n m : Fin N, Complex.exp (Complex.I * ((wavenumber L *
        uniformGridNode L.txApertureLen N n * uniformGridNode L.rxApertureLen N m /
          L.distance : ℝ) : ℂ)) = 1 from fun n m ↦ by
      change Complex.exp (Complex.I * ((wavenumber L * uniformGridNode (2 * (k : ℝ)) N n *
        uniformGridNode (2 * (k : ℝ)) N m / 1 : ℝ) : ℂ)) = 1
      rw [hw, hnode n, hnode m, div_one, show (4 * Real.pi * ((n : ℝ) - (k : ℝ)) *
          ((m : ℝ) - (k : ℝ)) : ℝ) = 2 * Real.pi *
            ((2 * ((n : ℤ) - (k : ℤ)) * ((m : ℤ) - (k : ℤ)) : ℤ) : ℝ) by push_cast; ring]
      exact hexp_int _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hone, norm_one, one_pow]
  · rw [discreteSteeringGain, discreteSteeringField]
    simp_rw [show ∀ n m : Fin N, Complex.exp (-Complex.I * ((wavenumber L *
        (uniformGridNode L.txApertureLen N n - uniformGridNode L.rxApertureLen N m) ^ 2 /
          (2 * L.distance) : ℝ) : ℂ)) = 1 from fun n m ↦ by
      change Complex.exp (-Complex.I * ((wavenumber L * (uniformGridNode (2 * (k : ℝ)) N n -
        uniformGridNode (2 * (k : ℝ)) N m) ^ 2 / (2 * 1) : ℝ) : ℂ)) = 1
      rw [hw, hnode n, hnode m, show -Complex.I * ((4 * Real.pi * (((n : ℝ) - (k : ℝ)) -
          ((m : ℝ) - (k : ℝ))) ^ 2 / (2 * 1) : ℝ) : ℂ) =
        Complex.I * ((2 * Real.pi * ((-(((n : ℤ) - (m : ℤ)) ^ 2) : ℤ) : ℝ) : ℝ) : ℂ) by
        push_cast; ring]
      exact hexp_int _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, hone, norm_one, one_pow]


end Papers.arxiv_2606_28454
