module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harald Hultin, Lucas Åkerstedt, B. L. G.
   Jonsson, "Investigation of the Asymptotic Properties of Active Impedance in Large Finite
   Array Antennas", arXiv:2608.17844 (v2), https://arxiv.org/abs/2608.17844v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Port Active/Passive Impedances, Rim Bounds, and Planar ARC Fourier Integrals

This module formalizes the port-level active and passive impedance equations, active reflection
coefficient (ARC), relative active-impedance error $\xi$, border-addition triangle-inequality
bounds, passive-impedance predictors $\xi_Z$, planar phased-array ARC Fourier series and
scan-angle integral formulas for inter-column coupling $\mathcal{C}_n$ from the first half of
Section II-E, and the Section V ARC sensitivity example of Hultin, Åkerstedt, and Jonsson
(`arXiv:2608.17844v2`).

## Main declarations

- `Papers.arxiv_2608_17844.activeImpedance`,
  `Papers.arxiv_2608_17844.activeImpedanceVec_eq_inv_diagonal_mulVec`,
  `Papers.arxiv_2608_17844.passiveImpedance_eq_div_of_singlePort`,
  `Papers.arxiv_2608_17844.activeReflectionCoeff`,
  `Papers.arxiv_2608_17844.relativeImpedanceError`:
  active/passive port impedances, ARC, and relative impedance deviation $\xi$.
- `Papers.arxiv_2608_17844.norm_singleBorderActiveImpedance_le`,
  `Papers.arxiv_2608_17844.norm_borderActiveImpedanceDelta_le`,
  `Papers.arxiv_2608_17844.xiZMax`, `Papers.arxiv_2608_17844.xiZClosest`,
  `Papers.arxiv_2608_17844.xiZClosest_le_xiZMax`:
  rim-addition active-impedance upper bound $N_B |Z_{p,cB}|$ and $\xi_Z$ predictors.
- `Papers.arxiv_2608_17844.planarArcFinite`,
  `Papers.arxiv_2608_17844.planarArcInfinite_ePlane_eq_arcFourierSeries`,
  `Papers.arxiv_2608_17844.columnCoupling_eq_fourier_integral`,
  `Papers.arxiv_2608_17844.columnCoupling_eq_scanAngle_integral`:
  planar ARC Fourier series, column-coupling integral, and scan-angle $\theta$ substitution.
- `Papers.arxiv_2608_17844.activeReflectionCoeff_mul_one_add`,
  `Papers.arxiv_2608_17844.amplifier_arc_sensitivity_example`:
  ARC perturbation identity under multiplicative relative error $\xi$ and the Section V amplifier
  safety-margin sensitivity example.

## Source correspondence

- `eq:actZ`, `eq:actZmat`, `eq:passZ`, `eq:ARC`, `eq:xi` (`bare_jrnl.tex:260-285`,
  `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.activeImpedance`,
  `Papers.arxiv_2608_17844.activeImpedanceVec_eq_inv_diagonal_mulVec`,
  `Papers.arxiv_2608_17844.passiveImpedance_eq_div_of_singlePort`,
  `Papers.arxiv_2608_17844.activeReflectionCoeff`,
  `Papers.arxiv_2608_17844.norm_activeReflectionCoeff_le_one`,
  `Papers.arxiv_2608_17844.approx_eq_mul_one_add_relativeImpedanceError`.
- `eq:badpred` & `eq:predZ` (`bare_jrnl.tex:290-313`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.norm_singleBorderActiveImpedance_le`,
  `Papers.arxiv_2608_17844.norm_borderActiveImpedanceDelta_le`,
  `Papers.arxiv_2608_17844.xiZClosest_le_xiZMax`.
- `eq:amitayPred` & `eq:amitayPredTheta` (`bare_jrnl.tex:322-352`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.planarArcFinite`,
  `Papers.arxiv_2608_17844.planarArcInfinite_ePlane_eq_arcFourierSeries`,
  `Papers.arxiv_2608_17844.columnCoupling_eq_fourier_integral`,
  `Papers.arxiv_2608_17844.columnCoupling_eq_scanAngle_integral`.
- Section V Discussion ARC sensitivity example (`bare_jrnl.tex:586`, `arXiv:2608.17844v2`):
  `Papers.arxiv_2608_17844.activeReflectionCoeff_mul_one_add`,
  `Papers.arxiv_2608_17844.amplifier_arc_sensitivity_example`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_17844

open Matrix MeasureTheory
open scoped Matrix

noncomputable section

/-! ### Active Impedance, Passive Impedance, ARC, and Relative Error -/

/-- Port active impedance $Z_{a,i} = I_{p,i}^{-1} \sum_j Z_{p,ij} I_{p,j}$ seen at port $i$
(`eq:actZ`, `bare_jrnl.tex:260-261`). -/
def activeImpedance {n : Type*} [Fintype n]
    (Z_p : Matrix n n ℂ) (I_p : n → ℂ) (i : n) : ℂ :=
  (I_p i)⁻¹ * ∑ j : n, Z_p i j * I_p j

theorem activeImpedance_def {n : Type*} [Fintype n]
    (Z_p : Matrix n n ℂ) (I_p : n → ℂ) (i : n) :
    activeImpedance Z_p I_p i = (I_p i)⁻¹ * ∑ j : n, Z_p i j * I_p j := by
  rfl

/-- Port active impedance vector $Z_a$ (`eq:actZmat`, `bare_jrnl.tex:265-266`). -/
def activeImpedanceVec {n : Type*} [Fintype n]
    (Z_p : Matrix n n ℂ) (I_p : n → ℂ) : n → ℂ :=
  fun i ↦ activeImpedance Z_p I_p i

@[simp]
theorem activeImpedanceVec_apply {n : Type*} [Fintype n]
    (Z_p : Matrix n n ℂ) (I_p : n → ℂ) (i : n) :
    activeImpedanceVec Z_p I_p i = activeImpedance Z_p I_p i := by
  rfl

/-- Matrix form $Z_a = \mathrm{diag}(I_p)^{-1} Z_p I_p$ when all port currents are nonzero
(`eq:actZmat`, `bare_jrnl.tex:265-266`). -/
theorem activeImpedanceVec_eq_inv_diagonal_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (Z_p : Matrix n n ℂ) {I_p : n → ℂ} (hI : ∀ i : n, I_p i ≠ 0) :
    activeImpedanceVec Z_p I_p = ((Matrix.diagonal I_p)⁻¹ * Z_p) *ᵥ I_p := by
  have hdiag_inv : (Matrix.diagonal I_p)⁻¹ = Matrix.diagonal (fun i ↦ (I_p i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    have h1 : (fun i ↦ I_p i * (I_p i)⁻¹) = fun _ ↦ (1 : ℂ) := by
      ext i
      exact mul_inv_cancel₀ (hI i)
    rw [h1, Matrix.diagonal_one]
  rw [hdiag_inv]
  ext i
  simp only [activeImpedanceVec, activeImpedance, Matrix.mulVec, dotProduct, Matrix.diagonal_mul]
  rw [Finset.mul_sum]
  simp only [mul_assoc]

/-- Single-port excitation formula $Z_{p,ij} = V_{p,i} / I_{p,j}$ when $I_{p,k} = 0$ for $k \ne j$
(`eq:passZ`, `bare_jrnl.tex:270-271`). -/
theorem passiveImpedance_eq_div_of_singlePort {n : Type*} [Fintype n]
    (Z_p : Matrix n n ℂ) {I_p : n → ℂ} (i j : n)
    (hIj : I_p j ≠ 0) (hk : ∀ k : n, k ≠ j → I_p k = 0) :
    (Z_p *ᵥ I_p) i / I_p j = Z_p i j := by
  have hsum : (Z_p *ᵥ I_p) i = Z_p i j * I_p j := by
    simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · intro k _ hkj
      rw [hk k hkj, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum, mul_div_cancel_right₀ _ hIj]

/-- Active Reflection Coefficient $\Gamma_{a,i} = (Z_{a,i} - Z_0) / (Z_{a,i} + Z_0)$ for real
characteristic impedance $Z_0$ (`eq:ARC`, `bare_jrnl.tex:277-278`). -/
def activeReflectionCoeff (Z_0 : ℝ) (Z_ai : ℂ) : ℂ :=
  (Z_ai - (Z_0 : ℂ)) / (Z_ai + (Z_0 : ℂ))

theorem activeReflectionCoeff_def (Z_0 : ℝ) (Z_ai : ℂ) :
    activeReflectionCoeff Z_0 Z_ai = (Z_ai - (Z_0 : ℂ)) / (Z_ai + (Z_0 : ℂ)) := by
  rfl

/-- For positive reference impedance $Z_0 > 0$ and nonnegative port resistance
$\mathrm{Re}(Z_{a,i}) \ge 0$, the ARC denominator is nonzero and $|\Gamma_{a,i}| \le 1$. -/
theorem norm_activeReflectionCoeff_le_one {Z_0 : ℝ} {Z_ai : ℂ}
    (hZ0 : 0 < Z_0) (hre : 0 ≤ Z_ai.re) :
    Z_ai + (Z_0 : ℂ) ≠ 0 ∧ ‖activeReflectionCoeff Z_0 Z_ai‖ ≤ 1 := by
  have hden_pos : 0 < (Z_ai + (Z_0 : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hden_ne : Z_ai + (Z_0 : ℂ) ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_re] at hden_pos
    exact lt_irrefl 0 hden_pos
  refine ⟨hden_ne, ?_⟩
  rw [activeReflectionCoeff, norm_div]
  have hden_norm_pos : 0 < ‖Z_ai + (Z_0 : ℂ)‖ := norm_pos_iff.mpr hden_ne
  rw [div_le_one hden_norm_pos]
  have hsq : ‖Z_ai - (Z_0 : ℂ)‖ ^ 2 ≤ ‖Z_ai + (Z_0 : ℂ)‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
      Complex.ofReal_im, sub_zero, Complex.add_re, Complex.add_im, add_zero]
    nlinarith
  exact le_of_sq_le_sq hsq hden_norm_pos.le

/-- Relative error $\xi = (\tilde{Z}_a - Z_{a,c}) / Z_{a,c}$ (`eq:xi`, `bare_jrnl.tex:284-285`). -/
def relativeImpedanceError (Z_ac Z_approx : ℂ) : ℂ :=
  (Z_approx - Z_ac) / Z_ac

/-- Exact multiplicative relation $\tilde{Z}_a = Z_{a,c}(1 + \xi)$ (`eq:xi`,
`bare_jrnl.tex:284-285`). -/
theorem approx_eq_mul_one_add_relativeImpedanceError {Z_ac Z_approx : ℂ} (hZ : Z_ac ≠ 0) :
    Z_approx = Z_ac * (1 + relativeImpedanceError Z_ac Z_approx) := by
  rw [relativeImpedanceError]
  field_simp [hZ]
  ring

/-! ### Border-Addition Coupling Bounds and Impedance Predictors $\xi_Z$ -/

/-- Triangle-inequality bound when adding a single border element $b$ under uniform port current
amplitude $|I_{p,b}| = |I_{p,c}|$ (`bare_jrnl.tex:290-297`). -/
theorem norm_singleBorderActiveImpedance_le {Z_ac Z_pcb I_b I_c : ℂ}
    (hIc : I_c ≠ 0) (hamp : ‖I_b‖ = ‖I_c‖) :
    ‖Z_ac + Z_pcb * (I_b / I_c)‖ ≤ ‖Z_ac‖ + ‖Z_pcb‖ := by
  have hnorm_div : ‖I_b / I_c‖ = 1 := by
    rw [norm_div, hamp, div_self (norm_ne_zero_iff.mpr hIc)]
  calc
    ‖Z_ac + Z_pcb * (I_b / I_c)‖
        ≤ ‖Z_ac‖ + ‖Z_pcb * (I_b / I_c)‖ := norm_add_le _ _
    _ = ‖Z_ac‖ + ‖Z_pcb‖ := by rw [norm_mul, hnorm_div, mul_one]

/-- Change $\Delta Z_{a,c} = I_{p,c}^{-1} \sum_{m \in E_B} Z_{p,cm} I_{p,m}$ in center-element
active impedance contributed by a set $E_B$ of added border elements (`bare_jrnl.tex:298-303`). -/
def borderActiveImpedanceDelta {n : Type*}
    (Z_p : Matrix n n ℂ) (I_p : n → ℂ) (E_B : Finset n) (c : n) : ℂ :=
  (I_p c)⁻¹ * ∑ m ∈ E_B, Z_p c m * I_p m

/-- Average passive coupling magnitude $|Z_{p,cB}| = |E_B|^{-1} \sum_{m \in E_B} |Z_{p,cm}|$ over
the border rim $E_B$ (`bare_jrnl.tex:298-303`). -/
def borderAvgCoupling {n : Type*}
    (Z_p : Matrix n n ℂ) (E_B : Finset n) (c : n) : ℝ :=
  (∑ m ∈ E_B, ‖Z_p c m‖) / (E_B.card : ℝ)

/-- Upper bound $|\Delta Z_{a,c}| \le \sum_{m \in E_B} |Z_{p,cm}| = N_B |Z_{p,cB}|$ under
uniform-amplitude border port currents (`eq:badpred`, `bare_jrnl.tex:300-301`). -/
theorem norm_borderActiveImpedanceDelta_le {n : Type*}
    (Z_p : Matrix n n ℂ) {I_p : n → ℂ} {E_B : Finset n} {c : n}
    (hIc : I_p c ≠ 0) (hEB : E_B.Nonempty) (hamp : ∀ m ∈ E_B, ‖I_p m‖ ≤ ‖I_p c‖) :
    ‖borderActiveImpedanceDelta Z_p I_p E_B c‖ ≤ ∑ m ∈ E_B, ‖Z_p c m‖ ∧
      ∑ m ∈ E_B, ‖Z_p c m‖ = (E_B.card : ℝ) * borderAvgCoupling Z_p E_B c := by
  have hIc_pos : 0 < ‖I_p c‖ := norm_pos_iff.mpr hIc
  refine ⟨?_, ?_⟩
  · rw [borderActiveImpedanceDelta, norm_mul, norm_inv]
    have hsum1 : ‖∑ m ∈ E_B, Z_p c m * I_p m‖ ≤ ∑ m ∈ E_B, ‖Z_p c m * I_p m‖ :=
      norm_sum_le E_B _
    have hsum2 : ∑ m ∈ E_B, ‖Z_p c m * I_p m‖ ≤ (∑ m ∈ E_B, ‖Z_p c m‖) * ‖I_p c‖ := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hamp m hm) (norm_nonneg _)
    calc
      ‖I_p c‖⁻¹ * ‖∑ m ∈ E_B, Z_p c m * I_p m‖
          ≤ ‖I_p c‖⁻¹ * ((∑ m ∈ E_B, ‖Z_p c m‖) * ‖I_p c‖) :=
            mul_le_mul_of_nonneg_left (hsum1.trans hsum2) (inv_nonneg.mpr hIc_pos.le)
      _ = ∑ m ∈ E_B, ‖Z_p c m‖ := by
            rw [mul_comm _ ‖I_p c‖, ← mul_assoc, inv_mul_cancel₀ hIc_pos.ne', one_mul]
  · have hcard : (E_B.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hEB)
    rw [borderAvgCoupling, mul_div_cancel₀ _ hcard]

/-- Maximum-rim passive-impedance error predictor
$\xi_Z = (\max_{j \in E_B} |Z_{p,cj}|) / |Z_{p,cc}|$ (`bare_jrnl.tex:306-308`). -/
def xiZMax {n : Type*} (Z_p : Matrix n n ℂ) (E_B : Finset n) (c : n) : ℝ :=
  if h : E_B.Nonempty then (E_B.sup' h fun j ↦ ‖Z_p c j‖) / ‖Z_p c c‖ else 0

/-- Single-border-element passive-impedance predictor $\xi_{Z,\mathrm{closest}} =
|Z_{p,cj}| / |Z_{p,cc}|$ (`eq:predZ`, `bare_jrnl.tex:310-313`). -/
def xiZClosest {n : Type*} (Z_p : Matrix n n ℂ) (c j : n) : ℝ :=
  ‖Z_p c j‖ / ‖Z_p c c‖

/-- For every border port $j \in E_B$, the single-port estimator is bounded above by the exact
rim maximum $\xi_Z$. -/
theorem xiZClosest_le_xiZMax {n : Type*} (Z_p : Matrix n n ℂ) {E_B : Finset n} (c : n)
    {j : n} (hj : j ∈ E_B) :
    xiZClosest Z_p c j ≤ xiZMax Z_p E_B c := by
  have hEB : E_B.Nonempty := ⟨j, hj⟩
  simp only [xiZClosest, xiZMax, hEB, ↓reduceDIte]
  exact div_le_div_of_nonneg_right (Finset.le_sup' (fun k ↦ ‖Z_p c k‖) hj) (norm_nonneg _)

/-! ### Planar Array ARC Fourier Series and Column-Coupling Scan-Angle Integral -/

/-- Active reflection coefficient $\Gamma_{a,[p,q]}(\psi_x, \psi_y)$ of a finite planar
$M \times N$ array under uniform-amplitude progressive phase excitation
(`bare_jrnl.tex:322-324`). -/
def planarArcFinite {M N : ℕ}
    (S : Matrix (Fin M × Fin N) (Fin M × Fin N) ℂ)
    (pq : Fin M × Fin N) (ψ_x ψ_y : ℝ) : ℂ :=
  ∑ mn : Fin M × Fin N,
    S pq mn *
      Complex.exp (Complex.I * ((mn.1.1 : ℂ) * (ψ_y : ℂ) + (mn.2.1 : ℂ) * (ψ_x : ℂ)))

/-- Inter-column coupling $\mathcal{C}_n = \sum_{m \in \mathbb{Z}} S_{m,n}$ of a translation-
invariant infinite planar array (`bare_jrnl.tex:326-329`). -/
def columnCoupling (S : ℤ × ℤ → ℂ) (n : ℤ) : ℂ :=
  ∑' m : ℤ, S (m, n)

/-- E-plane ($\psi_y = 0$) active reflection coefficient Fourier series
$\Gamma_a(\psi) = \sum_{n \in \mathbb{Z}} \mathcal{C}_n \exp(i n \psi)$
(`bare_jrnl.tex:326-329`). -/
def arcFourierSeries (C : ℤ → ℂ) (ψ : ℝ) : ℂ :=
  ∑' n : ℤ, C n * Complex.exp (Complex.I * (n : ℂ) * (ψ : ℂ))

/-- For an absolutely summable 2D infinite-array scattering kernel $S_{m,n}$, the column couplings
$\mathcal{C}_n$ are absolutely summable and the E-plane ($\psi_y = 0$) double series reduces to
the 1D column-coupling Fourier series (`bare_jrnl.tex:326-329`). -/
theorem planarArcInfinite_ePlane_eq_arcFourierSeries {S : ℤ × ℤ → ℂ}
    (hS : Summable fun mn : ℤ × ℤ ↦ ‖S mn‖) (ψ_x : ℝ) :
    (Summable fun n : ℤ ↦ ‖columnCoupling S n‖) ∧
      (∑' mn : ℤ × ℤ, S mn * Complex.exp (Complex.I * (mn.2 : ℂ) * (ψ_x : ℂ))) =
        arcFourierSeries (columnCoupling S) ψ_x := by
  have hS_swap : Summable fun nm : ℤ × ℤ ↦ ‖S (nm.2, nm.1)‖ :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hS
  have hcol_norm : Summable fun n : ℤ ↦ ‖columnCoupling S n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_tsum_le_tsum_norm (hS_swap.prod_factor n)) ?_
    exact hS_swap.prod
  refine ⟨hcol_norm, ?_⟩
  let f : ℤ × ℤ → ℂ := fun mn ↦ S mn * Complex.exp (Complex.I * (mn.2 : ℂ) * (ψ_x : ℂ))
  have hf_norm : ∀ mn : ℤ × ℤ, ‖f mn‖ = ‖S mn‖ := by
    intro mn
    rw [norm_mul]
    have hexp :
        Complex.I * (mn.2 : ℂ) * (ψ_x : ℂ) = (((mn.2 : ℝ) * ψ_x : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hf_sum : Summable f := Summable.of_norm (by simpa [hf_norm] using hS)
  have hf_swap : (∑' mn : ℤ × ℤ, f mn) = ∑' nm : ℤ × ℤ, f (nm.2, nm.1) :=
    ((Equiv.prodComm ℤ ℤ).tsum_eq f).symm
  rw [hf_swap]
  have hprod : Summable fun nm : ℤ × ℤ ↦ f (nm.2, nm.1) :=
    (Equiv.prodComm ℤ ℤ).summable_iff.mpr hf_sum
  rw [hprod.tsum_prod]
  simp only [f, tsum_mul_right, columnCoupling, arcFourierSeries]

private local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) :=
  ⟨by positivity⟩

/-- Fourier coefficient integral recovery of the inter-column coupling
$\mathcal{C}_n = \frac{1}{2\pi} \int_{-\pi}^{\pi} \Gamma_a(\psi) \exp(-i n \psi)\, d\psi$
(`eq:amitayPred`, `bare_jrnl.tex:334-335`). -/
theorem columnCoupling_eq_fourier_integral {C : ℤ → ℂ}
    (hC : Summable fun n : ℤ ↦ ‖C n‖) (n : ℤ) :
    C n =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ ψ in (-Real.pi)..Real.pi,
          arcFourierSeries C ψ * Complex.exp (-Complex.I * (n : ℂ) * (ψ : ℂ)) := by
  let F : AddCircle (2 * Real.pi) → ℂ := fun z ↦ ∑' m : ℤ, fourier m z • C m
  have hcoeff : fourierCoeff F n = C n :=
    congrFun (fourierCoeff_tsum_fourier_smul (T := 2 * Real.pi) hC) n
  have hint := fourierCoeff_eq_intervalIntegral F n (-Real.pi)
  rw [hcoeff] at hint
  have hupper : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hupper] at hint
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have hF_real : ∀ ψ : ℝ, F (ψ : AddCircle (2 * Real.pi)) = arcFourierSeries C ψ := by
    intro ψ
    simp only [F, arcFourierSeries]
    refine tsum_congr fun m ↦ ?_
    rw [@fourier_coe_apply (2 * Real.pi) m ψ, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    field_simp [hpi]
  have hintegrand :
      ∀ ψ : ℝ,
        fourier (-n) (ψ : AddCircle (2 * Real.pi)) •
            F (ψ : AddCircle (2 * Real.pi)) =
          arcFourierSeries C ψ * Complex.exp (-Complex.I * (n : ℂ) * (ψ : ℂ)) := by
    intro ψ
    rw [hF_real ψ, @fourier_coe_apply (2 * Real.pi) (-n) ψ, smul_eq_mul, mul_comm]
    congr 2
    push_cast
    field_simp [hpi]
  rw [hint, Complex.real_smul]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat]
  congr 1
  exact intervalIntegral.integral_congr fun ψ _ ↦ hintegrand ψ

/-- Progressive inter-element phase $\varphi(\theta) = k d \sin\theta$ at scan angle $\theta$ from
boresight (`bare_jrnl.tex:342-352`). -/
def progressivePhase (k d θ : ℝ) : ℝ :=
  k * d * Real.sin θ

/-- Scan-angle substitution formula for column coupling $\mathcal{C}_n$ when $k d \ge \pi$
(covering $d \ge \lambda / 2$, e.g. $d = \lambda/2$ and $d = 0.6\lambda$; `eq:amitayPredTheta`,
`bare_jrnl.tex:342-352`). -/
theorem columnCoupling_eq_scanAngle_integral {C : ℤ → ℂ}
    (hC : Summable fun n : ℤ ↦ ‖C n‖) {k d : ℝ} (hkd : Real.pi ≤ k * d) (n : ℤ) :
    let Γ_hat : ℝ → ℂ := fun θ ↦ arcFourierSeries C (progressivePhase k d θ)
    C n =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ ψ in (-Real.pi)..Real.pi,
          Γ_hat (Real.arcsin (ψ / (k * d))) *
            Complex.exp (-Complex.I * (n : ℂ) * (ψ : ℂ)) := by
  intro Γ_hat
  rw [columnCoupling_eq_fourier_integral hC n]
  congr 1
  have hkd_pos : 0 < k * d := lt_of_lt_of_le Real.pi_pos hkd
  refine intervalIntegral.integral_congr fun ψ hψ ↦ ?_
  rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hψ
  rcases hψ with ⟨hlo, hhi⟩
  have h1 : -1 ≤ ψ / (k * d) := (le_div_iff₀ hkd_pos).mpr (by linarith)
  have h2 : ψ / (k * d) ≤ 1 := (div_le_iff₀ hkd_pos).mpr (by linarith)
  have hphase : progressivePhase k d (Real.arcsin (ψ / (k * d))) = ψ := by
    rw [progressivePhase, Real.sin_arcsin h1 h2, mul_div_cancel₀ _ hkd_pos.ne']
  simp only [Γ_hat, hphase]

/-! ### ARC Perturbation Sensitivity (Section V Discussion) -/

/-- Exact ARC perturbation induced by a multiplicative relative active-impedance error
$\tilde{Z}_a = Z_a (1 + \xi)$ (`eq:ARC`, `eq:xi`, Section V Discussion,
`bare_jrnl.tex:277-285, 586`). -/
theorem activeReflectionCoeff_mul_one_add {Z_0 : ℝ} {Z_a ξ : ℂ}
    (h1 : Z_a + (Z_0 : ℂ) ≠ 0) (h2 : Z_a * (1 + ξ) + (Z_0 : ℂ) ≠ 0) :
    activeReflectionCoeff Z_0 (Z_a * (1 + ξ)) - activeReflectionCoeff Z_0 Z_a =
      (2 * (Z_0 : ℂ) * Z_a * ξ) / ((Z_a + (Z_0 : ℂ)) * (Z_a * (1 + ξ) + (Z_0 : ℂ))) := by
  rw [activeReflectionCoeff, activeReflectionCoeff]
  field_simp [h1, h2]
  ring

/-- Section V Discussion amplifier safety-margin sensitivity example (`bare_jrnl.tex:586`):
starting from real nominal active impedance $Z_a$ with $\Gamma_a = 0.167 < 0.2$ (at $Z_0 > 0$),
a $+1\%$ active-impedance error keeps $|\Gamma_a| < 0.2$ (with $\Gamma_a \approx 0.172$), whereas
a $+10\%$ error pushes $|\Gamma_a| > 0.2$ (with $\Gamma_a \approx 0.213$). -/
theorem amplifier_arc_sensitivity_example {Z_0 Z_a : ℝ}
    (hZ0 : 0 < Z_0) (hARC : activeReflectionCoeff Z_0 (Z_a : ℂ) = ((167 / 1000 : ℝ) : ℂ)) :
    (‖activeReflectionCoeff Z_0 ((Z_a : ℂ) * (1 + (1 / 100 : ℂ)))‖ < (2 / 10 : ℝ) ∧
      |((activeReflectionCoeff Z_0 ((Z_a : ℂ) * (1 + (1 / 100 : ℂ)))).re) -
        (172 / 1000 : ℝ)| < (5 / 10000 : ℝ)) ∧
      ((2 / 10 : ℝ) < ‖activeReflectionCoeff Z_0 ((Z_a : ℂ) * (1 + (1 / 10 : ℂ)))‖ ∧
        |((activeReflectionCoeff Z_0 ((Z_a : ℂ) * (1 + (1 / 10 : ℂ)))).re) -
          (213 / 1000 : ℝ)| < (5 / 10000 : ℝ)) := by
  have hden_ne : Z_a + Z_0 ≠ 0 := by
    intro h0
    have h0c : (Z_a : ℂ) + (Z_0 : ℂ) = 0 := by exact_mod_cast h0
    rw [activeReflectionCoeff, h0c, div_zero] at hARC
    have hre := congrArg Complex.re hARC
    norm_num at hre
  have hZa_eq : Z_a = (1167 / 833 : ℝ) * Z_0 := by
    have hreal : (Z_a - Z_0) / (Z_a + Z_0) = 167 / 1000 := by
      have hre := congrArg Complex.re hARC
      have hcast :
          activeReflectionCoeff Z_0 (Z_a : ℂ) = (((Z_a - Z_0) / (Z_a + Z_0) : ℝ) : ℂ) := by
        rw [activeReflectionCoeff]
        push_cast
        rfl
      rw [hcast, Complex.ofReal_re, Complex.ofReal_re] at hre
      exact hre
    rw [div_eq_iff hden_ne] at hreal
    linarith
  have h1pct :
      activeReflectionCoeff Z_0 ((Z_a : ℂ) * (1 + (1 / 100 : ℂ))) =
        ((34567 / 201167 : ℝ) : ℂ) := by
    have hreal :
        (Z_a * (1 + 1 / 100 : ℝ) - Z_0) / (Z_a * (1 + 1 / 100 : ℝ) + Z_0) =
          34567 / 201167 := by
      rw [hZa_eq]
      have hden : (1167 / 833 * Z_0) * (1 + 1 / 100 : ℝ) + Z_0 ≠ 0 := by positivity
      field_simp [hden]
      ring
    calc
      activeReflectionCoeff Z_0 ((Z_a : ℂ) * (1 + (1 / 100 : ℂ)))
          = (((Z_a * (1 + 1 / 100 : ℝ) - Z_0) /
              (Z_a * (1 + 1 / 100 : ℝ) + Z_0) : ℝ) : ℂ) := by
            rw [activeReflectionCoeff]
            push_cast
            rfl
      _ = ((34567 / 201167 : ℝ) : ℂ) := by rw [hreal]
  have h10pct :
      activeReflectionCoeff Z_0 ((Z_a : ℂ) * (1 + (1 / 10 : ℂ))) =
        ((4507 / 21167 : ℝ) : ℂ) := by
    have hreal :
        (Z_a * (1 + 1 / 10 : ℝ) - Z_0) / (Z_a * (1 + 1 / 10 : ℝ) + Z_0) =
          4507 / 21167 := by
      rw [hZa_eq]
      have hden : (1167 / 833 * Z_0) * (1 + 1 / 10 : ℝ) + Z_0 ≠ 0 := by positivity
      field_simp [hden]
      ring
    calc
      activeReflectionCoeff Z_0 ((Z_a : ℂ) * (1 + (1 / 10 : ℂ)))
          = (((Z_a * (1 + 1 / 10 : ℝ) - Z_0) /
              (Z_a * (1 + 1 / 10 : ℝ) + Z_0) : ℝ) : ℂ) := by
            rw [activeReflectionCoeff]
            push_cast
            rfl
      _ = ((4507 / 21167 : ℝ) : ℂ) := by rw [hreal]
  rw [h1pct, h10pct, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Complex.ofReal_re, Complex.ofReal_re]
  norm_num

end

end Papers.arxiv_2608_17844
