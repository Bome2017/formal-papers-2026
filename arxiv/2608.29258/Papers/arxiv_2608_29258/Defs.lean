module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D semilinear
Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Group.RadialFunction
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions, Critical Exponents, and Riemann Kernels (`arXiv:2608.29258`)

Foundational definitions for Qianqian Li, Qiao Xin, and Huicheng Yin,
*Global small data radial symmetric solutions of 3D semilinear Euler-Poisson-Darboux equations*
(`arXiv:2608.29258`).

## Main declarations

* **Critical exponents & parameter admissibility (§1, §4)**:
  `straussExponent`, `fujitaExponent`, `critExponent`, `critExponent_three_of_le`,
  `critExponent_three_of_ge`, `max_five_thirds_one_add_two_div_of_ge_three`,
  `regime_dichotomy_of_gt_critExponent`, `liouvilleA`, `liouvilleLambda`, `nonlinearBeta`,
  `epdConst`, `IsAdmissibleKappa`, `exists_admissible_kappa`.
* **Cauchy problem & Riemann kernels (§1–§2)**:
  `IsRadialSpacetime`, `IsEPDSol`, `epdD`, `epdQ`, `epdZ`, `epdAuxF`, `epdKernel`,
  `epdRiemannKernel`, `epdK1`, `epdK0`, `radialSlice`, `psiZero`, `psiOne`, `psiLin`, `wLin`,
  `nonlinearSource`, `psiNonlin`, `nonlinOp`, `fixedPtOp`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex`:
  - Section 1 (`\label{Sec1}`, `\eqref{qq:1}`, `\eqref{YHC-02}`, `\eqref{YHC-03}`,
    `\eqref{qq:method-kernel}`, `\eqref{Q2-02}`).
  - Section 2 (`\label{liou}`, `\eqref{eq:K01}`).
  - Section 4 (`\eqref{eq:kappa-range}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open InnerProductSpace Laplacian

namespace Papers.arxiv_2608_29258

/-! ### 1. Critical Exponents and Parameter Identities (§1, §4) -/

section Exponents

/-- Strauss critical exponent `p_s(z) = (z + 1 + √(z² + 10z - 7)) / (2(z - 1))` for `z > 1`. -/
def straussExponent (z : ℝ) : ℝ :=
  (z + 1 + Real.sqrt (z ^ 2 + 10 * z - 7)) / (2 * (z - 1))

theorem straussExponent_def (z : ℝ) :
    straussExponent z = (z + 1 + Real.sqrt (z ^ 2 + 10 * z - 7)) / (2 * (z - 1)) := by rfl

/-- In dimension `3 + μ`, `straussExponent (3 + μ)` matches
`(μ + 4 + √(μ² + 16μ + 32)) / (2(μ + 2))`. -/
theorem straussExponent_three_add (μ : ℝ) :
    straussExponent (3 + μ) = (μ + 4 + Real.sqrt (μ ^ 2 + 16 * μ + 32)) / (2 * (μ + 2)) := by
  rw [straussExponent_def]
  have h1 : 3 + μ + 1 = μ + 4 := by ring
  have h2 : (3 + μ) ^ 2 + 10 * (3 + μ) - 7 = μ ^ 2 + 16 * μ + 32 := by ring
  have h3 : 2 * (3 + μ - 1) = 2 * (μ + 2) := by ring
  rw [h1, h2, h3]

/-- The Strauss exponent `p_s(z)` is the positive root of `(z - 1) p² - (z + 1) p - 2 = 0` for
`z > 1`. -/
theorem straussExponent_quadratic {z : ℝ} (hz : 1 < z) :
    (z - 1) * (straussExponent z) ^ 2 - (z + 1) * straussExponent z - 2 = 0 ∧
      1 < straussExponent z := by
  have hz1 : 0 < z - 1 := sub_pos.mpr hz
  have hdisc : 0 ≤ z ^ 2 + 10 * z - 7 := by nlinarith
  have hsq : Real.sqrt (z ^ 2 + 10 * z - 7) ^ 2 = z ^ 2 + 10 * z - 7 := Real.sq_sqrt hdisc
  have hsqrt_gt : z - 3 < Real.sqrt (z ^ 2 + 10 * z - 7) := by
    nlinarith [Real.sqrt_nonneg (z ^ 2 + 10 * z - 7)]
  refine ⟨?_, ?_⟩
  · rw [straussExponent_def]
    field_simp [hz1.ne']
    ring_nf at hsq ⊢
    nlinarith [hsq]
  · rw [straussExponent_def, lt_div_iff₀ (by linarith), one_mul]
    linarith

/-- Fujita critical exponent `p_f(n) = 1 + 2 / n` (`n ≥ 1`). -/
def fujitaExponent (n : ℕ) : ℝ := 1 + 2 / (n : ℝ)

theorem fujitaExponent_def (n : ℕ) : fujitaExponent n = 1 + 2 / (n : ℝ) := by rfl

@[simp, grind =]
theorem fujitaExponent_three : fujitaExponent 3 = 5 / 3 := by
  rw [fujitaExponent_def]; norm_num

/-- Competing critical exponent `p_crit(n, μ) = max (p_s(n + μ)) (p_f(n))`. -/
def critExponent (n : ℕ) (μ : ℝ) : ℝ :=
  max (straussExponent ((n : ℝ) + μ)) (fujitaExponent n)

theorem critExponent_def (n : ℕ) (μ : ℝ) :
    critExponent n μ = max (straussExponent ((n : ℝ) + μ)) (fujitaExponent n) := by rfl

private lemma straussExponent_three_add_le_five_thirds_iff {μ : ℝ} (hμ : 0 < μ) :
    straussExponent (3 + μ) ≤ 5 / 3 ↔ 14 / 5 ≤ μ := by
  rw [straussExponent_three_add, div_le_div_iff₀ (by linarith) three_pos]
  have hdisc : 0 ≤ μ ^ 2 + 16 * μ + 32 := by positivity
  have hsq : Real.sqrt (μ ^ 2 + 16 * μ + 32) ^ 2 = μ ^ 2 + 16 * μ + 32 := Real.sq_sqrt hdisc
  constructor
  · intro h
    have h1 : 3 * Real.sqrt (μ ^ 2 + 16 * μ + 32) ≤ 7 * μ + 8 := by linarith
    have h2 : 9 * (μ ^ 2 + 16 * μ + 32) ≤ (7 * μ + 8) ^ 2 := by
      have hsq_le := pow_le_pow_left₀ (by positivity) h1 2
      nlinarith [hsq]
    nlinarith
  · intro h
    have h1 : 9 * (μ ^ 2 + 16 * μ + 32) ≤ (7 * μ + 8) ^ 2 := by nlinarith
    have h2 : (3 * Real.sqrt (μ ^ 2 + 16 * μ + 32)) ^ 2 ≤ (7 * μ + 8) ^ 2 := by nlinarith [hsq]
    have h3 : 3 * Real.sqrt (μ ^ 2 + 16 * μ + 32) ≤ 7 * μ + 8 := by
      nlinarith [Real.sqrt_nonneg (μ ^ 2 + 16 * μ + 32)]
    linarith

/-- At `n = 3` and `μ = 14 / 5`, `p_s(3 + 14 / 5) = 5 / 3`. -/
theorem straussExponent_three_add_fourteen_fifths :
    straussExponent (3 + 14 / 5) = 5 / 3 := by
  rw [straussExponent_three_add]
  have h : (14 / 5 : ℝ) ^ 2 + 16 * (14 / 5) + 32 = (46 / 5 : ℝ) ^ 2 := by norm_num
  rw [h, Real.sqrt_sq (by norm_num)]
  norm_num

/-- For `0 < μ ≤ 14 / 5`, `p_crit(3, μ) = p_s(3 + μ)`. -/
theorem critExponent_three_of_le {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 14 / 5) :
    critExponent 3 μ = straussExponent (3 + μ) := by
  rw [critExponent_def, fujitaExponent_three, Nat.cast_ofNat]
  refine max_eq_left ?_
  by_contra hlt
  push Not at hlt
  have hge := (straussExponent_three_add_le_five_thirds_iff hμ0).mp hlt.le
  rcases eq_or_lt_of_le hμ1 with rfl | hlt_mu
  · rw [straussExponent_three_add_fourteen_fifths] at hlt; linarith
  · linarith

/-- For `μ ≥ 14 / 5`, `p_crit(3, μ) = p_f(3) = 5 / 3`. -/
theorem critExponent_three_of_ge {μ : ℝ} (hμ : 14 / 5 ≤ μ) :
    critExponent 3 μ = 5 / 3 := by
  rw [critExponent_def, fujitaExponent_three, Nat.cast_ofNat]
  exact max_eq_right ((straussExponent_three_add_le_five_thirds_iff (by linarith)).mpr hμ)

/-- Equation `\eqref{YHC-02}`: for `μ ≥ 3`, `max (5 / 3) (1 + 2 / μ) = 5 / 3`. -/
theorem max_five_thirds_one_add_two_div_of_ge_three {μ : ℝ} (hμ : 3 ≤ μ) :
    max (5 / 3 : ℝ) (1 + 2 / μ) = 5 / 3 := by
  refine max_eq_left ?_
  rw [show (5 / 3 : ℝ) = 1 + 2 / 3 by norm_num]
  gcongr

/-- Remark `\label{re1}` parameter decomposition for **Open question (A1)**: whenever `μ ≥ 14 / 5`
and `p > critExponent 3 μ`, `(μ, p)` lies either in the vector-field regime
`p > max (5 / 3) (1 + 2 / μ)` (`\eqref{YHC-01}`) or in the critical gap
`14 / 5 ≤ μ < 3 ∧ 5 / 3 < p ≤ 1 + 2 / μ` (`\eqref{YHC-03}`). -/
theorem regime_dichotomy_of_gt_critExponent {μ p : ℝ} (hμ : 14 / 5 ≤ μ)
    (hp : critExponent 3 μ < p) :
    max (5 / 3 : ℝ) (1 + 2 / μ) < p ∨
      (14 / 5 ≤ μ ∧ μ < 3 ∧ 5 / 3 < p ∧ p ≤ 1 + 2 / μ) := by
  rw [critExponent_three_of_ge hμ] at hp
  rcases lt_or_ge (1 + 2 / μ) p with hgt | hle
  · exact Or.inl (max_lt hp hgt)
  · refine Or.inr ⟨hμ, ?_, hp, hle⟩
    by_contra hge3
    push Not at hge3
    have hmax := max_five_thirds_one_add_two_div_of_ge_three hge3
    have hle53 : 1 + 2 / μ ≤ 5 / 3 := le_trans (le_max_right _ _) hmax.le
    linarith

end Exponents

section Parameters

/-- Liouville scaling parameter `a = μ / 2`. -/
def liouvilleA (μ : ℝ) : ℝ := μ / 2

/-- Index parameter `λ = (μ - 2) / 2` in `\eqref{qq:method-reduction'}`. -/
def liouvilleLambda (μ : ℝ) : ℝ := (μ - 2) / 2

/-- Nonlinear time-decay exponent `β = μ(p - 1) / 2` in `\eqref{qq:method-reduction'}`. -/
def nonlinearBeta (μ p : ℝ) : ℝ := μ / 2 * (p - 1)

/-- Kernel normalization constant `c_λ = 2^(-(2λ + 1))` in `\eqref{eq:K01}`. -/
def epdConst (lam : ℝ) : ℝ := (2 : ℝ) ^ (-(2 * lam + 1))

theorem liouvilleA_def (μ : ℝ) : liouvilleA μ = μ / 2 := by rfl
theorem liouvilleLambda_def (μ : ℝ) : liouvilleLambda μ = (μ - 2) / 2 := by rfl
theorem nonlinearBeta_def (μ p : ℝ) : nonlinearBeta μ p = μ / 2 * (p - 1) := by rfl
theorem epdConst_def (lam : ℝ) : epdConst lam = (2 : ℝ) ^ (-(2 * lam + 1)) := by rfl

theorem epdConst_pos (lam : ℝ) : 0 < epdConst lam := by
  rw [epdConst_def]; positivity

/-- Exact normalization identity `2 c_λ 4^λ = 1`. -/
theorem two_mul_epdConst_mul_four_rpow (lam : ℝ) :
    2 * epdConst lam * (4 : ℝ) ^ lam = 1 := by
  rw [epdConst_def, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num,
    ← Real.rpow_mul zero_le_two, mul_assoc, ← Real.rpow_add two_pos]
  conv_lhs => arg 1; rw [← Real.rpow_one (2 : ℝ)]
  rw [← Real.rpow_add two_pos]
  simp

/-- Admissible weight exponent `κ` in `\eqref{eq:kappa-range}`:
`(2 - β)/(p - 1) < κ < min (p + β - 1) (2 - λ)`. -/
def IsAdmissibleKappa (μ p κ : ℝ) : Prop :=
  (2 - nonlinearBeta μ p) / (p - 1) < κ ∧
    κ < min (p + nonlinearBeta μ p - 1) (2 - liouvilleLambda μ)

theorem isAdmissibleKappa_def (μ p κ : ℝ) :
    IsAdmissibleKappa μ p κ =
      ((2 - nonlinearBeta μ p) / (p - 1) < κ ∧
        κ < min (p + nonlinearBeta μ p - 1) (2 - liouvilleLambda μ)) := by rfl

theorem liouvilleLambda_mem_Ico {μ : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3) :
    liouvilleLambda μ ∈ Set.Ico (2 / 5 : ℝ) (1 / 2) := by
  rw [liouvilleLambda_def, Set.mem_Ico]; constructor <;> linarith

theorem nonlinearBeta_mem_Ioc {μ p : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hp_lo : 5 / 3 < p)
    (hp_hi : p ≤ 1 + 2 / μ) :
    nonlinearBeta μ p ∈ Set.Ioc (0 : ℝ) 1 := by
  have hμ0 : 0 < μ := by linarith
  rw [nonlinearBeta_def, Set.mem_Ioc]
  refine ⟨by nlinarith, ?_⟩
  have hp1 : p - 1 ≤ 2 / μ := by linarith
  calc μ / 2 * (p - 1) ≤ μ / 2 * (2 / μ) := mul_le_mul_of_nonneg_left hp1 (by positivity)
    _ = 1 := by field_simp [hμ0.ne']

theorem one_lt_two_sub_beta_div {μ p : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) :
    1 < (2 - nonlinearBeta μ p) / (p - 1) := by
  have hp1 : 0 < p - 1 := by linarith
  have hβ := (nonlinearBeta_mem_Ioc hμ_lo hp_lo hp_hi).2
  rw [one_lt_div hp1, nonlinearBeta_def]
  have hμ0 : 0 < μ := by linarith
  have h1 : p - 1 ≤ 2 / μ := by linarith
  have h2mu : 2 / μ < 1 := (div_lt_one hμ0).mpr (by linarith)
  have hμ2p : (μ / 2 + 1) * (p - 1) < 2 := calc
    (μ / 2 + 1) * (p - 1) ≤ (μ / 2 + 1) * (2 / μ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 + 2 / μ := by field_simp [hμ0.ne']
    _ < 2 := by linarith
  linarith [hμ2p, hβ]

theorem two_sub_lambda_sub_eq {μ p : ℝ} (hp : p ≠ 1) :
    2 - liouvilleLambda μ - (2 - nonlinearBeta μ p) / (p - 1) = (3 * p - 5) / (p - 1) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp
  rw [liouvilleLambda_def, nonlinearBeta_def]
  field_simp [hp1]
  ring

theorem two_lt_p_add_beta {μ p : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hp_lo : 5 / 3 < p) :
    2 < p + nonlinearBeta μ p := by
  rw [nonlinearBeta_def]
  nlinarith

theorem p_add_beta_sub_one_gt_two_sub_beta_div {μ p : ℝ} (hμ_lo : 14 / 5 ≤ μ)
    (hp_lo : 5 / 3 < p) :
    (2 - nonlinearBeta μ p) / (p - 1) < p + nonlinearBeta μ p - 1 := by
  have hp1 : 0 < p - 1 := by linarith
  have hβ_lo : 7 / 5 * (p - 1) ≤ nonlinearBeta μ p := by
    rw [nonlinearBeta_def]
    nlinarith
  have hquad : 0 < (3 * p - 5) * (4 * p + 1) := mul_pos (by linarith) (by linarith)
  have hpβ : 7 / 5 * p * (p - 1) ≤ p * nonlinearBeta μ p := by nlinarith
  rw [div_lt_iff₀ hp1]
  nlinarith

/-- Existence of an admissible weight exponent `κ` in `\eqref{eq:kappa-range}` satisfying `κ > 1`
and `1 < κ + λ < 2` whenever `14 / 5 ≤ μ < 3` and `5 / 3 < p ≤ 1 + 2 / μ`. -/
theorem exists_admissible_kappa {μ p : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) :
    ∃ κ : ℝ, IsAdmissibleKappa μ p κ ∧ 1 < κ ∧ 1 < κ + liouvilleLambda μ ∧
      κ + liouvilleLambda μ < 2 := by
  have hp_ne : p ≠ 1 := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hlo1 : 1 < (2 - nonlinearBeta μ p) / (p - 1) :=
    one_lt_two_sub_beta_div hμ_lo hμ_hi hp_lo hp_hi
  have hgap1 : (2 - nonlinearBeta μ p) / (p - 1) < p + nonlinearBeta μ p - 1 :=
    p_add_beta_sub_one_gt_two_sub_beta_div hμ_lo hp_lo
  have hgap2 : (2 - nonlinearBeta μ p) / (p - 1) < 2 - liouvilleLambda μ := by
    have hpos : 0 < (3 * p - 5) / (p - 1) := div_pos (by linarith) hp1
    linarith [two_sub_lambda_sub_eq (μ := μ) hp_ne]
  have hgap : (2 - nonlinearBeta μ p) / (p - 1) <
      min (p + nonlinearBeta μ p - 1) (2 - liouvilleLambda μ) :=
    lt_min hgap1 hgap2
  let κ := ((2 - nonlinearBeta μ p) / (p - 1) +
    min (p + nonlinearBeta μ p - 1) (2 - liouvilleLambda μ)) / 2
  have hκ_lo : (2 - nonlinearBeta μ p) / (p - 1) < κ := by dsimp only [κ]; linarith
  have hκ_hi0 : κ < min (p + nonlinearBeta μ p - 1) (2 - liouvilleLambda μ) := by
    dsimp only [κ]; linarith
  have hκ_adm : IsAdmissibleKappa μ p κ := (isAdmissibleKappa_def μ p κ).mpr ⟨hκ_lo, hκ_hi0⟩
  have hκ_gt1 : 1 < κ := hlo1.trans hκ_lo
  have hlam : 2 / 5 ≤ liouvilleLambda μ := (liouvilleLambda_mem_Ico hμ_lo hμ_hi).1
  have hκ_hi : κ < 2 - liouvilleLambda μ := hκ_hi0.trans_le (min_le_right _ _)
  exact ⟨κ, hκ_adm, hκ_gt1, by linarith, by linarith⟩

end Parameters

/-! ### 2. Radial EPD Cauchy Problem and Hypergeometric Riemann Kernel (§1–§2) -/

section ProblemAndKernels

/-- Radial symmetry of a spacetime function on `ℝ × ℝ³`: each spatial slice is `Function.IsRadial`.
-/
def IsRadialSpacetime (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ t : ℝ, Function.IsRadial (fun x ↦ u (t, x))

theorem isRadialSpacetime_def (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsRadialSpacetime u = ∀ t : ℝ, Function.IsRadial (fun x ↦ u (t, x)) := by rfl

@[simp, grind =]
theorem isRadialSpacetime_iff (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsRadialSpacetime u ↔
      ∀ (t : ℝ) {x y : EuclideanSpace ℝ (Fin 3)}, ‖x‖ = ‖y‖ → u (t, x) = u (t, y) := by
  simp [isRadialSpacetime_def, Function.isRadial_def]

/-- Classical radial solution of the 3D semilinear Euler–Poisson–Darboux Cauchy problem
`\eqref{qq:1}` in `C([1, ∞) × ℝ³) ∩ C²([1, ∞) × (ℝ³ \ {0}))`. -/
def IsEPDSol (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ContinuousOn u (Set.Ici (1 : ℝ) ×ˢ Set.univ) ∧
    ContDiffOn ℝ 2 u (Set.Ici (1 : ℝ) ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) ∧
    IsRadialSpacetime u ∧
    (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)), 1 ≤ t → x ≠ 0 →
      derivWithin (fun s ↦ derivWithin (fun τ ↦ u (τ, x)) (Set.Ici 1) s) (Set.Ici 1) t -
        Δ (fun y ↦ u (t, y)) x +
        (μ / t) * derivWithin (fun s ↦ u (s, x)) (Set.Ici 1) t = |u (t, x)| ^ p) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), u (1, x) = ε * u₀ x) ∧
    (∀ x : EuclideanSpace ℝ (Fin 3),
      derivWithin (fun s ↦ u (s, x)) (Set.Ici 1) 1 = ε * u₁ x)

theorem isEPDSol_def (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ p ε : ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsEPDSol u₀ u₁ μ p ε u =
      (ContinuousOn u (Set.Ici (1 : ℝ) ×ˢ Set.univ) ∧
        ContDiffOn ℝ 2 u (Set.Ici (1 : ℝ) ×ˢ ({(0 : EuclideanSpace ℝ (Fin 3))}ᶜ)) ∧
        IsRadialSpacetime u ∧
        (∀ (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)), 1 ≤ t → x ≠ 0 →
          derivWithin (fun s ↦ derivWithin (fun τ ↦ u (τ, x)) (Set.Ici 1) s) (Set.Ici 1) t -
            Δ (fun y ↦ u (t, y)) x +
            (μ / t) * derivWithin (fun s ↦ u (s, x)) (Set.Ici 1) t = |u (t, x)| ^ p) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3), u (1, x) = ε * u₀ x) ∧
        (∀ x : EuclideanSpace ℝ (Fin 3),
          derivWithin (fun s ↦ u (s, x)) (Set.Ici 1) 1 = ε * u₁ x)) := by rfl

/-- Characteristic factor `D(t, s, σ) = (t + s)² - σ²`. -/
def epdD (t s σ : ℝ) : ℝ := (t + s) ^ 2 - σ ^ 2

/-- Characteristic quotient `Q(t, s, σ) = ((t + s)² - σ²) / (4 t s)`. -/
def epdQ (t s σ : ℝ) : ℝ := epdD t s σ / (4 * t * s)

/-- Hypergeometric argument `z(t, s, σ) = ((t - s)² - σ²) / ((t + s)² - σ²)`. -/
def epdZ (t s σ : ℝ) : ℝ := ((t - s) ^ 2 - σ ^ 2) / ((t + s) ^ 2 - σ ^ 2)

/-- Auxiliary single-variable kernel profile `F_λ(Q) = Q^λ ₂F₁(-λ, -λ; 1; 1 - Q⁻¹)`. -/
def epdAuxF (lam Q : ℝ) : ℝ := Q ^ lam * ₂F₁ (-lam) (-lam) (1 : ℝ) (1 - Q⁻¹)

/-- Hypergeometric Riemann kernel `E_λ(t, s, σ)` in `\eqref{qq:method-kernel}`. -/
def epdKernel (lam t s σ : ℝ) : ℝ :=
  (t * s) ^ (-lam) * (epdD t s σ) ^ lam * ₂F₁ (-lam) (-lam) (1 : ℝ) (epdZ t s σ)

/-- Normalized Riemann kernel `R_λ(t, r; s, ρ) = 2 c_λ E_λ(t, s, r - ρ)`. -/
def epdRiemannKernel (lam t r s ρ : ℝ) : ℝ :=
  2 * epdConst lam * epdKernel lam t s (r - ρ)

/-- Homogeneous velocity kernel `K_1(t, σ) = E_λ(t, 1, σ)`. -/
def epdK1 (lam t σ : ℝ) : ℝ := epdKernel lam t 1 σ

/-- Homogeneous position kernel `K_0(t, σ) = -(∂_s E_λ(t, s, σ))|_{s=1}`. -/
def epdK0 (lam t σ : ℝ) : ℝ := -deriv (fun s ↦ epdKernel lam t s σ) 1

theorem epdD_def (t s σ : ℝ) : epdD t s σ = (t + s) ^ 2 - σ ^ 2 := by rfl
theorem epdQ_def (t s σ : ℝ) : epdQ t s σ = epdD t s σ / (4 * t * s) := by rfl
theorem epdZ_def (t s σ : ℝ) : epdZ t s σ = ((t - s) ^ 2 - σ ^ 2) / ((t + s) ^ 2 - σ ^ 2) := by rfl

theorem epdAuxF_def (lam Q : ℝ) :
    epdAuxF lam Q = Q ^ lam * ₂F₁ (-lam) (-lam) (1 : ℝ) (1 - Q⁻¹) := by rfl

theorem epdKernel_def (lam t s σ : ℝ) :
    epdKernel lam t s σ =
      (t * s) ^ (-lam) * (epdD t s σ) ^ lam * ₂F₁ (-lam) (-lam) (1 : ℝ) (epdZ t s σ) := by rfl

theorem epdRiemannKernel_def (lam t r s ρ : ℝ) :
    epdRiemannKernel lam t r s ρ = 2 * epdConst lam * epdKernel lam t s (r - ρ) := by rfl

theorem epdK1_def (lam t σ : ℝ) : epdK1 lam t σ = epdKernel lam t 1 σ := by rfl
theorem epdK0_def (lam t σ : ℝ) : epdK0 lam t σ = -deriv (fun s ↦ epdKernel lam t s σ) 1 := by rfl

@[simp, grind =]
theorem epdD_neg (t s σ : ℝ) : epdD t s (-σ) = epdD t s σ := by
  simp [epdD_def]

theorem epdD_comm (t s σ : ℝ) : epdD s t σ = epdD t s σ := by
  simp [epdD_def, add_comm]

@[simp, grind =]
theorem epdQ_neg (t s σ : ℝ) : epdQ t s (-σ) = epdQ t s σ := by
  simp [epdQ_def]

theorem epdQ_comm (t s σ : ℝ) : epdQ s t σ = epdQ t s σ := by
  simp [epdQ_def, epdD_comm, mul_right_comm]

@[simp, grind =]
theorem epdZ_neg (t s σ : ℝ) : epdZ t s (-σ) = epdZ t s σ := by
  simp [epdZ_def]

theorem epdZ_comm (t s σ : ℝ) : epdZ s t σ = epdZ t s σ := by
  simp only [epdZ_def]
  rw [show (s - t) ^ 2 = (t - s) ^ 2 by ring, add_comm s t]

@[simp, grind =]
theorem epdKernel_neg (lam t s σ : ℝ) : epdKernel lam t s (-σ) = epdKernel lam t s σ := by
  simp [epdKernel_def]

theorem epdKernel_comm (lam t s σ : ℝ) : epdKernel lam s t σ = epdKernel lam t s σ := by
  simp [epdKernel_def, epdD_comm, epdZ_comm, mul_comm s t]

@[simp, grind =]
theorem epdK1_neg (lam t σ : ℝ) : epdK1 lam t (-σ) = epdK1 lam t σ := by
  simp [epdK1_def]

@[simp, grind =]
theorem epdK0_neg (lam t σ : ℝ) : epdK0 lam t (-σ) = epdK0 lam t σ := by
  simp [epdK0_def]

theorem epdD_ge_four_mul {t s σ : ℝ} (hσ : |σ| ≤ |t - s|) :
    4 * t * s ≤ epdD t s σ := by
  rw [epdD_def]
  have hsq : σ ^ 2 ≤ (t - s) ^ 2 := by
    rw [← sq_abs σ, ← sq_abs (t - s)]
    exact pow_le_pow_left₀ (abs_nonneg _) hσ 2
  linarith

theorem epdD_gt_two_mul {t s σ : ℝ} (hσ : σ ^ 2 < t ^ 2 + s ^ 2) :
    2 * t * s < epdD t s σ := by
  rw [epdD_def]; linarith

theorem epdQ_ge_one {t s σ : ℝ} (ht : 0 < t) (hs : 0 < s) (hσ : |σ| ≤ |t - s|) :
    1 ≤ epdQ t s σ := by
  rw [epdQ_def, one_le_div (by positivity)]
  exact epdD_ge_four_mul hσ

theorem epdZ_eq_one_sub_inv_epdQ {t s σ : ℝ} (ht : t ≠ 0) (hs : s ≠ 0)
    (hD : epdD t s σ ≠ 0) :
    epdZ t s σ = 1 - (epdQ t s σ)⁻¹ := by
  have hts : 4 * t * s ≠ 0 := mul_ne_zero (mul_ne_zero four_ne_zero ht) hs
  rw [epdZ_def, epdQ_def, ← epdD_def]
  field_simp [hts, hD]
  rw [epdD_def]
  ring

theorem epdZ_mem_Ico {t s σ : ℝ} (ht : 0 < t) (hs : 0 < s) (hσ : |σ| ≤ |t - s|) :
    epdZ t s σ ∈ Set.Ico (0 : ℝ) 1 := by
  have hD : 0 < epdD t s σ := lt_of_lt_of_le (by positivity) (epdD_ge_four_mul hσ)
  rw [epdZ_eq_one_sub_inv_epdQ ht.ne' hs.ne' hD.ne', Set.mem_Ico]
  have hQ : 1 ≤ epdQ t s σ := epdQ_ge_one ht hs hσ
  have hinv_pos : 0 < (epdQ t s σ)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_le : (epdQ t s σ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hQ
  exact ⟨by linarith, by linarith⟩

theorem abs_epdZ_lt_one {t s σ : ℝ} (ht : 0 < t) (hs : 0 < s) (hσ : σ ^ 2 < t ^ 2 + s ^ 2) :
    |epdZ t s σ| < 1 := by
  have hD : 2 * t * s < epdD t s σ := epdD_gt_two_mul hσ
  have hD0 : 0 < epdD t s σ := by nlinarith
  have hD_raw : 0 < (t + s) ^ 2 - σ ^ 2 := by simpa [epdD_def] using hD0
  have hnum_lt : |(t - s) ^ 2 - σ ^ 2| < (t + s) ^ 2 - σ ^ 2 :=
    abs_lt.mpr ⟨by linarith, by nlinarith [sq_nonneg σ]⟩
  rw [epdZ_def, abs_div, abs_of_pos hD_raw, div_lt_one hD_raw]
  exact hnum_lt

/-- Relation `E_λ(t, s, σ) = 4^λ F_λ(Q(t, s, σ))` when `t > 0`, `s > 0`, and `D(t, s, σ) > 0`. -/
theorem epdKernel_eq_four_rpow_mul_epdAuxF (lam : ℝ) {t s σ : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hD : 0 < epdD t s σ) :
    epdKernel lam t s σ = (4 : ℝ) ^ lam * epdAuxF lam (epdQ t s σ) := by
  rw [epdKernel_def, epdAuxF_def, epdZ_eq_one_sub_inv_epdQ ht.ne' hs.ne' hD.ne']
  have hts : 0 < t * s := mul_pos ht hs
  have h4 : (4 : ℝ) ^ lam ≠ 0 := (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) _).ne'
  have hts_pow : (t * s) ^ lam ≠ 0 := (Real.rpow_pos_of_pos hts _).ne'
  have hpow : (4 : ℝ) ^ lam * (epdQ t s σ) ^ lam = (t * s) ^ (-lam) * (epdD t s σ) ^ lam := by
    rw [epdQ_def, show 4 * t * s = 4 * (t * s) by ring, Real.div_rpow hD.le (by positivity),
      Real.mul_rpow (by positivity) hts.le, Real.rpow_neg hts.le]
    field_simp [h4, hts_pow]
  rw [← mul_assoc, hpow]

/-- Coordinate radial profile of a spatial function `f : ℝ³ → ℝ` along the first axis. -/
def radialSlice (f : EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ) : ℝ :=
  f (EuclideanSpace.single 0 r)

theorem radialSlice_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ) :
    radialSlice f r = f (EuclideanSpace.single 0 r) := by rfl

theorem radialSlice_neg_of_isRadial {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Function.IsRadial f) (r : ℝ) :
    radialSlice f (-r) = radialSlice f r := by
  apply Function.isRadial_def f |>.mp hf
  simp [PiLp.norm_single]

theorem radialSlice_norm_of_isRadial {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Function.IsRadial f) (x : EuclideanSpace ℝ (Fin 3)) :
    radialSlice f ‖x‖ = f x := by
  apply Function.isRadial_def f |>.mp hf
  simp [PiLp.norm_single]

/-- For `r ≥ 0` and radially symmetric `f`, `radialSlice f r` agrees with Mathlib's
`Function.radialPart f r` while extending `f` smoothly and evenly to `r < 0`. -/
theorem radialSlice_eq_radialPart_of_nonneg {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Function.IsRadial f) {r : ℝ} (hr : 0 ≤ r) :
    radialSlice f r = f.radialPart r := by
  have hnorm : ‖(EuclideanSpace.single 0 r : EuclideanSpace ℝ (Fin 3))‖ = r := by
    simp [PiLp.norm_single, abs_of_nonneg hr]
  rw [radialSlice_def, ← hf.radialPart_norm (x := EuclideanSpace.single 0 r), hnorm]

/-- Transformed initial position `ψ_0(r) = r u_0(r)` in `\eqref{eq:psi-equation}`. -/
def psiZero (u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ) : ℝ :=
  r * radialSlice u₀ r

/-- Transformed initial velocity `ψ_1(r) = r (u_1(r) + (μ/2) u_0(r))` in
`\eqref{eq:psi-equation}`. -/
def psiOne (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ r : ℝ) : ℝ :=
  r * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r)

theorem psiZero_def (u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) (r : ℝ) :
    psiZero u₀ r = r * radialSlice u₀ r := by rfl

theorem psiOne_def (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ r : ℝ) :
    psiOne u₀ u₁ μ r = r * (radialSlice u₁ r + liouvilleA μ * radialSlice u₀ r) := by rfl

@[simp]
theorem psiZero_zero (u₀ : EuclideanSpace ℝ (Fin 3) → ℝ) : psiZero u₀ 0 = 0 := by
  simp [psiZero_def]

@[simp]
theorem psiOne_zero (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (μ : ℝ) :
    psiOne u₀ u₁ μ 0 = 0 := by
  simp [psiOne_def]

theorem psiZero_neg_of_isRadial {u₀ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : Function.IsRadial u₀) (r : ℝ) :
    psiZero u₀ (-r) = -psiZero u₀ r := by
  simp only [psiZero_def, radialSlice_neg_of_isRadial hu₀]
  ring

theorem psiOne_neg_of_isRadial {u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu₀ : Function.IsRadial u₀) (hu₁ : Function.IsRadial u₁) (μ r : ℝ) :
    psiOne u₀ u₁ μ (-r) = -psiOne u₀ u₁ μ r := by
  simp only [psiOne_def, radialSlice_neg_of_isRadial hu₀, radialSlice_neg_of_isRadial hu₁]
  ring

/-- Homogeneous linear Riemann solution `ψ_lin(t, r)` in `\eqref{eq:hom-representation}`. -/
def psiLin (μ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε t r : ℝ) : ℝ :=
  let lam := liouvilleLambda μ
  let c := epdConst lam
  let ψ₀ := psiZero u₀
  let ψ₁ := psiOne u₀ u₁ μ
  ε / 2 * (ψ₀ (r + t - 1) + ψ₀ (r - t + 1)) +
    ε * c * (∫ ρ in (r - t + 1)..(r + t - 1), epdK0 lam t (r - ρ) * ψ₀ ρ) +
    ε * c * (∫ ρ in (r - t + 1)..(r + t - 1), epdK1 lam t (r - ρ) * ψ₁ ρ)

/-- Homogeneous radial solution `w_lin(t, r) = ψ_lin(t, r) / r`, extended smoothly at `r = 0` by
`∂_r ψ_lin(t, 0)`. -/
def wLin (μ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε t r : ℝ) : ℝ :=
  if r = 0 then deriv (fun y ↦ psiLin μ u₀ u₁ ε t y) 0 else psiLin μ u₀ u₁ ε t r / r

/-- Nonlinear forcing `G_w(s, ρ) = ρ s^(-β) |w(s, |ρ|)|^p` in `\eqref{eq:Gw}`. -/
def nonlinearSource (μ p : ℝ) (w : ℝ × ℝ → ℝ) (s ρ : ℝ) : ℝ :=
  ρ * s ^ (-nonlinearBeta μ p) * |w (s, |ρ|)| ^ p

/-- Inhomogeneous Riemann integral `ψ_nonlin(t, r)` in `\eqref{eq:inhom-representation}`. -/
def psiNonlin (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t r : ℝ) : ℝ :=
  epdConst (liouvilleLambda μ) *
    ∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)),
      epdKernel (liouvilleLambda μ) t s (r - ρ) * nonlinearSource μ p w s ρ

/-- Nonlinear Riemann operator `(T w)(t, r) = ψ_nonlin(t, r) / r`, extended at `r = 0` by
`∂_r ψ_nonlin(t, 0)`. -/
def nonlinOp (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t r : ℝ) : ℝ :=
  if r = 0 then deriv (fun y ↦ psiNonlin μ p w t y) 0 else psiNonlin μ p w t r / r

/-- Contraction mapping `Φ(w) = w_lin + T w` in `\eqref{Q2-02}`. -/
def fixedPtOp (μ p : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (w : ℝ × ℝ → ℝ) (t r : ℝ) : ℝ :=
  wLin μ u₀ u₁ ε t r + nonlinOp μ p w t r

theorem psiLin_def (μ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε t r : ℝ) :
    psiLin μ u₀ u₁ ε t r =
      ε / 2 * (psiZero u₀ (r + t - 1) + psiZero u₀ (r - t + 1)) +
        ε * epdConst (liouvilleLambda μ) *
          (∫ ρ in (r - t + 1)..(r + t - 1), epdK0 (liouvilleLambda μ) t (r - ρ) * psiZero u₀ ρ) +
        ε * epdConst (liouvilleLambda μ) *
          (∫ ρ in (r - t + 1)..(r + t - 1),
            epdK1 (liouvilleLambda μ) t (r - ρ) * psiOne u₀ u₁ μ ρ) := by rfl

theorem wLin_def (μ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε t r : ℝ) :
    wLin μ u₀ u₁ ε t r =
      if r = 0 then deriv (fun y ↦ psiLin μ u₀ u₁ ε t y) 0 else psiLin μ u₀ u₁ ε t r / r := by rfl

theorem wLin_of_ne_zero (μ : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε t : ℝ) {r : ℝ}
    (hr : r ≠ 0) :
    wLin μ u₀ u₁ ε t r = psiLin μ u₀ u₁ ε t r / r := by
  rw [wLin_def]
  split_ifs with h
  · exact absurd h hr
  · rfl

theorem nonlinearSource_def (μ p : ℝ) (w : ℝ × ℝ → ℝ) (s ρ : ℝ) :
    nonlinearSource μ p w s ρ = ρ * s ^ (-nonlinearBeta μ p) * |w (s, |ρ|)| ^ p := by rfl

@[simp, grind =]
theorem nonlinearSource_neg (μ p : ℝ) (w : ℝ × ℝ → ℝ) (s ρ : ℝ) :
    nonlinearSource μ p w s (-ρ) = -nonlinearSource μ p w s ρ := by
  simp only [nonlinearSource_def, abs_neg]; ring

@[simp]
theorem nonlinearSource_zero_snd (μ p : ℝ) (w : ℝ × ℝ → ℝ) (s : ℝ) :
    nonlinearSource μ p w s 0 = 0 := by
  simp [nonlinearSource_def]

theorem psiNonlin_def (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t r : ℝ) :
    psiNonlin μ p w t r =
      epdConst (liouvilleLambda μ) *
        ∫ s in (1 : ℝ)..t, ∫ ρ in (r - (t - s))..(r + (t - s)),
          epdKernel (liouvilleLambda μ) t s (r - ρ) * nonlinearSource μ p w s ρ := by rfl

theorem nonlinOp_def (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t r : ℝ) :
    nonlinOp μ p w t r =
      if r = 0 then deriv (fun y ↦ psiNonlin μ p w t y) 0 else psiNonlin μ p w t r / r := by rfl

theorem nonlinOp_of_ne_zero (μ p : ℝ) (w : ℝ × ℝ → ℝ) (t : ℝ) {r : ℝ} (hr : r ≠ 0) :
    nonlinOp μ p w t r = psiNonlin μ p w t r / r := by
  rw [nonlinOp_def]
  split_ifs with h
  · exact absurd h hr
  · rfl

theorem fixedPtOp_def (μ p : ℝ) (u₀ u₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (ε : ℝ)
    (w : ℝ × ℝ → ℝ) (t r : ℝ) :
    fixedPtOp μ p u₀ u₁ ε w t r = wLin μ u₀ u₁ ε t r + nonlinOp μ p w t r := by rfl

end ProblemAndKernels

end Papers.arxiv_2608_29258

end
