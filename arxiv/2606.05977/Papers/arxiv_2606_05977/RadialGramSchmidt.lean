module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuutti Hyvönen, Lisa Schätzle, "Direct
   reconstruction for acoustic inverse Born scattering", arXiv:2606.05977 (v2),
   https://arxiv.org/abs/2606.05977. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.PolarDiskBasis
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

import PaperLib.Analysis.Fourier.LommelIntegral

/-!
# Radial Bessel-Product Gram–Schmidt Basis and Triangular Born Solver

Formalizes the radial Bessel-product families, their Gram–Schmidt orthonormalization in
`Lp ℂ 2 MeasureTheory.radialDiskMeasure`, the separated unit-disk polar modes, the Born system
matrix entries, the decoupled lower-triangular matrices, and the forward-substitution solver under
standard Lean axioms.

## Main declarations

- `HalfIntGe`, `half_le_intCast_iff_ceil_le`, `ceil_half_add_floor_half`, `ceil_half_sub_self`,
  `halfIntGeEquivNat`
- `radialBesselProdFun`, `radialBesselProdLp`, `radialBesselProdLp_neg_neg`,
  `radialBesselProdLp_sub_neg`, `radialBesselProdLp_add_ceil_eq_abs`,
  `linearIndependent_radialBesselProdLp`, `linearIndependent_radialBesselProdLp_nat`,
  `tendsto_radialBesselProdFun_two_one_div_sq`, `tendsto_radialBesselProdFun_two_two_div_sq`
- `radialInitSeq`, `radialBasisUnnormed`, `radialBasisNormed`, `bornPolarMode`,
  `orthonormal_radialBasisNormed`, `orthonormal_bornPolarMode`, `im_radialBasisNormed_ae`,
  `radialBasisUnnormed_eq_sub_sum`, `span_radialBasisNormed_Iic`,
  `span_radialBasisNormed_eq_span_radialInitSeq`, `inner_radialBasisNormed_radialInitSeq_of_lt`,
  `inner_radialBasisNormed_radialInitSeq_self`
- `systemMatrixEntry`, `systemMatrixEntry_symm`, `systemMatrixEntry_diag_eq_abs`,
  `systemMatrixEntry_diag_eq_zero_of_gt`, `hasSum_systemMatrixEntry_diag_mul`
- `triangularSystemEntry`, `triangularSystemEntry_eq_systemMatrixEntry`,
  `triangularSystemEntry_diag`, `triangularSystemEntry_diag_ne_zero`
- `forwardSubstCoeff`, `forwardSubstCoeff_eq`, `forall_lt_sum_triangularSystemEntry_eq_iff`,
  `forall_sum_triangularSystemEntry_eq_iff`, `sum_triangularSystemEntry_mul_forwardSubstCoeff`

## Source correspondence

- `inverse_Born_scattering_revision.tex` (`arXiv:2606.05977v2`):
  - Subsec. 2.1 (`\eqref{eq:def_Psi}`, `\eqref{eq:matrix_coeff}`, `\label{rem:propertiesLS}`):
    `bornPolarMode`, `orthonormal_bornPolarMode`, `systemMatrixEntry`,
    `besselJ_neg_mul_besselJ_neg_sub`, `systemMatrixEntry_symm`.
  - Subsec. 2.2 (`\eqref{eq:P_jm}`, `\label{prop:bases}`, `\label{eq:def_radial_basis}`):
    `HalfIntGe`, `halfIntGeEquivNat`, `radialBesselProdFun`, `radialBesselProdLp`,
    `linearIndependent_radialBesselProdLp`, `linearIndependent_radialBesselProdLp_nat`,
    `radialInitSeq`, `radialBasisUnnormed`, `radialBasisNormed`, `orthonormal_radialBasisNormed`,
    `radialBasisUnnormed_eq_sub_sum`.
  - Section 2, Angularly decoupled triangular systems (`\eqref{eq:reduced_b}`–`\eqref{eq:F_comp}`,
    `\label{Theorem:main}`, `\eqref{eq:forward_substitution}`): `systemMatrixEntry_diag_of_nonneg`,
    `systemMatrixEntry_diag_eq_neg`, `systemMatrixEntry_diag_eq_zero_of_gt`,
    `triangularSystemEntry`, `forwardSubstCoeff`, `forall_sum_triangularSystemEntry_eq_iff`.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_05977

open Complex Filter InnerProductSpace MeasureTheory Set
open scoped ComplexConjugate Real Topology

/-! ### 1. Half-integer index sets and initial radial Bessel products -/

/-- Integer indices `m : ℤ` satisfying `(j : ℝ) / 2 ≤ (m : ℝ)`. -/
abbrev HalfIntGe (j : ℤ) : Type := {m : ℤ // (j : ℝ) / 2 ≤ (m : ℝ)}
/-- For integers `j, m : ℤ`, `(j : ℝ) / 2 ≤ (m : ℝ)` holds if and only if `⌈(j : ℝ) / 2⌉ ≤ m`. -/
theorem half_le_intCast_iff_ceil_le (j m : ℤ) : (j : ℝ) / 2 ≤ (m : ℝ) ↔ ⌈(j : ℝ) / 2⌉ ≤ m :=
  Int.ceil_le.symm
/-- For every integer `j : ℤ`, the ceiling and floor of `(j : ℝ) / 2` sum to `j`. -/
theorem ceil_half_add_floor_half (j : ℤ) : ⌈(j : ℝ) / 2⌉ + ⌊(j : ℝ) / 2⌋ = j := by
  obtain ⟨q, rfl | rfl⟩ := j.even_or_odd'
  · rw [show ((2 * q : ℤ) : ℝ) / 2 = (q : ℝ) by push_cast; ring,
      Int.ceil_intCast, Int.floor_intCast]; omega
  · have hc : ⌈((2 * q + 1 : ℤ) : ℝ) / 2⌉ = q + 1 :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hf : ⌊((2 * q + 1 : ℤ) : ℝ) / 2⌋ = q :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    rw [hc, hf]; omega
/-- Subtracting `j` from `⌈(j : ℝ) / 2⌉` yields `⌈(-(j : ℝ)) / 2⌉`. -/
theorem ceil_half_sub_self (j : ℤ) : ⌈(j : ℝ) / 2⌉ - j = ⌈(-(j : ℝ)) / 2⌉ := by
  rw [neg_div 2 (j : ℝ), Int.ceil_neg]; have := ceil_half_add_floor_half j; omega
/-- Bijection between `ℕ` and `HalfIntGe j` sending `k` to `k + ⌈(j : ℝ) / 2⌉`. -/
def halfIntGeEquivNat (j : ℤ) : ℕ ≃ HalfIntGe j where
  toFun k := ⟨(k : ℤ) + ⌈(j : ℝ) / 2⌉, (half_le_intCast_iff_ceil_le j _).mpr (by omega)⟩
  invFun m := (m.1 - ⌈(j : ℝ) / 2⌉).toNat
  left_inv k := by
    dsimp; rw [show ((k : ℤ) + ⌈(j : ℝ) / 2⌉) - ⌈(j : ℝ) / 2⌉ = (k : ℤ) by omega,
      Int.toNat_natCast]
  right_inv m := by ext; have := (half_le_intCast_iff_ceil_le j m.1).mp m.2; dsimp; omega
/-- Underlying integer value of `halfIntGeEquivNat j k`. -/
@[simp, grind =] theorem coe_halfIntGeEquivNat (j : ℤ) (k : ℕ) :
    ((halfIntGeEquivNat j k : HalfIntGe j) : ℤ) = (k : ℤ) + ⌈(j : ℝ) / 2⌉ := by rfl
/-- Inverse evaluation of `halfIntGeEquivNat j` on `m : HalfIntGe j`. -/
@[simp, grind =] theorem halfIntGeEquivNat_symm_apply (j : ℤ) (m : HalfIntGe j) :
    (halfIntGeEquivNat j).symm m = (m.1 - ⌈(j : ℝ) / 2⌉).toNat := by rfl
/-- `halfIntGeEquivNat j` preserves the natural order on indices. -/
@[simp, grind =] theorem halfIntGeEquivNat_le_iff (j : ℤ) (k₁ k₂ : ℕ) :
    halfIntGeEquivNat j k₁ ≤ halfIntGeEquivNat j k₂ ↔ k₁ ≤ k₂ := by
  change ((k₁ : ℤ) + ⌈(j : ℝ) / 2⌉) ≤ ((k₂ : ℤ) + ⌈(j : ℝ) / 2⌉) ↔ k₁ ≤ k₂; omega

/-- Real-valued radial Bessel product `P_m^j(r) = J_m(κ R r) J_{m - j}(κ R r)`. -/
def radialBesselProdFun (κ R : ℝ) (j m : ℤ) (r : ℝ) : ℝ :=
  Real.besselJ (m : ℝ) (κ * R * r) * Real.besselJ ((m - j : ℤ) : ℝ) (κ * R * r)
/-- Unapplied definitional unfolding of `radialBesselProdFun`. -/
theorem radialBesselProdFun_def (κ R : ℝ) (j m : ℤ) :
    radialBesselProdFun κ R j m = fun r : ℝ ↦
      Real.besselJ (m : ℝ) (κ * R * r) * Real.besselJ ((m - j : ℤ) : ℝ) (κ * R * r) := by rfl
/-- Pointwise evaluation of `radialBesselProdFun`. -/
@[simp, grind =] theorem radialBesselProdFun_apply (κ R : ℝ) (j m : ℤ) (r : ℝ) :
    radialBesselProdFun κ R j m r =
      Real.besselJ (m : ℝ) (κ * R * r) * Real.besselJ ((m - j : ℤ) : ℝ) (κ * R * r) := by rfl
/-- Continuity of `radialBesselProdFun κ R j m` on `ℝ`. -/
theorem continuous_radialBesselProdFun (κ R : ℝ) (j m : ℤ) :
    Continuous (radialBesselProdFun κ R j m) :=
  ((Real.continuous_besselJ_int m).comp (continuous_const.mul continuous_id)).mul
    ((Real.continuous_besselJ_int (m - j)).comp (continuous_const.mul continuous_id))
/-- Uniform bound `|P_m^j(r)| ≤ 1` for all `r : ℝ`. -/
theorem abs_radialBesselProdFun_le_one (κ R : ℝ) (j m : ℤ) (r : ℝ) :
    |radialBesselProdFun κ R j m r| ≤ 1 := by
  rw [radialBesselProdFun_apply, abs_mul]
  nlinarith [Real.abs_besselJ_int_le_one m (κ * R * r),
    Real.abs_besselJ_int_le_one (m - j) (κ * R * r),
    abs_nonneg (Real.besselJ (m : ℝ) (κ * R * r)),
    abs_nonneg (Real.besselJ ((m - j : ℤ) : ℝ) (κ * R * r))]
private lemma memLp_radialBesselProdFun (κ R : ℝ) (j m : ℤ) :
    MemLp (fun r : ℝ ↦ (radialBesselProdFun κ R j m r : ℂ)) 2 radialDiskMeasure :=
  MemLp.of_bound
    (Complex.continuous_ofReal.comp (continuous_radialBesselProdFun κ R j m)).aestronglyMeasurable
    1 (Eventually.of_forall fun r ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_radialBesselProdFun_le_one κ R j m r)
/-- Radial Bessel product `P_m^j` as an element of `Lp ℂ 2 MeasureTheory.radialDiskMeasure`. -/
def radialBesselProdLp (κ R : ℝ) (j m : ℤ) : Lp ℂ 2 radialDiskMeasure :=
  (memLp_radialBesselProdFun κ R j m).toLp (fun r ↦ (radialBesselProdFun κ R j m r : ℂ))
/-- Almost-everywhere evaluation of `radialBesselProdLp κ R j m` on `(0, 1)`. -/
theorem coeFn_radialBesselProdLp (κ R : ℝ) (j m : ℤ) :
    ∀ᵐ r ∂radialDiskMeasure, radialBesselProdLp κ R j m r = (radialBesselProdFun κ R j m r : ℂ) :=
  (memLp_radialBesselProdFun κ R j m).coeFn_toLp
/-- Integer-order Bessel reflection `J_{-m}(x) J_{-(m - j)}(x) = (-1)^j J_m(x) J_{m - j}(x)`. -/
theorem besselJ_neg_mul_besselJ_neg_sub (m j : ℤ) (x : ℝ) :
    Real.besselJ (-(m : ℝ)) x * Real.besselJ (-((m - j : ℤ) : ℝ)) x =
      (-1 : ℝ) ^ j * (Real.besselJ (m : ℝ) x * Real.besselJ ((m - j : ℤ) : ℝ) x) := by
  simpa using Real.besselJ_neg_mul_besselJ_neg_sub m j x
/-- Pointwise index-reflection symmetry `P_{-(m - j)}^j(r) = (-1)^j P_m^j(r)`. -/
theorem radialBesselProdFun_neg_neg (κ R : ℝ) (j m : ℤ) (r : ℝ) :
    radialBesselProdFun κ R j (-(m - j)) r = (-1 : ℝ) ^ j * radialBesselProdFun κ R j m r := by
  rw [radialBesselProdFun_apply, radialBesselProdFun_apply,
    show (-(m - j) - j : ℤ) = -m by omega, mul_comm (Real.besselJ ((-(m - j) : ℤ) : ℝ) _)]
  exact Real.besselJ_neg_mul_besselJ_neg_sub m j (κ * R * r)
/-- Index-reflection symmetry `P_{-(m - j)}^j = (-1)^j • P_m^j` in `L²_r(0, 1)`. -/
theorem radialBesselProdLp_neg_neg (κ R : ℝ) (j m : ℤ) :
    radialBesselProdLp κ R j (-(m - j)) = ((-1 : ℂ) ^ j) • radialBesselProdLp κ R j m := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_radialBesselProdLp κ R j (-(m - j)),
    Lp.coeFn_smul ((-1 : ℂ) ^ j) (radialBesselProdLp κ R j m),
    coeFn_radialBesselProdLp κ R j m] with r h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃, smul_eq_mul, radialBesselProdFun_neg_neg]; push_cast; rfl
/-- Pointwise angular-sign symmetry `P_{m - j}^{-j}(r) = P_m^j(r)`. -/
theorem radialBesselProdFun_sub_neg (κ R : ℝ) (j m : ℤ) (r : ℝ) :
    radialBesselProdFun κ R (-j) (m - j) r = radialBesselProdFun κ R j m r := by
  rw [radialBesselProdFun_apply, radialBesselProdFun_apply,
    show (m - j - -j : ℤ) = m by omega, mul_comm]
/-- Angular-sign symmetry `P_{m - j}^{-j} = P_m^j` in `L²_r(0, 1)`. -/
theorem radialBesselProdLp_sub_neg (κ R : ℝ) (j m : ℤ) :
    radialBesselProdLp κ R (-j) (m - j) = radialBesselProdLp κ R j m := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_radialBesselProdLp κ R (-j) (m - j),
    coeFn_radialBesselProdLp κ R j m] with r h₁ h₂
  rw [h₁, h₂, radialBesselProdFun_sub_neg]
private lemma radialBesselProdFun_eq_abs_shift (κ R : ℝ) (j m : ℤ) (r : ℝ) :
    radialBesselProdFun κ R j m r =
      radialBesselProdFun κ R |j| (m - ⌈(j : ℝ) / 2⌉ + ⌈(|j| : ℝ) / 2⌉) r := by
  rcases le_or_gt 0 j with hj | hj
  · rw [abs_of_nonneg hj, abs_of_nonneg (by positivity : (0 : ℝ) ≤ j), sub_add_cancel]
  · have habsR : (|j| : ℝ) = -(j : ℝ) := abs_of_neg (by exact_mod_cast hj)
    rw [abs_of_neg hj, show m - ⌈(j : ℝ) / 2⌉ + ⌈(|j| : ℝ) / 2⌉ = m - j by
      rw [habsR, ← ceil_half_sub_self j]; omega, radialBesselProdFun_sub_neg]
/-- `L²_r(0, 1)` reduction `P_m^j = P_{m - ⌈(j : ℝ) / 2⌉ + ⌈(|j| : ℝ) / 2⌉}^{|j|}`. -/
theorem radialBesselProdLp_eq_abs_shift (κ R : ℝ) (j m : ℤ) :
    radialBesselProdLp κ R j m =
      radialBesselProdLp κ R |j| (m - ⌈(j : ℝ) / 2⌉ + ⌈(|j| : ℝ) / 2⌉) := by
  rw [Lp.ext_iff]
  filter_upwards [coeFn_radialBesselProdLp κ R j m,
    coeFn_radialBesselProdLp κ R |j| (m - ⌈(j : ℝ) / 2⌉ + ⌈(|j| : ℝ) / 2⌉)] with r h₁ h₂
  rw [h₁, h₂, radialBesselProdFun_eq_abs_shift]
/-- Pointwise identity `P_{k + ⌈(j : ℝ) / 2⌉}^j(r) = P_{k + ⌈(|j| : ℝ) / 2⌉}^{|j|}(r)`. -/
theorem radialBesselProdFun_add_ceil_eq_abs (κ R : ℝ) (j : ℤ) (k : ℕ) (r : ℝ) :
    radialBesselProdFun κ R j ((k : ℤ) + ⌈(j : ℝ) / 2⌉) r =
      radialBesselProdFun κ R |j| ((k : ℤ) + ⌈(|j| : ℝ) / 2⌉) r := by
  rw [radialBesselProdFun_eq_abs_shift κ R j ((k : ℤ) + ⌈(j : ℝ) / 2⌉) r, add_sub_cancel_right]
/-- `L²_r(0, 1)` identity `P_{k + ⌈(j : ℝ) / 2⌉}^j = P_{k + ⌈(|j| : ℝ) / 2⌉}^{|j|}`. -/
theorem radialBesselProdLp_add_ceil_eq_abs (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBesselProdLp κ R j ((k : ℤ) + ⌈(j : ℝ) / 2⌉) =
      radialBesselProdLp κ R |j| ((k : ℤ) + ⌈(|j| : ℝ) / 2⌉) := by
  rw [radialBesselProdLp_eq_abs_shift κ R j ((k : ℤ) + ⌈(j : ℝ) / 2⌉), add_sub_cancel_right]

/-! ### 2. Linear independence in `L²_r(0, 1)` and origin-order asymptotics -/

private lemma eq_zero_on_Ioo_of_continuous_ae_zero {F : ℝ → ℂ} (hF : Continuous F)
    (hae : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)), F r = 0) :
    ∀ r ∈ Ioo (0 : ℝ) 1, F r = 0 := by
  intro r hr; by_contra hr_ne
  let U : Set ℝ := Ioo (0 : ℝ) 1 ∩ {x : ℝ | F x ≠ 0}
  have hU_pos : volume U ≠ 0 :=
    (isOpen_Ioo.inter (isOpen_ne_fun hF continuous_const)).measure_ne_zero volume ⟨r, hr, hr_ne⟩
  have hae' : ∀ᵐ x ∂volume, x ∈ Ioo (0 : ℝ) 1 → F x = 0 :=
    (ae_restrict_iff' measurableSet_Ioo).mp hae
  exact hU_pos (measure_mono_null (fun x hx ↦ fun h ↦ hx.2 (h hx.1)) hae')
private lemma continuous_sum_complex {ι : Type*} (s : Finset ι) (g : ι → ℝ → ℂ)
    (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun r : ℝ ↦ ∑ i ∈ s, g i r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
private lemma lp_coeFn_sum {ι : Type*} (s : Finset ι) (u : ι → Lp ℂ 2 radialDiskMeasure) :
    (⇑(∑ i ∈ s, u i)) =ᵐ[radialDiskMeasure] fun r ↦ ∑ i ∈ s, u i r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 radialDiskMeasure] with r hr; rw [Finset.sum_empty, hr]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (u a) (∑ i ∈ s, u i), ih] with r hadd hr
    rw [hadd, Pi.add_apply, hr, Finset.sum_insert ha]

/-- For `0 < κ`, `0 < R`, and every `j : ℤ`, `(P_m^j)_{m ∈ HalfIntGe j}` is `ℂ`-linearly
independent in `Lp ℂ 2 MeasureTheory.radialDiskMeasure`. -/
theorem linearIndependent_radialBesselProdLp {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) :
    LinearIndependent ℂ (fun m : HalfIntGe j ↦ radialBesselProdLp κ R j m.1) := by
  rw [linearIndependent_iff']
  intro s c hc m hm
  let F : ℝ → ℂ := fun r ↦ ∑ i ∈ s, c i * (radialBesselProdFun κ R j i.1 r : ℂ)
  have hF_cont : Continuous F := continuous_sum_complex s _ fun i _ ↦ continuous_const.mul
    (Complex.continuous_ofReal.comp (continuous_radialBesselProdFun κ R j i.1))
  have hae_sum : (⇑(∑ i ∈ s, c i • radialBesselProdLp κ R j i.1)) =ᵐ[radialDiskMeasure] F := by
    have h₂ : ∀ i ∈ s, (⇑(c i • radialBesselProdLp κ R j i.1)) =ᵐ[radialDiskMeasure]
        fun r ↦ c i * (radialBesselProdFun κ R j i.1 r : ℂ) := fun i _ ↦ by
      filter_upwards [Lp.coeFn_smul (c i) (radialBesselProdLp κ R j i.1),
        coeFn_radialBesselProdLp κ R j i.1] with r hs hr
      rw [hs, Pi.smul_apply, hr, smul_eq_mul]
    filter_upwards [lp_coeFn_sum s (fun i ↦ c i • radialBesselProdLp κ R j i.1),
      (ae_ball_iff s.countable_toSet).mpr h₂] with r hr₁ hr₂
    exact hr₁.trans (Finset.sum_congr rfl fun i hi ↦ hr₂ i hi)
  have hae_zero : ∀ᵐ r ∂radialDiskMeasure, F r = 0 := by
    filter_upwards [hae_sum.symm, hc ▸ Lp.coeFn_zero ℂ 2 radialDiskMeasure] with r hr₁ hr₂
    exact hr₁.trans hr₂
  have hpt := eq_zero_on_Ioo_of_continuous_ae_zero hF_cont (ae_radialDiskMeasure_iff.mp hae_zero)
  have hfun : (∑ i ∈ s, c i • fun r : Ioo (0 : ℝ) 1 ↦
      (Real.besselJ (i.1 : ℝ) (κ * R * r.1) *
        Real.besselJ ((i.1 - j : ℤ) : ℝ) (κ * R * r.1) : ℂ)) = 0 := by
    ext r
    simpa [F, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, radialBesselProdFun_apply] using
      hpt r.1 r.2
  exact linearIndependent_iff'.mp
    (Complex.linearIndependent_besselJ_mul_besselJ_sub_Ioo (mul_pos hκ hR).ne' zero_lt_one j)
    s c hfun m hm
/-- `ℕ`-indexed `ℂ`-linear independence of `k ↦ P_{k + ⌈(|j| : ℝ) / 2⌉}^{|j|}` in `L²_r(0, 1)`. -/
theorem linearIndependent_radialBesselProdLp_nat {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) :
    LinearIndependent ℂ
      (fun k : ℕ ↦ radialBesselProdLp κ R |j| ((k : ℤ) + ⌈(|j| : ℝ) / 2⌉)) := by
  convert (linearIndependent_radialBesselProdLp hκ hR |j|).comp
    (halfIntGeEquivNat |j|) (halfIntGeEquivNat |j|).injective using 1
  ext k; simp [Int.cast_abs]
/-- Right-hand origin limit `lim_{r → 0⁺} P_1^2(r) / r^2 = -(κ * R)^2 / 4`. -/
theorem tendsto_radialBesselProdFun_two_one_div_sq (κ R : ℝ) :
    Tendsto (fun r : ℝ ↦ radialBesselProdFun κ R 2 1 r / r ^ 2)
      (𝓝[>] 0) (𝓝 (-(κ * R) ^ 2 / 4)) := by
  have h := (Real.tendsto_besselJ_mul_besselJ_div_sq_two_one (κ * R)).mono_left
    (nhdsWithin_mono 0 fun _ hr ↦ ne_of_gt (Set.mem_Ioi.mp hr))
  rw [neg_div 4 ((κ * R) ^ 2)]; convert h using 1; ext r; rw [radialBesselProdFun_apply]; norm_num
/-- Right-hand origin limit `lim_{r → 0⁺} P_2^2(r) / r^2 = (κ * R)^2 / 8`. -/
theorem tendsto_radialBesselProdFun_two_two_div_sq (κ R : ℝ) :
    Tendsto (fun r : ℝ ↦ radialBesselProdFun κ R 2 2 r / r ^ 2)
      (𝓝[>] 0) (𝓝 ((κ * R) ^ 2 / 8)) := by
  have h := (Real.tendsto_besselJ_mul_besselJ_div_sq_two_two (κ * R)).mono_left
    (nhdsWithin_mono 0 fun _ hr ↦ ne_of_gt (Set.mem_Ioi.mp hr))
  convert h using 1; ext r; rw [radialBesselProdFun_apply]; norm_num

/-! ### 3. Gram–Schmidt radial basis and separated unit-disk polar modes -/

/-- Initial radial Bessel sequence `k ↦ P_{k + ⌈(|j| : ℝ) / 2⌉}^{|j|}` in `L²_r(0, 1)`. -/
def radialInitSeq (κ R : ℝ) (j : ℤ) (k : ℕ) : Lp ℂ 2 radialDiskMeasure :=
  radialBesselProdLp κ R |j| ((k : ℤ) + ⌈(|j| : ℝ) / 2⌉)
/-- Definitional unfolding of `radialInitSeq`. -/
theorem radialInitSeq_def (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialInitSeq κ R j k = radialBesselProdLp κ R |j| ((k : ℤ) + ⌈(|j| : ℝ) / 2⌉) := by rfl
/-- `radialInitSeq κ R j k` agrees with `P_{k + ⌈(j : ℝ) / 2⌉}^j` for every sign of `j`. -/
theorem radialInitSeq_eq_radialBesselProdLp (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialInitSeq κ R j k = radialBesselProdLp κ R j ((k : ℤ) + ⌈(j : ℝ) / 2⌉) :=
  (radialBesselProdLp_add_ceil_eq_abs κ R j k).symm
/-- `radialInitSeq` depends on `j` only through `|j|`. -/
@[simp, grind =] theorem radialInitSeq_abs (κ R : ℝ) (j : ℤ) :
    radialInitSeq κ R |j| = radialInitSeq κ R j := by ext1 k; simp [radialInitSeq_def, Int.cast_abs]
/-- `radialInitSeq` is invariant under `j ↦ -j`. -/
@[simp, grind =] theorem radialInitSeq_neg (κ R : ℝ) (j : ℤ) :
    radialInitSeq κ R (-j) = radialInitSeq κ R j := by ext1 k; simp [radialInitSeq_def]
/-- Linear independence of `radialInitSeq κ R j` over `ℂ` for `0 < κ` and `0 < R`. -/
theorem linearIndependent_radialInitSeq {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) :
    LinearIndependent ℂ (radialInitSeq κ R j) :=
  linearIndependent_radialBesselProdLp_nat hκ hR j
/-- Unnormalized Gram–Schmidt radial function `\widetilde{R}_k^{|j|}` in `L²_r(0, 1)`. -/
def radialBasisUnnormed (κ R : ℝ) (j : ℤ) (k : ℕ) : Lp ℂ 2 radialDiskMeasure :=
  gramSchmidt ℂ (radialInitSeq κ R j) k
/-- Definitional unfolding of `radialBasisUnnormed`. -/
theorem radialBasisUnnormed_def (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisUnnormed κ R j k = gramSchmidt ℂ (radialInitSeq κ R j) k := by rfl
/-- Initial value `\widetilde{R}_0^{|j|} = P_{⌈(|j| : ℝ) / 2⌉}^{|j|}`. -/
@[simp, grind =] theorem radialBasisUnnormed_zero (κ R : ℝ) (j : ℤ) :
    radialBasisUnnormed κ R j 0 = radialInitSeq κ R j 0 :=
  gramSchmidt_bot ℂ (radialInitSeq κ R j)
/-- `radialBasisUnnormed` depends on `j` only through `|j|`. -/
@[simp, grind =] theorem radialBasisUnnormed_abs (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisUnnormed κ R |j| k = radialBasisUnnormed κ R j k := by
  rw [radialBasisUnnormed_def, radialInitSeq_abs, ← radialBasisUnnormed_def]
/-- `radialBasisUnnormed` is invariant under `j ↦ -j`. -/
@[simp, grind =] theorem radialBasisUnnormed_neg (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisUnnormed κ R (-j) k = radialBasisUnnormed κ R j k := by
  rw [radialBasisUnnormed_def, radialInitSeq_neg, ← radialBasisUnnormed_def]
/-- Normalized Gram–Schmidt radial basis function `R_k^{|j|}` in `L²_r(0, 1)`. -/
def radialBasisNormed (κ R : ℝ) (j : ℤ) (k : ℕ) : Lp ℂ 2 radialDiskMeasure :=
  gramSchmidtNormed ℂ (radialInitSeq κ R j) k
/-- Definitional unfolding of `radialBasisNormed`. -/
theorem radialBasisNormed_def (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisNormed κ R j k = gramSchmidtNormed ℂ (radialInitSeq κ R j) k := by rfl
/-- `radialBasisNormed` depends on `j` only through `|j|`. -/
@[simp, grind =] theorem radialBasisNormed_abs (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisNormed κ R |j| k = radialBasisNormed κ R j k := by
  rw [radialBasisNormed_def, radialInitSeq_abs, ← radialBasisNormed_def]
/-- `radialBasisNormed` is invariant under `j ↦ -j`. -/
@[simp, grind =] theorem radialBasisNormed_neg (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisNormed κ R (-j) k = radialBasisNormed κ R j k := by
  rw [radialBasisNormed_def, radialInitSeq_neg, ← radialBasisNormed_def]
/-- Normalization identity `R_k^{|j|} = ‖\widetilde{R}_k^{|j|}‖⁻¹ • \widetilde{R}_k^{|j|}`. -/
theorem radialBasisNormed_eq_div_norm (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisNormed κ R j k =
      ((‖radialBasisUnnormed κ R j k‖ : ℂ)⁻¹) • radialBasisUnnormed κ R j k := by
  simp [radialBasisNormed_def, radialBasisUnnormed_def, gramSchmidtNormed]
/-- Separated unit-disk polar mode `\Psi_{j, k}(y) = e_j(\hat{y}) R_k^{|j|}(‖y‖)` in `L²(B₁(0))`. -/
def bornPolarMode (κ R : ℝ) (j : ℤ) (k : ℕ) : Lp ℂ 2 unitDiskMeasure :=
  polarDiskMode (radialBasisNormed κ R) j k
/-- Definitional unfolding of `bornPolarMode`. -/
theorem bornPolarMode_def (κ R : ℝ) (j : ℤ) (k : ℕ) :
    bornPolarMode κ R j k = polarDiskMode (radialBasisNormed κ R) j k := by rfl
/-- Almost-everywhere evaluation of `bornPolarMode κ R j k` on `B₁(0)`. -/
theorem coeFn_bornPolarMode (κ R : ℝ) (j : ℤ) (k : ℕ) :
    ∀ᵐ y ∂unitDiskMeasure, bornPolarMode κ R j k y =
      planarAngularMode j y * radialBasisNormed κ R j k ‖y‖ :=
  coeFn_polarDiskMode (radialBasisNormed κ R) j k
/-- Non-vanishing of `\widetilde{R}_k^{|j|}` for `0 < κ` and `0 < R`. -/
theorem radialBasisUnnormed_ne_zero {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) (k : ℕ) :
    radialBasisUnnormed κ R j k ≠ 0 :=
  gramSchmidt_ne_zero k (linearIndependent_radialInitSeq hκ hR j)
/-- Strict positivity of `‖\widetilde{R}_k^{|j|}‖` for `0 < κ` and `0 < R`. -/
theorem norm_radialBasisUnnormed_pos {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) (k : ℕ) :
    0 < ‖radialBasisUnnormed κ R j k‖ :=
  norm_pos_iff.mpr (radialBasisUnnormed_ne_zero hκ hR j k)
/-- Orthonormality of `(R_k^{|j|})_{k ∈ ℕ}` in `L²_r(0, 1)` for `0 < κ` and `0 < R`. -/
theorem orthonormal_radialBasisNormed {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) :
    Orthonormal ℂ (radialBasisNormed κ R j) :=
  gramSchmidtNormed_orthonormal (linearIndependent_radialInitSeq hκ hR j)
/-- Orthonormality of `(\Psi_{j, k})_{(j, k) ∈ ℤ × ℕ}` in `L²(B₁(0))` for `0 < κ` and `0 < R`. -/
theorem orthonormal_bornPolarMode {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) :
    Orthonormal ℂ (fun p : ℤ × ℕ ↦ bornPolarMode κ R p.1 p.2) :=
  (orthonormal_polarDiskMode_iff (radialBasisNormed κ R)).mpr (orthonormal_radialBasisNormed hκ hR)

private lemma im_inner_eq_zero_of_ae_im_eq_zero {f g : Lp ℂ 2 radialDiskMeasure}
    (hf : ∀ᵐ r ∂radialDiskMeasure, (f r).im = 0)
    (hg : ∀ᵐ r ∂radialDiskMeasure, (g r).im = 0) : (⟪f, g⟫_ℂ).im = 0 := by
  have hae : (fun r ↦ ⟪f r, g r⟫_ℂ) =ᵐ[radialDiskMeasure]
      fun r ↦ (((f r).re * (g r).re : ℝ) : ℂ) := by
    filter_upwards [hf, hg] with r hfr hgr
    have hf' : f r = ((f r).re : ℂ) := by simpa [hfr] using (Complex.re_add_im (f r)).symm
    have hg' : g r = ((g r).re : ℂ) := by simpa [hgr] using (Complex.re_add_im (g r)).symm
    rw [hf', hg']; simp [RCLike.inner_apply, mul_comm]
  have hint : ∫ r, (((f r).re * (g r).re : ℝ) : ℂ) ∂radialDiskMeasure =
      ((∫ r, (f r).re * (g r).re ∂radialDiskMeasure : ℝ) : ℂ) := integral_ofReal
  rw [L2.inner_def, integral_congr_ae hae, hint, Complex.ofReal_im]
private lemma inner_comm_of_ae_im_eq_zero {f g : Lp ℂ 2 radialDiskMeasure}
    (hf : ∀ᵐ r ∂radialDiskMeasure, (f r).im = 0)
    (hg : ∀ᵐ r ∂radialDiskMeasure, (g r).im = 0) : ⟪f, g⟫_ℂ = ⟪g, f⟫_ℂ := by
  rw [← inner_conj_symm g f]
  exact (Complex.conj_eq_iff_im.mpr (im_inner_eq_zero_of_ae_im_eq_zero hf hg)).symm
private lemma ae_im_smul_eq_zero {c : ℂ} {f : Lp ℂ 2 radialDiskMeasure} (hc : c.im = 0)
    (hf : ∀ᵐ r ∂radialDiskMeasure, (f r).im = 0) :
    ∀ᵐ r ∂radialDiskMeasure, ((c • f) r).im = 0 := by
  filter_upwards [Lp.coeFn_smul c f, hf] with r hs hfr
  rw [hs, Pi.smul_apply, smul_eq_mul, Complex.mul_im, hc, hfr, mul_zero, zero_mul, add_zero]
private lemma ae_im_sum_eq_zero {ι : Type*} (s : Finset ι) (f : ι → Lp ℂ 2 radialDiskMeasure)
    (hf : ∀ i ∈ s, ∀ᵐ r ∂radialDiskMeasure, (f i r).im = 0) :
    ∀ᵐ r ∂radialDiskMeasure, ((∑ i ∈ s, f i) r).im = 0 := by
  filter_upwards [lp_coeFn_sum s f, (ae_ball_iff s.countable_toSet).mpr hf] with r hsum hr
  rw [hsum, ← Complex.imCLM_apply, map_sum]
  exact Finset.sum_eq_zero fun i hi ↦ hr i hi
private lemma im_radialInitSeq_ae (κ R : ℝ) (j : ℤ) (k : ℕ) :
    ∀ᵐ r ∂radialDiskMeasure, (radialInitSeq κ R j k r).im = 0 := by
  filter_upwards [coeFn_radialBesselProdLp κ R |j| ((k : ℤ) + ⌈(|j| : ℝ) / 2⌉)] with r hr
  rw [radialInitSeq_def, hr, Complex.ofReal_im]

/-- Each `\widetilde{R}_k^{|j|}` is real-valued almost everywhere on `(0, 1)`. -/
theorem im_radialBasisUnnormed_ae (κ R : ℝ) (j : ℤ) (k : ℕ) :
    ∀ᵐ r ∂radialDiskMeasure, (radialBasisUnnormed κ R j k r).im = 0 := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    have hrec : radialBasisUnnormed κ R j n = radialInitSeq κ R j n -
        ∑ i ∈ Finset.Iio n,
          (⟪radialBasisUnnormed κ R j i, radialInitSeq κ R j n⟫_ℂ /
            (‖radialBasisUnnormed κ R j i‖ : ℂ) ^ 2) • radialBasisUnnormed κ R j i := by
      rw [radialBasisUnnormed_def,
        eq_sub_iff_add_eq.mpr (gramSchmidt_def'' ℂ (radialInitSeq κ R j) n).symm]; rfl
    have hsum := ae_im_sum_eq_zero (Finset.Iio n)
      (fun i ↦ (⟪radialBasisUnnormed κ R j i, radialInitSeq κ R j n⟫_ℂ /
        (‖radialBasisUnnormed κ R j i‖ : ℂ) ^ 2) • radialBasisUnnormed κ R j i) fun i hi ↦ by
      have hi_lt : i < n := Finset.mem_Iio.mp hi
      have him_in := im_inner_eq_zero_of_ae_im_eq_zero (ih i hi_lt) (im_radialInitSeq_ae κ R j n)
      exact ae_im_smul_eq_zero (by rw [← Complex.ofReal_pow, Complex.div_ofReal_im, him_in,
        zero_div]) (ih i hi_lt)
    rw [hrec]
    filter_upwards [Lp.coeFn_sub (radialInitSeq κ R j n) _,
      im_radialInitSeq_ae κ R j n, hsum] with r hsub hr₁ hr₂
    rw [hsub, Pi.sub_apply, Complex.sub_im, hr₁, hr₂, sub_zero]
/-- Each normalized radial basis function `R_k^{|j|}` is real-valued a.e. on `(0, 1)`. -/
theorem im_radialBasisNormed_ae (κ R : ℝ) (j : ℤ) (k : ℕ) :
    ∀ᵐ r ∂radialDiskMeasure, (radialBasisNormed κ R j k r).im = 0 := by
  rw [radialBasisNormed_eq_div_norm]
  exact ae_im_smul_eq_zero (by rw [← Complex.ofReal_inv, Complex.ofReal_im])
    (im_radialBasisUnnormed_ae κ R j k)
/-- Symmetry of `L²_r(0, 1)` inner products between `R_m^{|j|}` and `radialInitSeq κ R j k`. -/
theorem inner_radialBasisNormed_radialInitSeq_comm (κ R : ℝ) (j : ℤ) (m k : ℕ) :
    ⟪radialBasisNormed κ R j m, radialInitSeq κ R j k⟫_ℂ =
      ⟪radialInitSeq κ R j k, radialBasisNormed κ R j m⟫_ℂ :=
  inner_comm_of_ae_im_eq_zero (im_radialBasisNormed_ae κ R j m) (im_radialInitSeq_ae κ R j k)
/-- Gram–Schmidt recurrence `\widetilde{R}_k^{|j|} = P_{k + ⌈|j|/2⌉}^{|j|} - ∑_{m < k}
⟪R_m^{|j|}, P_{k + ⌈|j|/2⌉}^{|j|}⟫ R_m^{|j|}`. -/
theorem radialBasisUnnormed_eq_sub_sum (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisUnnormed κ R j k = radialInitSeq κ R j k -
      ∑ m ∈ Finset.range k,
        ⟪radialBasisNormed κ R j m, radialInitSeq κ R j k⟫_ℂ • radialBasisNormed κ R j m := by
  rw [radialBasisUnnormed_def,
    eq_sub_iff_add_eq.mpr (gramSchmidt_def'' ℂ (radialInitSeq κ R j) k).symm, Nat.Iio_eq_range]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [radialBasisNormed_eq_div_norm, radialBasisUnnormed_def, inner_smul_left, smul_smul]
  congr 1
  rw [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_inv, Complex.conj_ofReal,
    Complex.ofReal_inv, div_eq_mul_inv, ← inv_pow]; ring
/-- Gram–Schmidt recurrence written with `radialInitSeq` in the first inner-product slot. -/
theorem radialBasisUnnormed_eq_sub_sum' (κ R : ℝ) (j : ℤ) (k : ℕ) :
    radialBasisUnnormed κ R j k = radialInitSeq κ R j k -
      ∑ m ∈ Finset.range k,
        ⟪radialInitSeq κ R j k, radialBasisNormed κ R j m⟫_ℂ • radialBasisNormed κ R j m := by
  rw [radialBasisUnnormed_eq_sub_sum]
  congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [inner_radialBasisNormed_radialInitSeq_comm]
/-- Finite-prefix span identity
`span {R_k^{|j|} : k ≤ K} = span {P_{k + ⌈|j|/2⌉}^{|j|} : k ≤ K}`. -/
theorem span_radialBasisNormed_Iic (κ R : ℝ) (j : ℤ) (K : ℕ) :
    Submodule.span ℂ (radialBasisNormed κ R j '' Set.Iic K) =
      Submodule.span ℂ (radialInitSeq κ R j '' Set.Iic K) := by
  change Submodule.span ℂ (gramSchmidtNormed ℂ (radialInitSeq κ R j) '' Set.Iic K) = _
  rw [span_gramSchmidtNormed, span_gramSchmidt_Iic]
/-- Full-range span identity `span (range R^{|j|}) = span (range radialInitSeq)`. -/
theorem span_radialBasisNormed_eq_span_radialInitSeq (κ R : ℝ) (j : ℤ) :
    Submodule.span ℂ (Set.range (radialBasisNormed κ R j)) =
      Submodule.span ℂ (Set.range (radialInitSeq κ R j)) := by
  change Submodule.span ℂ (Set.range (gramSchmidtNormed ℂ (radialInitSeq κ R j))) = _
  rw [span_gramSchmidtNormed_range, span_gramSchmidt]
/-- Lower-triangular orthogonality: `R_k^{|j|}` is orthogonal to `P_{m + ⌈|j|/2⌉}^{|j|}` for
`m < k`. -/
theorem inner_radialBasisNormed_radialInitSeq_of_lt (κ R : ℝ) (j : ℤ) {m k : ℕ} (hmk : m < k) :
    ⟪radialBasisNormed κ R j k, radialInitSeq κ R j m⟫_ℂ = 0 := by
  rw [radialBasisNormed_eq_div_norm, radialBasisUnnormed_def, inner_smul_left,
    gramSchmidt_inv_triangular ℂ (radialInitSeq κ R j) hmk, mul_zero]
/-- Diagonal inner product `⟪R_k^{|j|}, P_{k + ⌈|j|/2⌉}^{|j|}⟫_ℂ = ‖\widetilde{R}_k^{|j|}‖`. -/
theorem inner_radialBasisNormed_radialInitSeq_self (κ R : ℝ) (j : ℤ) (k : ℕ) :
    ⟪radialBasisNormed κ R j k, radialInitSeq κ R j k⟫_ℂ =
      (‖radialBasisUnnormed κ R j k‖ : ℂ) := by
  rw [sub_eq_iff_eq_add.mp (radialBasisUnnormed_eq_sub_sum κ R j k).symm,
    inner_add_right, inner_sum]
  have hsum_zero : ∑ m ∈ Finset.range k,
      ⟪radialBasisNormed κ R j k,
        ⟪radialBasisNormed κ R j m, radialInitSeq κ R j k⟫_ℂ • radialBasisNormed κ R j m⟫_ℂ = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hne : k ≠ m := (Finset.mem_range.mp hm).ne'
      simp only [inner_smul_right, radialBasisNormed_eq_div_norm, inner_smul_left,
        radialBasisUnnormed_def, gramSchmidt_orthogonal ℂ (radialInitSeq κ R j) hne, mul_zero]
  rw [hsum_zero, add_zero, radialBasisNormed_eq_div_norm, inner_smul_left,
    inner_self_eq_norm_sq_to_K]
  by_cases hu : radialBasisUnnormed κ R j k = 0
  · simp [hu]
  · have hnorm : (‖radialBasisUnnormed κ R j k‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
    rw [← Complex.ofReal_inv, Complex.conj_ofReal, Complex.ofReal_inv]
    change (‖radialBasisUnnormed κ R j k‖ : ℂ)⁻¹ * (‖radialBasisUnnormed κ R j k‖ : ℂ) ^ 2 = _
    field_simp [hnorm]

/-! ### 4. System matrix, decoupled lower triangular system, and forward substitution -/

/-- Infinite-dimensional Born forward system matrix entry `b_{m, n}^{j, k}`. -/
def systemMatrixEntry (κ R : ℝ) (j : ℤ) (k : ℕ) (m n : ℤ) : ℂ :=
  if n = m - j then
    (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
      ⟪radialBasisNormed κ R j k, radialBesselProdLp κ R j m⟫_ℂ
  else 0
/-- Definitional unfolding of `systemMatrixEntry`. -/
theorem systemMatrixEntry_def (κ R : ℝ) (j : ℤ) (k : ℕ) (m n : ℤ) :
    systemMatrixEntry κ R j k m n =
      if n = m - j then
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
          ⟪radialBasisNormed κ R j k, radialBesselProdLp κ R j m⟫_ℂ
      else 0 := by rfl
/-- Diagonal evaluation `b_{m, m - j}^{j, k}` along the `(-j)`-th diagonal `n = m - j`. -/
@[simp, grind =] theorem systemMatrixEntry_diag (κ R : ℝ) (j : ℤ) (k : ℕ) (m : ℤ) :
    systemMatrixEntry κ R j k m (m - j) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
        ⟪radialBasisNormed κ R j k, radialBesselProdLp κ R j m⟫_ℂ := by
  simp [systemMatrixEntry_def]
/-- Off-diagonal vanishing of `systemMatrixEntry` when `n ≠ m - j`. -/
theorem systemMatrixEntry_of_ne (κ R : ℝ) (j : ℤ) (k : ℕ) {m n : ℤ} (h : n ≠ m - j) :
    systemMatrixEntry κ R j k m n = 0 :=
  ite_eq_right_iff.mpr fun h' ↦ False.elim (h h')

/-- Reciprocity symmetry `b_{-(m - j), -m}^{j, k} = (-1)^j b_{m, m - j}^{j, k}`. -/
theorem systemMatrixEntry_symm (κ R : ℝ) (j : ℤ) (k : ℕ) (m : ℤ) :
    systemMatrixEntry κ R j k (-(m - j)) (-m) =
      (-1 : ℂ) ^ j * systemMatrixEntry κ R j k m (m - j) := by
  rw [show (-m : ℤ) = -(m - j) - j by omega, systemMatrixEntry_diag, systemMatrixEntry_diag,
    radialBesselProdLp_neg_neg, inner_smul_right]; ring

/-- For `0 ≤ j`, `b_{m, m - j}^{j, k} = (2π)^{3/2} (κ R)^2 (-i)^j ⟪R_k^{|j|}, P_m^{|j|}⟫_ℂ`. -/
theorem systemMatrixEntry_diag_of_nonneg (κ R : ℝ) {j : ℤ} (hj : 0 ≤ j) (k : ℕ) (m : ℤ) :
    systemMatrixEntry κ R j k m (m - j) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
        ⟪radialBasisNormed κ R |j| k, radialBesselProdLp κ R |j| m⟫_ℂ := by
  rw [abs_of_nonneg hj, systemMatrixEntry_diag]

/-- Angular-sign relation `b_{m, m - j}^{j, k} = (-1)^j b_{m - j, m}^{-j, k}` (in particular for
`j ≤ 0`). -/
theorem systemMatrixEntry_diag_eq_neg (κ R : ℝ) (j : ℤ) (k : ℕ) (m : ℤ) :
    systemMatrixEntry κ R j k m (m - j) =
      (-1 : ℂ) ^ j * systemMatrixEntry κ R (-j) k (m - j) m := by
  have hrhs : systemMatrixEntry κ R (-j) k (m - j) m =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ (-j) *
        ⟪radialBasisNormed κ R (-j) k, radialBesselProdLp κ R (-j) (m - j)⟫_ℂ := by
    rw [systemMatrixEntry_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega))]
  have hI : (-Complex.I : ℂ) ^ j = (-1 : ℂ) ^ j * (-Complex.I) ^ (-j) := by
    rw [show (-1 : ℂ) = (-Complex.I) ^ (2 : ℤ) by norm_num, ← zpow_mul,
      ← zpow_add₀ (neg_ne_zero.mpr Complex.I_ne_zero)]; congr 1; omega
  rw [hrhs, systemMatrixEntry_diag, radialBasisNormed_neg, radialBesselProdLp_sub_neg, hI]; ring

/-- Unified formula expressing `b_{m, m - j}^{j, k}` via
`P_{m - ⌈(j : ℝ) / 2⌉ + ⌈(|j| : ℝ) / 2⌉}^{|j|}` for every `j, m : ℤ`. -/
theorem systemMatrixEntry_diag_eq_abs (κ R : ℝ) (j : ℤ) (k : ℕ) (m : ℤ) :
    systemMatrixEntry κ R j k m (m - j) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
        ⟪radialBasisNormed κ R j k,
          radialBesselProdLp κ R |j| (m - ⌈(j : ℝ) / 2⌉ + ⌈(|j| : ℝ) / 2⌉)⟫_ℂ := by
  rw [systemMatrixEntry_diag, radialBesselProdLp_eq_abs_shift κ R j m]
/-- Representation of `b_{m, m - j}^{j, k}` via `radialInitSeq` when `⌈(j : ℝ) / 2⌉ ≤ m`. -/
theorem systemMatrixEntry_diag_eq_radialInitSeq (κ R : ℝ) (j : ℤ) (k : ℕ) {m : ℤ}
    (hm : ⌈(j : ℝ) / 2⌉ ≤ m) :
    systemMatrixEntry κ R j k m (m - j) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
        ⟪radialBasisNormed κ R j k, radialInitSeq κ R j (m - ⌈(j : ℝ) / 2⌉).toNat⟫_ℂ := by
  rw [systemMatrixEntry_diag_eq_abs, radialInitSeq_def,
    show (((m - ⌈(j : ℝ) / 2⌉).toNat : ℤ) + ⌈(|j| : ℝ) / 2⌉) =
      m - ⌈(j : ℝ) / 2⌉ + ⌈(|j| : ℝ) / 2⌉ by omega]
/-- Lower-triangular vanishing: for `⌈(j : ℝ) / 2⌉ ≤ m` and `m - ⌈(j : ℝ) / 2⌉ < k`,
`b_{m, m - j}^{j, k} = 0`. -/
theorem systemMatrixEntry_diag_eq_zero_of_gt (κ R : ℝ) (j : ℤ) (k : ℕ) {m : ℤ}
    (hm : ⌈(j : ℝ) / 2⌉ ≤ m) (hmk : m - ⌈(j : ℝ) / 2⌉ < (k : ℤ)) :
    systemMatrixEntry κ R j k m (m - j) = 0 := by
  rw [systemMatrixEntry_diag_eq_radialInitSeq κ R j k hm,
    inner_radialBasisNormed_radialInitSeq_of_lt κ R j (by omega), mul_zero]
/-- For `⌈(j : ℝ) / 2⌉ ≤ m`, the series `∑_{k=0}^∞ b_{m, m - j}^{j, k} c_k` truncates to
`k ≤ m - ⌈(j : ℝ) / 2⌉`. -/
theorem hasSum_systemMatrixEntry_diag_mul (κ R : ℝ) (j : ℤ) {m : ℤ} (hm : ⌈(j : ℝ) / 2⌉ ≤ m)
    (c : ℕ → ℂ) :
    HasSum (fun k : ℕ ↦ systemMatrixEntry κ R j k m (m - j) * c k)
      (∑ k ∈ Finset.range ((m - ⌈(j : ℝ) / 2⌉).toNat + 1),
        systemMatrixEntry κ R j k m (m - j) * c k) :=
  hasSum_sum_of_ne_finset_zero fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [systemMatrixEntry_diag_eq_zero_of_gt κ R j k hm (by omega), zero_mul]

/-- Zero-indexed lower-triangular system matrix entry `F^j_{m + 1, k + 1}` for angular mode `j`. -/
def triangularSystemEntry (κ R : ℝ) (j : ℤ) (m k : ℕ) : ℂ :=
  if k ≤ m then
    (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ j * ((κ * R : ℝ) : ℂ) ^ 2 *
      ⟪radialBasisNormed κ R j k, radialInitSeq κ R j m⟫_ℂ
  else 0
/-- Definitional unfolding of `triangularSystemEntry`. -/
theorem triangularSystemEntry_def (κ R : ℝ) (j : ℤ) (m k : ℕ) :
    triangularSystemEntry κ R j m k =
      if k ≤ m then
        (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ j * ((κ * R : ℝ) : ℂ) ^ 2 *
          ⟪radialBasisNormed κ R j k, radialInitSeq κ R j m⟫_ℂ
      else 0 := by rfl
/-- Evaluation of `triangularSystemEntry` in the lower triangle `k ≤ m`. -/
theorem triangularSystemEntry_of_le (κ R : ℝ) (j : ℤ) {m k : ℕ} (hkm : k ≤ m) :
    triangularSystemEntry κ R j m k =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ j * ((κ * R : ℝ) : ℂ) ^ 2 *
        ⟪radialBasisNormed κ R j k, radialInitSeq κ R j m⟫_ℂ :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h hkm)
/-- Strict upper-triangular vanishing of `triangularSystemEntry` when `m < k`. -/
theorem triangularSystemEntry_of_gt (κ R : ℝ) (j : ℤ) {m k : ℕ} (hmk : m < k) :
    triangularSystemEntry κ R j m k = 0 :=
  ite_eq_right_iff.mpr fun hkm ↦ False.elim (not_le_of_gt hmk hkm)
/-- Identification `F^j_{m + 1, k + 1} = b_{m + ⌈(j : ℝ) / 2⌉, m - ⌊(j : ℝ) / 2⌋}^{j, k}`. -/
theorem triangularSystemEntry_eq_systemMatrixEntry (κ R : ℝ) (j : ℤ) (m k : ℕ) :
    triangularSystemEntry κ R j m k =
      systemMatrixEntry κ R j k ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋) := by
  rw [show ((m : ℤ) - ⌊(j : ℝ) / 2⌋) = ((m : ℤ) + ⌈(j : ℝ) / 2⌉) - j by
    have := ceil_half_add_floor_half j; omega]
  rcases le_or_gt k m with hkm | hmk
  · rw [triangularSystemEntry_of_le κ R j hkm, systemMatrixEntry_diag,
      ← radialInitSeq_eq_radialBesselProdLp]; ring
  · rw [triangularSystemEntry_of_gt κ R j hmk,
      systemMatrixEntry_diag_eq_zero_of_gt κ R j k (by omega) (by omega)]
/-- Diagonal entry `F^j_{k + 1, k + 1} = (2π)^{3/2} (-i)^j (κ R)^2 ‖\widetilde{R}_k^{|j|}‖`. -/
@[simp, grind =] theorem triangularSystemEntry_diag (κ R : ℝ) (j : ℤ) (k : ℕ) :
    triangularSystemEntry κ R j k k =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * (-Complex.I) ^ j * ((κ * R : ℝ) : ℂ) ^ 2 *
        (‖radialBasisUnnormed κ R j k‖ : ℂ) := by
  rw [triangularSystemEntry_of_le κ R j le_rfl, inner_radialBasisNormed_radialInitSeq_self]
/-- Non-vanishing of the diagonal entry `F^j_{k + 1, k + 1}` for `0 < κ` and `0 < R`. -/
theorem triangularSystemEntry_diag_ne_zero {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (j : ℤ) (k : ℕ) :
    triangularSystemEntry κ R j k k ≠ 0 := by
  rw [triangularSystemEntry_diag]
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) _).ne')
        (zpow_ne_zero j (neg_ne_zero.mpr Complex.I_ne_zero)))
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (mul_pos hκ hR).ne')))
    (Complex.ofReal_ne_zero.mpr (norm_radialBasisUnnormed_pos hκ hR j k).ne')

/-- Recursive forward-substitution coefficient sequence `k ↦ c_{j, k}` reconstructing the `j`-th
angular mode from data matrix entries `a : ℤ → ℤ → ℂ`. -/
def forwardSubstCoeff (κ R : ℝ) (a : ℤ → ℤ → ℂ) (j : ℤ) (k : ℕ) : ℂ :=
  Nat.strongRecOn k fun n ih ↦
    1 / ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
      (‖radialBasisUnnormed κ R j n‖ : ℂ)) *
      a ((n : ℤ) + ⌈(j : ℝ) / 2⌉) ((n : ℤ) - ⌊(j : ℝ) / 2⌋) -
    ∑ i ∈ (Finset.range n).attach,
      (⟪radialBasisNormed κ R j i.1, radialInitSeq κ R j n⟫_ℂ /
        (‖radialBasisUnnormed κ R j n‖ : ℂ)) * ih i.1 (Finset.mem_range.mp i.2)
/-- Explicit forward-substitution recurrence formula for `forwardSubstCoeff`. -/
theorem forwardSubstCoeff_eq (κ R : ℝ) (a : ℤ → ℤ → ℂ) (j : ℤ) (k : ℕ) :
    forwardSubstCoeff κ R a j k =
      1 / ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
        (‖radialBasisUnnormed κ R j k‖ : ℂ)) *
        a ((k : ℤ) + ⌈(j : ℝ) / 2⌉) ((k : ℤ) - ⌊(j : ℝ) / 2⌋) -
      ∑ i ∈ Finset.range k,
        (⟪radialBasisNormed κ R j i, radialInitSeq κ R j k⟫_ℂ /
          (‖radialBasisUnnormed κ R j k‖ : ℂ)) * forwardSubstCoeff κ R a j i := by
  conv_lhs => unfold forwardSubstCoeff Nat.strongRecOn; rw [WellFounded.fix_eq]
  congr 1
  exact Finset.sum_attach (Finset.range k) fun i ↦
    (⟪radialBasisNormed κ R j i, radialInitSeq κ R j k⟫_ℂ /
      (‖radialBasisUnnormed κ R j k‖ : ℂ)) * forwardSubstCoeff κ R a j i
/-- Base step `k = 0` of `forwardSubstCoeff` (with empty sum). -/
@[simp, grind =] theorem forwardSubstCoeff_zero (κ R : ℝ) (a : ℤ → ℤ → ℂ) (j : ℤ) :
    forwardSubstCoeff κ R a j 0 =
      1 / ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j *
        (‖radialBasisUnnormed κ R j 0‖ : ℂ)) * a ⌈(j : ℝ) / 2⌉ (-⌊(j : ℝ) / 2⌋) := by
  rw [forwardSubstCoeff_eq, Finset.range_zero, Finset.sum_empty, sub_zero]; simp

private lemma row_sum_triangularSystemEntry_eq_iff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (a : ℤ → ℤ → ℂ) (j : ℤ) (c : ℕ → ℂ) (m : ℕ) :
    (∑ k ∈ Finset.range (m + 1), triangularSystemEntry κ R j m k * c k =
      a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋)) ↔
      c m = 1 / ((((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 *
        (-Complex.I) ^ j * (‖radialBasisUnnormed κ R j m‖ : ℂ)) *
        a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋) -
        ∑ i ∈ Finset.range m, (⟪radialBasisNormed κ R j i, radialInitSeq κ R j m⟫_ℂ /
          (‖radialBasisUnnormed κ R j m‖ : ℂ)) * c i := by
  let P : ℂ := (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * ((κ * R : ℝ) : ℂ) ^ 2 * (-Complex.I) ^ j
  let N : ℂ := (‖radialBasisUnnormed κ R j m‖ : ℂ)
  have hD : triangularSystemEntry κ R j m m = P * N := by
    rw [triangularSystemEntry_diag]; dsimp [P, N]; ring
  have hDN : P * N ≠ 0 := hD ▸ triangularSystemEntry_diag_ne_zero hκ hR j m
  have hP : P ≠ 0 := left_ne_zero_of_mul hDN
  have hN : N ≠ 0 := right_ne_zero_of_mul hDN
  have hprev : ∑ i ∈ Finset.range m, triangularSystemEntry κ R j m i * c i =
      P * ∑ i ∈ Finset.range m, ⟪radialBasisNormed κ R j i, radialInitSeq κ R j m⟫_ℂ * c i := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [triangularSystemEntry_of_le κ R j (Finset.mem_range.mp hi).le]; dsimp [P]; ring
  rw [Finset.sum_range_succ, hprev, hD]
  change (P * _ + P * N * c m = _) ↔ c m = 1 / (P * N) * _ - ∑ i ∈ Finset.range m, (_ / N) * c i
  have hsum_div : (∑ i ∈ Finset.range m,
      (⟪radialBasisNormed κ R j i, radialInitSeq κ R j m⟫_ℂ / N) * c i) =
      (∑ i ∈ Finset.range m, ⟪radialBasisNormed κ R j i, radialInitSeq κ R j m⟫_ℂ * c i) / N := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ div_mul_eq_mul_div _ _ _
  rw [hsum_div]
  exact ⟨fun h ↦ by rw [← h]; field_simp [hP, hN]; ring,
    fun h ↦ by rw [h]; field_simp [hP, hN]; ring⟩

/-- Finite-prefix unique solvability: for `0 < κ`, `0 < R`, and any truncation index `M : ℕ`, `c`
satisfies the first `M` rows of `F^j c = a^j` iff `c` agrees with `forwardSubstCoeff` on `k < M`. -/
theorem forall_lt_sum_triangularSystemEntry_eq_iff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (a : ℤ → ℤ → ℂ) (j : ℤ) (c : ℕ → ℂ) (M : ℕ) :
    (∀ m < M, ∑ k ∈ Finset.range (m + 1), triangularSystemEntry κ R j m k * c k =
      a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋)) ↔
      ∀ k < M, c k = forwardSubstCoeff κ R a j k := by
  induction M with
  | zero => simp
  | succ n ih =>
    constructor
    · intro h k hk
      have hprev : ∀ i < n, c i = forwardSubstCoeff κ R a j i :=
        ih.mp fun m hm ↦ h m (Nat.lt_succ_of_lt hm)
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkn | rfl
      · exact hprev k hkn
      · rw [(row_sum_triangularSystemEntry_eq_iff hκ hR a j c k).mp (h k (Nat.lt_succ_self k)),
          forwardSubstCoeff_eq]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ by rw [hprev i (Finset.mem_range.mp hi)]
    · intro h m hm
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hmn | rfl
      · exact ih.mpr (fun k hk ↦ h k (Nat.lt_succ_of_lt hk)) m hmn
      · rw [row_sum_triangularSystemEntry_eq_iff hκ hR a j c m,
          h m (Nat.lt_succ_self m), forwardSubstCoeff_eq]
        congr 1; exact Finset.sum_congr rfl fun i hi ↦ by
          rw [h i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))]
/-- Infinite-system unique solvability: for `0 < κ` and `0 < R`, `c : ℕ → ℂ` satisfies every row of
`F^j c = a^j` if and only if `c k = forwardSubstCoeff κ R a j k` for all `k : ℕ`. -/
theorem forall_sum_triangularSystemEntry_eq_iff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (a : ℤ → ℤ → ℂ) (j : ℤ) (c : ℕ → ℂ) :
    (∀ m : ℕ, ∑ k ∈ Finset.range (m + 1), triangularSystemEntry κ R j m k * c k =
      a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋)) ↔
      ∀ k : ℕ, c k = forwardSubstCoeff κ R a j k :=
  ⟨fun h k ↦ (forall_lt_sum_triangularSystemEntry_eq_iff hκ hR a j c (k + 1)).mp
      (fun m _ ↦ h m) k (Nat.lt_succ_self k),
    fun h m ↦ (forall_lt_sum_triangularSystemEntry_eq_iff hκ hR a j c (m + 1)).mpr
      (fun k _ ↦ h k) m (Nat.lt_succ_self m)⟩
/-- `forwardSubstCoeff κ R a j` solves every row `m` of `F^j c = a^j` when `0 < κ` and `0 < R`. -/
theorem sum_triangularSystemEntry_mul_forwardSubstCoeff {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R)
    (a : ℤ → ℤ → ℂ) (j : ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1),
      triangularSystemEntry κ R j m k * forwardSubstCoeff κ R a j k =
      a ((m : ℤ) + ⌈(j : ℝ) / 2⌉) ((m : ℤ) - ⌊(j : ℝ) / 2⌋) :=
  (forall_sum_triangularSystemEntry_eq_iff hκ hR a j (forwardSubstCoeff κ R a j)).mpr
    (fun _ ↦ rfl) m

end Papers.arxiv_2606_05977

end
