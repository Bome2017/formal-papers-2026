module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19427.Defs
public import TauCeti.NumberTheory.BinaryQuadraticForm.Basic

import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import TauCeti.NumberTheory.BinaryQuadraticForm.Reduction

/-!
# Canonical Level-Two CM Forms, Orbit Structure, and Local Pole Asymptotics

Formalization of the canonical level-two CM quadratic form sets `𝒬_{d, r}^{(2)}`, their single
`Γ₀(2)`-orbit structure for `(d, r) ∈ {(-8, 0), (-4, 2)}`, the weight-six meromorphic CM modular
forms `F_{d, r}` (`F_{-8, 0}` and `F_{-4, 2}`), their holomorphy away from CM points, `Γ₀(2)`
modularity, Fricke `W₂` invariance, and local triple-pole asymptotics at `α₈ = i / √2` and
`α₄ = (-1 + i) / 2` for `arXiv:2607.19427v1`, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.19427».QcalLevel2`: the level-two CM quadratic form set `𝒬_{d, r}^{(2)}`.
* `Papers.«arxiv-2607.19427».quadRightAct`: right `SL(2, ℤ)` slash action `Q | γ = γ⁻¹ • Q`.
* `Papers.«arxiv-2607.19427».quadEvalComplex`: complex quadratic evaluation `Q(z, 1)`.
* `Papers.«arxiv-2607.19427».Q8Form`, `Papers.«arxiv-2607.19427».alpha8`,
  `Papers.«arxiv-2607.19427».Q4Form`, `Papers.«arxiv-2607.19427».alpha4`: the orbit representatives
  `Q₈ = [2, 0, 1]`, `Q₄ = [2, 2, 1]` and CM points `α₈ = i / √2`, `α₄ = (-1 + i) / 2`.
* `Papers.«arxiv-2607.19427».QcalLevel2_neg_eight_zero_eq_orbit`,
  `Papers.«arxiv-2607.19427».QcalLevel2_neg_four_two_eq_orbit`: single `Γ₀(2)`-orbit structure.
* `Papers.«arxiv-2607.19427».cmForm`, `Papers.«arxiv-2607.19427».F8Form`,
  `Papers.«arxiv-2607.19427».F4Form`: the weight-six canonical CM forms `F_{d, r}`.
* `Papers.«arxiv-2607.19427».frickeSlash_F8Form`, `Papers.«arxiv-2607.19427».frickeSlash_F4Form`:
  weight-six Fricke `W₂` invariance of `F_{-8, 0}` and `F_{-4, 2}`.
* `Papers.«arxiv-2607.19427».tendsto_sub_alpha8_cube_mul_F8Form`,
  `Papers.«arxiv-2607.19427».tendsto_sub_alpha4_cube_mul_F4Form`: local triple-pole asymptotics at
  `α₈` and `α₄`.

## Source correspondence

* Section 5, `\label{eq:Fdr}`: `QcalLevel2`, `cmForm`, `F8Form`, `F4Form`.
* Lemma `\label{lem:CM-orbits}`: `QcalLevel2_neg_eight_zero_eq_orbit`,
  `QcalLevel2_neg_four_two_eq_orbit`.
* Lemma `\label{lem:F-fricke}` (`\label{eq:F-fricke}`): `frickeSlash_F8Form`, `frickeSlash_F4Form`.
* Equation `\label{eq:F8-local}`: `differentiableAt_F8Form_sub_principalPart`,
  `tendsto_sub_alpha8_cube_mul_F8Form`, `differentiableAt_F4Form_sub_principalPart`,
  `tendsto_sub_alpha4_cube_mul_F4Form`.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Function Matrix.SpecialLinearGroup ModularForm Topology
open UpperHalfPlane hiding I
open scoped CongruenceSubgroup MatrixGroups ModularForm Real

public section

/-! ### 1. Level-Two CM Quadratic Forms, Right `SL(2, ℤ)` Action, and CM Points -/

/-- The level-two set `𝒬_{d, r}^{(2)}` of positive-definite integral binary quadratic forms
`[a, b, c]` of discriminant `b² - 4 a c = d` satisfying `2 ∣ a` and `b ≡ r (mod 4)`. -/
def QcalLevel2 (d : ℤ) (r : ZMod 4) : Set (TauCeti.BinaryQuadraticForm ℤ) :=
  { Q | 0 < Q.a ∧ Q.discrim = d ∧ (2 : ℤ) ∣ Q.a ∧ (Q.b : ZMod 4) = r }

theorem QcalLevel2_def (d : ℤ) (r : ZMod 4) :
    QcalLevel2 d r = { Q | 0 < Q.a ∧ Q.discrim = d ∧ (2 : ℤ) ∣ Q.a ∧ (Q.b : ZMod 4) = r } := by
  rfl

@[simp]
theorem mem_QcalLevel2 {d : ℤ} {r : ZMod 4} {Q : TauCeti.BinaryQuadraticForm ℤ} :
    Q ∈ QcalLevel2 d r ↔ 0 < Q.a ∧ Q.discrim = d ∧ (2 : ℤ) ∣ Q.a ∧ (Q.b : ZMod 4) = r := by
  rfl

/-- Right `SL(2, ℤ)` slash action `(Q | γ)(x, y) = Q(p x + q y, r x + s y)` for
`γ = !![p, q; r, s]`, realized via the left action of `TauCeti.BinaryQuadraticForm` as `γ⁻¹ • Q`. -/
def quadRightAct (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    TauCeti.BinaryQuadraticForm ℤ :=
  γ⁻¹ • Q

theorem quadRightAct_def (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    quadRightAct Q γ = γ⁻¹ • Q := by rfl

@[simp]
theorem quadRightAct_one (Q : TauCeti.BinaryQuadraticForm ℤ) : quadRightAct Q 1 = Q := by
  simp [quadRightAct]

theorem quadRightAct_mul (Q : TauCeti.BinaryQuadraticForm ℤ) (γ₁ γ₂ : SL(2, ℤ)) :
    quadRightAct Q (γ₁ * γ₂) = quadRightAct (quadRightAct Q γ₁) γ₂ := by
  simp [quadRightAct, mul_inv_rev, mul_smul]

private lemma sl2_inv_entries (γ : SL(2, ℤ)) :
    (γ⁻¹ : SL(2, ℤ)) 0 0 = γ 1 1 ∧ (γ⁻¹ : SL(2, ℤ)) 0 1 = -γ 0 1 ∧
      (γ⁻¹ : SL(2, ℤ)) 1 0 = -γ 1 0 ∧ (γ⁻¹ : SL(2, ℤ)) 1 1 = γ 0 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [SL2_inv_expl]

@[simp]
theorem quadRightAct_a (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    (quadRightAct Q γ).a = Q.a * γ 0 0 ^ 2 + Q.b * γ 0 0 * γ 1 0 + Q.c * γ 1 0 ^ 2 := by
  obtain ⟨_, _, h10, h11⟩ := sl2_inv_entries γ
  rw [quadRightAct, TauCeti.BinaryQuadraticForm.smul_a, h10, h11]; ring

@[simp]
theorem quadRightAct_b (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    (quadRightAct Q γ).b =
      2 * Q.a * γ 0 0 * γ 0 1 + Q.b * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) +
        2 * Q.c * γ 1 0 * γ 1 1 := by
  obtain ⟨h00, h01, h10, h11⟩ := sl2_inv_entries γ
  rw [quadRightAct, TauCeti.BinaryQuadraticForm.smul_b, h00, h01, h10, h11]; ring

@[simp]
theorem quadRightAct_c (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    (quadRightAct Q γ).c = Q.a * γ 0 1 ^ 2 + Q.b * γ 0 1 * γ 1 1 + Q.c * γ 1 1 ^ 2 := by
  obtain ⟨h00, h01, _, _⟩ := sl2_inv_entries γ
  rw [quadRightAct, TauCeti.BinaryQuadraticForm.smul_c, h00, h01]; ring

@[simp]
theorem quadRightAct_discrim (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) :
    (quadRightAct Q γ).discrim = Q.discrim := by
  rw [quadRightAct, TauCeti.BinaryQuadraticForm.discrim_smul]

theorem eval_quadRightAct (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) (x y : ℤ) :
    (quadRightAct Q γ).eval x y = Q.eval (γ 0 0 * x + γ 0 1 * y) (γ 1 0 * x + γ 1 1 * y) := by
  obtain ⟨h00, h01, h10, h11⟩ := sl2_inv_entries γ
  rw [quadRightAct, TauCeti.BinaryQuadraticForm.eval_smul, h00, h01, h10, h11]
  congr 1 <;> ring

/-- Dehomogenized complex evaluation `Q(z, 1) = a z² + b z + c` of an integral binary quadratic
form `Q = [a, b, c]`. -/
def quadEvalComplex (Q : TauCeti.BinaryQuadraticForm ℤ) (z : ℂ) : ℂ :=
  (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ)

theorem quadEvalComplex_def (Q : TauCeti.BinaryQuadraticForm ℤ) (z : ℂ) :
    quadEvalComplex Q z = (Q.a : ℂ) * z ^ 2 + (Q.b : ℂ) * z + (Q.c : ℂ) := by rfl

@[simp]
theorem quadEvalComplex_mk (a b c : ℤ) (z : ℂ) :
    quadEvalComplex ⟨a, b, c⟩ z = (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) := by rfl

/-- Under `γ ∈ SL(2, ℤ)` and `τ ∈ ℍ`, `(Q | γ)(τ, 1) = (denom γ τ)² Q(γ • τ, 1)`. -/
theorem quadEvalComplex_quadRightAct (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    quadEvalComplex (quadRightAct Q γ) (τ : ℂ) =
      denom γ τ ^ 2 * quadEvalComplex Q ((γ • τ : ℍ) : ℂ) := by
  have hden : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hden_eq : ((γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ)) = denom γ τ := by simp [denom]
  have hden' : (γ 1 0 : ℂ) * (τ : ℂ) + (γ 1 1 : ℂ) ≠ 0 := by rwa [hden_eq]
  rw [specialLinearGroup_apply, quadEvalComplex, quadEvalComplex, quadRightAct_a, quadRightAct_b,
    quadRightAct_c, ← hden_eq]
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast]
  push_cast
  field_simp [hden']
  ring

/-- Möbius transformation law `Q(γ • τ, 1) = (denom γ τ)⁻² (Q | γ)(τ, 1)` on `ℍ`. -/
theorem quadEvalComplex_moebius (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    quadEvalComplex Q ((γ • τ : ℍ) : ℂ) =
      (denom γ τ) ^ (-2 : ℤ) * quadEvalComplex (quadRightAct Q γ) (τ : ℂ) := by
  have hden : denom γ τ ≠ 0 := denom_ne_zero γ τ
  rw [quadEvalComplex_quadRightAct, zpow_neg, zpow_ofNat, inv_mul_cancel_left₀ (pow_ne_zero 2 hden)]

/-- Equivariant transformation law `(γ • Q)(γ • τ, 1) = (denom γ τ)⁻² Q(τ, 1)` on `ℍ`. -/
theorem quadEvalComplex_smul_apply (Q : TauCeti.BinaryQuadraticForm ℤ) (γ : SL(2, ℤ)) (τ : ℍ) :
    quadEvalComplex (γ • Q) ((γ • τ : ℍ) : ℂ) =
      (denom γ τ) ^ (-2 : ℤ) * quadEvalComplex Q (τ : ℂ) := by
  rw [quadEvalComplex_moebius, quadRightAct, inv_smul_smul]

/-- The representative binary quadratic form `Q₈ = [2, 0, 1]` of `𝒬_{-8, 0}^{(2)}`. -/
def Q8Form : TauCeti.BinaryQuadraticForm ℤ := ⟨2, 0, 1⟩

theorem Q8Form_def : Q8Form = ⟨2, 0, 1⟩ := by rfl

@[simp] theorem Q8Form_a : Q8Form.a = 2 := by rfl
@[simp] theorem Q8Form_b : Q8Form.b = 0 := by rfl
@[simp] theorem Q8Form_c : Q8Form.c = 1 := by rfl

/-- The CM point `α₈ = i / √2 ∈ ℍ` associated to `Q₈ = [2, 0, 1]`. -/
noncomputable def alpha8 : ℍ :=
  ⟨Complex.I / (Real.sqrt 2 : ℝ), by
    rw [Complex.div_ofReal_im, Complex.I_im]
    exact div_pos one_pos (Real.sqrt_pos.mpr two_pos)⟩

@[simp]
theorem coe_alpha8 : (alpha8 : ℂ) = Complex.I / (Real.sqrt 2 : ℝ) := by rfl

@[simp]
theorem re_alpha8 : alpha8.re = 0 := by
  change (alpha8 : ℂ).re = 0
  simp [coe_alpha8, Complex.div_ofReal_re]

@[simp]
theorem im_alpha8 : alpha8.im = 1 / Real.sqrt 2 := by
  change (alpha8 : ℂ).im = 1 / Real.sqrt 2
  simp [coe_alpha8, Complex.div_ofReal_im]

/-- The representative binary quadratic form `Q₄ = [2, 2, 1]` of `𝒬_{-4, 2}^{(2)}`. -/
def Q4Form : TauCeti.BinaryQuadraticForm ℤ := ⟨2, 2, 1⟩

theorem Q4Form_def : Q4Form = ⟨2, 2, 1⟩ := by rfl

@[simp] theorem Q4Form_a : Q4Form.a = 2 := by rfl
@[simp] theorem Q4Form_b : Q4Form.b = 2 := by rfl
@[simp] theorem Q4Form_c : Q4Form.c = 1 := by rfl

/-- The CM point `α₄ = (-1 + i) / 2 ∈ ℍ` associated to `Q₄ = [2, 2, 1]`. -/
noncomputable def alpha4 : ℍ :=
  ⟨(-1 + Complex.I) / 2, by norm_num [Complex.div_ofNat_im]⟩

@[simp]
theorem coe_alpha4 : (alpha4 : ℂ) = (-1 + Complex.I) / 2 := by rfl

@[simp]
theorem re_alpha4 : alpha4.re = -1 / 2 := by
  change (alpha4 : ℂ).re = -1 / 2
  norm_num [coe_alpha4, Complex.div_ofNat_re]

@[simp]
theorem im_alpha4 : alpha4.im = 1 / 2 := by
  change (alpha4 : ℂ).im = 1 / 2
  norm_num [coe_alpha4, Complex.div_ofNat_im]

theorem Q8Form_mem_QcalLevel2 : Q8Form ∈ QcalLevel2 (-8) 0 := by
  simp [Q8Form, TauCeti.BinaryQuadraticForm.discrim_def, discrim]

theorem Q4Form_mem_QcalLevel2 : Q4Form ∈ QcalLevel2 (-4) 2 := by
  refine ⟨by decide, ?_, ⟨1, rfl⟩, by rfl⟩
  simp [Q4Form, TauCeti.BinaryQuadraticForm.discrim_def, discrim]

/-- `α₈ = i / √2` is fixed by the Fricke involution `W₂`. -/
theorem frickeGL_two_smul_alpha8 : TauCeti.frickeGL ℝ 2 • alpha8 = alpha8 := by
  apply UpperHalfPlane.ext
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [coe_frickeGL_two_smul, coe_alpha8]
  field_simp [hs2, Complex.I_ne_zero]
  linear_combination -hsq - 2 * Complex.I_sq

/-! ### 2. Single `Γ₀(2)`-Orbit Structure of `𝒬_{-8, 0}^{(2)}` and `𝒬_{-4, 2}^{(2)}` -/

private lemma mem_posDef_of_mem_QcalLevel2 {d : ℤ} {r : ZMod 4} (hd : d < 0)
    {Q : TauCeti.BinaryQuadraticForm ℤ} (hQ : Q ∈ QcalLevel2 d r) :
    have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hd.ne⟩
    Q ∈ TauCeti.BinaryQuadraticForm.posDef d.natAbs := by
  have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hd.ne⟩
  exact TauCeti.BinaryQuadraticForm.mem_posDef.mpr ⟨by rw [hQ.2.1]; omega, hQ.1⟩

/-- The right slash action of `Γ₀(2)` preserves `𝒬_{d, r}^{(2)}` for every `d < 0` and
`r : ZMod 4`. -/
theorem quadRightAct_mem_QcalLevel2 {d : ℤ} {r : ZMod 4} (hd : d < 0)
    {Q : TauCeti.BinaryQuadraticForm ℤ} (hQ : Q ∈ QcalLevel2 d r)
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 2) :
    quadRightAct Q γ ∈ QcalLevel2 d r := by
  have : NeZero d.natAbs := ⟨Int.natAbs_ne_zero.mpr hd.ne⟩
  have hpos : quadRightAct Q γ ∈ TauCeti.BinaryQuadraticForm.posDef d.natAbs :=
    (TauCeti.BinaryQuadraticForm.posDef d.natAbs).smul_mem γ⁻¹
      (mem_posDef_of_mem_QcalLevel2 hd hQ)
  obtain ⟨k, hk⟩ := hQ.2.2.1
  obtain ⟨u, hu⟩ : (2 : ℤ) ∣ γ 1 0 := CongruenceSubgroup.mem_Gamma0_iff_dvd.mp hγ
  have hdet := fin_two_mul_sub_mul_eq_one γ
  refine ⟨(TauCeti.BinaryQuadraticForm.mem_posDef.mp hpos).2, by simp [hQ.2.1],
    ⟨k * γ 0 0 ^ 2 + Q.b * γ 0 0 * u + 2 * Q.c * u ^ 2, by rw [quadRightAct_a, hk, hu]; ring⟩, ?_⟩
  have hb : (quadRightAct Q γ).b =
      Q.b + 4 * (k * γ 0 0 * γ 0 1 + Q.b * γ 0 1 * u + Q.c * u * γ 1 1) := by
    rw [quadRightAct_b, hk, hu]
    rw [hu] at hdet
    linear_combination Q.b * hdet
  rw [hb, Int.cast_add, Int.cast_mul, show ((4 : ℤ) : ZMod 4) = 0 by decide, zero_mul, add_zero,
    hQ.2.2.2]

private def quadRightActEquiv {d : ℤ} (hd : d < 0) (r : ZMod 4) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 2) :
    QcalLevel2 d r ≃ QcalLevel2 d r where
  toFun Q := ⟨quadRightAct Q.1 γ, quadRightAct_mem_QcalLevel2 hd Q.2 hγ⟩
  invFun Q := ⟨quadRightAct Q.1 γ⁻¹, quadRightAct_mem_QcalLevel2 hd Q.2 (inv_mem hγ)⟩
  left_inv Q := Subtype.ext (by
    dsimp only; rw [← quadRightAct_mul, mul_inv_cancel, quadRightAct_one])
  right_inv Q := Subtype.ext (by
    dsimp only; rw [← quadRightAct_mul, inv_mul_cancel, quadRightAct_one])

private lemma eq_one_zero_two_of_reduced_eight {f : TauCeti.BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hd : f.discrim = -8) (hr : TauCeti.IsReducedForm f) : f = ⟨1, 0, 2⟩ := by
  obtain ⟨hba, hac, _⟩ := TauCeti.isReducedForm_iff.mp hr
  rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim] at hd
  have hb2 : f.b ^ 2 ≤ f.a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
  have hac2 : f.a ^ 2 ≤ f.a * f.c := by nlinarith
  have ha1 : f.a = 1 := by nlinarith
  have hba1 : -1 ≤ f.b ∧ f.b ≤ 1 := abs_le.mp (by omega)
  rcases (by omega : f.b = -1 ∨ f.b = 0 ∨ f.b = 1) with hb | hb | hb
  · exfalso; rw [ha1, hb] at hd; omega
  · have hc2 : f.c = 2 := by rw [ha1, hb] at hd; omega
    ext <;> simp [ha1, hb, hc2]
  · exfalso; rw [ha1, hb] at hd; omega

private lemma eq_one_zero_one_of_reduced_four {f : TauCeti.BinaryQuadraticForm ℤ}
    (ha : 0 < f.a) (hd : f.discrim = -4) (hr : TauCeti.IsReducedForm f) : f = ⟨1, 0, 1⟩ := by
  obtain ⟨hba, hac, _⟩ := TauCeti.isReducedForm_iff.mp hr
  rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim] at hd
  have hb2 : f.b ^ 2 ≤ f.a ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos ha])
  have hac2 : f.a ^ 2 ≤ f.a * f.c := by nlinarith
  have ha1 : f.a = 1 := by nlinarith
  have hba1 : -1 ≤ f.b ∧ f.b ≤ 1 := abs_le.mp (by omega)
  rcases (by omega : f.b = -1 ∨ f.b = 0 ∨ f.b = 1) with hb | hb | hb
  · exfalso; rw [ha1, hb] at hd; omega
  · have hc1 : f.c = 1 := by rw [ha1, hb] at hd; omega
    ext <;> simp [ha1, hb, hc1]
  · exfalso; rw [ha1, hb] at hd; omega

/-- The set `𝒬_{-8, 0}^{(2)}` is a single `Γ₀(2)`-orbit represented by `Q₈ = [2, 0, 1]`. -/
theorem QcalLevel2_neg_eight_zero_eq_orbit :
    QcalLevel2 (-8) 0 = { quadRightAct Q8Form γ | γ ∈ CongruenceSubgroup.Gamma0 2 } := by
  ext Q
  constructor
  · intro hQ
    let Qp : TauCeti.BinaryQuadraticForm.posDef 8 :=
      ⟨Q, TauCeti.BinaryQuadraticForm.mem_posDef.mpr ⟨hQ.2.1, hQ.1⟩⟩
    obtain ⟨δ, hδ⟩ := TauCeti.BinaryQuadraticForm.exists_smul_isReducedForm Qp
    have hδp := TauCeti.BinaryQuadraticForm.mem_posDef.mp (δ • Qp).2
    have hred : δ • Q = ModularGroup.S • Q8Form := by
      have heq := eq_one_zero_two_of_reduced_eight hδp.2 (by simpa using hδp.1) hδ
      simpa [Qp, Q8Form] using heq
    refine ⟨ModularGroup.S⁻¹ * δ, ?_, ?_⟩
    · have hQ' : quadRightAct Q8Form (ModularGroup.S⁻¹ * δ) = Q := by
        rw [quadRightAct, mul_inv_rev, inv_inv, mul_smul, ← hred, inv_smul_smul]
      rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
      have ha_even : (2 : ℤ) ∣ (quadRightAct Q8Form (ModularGroup.S⁻¹ * δ)).a := by
        rw [hQ']; exact hQ.2.2.1
      rw [quadRightAct_a, Q8Form_a, Q8Form_b, Q8Form_c] at ha_even
      have hc2 : (2 : ℤ) ∣ (ModularGroup.S⁻¹ * δ) 1 0 ^ 2 := by
        obtain ⟨m, hm⟩ := ha_even
        exact ⟨m - (ModularGroup.S⁻¹ * δ) 0 0 ^ 2, by linarith⟩
      exact Int.prime_two.dvd_of_dvd_pow hc2
    · rw [quadRightAct, mul_inv_rev, inv_inv, mul_smul, ← hred, inv_smul_smul]
  · rintro ⟨γ, hγ, rfl⟩
    exact quadRightAct_mem_QcalLevel2 (by norm_num) Q8Form_mem_QcalLevel2 hγ

/-- The set `𝒬_{-4, 2}^{(2)}` is a single `Γ₀(2)`-orbit represented by `Q₄ = [2, 2, 1]`. -/
theorem QcalLevel2_neg_four_two_eq_orbit :
    QcalLevel2 (-4) 2 = { quadRightAct Q4Form γ | γ ∈ CongruenceSubgroup.Gamma0 2 } := by
  ext Q
  constructor
  · intro hQ
    let Qp : TauCeti.BinaryQuadraticForm.posDef 4 :=
      ⟨Q, TauCeti.BinaryQuadraticForm.mem_posDef.mpr ⟨hQ.2.1, hQ.1⟩⟩
    obtain ⟨δ, hδ⟩ := TauCeti.BinaryQuadraticForm.exists_smul_isReducedForm Qp
    have hδp := TauCeti.BinaryQuadraticForm.mem_posDef.mp (δ • Qp).2
    have hred : δ • Q = (ModularGroup.T⁻¹ * ModularGroup.S) • Q4Form := by
      have heq : δ • Q = ⟨1, 0, 1⟩ := by
        simpa [Qp] using eq_one_zero_one_of_reduced_four hδp.2 (by simpa using hδp.1) hδ
      have hTS : (ModularGroup.T⁻¹ * ModularGroup.S) • Q4Form = ⟨1, 0, 1⟩ := by
        rw [mul_smul, TauCeti.BinaryQuadraticForm.S_smul, ← zpow_neg_one,
          TauCeti.BinaryQuadraticForm.T_zpow_smul]
        simp [Q4Form]
      exact heq.trans hTS.symm
    let γ : SL(2, ℤ) := ModularGroup.S⁻¹ * ModularGroup.T * δ
    have hQγ : quadRightAct Q4Form γ = Q := by
      rw [quadRightAct, show γ⁻¹ = δ⁻¹ * (ModularGroup.T⁻¹ * ModularGroup.S) by
        simp [γ, mul_inv_rev, mul_assoc], mul_smul, ← hred, inv_smul_smul]
    refine ⟨γ, ?_, hQγ⟩
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    have ha_even : (2 : ℤ) ∣ (quadRightAct Q4Form γ).a := by
      rw [hQγ]; exact hQ.2.2.1
    rw [quadRightAct_a, Q4Form_a, Q4Form_b, Q4Form_c] at ha_even
    have hc2 : (2 : ℤ) ∣ γ 1 0 ^ 2 := by
      obtain ⟨m, hm⟩ := ha_even
      exact ⟨m - γ 0 0 ^ 2 - γ 0 0 * γ 1 0, by linarith⟩
    exact Int.prime_two.dvd_of_dvd_pow hc2
  · rintro ⟨γ, hγ, rfl⟩
    exact quadRightAct_mem_QcalLevel2 (by norm_num) Q4Form_mem_QcalLevel2 hγ

private def Q8PosDef : TauCeti.BinaryQuadraticForm.posDef 8 :=
  ⟨Q8Form, TauCeti.BinaryQuadraticForm.mem_posDef.mpr
    ⟨Q8Form_mem_QcalLevel2.2.1, Q8Form_mem_QcalLevel2.1⟩⟩

private def Q4PosDef : TauCeti.BinaryQuadraticForm.posDef 4 :=
  ⟨Q4Form, TauCeti.BinaryQuadraticForm.mem_posDef.mpr
    ⟨Q4Form_mem_QcalLevel2.2.1, Q4Form_mem_QcalLevel2.1⟩⟩

private lemma root_Q8Form : TauCeti.BinaryQuadraticForm.root Q8PosDef = alpha8 := by
  symm
  apply (TauCeti.BinaryQuadraticForm.eq_root_iff Q8PosDef alpha8).mpr
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  change (Q8Form.a : ℂ) * (alpha8 : ℂ) ^ 2 + (Q8Form.b : ℂ) * (alpha8 : ℂ) + (Q8Form.c : ℂ) = 0
  rw [coe_alpha8, Q8Form_a, Q8Form_b, Q8Form_c]
  push_cast
  field_simp [hs2]
  linear_combination 2 * Complex.I_sq + hsq

private lemma root_Q4Form : TauCeti.BinaryQuadraticForm.root Q4PosDef = alpha4 := by
  symm
  apply (TauCeti.BinaryQuadraticForm.eq_root_iff Q4PosDef alpha4).mpr
  change (Q4Form.a : ℂ) * (alpha4 : ℂ) ^ 2 + (Q4Form.b : ℂ) * (alpha4 : ℂ) + (Q4Form.c : ℂ) = 0
  rw [coe_alpha4, Q4Form_a, Q4Form_b, Q4Form_c]
  push_cast
  linear_combination (1 / 2 : ℂ) * Complex.I_sq

/-- A point `τ ∈ ℍ` is a root of some `Q ∈ 𝒬_{-8, 0}^{(2)}` if and only if `τ` lies in the
`Γ₀(2)`-orbit of `α₈ = i / √2`. -/
theorem exists_mem_QcalLevel2_neg_eight_zero_eval_eq_zero_iff (τ : ℍ) :
    (∃ Q ∈ QcalLevel2 (-8) 0, quadEvalComplex Q (τ : ℂ) = 0) ↔
      τ ∈ { γ • alpha8 | γ ∈ CongruenceSubgroup.Gamma0 2 } := by
  rw [QcalLevel2_neg_eight_zero_eq_orbit]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, h0⟩
    have hroot : τ = TauCeti.BinaryQuadraticForm.root (γ⁻¹ • Q8PosDef) :=
      (TauCeti.BinaryQuadraticForm.eq_root_iff (γ⁻¹ • Q8PosDef) τ).mpr h0
    rw [TauCeti.BinaryQuadraticForm.root_smul, root_Q8Form] at hroot
    exact ⟨γ⁻¹, inv_mem hγ, hroot.symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨quadRightAct Q8Form γ⁻¹, ⟨γ⁻¹, inv_mem hγ, rfl⟩, ?_⟩
    have hroot : γ • alpha8 = TauCeti.BinaryQuadraticForm.root (γ • Q8PosDef) := by
      rw [TauCeti.BinaryQuadraticForm.root_smul, root_Q8Form]
    rw [quadRightAct, inv_inv, quadEvalComplex]
    exact (TauCeti.BinaryQuadraticForm.eq_root_iff (γ • Q8PosDef) (γ • alpha8)).mp hroot

/-- A point `τ ∈ ℍ` is a root of some `Q ∈ 𝒬_{-4, 2}^{(2)}` if and only if `τ` lies in the
`Γ₀(2)`-orbit of `α₄ = (-1 + i) / 2`. -/
theorem exists_mem_QcalLevel2_neg_four_two_eval_eq_zero_iff (τ : ℍ) :
    (∃ Q ∈ QcalLevel2 (-4) 2, quadEvalComplex Q (τ : ℂ) = 0) ↔
      τ ∈ { γ • alpha4 | γ ∈ CongruenceSubgroup.Gamma0 2 } := by
  rw [QcalLevel2_neg_four_two_eq_orbit]
  constructor
  · rintro ⟨_, ⟨γ, hγ, rfl⟩, h0⟩
    have hroot : τ = TauCeti.BinaryQuadraticForm.root (γ⁻¹ • Q4PosDef) :=
      (TauCeti.BinaryQuadraticForm.eq_root_iff (γ⁻¹ • Q4PosDef) τ).mpr h0
    rw [TauCeti.BinaryQuadraticForm.root_smul, root_Q4Form] at hroot
    exact ⟨γ⁻¹, inv_mem hγ, hroot.symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨quadRightAct Q4Form γ⁻¹, ⟨γ⁻¹, inv_mem hγ, rfl⟩, ?_⟩
    have hroot : γ • alpha4 = TauCeti.BinaryQuadraticForm.root (γ • Q4PosDef) := by
      rw [TauCeti.BinaryQuadraticForm.root_smul, root_Q4Form]
    rw [quadRightAct, inv_inv, quadEvalComplex]
    exact (TauCeti.BinaryQuadraticForm.eq_root_iff (γ • Q4PosDef) (γ • alpha4)).mp hroot

/-! ### 3. Canonical CM Forms `F_{d, r}`, Holomorphy, Modularity, Fricke Symmetry, and Poles -/

/-- The weight-six canonical level-two CM meromorphic modular form
`F_{d, r}(τ) = (|d|^{5/2} / (4 π³)) ∑_{Q ∈ 𝒬_{d, r}^{(2)}} Q(τ, 1)⁻³`. -/
noncomputable def cmForm (d : ℤ) (r : ZMod 4) (τ : ℍ) : ℂ :=
  (((Int.natAbs d : ℝ) ^ (5 / 2 : ℝ) / (4 * Real.pi ^ 3) : ℝ) : ℂ) *
    ∑' Q : QcalLevel2 d r, (quadEvalComplex Q.1 (τ : ℂ)) ^ (-3 : ℤ)

theorem cmForm_def (d : ℤ) (r : ZMod 4) (τ : ℍ) :
    cmForm d r τ =
      (((Int.natAbs d : ℝ) ^ (5 / 2 : ℝ) / (4 * Real.pi ^ 3) : ℝ) : ℂ) *
        ∑' Q : QcalLevel2 d r, (quadEvalComplex Q.1 (τ : ℂ)) ^ (-3 : ℤ) := by rfl

/-- The discriminant `-8` canonical level-two CM form `F_{-8, 0}`. -/
noncomputable def F8Form (τ : ℍ) : ℂ := cmForm (-8) 0 τ

theorem F8Form_def (τ : ℍ) : F8Form τ = cmForm (-8) 0 τ := by rfl

theorem F8Form_eq : F8Form = cmForm (-8) 0 := by rfl

/-- The discriminant `-4` canonical level-two CM form `F_{-4, 2}`. -/
noncomputable def F4Form (τ : ℍ) : ℂ := cmForm (-4) 2 τ

theorem F4Form_def (τ : ℍ) : F4Form τ = cmForm (-4) 2 τ := by rfl

theorem F4Form_eq : F4Form = cmForm (-4) 2 := by rfl

private lemma ab_vec_injective (d : ℤ) (r : ZMod 4) :
    Function.Injective (fun Q : QcalLevel2 d r ↦ (![Q.1.a, Q.1.b] : Fin 2 → ℤ)) := by
  intro Q₁ Q₂ h
  have ha : Q₁.1.a = Q₂.1.a := congrFun h 0
  have hb : Q₁.1.b = Q₂.1.b := congrFun h 1
  have hd₁ : Q₁.1.b ^ 2 - 4 * Q₁.1.a * Q₁.1.c = d := by
    simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using Q₁.2.2.1
  have hd₂ : Q₂.1.b ^ 2 - 4 * Q₂.1.a * Q₂.1.c = d := by
    simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using Q₂.2.2.1
  have ha0 : 0 < Q₁.1.a := Q₁.2.1
  have hc : Q₁.1.c = Q₂.1.c := by
    rw [ha, hb] at hd₁
    rw [ha] at ha0
    nlinarith
  exact Subtype.ext (by ext <;> assumption)

private lemma summable_ab_norm_inv_cube (d : ℤ) (r : ZMod 4) :
    Summable (fun Q : QcalLevel2 d r ↦ (‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ ^ 3)⁻¹) := by
  have hZ2 : Summable (fun v : Fin 2 → ℤ ↦ (‖v‖ ^ 3)⁻¹) :=
    EisensteinSeries.summable_of_isBigO_rpow_norm (a := (3 : ℝ)) (by norm_num)
      ((Asymptotics.isBigO_refl _ _).congr' EventuallyEq.rfl
        (Filter.Eventually.of_forall fun v ↦ by norm_num))
  exact hZ2.comp_injective (ab_vec_injective d r)

private lemma sixteen_sq_mul_normSq_quadEvalComplex {d : ℤ} {Q : TauCeti.BinaryQuadraticForm ℤ}
    (hd : Q.discrim = d) (z : ℂ) :
    16 * (Q.a : ℝ) ^ 2 * Complex.normSq (quadEvalComplex Q z) =
      (4 * (Q.a : ℝ) ^ 2 * z.im ^ 2 + (d : ℝ)) ^ 2 +
        (2 * (Q.a : ℝ) * z.re + (Q.b : ℝ)) ^ 4 +
        2 * (4 * (Q.a : ℝ) ^ 2 * z.im ^ 2 - (d : ℝ)) *
          (2 * (Q.a : ℝ) * z.re + (Q.b : ℝ)) ^ 2 := by
  have hdisc : (Q.b : ℝ) ^ 2 - 4 * (Q.a : ℝ) * (Q.c : ℝ) = (d : ℝ) := by
    exact_mod_cast (by simpa [TauCeti.BinaryQuadraticForm.discrim_def, discrim] using hd)
  have hre : (quadEvalComplex Q z).re =
      (Q.a : ℝ) * (z.re ^ 2 - z.im ^ 2) + (Q.b : ℝ) * z.re + (Q.c : ℝ) := by
    simp [quadEvalComplex, sq]
  have him : (quadEvalComplex Q z).im = (2 * (Q.a : ℝ) * z.re + (Q.b : ℝ)) * z.im := by
    simp [quadEvalComplex, sq]
    ring
  have h4re : 4 * (Q.a : ℝ) * (quadEvalComplex Q z).re =
      (2 * (Q.a : ℝ) * z.re + (Q.b : ℝ)) ^ 2 - 4 * (Q.a : ℝ) ^ 2 * z.im ^ 2 - (d : ℝ) := by
    rw [hre]
    linear_combination -hdisc
  calc 16 * (Q.a : ℝ) ^ 2 * Complex.normSq (quadEvalComplex Q z)
      = (4 * (Q.a : ℝ) * (quadEvalComplex Q z).re) ^ 2 +
          (4 * (Q.a : ℝ) * (quadEvalComplex Q z).im) ^ 2 := by
        rw [Complex.normSq_apply]; ring
    _ = (4 * (Q.a : ℝ) ^ 2 * z.im ^ 2 + (d : ℝ)) ^ 2 +
          (2 * (Q.a : ℝ) * z.re + (Q.b : ℝ)) ^ 4 +
          2 * (4 * (Q.a : ℝ) ^ 2 * z.im ^ 2 - (d : ℝ)) *
            (2 * (Q.a : ℝ) * z.re + (Q.b : ℝ)) ^ 2 := by
        rw [h4re, him]; ring

private lemma finite_box_QcalLevel2 (d : ℤ) (r : ZMod 4) (A B : ℤ) :
    { Q : QcalLevel2 d r | Q.1.a < A ∧ |Q.1.b| < B }.Finite := by
  have hfin : (Set.Ioo (0 : ℤ) A ×ˢ Set.Ioo (-B) B).Finite :=
    (Set.finite_Ioo 0 A).prod (Set.finite_Ioo (-B) B)
  let f : QcalLevel2 d r → ℤ × ℤ := fun Q ↦ (Q.1.a, Q.1.b)
  have hf : Function.Injective f := fun Q₁ Q₂ h ↦
    ab_vec_injective d r (funext fun i ↦ by
      fin_cases i
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h)
  exact (hfin.preimage hf.injOn).subset fun Q hQ ↦ ⟨⟨Q.2.1, hQ.1⟩, abs_lt.mp hQ.2⟩

private lemma exists_strip_tail_bound {d : ℤ} (hd : d < 0) (r : ZMod 4) {X y₀ : ℝ}
    (hX : 0 < X) (hy₀ : 0 < y₀) :
    ∃ (s : Finset (QcalLevel2 d r)) (C : ℝ), 0 < C ∧
      ∀ Q : QcalLevel2 d r, Q ∉ s → ∀ z : ℂ, |z.re| ≤ X → y₀ ≤ z.im →
        quadEvalComplex Q.1 z ≠ 0 ∧
          ‖(quadEvalComplex Q.1 z) ^ (-3 : ℤ)‖ ≤
            C * (‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ ^ 3)⁻¹ := by
  obtain ⟨Δ, rfl, hΔ⟩ : ∃ Δ : ℝ, Δ = -(d : ℝ) ∧ 0 < Δ :=
    ⟨-(d : ℝ), rfl, by exact_mod_cast neg_pos.mpr hd⟩
  obtain ⟨A, hA_pos, hA_sq⟩ :
      ∃ A : ℤ, (1 : ℝ) ≤ (A : ℝ) ∧ -(d : ℝ) ≤ 2 * (A : ℝ) ^ 2 * y₀ ^ 2 := by
    let A₀ : ℤ := ⌈Real.sqrt (-(d : ℝ) / (2 * y₀ ^ 2))⌉ + 1
    refine ⟨A₀, ?_, ?_⟩
    · have : (0 : ℤ) ≤ ⌈Real.sqrt (-(d : ℝ) / (2 * y₀ ^ 2))⌉ :=
        Int.ceil_nonneg (Real.sqrt_nonneg _)
      exact_mod_cast (by omega : (1 : ℤ) ≤ A₀)
    · have h1 : Real.sqrt (-(d : ℝ) / (2 * y₀ ^ 2)) ≤ (A₀ : ℝ) := by
        calc Real.sqrt (-(d : ℝ) / (2 * y₀ ^ 2))
            ≤ (⌈Real.sqrt (-(d : ℝ) / (2 * y₀ ^ 2))⌉ : ℝ) := Int.le_ceil _
          _ ≤ (A₀ : ℝ) := by push_cast [A₀]; linarith
      have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rw [Real.mul_self_sqrt (by positivity), div_le_iff₀ (by positivity)] at h2
      linarith
  obtain ⟨B, hB_ge⟩ : ∃ B : ℤ, 4 * (A : ℝ) * X + 2 ≤ (B : ℝ) := by
    let B₀ : ℤ := ⌈4 * (A : ℝ) * X⌉ + 2
    refine ⟨B₀, ?_⟩
    calc 4 * (A : ℝ) * X + 2
        ≤ (⌈4 * (A : ℝ) * X⌉ : ℝ) + 2 := by linarith [Int.le_ceil (4 * (A : ℝ) * X)]
      _ = (B₀ : ℝ) := by push_cast [B₀]; ring
  let s : Finset (QcalLevel2 d r) := (finite_box_QcalLevel2 d r A B).toFinset
  obtain ⟨c₁, hc₁_def, hc₁_pos⟩ :
      ∃ c₁ : ℝ, c₁ = min (y₀ ^ 4 / 4) (y₀ ^ 2 / 2) / (2 + 8 * X ^ 2) ∧ 0 < c₁ :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨c₂, hc₂_def, hc₂_pos⟩ :
      ∃ c₂ : ℝ, c₂ = y₀ ^ 2 / (8 * (1 + (A : ℝ) ^ 2)) ∧ 0 < c₂ :=
    ⟨_, rfl, by positivity⟩
  obtain ⟨c₀, hc₀, hc₀₁, hc₀₂⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ c₁ ∧ c₀ ≤ c₂ :=
    ⟨min c₁ c₂, lt_min hc₁_pos hc₂_pos, min_le_left _ _, min_le_right _ _⟩
  refine ⟨s, (Real.sqrt c₀ ^ 3)⁻¹, by positivity, fun Q hQs z hzX hzy ↦ ?_⟩
  have hnot : ¬ (Q.1.a < A ∧ |Q.1.b| < B) := by
    simpa [s] using hQs
  have ha1 : 1 ≤ (Q.1.a : ℝ) := by
    have ha1_int : 1 ≤ Q.1.a := Q.2.1
    exact_mod_cast ha1_int
  have ha0 : 0 < (Q.1.a : ℝ) := by positivity
  have hnorm_id := sixteen_sq_mul_normSq_quadEvalComplex Q.2.2.1 z
  have hnorm_ge :
      c₀ * ((Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2) ≤ Complex.normSq (quadEvalComplex Q.1 z) := by
    by_cases haA : A ≤ Q.1.a
    · have haA' : (A : ℝ) ≤ (Q.1.a : ℝ) := by exact_mod_cast haA
      have h4ay : 2 * (Q.1.a : ℝ) ^ 2 * y₀ ^ 2 ≤ 4 * (Q.1.a : ℝ) ^ 2 * z.im ^ 2 + (d : ℝ) := by
        have hay : (Q.1.a : ℝ) ^ 2 * y₀ ^ 2 ≤ (Q.1.a : ℝ) ^ 2 * z.im ^ 2 := by gcongr
        have hAa : (A : ℝ) ^ 2 * y₀ ^ 2 ≤ (Q.1.a : ℝ) ^ 2 * y₀ ^ 2 := by gcongr
        linarith only [hay, hAa, hA_sq]
      have hsq1 : 4 * y₀ ^ 4 * (Q.1.a : ℝ) ^ 4 ≤
          (4 * (Q.1.a : ℝ) ^ 2 * z.im ^ 2 + (d : ℝ)) ^ 2 := by
        have hmul := mul_self_le_mul_self (by positivity) h4ay
        linarith only [hmul]
      have hsq2 : 8 * y₀ ^ 2 * (Q.1.a : ℝ) ^ 2 * (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2 ≤
          2 * (4 * (Q.1.a : ℝ) ^ 2 * z.im ^ 2 - (d : ℝ)) *
            (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2 := by
        have hay : (Q.1.a : ℝ) ^ 2 * y₀ ^ 2 ≤ (Q.1.a : ℝ) ^ 2 * z.im ^ 2 := by gcongr
        have hd0 : (d : ℝ) < 0 := by exact_mod_cast hd
        exact mul_le_mul_of_nonneg_right (by linarith only [hay, hd0]) (sq_nonneg _)
      have h16 :
          16 * (Q.1.a : ℝ) ^ 2 *
              (y₀ ^ 4 / 4 * (Q.1.a : ℝ) ^ 2 +
                y₀ ^ 2 / 2 * (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2) ≤
            16 * (Q.1.a : ℝ) ^ 2 * Complex.normSq (quadEvalComplex Q.1 z) := by
        rw [hnorm_id]
        have hnn := sq_nonneg ((2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2)
        linarith only [hsq1, hsq2, hnn]
      have hmid :
          y₀ ^ 4 / 4 * (Q.1.a : ℝ) ^ 2 +
              y₀ ^ 2 / 2 * (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2 ≤
            Complex.normSq (quadEvalComplex Q.1 z) :=
        le_of_mul_le_mul_left h16 (by positivity)
      have hquad :
          (Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2 ≤
            (2 + 8 * X ^ 2) *
              ((Q.1.a : ℝ) ^ 2 + (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2) := by
        have hx2 : z.re ^ 2 ≤ X ^ 2 := sq_le_sq.mpr (by rwa [abs_of_pos hX])
        have hax2 : (Q.1.a : ℝ) ^ 2 * z.re ^ 2 ≤ (Q.1.a : ℝ) ^ 2 * X ^ 2 :=
          mul_le_mul_of_nonneg_left hx2 (sq_nonneg _)
        have hs1 := sq_nonneg (4 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ))
        have hs2 := sq_nonneg (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ))
        have hs3 := mul_nonneg (sq_nonneg X) (sq_nonneg (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)))
        have hs4 := sq_nonneg (Q.1.a : ℝ)
        linarith only [hax2, hs1, hs2, hs3, hs4]
      have hmin_ab :
          min (y₀ ^ 4 / 4) (y₀ ^ 2 / 2) *
              ((Q.1.a : ℝ) ^ 2 + (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2) ≤
            y₀ ^ 4 / 4 * (Q.1.a : ℝ) ^ 2 +
              y₀ ^ 2 / 2 * (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_right (min_le_left (y₀ ^ 4 / 4) (y₀ ^ 2 / 2))
          (sq_nonneg (Q.1.a : ℝ))
        have hm2 := mul_le_mul_of_nonneg_right (min_le_right (y₀ ^ 4 / 4) (y₀ ^ 2 / 2))
          (sq_nonneg (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)))
        linarith only [hm1, hm2]
      have hc₁_le :
          c₁ * ((Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2) ≤ Complex.normSq (quadEvalComplex Q.1 z) := by
        rw [hc₁_def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        calc min (y₀ ^ 4 / 4) (y₀ ^ 2 / 2) * ((Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2)
            ≤ min (y₀ ^ 4 / 4) (y₀ ^ 2 / 2) *
                ((2 + 8 * X ^ 2) *
                  ((Q.1.a : ℝ) ^ 2 + (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2)) :=
              mul_le_mul_of_nonneg_left hquad (by positivity)
          _ = (min (y₀ ^ 4 / 4) (y₀ ^ 2 / 2) *
                ((Q.1.a : ℝ) ^ 2 + (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2)) *
                (2 + 8 * X ^ 2) := by ring
          _ ≤ Complex.normSq (quadEvalComplex Q.1 z) * (2 + 8 * X ^ 2) :=
              mul_le_mul_of_nonneg_right (hmin_ab.trans hmid) (by positivity)
      exact (mul_le_mul_of_nonneg_right hc₀₁ (by positivity)).trans hc₁_le
    · push Not at haA
      have hbB : B ≤ |Q.1.b| := le_of_not_gt fun hbB ↦ hnot ⟨haA, hbB⟩
      have haA' : (Q.1.a : ℝ) ≤ (A : ℝ) := by exact_mod_cast haA.le
      have hbB' : (B : ℝ) ≤ |(Q.1.b : ℝ)| := by exact_mod_cast hbB
      have h2ax : |2 * (Q.1.a : ℝ) * z.re| ≤ |(Q.1.b : ℝ)| / 2 := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos ha0]
        have hax : (Q.1.a : ℝ) * |z.re| ≤ (A : ℝ) * X :=
          mul_le_mul haA' hzX (abs_nonneg _) (by positivity)
        linarith only [hax, hB_ge, hbB']
      have hlin : |(Q.1.b : ℝ)| / 2 ≤ |2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)| := by
        have htri := abs_sub_abs_le_abs_sub (Q.1.b : ℝ) (-(2 * (Q.1.a : ℝ) * z.re))
        rw [sub_neg_eq_add, abs_neg, add_comm] at htri
        linarith only [htri, h2ax]
      have hlin_sq : (Q.1.b : ℝ) ^ 2 / 4 ≤ (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2 := by
        have hmul := mul_self_le_mul_self (by positivity) hlin
        rw [← sq, div_pow, ← sq, sq_abs, sq_abs] at hmul
        linarith only [hmul]
      have hsq2 : 2 * (Q.1.a : ℝ) ^ 2 * y₀ ^ 2 * (Q.1.b : ℝ) ^ 2 ≤
          2 * (4 * (Q.1.a : ℝ) ^ 2 * z.im ^ 2 - (d : ℝ)) *
            (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2 := by
        have hay : (Q.1.a : ℝ) ^ 2 * y₀ ^ 2 ≤ (Q.1.a : ℝ) ^ 2 * z.im ^ 2 := by gcongr
        have hd0 : (d : ℝ) < 0 := by exact_mod_cast hd
        have hpos_ay : 0 ≤ (Q.1.a : ℝ) ^ 2 * y₀ ^ 2 := by positivity
        calc 2 * (Q.1.a : ℝ) ^ 2 * y₀ ^ 2 * (Q.1.b : ℝ) ^ 2
            = 8 * (Q.1.a : ℝ) ^ 2 * y₀ ^ 2 * ((Q.1.b : ℝ) ^ 2 / 4) := by ring
          _ ≤ 2 * (4 * (Q.1.a : ℝ) ^ 2 * z.im ^ 2 - (d : ℝ)) *
                (2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2 :=
            mul_le_mul (by linarith only [hay, hd0]) hlin_sq (by positivity)
              (by linarith only [hay, hd0, hpos_ay])
      have h16 : 16 * (Q.1.a : ℝ) ^ 2 * (y₀ ^ 2 / 8 * (Q.1.b : ℝ) ^ 2) ≤
          16 * (Q.1.a : ℝ) ^ 2 * Complex.normSq (quadEvalComplex Q.1 z) := by
        rw [hnorm_id]
        have hs1 := sq_nonneg (4 * (Q.1.a : ℝ) ^ 2 * z.im ^ 2 + (d : ℝ))
        have hs2 := sq_nonneg ((2 * (Q.1.a : ℝ) * z.re + (Q.1.b : ℝ)) ^ 2)
        linarith only [hsq2, hs1, hs2]
      have hmid : y₀ ^ 2 / 8 * (Q.1.b : ℝ) ^ 2 ≤ Complex.normSq (quadEvalComplex Q.1 z) :=
        le_of_mul_le_mul_left h16 (by positivity)
      have hb1 : 1 ≤ (Q.1.b : ℝ) ^ 2 := by
        have h4AX : 0 ≤ 4 * (A : ℝ) * X := by positivity
        have hb2 : 2 ≤ |(Q.1.b : ℝ)| := by linarith only [h4AX, hB_ge, hbB']
        calc (1 : ℝ) ≤ 2 ^ 2 := by norm_num
          _ ≤ |(Q.1.b : ℝ)| ^ 2 := pow_le_pow_left₀ (by norm_num) hb2 2
          _ = (Q.1.b : ℝ) ^ 2 := sq_abs _
      have hab_b : (Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2 ≤
          (1 + (A : ℝ) ^ 2) * (Q.1.b : ℝ) ^ 2 := by
        have ha2 : (Q.1.a : ℝ) ^ 2 ≤ (A : ℝ) ^ 2 :=
          sq_le_sq' (by linarith only [ha0, hA_pos]) haA'
        have hAb : (A : ℝ) ^ 2 * 1 ≤ (A : ℝ) ^ 2 * (Q.1.b : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hb1 (sq_nonneg _)
        linarith only [ha2, hAb]
      have hc₂_le :
          c₂ * ((Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2) ≤ Complex.normSq (quadEvalComplex Q.1 z) := by
        rw [hc₂_def]
        calc y₀ ^ 2 / (8 * (1 + (A : ℝ) ^ 2)) * ((Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2)
            ≤ y₀ ^ 2 / (8 * (1 + (A : ℝ) ^ 2)) * ((1 + (A : ℝ) ^ 2) * (Q.1.b : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hab_b (by positivity)
          _ = y₀ ^ 2 / 8 * (Q.1.b : ℝ) ^ 2 := by field_simp
          _ ≤ Complex.normSq (quadEvalComplex Q.1 z) := hmid
      exact (mul_le_mul_of_nonneg_right hc₀₂ (by positivity)).trans hc₂_le
  have hv_pos : 0 < ‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ := by
    have h0 : ‖(Q.1.a : ℤ)‖ ≤ ‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ :=
      norm_le_pi_norm (![Q.1.a, Q.1.b] : Fin 2 → ℤ) 0
    have ha_norm : (1 : ℝ) ≤ ‖(Q.1.a : ℤ)‖ := by
      rw [Int.norm_eq_abs, ← Int.cast_abs, abs_of_pos Q.2.1]; exact ha1
    linarith only [h0, ha_norm]
  have hv_sq : ‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ ^ 2 ≤ (Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2 := by
    have hv_le :
        ‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ ≤ Real.sqrt ((Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2) := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i ↦ ?_
      fin_cases i
      · change ‖Q.1.a‖ ≤ Real.sqrt ((Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2)
        rw [Int.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (Q.1.b : ℝ)])
      · change ‖Q.1.b‖ ≤ Real.sqrt ((Q.1.a : ℝ) ^ 2 + (Q.1.b : ℝ) ^ 2)
        rw [Int.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith only [sq_nonneg (Q.1.a : ℝ)])
    have hsq := mul_self_le_mul_self (norm_nonneg _) hv_le
    rwa [← sq, Real.mul_self_sqrt (by positivity)] at hsq
  have hw_sq : c₀ * ‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ ^ 2 ≤ ‖quadEvalComplex Q.1 z‖ ^ 2 := by
    rw [Complex.sq_norm]
    exact (mul_le_mul_of_nonneg_left hv_sq hc₀.le).trans hnorm_ge
  have hw_pos : 0 < ‖quadEvalComplex Q.1 z‖ := by
    by_contra h0
    have hz0 : ‖quadEvalComplex Q.1 z‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
    rw [hz0] at hw_sq
    have hpos_lhs : 0 < c₀ * ‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ ^ 2 :=
      mul_pos hc₀ (pow_pos hv_pos 2)
    have hzero_sq : (0 : ℝ) ^ 2 = 0 := by norm_num
    rw [hzero_sq] at hw_sq
    linarith only [hpos_lhs, hw_sq]
  refine ⟨norm_pos_iff.mp hw_pos, ?_⟩
  have hw_ge : Real.sqrt c₀ * ‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ ≤ ‖quadEvalComplex Q.1 z‖ := by
    have h := Real.sqrt_le_sqrt hw_sq
    rwa [Real.sqrt_mul hc₀.le, Real.sqrt_sq hv_pos.le, Real.sqrt_sq hw_pos.le] at h
  have hw_cube :
      (Real.sqrt c₀) ^ 3 * ‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ ^ 3 ≤ ‖quadEvalComplex Q.1 z‖ ^ 3 := by
    simpa [mul_pow] using pow_le_pow_left₀ (by positivity) hw_ge 3
  rw [norm_zpow, zpow_neg, zpow_ofNat, ← mul_inv]
  exact inv_anti₀ (by positivity) hw_cube

/-- Absolute convergence of `∑_{Q ∈ 𝒬_{d, r}^{(2)}} ‖Q(z, 1)⁻³‖` at every `z` in the upper
half-plane when `d < 0`. -/
theorem summable_norm_cmSummand {d : ℤ} (hd : d < 0) (r : ZMod 4) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun Q : QcalLevel2 d r ↦ ‖(quadEvalComplex Q.1 z) ^ (-3 : ℤ)‖) := by
  obtain ⟨s, C, _, hbound⟩ :=
    exists_strip_tail_bound hd r (X := |z.re| + 1) (y₀ := z.im / 2) (by positivity) (half_pos hz)
  rw [← Finset.summable_compl_iff s]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun Q ↦ (hbound Q.1 Q.2 z (by linarith) (by linarith)).2)
    (((summable_ab_norm_inv_cube d r).mul_left C).subtype _)

theorem summable_cmSummand {d : ℤ} (hd : d < 0) (r : ZMod 4) {z : ℂ} (hz : 0 < z.im) :
    Summable (fun Q : QcalLevel2 d r ↦ (quadEvalComplex Q.1 z) ^ (-3 : ℤ)) :=
  (summable_norm_cmSummand hd r hz).of_norm

/-- Locally uniform absolute convergence of `∑_{Q ∈ 𝒬_{d, r}^{(2)}} ‖Q(z, 1)⁻³‖` away from the CM
points in the upper half-plane. -/
theorem summableLocallyUniformlyOn_norm_cmSummand {d : ℤ} (hd : d < 0) (r : ZMod 4) :
    SummableLocallyUniformlyOn
      (fun (Q : QcalLevel2 d r) (z : ℂ) ↦ ‖(quadEvalComplex Q.1 z) ^ (-3 : ℤ)‖)
      { z : ℂ | 0 < z.im ∧ ∀ Q ∈ QcalLevel2 d r, quadEvalComplex Q z ≠ 0 } := by
  set Ω : Set ℂ := { z : ℂ | 0 < z.im ∧ ∀ Q ∈ QcalLevel2 d r, quadEvalComplex Q z ≠ 0 }
  refine summableLocallyUniformlyOn_of_of_forall_exists_nhds fun z₀ hz₀ ↦ ?_
  obtain ⟨s, C, _, hbound⟩ := exists_strip_tail_bound hd r
    (X := |z₀.re| + 1) (y₀ := z₀.im / 2) (by positivity) (half_pos hz₀.1)
  let U₁ : Set ℂ := { z : ℂ | |z.re| < |z₀.re| + 1 ∧ z₀.im / 2 < z.im }
  have hU₁_open : IsOpen U₁ :=
    ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  let U₂ : Set ℂ := ⋂ Q ∈ s, { z : ℂ | quadEvalComplex Q.1 z ≠ 0 }
  have hU₂_open : IsOpen U₂ := isOpen_biInter_finset fun Q _ ↦
    isOpen_ne_fun (by unfold quadEvalComplex; fun_prop) continuous_const
  let V : Set ℂ := U₁ ∩ U₂
  have hV_open : IsOpen V := hU₁_open.inter hU₂_open
  have hz₀V : z₀ ∈ V :=
    ⟨⟨by linarith, half_lt_self hz₀.1⟩, Set.mem_iInter₂.mpr fun Q _ ↦ hz₀.2 Q.1 Q.2⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV_open z₀ hz₀V
  let B : Set ℂ := Metric.closedBall z₀ (ε / 2)
  have hB_sub_V : B ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hε)).trans hball
  have hB_compact : IsCompact B := isCompact_closedBall z₀ (ε / 2)
  have hfin_bound : ∀ Q ∈ s, ∃ M : ℝ, ∀ z ∈ B, ‖(quadEvalComplex Q.1 z) ^ (-3 : ℤ)‖ ≤ M := by
    intro Q hQs
    have hcont : ContinuousOn (fun z : ℂ ↦ ‖(quadEvalComplex Q.1 z) ^ (-3 : ℤ)‖) B := by
      refine ContinuousOn.norm (ContinuousOn.zpow₀ (by unfold quadEvalComplex; fun_prop) (-3) ?_)
      intro z hz
      exact .inl (Set.mem_iInter₂.mp (hB_sub_V hz).2 Q hQs)
    obtain ⟨M, hM⟩ := hB_compact.exists_bound_of_continuousOn hcont
    exact ⟨M, fun z hz ↦ (Real.le_norm_self _).trans (hM z hz)⟩
  choose M_fin hM_fin using hfin_bound
  classical
  let u : QcalLevel2 d r → ℝ := fun Q ↦
    if hQs : Q ∈ s then M_fin Q hQs else C * (‖(![Q.1.a, Q.1.b] : Fin 2 → ℤ)‖ ^ 3)⁻¹
  have hu_sum : Summable u := by
    rw [← Finset.summable_compl_iff s]
    refine (((summable_ab_norm_inv_cube d r).mul_left C).subtype _).congr fun Q ↦ ?_
    dsimp only [u, Function.comp_apply]
    simp only [Q.2, ↓reduceDIte]
  refine ⟨Ω ∩ B, inter_mem_nhdsWithin Ω (Metric.closedBall_mem_nhds z₀ (half_pos hε)),
    (HasSumUniformlyOn.of_norm_le_summable hu_sum ?_).summableUniformlyOn⟩
  intro Q z hz
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  dsimp only [u]
  by_cases hQs : Q ∈ s
  · simp only [hQs, ↓reduceDIte]
    exact hM_fin Q hQs z hz.2
  · simp only [hQs, ↓reduceDIte]
    have hzV := hB_sub_V hz.2
    exact (hbound Q hQs z hzV.1.1.le hzV.1.2.le).2

private lemma differentiableAt_filtered_cmTsum {d : ℤ} (hd : d < 0) (r : ZMod 4)
    (P : QcalLevel2 d r → Prop) [DecidablePred P] {z₀ : ℂ} (hz₀ : 0 < z₀.im)
    (hP : ∀ Q : QcalLevel2 d r, P Q → quadEvalComplex Q.1 z₀ ≠ 0) :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ ∑' Q : QcalLevel2 d r,
        if P Q then (quadEvalComplex Q.1 z) ^ (-3 : ℤ) else 0) z₀ := by
  obtain ⟨s, C, _, hbound⟩ := exists_strip_tail_bound hd r
    (X := |z₀.re| + 1) (y₀ := z₀.im / 2) (by positivity) (half_pos hz₀)
  let U : Set ℂ := { z : ℂ | |z.re| < |z₀.re| + 1 ∧ z₀.im / 2 < z.im }
  have hU_open : IsOpen U :=
    ((isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const)).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hz₀U : z₀ ∈ U := ⟨by linarith, half_lt_self hz₀⟩
  let g : QcalLevel2 d r → ℂ → ℂ := fun Q z ↦
    if P Q then (quadEvalComplex Q.1 z) ^ (-3 : ℤ) else 0
  let S : Set (QcalLevel2 d r) := s
  have htail_unif : SummableLocallyUniformlyOn (fun (Q : ↥Sᶜ) (z : ℂ) ↦ g Q.1 z) U := by
    refine (HasSumUniformlyOn.of_norm_le_summable
      (((summable_ab_norm_inv_cube d r).mul_left C).subtype _)
      ?_).hasSumLocallyUniformlyOn.summableLocallyUniformlyOn
    intro Q z hz
    have hQns : Q.1 ∉ s := fun hmem ↦ Q.2 (Finset.mem_coe.mpr hmem)
    dsimp [g]
    split_ifs
    · exact (hbound Q.1 hQns z hz.1.le hz.2.le).2
    · rw [norm_zero]
      have hv := norm_nonneg (![Q.1.1.a, Q.1.1.b] : Fin 2 → ℤ)
      positivity
  have htail_diff : DifferentiableAt ℂ (fun z : ℂ ↦ ∑' Q : ↥Sᶜ, g Q.1 z) z₀ := by
    refine (htail_unif.differentiableOn hU_open ?_).differentiableAt (hU_open.mem_nhds hz₀U)
    intro Q z hz
    have hQns : Q.1 ∉ s := fun hmem ↦ Q.2 (Finset.mem_coe.mpr hmem)
    dsimp [g]
    split_ifs
    · exact DifferentiableAt.zpow (by unfold quadEvalComplex; fun_prop)
        (.inl (hbound Q.1 hQns z hz.1.le hz.2.le).1)
    · exact differentiableAt_const 0
  have hfin_diff : DifferentiableAt ℂ (fun z : ℂ ↦ ∑ Q ∈ s, g Q z) z₀ := by
    refine DifferentiableAt.fun_sum fun Q _ ↦ ?_
    dsimp [g]
    split_ifs with hPQ
    · exact DifferentiableAt.zpow (by unfold quadEvalComplex; fun_prop) (.inl (hP Q hPQ))
    · exact differentiableAt_const 0
  refine (hfin_diff.add htail_diff).congr_of_eventuallyEq ?_
  filter_upwards [hU_open.mem_nhds hz₀U] with z hz
  have hsum : Summable (fun Q : QcalLevel2 d r ↦ g Q z) := by
    refine (summable_norm_cmSummand hd r (z := z) (by linarith [hz.2])).of_norm_bounded fun Q ↦ ?_
    dsimp [g]
    split_ifs
    · exact le_rfl
    · rw [norm_zero]; exact norm_nonneg _
  exact hsum.sum_add_tsum_compl.symm

/-- `cmForm d r ∘ ofComplex` is holomorphic at every point `z` of the upper half-plane where no
`Q ∈ 𝒬_{d, r}^{(2)}` vanishes. -/
theorem differentiableAt_cmForm_comp_ofComplex {d : ℤ} (hd : d < 0) (r : ZMod 4) {z : ℂ}
    (hz : 0 < z.im) (hzero : ∀ Q ∈ QcalLevel2 d r, quadEvalComplex Q z ≠ 0) :
    DifferentiableAt ℂ (cmForm d r ∘ ofComplex) z := by
  have htsum : DifferentiableAt ℂ
      (fun w : ℂ ↦ ∑' Q : QcalLevel2 d r, (quadEvalComplex Q.1 w) ^ (-3 : ℤ)) z := by
    simpa using differentiableAt_filtered_cmTsum hd r (fun _ ↦ True) hz fun Q _ ↦ hzero Q.1 Q.2
  refine (htsum.const_mul
    (((Int.natAbs d : ℝ) ^ (5 / 2 : ℝ) / (4 * Real.pi ^ 3) : ℝ) : ℂ)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds hz] with w hw
  simp [cmForm, ofComplex_apply_of_im_pos hw]

/-- `F_{-8, 0} ∘ ofComplex` is holomorphic at every `τ ∈ ℍ` outside the `Γ₀(2)`-orbit of `α₈`. -/
theorem differentiableAt_F8Form {τ : ℍ}
    (hτ : τ ∉ {γ • alpha8 | γ ∈ CongruenceSubgroup.Gamma0 2}) :
    DifferentiableAt ℂ (F8Form ∘ ofComplex) (τ : ℂ) := by
  rw [F8Form_eq]
  refine differentiableAt_cmForm_comp_ofComplex (by norm_num) 0 τ.im_pos fun Q hQ h0 ↦ hτ ?_
  exact (exists_mem_QcalLevel2_neg_eight_zero_eval_eq_zero_iff τ).mp ⟨Q, hQ, h0⟩

/-- `F_{-4, 2} ∘ ofComplex` is holomorphic at every `τ ∈ ℍ` outside the `Γ₀(2)`-orbit of `α₄`. -/
theorem differentiableAt_F4Form {τ : ℍ}
    (hτ : τ ∉ {γ • alpha4 | γ ∈ CongruenceSubgroup.Gamma0 2}) :
    DifferentiableAt ℂ (F4Form ∘ ofComplex) (τ : ℂ) := by
  rw [F4Form_eq]
  refine differentiableAt_cmForm_comp_ofComplex (by norm_num) 2 τ.im_pos fun Q hQ h0 ↦ hτ ?_
  exact (exists_mem_QcalLevel2_neg_four_two_eval_eq_zero_iff τ).mp ⟨Q, hQ, h0⟩

/-- Weight-six `Γ₀(2)` slash invariance of `cmForm d r` for every `d < 0` and `r : ZMod 4`. -/
theorem slash_cmForm {d : ℤ} (hd : d < 0) (r : ZMod 4) {g : GL (Fin 2) ℝ} (hg : g ∈ Γ₀2) :
    cmForm d r ∣[(6 : ℤ)] g = cmForm d r := by
  obtain ⟨γ, hγ, rfl⟩ := hg
  rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← SL_slash]
  ext τ
  have hden : denom γ τ ≠ 0 := denom_ne_zero γ τ
  rw [SL_slash_apply, cmForm, cmForm, mul_assoc, ← tsum_mul_right]
  congr 1
  have hterm : ∀ Q : QcalLevel2 d r,
      (quadEvalComplex Q.1 ((γ • τ : ℍ) : ℂ)) ^ (-3 : ℤ) * denom γ τ ^ (-6 : ℤ) =
        (quadEvalComplex (quadRightAct Q.1 γ) (τ : ℂ)) ^ (-3 : ℤ) := fun Q ↦ by
    rw [quadEvalComplex_moebius Q.1 γ τ, mul_zpow, mul_comm _ (denom γ τ ^ (-6 : ℤ)),
      ← mul_assoc, ← zpow_mul, show (-2 : ℤ) * (-3 : ℤ) = 6 by decide, ← zpow_add₀ hden,
      show (-6 : ℤ) + 6 = 0 by decide, zpow_zero, one_mul]
  simp_rw [hterm]
  exact (quadRightActEquiv hd r hγ).tsum_eq
    (fun Q : QcalLevel2 d r ↦ (quadEvalComplex Q.1 (τ : ℂ)) ^ (-3 : ℤ))

/-- Weight-six `Γ₀(2)` slash invariance of `F_{-8, 0}`. -/
theorem slash_F8Form {g : GL (Fin 2) ℝ} (hg : g ∈ Γ₀2) :
    F8Form ∣[(6 : ℤ)] g = F8Form := by
  rw [F8Form_eq]; exact slash_cmForm (by norm_num) 0 hg

/-- Weight-six `Γ₀(2)` slash invariance of `F_{-4, 2}`. -/
theorem slash_F4Form {g : GL (Fin 2) ℝ} (hg : g ∈ Γ₀2) :
    F4Form ∣[(6 : ℤ)] g = F4Form := by
  rw [F4Form_eq]; exact slash_cmForm (by norm_num) 2 hg

private def frickeFormInv (Q : TauCeti.BinaryQuadraticForm ℤ) : TauCeti.BinaryQuadraticForm ℤ :=
  ⟨2 * Q.c, -Q.b, Q.a / 2⟩

private lemma frickeFormInv_mem_QcalLevel2 {d : ℤ} {r : ZMod 4} (hd : d < 0) (hr : -r = r)
    {Q : TauCeti.BinaryQuadraticForm ℤ} (hQ : Q ∈ QcalLevel2 d r) :
    frickeFormInv Q ∈ QcalLevel2 d r := by
  obtain ⟨k, hk⟩ := hQ.2.2.1
  have ha_pos : 0 < Q.a := hQ.1
  have hka : Q.a / 2 = k := by omega
  have hdisc : Q.b ^ 2 - 8 * k * Q.c = d := by
    have := hQ.2.1
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim, hk] at this
    linarith
  have hk_pos : 0 < k := by omega
  have hc_pos : 0 < Q.c := by nlinarith [sq_nonneg Q.b]
  refine ⟨by dsimp [frickeFormInv]; omega, ?_, ⟨Q.c, rfl⟩, ?_⟩
  · dsimp [frickeFormInv]
    rw [TauCeti.BinaryQuadraticForm.discrim_def, discrim, hka]
    linarith
  · dsimp [frickeFormInv]
    rw [Int.cast_neg, hQ.2.2.2, hr]

private lemma frickeFormInv_involutive {Q : TauCeti.BinaryQuadraticForm ℤ} (ha : (2 : ℤ) ∣ Q.a) :
    frickeFormInv (frickeFormInv Q) = Q := by
  obtain ⟨k, hk⟩ := ha
  ext <;> dsimp [frickeFormInv] <;> omega

private def frickeFormEquiv {d : ℤ} {r : ZMod 4} (hd : d < 0) (hr : -r = r) :
    QcalLevel2 d r ≃ QcalLevel2 d r where
  toFun Q := ⟨frickeFormInv Q.1, frickeFormInv_mem_QcalLevel2 hd hr Q.2⟩
  invFun Q := ⟨frickeFormInv Q.1, frickeFormInv_mem_QcalLevel2 hd hr Q.2⟩
  left_inv Q := Subtype.ext (frickeFormInv_involutive Q.2.2.2.1)
  right_inv Q := Subtype.ext (frickeFormInv_involutive Q.2.2.2.1)

/-- Weight-six Fricke `W₂` symmetry `(F_{d, r} |_6 W₂) = F_{d, r}` whenever `d < 0` and `-r = r` in
`ZMod 4`. -/
theorem frickeSlash_cmForm {d : ℤ} {r : ZMod 4} (hd : d < 0) (hr : -r = r) :
    frickeSlash 6 (cmForm d r) = cmForm d r := by
  ext τ
  have hτ0 : (τ : ℂ) ≠ 0 := τ.ne_zero
  rw [show (6 : ℤ) = 2 * 3 by decide, frickeSlash_even 3, cmForm, cmForm, mul_left_comm,
    ← tsum_mul_left]
  congr 1
  have hterm : ∀ Q : QcalLevel2 d r,
      ((2 : ℂ) ^ (3 : ℤ) * (2 * (τ : ℂ)) ^ (-(2 * 3 : ℤ))) *
          (quadEvalComplex Q.1 ((TauCeti.frickeGL ℝ 2 • τ : ℍ) : ℂ)) ^ (-3 : ℤ) =
        (quadEvalComplex (frickeFormInv Q.1) (τ : ℂ)) ^ (-3 : ℤ) := fun Q ↦ by
    obtain ⟨k, hk⟩ := Q.2.2.2.1
    have hka : Q.1.a / 2 = k := by omega
    have heval : quadEvalComplex Q.1 ((TauCeti.frickeGL ℝ 2 • τ : ℍ) : ℂ) =
        (2 * (τ : ℂ) ^ 2)⁻¹ * quadEvalComplex (frickeFormInv Q.1) (τ : ℂ) := by
      rw [coe_frickeGL_two_smul, quadEvalComplex, quadEvalComplex]
      dsimp [frickeFormInv]
      rw [hka, hk]
      push_cast
      field_simp [hτ0]
      ring
    have hfac : ((2 : ℂ) ^ (3 : ℤ) * (2 * (τ : ℂ)) ^ (-(2 * 3 : ℤ))) *
        ((2 * (τ : ℂ) ^ 2)⁻¹) ^ (-3 : ℤ) = 1 := by
      rw [show (-(2 * 3 : ℤ)) = (-6 : ℤ) by decide, zpow_neg, zpow_ofNat,
        zpow_neg, zpow_ofNat, zpow_ofNat]
      field_simp [hτ0]
    rw [heval, mul_zpow ((2 * (τ : ℂ) ^ 2)⁻¹), ← mul_assoc, hfac, one_mul]
  simp_rw [hterm]
  exact (frickeFormEquiv hd hr).tsum_eq
    (fun Q : QcalLevel2 d r ↦ (quadEvalComplex Q.1 (τ : ℂ)) ^ (-3 : ℤ))

/-- Weight-six Fricke `W₂` symmetry `F_{-8, 0} |_6 W₂ = F_{-8, 0}`. -/
theorem frickeSlash_F8Form : frickeSlash 6 F8Form = F8Form := by
  rw [F8Form_eq]; exact frickeSlash_cmForm (by norm_num) (by decide)

/-- Weight-six Fricke `W₂` symmetry `F_{-4, 2} |_6 W₂ = F_{-4, 2}`. -/
theorem frickeSlash_F4Form : frickeSlash 6 F4Form = F4Form := by
  rw [F4Form_eq]; exact frickeSlash_cmForm (by norm_num) (by decide)

private lemma eight_rpow_five_halves :
    (8 : ℝ) ^ (5 / 2 : ℝ) / (4 * Real.pi ^ 3) = 32 * Real.sqrt 2 / Real.pi ^ 3 := by
  have h8 : (8 : ℝ) ^ (5 / 2 : ℝ) = 128 * Real.sqrt 2 := by
    rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      show (8 : ℝ) ^ (2 : ℝ) = 64 by norm_num, ← Real.sqrt_eq_rpow,
      show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
    ring
  rw [h8]; ring

private lemma four_rpow_five_halves :
    (4 : ℝ) ^ (5 / 2 : ℝ) / (4 * Real.pi ^ 3) = 8 / Real.pi ^ 3 := by
  have h4 : (4 : ℝ) ^ (5 / 2 : ℝ) = 32 := by
    rw [show (5 / 2 : ℝ) = (2 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      show (4 : ℝ) ^ (2 : ℝ) = 16 by norm_num, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rw [h4]; ring

/-- After subtracting its `Q₈ = [2, 0, 1]` principal part, `F_{-8, 0}` is complex-differentiable at
`α₈ = i / √2`. -/
theorem differentiableAt_F8Form_sub_principalPart :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ F8Form (ofComplex z) -
        ((32 * Real.sqrt 2 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * z ^ 2 + 1) ^ (-3 : ℤ))
      (alpha8 : ℂ) := by
  classical
  let Q8Sub : QcalLevel2 (-8) 0 := ⟨Q8Form, Q8Form_mem_QcalLevel2⟩
  have hdiff : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∑' Q : QcalLevel2 (-8) 0,
        if Q ≠ Q8Sub then (quadEvalComplex Q.1 z) ^ (-3 : ℤ) else 0) (alpha8 : ℂ) := by
    refine differentiableAt_filtered_cmTsum (by norm_num) 0 (· ≠ Q8Sub) alpha8.im_pos
      fun Q hQne h0 ↦ hQne ?_
    let Qp : TauCeti.BinaryQuadraticForm.posDef 8 :=
      ⟨Q.1, mem_posDef_of_mem_QcalLevel2 (by norm_num) Q.2⟩
    have hrQ : alpha8 = TauCeti.BinaryQuadraticForm.root Qp :=
      (TauCeti.BinaryQuadraticForm.eq_root_iff Qp alpha8).mpr h0
    have heq : Qp = Q8PosDef := TauCeti.BinaryQuadraticForm.root_injective
      (hrQ.symm.trans root_Q8Form.symm)
    have heq_val : Q.1 = Q8Form := congrArg Subtype.val heq
    exact Subtype.ext heq_val
  refine (hdiff.const_mul (((32 * Real.sqrt 2 / Real.pi ^ 3 : ℝ) : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds alpha8.im_pos]
    with z hz
  have hsum := summable_cmSummand (d := -8) (by norm_num) 0 hz
  have hsplit := hsum.tsum_eq_add_tsum_ite Q8Sub
  have heval8 : quadEvalComplex Q8Form z = 2 * z ^ 2 + 1 := by
    simp [quadEvalComplex, Q8Form]
  simp only [F8Form_def, cmForm_def, ofComplex_apply_of_im_pos hz,
    show (Int.natAbs (-8) : ℝ) = 8 by norm_num, eight_rpow_five_halves]
  rw [hsplit]
  simp only [Q8Sub, heval8, ite_not]
  ring

theorem continuousAt_F8Form_sub_principalPart :
    ContinuousAt
      (fun z : ℂ ↦ F8Form (ofComplex z) -
        ((32 * Real.sqrt 2 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * z ^ 2 + 1) ^ (-3 : ℤ))
      (alpha8 : ℂ) :=
  differentiableAt_F8Form_sub_principalPart.continuousAt

/-- Local triple-pole asymptotic `(z - α₈)³ F_{-8, 0}(z) → 2 i / π³` as `z → α₈` (`z ≠ α₈`). -/
theorem tendsto_sub_alpha8_cube_mul_F8Form :
    Tendsto (fun z : ℂ ↦ (z - (alpha8 : ℂ)) ^ 3 * F8Form (ofComplex z))
      (𝓝[≠] (alpha8 : ℂ)) (𝓝 (2 * Complex.I / (Real.pi : ℂ) ^ 3)) := by
  set g : ℂ → ℂ := fun z ↦ F8Form (ofComplex z) -
    ((32 * Real.sqrt 2 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * z ^ 2 + 1) ^ (-3 : ℤ)
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr two_pos).ne'
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfac : ∀ z : ℂ, 2 * z ^ 2 + 1 = 2 * (z - (alpha8 : ℂ)) * (z + (alpha8 : ℂ)) := fun z ↦ by
    rw [coe_alpha8]
    field_simp [hs2]
    linear_combination hsq + 2 * Complex.I_sq
  have hrem : Tendsto (fun z : ℂ ↦ (z - (alpha8 : ℂ)) ^ 3 * g z) (𝓝[≠] (alpha8 : ℂ)) (𝓝 0) := by
    have hcont_sub : ContinuousAt (fun z : ℂ ↦ (z - (alpha8 : ℂ)) ^ 3) (alpha8 : ℂ) :=
      ((continuous_id.sub continuous_const).pow 3).continuousAt
    have h0 : Tendsto (fun z : ℂ ↦ (z - (alpha8 : ℂ)) ^ 3 * g z) (𝓝 (alpha8 : ℂ))
        (𝓝 (((alpha8 : ℂ) - (alpha8 : ℂ)) ^ 3 * g (alpha8 : ℂ))) :=
      (hcont_sub.mul continuousAt_F8Form_sub_principalPart).tendsto
    rw [sub_self, zero_pow (by decide), zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hmain : Tendsto
      (fun z : ℂ ↦
        ((32 * Real.sqrt 2 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * (z + (alpha8 : ℂ))) ^ (-3 : ℤ))
      (𝓝[≠] (alpha8 : ℂ)) (𝓝 (2 * Complex.I / (Real.pi : ℂ) ^ 3)) := by
    have h2a8 : 2 * ((alpha8 : ℂ) + (alpha8 : ℂ)) =
        4 * Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [coe_alpha8]; ring
    have hne : 2 * ((alpha8 : ℂ) + (alpha8 : ℂ)) ≠ 0 := by
      rw [h2a8]
      exact div_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) Complex.I_ne_zero) hs2
    have hcont : ContinuousAt
        (fun z : ℂ ↦
          ((32 * Real.sqrt 2 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * (z + (alpha8 : ℂ))) ^ (-3 : ℤ))
        (alpha8 : ℂ) :=
      continuousAt_const.mul
        ((continuousAt_const.mul (continuousAt_id.add continuousAt_const)).zpow₀ (-3) (.inl hne))
    have hcube : (2 * ((alpha8 : ℂ) + (alpha8 : ℂ))) ^ 3 =
        -32 * Complex.I / ((Real.sqrt 2 : ℝ) : ℂ) := by
      rw [h2a8, div_pow, mul_pow, show (4 : ℂ) ^ 3 = 64 by norm_num,
        show Complex.I ^ 3 = Complex.I ^ 2 * Complex.I by ring, Complex.I_sq,
        show (((Real.sqrt 2 : ℝ) : ℂ)) ^ 3 =
          (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 * ((Real.sqrt 2 : ℝ) : ℂ) by ring, hsq]
      field_simp [hs2]
      ring
    have hval : ((32 * Real.sqrt 2 / Real.pi ^ 3 : ℝ) : ℂ) *
        (2 * ((alpha8 : ℂ) + (alpha8 : ℂ))) ^ (-3 : ℤ) =
        2 * Complex.I / (Real.pi : ℂ) ^ 3 := by
      rw [zpow_neg, zpow_ofNat, hcube, inv_div]
      push_cast
      rw [div_eq_mul_inv _ (-32 * Complex.I), mul_inv, Complex.inv_I]
      field_simp [hs2, hpi]
      linear_combination hsq
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_lim : Tendsto
      (fun z : ℂ ↦ (z - (alpha8 : ℂ)) ^ 3 * g z +
        ((32 * Real.sqrt 2 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * (z + (alpha8 : ℂ))) ^ (-3 : ℤ))
      (𝓝[≠] (alpha8 : ℂ)) (𝓝 (2 * Complex.I / (Real.pi : ℂ) ^ 3)) := by
    simpa using hrem.add hmain
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzne : z - (alpha8 : ℂ) ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hz)
  have hcancel : (z - (alpha8 : ℂ)) ^ 3 * (2 * z ^ 2 + 1) ^ (-3 : ℤ) =
      (2 * (z + (alpha8 : ℂ))) ^ (-3 : ℤ) := by
    rw [hfac z, mul_comm 2 (z - (alpha8 : ℂ)), mul_assoc, mul_zpow, zpow_neg, zpow_ofNat,
      ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hzne), one_mul]
  dsimp [g]
  linear_combination ((32 * Real.sqrt 2 / Real.pi ^ 3 : ℝ) : ℂ) * hcancel.symm

/-- After subtracting its `Q₄ = [2, 2, 1]` principal part, `F_{-4, 2}` is complex-differentiable at
`α₄ = (-1 + i) / 2`. -/
theorem differentiableAt_F4Form_sub_principalPart :
    DifferentiableAt ℂ
      (fun z : ℂ ↦ F4Form (ofComplex z) -
        ((8 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * z ^ 2 + 2 * z + 1) ^ (-3 : ℤ))
      (alpha4 : ℂ) := by
  classical
  let Q4Sub : QcalLevel2 (-4) 2 := ⟨Q4Form, Q4Form_mem_QcalLevel2⟩
  have hdiff : DifferentiableAt ℂ
      (fun z : ℂ ↦ ∑' Q : QcalLevel2 (-4) 2,
        if Q ≠ Q4Sub then (quadEvalComplex Q.1 z) ^ (-3 : ℤ) else 0) (alpha4 : ℂ) := by
    refine differentiableAt_filtered_cmTsum (by norm_num) 2 (· ≠ Q4Sub) alpha4.im_pos
      fun Q hQne h0 ↦ hQne ?_
    let Qp : TauCeti.BinaryQuadraticForm.posDef 4 :=
      ⟨Q.1, mem_posDef_of_mem_QcalLevel2 (by norm_num) Q.2⟩
    have hrQ : alpha4 = TauCeti.BinaryQuadraticForm.root Qp :=
      (TauCeti.BinaryQuadraticForm.eq_root_iff Qp alpha4).mpr h0
    have heq : Qp = Q4PosDef := TauCeti.BinaryQuadraticForm.root_injective
      (hrQ.symm.trans root_Q4Form.symm)
    have heq_val : Q.1 = Q4Form := congrArg Subtype.val heq
    exact Subtype.ext heq_val
  refine (hdiff.const_mul (((8 / Real.pi ^ 3 : ℝ) : ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_lt continuous_const Complex.continuous_im |>.mem_nhds alpha4.im_pos]
    with z hz
  have hsum := summable_cmSummand (d := -4) (by norm_num) 2 hz
  have hsplit := hsum.tsum_eq_add_tsum_ite Q4Sub
  have heval4 : quadEvalComplex Q4Form z = 2 * z ^ 2 + 2 * z + 1 := by
    simp [quadEvalComplex, Q4Form]
  simp only [F4Form_def, cmForm_def, ofComplex_apply_of_im_pos hz,
    show (Int.natAbs (-4) : ℝ) = 4 by norm_num, four_rpow_five_halves]
  rw [hsplit]
  simp only [Q4Sub, heval4, ite_not]
  ring

theorem continuousAt_F4Form_sub_principalPart :
    ContinuousAt
      (fun z : ℂ ↦ F4Form (ofComplex z) -
        ((8 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * z ^ 2 + 2 * z + 1) ^ (-3 : ℤ))
      (alpha4 : ℂ) :=
  differentiableAt_F4Form_sub_principalPart.continuousAt

/-- Local triple-pole asymptotic `(z - α₄)³ F_{-4, 2}(z) → i / π³` as `z → α₄` (`z ≠ α₄`). -/
theorem tendsto_sub_alpha4_cube_mul_F4Form :
    Tendsto (fun z : ℂ ↦ (z - (alpha4 : ℂ)) ^ 3 * F4Form (ofComplex z))
      (𝓝[≠] (alpha4 : ℂ)) (𝓝 (Complex.I / (Real.pi : ℂ) ^ 3)) := by
  set g : ℂ → ℂ := fun z ↦ F4Form (ofComplex z) -
    ((8 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * z ^ 2 + 2 * z + 1) ^ (-3 : ℤ)
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hfac : ∀ z : ℂ,
      2 * z ^ 2 + 2 * z + 1 = (z - (alpha4 : ℂ)) * (2 * z + 1 + Complex.I) := fun z ↦ by
    rw [coe_alpha4]
    linear_combination (1 / 2 : ℂ) * Complex.I_sq
  have hrem : Tendsto (fun z : ℂ ↦ (z - (alpha4 : ℂ)) ^ 3 * g z) (𝓝[≠] (alpha4 : ℂ)) (𝓝 0) := by
    have hcont_sub : ContinuousAt (fun z : ℂ ↦ (z - (alpha4 : ℂ)) ^ 3) (alpha4 : ℂ) :=
      ((continuous_id.sub continuous_const).pow 3).continuousAt
    have h0 : Tendsto (fun z : ℂ ↦ (z - (alpha4 : ℂ)) ^ 3 * g z) (𝓝 (alpha4 : ℂ))
        (𝓝 (((alpha4 : ℂ) - (alpha4 : ℂ)) ^ 3 * g (alpha4 : ℂ))) :=
      (hcont_sub.mul continuousAt_F4Form_sub_principalPart).tendsto
    rw [sub_self, zero_pow (by decide), zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hmain : Tendsto
      (fun z : ℂ ↦ ((8 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * z + 1 + Complex.I) ^ (-3 : ℤ))
      (𝓝[≠] (alpha4 : ℂ)) (𝓝 (Complex.I / (Real.pi : ℂ) ^ 3)) := by
    have hval_lin : 2 * (alpha4 : ℂ) + 1 + Complex.I = 2 * Complex.I := by
      rw [coe_alpha4]; ring
    have hne : 2 * (alpha4 : ℂ) + 1 + Complex.I ≠ 0 := by
      rw [hval_lin]; exact mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero
    have hcont : ContinuousAt
        (fun z : ℂ ↦ ((8 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * z + 1 + Complex.I) ^ (-3 : ℤ))
        (alpha4 : ℂ) :=
      continuousAt_const.mul
        ((((continuousAt_const.mul continuousAt_id).add continuousAt_const).add
          continuousAt_const).zpow₀ (-3) (.inl hne))
    have hcube : (2 * Complex.I) ^ 3 = -8 * Complex.I := by
      linear_combination 8 * Complex.I * Complex.I_sq
    have hval : ((8 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * (alpha4 : ℂ) + 1 + Complex.I) ^ (-3 : ℤ) =
        Complex.I / (Real.pi : ℂ) ^ 3 := by
      rw [hval_lin, zpow_neg, zpow_ofNat, hcube, mul_inv, Complex.inv_I]
      push_cast
      field_simp [hpi]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hsum_lim : Tendsto
      (fun z : ℂ ↦ (z - (alpha4 : ℂ)) ^ 3 * g z +
        ((8 / Real.pi ^ 3 : ℝ) : ℂ) * (2 * z + 1 + Complex.I) ^ (-3 : ℤ))
      (𝓝[≠] (alpha4 : ℂ)) (𝓝 (Complex.I / (Real.pi : ℂ) ^ 3)) := by
    simpa using hrem.add hmain
  refine hsum_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzne : z - (alpha4 : ℂ) ≠ 0 := sub_ne_zero.mpr (Set.mem_compl_singleton_iff.mp hz)
  have hcancel : (z - (alpha4 : ℂ)) ^ 3 * (2 * z ^ 2 + 2 * z + 1) ^ (-3 : ℤ) =
      (2 * z + 1 + Complex.I) ^ (-3 : ℤ) := by
    rw [hfac z, mul_zpow, zpow_neg, zpow_ofNat, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 3 hzne), one_mul]
  dsimp [g]
  linear_combination ((8 / Real.pi ^ 3 : ℝ) : ℂ) * hcancel.symm

/-- Vanishing `(z - α₄)⁴ F_{-4, 2}(z) → 0` as `z → α₄`. -/
theorem tendsto_sub_alpha4_pow_four_mul_F4Form :
    Tendsto (fun z : ℂ ↦ (z - (alpha4 : ℂ)) ^ 4 * F4Form (ofComplex z))
      (𝓝 (alpha4 : ℂ)) (𝓝 0) := by
  have hlin : Tendsto (fun z : ℂ ↦ z - (alpha4 : ℂ)) (𝓝[≠] (alpha4 : ℂ)) (𝓝 0) := by
    have h0 : Tendsto (fun z : ℂ ↦ z - (alpha4 : ℂ)) (𝓝 (alpha4 : ℂ))
        (𝓝 ((alpha4 : ℂ) - (alpha4 : ℂ))) :=
      (continuous_id.sub continuous_const).continuousAt.tendsto
    rw [sub_self] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun z : ℂ ↦ (z - (alpha4 : ℂ)) ^ 4 * F4Form (ofComplex z))
      (𝓝[≠] (alpha4 : ℂ)) (𝓝 0) := by
    simpa [pow_succ', mul_assoc] using hlin.mul tendsto_sub_alpha4_cube_mul_F4Form
  rw [Filter.tendsto_iff_forall_eventually_mem]
  intro s hs
  have h0s : (0 : ℂ) ∈ s := mem_of_mem_nhds hs
  filter_upwards [eventually_nhdsWithin_iff.mp (hlim.eventually hs)] with z hz
  by_cases hza : z = (alpha4 : ℂ)
  · subst hza; simpa using h0s
  · exact hz hza

end

end Papers.arxiv_2607_19427
