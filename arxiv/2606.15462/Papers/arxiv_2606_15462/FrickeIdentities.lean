module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "A full $p^{4r}$
   supercongruence tower for a level-three symmetric-cube hypergeometric sequence",
   arXiv:2606.15462, https://arxiv.org/abs/2606.15462. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.BolIdentity
public import PaperLib.NumberTheory.ModularForms.EtaQuotient
public import PaperLib.NumberTheory.ModularForms.EtaQuotientCusp
public import Papers.arxiv_2606_15462.Defs
public import TauCeti.NumberTheory.ModularForms.Cusps.Basic
public import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

import PaperLib.NumberTheory.ModularForms.EtaPartition

/-!
# Fricke Involution Identities on Level-Three Modular Forms

This module establishes the algebraic properties of the determinant-normalized slash action,
modularity on `Γ₀(3)` for `t(τ)`, `Θ(τ)`, `D t(τ)`, and `C(τ)`, and the action of the Fricke
involution `W₃` on `t(τ)`, `Θ(τ)`, `D t(τ) / t(τ)`, `C(τ)`, `t(τ) C(τ)`, and `C(τ) / t(τ)^j`.

## Main results

* `Papers.«arxiv-2606.15462».frickeW3_frickeW3`: involution identity `W₃ (W₃ f) = (-1)^k f`.
* `Papers.«arxiv-2606.15462».hauptmodulT_fricke`: `t |_0 W₃ = 3^{-6} / t`.
* `Papers.«arxiv-2606.15462».weightThreeTheta_fricke`: `Θ |_3 W₃ = 27 i t Θ`.
* `Papers.«arxiv-2606.15462».logDeriv_hauptmodulT_fricke`: `(D t / t) |_2 W₃ = - D t / t`.
* `Papers.«arxiv-2606.15462».formC_fricke`: `C |_5 W₃ = -27 i t C`.
* `Papers.«arxiv-2606.15462».t_mul_formC_fricke`: `(t C) |_5 W₃ = -(i / 27) C`.
* `Papers.«arxiv-2606.15462».formCDivTPow_fricke`: `(C / t^j) |_5 W₃ = -27 i · 3^{6j} C t^{j+1}`.

## Source correspondence

* Section 4, Proposition 4.1 (`prop:fricke-C`)
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane
open scoped Manifold MatrixGroups ModularForm

namespace Papers.arxiv_2606_15462

/-! ### 1. Determinant-Normalized Slash Algebra -/

/-- The Fricke matrix `w₃` has positive determinant. -/
theorem frickeMatrix3_det_pos : 0 < frickeMatrix3.val.det := by
  rw [frickeMatrix3_def]
  exact TauCeti.val_det_frickeGL_pos

private theorem ofReal_mul_cpow_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (((a * b : ℝ) : ℂ)) ^ z = (a : ℂ) ^ z * (b : ℂ) ^ z := by
  have hab : 0 < a * b := mul_pos ha hb
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hab.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hb.ne'),
    ← Complex.exp_add, ← Complex.ofReal_log hab.le, ← Complex.ofReal_log ha.le,
    ← Complex.ofReal_log hb.le, Real.log_mul ha.ne' hb.ne', Complex.ofReal_add]
  ring_nf

private theorem denom_mul_apply_of_det_pos (g₁ g₂ : GL (Fin 2) ℝ)
    (hg₂ : 0 < g₂.val.det) (τ : ℍ) :
    UpperHalfPlane.denom (g₁ * g₂) τ =
      UpperHalfPlane.denom g₁ ((g₂ • τ : ℍ) : ℂ) * UpperHalfPlane.denom g₂ τ := by
  rw [UpperHalfPlane.coe_smul_of_det_pos hg₂]
  simp only [UpperHalfPlane.denom, UpperHalfPlane.num, Units.val_mul, Matrix.mul_apply,
    Fin.sum_univ_two]
  push_cast
  have hden2 : (g₂ 1 0 : ℂ) * (τ : ℂ) + (g₂ 1 1 : ℂ) ≠ 0 :=
    UpperHalfPlane.denom_ne_zero g₂ τ
  field_simp [hden2]
  ring

/-- Comparison of `detSlash` with Mathlib's `ModularForm.slash` for positive-determinant matrices.
-/
theorem detSlash_eq_slash_of_det_pos {k : ℤ} {g : GL (Fin 2) ℝ}
    (hg : 0 < (g.det : ℝ)) (f : ℍ → ℂ) (τ : ℍ) :
    detSlash k g f τ =
      ((g.det : ℝ) : ℂ) ^ ((k : ℂ) / 2 - ((k - 1 : ℤ) : ℂ)) * (f ∣[k] g) τ := by
  have hdet : ((g.det : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  rw [detSlash_def, ModularForm.slash_apply, UpperHalfPlane.σ_eq_refl_of_det_pos hg,
    ContinuousAlgEquiv.refl_apply, abs_of_pos hg, ← Complex.cpow_intCast _ (k - 1)]
  calc
    ((g.det : ℝ) : ℂ) ^ ((k : ℂ) / 2) * UpperHalfPlane.denom g τ ^ (-k) * f (g • τ)
        = (((g.det : ℝ) : ℂ) ^ ((k : ℂ) / 2 - ((k - 1 : ℤ) : ℂ)) *
            ((g.det : ℝ) : ℂ) ^ ((k - 1 : ℤ) : ℂ)) *
            (UpperHalfPlane.denom g τ ^ (-k) * f (g • τ)) := by
          rw [← Complex.cpow_add _ _ hdet, sub_add_cancel, mul_assoc]
    _ = ((g.det : ℝ) : ℂ) ^ ((k : ℂ) / 2 - ((k - 1 : ℤ) : ℂ)) *
          (f (g • τ) * ((g.det : ℝ) : ℂ) ^ ((k - 1 : ℤ) : ℂ) *
            UpperHalfPlane.denom g τ ^ (-k)) := by
          ring

/-- On `SL(2, ℤ)`, `detSlash` coincides with the standard slash action. -/
theorem detSlash_mapGL (k : ℤ) (γ : SL(2, ℤ)) (f : ℍ → ℂ) :
    detSlash k (Matrix.SpecialLinearGroup.mapGL ℝ γ) f = f ∣[k] γ := by
  ext τ
  have hpos : 0 < ((Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)).det : ℝ) := by
    change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ)
    simp [Matrix.SpecialLinearGroup.mapGL]
  rw [detSlash_def, ModularForm.SL_slash, ModularForm.slash_apply,
    UpperHalfPlane.σ_eq_refl_of_det_pos hpos, ContinuousAlgEquiv.refl_apply]
  simp [Matrix.SpecialLinearGroup.mapGL]
  ring

/-- Right-action composition law for `detSlash` on positive-determinant matrices. -/
theorem detSlash_mul_of_det_pos {k : ℤ} {g₁ g₂ : GL (Fin 2) ℝ}
    (hg₁ : 0 < (g₁.det : ℝ)) (hg₂ : 0 < (g₂.det : ℝ)) (f : ℍ → ℂ) :
    detSlash k (g₁ * g₂) f = detSlash k g₂ (detSlash k g₁ f) := by
  ext τ
  simp only [detSlash_def, map_mul, Units.val_mul, ofReal_mul_cpow_of_pos hg₁ hg₂,
    denom_mul_apply_of_det_pos g₁ g₂ hg₂, mul_zpow, mul_smul]
  ring

/-- Multiplicativity of `detSlash` across weights. -/
theorem detSlash_mul_apply {k₁ k₂ : ℤ} {g : GL (Fin 2) ℝ}
    (hg : 0 < (g.det : ℝ)) (f₁ f₂ : ℍ → ℂ) (τ : ℍ) :
    detSlash (k₁ + k₂) g (fun z ↦ f₁ z * f₂ z) τ =
      detSlash k₁ g f₁ τ * detSlash k₂ g f₂ τ := by
  have hdetC : ((g.det : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  rw [detSlash_def, detSlash_def, detSlash_def, Int.cast_add, add_div,
    Complex.cpow_add _ _ hdetC, neg_add, zpow_add₀ (UpperHalfPlane.denom_ne_zero g τ)]
  ring

/-- Quotient law for `detSlash` across weights. -/
theorem detSlash_div_apply {k₁ k₂ : ℤ} {g : GL (Fin 2) ℝ}
    (hg : 0 < (g.det : ℝ)) (f₁ f₂ : ℍ → ℂ) (τ : ℍ) :
    detSlash (k₁ - k₂) g (fun z ↦ f₁ z / f₂ z) τ =
      detSlash k₁ g f₁ τ / detSlash k₂ g f₂ τ := by
  have hdetC : ((g.det : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg.ne'
  have hden : UpperHalfPlane.denom g τ ≠ 0 := UpperHalfPlane.denom_ne_zero g τ
  rw [detSlash_def, detSlash_def, detSlash_def, Int.cast_sub, sub_div,
    Complex.cpow_sub _ _ hdetC, neg_sub, zpow_sub₀ hden,
    zpow_neg (UpperHalfPlane.denom g τ) k₁, zpow_neg (UpperHalfPlane.denom g τ) k₂]
  field_simp [hdetC, hden]

/-- Natural-power law for `detSlash`. -/
theorem detSlash_pow_apply {k : ℤ} {g : GL (Fin 2) ℝ}
    (hg : 0 < (g.det : ℝ)) (j : ℕ) (f : ℍ → ℂ) (τ : ℍ) :
    detSlash ((j : ℤ) * k) g (fun z ↦ f z ^ j) τ = (detSlash k g f τ) ^ j := by
  induction j with
  | zero => simp [detSlash_def]
  | succ j ih =>
    have h1 : (((j + 1 : ℕ) : ℤ) * k) = (j : ℤ) * k + k := by push_cast; ring
    have hpow : (fun z ↦ f z ^ (j + 1)) = fun z ↦ f z ^ j * f z := by ext z; rw [pow_succ]
    rw [h1, hpow, detSlash_mul_apply hg (fun z ↦ f z ^ j) f τ, ih, pow_succ]

/-- Scalar multiplication law for `detSlash`. -/
theorem detSlash_smul_apply {k : ℤ} {g : GL (Fin 2) ℝ} (c : ℂ) (f : ℍ → ℂ) (τ : ℍ) :
    detSlash k g (c • f) τ = c * detSlash k g f τ := by
  simp only [detSlash_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity of `detSlash`. -/
theorem detSlash_add_apply {k : ℤ} {g : GL (Fin 2) ℝ} (f₁ f₂ : ℍ → ℂ) (τ : ℍ) :
    detSlash k g (f₁ + f₂) τ = detSlash k g f₁ τ + detSlash k g f₂ τ := by
  simp only [detSlash_def, Pi.add_apply]; ring

/-- Subtraction law for `detSlash`. -/
theorem detSlash_sub_apply {k : ℤ} {g : GL (Fin 2) ℝ} (f₁ f₂ : ℍ → ℂ) (τ : ℍ) :
    detSlash k g (f₁ - f₂) τ = detSlash k g f₁ τ - detSlash k g f₂ τ := by
  simp only [detSlash_def, Pi.sub_apply]; ring

/-- Double application of the Fricke involution `W₃` in weight `k` multiplies by `(-1)^k`. -/
theorem frickeW3_frickeW3 (k : ℤ) (f : ℍ → ℂ) (τ : ℍ) :
    frickeW3 k (frickeW3 k f) τ = (-1 : ℂ) ^ k * f τ := by
  have hpos : 0 < (frickeMatrix3.det : ℝ) := frickeMatrix3_det_pos
  rw [frickeW3_def, frickeW3_def, ← detSlash_mul_of_det_pos hpos hpos, ← sq,
    frickeMatrix3_def, TauCeti.frickeGL_sq]
  let s := Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (-(3 : ℝ)) (by norm_num))
  have hs_coe : (s : Matrix (Fin 2) (Fin 2) ℝ) = !![(-3 : ℝ), 0; 0, (-3 : ℝ)] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [s]
  have hs_det : (s.det : ℝ) = 9 := by
    change s.val.det = 9; rw [hs_coe, Matrix.det_fin_two_of]; norm_num
  have hs_smul : s • τ = τ := by
    ext
    have hdet9 : 0 < s.val.det := by change 0 < (s.det : ℝ); rw [hs_det]; norm_num
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet9]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, hs_coe]
  have hs_denom : UpperHalfPlane.denom s τ = -3 := by simp [UpperHalfPlane.denom, hs_coe]
  change detSlash k s f τ = (-1 : ℂ) ^ k * f τ
  rw [detSlash_def, hs_det, hs_smul, hs_denom]
  have h9 : ((9 : ℝ) : ℂ) ^ ((k : ℂ) / 2) = (3 : ℂ) ^ k := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num), ← Complex.ofReal_log (by norm_num),
      show (9 : ℝ) = 3 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat, Complex.ofReal_mul,
      Complex.ofReal_ofNat, ← Complex.cpow_intCast,
      Complex.cpow_def_of_ne_zero (by norm_num),
      show Complex.log (3 : ℂ) = (Real.log 3 : ℂ) from
        (Complex.ofReal_log (by norm_num)).symm]
    congr 1; ring
  rw [h9, show (-3 : ℂ) = (-1 : ℂ) * (3 : ℂ) by ring, mul_zpow, zpow_neg, zpow_neg,
    ← inv_zpow, inv_neg, inv_one]
  calc
    (3 : ℂ) ^ k * ((-1 : ℂ) ^ k * ((3 : ℂ) ^ k)⁻¹) * f τ
        = (-1 : ℂ) ^ k * ((3 : ℂ) ^ k * ((3 : ℂ) ^ k)⁻¹) * f τ := by ring
    _ = (-1 : ℂ) ^ k * f τ := by rw [mul_inv_cancel₀ (zpow_ne_zero k (by norm_num)), mul_one]

/-! ### 2. `Γ₀(3)` Modularity of `t`, `Θ`, `D t`, and `C` -/

private theorem sum_divisors_three (g : ℕ → ℤ) :
    ∑ d ∈ (3 : ℕ).divisors, g d = g 1 + g 3 := by
  rw [show (3 : ℕ).divisors = {1, 3} from by decide, Finset.sum_pair (by decide)]

private theorem isNewmanEtaQuotient_expT : ModularForm.IsNewmanEtaQuotient expT 3 0 where
  level_ne_zero := by decide
  sum_eq := by simp [sum_divisors_three, expT_def]
  dvd_sum_mul := by simp [sum_divisors_three, expT_def]
  dvd_sum_div := by simp [sum_divisors_three, expT_def]

private theorem isNewmanEtaQuotient_expTheta : ModularForm.IsNewmanEtaQuotient expTheta 3 3 where
  level_ne_zero := by decide
  sum_eq := by simp [sum_divisors_three, expTheta_def]
  dvd_sum_mul := by simp [sum_divisors_three, expTheta_def]
  dvd_sum_div := by simp [sum_divisors_three, expTheta_def]

private theorem hauptmodulT_eq_etaQuotient :
    hauptmodulT = ModularForm.etaQuotient expT 3 := by
  ext τ
  rw [hauptmodulT_eq, ModularForm.etaQuotient_def,
    show (3 : ℕ).divisors = {1, 3} from by decide, Finset.prod_pair (by decide)]
  simp [expT_def, div_eq_mul_inv, mul_comm, zpow_neg]

private theorem weightThreeTheta_eq_etaQuotient :
    weightThreeTheta = ModularForm.etaQuotient expTheta 3 := by
  ext τ
  rw [weightThreeTheta_eq, ModularForm.etaQuotient_def,
    show (3 : ℕ).divisors = {1, 3} from by decide, Finset.prod_pair (by decide)]
  simp [expTheta_def, div_eq_mul_inv, zpow_neg]

/-- `Γ₀(3)`-invariance of `t(τ)` in weight `0`. -/
theorem hauptmodulT_slash_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 3) :
    detSlash 0 (Matrix.SpecialLinearGroup.mapGL ℝ γ) hauptmodulT = hauptmodulT := by
  rw [detSlash_mapGL, hauptmodulT_eq_etaQuotient]
  have hsq : IsSquare (ModularForm.etaQuotientDisc expT 3 0) := by
    refine ⟨1, ?_⟩
    rw [ModularForm.etaQuotientDisc_def, show (3 : ℕ).divisors = {1, 3} from by decide,
      Finset.prod_pair (by decide)]
    simp [expT_def]
  exact ModularForm.etaQuotient_slash_Gamma0_of_isSquare isNewmanEtaQuotient_expT hsq hγ

/-- `Γ₀(3)`-equivariance of `Θ(τ)` in weight `3` with character `χ₃`. -/
theorem weightThreeTheta_slash_gamma0 {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 3) :
    detSlash 3 (Matrix.SpecialLinearGroup.mapGL ℝ γ) weightThreeTheta =
      (chi3 (γ 1 1 : ZMod 3)) • weightThreeTheta := by
  rw [detSlash_mapGL, weightThreeTheta_eq_etaQuotient]
  have hD : ModularForm.etaQuotientDisc expTheta 3 3 = -3 := by
    rw [ModularForm.etaQuotientDisc_def, show (3 : ℕ).divisors = {1, 3} from by decide,
      Finset.prod_pair (by decide)]
    simp [expTheta_def]
  have hmod : ModularForm.etaQuotientDisc expTheta 3 3 ≡ 0 [ZMOD 4] ∨
      ModularForm.etaQuotientDisc expTheta 3 3 ≡ 1 [ZMOD 4] :=
    Or.inr (by rw [hD]; decide)
  have hdvd : ModularForm.etaQuotientDisc expTheta 3 3 ∣ (3 : ℤ) := by rw [hD]; decide
  rw [ModularForm.etaQuotient_slash_Gamma0_kronecker isNewmanEtaQuotient_expTheta hmod hdvd hγ,
    hD, TauCeti.kroneckerSym_eq_jacobiSym_natAbs (by decide : (-3 : ℤ) ≡ 1 [ZMOD 4]),
    show (-3 : ℤ).natAbs = 3 from rfl, ← chi3Int_eq_jacobiSym, ← chi3_intCast]

/-- `Γ₀(3)`-invariance of `D t(τ)` in weight `2`. -/
theorem normalizedDeriv_hauptmodulT_slash_gamma0 {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma0 3) :
    detSlash 2 (Matrix.SpecialLinearGroup.mapGL ℝ γ)
        (Derivative.normalizedDerivOfComplex hauptmodulT) =
      Derivative.normalizedDerivOfComplex hauptmodulT := by
  have hbol := Derivative.bol_identity_SL_slash hauptmodulT_mdifferentiable 0 γ
  simp only [Nat.cast_zero, neg_zero, zero_add, Function.iterate_one] at hbol
  have h0 : hauptmodulT ∣[(0 : ℤ)] γ = hauptmodulT := by
    simpa [detSlash_mapGL] using hauptmodulT_slash_gamma0 hγ
  rw [detSlash_mapGL, ← hbol, h0]

/-- `Γ₀(3)`-equivariance of `C(τ)` in weight `5` with character `χ₃`. -/
theorem formC_slash_gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma0 3) :
    detSlash 5 (Matrix.SpecialLinearGroup.mapGL ℝ γ) formC =
      (chi3 (γ 1 1 : ZMod 3)) • formC := by
  ext τ
  have hpos : 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) := by
    simp [Matrix.SpecialLinearGroup.mapGL]
  have hform : formC = fun z ↦ weightThreeTheta z *
      (Derivative.normalizedDerivOfComplex hauptmodulT z / hauptmodulT z) := funext formC_def
  rw [hform, show (5 : ℤ) = 3 + 2 by ring, detSlash_mul_apply hpos,
    show (2 : ℤ) = 2 - 0 by ring, detSlash_div_apply hpos,
    congrFun (weightThreeTheta_slash_gamma0 hγ) τ,
    congrFun (normalizedDeriv_hauptmodulT_slash_gamma0 hγ) τ,
    congrFun (hauptmodulT_slash_gamma0 hγ) τ]
  simp [Pi.smul_apply, smul_eq_mul, mul_assoc]

/-! ### 3. Fricke Action on `t`, `Θ`, `D t / t`, `C`, `t C`, and `C / t^j` -/

/-- Fricke identity for the level-three Hauptmodul: `t |_0 W₃ = 3^{-6} / t`. -/
theorem hauptmodulT_fricke (τ : ℍ) :
    frickeW3 0 hauptmodulT τ = (3 : ℂ) ^ (-6 : ℤ) / hauptmodulT τ := by
  have hpos : 0 < (frickeMatrix3.det : ℝ) := frickeMatrix3_det_pos
  rw [frickeW3_def, detSlash_eq_slash_of_det_pos hpos, frickeMatrix3_def,
    TauCeti.val_det_frickeGL]
  push_cast
  have hpow : (3 : ℂ) ^ ((0 : ℂ) / 2 - -1) = 3 := by norm_num
  rw [hpow, hauptmodulT_eq_etaQuotient,
    ModularForm.etaQuotient_slash_frickeGL (k := 0) (by simp [sum_divisors_three, expT_def])]
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  have hprod1 : (∏ d ∈ (3 : ℕ).divisors, ((Real.sqrt (3 / d : ℕ) : ℂ)) ^ expT d) =
      (3 : ℂ) ^ (-6 : ℤ) := by
    rw [hdiv, Finset.prod_pair (by decide)]
    simp only [expT_def, ↓reduceIte, Nat.div_one, Nat.div_self (by decide : 0 < 3),
      Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_zpow, mul_one]
    norm_num
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [show (12 : ℕ) = 2 * 6 by decide, pow_mul, hsq3]
    norm_num
  have hprod2 : ModularForm.etaQuotient (fun d ↦ expT (3 / d)) 3 τ =
      (ModularForm.etaQuotient expT 3 τ)⁻¹ := by
    rw [ModularForm.etaQuotient_def, ModularForm.etaQuotient_def, hdiv,
      Finset.prod_pair (by decide), Finset.prod_pair (by decide)]
    simp only [expT_def, Nat.div_one, Nat.div_self (by decide : 0 < 3),
      show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [mul_inv, ← zpow_neg, ← zpow_neg]
    simp only [neg_neg]
  rw [hprod1, hprod2]; simp [div_eq_mul_inv]; ring

/-- Fricke identity for the weight-three eta quotient: `Θ |_3 W₃ = 27 i t Θ`. -/
theorem weightThreeTheta_fricke (τ : ℍ) :
    frickeW3 3 weightThreeTheta τ = 27 * Complex.I * hauptmodulT τ * weightThreeTheta τ := by
  have hpos : 0 < (frickeMatrix3.det : ℝ) := frickeMatrix3_det_pos
  rw [frickeW3_def, detSlash_eq_slash_of_det_pos hpos, frickeMatrix3_def,
    TauCeti.val_det_frickeGL]
  push_cast
  have hpow : (3 : ℂ) ^ ((3 : ℂ) / 2 - 2) = (Real.sqrt 3 : ℂ)⁻¹ := by
    rw [Complex.cpow_def_of_ne_zero (by norm_num),
      show Complex.log (3 : ℂ) = (Real.log 3 : ℂ) from
        (Complex.ofReal_log (by norm_num)).symm,
      ← zpow_neg_one, ← Complex.cpow_intCast,
      Complex.cpow_def_of_ne_zero
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))),
      ← Complex.ofReal_log (Real.sqrt_nonneg 3), Real.log_sqrt (by norm_num),
      Complex.ofReal_div, Complex.ofReal_ofNat]
    congr 1; push_cast; ring
  rw [hpow, weightThreeTheta_eq_etaQuotient,
    ModularForm.etaQuotient_slash_frickeGL (k := 3) (by simp [sum_divisors_three, expTheta_def])]
  have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
  have hprod1 : (∏ d ∈ (3 : ℕ).divisors, ((Real.sqrt (3 / d : ℕ) : ℂ)) ^ expTheta d) =
      81 * (Real.sqrt 3 : ℂ) := by
    rw [hdiv, Finset.prod_pair (by decide)]
    simp only [expTheta_def, ↓reduceIte, Nat.div_one, Nat.div_self (by decide : 0 < 3),
      Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_zpow, mul_one]
    norm_num
    have hsq3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
      rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
    rw [show (9 : ℕ) = 2 * 4 + 1 by decide, pow_add, pow_mul, hsq3]
    norm_num
  have hprod2 : ModularForm.etaQuotient (fun d ↦ expTheta (3 / d)) 3 τ =
      hauptmodulT τ * ModularForm.etaQuotient expTheta 3 τ := by
    rw [hauptmodulT_eq_etaQuotient, ModularForm.etaQuotient_def,
      ModularForm.etaQuotient_def, ModularForm.etaQuotient_def,
      hdiv, Finset.prod_pair (by decide), Finset.prod_pair (by decide),
      Finset.prod_pair (by decide)]
    simp only [expT_def, expTheta_def, Nat.div_one, Nat.div_self (by decide : 0 < 3),
      show (3 : ℕ) ≠ 1 by decide, ↓reduceIte]
    have hη1 : ModularForm.eta ((1 : ℕ) * (τ : ℂ)) ≠ 0 :=
      ModularForm.eta_ne_zero (by simp [τ.im_pos])
    have hη3 : ModularForm.eta ((3 : ℕ) * (τ : ℂ)) ≠ 0 :=
      ModularForm.eta_ne_zero (by simp [τ.im_pos])
    conv_rhs =>
      rw [mul_mul_mul_comm, ← zpow_add₀ hη1, ← zpow_add₀ hη3]
    norm_num
  rw [hprod1, hprod2]
  have hs3 : (Real.sqrt 3 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hi3 : (-Complex.I) ^ (3 : ℤ) = Complex.I := by
    rw [show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast]
    calc (-Complex.I) ^ 3 = -(Complex.I ^ 2 * Complex.I) := by ring
      _ = Complex.I := by rw [Complex.I_sq]; ring
  rw [hi3]
  calc
    (Real.sqrt 3 : ℂ)⁻¹ * (Complex.I * 3⁻¹ * (81 * (Real.sqrt 3 : ℂ)) *
        (hauptmodulT τ * ModularForm.etaQuotient expTheta 3 τ))
        = ((Real.sqrt 3 : ℂ)⁻¹ * (Real.sqrt 3 : ℂ)) *
            (27 * Complex.I * hauptmodulT τ * ModularForm.etaQuotient expTheta 3 τ) := by ring
    _ = 27 * Complex.I * hauptmodulT τ * ModularForm.etaQuotient expTheta 3 τ := by
          rw [inv_mul_cancel₀ hs3, one_mul]

private theorem normalizedDeriv_div_const {c : ℂ} {F : ℍ → ℂ}
    (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) (hne : ∀ z : ℍ, F z ≠ 0) (z : ℍ) :
    Derivative.normalizedDerivOfComplex (fun w ↦ c / F w) z =
      -(c / F z ^ 2) * Derivative.normalizedDerivOfComplex F z := by
  have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun w ↦ c / F w) := mdifferentiable_const.div hF hne
  have hprod : (fun w ↦ c / F w) * F = fun _ ↦ c := by ext w; exact div_mul_cancel₀ c (hne w)
  have hderiv := congrFun (Derivative.normalizedDerivOfComplex_mul _ F hG hF) z
  rw [hprod, Derivative.normalizedDerivOfComplex_const, Pi.zero_apply, Pi.add_apply,
    Pi.mul_apply, Pi.mul_apply] at hderiv
  have hsolve : Derivative.normalizedDerivOfComplex (fun w ↦ c / F w) z * F z =
      -((c / F z) * Derivative.normalizedDerivOfComplex F z) :=
    eq_neg_of_add_eq_zero_left hderiv.symm
  calc
    Derivative.normalizedDerivOfComplex (fun w ↦ c / F w) z
        = (Derivative.normalizedDerivOfComplex (fun w ↦ c / F w) z * F z) / F z := by
          rw [mul_div_cancel_right₀ _ (hne z)]
    _ = (-((c / F z) * Derivative.normalizedDerivOfComplex F z)) / F z := by rw [hsolve]
    _ = -(c / F z ^ 2) * Derivative.normalizedDerivOfComplex F z := by ring

private theorem normalizedDeriv_hauptmodulT_fricke (τ : ℍ) :
    frickeW3 2 (Derivative.normalizedDerivOfComplex hauptmodulT) τ =
      -((3 : ℂ) ^ (-6 : ℤ) / hauptmodulT τ ^ 2) *
        Derivative.normalizedDerivOfComplex hauptmodulT τ := by
  have hpos : 0 < (frickeMatrix3.det : ℝ) := frickeMatrix3_det_pos
  have hbol := Derivative.bol_identity_slash_apply hauptmodulT_mdifferentiable 0
    (g := frickeMatrix3) hpos τ
  norm_num at hbol
  have h2 : frickeW3 2 (Derivative.normalizedDerivOfComplex hauptmodulT) τ =
      (Derivative.normalizedDerivOfComplex hauptmodulT ∣[(2 : ℤ)] frickeMatrix3) τ := by
    rw [frickeW3_def, detSlash_eq_slash_of_det_pos hpos, frickeMatrix3_def,
      TauCeti.val_det_frickeGL]
    push_cast
    have hpow : (3 : ℂ) ^ ((2 : ℂ) / 2 - 1) = 1 := by norm_num
    rw [hpow, one_mul]
  have h0 : (hauptmodulT ∣[(0 : ℤ)] frickeMatrix3) =
      fun z ↦ (3 : ℂ)⁻¹ * frickeW3 0 hauptmodulT z := by
    ext z
    rw [frickeW3_def, detSlash_eq_slash_of_det_pos hpos, frickeMatrix3_def,
      TauCeti.val_det_frickeGL]
    push_cast
    have hpow : (3 : ℂ) ^ ((0 : ℂ) / 2 - -1) = 3 := by norm_num
    rw [hpow]; ring
  rw [h2]
  have hdet3 : ((frickeMatrix3.val.det : ℝ) : ℂ) = 3 := by
    change ((frickeMatrix3.det : ℝ) : ℂ) = 3
    rw [frickeMatrix3_def, TauCeti.val_det_frickeGL]
    norm_num
  have hmul : (Derivative.normalizedDerivOfComplex hauptmodulT ∣[(2 : ℤ)] frickeMatrix3) τ =
      (3 : ℂ) * Derivative.normalizedDerivOfComplex (hauptmodulT ∣[(0 : ℤ)] frickeMatrix3) τ := by
    rw [hbol, hdet3]; ring
  rw [hmul, h0]
  have hfun : (fun z ↦ (3 : ℂ)⁻¹ * frickeW3 0 hauptmodulT z) =
      fun z ↦ ((3 : ℂ)⁻¹ * (3 : ℂ) ^ (-6 : ℤ)) / hauptmodulT z := by
    ext z; rw [hauptmodulT_fricke]; ring
  rw [hfun, normalizedDeriv_div_const hauptmodulT_mdifferentiable hauptmodulT_ne_zero τ]
  ring

/-- Fricke identity for the logarithmic derivative of `t`: `(D t / t) |_2 W₃ = - D t / t`. -/
theorem logDeriv_hauptmodulT_fricke (τ : ℍ) :
    frickeW3 2 (fun z ↦ Derivative.normalizedDerivOfComplex hauptmodulT z / hauptmodulT z) τ =
      -(Derivative.normalizedDerivOfComplex hauptmodulT τ / hauptmodulT τ) := by
  have hpos : 0 < (frickeMatrix3.det : ℝ) := frickeMatrix3_det_pos
  rw [frickeW3_def, show (2 : ℤ) = 2 - 0 by ring, detSlash_div_apply hpos,
    ← frickeW3_def, ← frickeW3_def, normalizedDeriv_hauptmodulT_fricke, hauptmodulT_fricke]
  have ht : hauptmodulT τ ≠ 0 := hauptmodulT_ne_zero τ
  have h3 : (3 : ℂ) ^ (-6 : ℤ) ≠ 0 := zpow_ne_zero (-6) (by norm_num)
  field_simp [ht, h3]

/-- Fricke identity for the weight-five form `C`: `C |_5 W₃ = -27 i t C`. -/
theorem formC_fricke (τ : ℍ) :
    frickeW3 5 formC τ = -27 * Complex.I * hauptmodulT τ * formC τ := by
  have hpos : 0 < (frickeMatrix3.det : ℝ) := frickeMatrix3_det_pos
  have hform : formC = fun z ↦ weightThreeTheta z *
      (Derivative.normalizedDerivOfComplex hauptmodulT z / hauptmodulT z) := funext formC_def
  rw [frickeW3_def, hform, show (5 : ℤ) = 3 + 2 by ring, detSlash_mul_apply hpos,
    ← frickeW3_def, ← frickeW3_def, weightThreeTheta_fricke, logDeriv_hauptmodulT_fricke]
  dsimp only
  ring

/-- Fricke identity for `t C`: `(t C) |_5 W₃ = -(i / 27) C`. -/
theorem t_mul_formC_fricke (τ : ℍ) :
    frickeW3 5 (fun z ↦ hauptmodulT z * formC z) τ = -(Complex.I / 27) * formC τ := by
  have hpos : 0 < (frickeMatrix3.det : ℝ) := frickeMatrix3_det_pos
  rw [frickeW3_def, show (5 : ℤ) = 0 + 5 by ring, detSlash_mul_apply hpos,
    ← frickeW3_def, ← frickeW3_def, hauptmodulT_fricke, formC_fricke]
  field_simp [hauptmodulT_ne_zero τ]; ring

/-- Fricke identity for `C / t^j`: `(C / t^j) |_5 W₃ = -27 i · 3^{6j} C t^{j+1}`. -/
theorem formCDivTPow_fricke (j : ℕ) (τ : ℍ) :
    frickeW3 5 (fun z ↦ formC z / hauptmodulT z ^ j) τ =
      -27 * Complex.I * (3 : ℂ) ^ (6 * (j : ℤ)) * formC τ * hauptmodulT τ ^ (j + 1) := by
  have hpos : 0 < (frickeMatrix3.det : ℝ) := frickeMatrix3_det_pos
  rw [frickeW3_def, show (5 : ℤ) = 5 - (j : ℤ) * 0 by ring, detSlash_div_apply hpos,
    detSlash_pow_apply hpos, ← frickeW3_def, ← frickeW3_def, formC_fricke, hauptmodulT_fricke]
  have ht : hauptmodulT τ ≠ 0 := hauptmodulT_ne_zero τ
  have h3 : (3 : ℂ) ^ (-6 : ℤ) ≠ 0 := zpow_ne_zero (-6) (by norm_num)
  have h3pow : ((3 : ℂ) ^ (-6 : ℤ)) ^ j = ((3 : ℂ) ^ (6 * (j : ℤ)))⁻¹ := by
    rw [← zpow_natCast ((3 : ℂ) ^ (-6 : ℤ)) j, ← zpow_mul,
      show (-6 : ℤ) * (j : ℤ) = -(6 * (j : ℤ)) by ring, zpow_neg]
  rw [div_pow, h3pow, pow_succ]
  field_simp [ht, h3, pow_ne_zero j ht]

end Papers.arxiv_2606_15462
