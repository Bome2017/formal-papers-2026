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

public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.FrickeIdentities
public import Papers.arxiv_2606_15462.HeckeOperators

import Mathlib.Algebra.Field.ZMod
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic

/-!
# Hecke Action on `M₅^!(Γ₀(3), χ₃)`, Fricke Intertwining, and Cusp `0` Holomorphy

Formalizes Sections 5.4–5.5 (`sec:hecke`, `arXiv:2606.15462`): linear operations (`addMF`,
`subMF`, `smulMF`) on `WeaklyHolomorphicModularFormGamma0ThreeChi3`, Fricke–Hecke intertwining
`T_{p^a} W₃ = χ₃(p)^a W₃ T_{p^a}` (`heckePrime_fricke`, `heckePrimePower_fricke`), convergence
of `q`-expansions under `T_{p^a}` at both cusps `∞` and `0` (`heckePrimePowerMF`), and
preservation of holomorphy at the cusp `0` (`heckePrimePowerMF_isHolomorphicAtZero`).

## Source correspondence

* Section 5 (`sec:hecke`), Proposition `prop:hecke-prime-power`, Lemma `lem:hecke-cusp0`, and
  Proposition `prop:fricke-hecke`
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries
open Matrix.SpecialLinearGroup (mapGL)
open scoped Manifold MatrixGroups ModularForm LaurentSeries

namespace Papers.arxiv_2606_15462

/-! ### 1. Linear Operations on `M₅^!(Γ₀(3), χ₃)` -/

/-- Additivity of `frickeW3`. -/
theorem frickeW3_add (k : ℤ) (f₁ f₂ : ℍ → ℂ) :
    frickeW3 k (f₁ + f₂) = frickeW3 k f₁ + frickeW3 k f₂ := by
  simp only [frickeW3_def, detSlash_add]

/-- Subtractivity of `frickeW3`. -/
theorem frickeW3_sub (k : ℤ) (f₁ f₂ : ℍ → ℂ) :
    frickeW3 k (f₁ - f₂) = frickeW3 k f₁ - frickeW3 k f₂ := by
  simp only [frickeW3_def, detSlash_sub]

/-- Scalar homogeneity of `frickeW3`. -/
theorem frickeW3_smul (k : ℤ) (c : ℂ) (f : ℍ → ℂ) :
    frickeW3 k (c • f) = c • frickeW3 k f := by
  simp only [frickeW3_def, detSlash_smul]

/-- Extensionality for `WeaklyHolomorphicModularFormGamma0ThreeChi3` via its function and
`q`-expansions at `∞` and `0`. -/
theorem WeaklyHolomorphicModularFormGamma0ThreeChi3.ext_fields
    {f g : WeaklyHolomorphicModularFormGamma0ThreeChi3}
    (hfun : f.toFun = g.toFun) (hinfty : f.qExpansionInfty = g.qExpansionInfty)
    (hzero : f.qExpansionZero = g.qExpansionZero) : f = g := by
  cases f; cases g; simp only [WeaklyHolomorphicModularFormGamma0ThreeChi3.mk.injEq] at *
  exact ⟨hfun, hinfty, hzero⟩

/-- Sum of two forms in `M₅^!(Γ₀(3), χ₃)`. -/
noncomputable def addMF (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  toFun := f.toFun + g.toFun
  mdifferentiable' := f.mdifferentiable'.add g.mdifferentiable'
  slash_gamma0' γ hγ := by
    rw [detSlash_add, f.slash_gamma0' γ hγ, g.slash_gamma0' γ hγ, ← smul_add]
  qExpansionInfty := f.qExpansionInfty + g.qExpansionInfty
  hasSum_infty' := by
    obtain ⟨Yf, hYf⟩ := f.hasSum_infty'
    obtain ⟨Yg, hYg⟩ := g.hasSum_infty'
    refine ⟨max Yf Yg, fun τ hτ ↦ ?_⟩
    have hf := hYf τ ((le_max_left Yf Yg).trans_lt hτ)
    have hg := hYg τ ((le_max_right Yf Yg).trans_lt hτ)
    simpa [HahnSeries.coeff_add, add_mul] using hf.add hg
  qExpansionZero := f.qExpansionZero + g.qExpansionZero
  hasSum_zero' := by
    obtain ⟨Yf, hYf⟩ := f.hasSum_zero'
    obtain ⟨Yg, hYg⟩ := g.hasSum_zero'
    refine ⟨max Yf Yg, fun τ hτ ↦ ?_⟩
    have hf := hYf τ ((le_max_left Yf Yg).trans_lt hτ)
    have hg := hYg τ ((le_max_right Yf Yg).trans_lt hτ)
    rw [frickeW3_add, Pi.add_apply]
    simpa [HahnSeries.coeff_add, add_mul] using hf.add hg

/-- Difference of two forms in `M₅^!(Γ₀(3), χ₃)`. -/
noncomputable def subMF (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  toFun := f.toFun - g.toFun
  mdifferentiable' := f.mdifferentiable'.sub g.mdifferentiable'
  slash_gamma0' γ hγ := by
    rw [detSlash_sub, f.slash_gamma0' γ hγ, g.slash_gamma0' γ hγ, ← smul_sub]
  qExpansionInfty := f.qExpansionInfty - g.qExpansionInfty
  hasSum_infty' := by
    obtain ⟨Yf, hYf⟩ := f.hasSum_infty'
    obtain ⟨Yg, hYg⟩ := g.hasSum_infty'
    refine ⟨max Yf Yg, fun τ hτ ↦ ?_⟩
    have hf := hYf τ ((le_max_left Yf Yg).trans_lt hτ)
    have hg := hYg τ ((le_max_right Yf Yg).trans_lt hτ)
    simpa [HahnSeries.coeff_sub, sub_mul] using hf.sub hg
  qExpansionZero := f.qExpansionZero - g.qExpansionZero
  hasSum_zero' := by
    obtain ⟨Yf, hYf⟩ := f.hasSum_zero'
    obtain ⟨Yg, hYg⟩ := g.hasSum_zero'
    refine ⟨max Yf Yg, fun τ hτ ↦ ?_⟩
    have hf := hYf τ ((le_max_left Yf Yg).trans_lt hτ)
    have hg := hYg τ ((le_max_right Yf Yg).trans_lt hτ)
    rw [frickeW3_sub, Pi.sub_apply]
    simpa [HahnSeries.coeff_sub, sub_mul] using hf.sub hg

/-- Scalar multiple of a form in `M₅^!(Γ₀(3), χ₃)`. -/
noncomputable def smulMF (c : ℂ) (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  toFun := c • f.toFun
  mdifferentiable' := mdifferentiable_const.mul f.mdifferentiable'
  slash_gamma0' γ hγ := by
    rw [detSlash_smul, f.slash_gamma0' γ hγ, smul_comm]
  qExpansionInfty := c • f.qExpansionInfty
  hasSum_infty' := by
    obtain ⟨Yf, hYf⟩ := f.hasSum_infty'
    refine ⟨Yf, fun τ hτ ↦ ?_⟩
    simpa [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc] using (hYf τ hτ).mul_left c
  qExpansionZero := c • f.qExpansionZero
  hasSum_zero' := by
    obtain ⟨Yf, hYf⟩ := f.hasSum_zero'
    refine ⟨Yf, fun τ hτ ↦ ?_⟩
    rw [frickeW3_smul, Pi.smul_apply, smul_eq_mul]
    simpa [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc] using (hYf τ hτ).mul_left c

theorem addMF_toFun (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (addMF f g).toFun = f.toFun + g.toFun := by
  rw [addMF]

@[simp]
theorem addMF_apply (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) (τ : ℍ) :
    addMF f g τ = f τ + g τ := by
  rw [addMF]; rfl

@[simp]
theorem addMF_qExpansionInfty (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (addMF f g).qExpansionInfty = f.qExpansionInfty + g.qExpansionInfty := by
  rw [addMF]

@[simp]
theorem addMF_qExpansionZero (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (addMF f g).qExpansionZero = f.qExpansionZero + g.qExpansionZero := by
  rw [addMF]

theorem subMF_toFun (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (subMF f g).toFun = f.toFun - g.toFun := by
  rw [subMF]

@[simp]
theorem subMF_apply (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) (τ : ℍ) :
    subMF f g τ = f τ - g τ := by
  rw [subMF]; rfl

@[simp]
theorem subMF_qExpansionInfty (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (subMF f g).qExpansionInfty = f.qExpansionInfty - g.qExpansionInfty := by
  rw [subMF]

@[simp]
theorem subMF_qExpansionZero (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (subMF f g).qExpansionZero = f.qExpansionZero - g.qExpansionZero := by
  rw [subMF]

theorem smulMF_toFun (c : ℂ) (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (smulMF c f).toFun = c • f.toFun := by
  rw [smulMF]

@[simp]
theorem smulMF_apply (c : ℂ) (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) (τ : ℍ) :
    smulMF c f τ = c * f τ := by
  rw [smulMF]; rfl

@[simp]
theorem smulMF_qExpansionInfty (c : ℂ) (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (smulMF c f).qExpansionInfty = c • f.qExpansionInfty := by
  rw [smulMF]

@[simp]
theorem smulMF_qExpansionZero (c : ℂ) (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (smulMF c f).qExpansionZero = c • f.qExpansionZero := by
  rw [smulMF]

/-- Holomorphy at the cusp `0` is preserved by `addMF`. -/
theorem addMF_isHolomorphicAtZero {f g : WeaklyHolomorphicModularFormGamma0ThreeChi3}
    (hf : f.IsHolomorphicAtZero) (hg : g.IsHolomorphicAtZero) :
    (addMF f g).IsHolomorphicAtZero := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphicAtZero_def] at hf hg ⊢
  intro n hn
  simp [hf n hn, hg n hn]

/-- Holomorphy at the cusp `0` is preserved by `subMF`. -/
theorem subMF_isHolomorphicAtZero {f g : WeaklyHolomorphicModularFormGamma0ThreeChi3}
    (hf : f.IsHolomorphicAtZero) (hg : g.IsHolomorphicAtZero) :
    (subMF f g).IsHolomorphicAtZero := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphicAtZero_def] at hf hg ⊢
  intro n hn
  simp [hf n hn, hg n hn]

/-- Holomorphy at the cusp `0` is preserved by `smulMF`. -/
theorem smulMF_isHolomorphicAtZero (c : ℂ) {f : WeaklyHolomorphicModularFormGamma0ThreeChi3}
    (hf : f.IsHolomorphicAtZero) :
    (smulMF c f).IsHolomorphicAtZero := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphicAtZero_def] at hf ⊢
  intro n hn
  simp [hf n hn]

/-! ### 2. Fricke–Hecke Intertwining (`prop:fricke-hecke`) -/

private theorem detSlash_sum {ι : Type*} (k : ℤ) (g : GL (Fin 2) ℝ) (s : Finset ι)
    (F : ι → ℍ → ℂ) :
    detSlash k g (∑ i ∈ s, F i) = ∑ i ∈ s, detSlash k g (F i) := by
  ext τ
  simp [detSlash_def, Finset.mul_sum]

private theorem fricke_mul_heckeAlpha_zero (p : ℕ) (hp : 0 < p) :
    frickeMatrix3 * heckeAlpha p hp 0 = heckeBeta p hp * frickeMatrix3 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, frickeMatrix3_def,
    TauCeti.coe_frickeGL]
  simp only [coe_heckeAlpha, coe_heckeBeta, Nat.cast_zero, Nat.cast_ofNat, mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem fricke_mul_heckeBeta (p : ℕ) (hp : 0 < p) :
    frickeMatrix3 * heckeBeta p hp = heckeAlpha p hp 0 * frickeMatrix3 := by
  apply Units.ext
  rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul, frickeMatrix3_def,
    TauCeti.coe_frickeGL]
  simp only [coe_heckeAlpha, coe_heckeBeta, Nat.cast_zero, Nat.cast_ofNat, mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mul_comm]

private theorem fricke_hecke_alpha_twist {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℤ)
    {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
      detSlash k (mapGL ℝ γ) f = (chi3 (γ 1 1 : ZMod 3)) • f)
    (b b' : ℕ) (hdvd : (p : ℤ) ∣ 1 + 3 * (b : ℤ) * (b' : ℤ)) :
    detSlash k (heckeAlpha p hp.pos b) (frickeW3 k f) =
      (chi3 (p : ZMod 3)) • detSlash k frickeMatrix3 (detSlash k (heckeAlpha p hp.pos b') f) := by
  set d : ℤ := (1 + 3 * (b : ℤ) * (b' : ℤ)) / (p : ℤ)
  let γ : SL(2, ℤ) := ⟨!![(p : ℤ), -(b' : ℤ); -3 * (b : ℤ), d], by
    simp only [Matrix.det_fin_two_of]
    have hpd : (p : ℤ) * d = 1 + 3 * (b : ℤ) * (b' : ℤ) := Int.mul_ediv_cancel' hdvd
    linear_combination hpd⟩
  have hγ_mem : γ ∈ CongruenceSubgroup.Gamma0 3 := by
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
    exact ⟨-(b : ℤ), by change -3 * (b : ℤ) = 3 * -(b : ℤ); ring⟩
  have hmat : frickeMatrix3 * heckeAlpha p hp.pos b =
      mapGL ℝ γ * (heckeAlpha p hp.pos b' * frickeMatrix3) := by
    have hpdR : (p : ℝ) * (d : ℝ) = 1 + 3 * (b : ℝ) * (b' : ℝ) := by
      have h := congrArg (Int.cast : ℤ → ℝ) (Int.mul_ediv_cancel' hdvd)
      push_cast at h
      exact h
    apply Units.ext
    rw [Matrix.GeneralLinearGroup.coe_mul, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.GeneralLinearGroup.coe_mul, frickeMatrix3_def, TauCeti.coe_frickeGL]
    simp only [coe_heckeAlpha, Nat.cast_ofNat]
    dsimp only [γ]
    rw [coe_mapGL_mk, mul_fin_two, mul_fin_two, mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hγ_pos : (0 : ℝ) < (mapGL ℝ γ).det.val := by simp
  have hαb_pos : (0 : ℝ) < (heckeAlpha p hp.pos b).det.val := by
    rw [val_det_heckeAlpha]; exact Nat.cast_pos.mpr hp.pos
  have hαb'_pos : (0 : ℝ) < (heckeAlpha p hp.pos b').det.val := by
    rw [val_det_heckeAlpha]; exact Nat.cast_pos.mpr hp.pos
  have hfw_pos : (0 : ℝ) < frickeMatrix3.det.val := frickeMatrix3_det_pos
  have hαfw_pos : (0 : ℝ) < (heckeAlpha p hp.pos b' * frickeMatrix3).det.val := by
    rw [map_mul, Units.val_mul]; exact mul_pos hαb'_pos hfw_pos
  have hchi_sq : chi3 (p : ZMod 3) ^ 2 = 1 := by
    simpa using chi3_sq_of_not_dvd (not_three_dvd_of_prime_ne hp hp3)
  have hchi_d : chi3 (γ 1 1 : ZMod 3) = chi3 (p : ZMod 3) := by
    have hmod : (3 : ℤ) ∣ (p : ℤ) * d - 1 := ⟨(b : ℤ) * (b' : ℤ), by
      have hpd : (p : ℤ) * d = 1 + 3 * (b : ℤ) * (b' : ℤ) := Int.mul_ediv_cancel' hdvd
      linear_combination hpd⟩
    have hmul3 : ((p : ℤ) : ZMod 3) * ((γ 1 1 : ℤ) : ZMod 3) = 1 := by
      have hsub : (((p : ℤ) * d - 1 : ℤ) : ZMod 3) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr hmod
      push_cast at hsub
      change ((p : ℤ) : ZMod 3) * (d : ZMod 3) = 1
      exact sub_eq_zero.mp hsub
    have h1 : chi3 (p : ZMod 3) * chi3 (γ 1 1 : ZMod 3) = 1 := by
      rw [← map_mul]
      simpa [Int.cast_natCast] using congrArg chi3 hmul3
    calc chi3 (γ 1 1 : ZMod 3)
        = (chi3 (p : ZMod 3) ^ 2) * chi3 (γ 1 1 : ZMod 3) := by rw [hchi_sq, one_mul]
      _ = chi3 (p : ZMod 3) * (chi3 (p : ZMod 3) * chi3 (γ 1 1 : ZMod 3)) := by ring
      _ = chi3 (p : ZMod 3) := by rw [h1, mul_one]
  rw [frickeW3_def, ← detSlash_mul_of_det_pos hfw_pos hαb_pos, hmat,
    detSlash_mul_of_det_pos hγ_pos hαfw_pos, hf γ hγ_mem, hchi_d, detSlash_smul,
    detSlash_mul_of_det_pos hαb'_pos hfw_pos]

/-- Fricke–Hecke intertwining for prime `p ≠ 3`: `T_p W₃ = χ₃(p) W₃ T_p`. -/
theorem heckePrime_fricke {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℤ)
    {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
      detSlash k (mapGL ℝ γ) f = (chi3 (γ 1 1 : ZMod 3)) • f) :
    heckePrime p hp.pos k (frickeW3 k f) =
      (chi3 (p : ZMod 3)) • frickeW3 k (heckePrime p hp.pos k f) := by
  have : Fact p.Prime := ⟨hp⟩
  have h3Z : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp hdvd)
  have hfw_pos : (0 : ℝ) < frickeMatrix3.det.val := frickeMatrix3_det_pos
  have hα0_pos : (0 : ℝ) < (heckeAlpha p hp.pos 0).det.val := by
    rw [val_det_heckeAlpha]; exact Nat.cast_pos.mpr hp.pos
  have hβ_pos : (0 : ℝ) < (heckeBeta p hp.pos).det.val := by
    rw [val_det_heckeBeta]; exact Nat.cast_pos.mpr hp.pos
  have hchi_sq : chi3 (p : ZMod 3) ^ 2 = 1 := by
    simpa using chi3_sq_of_not_dvd (not_three_dvd_of_prime_ne hp hp3)
  let σ : ℕ → ℕ := fun b ↦ (-(3 * (b : ZMod p))⁻¹).val
  have hbZ_ne : ∀ b ∈ (Finset.range p).erase 0, (b : ZMod p) ≠ 0 := by
    intro b hb h0
    obtain ⟨hb0, hbp⟩ := Finset.mem_erase.mp hb
    have hlt := Finset.mem_range.mp hbp
    rw [← ZMod.val_natCast_of_lt hlt, h0, ZMod.val_zero] at hb0
    exact hb0 rfl
  have hσ_mem : ∀ b ∈ (Finset.range p).erase 0, σ b ∈ (Finset.range p).erase 0 := by
    intro b hb
    refine Finset.mem_erase.mpr ⟨fun h0 ↦ ?_, Finset.mem_range.mpr (ZMod.val_lt _)⟩
    have hz : ((σ b : ℕ) : ZMod p) = 0 := by rw [h0, Nat.cast_zero]
    rw [ZMod.natCast_zmod_val] at hz
    have hinv : (3 * (b : ZMod p))⁻¹ = 0 := neg_eq_zero.mp hz
    exact inv_ne_zero (mul_ne_zero h3Z (hbZ_ne b hb)) hinv
  have hσ_invol : ∀ b ∈ (Finset.range p).erase 0, σ (σ b) = b := by
    intro b hb
    have hlt := Finset.mem_range.mp (Finset.mem_erase.mp hb).2
    have hval : (-(3 * ((σ b : ℕ) : ZMod p))⁻¹) = (b : ZMod p) := by
      rw [ZMod.natCast_zmod_val, mul_neg, inv_neg, neg_neg, mul_inv_rev, inv_inv,
        mul_comm (3 : ZMod p) (b : ZMod p), mul_assoc, mul_inv_cancel₀ h3Z, mul_one]
    simp only [σ, hval, ZMod.val_natCast_of_lt hlt]
  have hσ_dvd : ∀ b ∈ (Finset.range p).erase 0, (p : ℤ) ∣ 1 + 3 * (b : ℤ) * (σ b : ℤ) := by
    intro b hb
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    change (1 : ZMod p) + 3 * (b : ZMod p) * ((σ b : ℕ) : ZMod p) = 0
    rw [ZMod.natCast_zmod_val]
    have hmul : (3 * (b : ZMod p)) * -(3 * (b : ZMod p))⁻¹ = -1 := by
      rw [mul_neg, mul_inv_cancel₀ (mul_ne_zero h3Z (hbZ_ne b hb))]
    rw [hmul, add_neg_cancel]
  have h0_mem : 0 ∈ Finset.range p := Finset.mem_range.mpr hp.pos
  have hsum_twist :
      (∑ b ∈ (Finset.range p).erase 0, detSlash k (heckeAlpha p hp.pos b) (frickeW3 k f)) =
        (chi3 (p : ZMod 3)) • ∑ b' ∈ (Finset.range p).erase 0,
          detSlash k frickeMatrix3 (detSlash k (heckeAlpha p hp.pos b') f) := by
    rw [Finset.smul_sum]
    calc (∑ b ∈ (Finset.range p).erase 0, detSlash k (heckeAlpha p hp.pos b) (frickeW3 k f))
        = ∑ b ∈ (Finset.range p).erase 0,
            (chi3 (p : ZMod 3)) •
              detSlash k frickeMatrix3 (detSlash k (heckeAlpha p hp.pos (σ b)) f) :=
          Finset.sum_congr rfl fun b hb ↦
            fricke_hecke_alpha_twist hp hp3 k hf b (σ b) (hσ_dvd b hb)
      _ = ∑ b' ∈ (Finset.range p).erase 0,
            (chi3 (p : ZMod 3)) •
              detSlash k frickeMatrix3 (detSlash k (heckeAlpha p hp.pos b') f) :=
          Finset.sum_nbij' σ σ hσ_mem hσ_mem hσ_invol hσ_invol fun _ _ ↦ rfl
  have hα0_eq : detSlash k (heckeAlpha p hp.pos 0) (frickeW3 k f) =
      detSlash k frickeMatrix3 (detSlash k (heckeBeta p hp.pos) f) := by
    rw [frickeW3_def, ← detSlash_mul_of_det_pos hfw_pos hα0_pos, fricke_mul_heckeAlpha_zero,
      detSlash_mul_of_det_pos hβ_pos hfw_pos]
  have hβ_eq : detSlash k (heckeBeta p hp.pos) (frickeW3 k f) =
      detSlash k frickeMatrix3 (detSlash k (heckeAlpha p hp.pos 0) f) := by
    rw [frickeW3_def, ← detSlash_mul_of_det_pos hfw_pos hβ_pos, fricke_mul_heckeBeta,
      detSlash_mul_of_det_pos hα0_pos hfw_pos]
  rw [heckePrime_eq_alpha_beta, heckePrime_eq_alpha_beta]
  conv_rhs => rw [frickeW3_def, detSlash_smul, detSlash_add, detSlash_sum, detSlash_smul]
  rw [smul_add, smul_comm (chi3 (p : ZMod 3)) ((p : ℂ) ^ ((k : ℂ) / 2 - 1))]
  rw [← Finset.add_sum_erase _ _ h0_mem, ← Finset.add_sum_erase _ _ h0_mem, hα0_eq, hβ_eq,
    hsum_twist]
  ext τ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hchi2 : chi3 (p : ZMod 3) * chi3 (p : ZMod 3) = 1 := by simpa [sq] using hchi_sq
  set c : ℂ := (p : ℂ) ^ ((k : ℂ) / 2 - 1)
  set α0 : ℂ := detSlash k frickeMatrix3 (detSlash k (heckeAlpha p hp.pos 0) f) τ
  set β0 : ℂ := detSlash k frickeMatrix3 (detSlash k (heckeBeta p hp.pos) f) τ
  set s0 : ℂ := (∑ b' ∈ (Finset.range p).erase 0,
    detSlash k frickeMatrix3 (detSlash k (heckeAlpha p hp.pos b') f)) τ
  change c * (β0 + chi3 (p : ZMod 3) * s0) + c * (chi3 (p : ZMod 3) * α0) =
    c * (chi3 (p : ZMod 3) * (α0 + s0 + chi3 (p : ZMod 3) * β0))
  linear_combination -(c * β0) * hchi2

/-- Fricke–Hecke intertwining for prime powers `p^a` (`p ≠ 3`): `T_{p^a} W₃ = χ₃(p)^a W₃ T_{p^a}`.
-/
theorem heckePrimePower_fricke {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (k : ℤ)
    {f : ℍ → ℂ}
    (hf : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
      detSlash k (mapGL ℝ γ) f = (chi3 (γ 1 1 : ZMod 3)) • f)
    (a : ℕ) :
    heckePrimePower p hp.pos k a (frickeW3 k f) =
      (chi3 (p : ZMod 3)) ^ a • frickeW3 k (heckePrimePower p hp.pos k a f) := by
  have hchi_sq : chi3 (p : ZMod 3) ^ 2 = 1 := by
    simpa using chi3_sq_of_not_dvd (not_three_dvd_of_prime_ne hp hp3)
  have hchi3 : chi3 (p : ZMod 3) ^ 3 = chi3 (p : ZMod 3) := by
    rw [pow_succ, hchi_sq, one_mul]
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [heckePrimePower_one, pow_one] using heckePrime_fricke hp hp3 k hf
  | more a ih0 ih1 =>
    rw [heckePrimePower_succ_succ, ih1, ih0, heckePrime_smul,
      heckePrime_fricke hp hp3 k (heckePrimePower_slash_gamma0 hp hp3 k hf (a + 1)),
      heckePrimePower_succ_succ, frickeW3_sub, frickeW3_smul]
    ext τ
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring_nf
    rw [hchi3]
    ring

/-! ### 3. Prime-Power Hecke Operators on `M₅^!(Γ₀(3), χ₃)` and Cusp `0` Holomorphy -/

/-- Holomorphy preservation under `heckePrime`. -/
theorem heckePrime_mdifferentiable (p : ℕ) (hp : 0 < p) (k : ℤ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (heckePrime p hp k f) := by
  rw [heckePrime_eq_alpha_beta]
  have hsum : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (∑ b ∈ Finset.range p, detSlash k (heckeAlpha p hp b) f) := by
    classical
    induction (Finset.range p) using Finset.induction_on with
    | empty => rw [Finset.sum_empty]; exact mdifferentiable_const
    | @insert b s hb ih =>
      rw [Finset.sum_insert hb]
      refine (detSlash_mdifferentiable ?_ hf).add ih
      rw [val_det_heckeAlpha]; exact Nat.cast_pos.mpr hp
  refine mdifferentiable_const.mul (hsum.add (mdifferentiable_const.mul ?_))
  refine detSlash_mdifferentiable ?_ hf
  rw [val_det_heckeBeta]; exact Nat.cast_pos.mpr hp

/-- Holomorphy preservation under `heckePrimePower`. -/
theorem heckePrimePower_mdifferentiable (p : ℕ) (hp : 0 < p) (k : ℤ) (a : ℕ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (heckePrimePower p hp k a f) := by
  induction a using Nat.twoStepInduction with
  | zero => simpa only [heckePrimePower_zero]
  | one => rw [heckePrimePower_one]; exact heckePrime_mdifferentiable p hp k hf
  | more a ih0 ih1 =>
    rw [heckePrimePower_succ_succ]
    exact (heckePrime_mdifferentiable p hp k ih1).sub (mdifferentiable_const.mul ih0)

/-- Additivity of `heckePrime`. -/
theorem heckePrime_add (p : ℕ) (hp : 0 < p) (k : ℤ) (f g : ℍ → ℂ) :
    heckePrime p hp k (f + g) = heckePrime p hp k f + heckePrime p hp k g := by
  rw [heckePrime_eq_alpha_beta, heckePrime_eq_alpha_beta, heckePrime_eq_alpha_beta]
  simp only [detSlash_add, Finset.sum_add_distrib, smul_add]
  ext τ; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Subtractivity of `heckePrime`. -/
theorem heckePrime_sub (p : ℕ) (hp : 0 < p) (k : ℤ) (f g : ℍ → ℂ) :
    heckePrime p hp k (f - g) = heckePrime p hp k f - heckePrime p hp k g := by
  rw [heckePrime_eq_alpha_beta, heckePrime_eq_alpha_beta, heckePrime_eq_alpha_beta]
  simp only [detSlash_sub, Finset.sum_sub_distrib, smul_sub]
  ext τ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Additivity of `heckePrimePower`. -/
theorem heckePrimePower_add (p : ℕ) (hp : 0 < p) (k : ℤ) (a : ℕ) (f g : ℍ → ℂ) :
    heckePrimePower p hp k a (f + g) =
      heckePrimePower p hp k a f + heckePrimePower p hp k a g := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [heckePrimePower_one] using heckePrime_add p hp k f g
  | more a ih0 ih1 =>
    rw [heckePrimePower_succ_succ, ih1, ih0, heckePrime_add, heckePrimePower_succ_succ,
      heckePrimePower_succ_succ, smul_add]
    ext τ; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Subtractivity of `heckePrimePower`. -/
theorem heckePrimePower_sub (p : ℕ) (hp : 0 < p) (k : ℤ) (a : ℕ) (f g : ℍ → ℂ) :
    heckePrimePower p hp k a (f - g) =
      heckePrimePower p hp k a f - heckePrimePower p hp k a g := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [heckePrimePower_one] using heckePrime_sub p hp k f g
  | more a ih0 ih1 =>
    rw [heckePrimePower_succ_succ, ih1, ih0, heckePrime_sub, heckePrimePower_succ_succ,
      heckePrimePower_succ_succ, smul_sub]
    ext τ; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Scalar homogeneity of `heckePrimePower`. -/
theorem heckePrimePower_smul (p : ℕ) (hp : 0 < p) (k : ℤ) (a : ℕ) (c : ℂ) (f : ℍ → ℂ) :
    heckePrimePower p hp k a (c • f) = c • heckePrimePower p hp k a f := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [heckePrimePower_one] using heckePrime_smul p hp k c f
  | more a ih0 ih1 =>
    rw [heckePrimePower_succ_succ, ih1, ih0, heckePrime_smul, heckePrimePower_succ_succ,
      smul_comm _ c, ← smul_sub]

/-- Additivity of `heckePrimePowerLaurent`. -/
theorem heckePrimePowerLaurent_add {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (a : ℕ)
    (f g : R⸨X⸩) :
    heckePrimePowerLaurent p hp a (f + g) =
      heckePrimePowerLaurent p hp a f + heckePrimePowerLaurent p hp a g := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [heckePrimePowerLaurent_one] using heckePrimeLaurent_add p hp f g
  | more a ih0 ih1 =>
    have h1 : heckePrimeLaurent p hp (heckePrimePowerLaurent p hp (a + 1) (f + g)) =
        heckePrimePowerLaurent p hp (a + 2) (f + g) +
          (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a (f + g) :=
      heckePrimePowerLaurent_succ_succ p hp a (f + g)
    have h2 : heckePrimeLaurent p hp (heckePrimePowerLaurent p hp (a + 1) f) =
        heckePrimePowerLaurent p hp (a + 2) f +
          (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a f :=
      heckePrimePowerLaurent_succ_succ p hp a f
    have h3 : heckePrimeLaurent p hp (heckePrimePowerLaurent p hp (a + 1) g) =
        heckePrimePowerLaurent p hp (a + 2) g +
          (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a g :=
      heckePrimePowerLaurent_succ_succ p hp a g
    rw [ih1, heckePrimeLaurent_add, h2, h3] at h1
    rw [ih0, smul_add] at h1
    exact add_right_cancel (by
      calc heckePrimePowerLaurent p hp (a + 2) (f + g) +
            ((chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a f +
              (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a g)
          = heckePrimePowerLaurent p hp (a + 2) f +
              (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a f +
              (heckePrimePowerLaurent p hp (a + 2) g +
                (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a g) := h1.symm
        _ = heckePrimePowerLaurent p hp (a + 2) f +
              heckePrimePowerLaurent p hp (a + 2) g +
              ((chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a f +
                (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a g) := by abel)

/-- Subtractivity of `heckePrimePowerLaurent`. -/
theorem heckePrimePowerLaurent_sub {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (a : ℕ)
    (f g : R⸨X⸩) :
    heckePrimePowerLaurent p hp a (f - g) =
      heckePrimePowerLaurent p hp a f - heckePrimePowerLaurent p hp a g := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [heckePrimePowerLaurent_one] using heckePrimeLaurent_sub p hp f g
  | more a ih0 ih1 =>
    have h1 := heckePrimePowerLaurent_succ_succ (R := R) p hp a (f - g)
    have h2 := heckePrimePowerLaurent_succ_succ (R := R) p hp a f
    have h3 := heckePrimePowerLaurent_succ_succ (R := R) p hp a g
    rw [ih1, heckePrimeLaurent_sub, h2, h3, ih0, smul_sub] at h1
    refine eq_sub_of_add_eq ?_
    set X := heckePrimePowerLaurent p hp (a + 2) (f - g)
    set Y := heckePrimePowerLaurent p hp (a + 2) f
    set Z := heckePrimePowerLaurent p hp (a + 2) g
    set S := (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a f -
      (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a g
    have h1' : (Y + (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a f) -
        (Z + (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a g) = X + S := h1
    calc X + Z = (X + S) + Z - S := by abel
      _ = (Y + (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a f -
            (Z + (chi3Int p * (p : R) ^ 4) • heckePrimePowerLaurent p hp a g)) + Z - S := by
          rw [← h1']
      _ = Y := by dsimp only [S]; abel

/-- Scalar homogeneity of `heckePrimePowerLaurent`. -/
theorem heckePrimePowerLaurent_smul {R : Type*} [CommRing R] (p : ℕ) (hp : 0 < p) (a : ℕ)
    (c : R) (f : R⸨X⸩) :
    heckePrimePowerLaurent p hp a (c • f) = c • heckePrimePowerLaurent p hp a f := by
  induction a using Nat.twoStepInduction with
  | zero => simp
  | one => simpa only [heckePrimePowerLaurent_one] using heckePrimeLaurent_smul p hp c f
  | more a ih0 ih1 =>
    have h1 := heckePrimePowerLaurent_succ_succ (R := R) p hp a (c • f)
    have h2 := heckePrimePowerLaurent_succ_succ (R := R) p hp a f
    rw [ih1, heckePrimeLaurent_smul, h2, ih0, smul_add, smul_comm _ c] at h1
    exact add_right_cancel h1.symm

private theorem heckePrime_hasSum {p : ℕ} (hp : 0 < p) {f : ℍ → ℂ} {L : ℂ⸨X⸩} {Y : ℝ}
    (hf : ∀ τ : ℍ, Y < τ.im →
      HasSum (fun n : ℤ ↦ L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) (f τ)) :
    ∀ τ : ℍ, (p : ℝ) * max Y 0 < τ.im →
      HasSum (fun n : ℤ ↦
        (heckePrimeLaurent p hp L).coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n)
        (heckePrime p hp 5 f τ) := by
  intro τ hτ
  have hpR : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hpZ : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hp.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hτ_pos : 0 < τ.im := lt_of_le_of_lt (mul_nonneg hpR.le (le_max_right Y 0)) hτ
  have h_im_div : Y < τ.im / (p : ℝ) := by
    calc Y ≤ max Y 0 := le_max_left Y 0
      _ < τ.im / (p : ℝ) := (lt_div_iff₀ hpR).mpr (by linarith)
  have h_im_mul : Y < (p : ℝ) * τ.im := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    calc Y ≤ max Y 0 := le_max_left Y 0
      _ ≤ (p : ℝ) * max Y 0 := le_mul_of_one_le_left (le_max_right Y 0) hp1
      _ < τ.im := hτ
      _ ≤ (p : ℝ) * τ.im := le_mul_of_one_le_left hτ_pos.le hp1
  have hcpow_alpha :
      (p : ℂ) ^ ((5 : ℂ) / 2 - 1) * ((p : ℂ) ^ ((5 : ℂ) / 2) * (p : ℂ) ^ (-5 : ℤ)) =
        (p : ℂ)⁻¹ := by
    rw [← mul_assoc, ← Complex.cpow_add _ _ hpC]
    have h4 : ((5 : ℂ) / 2 - 1 + (5 : ℂ) / 2) = ((4 : ℤ) : ℂ) := by norm_num
    rw [h4, Complex.cpow_intCast, ← zpow_add₀ hpC]
    norm_num
  have hcpow_beta :
      (p : ℂ) ^ ((5 : ℂ) / 2 - 1) * ((p : ℂ) ^ ((5 : ℂ) / 2) * (1 : ℂ) ^ (-5 : ℤ)) =
        (p : ℂ) ^ 4 := by
    rw [one_zpow, mul_one, ← Complex.cpow_add _ _ hpC]
    have h4 : ((5 : ℂ) / 2 - 1 + (5 : ℂ) / 2) = ((4 : ℕ) : ℂ) := by norm_num
    rw [h4, Complex.cpow_natCast]
  have h_alpha_sum :
      HasSum (fun n : ℤ ↦
          (cartierOp p hp L).coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n)
        (∑ b ∈ Finset.range p, (p : ℂ)⁻¹ * f (heckeAlpha p hp b • τ)) := by
    have h_each : ∀ b ∈ Finset.range p,
        HasSum (fun n : ℤ ↦
            (p : ℂ)⁻¹ * (L.coeff n *
              Complex.exp (2 * Real.pi * Complex.I *
                (((τ : ℂ) + (b : ℂ)) / (p : ℂ))) ^ n))
          ((p : ℂ)⁻¹ * f (heckeAlpha p hp b • τ)) := by
      intro b _
      have hα_pos : 0 < (heckeAlpha p hp b).det.val := by
        rw [val_det_heckeAlpha]; exact hpR
      have hcoe : ((heckeAlpha p hp b • τ : ℍ) : ℂ) = ((τ : ℂ) + (b : ℂ)) / (p : ℂ) := by
        rw [UpperHalfPlane.coe_smul_of_det_pos hα_pos, num_heckeAlpha, denom_heckeAlpha]
      have him : (heckeAlpha p hp b • τ).im = τ.im / (p : ℝ) := by
        have h1 : (((τ : ℂ) + (b : ℂ)) / (p : ℂ)) =
            ((τ : ℂ) + (b : ℂ)) * (((p : ℝ)⁻¹ : ℝ) : ℂ) := by
          push_cast; rw [div_eq_mul_inv]
        change ((heckeAlpha p hp b • τ : ℍ) : ℂ).im = τ.im / (p : ℝ)
        rw [hcoe, h1, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
          Complex.add_im, Complex.natCast_im, add_zero, zero_add, div_eq_mul_inv]
        rfl
      have hsub := hf (heckeAlpha p hp b • τ) (him ▸ h_im_div)
      rw [hcoe] at hsub
      exact hsub.mul_left (p : ℂ)⁻¹
    have h_fin := hasSum_sum h_each
    let g : ℤ → ℂ := fun n ↦
      ∑ b ∈ Finset.range p, (p : ℂ)⁻¹ *
        (L.coeff n * Complex.exp (2 * Real.pi * Complex.I * (((τ : ℂ) + (b : ℂ)) / (p : ℂ))) ^ n)
    have hφ_inj : Function.Injective (fun k : ℤ ↦ k * (p : ℤ)) :=
      mul_left_injective₀ hpZ
    have h_zero_out : ∀ n ∉ Set.range (fun k : ℤ ↦ k * (p : ℤ)), g n = 0 := by
      intro n hn
      have hndvd : ¬ (p : ℤ) ∣ n := fun ⟨k, hk⟩ ↦ hn ⟨k, by rw [hk, mul_comm]⟩
      let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ))
      have hζ_pow : ζ ^ p = 1 := by
        dsimp only [ζ]
        rw [← Complex.exp_nat_mul]
        have harg : (p : ℂ) * (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) =
            (n : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hpC]
        rw [harg, Complex.exp_int_mul_two_pi_mul_I]
      have hζ_ne : ζ ≠ 1 := by
        intro h1
        obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp h1
        have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have heq1 : (n : ℂ) * (2 * Real.pi * Complex.I) =
            ((k * (p : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          have hkp := congrArg (· * (p : ℂ)) hk
          push_cast
          calc (n : ℂ) * (2 * Real.pi * Complex.I)
              = (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) * (p : ℂ) := by
                field_simp [hpC]
            _ = (k : ℂ) * (2 * Real.pi * Complex.I) * (p : ℂ) := hkp
            _ = (k : ℂ) * (p : ℂ) * (2 * Real.pi * Complex.I) := by ring
        have heq2 : (n : ℂ) = ((k * (p : ℤ) : ℤ) : ℂ) := mul_right_cancel₀ h2piI heq1
        exact hndvd ⟨k, by linarith [Int.cast_inj.mp heq2]⟩
      have hgeom : ∑ b ∈ Finset.range p, ζ ^ b = 0 := by
        have h := geom_sum_mul ζ p
        rw [hζ_pow, sub_self] at h
        exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hζ_ne)
      have hterm : g n = (p : ℂ)⁻¹ * L.coeff n *
          Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ) * (n : ℂ) / (p : ℂ)) *
          ∑ b ∈ Finset.range p, ζ ^ b := by
        dsimp only [g]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← Complex.exp_int_mul]
        have harg : (n : ℂ) * (2 * Real.pi * Complex.I * (((τ : ℂ) + (b : ℂ)) / (p : ℂ))) =
            2 * Real.pi * Complex.I * (τ : ℂ) * (n : ℂ) / (p : ℂ) +
              (b : ℕ) * (2 * Real.pi * Complex.I * (n : ℂ) / (p : ℂ)) := by
          ring
        rw [harg, Complex.exp_add, Complex.exp_nat_mul]
        dsimp only [ζ]; ring
      rw [hterm, hgeom, mul_zero]
    have hcomp : (g ∘ fun k : ℤ ↦ k * (p : ℤ)) = fun k : ℤ ↦
        (cartierOp p hp L).coeff k * Complex.exp (2 * Real.pi * Complex.I * τ) ^ k := by
      ext k
      dsimp only [Function.comp_apply, g]
      rw [coeff_cartierOp]
      have hterm : ∀ b ∈ Finset.range p,
          (p : ℂ)⁻¹ * (L.coeff (k * (p : ℤ)) *
            Complex.exp (2 * Real.pi * Complex.I * (((τ : ℂ) + (b : ℂ)) / (p : ℂ))) ^
              (k * (p : ℤ))) =
          (p : ℂ)⁻¹ * (L.coeff (k * (p : ℤ)) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ k) := by
        intro b _
        rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
        have harg : ((k * (p : ℤ) : ℤ) : ℂ) *
              (2 * Real.pi * Complex.I * (((τ : ℂ) + (b : ℂ)) / (p : ℂ))) =
            (k : ℂ) * (2 * Real.pi * Complex.I * (τ : ℂ)) +
              ((b : ℤ) * k : ℤ) * (2 * Real.pi * Complex.I) := by
          push_cast; field_simp [hpC]
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc (p : ℂ) * ((p : ℂ)⁻¹ *
            (L.coeff (k * (p : ℤ)) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ k))
          = ((p : ℂ) * (p : ℂ)⁻¹) *
            (L.coeff (k * (p : ℤ)) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ k) := by ring
        _ = L.coeff (k * (p : ℤ)) * Complex.exp (2 * Real.pi * Complex.I * τ) ^ k := by
            rw [mul_inv_cancel₀ hpC, one_mul]
    rw [← hcomp]
    exact (hφ_inj.hasSum_iff h_zero_out).mpr h_fin
  have h_beta_sum :
      HasSum (fun n : ℤ ↦
          ((chi3Int p * (p : ℂ) ^ 4) • verschiebungOp p hp L).coeff n *
            Complex.exp (2 * Real.pi * Complex.I * τ) ^ n)
        ((chi3 (p : ZMod 3)) * (p : ℂ) ^ 4 * f (heckeBeta p hp • τ)) := by
    have hβ_pos : 0 < (heckeBeta p hp).det.val := by rw [val_det_heckeBeta]; exact hpR
    have hcoe : ((heckeBeta p hp • τ : ℍ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
      rw [UpperHalfPlane.coe_smul_of_det_pos hβ_pos, num_heckeBeta, denom_heckeBeta, div_one]
    have him : (heckeBeta p hp • τ).im = (p : ℝ) * τ.im := by
      change ((heckeBeta p hp • τ : ℍ) : ℂ).im = (p : ℝ) * τ.im
      rw [hcoe, Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
      rfl
    have hsub := hf (heckeBeta p hp • τ) (him ▸ h_im_mul)
    rw [hcoe] at hsub
    have hmul := hsub.mul_left ((chi3 (p : ZMod 3)) * (p : ℂ) ^ 4)
    let hfun : ℤ → ℂ := fun n ↦
      ((chi3Int p * (p : ℂ) ^ 4) • verschiebungOp p hp L).coeff n *
        Complex.exp (2 * Real.pi * Complex.I * τ) ^ n
    have hψ_inj : Function.Injective (fun m : ℤ ↦ m * (p : ℤ)) :=
      mul_left_injective₀ hpZ
    have h_zero_out : ∀ n ∉ Set.range (fun m : ℤ ↦ m * (p : ℤ)), hfun n = 0 := by
      intro n hn
      have hndvd : ¬ (p : ℤ) ∣ n := fun ⟨m, hm⟩ ↦ hn ⟨m, by rw [hm, mul_comm]⟩
      simp [hfun, HahnSeries.coeff_smul, coeff_verschiebungOp, hndvd]
    have hcomp : (hfun ∘ fun m : ℤ ↦ m * (p : ℤ)) = fun m : ℤ ↦
        (chi3 (p : ZMod 3) * (p : ℂ) ^ 4) *
          (L.coeff m * Complex.exp (2 * Real.pi * Complex.I * ((p : ℂ) * (τ : ℂ))) ^ m) := by
      ext m
      dsimp only [Function.comp_apply, hfun]
      have hdvd : (p : ℤ) ∣ m * (p : ℤ) := ⟨m, mul_comm _ _⟩
      rw [HahnSeries.coeff_smul, coeff_verschiebungOp, ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h),
        Int.mul_ediv_cancel _ hpZ, smul_eq_mul, chi3_natCast]
      rw [← Complex.exp_int_mul, ← Complex.exp_int_mul]
      have harg : ((m * (p : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I * (τ : ℂ)) =
          (m : ℂ) * (2 * Real.pi * Complex.I * ((p : ℂ) * (τ : ℂ))) := by
        push_cast; ring
      rw [harg]; ring
    rw [← hcomp] at hmul
    exact (hψ_inj.hasSum_iff h_zero_out).mp hmul
  have hval :
      heckePrime p hp 5 f τ =
        (∑ b ∈ Finset.range p, (p : ℂ)⁻¹ * f (heckeAlpha p hp b • τ)) +
          chi3 (p : ZMod 3) * (p : ℂ) ^ 4 * f (heckeBeta p hp • τ) := by
    rw [heckePrime_eq_alpha_beta, Pi.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [detSlash_def, val_det_heckeAlpha, Complex.ofReal_natCast, denom_heckeAlpha]
      calc (p : ℂ) ^ ((5 : ℂ) / 2 - 1) *
            ((p : ℂ) ^ ((5 : ℂ) / 2) * (p : ℂ) ^ (-5 : ℤ) * f (heckeAlpha p hp b • τ))
          = ((p : ℂ) ^ ((5 : ℂ) / 2 - 1) * ((p : ℂ) ^ ((5 : ℂ) / 2) * (p : ℂ) ^ (-5 : ℤ))) *
              f (heckeAlpha p hp b • τ) := by ring
        _ = (p : ℂ)⁻¹ * f (heckeAlpha p hp b • τ) := by rw [hcpow_alpha]
    · rw [detSlash_def, val_det_heckeBeta, Complex.ofReal_natCast, denom_heckeBeta]
      calc (p : ℂ) ^ ((5 : ℂ) / 2 - 1) * (chi3 (p : ZMod 3) *
            ((p : ℂ) ^ ((5 : ℂ) / 2) * (1 : ℂ) ^ (-5 : ℤ) * f (heckeBeta p hp • τ)))
          = chi3 (p : ZMod 3) * ((p : ℂ) ^ ((5 : ℂ) / 2 - 1) *
              ((p : ℂ) ^ ((5 : ℂ) / 2) * (1 : ℂ) ^ (-5 : ℤ))) * f (heckeBeta p hp • τ) := by ring
        _ = chi3 (p : ZMod 3) * (p : ℂ) ^ 4 * f (heckeBeta p hp • τ) := by rw [hcpow_beta]
  rw [hval]
  simpa [heckePrimeLaurent_def, HahnSeries.coeff_add, add_mul] using h_alpha_sum.add h_beta_sum

private theorem heckePrimePower_hasSum {p : ℕ} (hp : 0 < p) (a : ℕ) {f : ℍ → ℂ} {L : ℂ⸨X⸩}
    (hf : ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im →
      HasSum (fun n : ℤ ↦ L.coeff n * Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) (f τ)) :
    ∃ Y : ℝ, ∀ τ : ℍ, Y < τ.im →
      HasSum (fun n : ℤ ↦
        (heckePrimePowerLaurent p hp a L).coeff n *
          Complex.exp (2 * Real.pi * Complex.I * τ) ^ n)
        (heckePrimePower p hp 5 a f τ) := by
  induction a using Nat.twoStepInduction with
  | zero =>
    obtain ⟨Y, hY⟩ := hf
    exact ⟨Y, fun τ hτ ↦ by simpa using hY τ hτ⟩
  | one =>
    obtain ⟨Y, hY⟩ := hf
    exact ⟨(p : ℝ) * max Y 0, fun τ hτ ↦ by
      simpa [heckePrimePower_one, heckePrimePowerLaurent_one] using heckePrime_hasSum hp hY τ hτ⟩
  | more a ih0 ih1 =>
    obtain ⟨Y₀, hY₀⟩ := ih0
    obtain ⟨Y₁, hY₁⟩ := ih1
    have hY₂ := heckePrime_hasSum hp hY₁
    refine ⟨max ((p : ℝ) * max Y₁ 0) Y₀, fun τ hτ ↦ ?_⟩
    have hτ1 : (p : ℝ) * max Y₁ 0 < τ.im := (le_max_left _ _).trans_lt hτ
    have hτ0 : Y₀ < τ.im := (le_max_right _ _).trans_lt hτ
    have hs1 := hY₂ τ hτ1
    have hs0 := (hY₀ τ hτ0).mul_left (chi3 (p : ZMod 3) * (p : ℂ) ^ (5 - 1 : ℤ))
    have hsub := hs1.sub hs0
    have hrec := heckePrimePowerLaurent_succ_succ (R := ℂ) p hp a L
    have hcoeff : ∀ n : ℤ,
        (heckePrimeLaurent p hp (heckePrimePowerLaurent p hp (a + 1) L)).coeff n *
          Complex.exp (2 * Real.pi * Complex.I * τ) ^ n -
          (chi3 (p : ZMod 3) * (p : ℂ) ^ (5 - 1 : ℤ)) *
            ((heckePrimePowerLaurent p hp a L).coeff n *
              Complex.exp (2 * Real.pi * Complex.I * τ) ^ n) =
        (heckePrimePowerLaurent p hp (a + 2) L).coeff n *
          Complex.exp (2 * Real.pi * Complex.I * τ) ^ n := by
      intro n
      have hpow4 : (p : ℂ) ^ (5 - 1 : ℤ) = (p : ℂ) ^ 4 := by norm_num
      have hlin : (heckePrimePowerLaurent p hp (a + 2) L).coeff n =
          (heckePrimeLaurent p hp (heckePrimePowerLaurent p hp (a + 1) L)).coeff n -
            (chi3Int p * (p : ℂ) ^ 4) * (heckePrimePowerLaurent p hp a L).coeff n := by
        have h := congrArg (fun x : ℂ⸨X⸩ ↦ x.coeff n) hrec
        simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul] at h
        exact eq_sub_of_add_eq h.symm
      rw [hpow4, hlin, ← chi3_natCast]; ring
    rw [heckePrimePower_succ_succ, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [hcoeff] using hsub

/-- The prime Hecke operator `T_p` on `M₅^!(Γ₀(3), χ₃)`. -/
noncomputable def heckePrimeMF {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  toFun := heckePrime p hp.pos 5 f.toFun
  mdifferentiable' := heckePrime_mdifferentiable p hp.pos 5 f.mdifferentiable'
  slash_gamma0' γ hγ := heckePrime_slash_gamma0 hp hp3 5 f.slash_gamma0' hγ
  qExpansionInfty := heckePrimeLaurent p hp.pos f.qExpansionInfty
  hasSum_infty' := by
    obtain ⟨Y, hY⟩ := f.hasSum_infty'
    exact ⟨(p : ℝ) * max Y 0, heckePrime_hasSum hp.pos hY⟩
  qExpansionZero := (chi3 (p : ZMod 3)) • heckePrimeLaurent p hp.pos f.qExpansionZero
  hasSum_zero' := by
    obtain ⟨Y, hY⟩ := f.hasSum_zero'
    refine ⟨(p : ℝ) * max Y 0, fun τ hτ ↦ ?_⟩
    have hsum := (heckePrime_hasSum hp.pos hY τ hτ).mul_left (chi3 (p : ZMod 3))
    have hchi_sq : chi3 (p : ZMod 3) ^ 2 = 1 := by
      simpa using chi3_sq_of_not_dvd (not_three_dvd_of_prime_ne hp hp3)
    have hfr := congrFun (heckePrime_fricke hp hp3 5 f.slash_gamma0') τ
    rw [Pi.smul_apply, smul_eq_mul] at hfr
    have hfr' : chi3 (p : ZMod 3) * heckePrime p hp.pos 5 (frickeW3 5 f.toFun) τ =
        frickeW3 5 (heckePrime p hp.pos 5 f.toFun) τ := by
      rw [hfr, ← mul_assoc, ← sq, hchi_sq, one_mul]
    simpa [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, hfr'] using hsum

theorem heckePrimeMF_toFun {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (heckePrimeMF hp hp3 f).toFun = heckePrime p hp.pos 5 f.toFun := by
  rw [heckePrimeMF]

@[simp]
theorem heckePrimeMF_apply {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) (τ : ℍ) :
    heckePrimeMF hp hp3 f τ = heckePrime p hp.pos 5 f.toFun τ := by
  rw [heckePrimeMF]

@[simp]
theorem heckePrimeMF_qExpansionInfty {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (heckePrimeMF hp hp3 f).qExpansionInfty = heckePrimeLaurent p hp.pos f.qExpansionInfty := by
  rw [heckePrimeMF]

@[simp]
theorem heckePrimeMF_qExpansionZero {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (heckePrimeMF hp hp3 f).qExpansionZero =
      (chi3 (p : ZMod 3)) • heckePrimeLaurent p hp.pos f.qExpansionZero := by
  rw [heckePrimeMF]

/-- The prime-power Hecke operator `T_{p^a}` on `M₅^!(Γ₀(3), χ₃)` (`prop:hecke-prime-power`). -/
noncomputable def heckePrimePowerMF {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (a : ℕ)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    WeaklyHolomorphicModularFormGamma0ThreeChi3 where
  toFun := heckePrimePower p hp.pos 5 a f.toFun
  mdifferentiable' := heckePrimePower_mdifferentiable p hp.pos 5 a f.mdifferentiable'
  slash_gamma0' γ hγ := heckePrimePower_slash_gamma0 hp hp3 5 f.slash_gamma0' a γ hγ
  qExpansionInfty := heckePrimePowerLaurent p hp.pos a f.qExpansionInfty
  hasSum_infty' := heckePrimePower_hasSum hp.pos a f.hasSum_infty'
  qExpansionZero := (chi3 (p : ZMod 3)) ^ a • heckePrimePowerLaurent p hp.pos a f.qExpansionZero
  hasSum_zero' := by
    obtain ⟨Y, hY⟩ := heckePrimePower_hasSum hp.pos a f.hasSum_zero'
    refine ⟨Y, fun τ hτ ↦ ?_⟩
    have hsum := (hY τ hτ).mul_left ((chi3 (p : ZMod 3)) ^ a)
    have hchi_sq : chi3 (p : ZMod 3) ^ 2 = 1 := by
      simpa using chi3_sq_of_not_dvd (not_three_dvd_of_prime_ne hp hp3)
    have hpow_sq : (chi3 (p : ZMod 3)) ^ a * (chi3 (p : ZMod 3)) ^ a = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, hchi_sq, one_pow]
    have hfr := congrFun (heckePrimePower_fricke hp hp3 5 f.slash_gamma0' a) τ
    rw [Pi.smul_apply, smul_eq_mul] at hfr
    have hfr' : (chi3 (p : ZMod 3)) ^ a * heckePrimePower p hp.pos 5 a (frickeW3 5 f.toFun) τ =
        frickeW3 5 (heckePrimePower p hp.pos 5 a f.toFun) τ := by
      rw [hfr, ← mul_assoc, hpow_sq, one_mul]
    simpa [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc, hfr'] using hsum

theorem heckePrimePowerMF_toFun {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (a : ℕ)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (heckePrimePowerMF hp hp3 a f).toFun = heckePrimePower p hp.pos 5 a f.toFun := by
  rw [heckePrimePowerMF]

@[simp]
theorem heckePrimePowerMF_apply {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (a : ℕ)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) (τ : ℍ) :
    heckePrimePowerMF hp hp3 a f τ = heckePrimePower p hp.pos 5 a f.toFun τ := by
  rw [heckePrimePowerMF]

@[simp]
theorem heckePrimePowerMF_qExpansionInfty {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (a : ℕ)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (heckePrimePowerMF hp hp3 a f).qExpansionInfty =
      heckePrimePowerLaurent p hp.pos a f.qExpansionInfty := by
  rw [heckePrimePowerMF]

@[simp]
theorem heckePrimePowerMF_qExpansionZero {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (a : ℕ)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    (heckePrimePowerMF hp hp3 a f).qExpansionZero =
      (chi3 (p : ZMod 3)) ^ a • heckePrimePowerLaurent p hp.pos a f.qExpansionZero := by
  rw [heckePrimePowerMF]

@[simp]
theorem heckePrimePowerMF_zero {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    heckePrimePowerMF hp hp3 0 f = f := by
  apply WeaklyHolomorphicModularFormGamma0ThreeChi3.ext_fields
  · rw [heckePrimePowerMF_toFun]; ext τ; simp
  · simp
  · simp

@[simp]
theorem heckePrimePowerMF_one {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    heckePrimePowerMF hp hp3 1 f = heckePrimeMF hp hp3 f := by
  apply WeaklyHolomorphicModularFormGamma0ThreeChi3.ext_fields
  · rw [heckePrimePowerMF_toFun, heckePrimeMF_toFun, heckePrimePower_one]
  · simp
  · simp

/-- Hecke recurrence on `M₅^!(Γ₀(3), χ₃)`:
`T_{p^{a+2}} f = T_p (T_{p^{a+1}} f) - χ₃(p) p^4 T_{p^a} f`. -/
theorem heckePrimePowerMF_succ_succ {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (a : ℕ)
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    heckePrimePowerMF hp hp3 (a + 2) f =
      subMF (heckePrimeMF hp hp3 (heckePrimePowerMF hp hp3 (a + 1) f))
        (smulMF (chi3 (p : ZMod 3) * (p : ℂ) ^ 4) (heckePrimePowerMF hp hp3 a f)) := by
  have hchi_sq : chi3 (p : ZMod 3) ^ 2 = 1 := by
    simpa using chi3_sq_of_not_dvd (not_three_dvd_of_prime_ne hp hp3)
  apply WeaklyHolomorphicModularFormGamma0ThreeChi3.ext_fields
  · rw [heckePrimePowerMF_toFun, subMF_toFun, heckePrimeMF_toFun, smulMF_toFun,
      heckePrimePowerMF_toFun, heckePrimePowerMF_toFun, heckePrimePower_succ_succ]
    norm_num
  · simp only [heckePrimePowerMF_qExpansionInfty, subMF_qExpansionInfty,
      heckePrimeMF_qExpansionInfty, smulMF_qExpansionInfty]
    have hrec := heckePrimePowerLaurent_succ_succ (R := ℂ) p hp.pos a f.qExpansionInfty
    rw [← chi3_natCast] at hrec
    exact eq_sub_of_add_eq hrec.symm
  · simp only [heckePrimePowerMF_qExpansionZero, subMF_qExpansionZero,
      heckePrimeMF_qExpansionZero, smulMF_qExpansionZero]
    have hrec := heckePrimePowerLaurent_succ_succ (R := ℂ) p hp.pos a f.qExpansionZero
    rw [← chi3_natCast] at hrec
    rw [heckePrimeLaurent_smul, smul_smul, smul_smul]
    have h1 : chi3 (p : ZMod 3) * chi3 (p : ZMod 3) ^ (a + 1) = chi3 (p : ZMod 3) ^ (a + 2) := by
      ring
    have h2 : chi3 (p : ZMod 3) * (p : ℂ) ^ 4 * chi3 (p : ZMod 3) ^ a =
        chi3 (p : ZMod 3) ^ (a + 2) * (chi3 (p : ZMod 3) * (p : ℂ) ^ 4) := by
      rw [pow_add, hchi_sq]
      ring
    rw [h1, h2, ← smul_smul (chi3 (p : ZMod 3) ^ (a + 2)),
      eq_sub_of_add_eq hrec.symm, smul_sub]

/-- Additivity of `heckePrimePowerMF`. -/
theorem heckePrimePowerMF_add {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (a : ℕ)
    (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    heckePrimePowerMF hp hp3 a (addMF f g) =
      addMF (heckePrimePowerMF hp hp3 a f) (heckePrimePowerMF hp hp3 a g) := by
  apply WeaklyHolomorphicModularFormGamma0ThreeChi3.ext_fields
  · simp [heckePrimePowerMF_toFun, addMF_toFun, heckePrimePower_add]
  · simp [heckePrimePowerLaurent_add]
  · simp [heckePrimePowerLaurent_add, smul_add]

/-- Subtractivity of `heckePrimePowerMF`. -/
theorem heckePrimePowerMF_sub {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (a : ℕ)
    (f g : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    heckePrimePowerMF hp hp3 a (subMF f g) =
      subMF (heckePrimePowerMF hp hp3 a f) (heckePrimePowerMF hp hp3 a g) := by
  apply WeaklyHolomorphicModularFormGamma0ThreeChi3.ext_fields
  · simp [heckePrimePowerMF_toFun, subMF_toFun, heckePrimePower_sub]
  · simp [heckePrimePowerLaurent_sub]
  · simp [heckePrimePowerLaurent_sub, smul_sub]

/-- Scalar homogeneity of `heckePrimePowerMF`. -/
theorem heckePrimePowerMF_smul {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3) (a : ℕ)
    (c : ℂ) (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    heckePrimePowerMF hp hp3 a (smulMF c f) = smulMF c (heckePrimePowerMF hp hp3 a f) := by
  apply WeaklyHolomorphicModularFormGamma0ThreeChi3.ext_fields
  · simp [heckePrimePowerMF_toFun, smulMF_toFun, heckePrimePower_smul]
  · simp [heckePrimePowerLaurent_smul]
  · simp [heckePrimePowerLaurent_smul, smul_comm _ c]

/-- Lemma `lem:hecke-cusp0`: if `f ∈ M₅^!(Γ₀(3), χ₃)` is holomorphic at the cusp `0`, then
`T_{p^a} f` is holomorphic at the cusp `0` for every prime `p ≠ 3` and `a ≥ 0`. -/
theorem heckePrimePowerMF_isHolomorphicAtZero {p : ℕ} (hp : Nat.Prime p) (hp3 : p ≠ 3)
    (a : ℕ) (f : WeaklyHolomorphicModularFormGamma0ThreeChi3)
    (hf0 : f.IsHolomorphicAtZero) :
    (heckePrimePowerMF hp hp3 a f).IsHolomorphicAtZero := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphicAtZero_def] at hf0 ⊢
  intro m hm
  simp only [heckePrimePowerMF_qExpansionZero, HahnSeries.coeff_smul, smul_eq_mul]
  refine mul_eq_zero_of_right _ (heckePrimePowerLaurent_order_estimate hp.two_le a 0 hf0 ?_)
  have hp_pos : (0 : ℤ) < (p : ℤ) ^ a := pow_pos (Int.natCast_pos.mpr hp.pos) a
  simpa using mul_neg_of_neg_of_pos hm hp_pos

end Papers.arxiv_2606_15462
