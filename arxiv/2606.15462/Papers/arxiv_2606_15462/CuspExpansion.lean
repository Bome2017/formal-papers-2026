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

public import Papers.arxiv_2606_15462.CuspForms
public import Papers.arxiv_2606_15462.CuspLaurent
public import Papers.arxiv_2606_15462.Defs
public import Papers.arxiv_2606_15462.FrickeIdentities
public import TauCeti.NumberTheory.ModularForms.EisensteinSeries.Bernoulli
public import TauCeti.RingTheory.HahnSeries.Map

import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.Degeneracy
import TauCeti.NumberTheory.ModularForms.SturmBound

/-!
# Weight-Five Basis on `M₅(Γ₀(3), χ₃)`

This module establishes Proposition 4.2 (`prop:weight5basis`) of the paper:

1. Holomorphic forms in `M₅(Γ₀(3), χ₃)` lift to `ModularForm (Γ₁(3)) 5`, and `t C` coincides
   with the normalized character Eisenstein series `E_{5,χ₃,χ₀}`.
2. A weight-`2` quotient by `Θ` and the Sturm bound yield `M₅(Γ₀(3), χ₃) = Span{C, t C}`,
   with linear independence of `C` and `t C`.

## Main definitions

* `Papers.«arxiv-2606.15462».eisenstein5Chi3Chi0`: the normalized weight-five Eisenstein series
  `E_{5,χ₃,χ₀}` on `Γ₁(3)`.
* `Papers.«arxiv-2606.15462».WeaklyHolomorphicModularFormGamma0ThreeChi3.IsHolomorphic`:
  holomorphy of a form in `M₅^!(Γ₀(3), χ₃)` at both cusps `∞` and `0`.
* `Papers.«arxiv-2606.15462».toModularFormGamma1Five`: lift of a holomorphic form in
  `M₅(Γ₀(3), χ₃)` to `ModularForm (Γ₁(3)) 5`.

## Main results

* `Papers.«arxiv-2606.15462».tMulFormCMF_eq_eisenstein5Chi3Chi0`: `t C = E_{5,χ₃,χ₀}`.
* `Papers.«arxiv-2606.15462».holomorphic_mem_span_formC_tMulFormC`: `M₅(Γ₀(3), χ₃) = Span{C, t C}`.
* `Papers.«arxiv-2606.15462».linearIndependent_formC_tMulFormC`: linear independence of `C` and
  `t C`.

## Source correspondence

* Section 4, Proposition 4.2 (`prop:weight5basis`)
  (`a395287_full_p4r_tower_arxiv_v1_3.tex`, `arXiv:2606.15462`).
-/

public section

open Complex UpperHalfPlane HahnSeries PowerSeries
open scoped Manifold MatrixGroups ModularForm LaurentSeries

namespace Papers.arxiv_2606_15462

/-! ### 1. Congruence Subgroup Indices, Weight-Five Eisenstein Series, and Holomorphic Lifts -/

private abbrev gamma0Three : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma0 3).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private abbrev gamma1Three : Subgroup (GL (Fin 2) ℝ) :=
  (CongruenceSubgroup.Gamma1 3).map (Matrix.SpecialLinearGroup.mapGL ℝ)

private lemma gamma0_three_index : (CongruenceSubgroup.Gamma0 3).index = 4 :=
  CongruenceSubgroup.Gamma0_prime_index 3 Nat.prime_three

private lemma gamma1_three_index : (CongruenceSubgroup.Gamma1 3).index = 8 := by
  have hle : CongruenceSubgroup.Gamma1 3 ≤ CongruenceSubgroup.Gamma0 3 :=
    CongruenceSubgroup.Gamma1_in_Gamma0 3
  have hker :
      (CongruenceSubgroup.Gamma1 3).subgroupOf (CongruenceSubgroup.Gamma0 3) =
        (CongruenceSubgroup.Gamma0Map 3).toHomUnits.ker := by
    ext g
    simp only [Subgroup.mem_subgroupOf, MonoidHom.mem_ker]
    exact CongruenceSubgroup.mem_Gamma1_iff_toHomUnits_eq_one g
  have hrel : (CongruenceSubgroup.Gamma1 3).relIndex (CongruenceSubgroup.Gamma0 3) = 2 := by
    rw [Subgroup.relIndex, hker, Subgroup.index_ker,
      MonoidHom.range_eq_top.mpr CongruenceSubgroup.Gamma0Map_toHomUnits_surjective]
    have hcard : Nat.card (ZMod 3)ˣ = 2 := by
      rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
      decide
    simpa [Nat.card_congr Subgroup.topEquiv.toEquiv] using hcard
  rw [← Subgroup.relIndex_mul_index hle, hrel, gamma0_three_index]

/-- The normalized weight-five character Eisenstein series `E_{5,χ₃,χ₀}` on `Γ₁(3)`. -/
noncomputable def eisenstein5Chi3Chi0 :
    ModularForm ((CongruenceSubgroup.Gamma1 3).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 5 :=
  TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF
    chi3 (1 : DirichletCharacter ℂ 1) (by decide : (3 : ℤ) ≤ ((5 : ℕ) : ℤ))
    (by decide : 3 * 1 ∣ 3)

/-- Defining formula for `eisenstein5Chi3Chi0`. -/
theorem eisenstein5Chi3Chi0_def :
    eisenstein5Chi3Chi0 =
      TauCeti.EisensteinSeries.normalizedCharEisensteinSeriesMF
        chi3 (1 : DirichletCharacter ℂ 1) (by decide : (3 : ℤ) ≤ ((5 : ℕ) : ℤ))
        (by decide : 3 * 1 ∣ 3) := by
  rw [eisenstein5Chi3Chi0]

/-- A weakly holomorphic form in `M₅^!(Γ₀(3), χ₃)` is holomorphic if it has no negative-degree
terms at either `∞` or `0`. -/
def WeaklyHolomorphicModularFormGamma0ThreeChi3.IsHolomorphic
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) : Prop :=
  (∀ n : ℤ, n < 0 → f.qExpansionInfty.coeff n = 0) ∧ f.IsHolomorphicAtZero

/-- Unfolded definition of `WeaklyHolomorphicModularFormGamma0ThreeChi3.IsHolomorphic`. -/
theorem WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphic_def
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) :
    f.IsHolomorphic ↔
      (∀ n : ℤ, n < 0 → f.qExpansionInfty.coeff n = 0) ∧ f.IsHolomorphicAtZero := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.IsHolomorphic]

private lemma isBoundedAtImInfty_smul (c : ℂ) {f : ℍ → ℂ}
    (hf : UpperHalfPlane.IsBoundedAtImInfty f) :
    UpperHalfPlane.IsBoundedAtImInfty (c • f) := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff] at hf ⊢
  obtain ⟨M, A, hMA⟩ := hf
  refine ⟨‖c‖ * max M 0, A, fun τ hτ ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left ((hMA τ hτ).trans (le_max_left M 0)) (norm_nonneg c)

private lemma frickeMatrix3_mul_inv_scaleGL :
    frickeMatrix3 * (TauCeti.scaleGL 3)⁻¹ = (ModularGroup.S : GL (Fin 2) ℝ) := by
  ext i j
  have hfr : (frickeMatrix3 : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 3, 0] := by
    rw [frickeMatrix3_def]
    exact TauCeti.coe_frickeGL
  have hsc : (((TauCeti.scaleGL 3)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(3 : ℝ)⁻¹, 0; 0, 1] :=
    TauCeti.coe_inv_scaleGL
  have hS : ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![(0 : ℝ), -1; 1, 0] := by
    change (ModularGroup.S : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) =
      !![(0 : ℝ), -1; 1, 0]
    rw [ModularGroup.coe_S]
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [Units.val_mul]
  change ((frickeMatrix3 : Matrix (Fin 2) (Fin 2) ℝ) *
      (((TauCeti.scaleGL 3)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)) i j =
      ((ModularGroup.S : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) i j
  rw [hfr, hsc, hS]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma isBoundedAt_cusps_of_gamma0_three {k : ℤ} {F : ℍ → ℂ}
    (hslash : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 → ∃ c : ℂ, F ∣[k] γ = c • F)
    (hInf : UpperHalfPlane.IsBoundedAtImInfty F)
    (hZero : UpperHalfPlane.IsBoundedAtImInfty (frickeW3 k F))
    {c : OnePoint ℝ} (hc : IsCusp c 𝒮ℒ) :
    c.IsBoundedAt F k := by
  rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
  intro γ _
  by_cases h3 : (3 : ℤ) ∣ γ 1 0
  · obtain ⟨u, hu⟩ := hslash γ (CongruenceSubgroup.mem_Gamma0_iff_dvd.mpr h3)
    rw [hu]
    exact isBoundedAtImInfty_smul u hInf
  · set m : ℤ := γ 1 1 * γ 1 0
    set γ₀ : SL(2, ℤ) := γ * ModularGroup.T ^ (-m) * ModularGroup.S⁻¹
    have hγ₀_mem : γ₀ ∈ CongruenceSubgroup.Gamma0 3 := by
      rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
      have hT : ((ModularGroup.T ^ (-m) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          !![1, -m; 0, 1] := ModularGroup.coe_T_zpow (-m)
      have hSinv : ((ModularGroup.S⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
          !![0, 1; -1, 0] := by
        ext i j
        rw [Matrix.SpecialLinearGroup.SL2_inv_expl ModularGroup.S]
        fin_cases i <;> fin_cases j <;> simp [ModularGroup.coe_S]
      have h10 : γ₀ 1 0 = γ 1 1 * (γ 1 0 ^ 2 - 1) := by
        change ((γ * ModularGroup.T ^ (-m) * ModularGroup.S⁻¹ : SL(2, ℤ)) :
          Matrix (Fin 2) (Fin 2) ℤ) 1 0 = _
        rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hT, hSinv]
        simp [Matrix.mul_apply, Fin.sum_univ_two, m]
        ring
      rw [h10]
      have hmod : γ 1 0 % 3 = 1 ∨ γ 1 0 % 3 = 2 := by omega
      have hdvd : (3 : ℤ) ∣ γ 1 0 ^ 2 - 1 := by
        rcases hmod with h | h <;>
          exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, sq, Int.mul_emod, h]; norm_num)
      exact dvd_mul_of_dvd_right hdvd _
    have hfac : γ = γ₀ * ModularGroup.S * ModularGroup.T ^ m := by
      simp [γ₀, mul_assoc]
    obtain ⟨u, hu⟩ := hslash γ₀ hγ₀_mem
    have hdet_inv3 : 0 < (((TauCeti.scaleGL 3)⁻¹ : GL (Fin 2) ℝ).det : ℝ) := by
      rw [map_inv, Units.val_inv_eq_inv_val, inv_pos]
      exact TauCeti.val_det_scaleGL_pos
    have hS : UpperHalfPlane.IsBoundedAtImInfty (F ∣[k] (ModularGroup.S : SL(2, ℤ))) := by
      have hdet3 : ((frickeMatrix3.det : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr frickeMatrix3_det_pos.ne'
      set c₀ : ℂ := ((frickeMatrix3.det : ℝ) : ℂ) ^ ((k : ℂ) / 2 - ((k - 1 : ℤ) : ℂ))
      have hc₀_ne : c₀ ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hdet3)
      have hW3 : F ∣[k] frickeMatrix3 = c₀⁻¹ • frickeW3 k F := by
        ext τ
        have heq := detSlash_eq_slash_of_det_pos (k := k) frickeMatrix3_det_pos F τ
        rw [← frickeW3_def] at heq
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [eq_inv_mul_iff_mul_eq₀ hc₀_ne]
        exact heq.symm
      rw [ModularForm.SL_slash, ← frickeMatrix3_mul_inv_scaleGL, SlashAction.slash_mul, hW3,
        ModularForm.smul_slash, UpperHalfPlane.σ_eq_refl_of_det_pos hdet_inv3,
        ContinuousAlgEquiv.refl_apply]
      have hsc10 : (((TauCeti.scaleGL 3)⁻¹ : GL (Fin 2) ℝ)) 1 0 = 0 := by
        rw [TauCeti.coe_inv_scaleGL]
        simp
      exact isBoundedAtImInfty_smul c₀⁻¹ (hZero.slash k hsc10)
    have hT10 : ((ModularGroup.T ^ m : SL(2, ℤ)) : GL (Fin 2) ℝ) 1 0 = 0 := by
      change (((ModularGroup.T ^ m : SL(2, ℤ)) 1 0 : ℤ) : ℝ) = 0
      rw [ModularGroup.coe_T_zpow]
      simp
    have hdetS : 0 < ((ModularGroup.S : GL (Fin 2) ℝ).det : ℝ) := by
      change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.S).det : ℝ)
      simp
    have hdetTm : 0 < (((ModularGroup.T ^ m : SL(2, ℤ)) : GL (Fin 2) ℝ).det : ℝ) := by
      change 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ m)).det : ℝ)
      simp
    rw [hfac, SlashAction.slash_mul, SlashAction.slash_mul, hu,
      ModularForm.SL_slash (u • F) ModularGroup.S, ModularForm.smul_slash,
      UpperHalfPlane.σ_eq_refl_of_det_pos hdetS, ContinuousAlgEquiv.refl_apply,
      ← ModularForm.SL_slash F ModularGroup.S,
      ModularForm.SL_slash (u • (F ∣[k] ModularGroup.S)) (ModularGroup.T ^ m),
      ModularForm.smul_slash,
      UpperHalfPlane.σ_eq_refl_of_det_pos hdetTm, ContinuousAlgEquiv.refl_apply]
    exact isBoundedAtImInfty_smul u (hS.slash k hT10)

/-- A holomorphic form in `M₅(Γ₀(3), χ₃)` defines a classical modular form on `Γ₁(3)`. -/
noncomputable def toModularFormGamma1Five (f : WeaklyHolomorphicModularFormGamma0ThreeChi3)
    (hf : f.IsHolomorphic) :
    ModularForm ((CongruenceSubgroup.Gamma1 3).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 5 where
  toFun := f
  slash_action_eq' γ hγ := by
    rcases hγ with ⟨σ, hσ, rfl⟩
    have hσ0 : σ ∈ CongruenceSubgroup.Gamma0 3 := CongruenceSubgroup.Gamma1_in_Gamma0 3 hσ
    have hσ11 : ((σ 1 1 : ℤ) : ZMod 3) = 1 :=
      (CongruenceSubgroup.Gamma1_mem 3 σ).mp hσ |>.2.1
    have hs := f.slash_gamma0' σ hσ0
    rw [detSlash_mapGL, hσ11, MulChar.map_one, one_smul] at hs
    change (f.toFun ∣[5] (σ : GL (Fin 2) ℝ)) = f.toFun
    rw [← ModularForm.SL_slash]
    exact hs
  holo' := f.mdifferentiable'
  bdd_at_cusps' {c} hc := by
    have hcSL : IsCusp c 𝒮ℒ :=
      (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z gamma1Three).mp hc
    have hInf : UpperHalfPlane.IsBoundedAtImInfty (f : ℍ → ℂ) :=
      isBoundedAtImInfty_of_hasLaurentExpansion
        ((hasLaurentExpansion_def _ _).mpr f.hasSum_infty')
        ((f.isHolomorphic_def.mp hf).1)
    have hZero : UpperHalfPlane.IsBoundedAtImInfty (frickeW3 5 (f : ℍ → ℂ)) :=
      isBoundedAtImInfty_of_hasLaurentExpansion
        ((hasLaurentExpansion_def _ _).mpr f.hasSum_zero')
        ((f.isHolomorphicAtZero_def).mp (f.isHolomorphic_def.mp hf).2)
    refine isBoundedAt_cusps_of_gamma0_three ?_ hInf hZero hcSL
    intro γ hγ
    exact ⟨chi3 (γ 1 1 : ZMod 3), by rw [← detSlash_mapGL]; exact f.slash_gamma0' γ hγ⟩

/-- Pointwise evaluation of `toModularFormGamma1Five`. -/
@[simp]
theorem toModularFormGamma1Five_apply (f : WeaklyHolomorphicModularFormGamma0ThreeChi3)
    (hf : f.IsHolomorphic) (τ : ℍ) :
    toModularFormGamma1Five f hf τ = f τ := by
  rw [toModularFormGamma1Five]
  rfl

/-- The `q`-expansion of `toModularFormGamma1Five f hf` at `∞` agrees with `f.qExpansionInfty`. -/
theorem qExpansion_toModularFormGamma1Five (f : WeaklyHolomorphicModularFormGamma0ThreeChi3)
    (hf : f.IsHolomorphic) :
    ((UpperHalfPlane.qExpansion 1 (toModularFormGamma1Five f hf) : PowerSeries ℂ) : ℂ⸨X⸩) =
      f.qExpansionInfty := by
  set F := toModularFormGamma1Five f hf
  have hT : detSlash 5 (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) (F : ℍ → ℂ) =
      (F : ℍ → ℂ) := by
    rw [detSlash_mapGL]
    exact F.slash_action_eq' (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)
      ⟨ModularGroup.T, by
        rw [← zpow_one ModularGroup.T]
        exact CongruenceSubgroup.T_zpow_mem_Gamma1 3 1, rfl⟩
  have hper : Function.Periodic ((F : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
    periodic_one_of_slash_T hT
  have hbdd : UpperHalfPlane.IsBoundedAtImInfty (F : ℍ → ℂ) :=
    (OnePoint.isBoundedAt_infty_iff.mp
      (F.bdd_at_cusps' (TauCeti.Subgroup.isCusp_infty_of_finiteRelIndex)))
  have hL1 := hasLaurentExpansion_of_qExpansion hper F.holo' hbdd
  have hL2 : HasLaurentExpansion f.qExpansionInfty (F : ℍ → ℂ) := by
    have hfun : (F : ℍ → ℂ) = (f : ℍ → ℂ) := funext fun τ ↦ toModularFormGamma1Five_apply f hf τ
    rw [hfun]
    exact (hasLaurentExpansion_def _ _).mpr f.hasSum_infty'
  exact hasLaurentExpansion_unique hL1 hL2

/-! ### 2. Weight-Five Basis `M₅(Γ₀(3), χ₃) = Span{C, t C}` and Linear Independence -/

private lemma coeff_mul_of_lt_zero' (A B : ℂ⸨X⸩)
    (hA : ∀ m : ℤ, m < 0 → A.coeff m = 0) (hB : ∀ m : ℤ, m < 0 → B.coeff m = 0)
    {n : ℤ} (hn : n < 0) :
    (A * B).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases hx1 : x.1 < 0
  · rw [hA x.1 hx1, zero_mul]
  · rw [hB x.2 (by omega), mul_zero]

private lemma coeff_tLaurent_mul_of_le_zero' (A : ℂ⸨X⸩)
    (hA : ∀ m : ℤ, m < 0 → A.coeff m = 0) {n : ℤ} (hn : n ≤ 0) :
    (tLaurent ℂ * A).coeff n = 0 := by
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  rw [Finset.mem_antidiagonal] at hx
  by_cases hx1 : x.1 ≤ 0
  · rw [coeff_tLaurent_of_le_zero ℂ hx1, zero_mul]
  · rw [hA x.2 (by omega), mul_zero]

private lemma coeff_hLaurent_of_lt_zero' {n : ℤ} (hn : n < 0) :
    (hLaurent ℂ).coeff n = 0 := by
  rw [hLaurent_def]
  exact coeff_ofPowerSeries_of_lt_zero ℂ _ hn

private lemma coeff_eulerProductSeries_zero :
    (ModularForm.eulerProductSeries ℤ).coeff 0 = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, ModularForm.constantCoeff_eulerProductSeries]

private lemma coeff_eulerProductSeries_one :
    (ModularForm.eulerProductSeries ℤ).coeff 1 = -1 := by
  rw [ModularForm.coeff_eulerProductSeries_eq_finset (M := 2) (by decide)]
  have hp : ∏ n ∈ Finset.range 2, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; simp
  rw [hp, PowerSeries.coeff_mul,
    show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} from
      by decide]
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]

private lemma coeff_eulerProductSeries_two :
    (ModularForm.eulerProductSeries ℤ).coeff 2 = -1 := by
  rw [ModularForm.coeff_eulerProductSeries_eq_finset (M := 2) (by decide)]
  have hp : ∏ n ∈ Finset.range 2, (1 - PowerSeries.X ^ (n + 1) : PowerSeries ℤ) =
      (1 - PowerSeries.X) * (1 - PowerSeries.X ^ 2) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; simp
  rw [hp, PowerSeries.coeff_mul,
    show (Finset.HasAntidiagonal.antidiagonal 2 : Finset (ℕ × ℕ)) =
      {(0, 2), (1, 1), (2, 0)} from by decide]
  simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]

private lemma powerSeries_pow_coeff_0_1_2 (A : PowerSeries ℤ) (h0 : A.coeff 0 = 1) (n : ℕ) :
    (A ^ n).coeff 0 = 1 ∧ (A ^ n).coeff 1 = (n : ℤ) * A.coeff 1 ∧
      2 * (A ^ n).coeff 2 = 2 * (n : ℤ) * A.coeff 2 + (n : ℤ) * ((n : ℤ) - 1) * A.coeff 1 ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    have hc0 : (A ^ (n + 1)).coeff 0 = 1 := by
      rw [pow_succ, PowerSeries.coeff_mul,
        show (Finset.HasAntidiagonal.antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} from by decide]
      simp [ih0, h0]
    have hc1 : (A ^ (n + 1)).coeff 1 = ((n + 1 : ℕ) : ℤ) * A.coeff 1 := by
      rw [pow_succ, PowerSeries.coeff_mul,
        show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) =
          {(0, 1), (1, 0)} from by decide]
      simp [ih0, ih1, h0]
      ring
    have hc2_mul : (A ^ (n + 1)).coeff 2 =
        (A ^ n).coeff 2 + (n : ℤ) * A.coeff 1 ^ 2 + A.coeff 2 := by
      rw [pow_succ, PowerSeries.coeff_mul,
        show (Finset.HasAntidiagonal.antidiagonal 2 : Finset (ℕ × ℕ)) =
          {(0, 2), (1, 1), (2, 0)} from by decide]
      simp [ih0, ih1, h0]
      ring
    refine ⟨hc0, hc1, ?_⟩
    calc 2 * (A ^ (n + 1)).coeff 2
        = 2 * (A ^ n).coeff 2 + 2 * ((n : ℤ) * A.coeff 1 ^ 2 + A.coeff 2) := by
          rw [hc2_mul]; ring
      _ = 2 * ((n + 1 : ℕ) : ℤ) * A.coeff 2 +
          ((n + 1 : ℕ) : ℤ) * (((n + 1 : ℕ) : ℤ) - 1) * A.coeff 1 ^ 2 := by
          rw [ih2]; push_cast; ring

private lemma eulerUnit1_coeffs :
    let u1 := ModularForm.eulerProductUnit 1 one_ne_zero
    u1.val.coeff 0 = 1 ∧ u1.val.coeff 1 = -1 ∧ u1.val.coeff 2 = -1 ∧
      (u1⁻¹).val.coeff 0 = 1 ∧ (u1⁻¹).val.coeff 1 = 1 ∧ (u1⁻¹).val.coeff 2 = 2 := by
  intro u1
  have hu1_val : u1.val = ModularForm.eulerProductSeries ℤ := by
    simp [u1, ModularForm.eulerProductUnit_val, PowerSeries.expand_one]
  have hu1_0 : u1.val.coeff 0 = 1 := hu1_val ▸ coeff_eulerProductSeries_zero
  have hu1_1 : u1.val.coeff 1 = -1 := hu1_val ▸ coeff_eulerProductSeries_one
  have hu1_2 : u1.val.coeff 2 = -1 := hu1_val ▸ coeff_eulerProductSeries_two
  have hinv_mul : u1.val * (u1⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv0 : (u1⁻¹).val.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hinv_mul
    rw [PowerSeries.coeff_mul,
      show (Finset.HasAntidiagonal.antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} from by decide,
      PowerSeries.coeff_zero_eq_constantCoeff, map_one] at h
    simpa [hu1_0, PowerSeries.coeff_zero_eq_constantCoeff] using h
  have hinv1 : (u1⁻¹).val.coeff 1 = 1 := by
    have h := congrArg (PowerSeries.coeff 1) hinv_mul
    rw [PowerSeries.coeff_mul,
      show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) =
        {(0, 1), (1, 0)} from by decide,
      PowerSeries.coeff_one] at h
    simp [hu1_0, hu1_1, hinv0] at h
    omega
  have hinv2 : (u1⁻¹).val.coeff 2 = 2 := by
    have h := congrArg (PowerSeries.coeff 2) hinv_mul
    rw [PowerSeries.coeff_mul,
      show (Finset.HasAntidiagonal.antidiagonal 2 : Finset (ℕ × ℕ)) =
        {(0, 2), (1, 1), (2, 0)} from by decide,
      PowerSeries.coeff_one] at h
    simp [hu1_0, hu1_1, hu1_2, hinv0, hinv1] at h
    omega
  exact ⟨hu1_0, hu1_1, hu1_2, hinv0, hinv1, hinv2⟩

private lemma eulerUnit3_coeffs :
    let u3 := ModularForm.eulerProductUnit 3 (by decide)
    u3.val.coeff 0 = 1 ∧ u3.val.coeff 1 = 0 ∧ u3.val.coeff 2 = 0 ∧
      (u3⁻¹).val.coeff 0 = 1 ∧ (u3⁻¹).val.coeff 1 = 0 ∧ (u3⁻¹).val.coeff 2 = 0 := by
  intro u3
  have hu3_val : u3.val = PowerSeries.expand 3 (by decide) (ModularForm.eulerProductSeries ℤ) :=
    ModularForm.eulerProductUnit_val 3 (by decide)
  have hu3_0 : u3.val.coeff 0 = 1 := by
    rw [hu3_val, PowerSeries.coeff_expand]; simp [coeff_eulerProductSeries_zero]
  have hu3_1 : u3.val.coeff 1 = 0 := by
    rw [hu3_val, PowerSeries.coeff_expand]; simp
  have hu3_2 : u3.val.coeff 2 = 0 := by
    rw [hu3_val, PowerSeries.coeff_expand]; simp
  have hinv3_mul : u3.val * (u3⁻¹).val = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv3_0 : (u3⁻¹).val.coeff 0 = 1 := by
    have h := congrArg (PowerSeries.coeff 0) hinv3_mul
    rw [PowerSeries.coeff_mul,
      show (Finset.HasAntidiagonal.antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} from by decide,
      PowerSeries.coeff_zero_eq_constantCoeff, map_one] at h
    simpa [hu3_0, PowerSeries.coeff_zero_eq_constantCoeff] using h
  have hinv3_1 : (u3⁻¹).val.coeff 1 = 0 := by
    have h := congrArg (PowerSeries.coeff 1) hinv3_mul
    rw [PowerSeries.coeff_mul,
      show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) =
        {(0, 1), (1, 0)} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton, PowerSeries.coeff_one] at h
    simp only [one_ne_zero, ↓reduceIte, hu3_0, hu3_1, hinv3_0, one_mul, zero_mul, add_zero] at h
    exact h
  have hinv3_2 : (u3⁻¹).val.coeff 2 = 0 := by
    have h := congrArg (PowerSeries.coeff 2) hinv3_mul
    rw [PowerSeries.coeff_mul,
      show (Finset.HasAntidiagonal.antidiagonal 2 : Finset (ℕ × ℕ)) =
        {(0, 2), (1, 1), (2, 0)} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      PowerSeries.coeff_one] at h
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, hu3_0, hu3_1, hu3_2, hinv3_0, hinv3_1,
      one_mul, mul_zero, zero_mul, add_zero] at h
    exact h
  exact ⟨hu3_0, hu3_1, hu3_2, hinv3_0, hinv3_1, hinv3_2⟩

private lemma tSeries_eq_X_mul :
    let u1 := ModularForm.eulerProductUnit 1 one_ne_zero
    let u3 := ModularForm.eulerProductUnit 3 (by decide)
    tSeries = PowerSeries.X * (((u1⁻¹).val ^ 12) * (u3.val ^ 12)) := by
  intro u1 u3
  rw [tSeries_def, ModularForm.etaQuotientSeries_def, pow_one]
  have h3div : (3 : ℕ).divisors.attach = {⟨1, by decide⟩, ⟨3, by decide⟩} := by decide
  rw [h3div, Finset.prod_pair (by decide)]
  congr 1
  simp only [expT_def]
  have h12 : (-12 : ℤ) = -((12 : ℕ) : ℤ) := rfl
  have hp12 : (12 : ℤ) = ((12 : ℕ) : ℤ) := rfl
  change (u1 ^ (-12 : ℤ) : (PowerSeries ℤ)ˣ).val * (u3 ^ (12 : ℤ) : (PowerSeries ℤ)ˣ).val = _
  rw [h12, hp12, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

private lemma tSeries_coeff_two : tSeries.coeff 2 = 12 := by
  let u1 := ModularForm.eulerProductUnit 1 one_ne_zero
  let u3 := ModularForm.eulerProductUnit 3 (by decide)
  obtain ⟨_, _, _, hinv0, hinv1, _⟩ := eulerUnit1_coeffs
  obtain ⟨hu3_0, hu3_1, _, _, _, _⟩ := eulerUnit3_coeffs
  have hpow1_0 : ((u1⁻¹).val ^ 12).coeff 0 = 1 := (powerSeries_pow_coeff_0_1_2 _ hinv0 12).1
  have hpow1_1 : ((u1⁻¹).val ^ 12).coeff 1 = 12 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hinv0 12).2.1
    rw [hinv1] at h; simpa using h
  have hpow3_0 : (u3.val ^ 12).coeff 0 = 1 := (powerSeries_pow_coeff_0_1_2 _ hu3_0 12).1
  have hpow3_1 : (u3.val ^ 12).coeff 1 = 0 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hu3_0 12).2.1
    rw [hu3_1] at h; simpa using h
  rw [tSeries_eq_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
    show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) =
      {(0, 1), (1, 0)} from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton,
    hpow1_0, hpow1_1, hpow3_0, hpow3_1]
  norm_num

private lemma tSeries_coeff_three : tSeries.coeff 3 = 90 := by
  let u1 := ModularForm.eulerProductUnit 1 one_ne_zero
  let u3 := ModularForm.eulerProductUnit 3 (by decide)
  obtain ⟨_, _, _, hinv0, hinv1, hinv2⟩ := eulerUnit1_coeffs
  obtain ⟨hu3_0, hu3_1, hu3_2, _, _, _⟩ := eulerUnit3_coeffs
  have hpow1_0 : ((u1⁻¹).val ^ 12).coeff 0 = 1 := (powerSeries_pow_coeff_0_1_2 _ hinv0 12).1
  have hpow1_1 : ((u1⁻¹).val ^ 12).coeff 1 = 12 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hinv0 12).2.1
    rw [hinv1] at h; simpa using h
  have hpow1_2 : ((u1⁻¹).val ^ 12).coeff 2 = 90 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hinv0 12).2.2
    dsimp only [u1]; rw [hinv1, hinv2] at h; norm_num at h; linarith
  have hpow3_0 : (u3.val ^ 12).coeff 0 = 1 := (powerSeries_pow_coeff_0_1_2 _ hu3_0 12).1
  have hpow3_1 : (u3.val ^ 12).coeff 1 = 0 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hu3_0 12).2.1
    rw [hu3_1] at h; simpa using h
  have hpow3_2 : (u3.val ^ 12).coeff 2 = 0 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hu3_0 12).2.2
    rw [hu3_1, hu3_2] at h; linarith
  rw [tSeries_eq_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mul,
    show (Finset.HasAntidiagonal.antidiagonal 2 : Finset (ℕ × ℕ)) =
      {(0, 2), (1, 1), (2, 0)} from by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    hpow1_0, hpow1_1, hpow1_2, hpow3_0, hpow3_1, hpow3_2]
  norm_num

private lemma thetaSeriesQ_coeff_one_two :
    thetaSeriesQ.coeff 1 = -9 ∧ thetaSeriesQ.coeff 2 = 27 := by
  let u1 := ModularForm.eulerProductUnit 1 one_ne_zero
  let u3 := ModularForm.eulerProductUnit 3 (by decide)
  obtain ⟨hu1_0, hu1_1, hu1_2, _, _, _⟩ := eulerUnit1_coeffs
  obtain ⟨_, _, _, hinv3_0, hinv3_1, hinv3_2⟩ := eulerUnit3_coeffs
  have hpow1_0 : (u1.val ^ 9).coeff 0 = 1 := (powerSeries_pow_coeff_0_1_2 _ hu1_0 9).1
  have hpow1_1 : (u1.val ^ 9).coeff 1 = -9 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hu1_0 9).2.1
    rw [hu1_1] at h; simpa using h
  have hpow1_2 : (u1.val ^ 9).coeff 2 = 27 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hu1_0 9).2.2
    dsimp only [u1]; rw [hu1_1, hu1_2] at h; norm_num at h; linarith
  have hpow3_0 : ((u3⁻¹).val ^ 3).coeff 0 = 1 := (powerSeries_pow_coeff_0_1_2 _ hinv3_0 3).1
  have hpow3_1 : ((u3⁻¹).val ^ 3).coeff 1 = 0 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hinv3_0 3).2.1
    rw [hinv3_1] at h; simpa using h
  have hpow3_2 : ((u3⁻¹).val ^ 3).coeff 2 = 0 := by
    have h := (powerSeries_pow_coeff_0_1_2 _ hinv3_0 3).2.2
    rw [hinv3_1, hinv3_2] at h; linarith
  have hth : thetaSeriesQ = (u1.val ^ 9) * ((u3⁻¹).val ^ 3) := by
    rw [thetaSeriesQ_def, ModularForm.etaQuotientSeries_def, pow_zero, one_mul]
    have h3div : (3 : ℕ).divisors.attach = {⟨1, by decide⟩, ⟨3, by decide⟩} := by decide
    rw [h3div, Finset.prod_pair (by decide)]
    simp only [expTheta_def]
    have hp9 : (9 : ℤ) = ((9 : ℕ) : ℤ) := rfl
    have hn3 : (-3 : ℤ) = -((3 : ℕ) : ℤ) := rfl
    change (u1 ^ (9 : ℤ) : (PowerSeries ℤ)ˣ).val * (u3 ^ (-3 : ℤ) : (PowerSeries ℤ)ˣ).val = _
    rw [hp9, hn3, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]
  refine ⟨?_, ?_⟩
  · rw [hth, PowerSeries.coeff_mul,
      show (Finset.HasAntidiagonal.antidiagonal 1 : Finset (ℕ × ℕ)) =
        {(0, 1), (1, 0)} from by decide,
      Finset.sum_insert (by decide), Finset.sum_singleton,
      hpow1_0, hpow1_1, hpow3_0, hpow3_1]
    norm_num
  · rw [hth, PowerSeries.coeff_mul,
      show (Finset.HasAntidiagonal.antidiagonal 2 : Finset (ℕ × ℕ)) =
        {(0, 2), (1, 1), (2, 0)} from by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hpow1_0, hpow1_1, hpow1_2, hpow3_0, hpow3_1, hpow3_2]
    norm_num

private lemma tLaurent_mul_cLaurent_eq (R : Type*) [Field R] :
    tLaurent R * cLaurent R = thetaLaurent R * laurentD R (tLaurent R) := by
  have ht_ne : tLaurent R ≠ 0 := by
    intro h
    have h1 := congrArg (fun f : R⸨X⸩ ↦ f.coeff 1) h
    rw [coeff_tLaurent_one, HahnSeries.coeff_zero] at h1
    exact one_ne_zero h1
  rw [cLaurent_def]
  calc tLaurent R * (thetaLaurent R * (laurentD R (tLaurent R) / tLaurent R))
      = thetaLaurent R * (laurentD R (tLaurent R) * (tLaurent R / tLaurent R)) := by ring
    _ = thetaLaurent R * laurentD R (tLaurent R) := by rw [div_self ht_ne, mul_one]

private lemma coeff_tLaurent_mul_cLaurent_small :
    (tLaurent ℂ * cLaurent ℂ).coeff 0 = 0 ∧
      (tLaurent ℂ * cLaurent ℂ).coeff 1 = 1 ∧
      (tLaurent ℂ * cLaurent ℂ).coeff 2 = 15 ∧
      (tLaurent ℂ * cLaurent ℂ).coeff 3 = 81 := by
  have hmul : tLaurent ℂ * cLaurent ℂ = thetaLaurent ℂ * laurentD ℂ (tLaurent ℂ) :=
    tLaurent_mul_cLaurent_eq ℂ
  have hcoeff_nn : ∀ {A B : ℂ⸨X⸩} (n : ℕ),
      (∀ m : ℤ, m < 0 → A.coeff m = 0) → (∀ m : ℤ, m < 0 → B.coeff m = 0) →
      (A * B).coeff (n : ℤ) = ∑ k ∈ Finset.range (n + 1), A.coeff k * B.coeff (n - k : ℤ) := by
    intro A B n hA hB
    rw [HahnSeries.coeff_mul]
    have hsub : Finset.antidiagonal A.isPWO_support' B.isPWO_support' (n : ℤ) ⊆
        (Finset.range (n + 1)).image (fun k : ℕ ↦ ((k : ℤ), (n : ℤ) - k)) := by
      intro x hx
      rw [Finset.mem_antidiagonal] at hx
      have hx1 : 0 ≤ x.1 := by
        by_contra hlt
        exact hx.1 (by simpa using hA x.1 (not_le.mp hlt))
      have hx2 : 0 ≤ x.2 := by
        by_contra hlt
        exact hx.2.1 (by simpa using hB x.2 (not_le.mp hlt))
      obtain ⟨k, hk⟩ : ∃ k : ℕ, x.1 = (k : ℤ) := ⟨x.1.toNat, (Int.toNat_of_nonneg hx1).symm⟩
      rw [Finset.mem_image]
      refine ⟨k, Finset.mem_range.mpr (by omega), Prod.ext hk.symm (by omega)⟩
    rw [← Finset.sum_image (f := fun x : ℤ × ℤ ↦ A.coeff x.1 * B.coeff x.2)
      (g := fun k : ℕ ↦ ((k : ℤ), (n : ℤ) - k))
      fun a _ b _ h ↦ Int.ofNat.inj (Prod.mk.inj h).1]
    refine Finset.sum_subset hsub fun x hx hnot ↦ ?_
    rw [Finset.mem_image] at hx
    rcases hx with ⟨k, _, rfl⟩
    rw [Finset.mem_antidiagonal] at hnot
    by_cases h1 : A.coeff k = 0
    · simp [h1]
    · have h2 : B.coeff ((n : ℤ) - k) = 0 := by
        by_contra h2
        exact hnot ⟨h1, h2, by ring⟩
      simp [h2]
  have hth_lt : ∀ m : ℤ, m < 0 → (thetaLaurent ℂ).coeff m = 0 :=
    fun m hm ↦ coeff_thetaLaurent_of_lt_zero ℂ hm
  have hdt_lt : ∀ m : ℤ, m < 0 → (laurentD ℂ (tLaurent ℂ)).coeff m = 0 := by
    intro m hm
    rw [coeff_laurentD, coeff_tLaurent_of_le_zero ℂ hm.le, smul_zero]
  have hth0 : (thetaLaurent ℂ).coeff 0 = 1 := coeff_thetaLaurent_zero ℂ
  have hth1 : (thetaLaurent ℂ).coeff 1 = -9 := by
    rw [thetaLaurent_def, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, coeff_ofPowerSeries_natCast,
      PowerSeries.coeff_map, thetaSeriesQ_coeff_one_two.1]
    norm_num
  have hth2 : (thetaLaurent ℂ).coeff 2 = 27 := by
    rw [thetaLaurent_def, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, coeff_ofPowerSeries_natCast,
      PowerSeries.coeff_map, thetaSeriesQ_coeff_one_two.2]
    norm_num
  have ht0 : (tLaurent ℂ).coeff 0 = 0 := coeff_tLaurent_of_le_zero ℂ le_rfl
  have ht1 : (tLaurent ℂ).coeff 1 = 1 := coeff_tLaurent_one ℂ
  have ht2 : (tLaurent ℂ).coeff 2 = 12 := by
    rw [tLaurent_def, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, coeff_ofPowerSeries_natCast,
      PowerSeries.coeff_map, tSeries_coeff_two]
    norm_num
  have ht3 : (tLaurent ℂ).coeff 3 = 90 := by
    rw [tLaurent_def, show (3 : ℤ) = ((3 : ℕ) : ℤ) from rfl, coeff_ofPowerSeries_natCast,
      PowerSeries.coeff_map, tSeries_coeff_three]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmul]
    change (thetaLaurent ℂ * laurentD ℂ (tLaurent ℂ)).coeff ((0 : ℕ) : ℤ) = 0
    rw [hcoeff_nn 0 hth_lt hdt_lt]
    simp [ht0]
  · rw [hmul]
    change (thetaLaurent ℂ * laurentD ℂ (tLaurent ℂ)).coeff ((1 : ℕ) : ℤ) = 1
    rw [hcoeff_nn 1 hth_lt hdt_lt]
    simp [Finset.sum_range_succ, hth0, ht0, ht1]
  · rw [hmul]
    change (thetaLaurent ℂ * laurentD ℂ (tLaurent ℂ)).coeff ((2 : ℕ) : ℤ) = 15
    rw [hcoeff_nn 2 hth_lt hdt_lt]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, coeff_laurentD]
    rw [show (2 : ℤ) - 1 = 1 by ring, show (2 : ℤ) - 2 = 0 by ring, hth0, hth1, ht0, ht1, ht2]
    norm_num
  · rw [hmul]
    change (thetaLaurent ℂ * laurentD ℂ (tLaurent ℂ)).coeff ((3 : ℕ) : ℤ) = 81
    rw [hcoeff_nn 3 hth_lt hdt_lt]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, coeff_laurentD]
    rw [show (3 : ℤ) - 1 = 2 by ring, show (3 : ℤ) - 2 = 1 by ring, show (3 : ℤ) - 3 = 0 by ring,
      hth0, hth1, hth2, ht0, ht1, ht2, ht3]
    norm_num

/-- `t C` is holomorphic at both cusps `∞` and `0`. -/
theorem tMulFormCMF_isHolomorphic : tMulFormCMF.IsHolomorphic := by
  rw [WeaklyHolomorphicModularFormGamma0ThreeChi3.isHolomorphic_def]
  refine ⟨fun n hn ↦ ?_, tMulFormCMF_isHolomorphicAtZero⟩
  rw [tMulFormCMF_qExpansionInfty]
  exact coeff_tLaurent_mul_of_le_zero' (cLaurent ℂ)
    (fun m hm ↦ coeff_cLaurent_of_lt_zero ℂ hm) hn.le

/-- As a modular form on `Γ₁(3)` of weight `5`, `t C` equals `E_{5,χ₃,χ₀}`. -/
theorem toModularFormGamma1Five_tMulFormCMF_eq :
    toModularFormGamma1Five tMulFormCMF tMulFormCMF_isHolomorphic = eisenstein5Chi3Chi0 := by
  have hpar : chi3 (-1 : ZMod 3) * (1 : DirichletCharacter ℂ 1) (-1) = (-1 : ℂ) ^ (5 : ℤ) := by
    have h1 : (1 : DirichletCharacter ℂ 1) (-1) = 1 := by
      rw [Subsingleton.elim (-1 : ZMod 1) 1, map_one]
    rw [chi3_neg_one, h1]
    norm_num
  have hprim : (1 : DirichletCharacter ℂ 1).IsPrimitive :=
    DirichletCharacter.isPrimitive_one_level_one
  have heis0 : (UpperHalfPlane.qExpansion 1 eisenstein5Chi3Chi0).coeff 0 = 0 := by
    rw [eisenstein5Chi3Chi0_def,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff_zero
        chi3 (1 : DirichletCharacter ℂ 1) (by decide : (3 : ℤ) ≤ ((5 : ℕ) : ℤ))
        (by decide : 3 * 1 ∣ 3) hpar hprim]
    simp
  have heis1 : (UpperHalfPlane.qExpansion 1 eisenstein5Chi3Chi0).coeff 1 = 1 := by
    rw [eisenstein5Chi3Chi0_def]
    exact TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff_one
      chi3 (1 : DirichletCharacter ℂ 1) (by decide : (3 : ℤ) ≤ ((5 : ℕ) : ℤ))
      (by decide : 3 * 1 ∣ 3) hpar hprim
  have heis2 : (UpperHalfPlane.qExpansion 1 eisenstein5Chi3Chi0).coeff 2 = 15 := by
    rw [eisenstein5Chi3Chi0_def,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff
        chi3 (1 : DirichletCharacter ℂ 1) (by decide : (3 : ℤ) ≤ ((5 : ℕ) : ℤ))
        (by decide : 3 * 1 ∣ 3) hpar hprim (by decide : (2 : ℕ) ≠ 0),
      DirichletCharacter.twistedDivisorSum_apply]
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
    rw [hdiv2, Finset.sum_pair (by decide)]
    have hchi2 : chi3 (2 : ZMod 3) = -1 := by simpa using chi3_natCast 2
    have hchi1 : chi3 (1 : ZMod 3) = 1 := by simp
    simp [hchi2, hchi1]
    norm_num
  have heis3 : (UpperHalfPlane.qExpansion 1 eisenstein5Chi3Chi0).coeff 3 = 81 := by
    rw [eisenstein5Chi3Chi0_def,
      TauCeti.EisensteinSeries.qExpansion_normalizedCharEisensteinSeriesMF_coeff
        chi3 (1 : DirichletCharacter ℂ 1) (by decide : (3 : ℤ) ≤ ((5 : ℕ) : ℤ))
        (by decide : 3 * 1 ∣ 3) hpar hprim (by decide : (3 : ℕ) ≠ 0),
      DirichletCharacter.twistedDivisorSum_apply]
    have hdiv3 : (3 : ℕ).divisors = {1, 3} := by decide
    rw [hdiv3, Finset.sum_pair (by decide)]
    have hchi3 : chi3 (3 : ZMod 3) = 0 := by
      rw [show (3 : ZMod 3) = ((3 : ℕ) : ZMod 3) from rfl, chi3_natCast]; simp [chi3Int_def]
    have hchi1 : chi3 (1 : ZMod 3) = 1 := by simp
    simp [hchi3, hchi1]
    norm_num
  have htc : ∀ i : ℕ,
      (UpperHalfPlane.qExpansion 1
        (toModularFormGamma1Five tMulFormCMF tMulFormCMF_isHolomorphic)).coeff i =
        (tLaurent ℂ * cLaurent ℂ).coeff (i : ℤ) := by
    intro i
    have hq := congrArg (fun L : ℂ⸨X⸩ ↦ L.coeff (i : ℤ))
      (qExpansion_toModularFormGamma1Five tMulFormCMF tMulFormCMF_isHolomorphic)
    rw [coeff_ofPowerSeries_natCast, tMulFormCMF_qExpansionInfty] at hq
    exact hq
  rw [← sub_eq_zero]
  refine ModularForm.sturm_bound_finiteIndex_SL2Z
    (toModularFormGamma1Five tMulFormCMF tMulFormCMF_isHolomorphic - eisenstein5Chi3Chi0) ?_
  rw [CongruenceSubgroup.strictWidthInfty_Gamma1, gamma1_three_index]
  have hlt : ((5 * (8 : ℕ) : ℤ).toNat / 12 : ℕ) < 4 := by decide
  refine lt_of_lt_of_le (by exact_mod_cast hlt) (PowerSeries.nat_le_order _ 4 fun i hi ↦ ?_)
  rw [FunLike.coe_sub, ModularForm.qExpansion_sub one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map 3) _ eisenstein5Chi3Chi0, map_sub, sub_eq_zero, htc]
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · change (tLaurent ℂ * cLaurent ℂ).coeff 0 =
      (UpperHalfPlane.qExpansion 1 eisenstein5Chi3Chi0).coeff 0
    rw [coeff_tLaurent_mul_cLaurent_small.1, heis0]
  · change (tLaurent ℂ * cLaurent ℂ).coeff 1 =
      (UpperHalfPlane.qExpansion 1 eisenstein5Chi3Chi0).coeff 1
    rw [coeff_tLaurent_mul_cLaurent_small.2.1, heis1]
  · change (tLaurent ℂ * cLaurent ℂ).coeff 2 =
      (UpperHalfPlane.qExpansion 1 eisenstein5Chi3Chi0).coeff 2
    rw [coeff_tLaurent_mul_cLaurent_small.2.2.1, heis2]
  · change (tLaurent ℂ * cLaurent ℂ).coeff 3 =
      (UpperHalfPlane.qExpansion 1 eisenstein5Chi3Chi0).coeff 3
    rw [coeff_tLaurent_mul_cLaurent_small.2.2.2, heis3]

/-- Proposition 4.2 (second identity): `t(τ) C(τ) = E_{5,χ₃,χ₀}(τ)` on `ℍ`. -/
theorem tMulFormCMF_eq_eisenstein5Chi3Chi0 (τ : ℍ) :
    tMulFormCMF τ = eisenstein5Chi3Chi0 τ := by
  rw [← toModularFormGamma1Five_apply tMulFormCMF tMulFormCMF_isHolomorphic τ,
    toModularFormGamma1Five_tMulFormCMF_eq]

private lemma coeff_inv_thetaLaurent_of_lt_zero {n : ℤ} (hn : n < 0) :
    ((thetaLaurent ℂ)⁻¹).coeff n = 0 := by
  set I : ℂ⸨X⸩ := (thetaLaurent ℂ)⁻¹
  have hth_ne : thetaLaurent ℂ ≠ 0 := by
    intro h
    have h0 := congrArg (fun L : ℂ⸨X⸩ ↦ L.coeff 0) h
    rw [coeff_thetaLaurent_zero, HahnSeries.coeff_zero] at h0
    exact one_ne_zero h0
  have hmul : thetaLaurent ℂ * I = 1 := mul_inv_cancel₀ hth_ne
  have hI_ne : I ≠ 0 := by
    intro h
    rw [h, mul_zero] at hmul
    exact zero_ne_one hmul
  by_contra hnz
  have hord_lt : I.order < 0 := lt_of_le_of_lt (HahnSeries.order_le_of_coeff_ne_zero hnz) hn
  have hprod_ord : (thetaLaurent ℂ * I).coeff I.order = I.coeff I.order := by
    rw [HahnSeries.coeff_mul, Finset.sum_eq_single (0, I.order)]
    · rw [coeff_thetaLaurent_zero, one_mul]
    · intro x hx hne
      rw [Finset.mem_antidiagonal] at hx
      by_cases hx1 : x.1 < 0
      · rw [coeff_thetaLaurent_of_lt_zero ℂ hx1, zero_mul]
      · have hx1_0 : x.1 = 0 := by
          have := HahnSeries.order_le_of_coeff_ne_zero hx.2.1
          omega
        exact absurd (Prod.ext hx1_0 (by omega)) hne
    · intro hnot
      have h0sup : (0 : ℤ) ∈ (thetaLaurent ℂ).support := by
        rw [HahnSeries.mem_support, coeff_thetaLaurent_zero]; exact one_ne_zero
      have hIsup : I.order ∈ I.support := by
        rw [HahnSeries.mem_support]; exact HahnSeries.coeff_order_eq_zero.not.mpr hI_ne
      exact absurd (Finset.mem_antidiagonal.mpr ⟨h0sup, hIsup, zero_add _⟩) hnot
  have h1ord : (1 : ℂ⸨X⸩).coeff I.order = 0 := by
    have hne : I.order ≠ 0 := ne_of_lt hord_lt
    simp [HahnSeries.coeff_one, hne]
  rw [hmul, h1ord] at hprod_ord
  exact HahnSeries.coeff_order_eq_zero.not.mpr hI_ne hprod_ord.symm

/-- Proposition 4.2: every holomorphic form in `M₅(Γ₀(3), χ₃)` belongs to `Span{C, t C}`. -/
theorem holomorphic_mem_span_formC_tMulFormC
    (f : WeaklyHolomorphicModularFormGamma0ThreeChi3) (hf : f.IsHolomorphic) :
    ∃ c₀ c₁ : ℂ,
      (∀ τ : ℍ, f τ = c₀ * formCMF τ + c₁ * tMulFormCMF τ) ∧
        f.qExpansionInfty = c₀ • cLaurent ℂ + c₁ • (tLaurent ℂ * cLaurent ℂ) ∧
        f.qExpansionZero = c₀ • formCMF.qExpansionZero + c₁ • tMulFormCMF.qExpansionZero := by
  set c₀ : ℂ := f.qExpansionInfty.coeff 0
  set c₁ : ℂ := 27 * Complex.I * f.qExpansionZero.coeff 0
  set hFun : ℍ → ℂ := fun τ ↦ f τ - c₀ * formC τ - c₁ * (hauptmodulT τ * formC τ)
  set qFun : ℍ → ℂ := fun τ ↦ hFun τ / weightThreeTheta τ
  have h_hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) hFun := by
    have h1 : hFun = fun τ ↦ f τ - c₀ * formCMF τ - c₁ * tMulFormCMF τ := by
      ext τ; simp [hFun]
    rw [h1]
    exact (f.mdifferentiable'.sub (mdifferentiable_const.mul formCMF.mdifferentiable')).sub
      (mdifferentiable_const.mul tMulFormCMF.mdifferentiable')
  have q_hol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) qFun :=
    h_hol.div weightThreeTheta_mdifferentiable weightThreeTheta_ne_zero
  have h_slash : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
      detSlash 5 (Matrix.SpecialLinearGroup.mapGL ℝ γ) hFun =
        chi3 (γ 1 1 : ZMod 3) • hFun := by
    intro γ hγ
    ext τ
    have h1 : hFun = (f : ℍ → ℂ) - c₀ • formC - c₁ • tMulFormCMF := by
      ext z; simp [hFun, tMulFormCMF_apply]
    rw [h1, detSlash_sub_apply, detSlash_sub_apply, detSlash_smul_apply, detSlash_smul_apply,
      congrFun (f.slash_gamma0' γ hγ) τ, congrFun (formC_slash_gamma0 hγ) τ,
      congrFun (tMulFormCMF.slash_gamma0' γ hγ) τ]
    simp [Pi.smul_apply, smul_eq_mul, tMulFormCMF_apply]
    ring
  have q_slash : ∀ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma0 3 →
      detSlash 2 (Matrix.SpecialLinearGroup.mapGL ℝ γ) qFun = qFun := by
    intro γ hγ
    ext τ
    have hpos : 0 < ((Matrix.SpecialLinearGroup.mapGL ℝ γ).det : ℝ) := by
      simp [Matrix.SpecialLinearGroup.mapGL]
    have h30 : (3 : ℤ) ∣ γ 1 0 := (CongruenceSubgroup.mem_Gamma0_iff_dvd).mp hγ
    have hndvd : ¬ (3 : ℤ) ∣ γ 1 1 := by
      intro hdvd
      have hdet := γ.2
      rw [Matrix.det_fin_two] at hdet
      have h1 : (3 : ℤ) ∣ γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 :=
        dvd_sub (dvd_mul_of_dvd_right hdvd _) (dvd_mul_of_dvd_right h30 _)
      rw [hdet] at h1
      omega
    have hchi_sq : chi3 (γ 1 1 : ZMod 3) ^ 2 = 1 := chi3_sq_of_not_dvd hndvd
    have hchi_ne : chi3 (γ 1 1 : ZMod 3) ≠ 0 := by
      intro hz
      rw [hz] at hchi_sq
      norm_num at hchi_sq
    rw [show (2 : ℤ) = 5 - 3 by ring, detSlash_div_apply hpos,
      congrFun (h_slash γ hγ) τ, congrFun (weightThreeTheta_slash_gamma0 hγ) τ]
    simp only [Pi.smul_apply, smul_eq_mul, qFun]
    field_simp [hchi_ne]
  let hInfty : ℂ⸨X⸩ := f.qExpansionInfty - c₀ • cLaurent ℂ - c₁ • (tLaurent ℂ * cLaurent ℂ)
  have hInfty_exp : HasLaurentExpansion hInfty hFun :=
    (hasLaurentExpansion_sub
      (hasLaurentExpansion_sub ((hasLaurentExpansion_def _ _).mpr f.hasSum_infty')
        (hasLaurentExpansion_smul c₀ hasLaurentExpansion_formC))
      (hasLaurentExpansion_smul c₁
        (hasLaurentExpansion_mul hasLaurentExpansion_hauptmodulT hasLaurentExpansion_formC)))
  have hInfty_le0 : ∀ n : ℤ, n ≤ 0 → hInfty.coeff n = 0 := by
    intro n hn
    simp only [hInfty, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rw [coeff_tLaurent_mul_of_le_zero' (cLaurent ℂ) (fun m hm ↦ coeff_cLaurent_of_lt_zero ℂ hm) hn,
      mul_zero, sub_zero]
    rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [(f.isHolomorphic_def.mp hf).1 n hlt, coeff_cLaurent_of_lt_zero ℂ hlt, mul_zero,
        sub_zero]
    · rw [coeff_cLaurent_zero, mul_one, sub_self]
  let qInfty : ℂ⸨X⸩ := hInfty * (thetaLaurent ℂ)⁻¹
  have qInfty_exp : HasLaurentExpansion qInfty qFun := by
    have hfun_eq : qFun = fun τ ↦ hFun τ * (weightThreeTheta τ)⁻¹ := by
      ext τ; simp [qFun, div_eq_mul_inv]
    rw [hfun_eq]
    exact hasLaurentExpansion_mul hInfty_exp hasLaurentExpansion_inv_weightThreeTheta
  have qInfty_le0 : ∀ n : ℤ, n ≤ 0 → qInfty.coeff n = 0 := by
    intro n hn
    rw [HahnSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [Finset.mem_antidiagonal] at hx
    by_cases hx1 : x.1 ≤ 0
    · rw [hInfty_le0 x.1 hx1, zero_mul]
    · rw [coeff_inv_thetaLaurent_of_lt_zero (by omega), mul_zero]
  have q_bddInf : UpperHalfPlane.IsBoundedAtImInfty qFun :=
    isBoundedAtImInfty_of_hasLaurentExpansion qInfty_exp fun n hn ↦ qInfty_le0 n hn.le
  have hExpFormCZero : HasLaurentExpansion formCMF.qExpansionZero (frickeW3 5 formC) := by
    rw [← formCMF_toFun]
    exact (hasLaurentExpansion_def _ _).mpr formCMF.hasSum_zero'
  have hExpTMulZero : HasLaurentExpansion tMulFormCMF.qExpansionZero
      (frickeW3 5 (fun z ↦ hauptmodulT z * formC z)) := by
    rw [← tMulFormCMF_toFun]
    exact (hasLaurentExpansion_def _ _).mpr tMulFormCMF.hasSum_zero'
  let hZero : ℂ⸨X⸩ :=
    f.qExpansionZero - c₀ • formCMF.qExpansionZero - c₁ • tMulFormCMF.qExpansionZero
  have hZero_exp : HasLaurentExpansion hZero (frickeW3 5 hFun) := by
    have hf_w3 : frickeW3 5 hFun = fun τ ↦
        frickeW3 5 f τ - c₀ * frickeW3 5 formC τ -
          c₁ * frickeW3 5 (fun z ↦ hauptmodulT z * formC z) τ := by
      ext τ
      have h1 : hFun = (f : ℍ → ℂ) - c₀ • formC - c₁ • (fun z ↦ hauptmodulT z * formC z) := by
        ext z; simp [hFun]
      rw [h1, frickeW3_def, detSlash_sub_apply, detSlash_sub_apply, detSlash_smul_apply,
        detSlash_smul_apply, ← frickeW3_def, ← frickeW3_def, ← frickeW3_def]
    rw [hf_w3]
    exact hasLaurentExpansion_sub
      (hasLaurentExpansion_sub ((hasLaurentExpansion_def _ _).mpr f.hasSum_zero')
        (hasLaurentExpansion_smul c₀ hExpFormCZero))
      (hasLaurentExpansion_smul c₁ hExpTMulZero)
  have hZero_le0 : ∀ n : ℤ, n ≤ 0 → hZero.coeff n = 0 := by
    intro n hn
    simp only [hZero, HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
    rcases lt_or_eq_of_le hn with hlt | rfl
    · rw [(f.isHolomorphicAtZero_def.mp (f.isHolomorphic_def.mp hf).2) n hlt,
        (formCMF.isHolomorphicAtZero_def.mp formCMF_isHolomorphicAtZero) n hlt,
        (tMulFormCMF.isHolomorphicAtZero_def.mp tMulFormCMF_isHolomorphicAtZero) n hlt]
      ring
    · rw [ordZero_formCMF.1, ordZero_tMulFormCMF]
      simp only [c₁]
      ring_nf
      rw [Complex.I_sq]
      ring
  let qZero : ℂ⸨X⸩ := (27 * Complex.I)⁻¹ • (hZero * (tLaurent ℂ)⁻¹ * (thetaLaurent ℂ)⁻¹)
  have qZero_exp : HasLaurentExpansion qZero (frickeW3 2 qFun) := by
    have hw : frickeW3 2 qFun = fun τ ↦
        (27 * Complex.I)⁻¹ * (frickeW3 5 hFun τ * (hauptmodulT τ)⁻¹ * (weightThreeTheta τ)⁻¹) := by
      ext τ
      rw [frickeW3_def, show (2 : ℤ) = 5 - 3 by ring, detSlash_div_apply frickeMatrix3_det_pos,
        ← frickeW3_def, ← frickeW3_def, weightThreeTheta_fricke]
      ring
    rw [hw]
    exact hasLaurentExpansion_smul (27 * Complex.I)⁻¹
      (hasLaurentExpansion_mul
        (hasLaurentExpansion_mul hZero_exp hasLaurentExpansion_inv_hauptmodulT)
        hasLaurentExpansion_inv_weightThreeTheta)
  have qZero_lt0 : ∀ n : ℤ, n < 0 → qZero.coeff n = 0 := by
    intro n hn
    have h1 : ∀ m : ℤ, m < 0 → (hZero * (tLaurent ℂ)⁻¹).coeff m = 0 := by
      intro m hm
      rw [inv_tLaurent_eq, ← mul_assoc]
      refine coeff_mul_of_lt_zero' _ _ (fun k hk ↦ ?_)
        (fun k hk ↦ coeff_hLaurent_of_lt_zero' hk) hm
      rw [coeff_mul_single]
      rw [hZero_le0 (k - -1) (by omega), zero_mul]
    rw [HahnSeries.coeff_smul, smul_eq_mul,
      coeff_mul_of_lt_zero' _ _ h1 (fun m hm ↦ coeff_inv_thetaLaurent_of_lt_zero hm) hn, mul_zero]
  have q_bddZero : UpperHalfPlane.IsBoundedAtImInfty (frickeW3 2 qFun) :=
    isBoundedAtImInfty_of_hasLaurentExpansion qZero_exp qZero_lt0
  let Q : ModularForm gamma0Three 2 :=
    { toFun := qFun
      slash_action_eq' := fun γ hγ ↦ by
        rcases hγ with ⟨σ, hσ, rfl⟩
        have hs := q_slash σ hσ
        rw [detSlash_mapGL] at hs
        change (qFun ∣[2] (σ : GL (Fin 2) ℝ)) = qFun
        rw [← ModularForm.SL_slash]
        exact hs
      holo' := q_hol
      bdd_at_cusps' := fun {c} hc ↦ by
        have hcSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z gamma0Three).mp hc
        refine isBoundedAt_cusps_of_gamma0_three (fun γ hγ ↦ ⟨1, ?_⟩) q_bddInf q_bddZero hcSL
        rw [one_smul, ← detSlash_mapGL]
        exact q_slash γ hγ }
  have hQ_per : Function.Periodic ((Q : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 := by
    refine periodic_one_of_slash_T (k := 2) ?_
    exact q_slash ModularGroup.T gamma0_three_T_mem
  have hQ_exp :
      ((UpperHalfPlane.qExpansion 1 Q : PowerSeries ℂ) : ℂ⸨X⸩) = qInfty :=
    hasLaurentExpansion_unique
      (hasLaurentExpansion_of_qExpansion hQ_per Q.holo' q_bddInf) qInfty_exp
  have hQ_coeff0 : (UpperHalfPlane.qExpansion 1 Q).coeff 0 = 0 := by
    have h0 := congrArg (fun L : ℂ⸨X⸩ ↦ L.coeff ((0 : ℕ) : ℤ)) hQ_exp
    rw [coeff_ofPowerSeries_natCast, Nat.cast_zero, qInfty_le0 0 le_rfl] at h0
    exact h0
  have hQ_zero : Q = 0 := by
    refine ModularForm.sturm_bound_finiteIndex_SL2Z Q ?_
    rw [CongruenceSubgroup.strictWidthInfty_Gamma0, gamma0_three_index]
    have hlt : ((2 * (4 : ℕ) : ℤ).toNat / 12 : ℕ) < 1 := by decide
    refine lt_of_lt_of_le (by exact_mod_cast hlt) (PowerSeries.nat_le_order _ 1 fun i hi ↦ ?_)
    have hi0 : i = 0 := by omega
    subst hi0
    exact hQ_coeff0
  have hFun_zero : ∀ τ : ℍ, hFun τ = 0 := by
    intro τ
    have hq0 : qFun τ = 0 := DFunLike.congr_fun hQ_zero τ
    exact div_eq_zero_iff.mp hq0 |>.resolve_right (weightThreeTheta_ne_zero τ)
  have hf_pt : ∀ τ : ℍ, f τ = c₀ * formC τ + c₁ * (hauptmodulT τ * formC τ) := by
    intro τ
    have h0 := hFun_zero τ
    simp only [hFun] at h0
    rw [sub_eq_zero, sub_eq_iff_eq_add] at h0
    rw [h0]
    ring
  refine ⟨c₀, c₁, fun τ ↦ ?_, ?_, ?_⟩
  · rw [hf_pt τ, formCMF_apply, tMulFormCMF_apply]
  · have hExp : HasLaurentExpansion (c₀ • cLaurent ℂ + c₁ • (tLaurent ℂ * cLaurent ℂ))
        (f : ℍ → ℂ) := by
      have hf_eq : (f : ℍ → ℂ) = fun τ ↦ c₀ * formC τ + c₁ * (hauptmodulT τ * formC τ) :=
        funext hf_pt
      rw [hf_eq]
      exact hasLaurentExpansion_add (hasLaurentExpansion_smul c₀ hasLaurentExpansion_formC)
        (hasLaurentExpansion_smul c₁
          (hasLaurentExpansion_mul hasLaurentExpansion_hauptmodulT hasLaurentExpansion_formC))
    exact hasLaurentExpansion_unique ((hasLaurentExpansion_def _ _).mpr f.hasSum_infty') hExp
  · have hExpZ : HasLaurentExpansion
        (c₀ • formCMF.qExpansionZero + c₁ • tMulFormCMF.qExpansionZero)
        (frickeW3 5 (f : ℍ → ℂ)) := by
      have hf_eq : (f : ℍ → ℂ) = c₀ • formC + c₁ • (fun z ↦ hauptmodulT z * formC z) := by
        ext τ
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact hf_pt τ
      have hw : frickeW3 5 (f : ℍ → ℂ) = fun τ ↦
          c₀ * frickeW3 5 formC τ + c₁ * frickeW3 5 (fun z ↦ hauptmodulT z * formC z) τ := by
        ext τ
        rw [hf_eq, frickeW3_def, detSlash_add_apply, detSlash_smul_apply, detSlash_smul_apply,
          ← frickeW3_def, ← frickeW3_def]
      rw [hw]
      exact hasLaurentExpansion_add
        (hasLaurentExpansion_smul c₀ hExpFormCZero)
        (hasLaurentExpansion_smul c₁ hExpTMulZero)
    exact hasLaurentExpansion_unique ((hasLaurentExpansion_def _ _).mpr f.hasSum_zero') hExpZ

/-- Linear independence of `C` and `t C`. -/
theorem linearIndependent_formC_tMulFormC (c₀ c₁ : ℂ)
    (h : ∀ τ : ℍ, c₀ * formC τ + c₁ * tMulFormCMF τ = 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  have hExp : HasLaurentExpansion (c₀ • cLaurent ℂ + c₁ • (tLaurent ℂ * cLaurent ℂ))
      (fun _ ↦ (0 : ℂ)) := by
    have hfun : (fun _ : ℍ ↦ (0 : ℂ)) = fun τ ↦ c₀ * formC τ + c₁ * (hauptmodulT τ * formC τ) := by
      ext τ; rw [← tMulFormCMF_apply τ, h τ]
    rw [hfun]
    exact hasLaurentExpansion_add (hasLaurentExpansion_smul c₀ hasLaurentExpansion_formC)
      (hasLaurentExpansion_smul c₁
        (hasLaurentExpansion_mul hasLaurentExpansion_hauptmodulT hasLaurentExpansion_formC))
  have hZeroExp : HasLaurentExpansion (0 : ℂ⸨X⸩) (fun _ ↦ (0 : ℂ)) :=
    (hasLaurentExpansion_def _ _).mpr ⟨0, fun _ _ ↦ by simp⟩
  have hser : c₀ • cLaurent ℂ + c₁ • (tLaurent ℂ * cLaurent ℂ) = 0 :=
    hasLaurentExpansion_unique hExp hZeroExp
  have hc0 : c₀ = 0 := by
    have h0 := congrArg (fun L : ℂ⸨X⸩ ↦ L.coeff 0) hser
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero,
      coeff_cLaurent_zero, mul_one] at h0
    rw [coeff_tLaurent_mul_of_le_zero' (cLaurent ℂ)
      (fun m hm ↦ coeff_cLaurent_of_lt_zero ℂ hm) le_rfl, mul_zero, add_zero] at h0
    exact h0
  have hc1 : c₁ = 0 := by
    have h1 := congrArg (fun L : ℂ⸨X⸩ ↦ L.coeff 1) hser
    rw [hc0, zero_smul, zero_add] at h1
    simp only [HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero,
      coeff_tLaurent_mul_cLaurent_small.2.1, mul_one] at h1
    exact h1
  exact ⟨hc0, hc1⟩

end Papers.arxiv_2606_15462
