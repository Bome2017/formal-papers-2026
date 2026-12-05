module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pang Ern Thang, "A Modular Form Proof of
   the Irrationality of $ζ\left(3\right)$", arXiv:2607.17123, https://arxiv.org/abs/2607.17123.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.EtaQuotient
public import PaperLib.NumberTheory.ModularForms.EtaQuotientCusp
public import PaperLib.NumberTheory.ModularForms.UniformizerDescent
public import Mathlib.NumberTheory.ModularForms.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Extension
public import TauCeti.NumberTheory.ModularForms.AtkinLehner.Matrix
public import TauCeti.NumberTheory.ModularForms.Fricke.Matrix

import Mathlib.Analysis.Complex.Order
import TauCeti.Analysis.Analytic.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Manifold
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Meromorphic
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Growth
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Basic
import TauCeti.Analysis.Complex.Fuchsian.Ramification
import TauCeti.Analysis.Complex.UpperHalfPlane.Meromorphic
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup.FinTwo
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# Modular Functions on $\Gamma_1(6)$ and $\Gamma_0(6)$, Cusps, and Involutions

This module formalizes Section 2 of Pang Ern Thang's
*A Modular Form Proof of the Irrationality of $\zeta(3)$*:

1. **Modular forms and modular functions**: Mathlib's `ModularForm` is bridged with the paper's
   holomorphy, automorphy, and cusp-boundedness conditions (`modularForm_Gamma_iff`), and
   `IsModularFunction` is defined for finite-index subgroups `Γ ≤ SL(2, ℤ)` together with its
   descent to `TauCeti.RiemannSurface.MeromorphicFunction` on the compactified modular curve.
2. **Level-$6$ structure**: $(\Gamma_1(6))^{\mathrm{PSL}} = (\Gamma_0(6))^{\mathrm{PSL}}$, so
   $X_1(6) = X_0(6)$ has four cusps ($\infty$, $0$, $1/2$, $1/3$) and no elliptic points.
3. **Level-$6$ involutions**: the Fricke involution `fricke6` ($W_6(\tau) = -1/(6\tau)$) and the
   Atkin–Lehner involution `w2Smul` ($W_2(\tau) = (2\tau - 1)/(6\tau - 2)$).
4. **Eta-quotient cusp and order infrastructure**: order bounds and cusp evaluation lemmas on
   `X₀(6)` from Ligozat's cusp order formula.

## Source correspondence

- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, Definition (modular form, lines 167–173):
  `modularForm_Gamma_iff`.
- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2, Definition (modular function, lines 178–188):
  `IsModularFunction`, `isModularFunction_def`,
  `exists_meromorphicFunction_of_isModularFunction`, `isModularFunction_finitePart_pullback`.
- `main__2_.tex` (`arXiv:2607.17123v1`), Section 2 (lines 190–196, 370–383, 632–699):
  `gamma1_six_or_neg_mem`, `map_sl2zToPSL2R_Gamma1_six_eq_Gamma0_six`,
  `cuspOrbit_Gamma0_six_eq`, `cuspOrbit_Gamma0_six_pairwise_ne`, `stabilizer_Gamma0_six_eq_bot`,
  `fricke6`, `w2Smul`.
-/

public noncomputable section

open Asymptotics Complex Filter Function Matrix Matrix.SpecialLinearGroup MulAction OnePoint
open TauCeti.RiemannSurface TauCeti.Subgroup.CuspDatum Topology UpperHalfPlane
open CongruenceSubgroup Subgroup.CompactifiedQuotient
open scoped ContDiff Manifold MatrixGroups ModularForm Real

namespace Papers.arxiv_2607_17123

/-! ### 1. Modular Forms and Modular Functions -/

/-- A Mathlib `ModularForm (Γ.map (mapGL ℝ)) k` satisfies holomorphy on `ℍ`, automorphy under
`Γ`, and boundedness at every cusp (`IsBoundedAtImInfty (⇑f ∣[k] γ)` for `γ ∈ SL(2, ℤ)`). -/
theorem modularForm_Gamma_iff {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ} {f : ℍ → ℂ} :
    (∃ F : ModularForm (Γ.map (Matrix.SpecialLinearGroup.mapGL ℝ)) k, ⇑F = f) ↔
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f ∧
        (∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = denom γ z ^ k * f z) ∧
        (∀ γ : SL(2, ℤ), IsBoundedAtImInfty (f ∣[k] γ)) := by
  have hgl : ∀ γ : SL(2, ℤ), mapGL ℝ γ = (γ : GL (Fin 2) ℝ) := fun γ ↦
    Units.ext (Matrix.ext fun i j ↦ by simp)
  constructor
  · rintro ⟨F, rfl⟩
    refine ⟨F.holo', fun γ hγ z ↦ ?_, fun γ ↦ ?_⟩
    · have hslash := congrFun (SlashInvariantFormClass.slash_action_eq F (mapGL ℝ γ)
        (Subgroup.mem_map_of_mem _ hγ)) z
      rw [hgl γ, ← ModularForm.SL_slash, ModularForm.SL_slash_apply] at hslash
      have hz := congrArg (· * denom γ z ^ k) hslash
      have hne : denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero γ z
      have hden : denom γ z ^ (-k) * denom γ z ^ k = 1 := by
        rw [← zpow_add₀ hne, neg_add_cancel, zpow_zero]
      rw [mul_assoc, hden, mul_one, mul_comm] at hz
      exact hz
    · have hc : IsCusp (mapGL ℝ γ • (∞ : OnePoint ℝ)) (Γ.map (mapGL ℝ)) := by
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z, isCusp_SL2Z_iff']
        exact ⟨γ, rfl⟩
      have hb := F.bdd_at_cusps' hc (mapGL ℝ γ) rfl
      change IsBoundedAtImInfty (⇑F ∣[k] mapGL ℝ γ) at hb
      rwa [hgl γ, ← ModularForm.SL_slash] at hb
  · rintro ⟨hhol, haut, hbdd⟩
    refine ⟨{
      toFun := f
      slash_action_eq' := by
        rintro _ ⟨γ, hγ, rfl⟩
        ext z
        rw [hgl γ, ← ModularForm.SL_slash, ModularForm.SL_slash_apply, haut γ hγ z,
          mul_comm (denom γ z ^ k), mul_assoc, ← zpow_add₀ (denom_ne_zero γ z),
          add_neg_cancel, zpow_zero, mul_one]
      holo' := hhol
      bdd_at_cusps' := by
        intro c hc
        have hcSL : IsCusp c 𝒮ℒ :=
          (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ.map (mapGL ℝ))).mp hc
        obtain ⟨γ, rfl⟩ := isCusp_SL2Z_iff'.mp hcSL
        rw [OnePoint.isBoundedAt_iff
          (show mapGL ℝ γ • (∞ : OnePoint ℝ) = mapGL ℝ γ • (∞ : OnePoint ℝ) from rfl)]
        change IsBoundedAtImInfty (f ∣[k] mapGL ℝ γ)
        rw [hgl γ, ← ModularForm.SL_slash]
        exact hbdd γ }, rfl⟩

/-- A modular function for `Γ ≤ SL(2, ℤ)` is a function `f : ℍ → ℂ` that is meromorphic on `ℍ`,
invariant under `Γ`, and meromorphic in the normalized cusp coordinate at every cusp of `Γ`. -/
def IsModularFunction (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) : Prop :=
  (∀ z : ℍ, TauCeti.RiemannSurface.MeromorphicAt f z) ∧
  (∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = f z) ∧
  (∀ C : (Γ.map sl2zToPSL2R).CuspOrbit,
    ∃ D : (Γ.map sl2zToPSL2R).CuspDatum, D.cuspOrbit = C ∧
      _root_.MeromorphicAt (TauCeti.Subgroup.CuspDatum.cuspExtension D f) 0)

/-- Defining formula for `IsModularFunction`. -/
theorem isModularFunction_def (Γ : Subgroup SL(2, ℤ)) (f : ℍ → ℂ) :
    IsModularFunction Γ f ↔
      (∀ z : ℍ, TauCeti.RiemannSurface.MeromorphicAt f z) ∧
      (∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = f z) ∧
      (∀ C : (Γ.map sl2zToPSL2R).CuspOrbit,
        ∃ D : (Γ.map sl2zToPSL2R).CuspDatum, D.cuspOrbit = C ∧
          _root_.MeromorphicAt (TauCeti.Subgroup.CuspDatum.cuspExtension D f) 0) := by
  rw [IsModularFunction]

private theorem inv_map_sl2zToPSL2R_smul {Γ : Subgroup SL(2, ℤ)} {f : ℍ → ℂ}
    (hinv : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = f z)
    (p : Γ.map sl2zToPSL2R) (z : ℍ) : f (p • z) = f z := by
  obtain ⟨γ, hγ, hp⟩ := p.2
  have hsmul : (p : PSL(2, ℝ)) • z = γ • z := by rw [← hp, UpperHalfPlane.sl2zToPSL2R_smul]
  rw [Subgroup.smul_def, hsmul, hinv γ hγ z]

private lemma exists_mero_transport {Γ₁ Γ₂ : Subgroup PSL(2, ℝ)}
    [h₁ : DiscreteTopology Γ₁] [h₂ : DiscreteTopology Γ₂] (h : Γ₁ = Γ₂) {f : ℍ → ℂ}
    (hG : ∃ G : TauCeti.RiemannSurface.MeromorphicFunction Γ₁.CompactifiedQuotient,
      (∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀, G (.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ)) ∧
      (∀ z : ℍ, ContinuousAt f z → G (.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ))) :
    ∃ G : TauCeti.RiemannSurface.MeromorphicFunction Γ₂.CompactifiedQuotient,
      (∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀, G (.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ)) ∧
      (∀ z : ℍ, ContinuousAt f z → G (.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ)) := by
  subst h
  obtain rfl : h₁ = h₂ := Subsingleton.elim _ _
  exact hG

/-- Every modular function for a finite-index subgroup `Γ ≤ SL(2, ℤ)` descends to a meromorphic
function on the compactified modular curve `(Γ.map sl2zToPSL2R).CompactifiedQuotient`. -/
theorem exists_meromorphicFunction_of_isModularFunction {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]
    {f : ℍ → ℂ} (hf : IsModularFunction Γ f) :
    ∃ G : TauCeti.RiemannSurface.MeromorphicFunction
        ((Γ.map sl2zToPSL2R).CompactifiedQuotient),
      (∀ z₀ : ℍ, ∀ᶠ z : ℍ in 𝓝[≠] z₀,
        G (.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ)) ∧
      (∀ z : ℍ, ContinuousAt f z →
        G (.ofQuotient (Quotient.mk _ z)) = (f z : OnePoint ℂ)) := by
  obtain ⟨hmero, hinv, hcusp⟩ := (isModularFunction_def Γ f).mp hf
  have hinvGL : ∀ g ∈ Γ.map (mapGL ℝ), ∀ z : ℍ, f (g • z) = f z := by
    rintro _ ⟨γ, hγ, rfl⟩ z; exact hinv γ hγ z
  have hpsl : (Γ.map (mapGL ℝ)).detOnePSLImage = Γ.map sl2zToPSL2R :=
    Subgroup.detOnePSLImage_map_mapGL Γ
  have hgrowth : ∀ C : (Γ.map (mapGL ℝ)).detOnePSLImage.CuspOrbit,
      ∃ (D : (Γ.map (mapGL ℝ)).detOnePSLImage.CuspDatum) (K : ℤ), D.cuspOrbit = C ∧
        (∀ᶠ z in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (D.scaling⁻¹ • z)) ∧
        (fun z : ℍ ↦ f (D.scaling⁻¹ • z)) =O[atImInfty]
          fun z ↦ Real.exp (2 * Real.pi * K * z.im / D.width) := by
    intro C; revert C; rw [hpsl]; intro C
    obtain ⟨D, hDC, hDm⟩ := hcusp C
    have hstab : ∀ (g : stabilizer (Γ.map sl2zToPSL2R) D.cusp) (z : ℍ), f (g • z) = f z :=
      fun g z ↦ inv_map_sl2zToPSL2R_smul hinv g.1 z
    obtain ⟨hhol, K, hK⟩ := (meromorphicAt_cuspExtension_zero_iff D f hstab).mp hDm
    exact ⟨D, K, hDC, hhol, hK⟩
  exact exists_mero_transport hpsl
    (Subgroup.exists_meromorphicFunction_of_modular_quotient hinvGL hmero hgrowth)

/-- Conversely, pulling back the finite part of any meromorphic function on
`(Γ.map sl2zToPSL2R).CompactifiedQuotient` defines a modular function for `Γ`. -/
theorem isModularFunction_finitePart_pullback {Γ : Subgroup SL(2, ℤ)}
    (G : TauCeti.RiemannSurface.MeromorphicFunction ((Γ.map sl2zToPSL2R).CompactifiedQuotient)) :
    IsModularFunction Γ (fun z : ℍ ↦ G.finitePart (.ofQuotient (Quotient.mk _ z))) := by
  rw [isModularFunction_def]
  set f : ℍ → ℂ := fun z ↦ G.finitePart (.ofQuotient (Quotient.mk _ z))
  have hinv : ∀ γ ∈ Γ, ∀ z : ℍ, f (γ • z) = f z := by
    intro γ hγ z
    dsimp only [f]; congr 2
    refine Quotient.sound ⟨⟨sl2zToPSL2R γ, Subgroup.mem_map_of_mem _ hγ⟩, ?_⟩
    change sl2zToPSL2R γ • z = γ • z; rw [UpperHalfPlane.sl2zToPSL2R_smul]
  refine ⟨fun _ ↦ ?_, hinv, fun C ↦ ?_⟩
  · exact (Subgroup.CompactifiedQuotient.meromorphicAt_ofQuotient_mk_iff).mp
      (G.meromorphicAt_finitePart _)
  · obtain ⟨D, hDC⟩ := _root_.Subgroup.CuspDatum.cuspOrbit_surjective C
    exact ⟨D, hDC, (Subgroup.CompactifiedQuotient.meromorphicAt_ofCusp_iff D
      (fun _ ↦ rfl)).mp (G.meromorphicAt_finitePart _)⟩

/-! ### 2. Congruence Subgroups $\Gamma_1(6)$ and $\Gamma_0(6)$, Cusps, and Elliptic Points -/

/-- Every matrix in `Γ₀(6)` has either itself or its negation in `Γ₁(6)`, because `(ZMod 6)ˣ`
consists solely of `1` and `-1`. -/
theorem gamma1_six_or_neg_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 6) :
    γ ∈ Gamma1 6 ∨ -γ ∈ Gamma1 6 := by
  have hmul : ((γ 0 0 : ℤ) : ZMod 6) * ((γ 1 1 : ℤ) : ZMod 6) = 1 :=
    CongruenceSubgroup.intCast_apply_zero_zero_mul_apply_one_one_of_mem_Gamma0 hγ
  have hunit : IsUnit ((γ 1 1 : ℤ) : ZMod 6) :=
    ⟨⟨((γ 1 1 : ℤ) : ZMod 6), ((γ 0 0 : ℤ) : ZMod 6), by rw [mul_comm, hmul], hmul⟩, rfl⟩
  have hcases : ∀ x : ZMod 6, IsUnit x → x = 1 ∨ x = -1 := by decide
  rcases hcases _ hunit with h1 | hneg1
  · exact Or.inl (CongruenceSubgroup.mem_Gamma1_iff.mpr ⟨hγ, h1⟩)
  · refine Or.inr (CongruenceSubgroup.mem_Gamma1_iff.mpr ⟨?_, ?_⟩)
    · rw [CongruenceSubgroup.mem_Gamma0_iff_dvd] at hγ ⊢
      exact hγ.neg_right
    · change ((-γ 1 1 : ℤ) : ZMod 6) = 1
      simp only [Int.cast_neg, hneg1, neg_neg]

/-- `Γ₁(6)` and `Γ₀(6)` have the exact same effective projective image in `PSL(2, ℝ)`, so
$X_1(6) = X_0(6)$. -/
theorem map_sl2zToPSL2R_Gamma1_six_eq_Gamma0_six :
    (Gamma1 6).map sl2zToPSL2R = (Gamma0 6).map sl2zToPSL2R := by
  refine le_antisymm (Subgroup.map_mono (Gamma1_in_Gamma0 6)) ?_
  rintro _ ⟨γ, hγ, rfl⟩
  rcases gamma1_six_or_neg_mem hγ with h | h
  · exact Subgroup.mem_map_of_mem _ h
  · rw [← sl2zToPSL2R_neg γ]
    exact Subgroup.mem_map_of_mem _ h

/-- Modular functions for `Γ₁(6)` and for `Γ₀(6)` coincide. -/
theorem isModularFunction_Gamma1_six_iff_Gamma0_six {f : ℍ → ℂ} :
    IsModularFunction (Gamma1 6) f ↔ IsModularFunction (Gamma0 6) f := by
  constructor
  · intro hf; rw [isModularFunction_def] at hf ⊢
    refine ⟨hf.1, fun γ hγ z ↦ ?_, ?_⟩
    · rcases gamma1_six_or_neg_mem hγ with h | h
      · exact hf.2.1 γ h z
      · have heq : (-γ) • z = γ • z := by
          rw [← UpperHalfPlane.sl2zToPSL2R_smul, sl2zToPSL2R_neg, UpperHalfPlane.sl2zToPSL2R_smul]
        rw [← heq, hf.2.1 (-γ) h z]
    · have hcusp := hf.2.2; revert hcusp; rw [map_sl2zToPSL2R_Gamma1_six_eq_Gamma0_six]; exact id
  · intro hf; rw [isModularFunction_def] at hf ⊢
    refine ⟨hf.1, fun γ hγ z ↦ hf.2.1 γ (Gamma1_in_Gamma0 6 hγ) z, ?_⟩
    have hcusp := hf.2.2; revert hcusp; rw [← map_sl2zToPSL2R_Gamma1_six_eq_Gamma0_six]; exact id

/-- Integral `SL(2, ℤ)` representative `!![1, 0; 2, 1]` of the cusp `1/2` of `Γ₀(6)`. -/
def cuspHalfSL : SL(2, ℤ) := ⟨!![1, 0; 2, 1], by decide⟩

/-- Defining matrix of `cuspHalfSL`. -/
@[simp] theorem coe_cuspHalfSL : (cuspHalfSL : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1] := by
  rw [cuspHalfSL]

/-- Integral `SL(2, ℤ)` representative `!![1, 0; 3, 1]` of the cusp `1/3` of `Γ₀(6)`. -/
def cuspThirdSL : SL(2, ℤ) := ⟨!![1, 0; 3, 1], by decide⟩

/-- Defining matrix of `cuspThirdSL`. -/
@[simp] theorem coe_cuspThirdSL : (cuspThirdSL : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 3, 1] := by
  rw [cuspThirdSL]

/-- The cusp `∞` of `X₀(6) = X₁(6)`. -/
def cuspInfty : ((Gamma0 6).map sl2zToPSL2R).CuspOrbit := (Gamma0 6).cuspOrbitOfSL2Z 1

/-- Definitional equality for `cuspInfty`. -/
theorem cuspInfty_def : cuspInfty = (Gamma0 6).cuspOrbitOfSL2Z 1 := by rw [cuspInfty]

/-- The cusp `0` of `X₀(6) = X₁(6)`. -/
def cuspZero : ((Gamma0 6).map sl2zToPSL2R).CuspOrbit := (Gamma0 6).cuspOrbitOfSL2Z ModularGroup.S

/-- Definitional equality for `cuspZero`. -/
theorem cuspZero_def : cuspZero = (Gamma0 6).cuspOrbitOfSL2Z ModularGroup.S := by rw [cuspZero]

/-- The cusp `1/2` of `X₀(6) = X₁(6)`. -/
def cuspHalf : ((Gamma0 6).map sl2zToPSL2R).CuspOrbit := (Gamma0 6).cuspOrbitOfSL2Z cuspHalfSL

/-- Definitional equality for `cuspHalf`. -/
theorem cuspHalf_def : cuspHalf = (Gamma0 6).cuspOrbitOfSL2Z cuspHalfSL := by rw [cuspHalf]

/-- The cusp `1/3` of `X₀(6) = X₁(6)`. -/
def cuspThird : ((Gamma0 6).map sl2zToPSL2R).CuspOrbit := (Gamma0 6).cuspOrbitOfSL2Z cuspThirdSL

/-- Definitional equality for `cuspThird`. -/
theorem cuspThird_def : cuspThird = (Gamma0 6).cuspOrbitOfSL2Z cuspThirdSL := by rw [cuspThird]

private lemma cuspOrbitOfSL2Z_Gamma0_six_eq_iff (γ γ' : SL(2, ℤ)) :
    (Gamma0 6).cuspOrbitOfSL2Z γ = (Gamma0 6).cuspOrbitOfSL2Z γ' ↔
      Int.gcd (γ 1 0) 6 = Int.gcd (γ' 1 0) 6 := by
  have hsf : Squarefree (6 : ℕ) := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, Nat.squarefree_mul (by decide : Nat.Coprime 2 3)]
    exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩
  rw [← TauCeti.gamma0CuspLabel_eq_iff,
    TauCeti.gamma0CuspLabel_eq_iff_gcd_eq_of_squarefree hsf]
  rfl

/-- Every cusp of `X₀(6) = X₁(6)` is one of `cuspInfty`, `cuspZero`, `cuspHalf`, `cuspThird`. -/
theorem cuspOrbit_Gamma0_six_eq (C : ((Gamma0 6).map sl2zToPSL2R).CuspOrbit) :
    C = cuspInfty ∨ C = cuspZero ∨ C = cuspHalf ∨ C = cuspThird := by
  obtain ⟨γ, rfl⟩ := (Gamma0 6).cuspOrbitOfSL2Z_surjective C
  have hdvd : Int.gcd (γ 1 0) 6 ∣ 6 := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (γ 1 0) 6)
  have hpos : 0 < Int.gcd (γ 1 0) 6 := Int.gcd_pos_of_ne_zero_right _ (by decide)
  have hle : Int.gcd (γ 1 0) 6 ≤ 6 := Nat.le_of_dvd (by decide) hdvd
  have hmem : ∀ g ∈ Finset.Icc 1 6, g ∣ 6 → g = 6 ∨ g = 1 ∨ g = 2 ∨ g = 3 := by decide
  rcases hmem _ (Finset.mem_Icc.mpr ⟨hpos, hle⟩) hdvd with h6 | h1 | h2 | h3
  · rw [cuspInfty_def, cuspOrbitOfSL2Z_Gamma0_six_eq_iff]; exact Or.inl (by simpa using h6)
  · rw [cuspZero_def, cuspOrbitOfSL2Z_Gamma0_six_eq_iff]
    exact Or.inr (Or.inl (by simpa [ModularGroup.S] using h1))
  · rw [cuspHalf_def, cuspOrbitOfSL2Z_Gamma0_six_eq_iff]
    exact Or.inr (Or.inr (Or.inl (by norm_num [h2])))
  · rw [cuspThird_def, cuspOrbitOfSL2Z_Gamma0_six_eq_iff]
    exact Or.inr (Or.inr (Or.inr (by norm_num [h3])))

/-- The four cusps `cuspInfty`, `cuspZero`, `cuspHalf`, `cuspThird` are pairwise distinct. -/
theorem cuspOrbit_Gamma0_six_pairwise_ne :
    cuspInfty ≠ cuspZero ∧ cuspInfty ≠ cuspHalf ∧ cuspInfty ≠ cuspThird ∧
      cuspZero ≠ cuspHalf ∧ cuspZero ≠ cuspThird ∧ cuspHalf ≠ cuspThird := by
  simp only [cuspInfty_def, cuspZero_def, cuspHalf_def, cuspThird_def, ne_eq,
    cuspOrbitOfSL2Z_Gamma0_six_eq_iff]
  have h1 : Int.gcd ((1 : SL(2, ℤ)) 1 0) 6 = 6 := by simp
  have hS : Int.gcd (ModularGroup.S 1 0) 6 = 1 := by simp [ModularGroup.S]
  have hH : Int.gcd (cuspHalfSL 1 0) 6 = 2 := by simp; norm_num
  have hT : Int.gcd (cuspThirdSL 1 0) 6 = 3 := by simp; norm_num
  rw [h1, hS, hH, hT]; omega

/-- `Γ₀(6)` has no elliptic points on `ℍ`: every stabilizer in `(Gamma0 6).map sl2zToPSL2R` is
trivial. -/
theorem stabilizer_Gamma0_six_eq_bot (τ : ℍ) :
    stabilizer ((Gamma0 6).map sl2zToPSL2R) τ = ⊥ := by
  rw [← Subgroup.card_eq_one]
  by_contra hne
  rcases (Gamma0 6).exists_smul_eq_of_card_stabilizer_ne_one hne with
      ⟨γ, hτ, h2⟩ | ⟨γ, hτ, h3⟩
  · have hmem : γ * ModularGroup.S * γ⁻¹ ∈ Gamma0 6 := by
      have hcard := (Gamma0 6).card_stabilizer_map_smul_I γ
      rw [hτ, h2] at hcard
      split_ifs at hcard with h
      · exact h
      · simp at hcard
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd] at hmem
    have h3dvd : (3 : ℤ) ∣ γ 1 0 ^ 2 + γ 1 1 ^ 2 := by
      have hcent : (γ * ModularGroup.S * γ⁻¹) 1 0 = γ 1 0 ^ 2 + γ 1 1 ^ 2 := by
        simp only [coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          ModularGroup.coe_S, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
          cons_val_fin_one]
        ring
      exact hcent ▸ dvd_trans (by decide) hmem
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.det_coe
    have hmod : ((γ 1 0 : ZMod 3) ^ 2 + (γ 1 1 : ZMod 3) ^ 2) = 0 := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mpr h3dvd
    have hdet3 : ((γ 0 0 : ZMod 3) * (γ 1 1 : ZMod 3) -
        (γ 0 1 : ZMod 3) * (γ 1 0 : ZMod 3)) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 3) hdet
    have hfin : ∀ a b c d : ZMod 3, c ^ 2 + d ^ 2 = 0 → a * d - b * c = 1 → False := by decide
    exact hfin _ _ _ _ hmod hdet3
  · have hmem : γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹ ∈ Gamma0 6 := by
      have hcard := (Gamma0 6).card_stabilizer_map_smul_ρ γ
      rw [hτ, h3] at hcard
      split_ifs at hcard with h
      · exact h
      · simp at hcard
    rw [CongruenceSubgroup.mem_Gamma0_iff_dvd] at hmem
    have hTinv : ((ModularGroup.T⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, -1; 0, 1] := by decide
    have h2dvd : (2 : ℤ) ∣ γ 1 0 ^ 2 - γ 1 0 * γ 1 1 + γ 1 1 ^ 2 := by
      have hcent : (γ * (ModularGroup.T⁻¹ * ModularGroup.S) * γ⁻¹) 1 0 =
          γ 1 0 ^ 2 - γ 1 0 * γ 1 1 + γ 1 1 ^ 2 := by
        simp only [coe_mul, coe_inv, adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
          hTinv, ModularGroup.coe_S, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
          cons_val_fin_one]
        ring
      exact hcent ▸ dvd_trans (by decide) hmem
    have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.det_coe
    have hmod : ((γ 1 0 : ZMod 2) ^ 2 - (γ 1 0 : ZMod 2) * (γ 1 1 : ZMod 2) +
        (γ 1 1 : ZMod 2) ^ 2) = 0 := by
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h2dvd
    have hdet2 : ((γ 0 0 : ZMod 2) * (γ 1 1 : ZMod 2) -
        (γ 0 1 : ZMod 2) * (γ 1 0 : ZMod 2)) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ZMod 2) hdet
    have hfin : ∀ a b c d : ZMod 2,
        c ^ 2 - c * d + d ^ 2 = 0 → a * d - b * c = 1 → False := by decide
    exact hfin _ _ _ _ hmod hdet2

/-! ### 3. Level-$6$ Fricke and Atkin–Lehner Involutions -/

/-- The level-$6$ Fricke involution `W₆(τ) = -1 / (6τ)` on `ℍ`. -/
def fricke6 (τ : ℍ) : ℍ := TauCeti.frickeGL ℝ 6 • τ

/-- Definitional equality for `fricke6`. -/
theorem fricke6_def (τ : ℍ) : fricke6 τ = TauCeti.frickeGL ℝ 6 • τ := by rw [fricke6]

/-- Complex coordinate formula for `fricke6`: `(fricke6 τ : ℂ) = -1 / (6 * (τ : ℂ))`. -/
@[simp]
theorem coe_fricke6 (τ : ℍ) : (fricke6 τ : ℂ) = -1 / (6 * (τ : ℂ)) := by
  rw [fricke6_def, UpperHalfPlane.coe_smul_of_det_pos TauCeti.val_det_frickeGL_pos]
  simp [UpperHalfPlane.num, UpperHalfPlane.denom, TauCeti.coe_frickeGL]

/-- `fricke6` is an involution on `ℍ`. -/
@[simp]
theorem fricke6_fricke6 (τ : ℍ) : fricke6 (fricke6 τ) = τ := by
  ext; rw [coe_fricke6, coe_fricke6]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

/-- The Atkin–Lehner matrix `W₂ = !![2, -1; 6, -2]` at level `6` and exact divisor `Q = 2`. -/
def w2Mat : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; 6, -2]

/-- Definitional equality for `w2Mat`. -/
theorem w2Mat_def : w2Mat = !![2, -1; 6, -2] := by rw [w2Mat]

/-- `w2Mat` is a level-$6$, exact-divisor-$2$ Atkin–Lehner matrix. -/
theorem isAtkinLehnerMatrix_w2Mat : TauCeti.IsAtkinLehnerMatrix 6 2 w2Mat := by
  rw [w2Mat_def]; refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- The Atkin–Lehner involution `W₂(τ) = (2τ - 1) / (6τ - 2)` on `ℍ`. -/
def w2Smul (τ : ℍ) : ℍ :=
  TauCeti.atkinLehnerGL (by decide : 0 < 2) isAtkinLehnerMatrix_w2Mat • τ

/-- Definitional equality for `w2Smul`. -/
theorem w2Smul_def (τ : ℍ) :
    w2Smul τ = TauCeti.atkinLehnerGL (by decide : 0 < 2) isAtkinLehnerMatrix_w2Mat • τ := by
  rw [w2Smul]

/-- Complex coordinate formula for `w2Smul`: `(w2Smul τ : ℂ) = (2τ - 1) / (6τ - 2)`. -/
@[simp]
theorem coe_w2Smul (τ : ℍ) :
    (w2Smul τ : ℂ) = (2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2) := by
  rw [w2Smul_def, UpperHalfPlane.coe_smul_of_det_pos
    (TauCeti.val_det_atkinLehnerGL_pos (by decide : 0 < 2) isAtkinLehnerMatrix_w2Mat)]
  simp only [UpperHalfPlane.num, UpperHalfPlane.denom, TauCeti.coe_atkinLehnerGL, w2Mat_def,
    Matrix.map_apply, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  push_cast; ring

/-- `w2Smul` is an involution on `ℍ`. -/
@[simp]
theorem w2Smul_w2Smul (τ : ℍ) : w2Smul (w2Smul τ) = τ := by
  ext; rw [coe_w2Smul, coe_w2Smul]
  have hden : 6 * (τ : ℂ) - 2 ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0
    simp only [Complex.sub_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, add_zero, sub_zero, Complex.zero_im] at him
    have hpos : 0 < (τ : ℂ).im := τ.im_pos
    linarith
  have hnum : 2 * ((2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2)) - 1 =
      (-2 * (τ : ℂ)) / (6 * (τ : ℂ) - 2) := by
    rw [eq_div_iff hden, sub_mul, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  have hden2 : 6 * ((2 * (τ : ℂ) - 1) / (6 * (τ : ℂ) - 2)) - 2 =
      (-2 : ℂ) / (6 * (τ : ℂ) - 2) := by
    rw [eq_div_iff hden, sub_mul, mul_assoc, div_mul_cancel₀ _ hden]
    ring
  rw [hnum, hden2, div_div_div_cancel_right₀ hden]
  exact mul_div_cancel_left₀ (τ : ℂ) (by norm_num)

/-! ### 4. Level-$6$ Eta-Quotient Cusp and Order Utilities -/

/-- Construct a `CuspDatum` for `(Gamma0 6).map sl2zToPSL2R` from an `SL(2, ℤ)` representative
`γ`, with scaling `sl2zToPSL2R γ⁻¹`. -/
theorem cuspDatum_of_SL (γ : SL(2, ℤ)) :
    ∃ D : ((Gamma0 6).map sl2zToPSL2R).CuspDatum,
      D.cuspOrbit = (Gamma0 6).cuspOrbitOfSL2Z γ ∧ D.scaling = sl2zToPSL2R γ⁻¹ := by
  have hc := (Gamma0 6).isCuspPoint_map_sl2zToPSL2R_smul_infty γ
  have hσ : sl2zToPSL2R γ⁻¹ • (sl2zToPSL2R γ • (∞ : OnePoint ℝ)) = (∞ : OnePoint ℝ) := by
    rw [map_inv, inv_smul_smul]
  obtain ⟨D, hDc, hDσ⟩ := hc.exists_cuspDatum hσ
  refine ⟨D, Subtype.ext ?_, hDσ⟩
  simp only [_root_.Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hDc]

/-- Any positive width `w` with `γ * T^w * γ⁻¹ ∈ Γ₀(6)` is a positive integer multiple of
`D.width`. -/
theorem cuspDatum_width_dvd_of_SL {γ : SL(2, ℤ)}
    {D : ((Gamma0 6).map sl2zToPSL2R).CuspDatum} (hDσ : D.scaling = sl2zToPSL2R γ⁻¹)
    {w : ℕ} (hw : 0 < w) (hconj : γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹ ∈ Gamma0 6) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) * D.width = (w : ℝ) := by
  let g : ((Gamma0 6).map sl2zToPSL2R) :=
    ⟨sl2zToPSL2R (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹), Subgroup.mem_map_of_mem _ hconj⟩
  have hmem : g ∈ stabilizer ((Gamma0 6).map sl2zToPSL2R) D.cusp := by
    refine MulAction.mem_stabilizer_iff.mpr ?_
    have hDc : D.cusp = sl2zToPSL2R γ • (∞ : OnePoint ℝ) := by
      have hsc := D.scaling_smul_cusp; rw [hDσ, map_inv, inv_smul_eq_iff] at hsc; exact hsc
    change (g : PSL(2, ℝ)) • D.cusp = D.cusp; rw [hDc]; dsimp only [g]
    rw [map_mul, map_mul, map_inv, mul_smul, mul_smul, inv_smul_smul,
      TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow,
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom_smul_infty]
  obtain ⟨n, hn⟩ := D.mem_stabilizer_iff_conj.mp hmem
  have hnw : D.scaling * (g : PSL(2, ℝ)) * D.scaling⁻¹ =
      Matrix.ProjectiveSpecialLinearGroup.upperRightHom (w : ℝ) := by
    dsimp only [g]
    rw [hDσ, ← map_inv, inv_inv, ← map_mul, ← map_mul,
      show γ⁻¹ * (γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹) * γ = ModularGroup.T ^ (w : ℤ) by group,
      TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow, Int.cast_natCast]
  rw [hnw] at hn
  have heq := Matrix.ProjectiveSpecialLinearGroup.upperRightHom_injective hn.symm
  have hn_pos : 0 < n := by
    have h1 : (0 : ℝ) < (n : ℝ) * D.width := by rw [heq]; exact Nat.cast_pos.mpr hw
    exact_mod_cast pos_of_mul_pos_left h1 D.width_pos.le
  refine ⟨n.toNat, Int.pos_iff_toNat_pos.mp hn_pos, ?_⟩
  have hn_cast : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hn_pos.le
  rw [hn_cast, heq]

/-- Exponential growth/decay bound of a weight-$0$ level-$6$ eta quotient at a cusp scaling `D`. -/
theorem etaQuotient_isBigO_at_cusp_D {r : ℕ → ℤ} (hsum : ∑ d ∈ (6 : ℕ).divisors, r d = 0)
    (γ : SL(2, ℤ)) {D : ((Gamma0 6).map sl2zToPSL2R).CuspDatum}
    (hDσ : D.scaling = sl2zToPSL2R γ⁻¹) :
    (fun z : ℍ ↦ ModularForm.etaQuotient r 6 (D.scaling⁻¹ • z)) =O[atImInfty] fun z : ℍ ↦
      Real.exp (-2 * Real.pi * (ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs : ℝ) * z.im) := by
  obtain ⟨C, _, htend⟩ :=
    ModularForm.tendsto_norm_etaQuotient_slash_SL (by simpa using hsum : _ = 2 * (0 : ℤ)) γ
  have hev : ∀ᶠ τ : ℍ in atImInfty, ‖(ModularForm.etaQuotient r 6 ∣[(0 : ℤ)] γ) τ‖ /
      Real.exp (-2 * Real.pi * (ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs : ℝ) * τ.im) ≤
        C + 1 :=
    htend.eventually (ge_mem_nhds (by linarith))
  refine Asymptotics.IsBigO.of_bound (C + 1) ?_
  filter_upwards [hev] with z hz
  have hsmul : (ModularForm.etaQuotient r 6 ∣[(0 : ℤ)] γ) z =
      ModularForm.etaQuotient r 6 (D.scaling⁻¹ • z) := by
    rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one, hDσ, map_inv, inv_inv,
      UpperHalfPlane.sl2zToPSL2R_smul]
  rw [← hsmul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (div_le_iff₀ (Real.exp_pos _)).mp hz

/-- Any weight-$0$ level-$6$ Newman eta quotient with square discriminant is a modular function on
`Γ₀(6)`. -/
theorem etaQuotient_weight0_isModularFunction {r : ℕ → ℤ}
    (hnew : ModularForm.IsNewmanEtaQuotient r 6 0)
    (hsq : IsSquare (ModularForm.etaQuotientDisc r 6 0)) :
    IsModularFunction (Gamma0 6) (ModularForm.etaQuotient r 6) := by
  rw [isModularFunction_def]
  have hhol := ModularForm.etaQuotient_mdifferentiable r 6
  have hinv : ∀ γ ∈ Gamma0 6, ∀ z : ℍ,
      ModularForm.etaQuotient r 6 (γ • z) = ModularForm.etaQuotient r 6 z := fun γ hγ z ↦ by
    have hslash := congrFun (ModularForm.etaQuotient_slash_Gamma0_of_isSquare hnew hsq hγ) z
    rwa [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one] at hslash
  refine ⟨fun z ↦ ?_, hinv, fun C ↦ ?_⟩
  · rw [TauCeti.UpperHalfPlane.meromorphicAt_iff_meromorphicAt_comp_ofComplex]
    exact (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex hhol z.im_pos).meromorphicAt
  · obtain ⟨γ, rfl⟩ := (Gamma0 6).cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, hDC, hDσ⟩ := cuspDatum_of_SL γ
    have hstab : ∀ (g : stabilizer ((Gamma0 6).map sl2zToPSL2R) D.cusp) (z : ℍ),
        ModularForm.etaQuotient r 6 (g • z) = ModularForm.etaQuotient r 6 z :=
      fun g z ↦ inv_map_sl2zToPSL2R_smul hinv g.1 z
    refine ⟨D, hDC, (meromorphicAt_cuspExtension_zero_iff D _ hstab).mpr ?_⟩
    have hO := etaQuotient_isBigO_at_cusp_D (by simpa using hnew.sum_eq) γ hDσ
    set L : ℝ := (ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs : ℝ)
    obtain ⟨K, hK⟩ := exists_int_gt (-L * D.width)
    refine ⟨Eventually.of_forall fun z ↦ hhol _, K, hO.trans (Asymptotics.IsBigO.of_bound 1 ?_)⟩
    refine Eventually.of_forall fun z ↦ ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      one_mul, Real.exp_le_exp]
    have hle : -L ≤ (K : ℝ) / D.width := (le_div_iff₀ D.width_pos).mpr (by linarith)
    have hz0 : 0 ≤ 2 * Real.pi * z.im := by positivity
    calc -2 * Real.pi * L * z.im = (-L) * (2 * Real.pi * z.im) := by ring
      _ ≤ ((K : ℝ) / D.width) * (2 * Real.pi * z.im) := mul_le_mul_of_nonneg_right hle hz0
      _ = 2 * Real.pi * (K : ℝ) * z.im / D.width := by ring

/-- Ligozat's cusp order at `c = 0` equals that at `c = 6` for level `6`. -/
theorem ligozatCuspOrder_zero_eq (r : ℕ → ℤ) :
    ModularForm.ligozatCuspOrder r 6 0 = ModularForm.ligozatCuspOrder r 6 6 := by
  rw [ModularForm.ligozatCuspOrder_def, ModularForm.ligozatCuspOrder_def]
  exact Finset.sum_congr rfl fun d hd ↦ by
    rw [Nat.gcd_zero_right, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors hd)]

/-- Inverting an eta quotient negates its exponent function. -/
theorem etaQuotient_neg_exp (r : ℕ → ℤ) (N : ℕ) (τ : ℍ) :
    ModularForm.etaQuotient (-r) N τ = (ModularForm.etaQuotient r N τ)⁻¹ := by
  rw [ModularForm.etaQuotient_def, ModularForm.etaQuotient_def, ← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun d _ ↦ by rw [Pi.neg_apply, _root_.zpow_neg]

/-- Negating the exponent function negates Ligozat's cusp order. -/
theorem ligozatCuspOrder_neg_exp (r : ℕ → ℤ) (N c : ℕ) :
    ModularForm.ligozatCuspOrder (-r) N c = -ModularForm.ligozatCuspOrder r N c := by
  rw [ModularForm.ligozatCuspOrder_def, ModularForm.ligozatCuspOrder_def,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun d _ ↦ by simp only [Pi.neg_apply, Int.cast_neg]; ring

/-- Lower bound on the meromorphic order of a weight-$0$ eta quotient at a cusp of `X₀(6)`. -/
theorem etaQuotient_order_ofCusp_ge {r : ℕ → ℤ}
    (hsum : ∑ d ∈ (6 : ℕ).divisors, r d = 0)
    {G : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient}
    (hG : ∀ z : ℍ,
      G (.ofQuotient (Quotient.mk _ z)) = (ModularForm.etaQuotient r 6 z : OnePoint ℂ))
    {γ : SL(2, ℤ)} {w : ℕ} (hw : 0 < w)
    (hconj : γ * ModularGroup.T ^ (w : ℤ) * γ⁻¹ ∈ Gamma0 6)
    {M : ℕ} (hM : -(w : ℚ) * ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs ≤ M) :
    ((-(M : ℤ) : ℤ) : WithTop ℤ) ≤
      TauCeti.RiemannSurface.MeromorphicFunction.order
        (ofCusp ((Gamma0 6).cuspOrbitOfSL2Z γ)) G := by
  obtain ⟨D, hDC, hDσ⟩ := cuspDatum_of_SL γ
  obtain ⟨n, hn_pos, hn⟩ := cuspDatum_width_dvd_of_SL hDσ hw hconj
  have hO := etaQuotient_isBigO_at_cusp_D hsum γ hDσ
  set L : ℝ := (ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs : ℝ)
  have hL_le : -L ≤ ((M : ℤ) : ℝ) / D.width := by
    have hM_R : -((w : ℝ) * L) ≤ (M : ℝ) := by
      have hM' : -((w : ℚ) * ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs) ≤ M := by
        simpa [neg_mul] using hM
      dsimp only [L]; exact_mod_cast hM'
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
    have hdiv : D.width = (w : ℝ) / (n : ℝ) := by
      rw [← hn]; field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn_pos.ne']
    rw [hdiv, div_div_eq_mul_div, le_div_iff₀ (Nat.cast_pos.mpr hw)]
    calc -L * (w : ℝ) = -((w : ℝ) * L) := by ring
      _ ≤ (M : ℝ) := hM_R
      _ = (M : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((M : ℤ) : ℝ) * (n : ℝ) := by
          simpa using mul_le_mul_of_nonneg_left hn_ge (Nat.cast_nonneg M)
  have hbound : (fun z : ℍ ↦ ModularForm.etaQuotient r 6 (D.scaling⁻¹ • z)) =O[atImInfty]
      fun z : ℍ ↦ Real.exp (2 * Real.pi * ((M : ℤ) : ℝ) * z.im / D.width) := by
    refine hO.trans (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun z ↦ ?_))
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
      one_mul, Real.exp_le_exp]
    have hz0 : 0 ≤ 2 * Real.pi * z.im := by positivity
    calc -2 * Real.pi * L * z.im = (-L) * (2 * Real.pi * z.im) := by ring
      _ ≤ (((M : ℤ) : ℝ) / D.width) * (2 * Real.pi * z.im) := mul_le_mul_of_nonneg_right hL_le hz0
      _ = 2 * Real.pi * ((M : ℤ) : ℝ) * z.im / D.width := by ring
  have hhol_ev : ∀ᶠ z in atImInfty,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ModularForm.etaQuotient r 6) (D.scaling⁻¹ • z) :=
    Eventually.of_forall fun z ↦ ModularForm.etaQuotient_mdifferentiable r 6 (D.scaling⁻¹ • z)
  have hfin : ∀ z : ℍ, G.finitePart (.ofQuotient (Quotient.mk _ z)) =
      ModularForm.etaQuotient r 6 z := fun z ↦
    TauCeti.RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe (hG z)
  rw [TauCeti.RiemannSurface.MeromorphicFunction.order_apply, ← hDC]
  exact Subgroup.CompactifiedQuotient.neg_le_meromorphicOrderAt_ofCusp hfin D (M : ℤ) hhol_ev
    hbound

/-- Approach to the cusp `ofCusp D.cuspOrbit` along `D.scaling⁻¹ • z` as `z → atImInfty`. -/
theorem tendsto_ofQuotient_inv_smul_ofCusp (D : ((Gamma0 6).map sl2zToPSL2R).CuspDatum) :
    Tendsto (fun z : ℍ ↦ ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))) atImInfty
      (𝓝 (ofCusp D.cuspOrbit)) := by
  refine (tendsto_ofQuotient_quotientMk_nhds_ofCusp D).comp ?_
  rw [tendsto_comap_iff]
  change Tendsto (fun z : ℍ ↦ (D.scaling • (D.scaling⁻¹ • z)).im) atImInfty atTop
  simp only [smul_inv_smul]
  rw [UpperHalfPlane.atImInfty]
  exact Filter.tendsto_comap

/-- A positive Ligozat cusp order implies a zero of the descended meromorphic function at that
cusp. -/
theorem etaQuotient_cusp_eq_zero_of_pos {r : ℕ → ℤ}
    (hsum : ∑ d ∈ (6 : ℕ).divisors, r d = 0)
    {G : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient}
    (hG : ∀ z : ℍ,
      G (.ofQuotient (Quotient.mk _ z)) = (ModularForm.etaQuotient r 6 z : OnePoint ℂ))
    (γ : SL(2, ℤ))
    (hL : 0 < ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs) :
    G (ofCusp ((Gamma0 6).cuspOrbitOfSL2Z γ)) = ((0 : ℂ) : OnePoint ℂ) ∧
      0 < TauCeti.RiemannSurface.MeromorphicFunction.order
        (ofCusp ((Gamma0 6).cuspOrbitOfSL2Z γ)) G := by
  obtain ⟨D, hDC, hDσ⟩ := cuspDatum_of_SL γ
  have hO := etaQuotient_isBigO_at_cusp_D hsum γ hDσ
  have hLpos : (0 : ℝ) < (ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs : ℝ) := by
    exact_mod_cast hL
  have him : Tendsto UpperHalfPlane.im atImInfty atTop := by
    rw [UpperHalfPlane.atImInfty]; exact Filter.tendsto_comap
  have hexp : Tendsto (fun z : ℍ ↦
      Real.exp (-2 * Real.pi * (ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs : ℝ) * z.im))
      atImInfty (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg
      (by nlinarith [Real.pi_pos, hLpos]) him)
  have hlim1 : Tendsto (fun z : ℍ ↦ G (.ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))))
      atImInfty (𝓝 ((0 : ℂ) : OnePoint ℂ)) := by
    have heq : (fun z : ℍ ↦ G (.ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z)))) =
        fun z : ℍ ↦ (ModularForm.etaQuotient r 6 (D.scaling⁻¹ • z) : OnePoint ℂ) :=
      funext fun z ↦ hG (D.scaling⁻¹ • z)
    rw [heq]; exact OnePoint.continuous_coe.continuousAt.tendsto.comp (hO.trans_tendsto hexp)
  have hlim2 : Tendsto (fun z : ℍ ↦ G (.ofQuotient (Quotient.mk _ (D.scaling⁻¹ • z))))
      atImInfty (𝓝 (G (ofCusp D.cuspOrbit))) :=
    G.continuous.continuousAt.tendsto.comp (tendsto_ofQuotient_inv_smul_ofCusp D)
  have hval : G (ofCusp D.cuspOrbit) = ((0 : ℂ) : OnePoint ℂ) :=
    (tendsto_nhds_unique hlim1 hlim2).symm
  rw [hDC] at hval
  exact ⟨hval, TauCeti.RiemannSurface.MeromorphicFunction.order_pos_iff.mpr hval⟩

/-- A negative Ligozat cusp order implies a pole of the descended meromorphic function at that
cusp. -/
theorem etaQuotient_cusp_eq_infty_of_neg {r : ℕ → ℤ}
    (hsum : ∑ d ∈ (6 : ℕ).divisors, r d = 0)
    {G : TauCeti.RiemannSurface.MeromorphicFunction
      ((Gamma0 6).map sl2zToPSL2R).CompactifiedQuotient}
    (hG : ∀ z : ℍ,
      G (.ofQuotient (Quotient.mk _ z)) = (ModularForm.etaQuotient r 6 z : OnePoint ℂ))
    (γ : SL(2, ℤ))
    (hL : ModularForm.ligozatCuspOrder r 6 (γ 1 0).natAbs < 0) :
    G (ofCusp ((Gamma0 6).cuspOrbitOfSL2Z γ)) = (∞ : OnePoint ℂ) ∧
      TauCeti.RiemannSurface.MeromorphicFunction.order
        (ofCusp ((Gamma0 6).cuspOrbitOfSL2Z γ)) G < 0 := by
  have hGne : G ≠ 0 := fun h0 ↦ by
    have hI := hG UpperHalfPlane.I
    rw [h0, TauCeti.RiemannSurface.MeromorphicFunction.coe_zero] at hI
    exact ModularForm.etaQuotient_ne_zero r 6 UpperHalfPlane.I (OnePoint.coe_injective hI.symm)
  have hGinv : ∀ z : ℍ, G⁻¹ (.ofQuotient (Quotient.mk _ z)) =
      (ModularForm.etaQuotient (-r) 6 z : OnePoint ℂ) := fun z ↦ by
    rw [TauCeti.RiemannSurface.MeromorphicFunction.inv_apply_of_eq_coe (hG z)
        (ModularForm.etaQuotient_ne_zero r 6 z), etaQuotient_neg_exp]
  have hpos := (etaQuotient_cusp_eq_zero_of_pos (by simp [Finset.sum_neg_distrib, hsum])
    hGinv γ (by rw [ligozatCuspOrder_neg_exp]; linarith)).2
  rw [(TauCeti.RiemannSurface.MeromorphicFunction.order _).map_inv] at hpos
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp
    ((TauCeti.RiemannSurface.MeromorphicFunction.order
      (ofCusp ((Gamma0 6).cuspOrbitOfSL2Z γ))).ne_top_iff.mpr hGne)
  rw [← ha] at hpos ⊢
  have hpos' : (0 : WithTop ℤ) < ((-a : ℤ) : WithTop ℤ) := by simpa using hpos
  have hneg : ((a : ℤ) : WithTop ℤ) < 0 :=
    WithTop.coe_lt_coe.mpr (by have := WithTop.coe_lt_coe.mp hpos'; omega)
  exact ⟨TauCeti.RiemannSurface.MeromorphicFunction.order_neg_iff.mp (by rw [← ha]; exact hneg),
    hneg⟩

/-- Width-$6$ cusp stabilizer matrix at `0 = S • ∞` lies in `Γ₀(6)`. -/
theorem conj_T_zpow_mem_Gamma0_six_S :
    ModularGroup.S * ModularGroup.T ^ (6 : ℤ) * ModularGroup.S⁻¹ ∈ Gamma0 6 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  have hT6 : ((ModularGroup.T ^ (6 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 6; 0, 1] := by decide
  simp only [coe_mul, coe_inv, adjugate_fin_two, hT6, ModularGroup.coe_S, Matrix.mul_apply,
    Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  decide

/-- Width-$3$ cusp stabilizer matrix at `1/2 = cuspHalfSL • ∞` lies in `Γ₀(6)`. -/
theorem conj_T_zpow_mem_Gamma0_six_half :
    cuspHalfSL * ModularGroup.T ^ (3 : ℤ) * cuspHalfSL⁻¹ ∈ Gamma0 6 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  have hT3 : ((ModularGroup.T ^ (3 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 3; 0, 1] := by decide
  simp only [coe_mul, coe_inv, adjugate_fin_two, hT3, coe_cuspHalfSL, Matrix.mul_apply,
    Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  decide

/-- Width-$2$ cusp stabilizer matrix at `1/3 = cuspThirdSL • ∞` lies in `Γ₀(6)`. -/
theorem conj_T_zpow_mem_Gamma0_six_third :
    cuspThirdSL * ModularGroup.T ^ (2 : ℤ) * cuspThirdSL⁻¹ ∈ Gamma0 6 := by
  rw [CongruenceSubgroup.mem_Gamma0_iff_dvd]
  have hT2 : ((ModularGroup.T ^ (2 : ℤ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 2; 0, 1] := by decide
  simp only [coe_mul, coe_inv, adjugate_fin_two, hT2, coe_cuspThirdSL, Matrix.mul_apply,
    Fin.sum_univ_two, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val',
    cons_val_fin_one]
  decide

end Papers.arxiv_2607_17123
