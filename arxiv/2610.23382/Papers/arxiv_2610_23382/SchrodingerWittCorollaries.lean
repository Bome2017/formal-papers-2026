module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Abror Khudoyberdiyev,
   Zarina Shermatova, "Quasi-derivations of the (extended) Schrödinger--Witt algebras",
   arXiv:2610.23382, https://arxiv.org/abs/2610.23382. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2610_23382/README.md.
-/

public import Papers.arxiv_2610_23382.SchrodingerWittQuasiDerivations

import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\delta$-Derivations and Direct-Sum Decomposition of $\mathrm{QDer}(\mathrm{SV}(\varepsilon))$

This module establishes the $\delta$-derivation classification and the four-summand direct-sum
decomposition of $\mathrm{QDer}(\mathrm{SV}(\varepsilon))$ ($\varepsilon \in \{0, \tfrac{1}{2}\}$)
over $\mathbb{C}$ under standard Lean axioms:

1. **Classification of $\delta$-derivations**: complete determination of
   $\Delta_\delta(\mathrm{SV}(\varepsilon))$ for every $\delta \in \mathbb{C}$, recovering in
   particular $\Delta_{1/2}(\mathrm{SV}(\varepsilon)) = \mathrm{Span}_{\mathbb{C}}\{\mathrm{Id}\}$.
2. **Direct-sum decomposition of $\mathrm{QDer}(\mathrm{SV}(\varepsilon))$**: definition of the
   complementary subspace $\mathcal{Q}(\mathrm{SV}(\varepsilon))$ spanned by
   $\{\Omega_t, \Psi_t \mid t \neq 0\} \cup \{\Theta_s \mid s \in \varepsilon + \mathbb{Z}\}$, the
   internal four-summand decomposition
   $\mathrm{QDer}(\mathrm{SV}(\varepsilon)) = \mathrm{Der}(\mathrm{SV}(\varepsilon)) \oplus
   \Delta_{1/2}(\mathrm{SV}(\varepsilon)) \oplus \mathcal{Q}(\mathrm{SV}(\varepsilon)) \oplus
   \mathrm{Hom}_{\mathbb{C}}(\mathrm{SV}(\varepsilon), Z(\mathrm{SV}(\varepsilon)))$, and strict
   containment over the sum of derivations, $\tfrac{1}{2}$-derivations, and central maps.

## Main declarations

* `Papers.arxiv_2610_23382.sv_deltaDerivationSubmodule_one`,
  `Papers.arxiv_2610_23382.sv_isDeltaDerivation_half_iff`,
  `Papers.arxiv_2610_23382.sv_deltaDerivationSubmodule_half`,
  `Papers.arxiv_2610_23382.sv_eq_zero_of_isDeltaDerivation_of_ne`,
  `Papers.arxiv_2610_23382.sv_deltaDerivationSubmodule_eq_bot`,
  `Papers.arxiv_2610_23382.sv_deltaDerivationSubmodule_eq`.
* `Papers.arxiv_2610_23382.svExtraQuasiSubmodule`,
  `Papers.arxiv_2610_23382.mem_svExtraQuasiSubmodule_iff`,
  `Papers.arxiv_2610_23382.svQuasiDirectSummands`,
  `Papers.arxiv_2610_23382.sv_isInternal_quasiDerivation_decomp`,
  `Papers.arxiv_2610_23382.sv_quasiDerivationSubmodule_eq_sup`,
  `Papers.arxiv_2610_23382.sv_der_sup_half_sup_central_lt_quasiDerivation`.

## Source correspondence

* Section 2: $\tfrac{1}{2}$-derivations of $\mathrm{SV}(\varepsilon)$ —
  `sv_isDeltaDerivation_half_iff`, `sv_deltaDerivationSubmodule_half`.
* Subsection 2.2: direct-sum decomposition of
  $\mathrm{QDer}(\mathrm{SV}(\varepsilon))$ — `svExtraQuasiSubmodule`,
  `mem_svExtraQuasiSubmodule_iff`, `svQuasiDirectSummands`,
  `sv_isInternal_quasiDerivation_decomp`, `sv_quasiDerivationSubmodule_eq_sup`,
  `sv_der_sup_half_sup_central_lt_quasiDerivation`.
* Subsection 2.3, Corollary —
  `sv_deltaDerivationSubmodule_one`, `sv_isDeltaDerivation_half_iff`,
  `sv_deltaDerivationSubmodule_half`, `sv_eq_zero_of_isDeltaDerivation_of_ne`,
  `sv_deltaDerivationSubmodule_eq_bot`, `sv_deltaDerivationSubmodule_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_23382

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Classification of $\delta$-Derivations of `SV(ε)` -/

private lemma evenDeg_zero_eq : evenDeg 0 = 0 := by
  calc evenDeg 0 = (evenDeg 0 + evenDeg 0) - evenDeg 0 := by abel
    _ = evenDeg (0 + 0) - evenDeg 0 := by rw [evenDeg_add_evenDeg]
    _ = 0 := by rw [add_zero, sub_self]

private lemma isHomogeneousLinearMap_smul_id {ε : ShiftParam} (c : ℂ) :
    IsHomogeneousLinearMap (svGrading ε) (evenDeg 0)
      (c • (LinearMap.id : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε)) := by
  rw [isHomogeneousLinearMap_iff, evenDeg_zero_eq]
  intro h x hx
  rw [add_zero, LinearMap.smul_apply, LinearMap.id_apply]
  exact Submodule.smul_mem _ c hx

private lemma sv_gradeProj_eq_zero_outside {ε : ShiftParam}
    (D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) (g : GradingGroup)
    (he : ∀ j : ℤ, g ≠ evenDeg j) (ho : ∀ s : ShiftedInt ε, g ≠ oddDeg s) :
    LieAlgebra.gradeProj (svGrading ε) D g = 0 := by
  have hev : ∀ m : ℤ, svGrading ε (g + evenDeg m) = ⊥ := fun m ↦ by
    have hgm : g + evenDeg m + evenDeg (-m) = g := by
      rw [add_assoc, evenDeg_add_evenDeg, add_neg_cancel, evenDeg_zero_eq, add_zero]
    refine svGrading_eq_bot_of_ne ε _ (fun k hk ↦ he (k - m) ?_)
      (fun r hr ↦ ho (shiftByInt (-m) r) ?_)
    · rw [← hgm, hk, evenDeg_add_evenDeg]; congr 1
    · rw [← hgm, hr, oddDeg_add_evenDeg]
  have hod : ∀ n : ShiftedInt ε, svGrading ε (g + oddDeg n) = ⊥ := fun n ↦ by
    have hgn : g + oddDeg n + oddDeg (-n) = g := by
      rw [add_assoc, oddDeg_add_oddDeg, addShiftedInt_neg_self, evenDeg_zero_eq, add_zero]
    refine svGrading_eq_bot_of_ne ε _ (fun k hk ↦ ho (shiftByInt k (-n)) ?_)
      (fun r hr ↦ he (addShiftedInt r (-n)) ?_)
    · rw [← hgn, hk, evenDeg_add_oddDeg]
    · rw [← hgn, hr, oddDeg_add_oddDeg]
  refine svLinearMap_ext (fun m ↦ ?_) (fun n ↦ ?_) (fun m ↦ ?_)
  · exact (Submodule.mem_bot ℂ).mp (hev m ▸
      LieAlgebra.gradeProj_mem (svGrading ε) D g (svL_mem_grading' m))
  · exact (Submodule.mem_bot ℂ).mp (hod n ▸
      LieAlgebra.gradeProj_mem (svGrading ε) D g (svY_mem_grading' n))
  · exact (Submodule.mem_bot ℂ).mp (hev m ▸
      LieAlgebra.gradeProj_mem (svGrading ε) D g (svM_mem_grading' m))

private lemma eq_of_svM_smul_eq {ε : ShiftParam} {k : ℤ} {b₁ b₂ : ℂ}
    (h : b₁ • svM (ε := ε) k = b₂ • svM k) : b₁ = b₂ := by
  simpa using congrArg (fun u ↦ (svBasis ε).repr u (.M k)) h

private lemma sv_even_deltaDerivation_ne_zero {ε : ShiftParam} {δ : ℂ}
    (hδ0 : δ ≠ 0) (hone : δ ≠ 1) {j : ℤ} (hj : j ≠ 0)
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hD : LieAlgebra.IsDeltaDerivation δ D)
    (hhom : IsHomogeneousLinearMap (svGrading ε) (evenDeg j) D) :
    D = 0 := by
  let c : ℂ := δ⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hδ0
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hone)
  have hqd : IsQuasiDerivationWith D (c • D) := isQuasiDerivationWith_of_isDeltaDerivation hδ0 hD
  obtain ⟨u, v, μ, ν, ζ, hζ, hsupp, hEq⟩ :=
    sv_even_quasiDerivation_of_ne_zero hj hqd.isQuasiDerivation hhom
  let D' : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    u • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svL j) +
      v • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svM j) +
      μ • svOmegaPrime j + ν • svPsiPrime j
  have hqd' : IsQuasiDerivationWith D D' := by
    rw [hEq]
    simpa only [D', add_zero] using
      (((((isQuasiDerivationWith_ad (svL j)).smul u).add
        ((isQuasiDerivationWith_ad (svM j)).smul v)).add
        ((isQuasiDerivationWith_svOmega j).smul μ)).add
        ((isQuasiDerivationWith_svPsi j).smul ν)).add hζ.isQuasiDerivationWith_zero
  have hD' : D' = c • D := hqd'.unique (sv_derivedSeries_one_eq_top ε) hqd
  have hM_rel : ∀ n : ℤ, n ≠ -j → -u * (n : ℂ) + μ = c * (-u * (n : ℂ)) := fun n hn ↦ by
    have hζn : ζ (svM n) = 0 := by
      rw [← svBasis_M]; exact hsupp (.M n) (by simp) (fun h ↦ hn (SVBasisIdx.M.inj h))
    have heval := LinearMap.congr_fun hD' (svM n)
    rw [LinearMap.smul_apply, hEq] at heval
    simp only [D', LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, hζn,
      sv_lie_L_M, sv_lie_M_M, svOmega_svM, svPsi_svM, svOmegaPrime_svM, svPsiPrime_svM,
      smul_zero, add_zero, smul_smul] at heval
    rw [show j + n = n + j by omega, ← add_smul] at heval
    have h := eq_of_svM_smul_eq heval
    linear_combination h
  have hm1 := hM_rel (1 - j) (by omega)
  have hm2 := hM_rel (2 - j) (by omega)
  push_cast at hm1 hm2
  have hu : u = 0 := by
    have hmul : (c - 1) * u = 0 := by linear_combination hm2 - hm1
    exact (mul_eq_zero.mp hmul).resolve_left hc1
  have hμ : μ = 0 := by rw [hu] at hm1; linear_combination hm1
  have hL_rel : ∀ m : ℤ, m ≠ -j →
      v * (j : ℂ) + ν * ((m + j : ℤ) : ℂ) = c * (v * (j : ℂ) + ν * (m : ℂ)) := fun m hm ↦ by
    have hζm : ζ (svL m) = 0 := by
      rw [← svBasis_L]; exact hsupp (.L m) (fun h ↦ hm (SVBasisIdx.L.inj h)) (by simp)
    have heval := LinearMap.congr_fun hD' (svL m)
    rw [LinearMap.smul_apply, hEq] at heval
    simp only [D', hu, hμ, zero_smul, zero_add, add_zero, LinearMap.add_apply,
      LinearMap.smul_apply, LieAlgebra.ad_apply, hζm, sv_lie_M_L, svPsi_svL, svPsiPrime_svL,
      smul_smul, smul_add] at heval
    rw [show j + m = m + j by omega, ← add_smul, ← add_smul] at heval
    have h := eq_of_svM_smul_eq heval
    linear_combination h
  have hl1 := hL_rel (1 - j) (by omega)
  have hl2 := hL_rel (2 - j) (by omega)
  push_cast at hl1 hl2
  have hν : ν = 0 := by
    have hmul : (c - 1) * ν = 0 := by linear_combination hl1 - hl2
    exact (mul_eq_zero.mp hmul).resolve_left hc1
  have hv : v = 0 := by
    rw [hν] at hl1
    have hmul : (c - 1) * ((j : ℂ) * v) = 0 := by linear_combination -hl1
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hc1)).resolve_left
      (Int.cast_ne_zero.mpr hj)
  have hDζ : D = ζ := by rw [hEq, hu, hv, hμ, hν]; simp
  have hD'0 : D' = 0 := by simp [D', hu, hv, hμ, hν]
  rw [hDζ, hD'0] at hD'
  have hζ0 : ζ = 0 := (smul_eq_zero.mp hD'.symm).resolve_left hc0
  rw [hDζ, hζ0]

private lemma sv_odd_deltaDerivation {ε : ShiftParam} {δ : ℂ}
    (hδ0 : δ ≠ 0) (hone : δ ≠ 1) (s : ShiftedInt ε)
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hD : LieAlgebra.IsDeltaDerivation δ D)
    (hhom : IsHomogeneousLinearMap (svGrading ε) (oddDeg s) D) :
    D = 0 := by
  let c : ℂ := δ⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hδ0
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hone)
  have hqd : IsQuasiDerivationWith D (c • D) := isQuasiDerivationWith_of_isDeltaDerivation hδ0 hD
  obtain ⟨w, γ, ζ, hζ, hsupp, hEq⟩ := sv_odd_quasiDerivation s hqd.isQuasiDerivation hhom
  let D' : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    w • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svY s) + γ • svThetaPrime s
  have hqd' : IsQuasiDerivationWith D D' := by
    rw [hEq]
    simpa only [D', add_zero] using
      (((isQuasiDerivationWith_ad (svY s)).smul w).add
        ((isQuasiDerivationWith_svTheta s).smul γ)).add hζ.isQuasiDerivationWith_zero
  have hD' : D' = c • D := hqd'.unique (sv_derivedSeries_one_eq_top ε) hqd
  have hL_rel : ∀ m : ℤ,
      w * ((s : ℂ) - (m : ℂ) / 2) + γ * (3 / 2 : ℂ) =
        c * (w * ((s : ℂ) - (m : ℂ) / 2) + γ) := fun m ↦ by
    have hζm : ζ (svL m) = 0 := by rw [← svBasis_L]; exact hsupp (.L m) (by simp)
    have heval := LinearMap.congr_fun hD' (svL m)
    rw [LinearMap.smul_apply, hEq] at heval
    simp only [D', LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, hζm, add_zero,
      sv_lie_Y_L, svTheta_svL, svThetaPrime_svL, smul_smul, ← add_smul] at heval
    have h := eq_of_svY_eq heval
    linear_combination h
  have hl0 := hL_rel 0
  have hl2 := hL_rel 2
  push_cast at hl0 hl2
  have hw : w = 0 := by
    have hmul : (c - 1) * w = 0 := by linear_combination hl2 - hl0
    exact (mul_eq_zero.mp hmul).resolve_left hc1
  let n₁ : ShiftedInt ε := shiftByInt 1 (-s)
  have hn₁ : n₁ ≠ -s := fun h ↦ by
    have hv := congrArg Subtype.val h
    simp only [n₁, val_shiftByInt, Int.cast_one] at hv
    have h10 : (1 : ℂ) = 0 := by linear_combination hv
    exact one_ne_zero h10
  have hζY : ζ (svY n₁) = 0 := by
    rw [← svBasis_Y]; exact hsupp (.Y n₁) (fun h ↦ hn₁ (SVBasisIdx.Y.inj h))
  have hevalY := LinearMap.congr_fun hD' (svY n₁)
  rw [LinearMap.smul_apply, hEq] at hevalY
  simp only [D', hw, zero_smul, zero_add, LinearMap.add_apply, LinearMap.smul_apply, hζY,
    add_zero, svTheta_svY, svThetaPrime_svY, smul_smul] at hevalY
  have hy_eq : γ * 2 = c * γ := eq_of_svM_smul_eq hevalY
  rw [hw] at hl0
  have hγ : γ = 0 := by linear_combination 2 * hy_eq - 2 * hl0
  have hDζ : D = ζ := by rw [hEq, hw, hγ]; simp
  have hD'0 : D' = 0 := by simp [D', hw, hγ]
  rw [hDζ, hD'0] at hD'
  have hζ0 : ζ = 0 := (smul_eq_zero.mp hD'.symm).resolve_left hc0
  rw [hDζ, hζ0]

private lemma sv_even_zero_deltaDerivation {ε : ShiftParam} {δ : ℂ}
    (hδ0 : δ ≠ 0) (hone : δ ≠ 1)
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hD : LieAlgebra.IsDeltaDerivation δ D)
    (hhom : IsHomogeneousLinearMap (svGrading ε) (evenDeg 0) D) :
    ∃ lam : ℂ, (2 - δ⁻¹) * lam = 0 ∧ D = lam • LinearMap.id := by
  let c : ℂ := δ⁻¹
  have hc0 : c ≠ 0 := inv_ne_zero hδ0
  have hc1 : c - 1 ≠ 0 := sub_ne_zero.mpr (inv_ne_one.mpr hone)
  have hqd : IsQuasiDerivationWith D (c • D) := isQuasiDerivationWith_of_isDeltaDerivation hδ0 hD
  obtain ⟨u, lam₁, lam₂, lam₃, lam, ζ, hζ, hsupp, hEq⟩ :=
    sv_even_quasiDerivation_zero hqd.isQuasiDerivation hhom
  let D' : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    u • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svL 0) +
      lam₁ • (svD1 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) +
      lam₂ • (svD2 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) +
      lam₃ • (svD3 ε : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) +
      ((2 : ℂ) * lam) • LinearMap.id
  have hqd' : IsQuasiDerivationWith D D' := by
    rw [hEq]
    simpa only [D', add_zero] using
      ((((((isQuasiDerivationWith_ad (svL 0)).smul u).add
        ((isQuasiDerivationWith_coe_lieDerivation (svD1 ε)).smul lam₁)).add
        ((isQuasiDerivationWith_coe_lieDerivation (svD2 ε)).smul lam₂)).add
        ((isQuasiDerivationWith_coe_lieDerivation (svD3 ε)).smul lam₃)).add
        (isQuasiDerivationWith_smul_id lam)).add hζ.isQuasiDerivationWith_zero
  have hD' : D' = c • D := hqd'.unique (sv_derivedSeries_one_eq_top ε) hqd
  have hL_rel : ∀ m : ℤ, m ≠ 0 →
      (-u * (m : ℂ) + 2 * lam = c * (-u * (m : ℂ) + lam)) ∧
        (lam₁ + lam₂ * (m : ℂ) = c * (lam₁ + lam₂ * (m : ℂ))) := fun m hm ↦ by
    have hζm : ζ (svL m) = 0 := by
      rw [← svBasis_L]; exact hsupp (.L m) (fun h ↦ hm (SVBasisIdx.L.inj h)) (by simp)
    have heval := LinearMap.congr_fun hD' (svL m)
    rw [LinearMap.smul_apply, hEq] at heval
    simp only [D', LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
      LieAlgebra.ad_apply, coe_lieDerivation_apply, hζm, add_zero, sv_lie_L_L, zero_add,
      Int.cast_zero, zero_sub, svD1_svL, svD2_svL, svD3_svL, smul_zero, smul_add,
      smul_smul] at heval
    have hrew : (u * -(m : ℂ) + 2 * lam) • svL (ε := ε) m +
        (lam₁ + lam₂ * (m : ℂ)) • svM m =
        (c * (u * -(m : ℂ)) + c * lam) • svL m +
          (c * lam₁ + c * (lam₂ * (m : ℂ))) • svM m := by
      refine eq_of_sub_eq_zero ?_
      rw [add_smul, add_smul, add_smul, add_smul, ← sub_eq_zero.mpr heval]
      abel
    obtain ⟨h1, h2⟩ := eq_of_svL_svM_eq hrew
    exact ⟨by linear_combination h1, by linear_combination h2⟩
  obtain ⟨h1L, h1M⟩ := hL_rel 1 one_ne_zero
  obtain ⟨h2L, h2M⟩ := hL_rel 2 (by omega)
  push_cast at h1L h1M h2L h2M
  have hu : u = 0 := by
    have hmul : (c - 1) * u = 0 := by linear_combination h2L - h1L
    exact (mul_eq_zero.mp hmul).resolve_left hc1
  have hlam_rel : (2 - c) * lam = 0 := by rw [hu] at h1L; linear_combination h1L
  have hlam₂ : lam₂ = 0 := by
    have hmul : (c - 1) * lam₂ = 0 := by linear_combination h1M - h2M
    exact (mul_eq_zero.mp hmul).resolve_left hc1
  have hlam₁ : lam₁ = 0 := by
    rw [hlam₂] at h1M
    have hmul : (c - 1) * lam₁ = 0 := by linear_combination -h1M
    exact (mul_eq_zero.mp hmul).resolve_left hc1
  let n₀ : ShiftedInt ε := mkShiftedInt ε 0
  have hζY : ζ (svY n₀) = 0 := by
    rw [← svBasis_Y]; exact hsupp (.Y n₀) (by simp) (by simp)
  have hevalY := LinearMap.congr_fun hD' (svY n₀)
  rw [LinearMap.smul_apply, hEq] at hevalY
  simp only [D', hu, hlam₁, hlam₂, zero_smul, zero_add, add_zero, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, coe_lieDerivation_apply, hζY, svD3_svY,
    smul_smul, ← add_smul] at hevalY
  have hy_eq : lam₃ + 2 * lam = c * lam₃ + c * lam := by
    linear_combination eq_of_svY_eq hevalY
  have hlam₃ : lam₃ = 0 := by
    have hmul : (c - 1) * lam₃ = 0 := by linear_combination -hy_eq + hlam_rel
    exact (mul_eq_zero.mp hmul).resolve_left hc1
  have hD_red : D = lam • LinearMap.id + ζ := by
    rw [hEq, hu, hlam₁, hlam₂, hlam₃]; simp
  have hD'_red : D' = ((2 : ℂ) * lam) • LinearMap.id := by
    simp [D', hu, hlam₁, hlam₂, hlam₃]
  have hζ0 : ζ = 0 := by
    have hcz : c • ζ = 0 := by
      refine LinearMap.ext fun x ↦ ?_
      have hx := LinearMap.congr_fun hD' x
      simp only [hD'_red, hD_red, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, smul_add, smul_smul] at hx
      have hsub : ((2 - c) * lam) • x = (c • ζ) x := by
        rw [sub_mul, sub_smul, hx, add_sub_cancel_left]; rfl
      rw [hlam_rel, zero_smul] at hsub
      exact hsub.symm
    exact (smul_eq_zero.mp hcz).resolve_left hc0
  rw [hζ0, add_zero] at hD_red
  exact ⟨lam, hlam_rel, hD_red⟩

/-- At $\delta = 1$, the $\delta$-derivation submodule of $\mathrm{SV}(\varepsilon)$ coincides with
`derivationEndSubmodule ℂ (SchrodingerWitt ε)`. -/
theorem sv_deltaDerivationSubmodule_one (ε : ShiftParam) :
    LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) 1 =
      derivationEndSubmodule ℂ (SchrodingerWitt ε) :=
  (derivationEndSubmodule_def ℂ (SchrodingerWitt ε)).symm

/-- Every $\tfrac{1}{2}$-derivation of $\mathrm{SV}(\varepsilon)$ is a scalar multiple of the
identity endomorphism. -/
theorem sv_isDeltaDerivation_half_iff {ε : ShiftParam}
    {φ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} :
    LieAlgebra.IsDeltaDerivation (1 / 2 : ℂ) φ ↔ ∃ c : ℂ, φ = c • LinearMap.id := by
  constructor
  · intro hφ
    have hhalf0 : (1 / 2 : ℂ) ≠ 0 := by norm_num
    have hhalf1 : (1 / 2 : ℂ) ≠ 1 := by norm_num
    obtain ⟨lam, _, h0⟩ := sv_even_zero_deltaDerivation hhalf0 hhalf1
      (IsDeltaDerivation.gradeProj (svGrading ε) hφ (evenDeg 0))
      (isHomogeneousLinearMap_gradeProj (svGrading ε) φ (evenDeg 0))
    refine ⟨lam, ext_of_forall_gradeProj_eq (svGrading ε) fun g ↦ ?_⟩
    by_cases hg0 : g = evenDeg 0
    · subst hg0
      rw [h0, (gradeProj_eq_self_iff_isHomogeneousLinearMap (svGrading ε)).mpr
        (isHomogeneousLinearMap_smul_id lam)]
    · rw [gradeProj_eq_zero_of_isHomogeneousLinearMap_ne (svGrading ε) (Ne.symm hg0)
        (isHomogeneousLinearMap_smul_id lam)]
      by_cases hj : ∃ j : ℤ, g = evenDeg j
      · rcases hj with ⟨j, rfl⟩
        exact sv_even_deltaDerivation_ne_zero hhalf0 hhalf1 (fun hj0 ↦ hg0 (congrArg evenDeg hj0))
          (IsDeltaDerivation.gradeProj (svGrading ε) hφ (evenDeg j))
          (isHomogeneousLinearMap_gradeProj (svGrading ε) φ (evenDeg j))
      · by_cases hs : ∃ s : ShiftedInt ε, g = oddDeg s
        · rcases hs with ⟨s, rfl⟩
          exact sv_odd_deltaDerivation hhalf0 hhalf1 s
            (IsDeltaDerivation.gradeProj (svGrading ε) hφ (oddDeg s))
            (isHomogeneousLinearMap_gradeProj (svGrading ε) φ (oddDeg s))
        · push Not at hj hs
          exact sv_gradeProj_eq_zero_outside φ g hj hs
  · rintro ⟨c, rfl⟩
    exact LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one (by norm_num) c

/-- The $\tfrac{1}{2}$-derivation submodule of $\mathrm{SV}(\varepsilon)$ is spanned by
`LinearMap.id`. -/
theorem sv_deltaDerivationSubmodule_half (ε : ShiftParam) :
    LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) (1 / 2 : ℂ) =
      Submodule.span ℂ {LinearMap.id} := by
  ext φ
  rw [LieAlgebra.mem_deltaDerivationSubmodule_iff, sv_isDeltaDerivation_half_iff,
    Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Every $\delta$-derivation of $\mathrm{SV}(\varepsilon)$ with $\delta \notin \{\tfrac{1}{2}, 1\}$
vanishes identically. -/
theorem sv_eq_zero_of_isDeltaDerivation_of_ne {ε : ShiftParam} {δ : ℂ}
    (hhalf : δ ≠ 1 / 2) (hone : δ ≠ 1)
    {φ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hφ : LieAlgebra.IsDeltaDerivation δ φ) : φ = 0 := by
  by_cases hδ0 : δ = 0
  · subst hδ0
    exact hφ.eq_zero_of_delta_eq_zero_of_derivedSeries_eq_top (sv_derivedSeries_one_eq_top ε)
  · refine ext_of_forall_gradeProj_eq (svGrading ε) fun g ↦ ?_
    rw [LieAlgebra.gradeProj_zero]
    by_cases hj : ∃ j : ℤ, g = evenDeg j
    · rcases hj with ⟨j, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        obtain ⟨lam, hrel, hEq⟩ := sv_even_zero_deltaDerivation hδ0 hone
          (IsDeltaDerivation.gradeProj (svGrading ε) hφ (evenDeg 0))
          (isHomogeneousLinearMap_gradeProj (svGrading ε) φ (evenDeg 0))
        have h2c : (2 : ℂ) - δ⁻¹ ≠ 0 := by
          intro h0
          have hinv : δ⁻¹ = 2 := by linear_combination -h0
          apply hhalf
          calc δ = (δ⁻¹)⁻¹ := (inv_inv δ).symm
            _ = 2⁻¹ := by rw [hinv]
            _ = 1 / 2 := by norm_num
        have hlam0 : lam = 0 := (mul_eq_zero.mp hrel).resolve_left h2c
        rw [hEq, hlam0, zero_smul]
      · exact sv_even_deltaDerivation_ne_zero hδ0 hone hj0
          (IsDeltaDerivation.gradeProj (svGrading ε) hφ (evenDeg j))
          (isHomogeneousLinearMap_gradeProj (svGrading ε) φ (evenDeg j))
    · by_cases hs : ∃ s : ShiftedInt ε, g = oddDeg s
      · rcases hs with ⟨s, rfl⟩
        exact sv_odd_deltaDerivation hδ0 hone s
          (IsDeltaDerivation.gradeProj (svGrading ε) hφ (oddDeg s))
          (isHomogeneousLinearMap_gradeProj (svGrading ε) φ (oddDeg s))
      · push Not at hj hs
        exact sv_gradeProj_eq_zero_outside φ g hj hs

/-- For $\delta \notin \{\tfrac{1}{2}, 1\}$, the $\delta$-derivation submodule of
$\mathrm{SV}(\varepsilon)$ is trivial. -/
theorem sv_deltaDerivationSubmodule_eq_bot {ε : ShiftParam} {δ : ℂ}
    (hhalf : δ ≠ 1 / 2) (hone : δ ≠ 1) :
    LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) δ = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  exact sv_eq_zero_of_isDeltaDerivation_of_ne hhalf hone
    (LieAlgebra.mem_deltaDerivationSubmodule_iff.mp hφ)

/-- Complete piecewise classification of $\Delta_\delta(\mathrm{SV}(\varepsilon))$ over
$\mathbb{C}$. -/
theorem sv_deltaDerivationSubmodule_eq (ε : ShiftParam) (δ : ℂ) :
    LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) δ =
      if δ = 1 then derivationEndSubmodule ℂ (SchrodingerWitt ε)
      else if δ = 1 / 2 then Submodule.span ℂ {LinearMap.id}
      else ⊥ := by
  split_ifs with h1 hhalf
  · subst h1; exact sv_deltaDerivationSubmodule_one ε
  · subst hhalf; exact sv_deltaDerivationSubmodule_half ε
  · exact sv_deltaDerivationSubmodule_eq_bot hhalf h1

/-! ### 2. Four-Summand Direct-Sum Decomposition of `QDer(SV(ε))` -/

/-- The complementary subspace $\mathcal{Q}(\mathrm{SV}(\varepsilon))$ of quasi-derivations spanned
by $\{\Omega_t \mid t \in \mathbb{Z} \setminus \{0\}\} \cup
\{\Psi_t \mid t \in \mathbb{Z} \setminus \{0\}\} \cup
\{\Theta_s \mid s \in \varepsilon + \mathbb{Z}\}$. -/
noncomputable def svExtraQuasiSubmodule (ε : ShiftParam) :
    Submodule ℂ (Module.End ℂ (SchrodingerWitt ε)) :=
  Submodule.span ℂ ({svOmega (ε := ε) t | (t : ℤ) (_ : t ≠ 0)} ∪
    {svPsi (ε := ε) t | (t : ℤ) (_ : t ≠ 0)} ∪
    {svTheta s | s : ShiftedInt ε})

/-- Definitional unfolding of `svExtraQuasiSubmodule`. -/
theorem svExtraQuasiSubmodule_def (ε : ShiftParam) :
    svExtraQuasiSubmodule ε =
      Submodule.span ℂ ({svOmega (ε := ε) t | (t : ℤ) (_ : t ≠ 0)} ∪
        {svPsi (ε := ε) t | (t : ℤ) (_ : t ≠ 0)} ∪
        {svTheta s | s : ShiftedInt ε}) := rfl

private lemma finsupp_sum_mem_span {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (f : ι →₀ ℂ) (T : ι → M) {S : Set M} (hT : ∀ i : ι, T i ∈ S) :
    (f.sum fun i c ↦ c • T i) ∈ Submodule.span ℂ S := by
  classical
  change (∑ i ∈ f.support, f i • T i) ∈ Submodule.span ℂ S
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ (f i) (Submodule.subset_span (hT i))

private lemma finsupp_sum_smul_add' {ι : Type} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (f₁ f₂ : ι →₀ ℂ) (T : ι → M) :
    ((f₁ + f₂).sum fun i c ↦ c • T i) =
      (f₁.sum fun i c ↦ c • T i) + (f₂.sum fun i c ↦ c • T i) :=
  Finsupp.sum_add_index' (fun i ↦ zero_smul ℂ (T i)) (fun i c₁ c₂ ↦ add_smul c₁ c₂ (T i))

private lemma finsupp_sum_smul_left' {ι : Type} {M : Type*} [AddCommGroup M] [Module ℂ M]
    (r : ℂ) (f : ι →₀ ℂ) (T : ι → M) :
    ((r • f).sum fun i c ↦ c • T i) = r • (f.sum fun i c ↦ c • T i) := by
  rw [Finsupp.sum_smul_index' (fun i ↦ zero_smul ℂ (T i)), Finsupp.smul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_smul r (f i) (T i)

/-- Membership characterization for `svExtraQuasiSubmodule ε` in terms of finitely supported
coefficient families on `{t : ℤ // t ≠ 0}` and `ShiftedInt ε`. -/
theorem mem_svExtraQuasiSubmodule_iff {ε : ShiftParam}
    {φ : Module.End ℂ (SchrodingerWitt ε)} :
    φ ∈ svExtraQuasiSubmodule ε ↔
      ∃ (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ),
        φ = α.sum (fun t c ↦ c • svOmega t.1) +
          β.sum (fun t c ↦ c • svPsi t.1) +
          γ.sum (fun s c ↦ c • svTheta s) := by
  rw [svExtraQuasiSubmodule_def]
  constructor
  · intro hφ
    induction hφ using Submodule.span_induction with
    | mem x hx =>
      rcases hx with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | ⟨s, rfl⟩
      · refine ⟨Finsupp.single ⟨t, ht⟩ 1, 0, 0, ?_⟩
        simp [Finsupp.sum_single_index]
      · refine ⟨0, Finsupp.single ⟨t, ht⟩ 1, 0, ?_⟩
        simp [Finsupp.sum_single_index]
      · refine ⟨0, 0, Finsupp.single s 1, ?_⟩
        simp [Finsupp.sum_single_index]
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨α₁, β₁, γ₁, rfl⟩
      rcases ih₂ with ⟨α₂, β₂, γ₂, rfl⟩
      refine ⟨α₁ + α₂, β₁ + β₂, γ₁ + γ₂, ?_⟩
      rw [finsupp_sum_smul_add', finsupp_sum_smul_add', finsupp_sum_smul_add']
      abel
    | smul r _ _ ih =>
      rcases ih with ⟨α, β, γ, rfl⟩
      refine ⟨r • α, r • β, r • γ, ?_⟩
      rw [finsupp_sum_smul_left', finsupp_sum_smul_left', finsupp_sum_smul_left',
        smul_add, smul_add]
  · rintro ⟨α, β, γ, rfl⟩
    refine add_mem (add_mem ?_ ?_) ?_
    · exact finsupp_sum_mem_span α (fun t ↦ svOmega t.1) fun t ↦ Or.inl (Or.inl ⟨t.1, t.2, rfl⟩)
    · exact finsupp_sum_mem_span β (fun t ↦ svPsi t.1) fun t ↦ Or.inl (Or.inr ⟨t.1, t.2, rfl⟩)
    · exact finsupp_sum_mem_span γ svTheta fun s ↦ Or.inr ⟨s, rfl⟩

/-- Every element of `svExtraQuasiSubmodule ε` is a quasi-derivation of $\mathrm{SV}(\varepsilon)$.
-/
theorem svExtraQuasiSubmodule_le_quasiDerivationSubmodule (ε : ShiftParam) :
    svExtraQuasiSubmodule ε ≤ quasiDerivationSubmodule ℂ (SchrodingerWitt ε) := by
  rw [svExtraQuasiSubmodule_def, Submodule.span_le]
  rintro φ ((⟨t, _, rfl⟩ | ⟨t, _, rfl⟩) | ⟨s, rfl⟩)
  · exact mem_quasiDerivationSubmodule_iff.mpr (isQuasiDerivationWith_svOmega t).isQuasiDerivation
  · exact mem_quasiDerivationSubmodule_iff.mpr (isQuasiDerivationWith_svPsi t).isQuasiDerivation
  · exact mem_quasiDerivationSubmodule_iff.mpr (isQuasiDerivationWith_svTheta s).isQuasiDerivation

private lemma deltaHalfSubmodule_le_quasiDerivationSubmodule (ε : ShiftParam) :
    LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) (1 / 2 : ℂ) ≤
      quasiDerivationSubmodule ℂ (SchrodingerWitt ε) := by
  rw [sv_deltaDerivationSubmodule_half, Submodule.span_singleton_le_iff_mem]
  exact mem_quasiDerivationSubmodule_iff.mpr isQuasiDerivation_id

/-- The four $\mathbb{C}$-submodules $\mathrm{Der}(\mathrm{SV}(\varepsilon))$,
$\Delta_{1/2}(\mathrm{SV}(\varepsilon))$, $\mathcal{Q}(\mathrm{SV}(\varepsilon))$, and
$\mathrm{Hom}_{\mathbb{C}}(\mathrm{SV}(\varepsilon), Z(\mathrm{SV}(\varepsilon)))$ pulled back to
`quasiDerivationSubmodule ℂ (SchrodingerWitt ε)`. -/
noncomputable def svQuasiDirectSummands (ε : ShiftParam) :
    Fin 4 → Submodule ℂ (quasiDerivationSubmodule ℂ (SchrodingerWitt ε)) :=
  ![(derivationEndSubmodule ℂ (SchrodingerWitt ε)).comap
      (quasiDerivationSubmodule ℂ (SchrodingerWitt ε)).subtype,
    (LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) (1 / 2 : ℂ)).comap
      (quasiDerivationSubmodule ℂ (SchrodingerWitt ε)).subtype,
    (svExtraQuasiSubmodule ε).comap
      (quasiDerivationSubmodule ℂ (SchrodingerWitt ε)).subtype,
    (centralMapSubmodule ℂ (SchrodingerWitt ε)).comap
      (quasiDerivationSubmodule ℂ (SchrodingerWitt ε)).subtype]

/-- Internal direct-sum decomposition
$\mathrm{QDer}(\mathrm{SV}(\varepsilon)) = \mathrm{Der}(\mathrm{SV}(\varepsilon)) \oplus
\Delta_{1/2}(\mathrm{SV}(\varepsilon)) \oplus \mathcal{Q}(\mathrm{SV}(\varepsilon)) \oplus
\mathrm{Hom}_{\mathbb{C}}(\mathrm{SV}(\varepsilon), Z(\mathrm{SV}(\varepsilon)))$. -/
theorem sv_isInternal_quasiDerivation_decomp (ε : ShiftParam) :
    DirectSum.IsInternal (svQuasiDirectSummands ε) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun s f hf hsum i hi ↦ ?_,
    eq_top_iff.mpr fun D _ ↦ ?_⟩
  · classical
    let g : Fin 4 → quasiDerivationSubmodule ℂ (SchrodingerWitt ε) :=
      fun j ↦ if j ∈ s then f j else 0
    have hg_mem : ∀ j : Fin 4, g j ∈ svQuasiDirectSummands ε j := fun j ↦ by
      dsimp [g]; split_ifs with hj
      · exact hf j hj
      · exact (svQuasiDirectSummands ε j).zero_mem
    have hg_sum : ∑ j : Fin 4, (g j : Module.End ℂ (SchrodingerWitt ε)) = 0 := by
      have hsub : ∑ j : Fin 4, g j = 0 := by
        dsimp [g]
        rw [Finset.sum_ite_mem, Finset.univ_inter, hsum]
      simpa only [map_sum, map_zero, Submodule.coe_subtype] using
        congrArg (quasiDerivationSubmodule ℂ (SchrodingerWitt ε)).subtype hsub
    have hg0 : (g 0 : Module.End ℂ (SchrodingerWitt ε)) ∈
        derivationEndSubmodule ℂ (SchrodingerWitt ε) := hg_mem 0
    obtain ⟨d, hd⟩ := LieAlgebra.isDeltaDerivation_one_iff_exists_lieDerivation.mp
      (mem_derivationEndSubmodule_iff.mp hg0)
    have hg1 : (g 1 : Module.End ℂ (SchrodingerWitt ε)) ∈
        LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) (1 / 2 : ℂ) := hg_mem 1
    obtain ⟨lam, hlam⟩ := sv_isDeltaDerivation_half_iff.mp
      (LieAlgebra.mem_deltaDerivationSubmodule_iff.mp hg1)
    have hg2 : (g 2 : Module.End ℂ (SchrodingerWitt ε)) ∈ svExtraQuasiSubmodule ε := hg_mem 2
    obtain ⟨α, β, γ, hq⟩ := mem_svExtraQuasiSubmodule_iff.mp hg2
    have hg3 : IsCentralMap (g 3 : Module.End ℂ (SchrodingerWitt ε)) :=
      mem_centralMapSubmodule_iff.mp (hg_mem 3)
    have hdecomp : svQuasiDecompMap d lam α β γ (g 3 : Module.End ℂ (SchrodingerWitt ε)) =
        svQuasiDecompMap 0 0 0 0 0 0 := by
      have hlhs : svQuasiDecompMap d lam α β γ (g 3 : Module.End ℂ (SchrodingerWitt ε)) =
          ∑ j : Fin 4, (g j : Module.End ℂ (SchrodingerWitt ε)) := by
        rw [Fin.sum_univ_four, svQuasiDecompMap_def, hd, ← hlam, hq]
        abel
      have hrhs : svQuasiDecompMap (ε := ε) 0 0 0 0 0 0 = 0 := by
        refine LinearMap.ext fun y ↦ ?_
        simp [svQuasiDecompMap_def]
      rw [hlhs, hg_sum, hrhs]
    have h0_cent : IsCentralMap (0 : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :=
      isCentralMap_iff.mpr fun _ ↦ (LieAlgebra.center ℂ (SchrodingerWitt ε)).zero_mem
    obtain ⟨hd0, hlam0, hα0, hβ0, hγ0, hζ0⟩ :=
      sv_quasiDerivation_decomp_unique hg3 h0_cent hdecomp
    have hgi : g i = 0 := by
      apply Subtype.ext
      fin_cases i
      · change (g 0 : Module.End ℂ (SchrodingerWitt ε)) = 0
        rw [← hd, hd0]; rfl
      · change (g 1 : Module.End ℂ (SchrodingerWitt ε)) = 0
        rw [hlam, hlam0, zero_smul]
      · change (g 2 : Module.End ℂ (SchrodingerWitt ε)) = 0
        rw [hq, hα0, hβ0, hγ0]; simp
      · exact hζ0
    simpa [g, hi] using hgi
  · obtain ⟨d, lam, α, β, γ, ζ, hζ, hEq⟩ :=
      sv_isQuasiDerivation_iff.mp (mem_quasiDerivationSubmodule_iff.mp D.2)
    let q : Module.End ℂ (SchrodingerWitt ε) :=
      α.sum (fun t c ↦ c • svOmega t.1) + β.sum (fun t c ↦ c • svPsi t.1) +
        γ.sum (fun s c ↦ c • svTheta s)
    have hq_extra : q ∈ svExtraQuasiSubmodule ε :=
      mem_svExtraQuasiSubmodule_iff.mpr ⟨α, β, γ, rfl⟩
    let p₀ : quasiDerivationSubmodule ℂ (SchrodingerWitt ε) :=
      ⟨(d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε),
        derivationEndSubmodule_le_quasiDerivationSubmodule
          (mem_derivationEndSubmodule_iff.mpr
            (LieAlgebra.isDeltaDerivation_one_of_lieDerivation d))⟩
    let p₁ : quasiDerivationSubmodule ℂ (SchrodingerWitt ε) :=
      ⟨lam • LinearMap.id, deltaHalfSubmodule_le_quasiDerivationSubmodule ε
        (LieAlgebra.mem_deltaDerivationSubmodule_iff.mpr
          (sv_isDeltaDerivation_half_iff.mpr ⟨lam, rfl⟩))⟩
    let p₂ : quasiDerivationSubmodule ℂ (SchrodingerWitt ε) :=
      ⟨q, svExtraQuasiSubmodule_le_quasiDerivationSubmodule ε hq_extra⟩
    let p₃ : quasiDerivationSubmodule ℂ (SchrodingerWitt ε) :=
      ⟨ζ, centralMapSubmodule_le_quasiDerivationSubmodule (mem_centralMapSubmodule_iff.mpr hζ)⟩
    have hD_eq : D = p₀ + p₁ + p₂ + p₃ := by
      apply Subtype.ext
      change (D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) =
        (d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) + lam • LinearMap.id + q + ζ
      rw [hEq, svQuasiDecompMap_def]
      dsimp [q]
      abel
    rw [hD_eq]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · exact Submodule.mem_iSup_of_mem 0
        (mem_derivationEndSubmodule_iff.mpr (LieAlgebra.isDeltaDerivation_one_of_lieDerivation d))
    · exact Submodule.mem_iSup_of_mem 1
        (LieAlgebra.mem_deltaDerivationSubmodule_iff.mpr
          (sv_isDeltaDerivation_half_iff.mpr ⟨lam, rfl⟩))
    · exact Submodule.mem_iSup_of_mem 2 hq_extra
    · exact Submodule.mem_iSup_of_mem 3 (mem_centralMapSubmodule_iff.mpr hζ)

/-- Ambient submodule equality
$\mathrm{QDer}(\mathrm{SV}(\varepsilon)) = \mathrm{Der}(\mathrm{SV}(\varepsilon)) \sqcup
\Delta_{1/2}(\mathrm{SV}(\varepsilon)) \sqcup \mathcal{Q}(\mathrm{SV}(\varepsilon)) \sqcup
\mathrm{Hom}_{\mathbb{C}}(\mathrm{SV}(\varepsilon), Z(\mathrm{SV}(\varepsilon)))$. -/
theorem sv_quasiDerivationSubmodule_eq_sup (ε : ShiftParam) :
    quasiDerivationSubmodule ℂ (SchrodingerWitt ε) =
      derivationEndSubmodule ℂ (SchrodingerWitt ε) ⊔
        LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) (1 / 2 : ℂ) ⊔
        svExtraQuasiSubmodule ε ⊔
        centralMapSubmodule ℂ (SchrodingerWitt ε) := by
  apply le_antisymm
  · intro D hD
    obtain ⟨d, lam, α, β, γ, ζ, hζ, rfl⟩ :=
      sv_isQuasiDerivation_iff.mp (mem_quasiDerivationSubmodule_iff.mp hD)
    have hd_mem : (d : Module.End ℂ (SchrodingerWitt ε)) ∈
        derivationEndSubmodule ℂ (SchrodingerWitt ε) :=
      mem_derivationEndSubmodule_iff.mpr (LieAlgebra.isDeltaDerivation_one_of_lieDerivation d)
    have hlam_mem : (lam • LinearMap.id : Module.End ℂ (SchrodingerWitt ε)) ∈
        LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) (1 / 2 : ℂ) :=
      LieAlgebra.mem_deltaDerivationSubmodule_iff.mpr (sv_isDeltaDerivation_half_iff.mpr ⟨lam, rfl⟩)
    have hq_mem : α.sum (fun t c ↦ c • svOmega t.1) + β.sum (fun t c ↦ c • svPsi t.1) +
        γ.sum (fun s c ↦ c • svTheta s) ∈ svExtraQuasiSubmodule ε :=
      mem_svExtraQuasiSubmodule_iff.mpr ⟨α, β, γ, rfl⟩
    have hζ_mem : ζ ∈ centralMapSubmodule ℂ (SchrodingerWitt ε) :=
      mem_centralMapSubmodule_iff.mpr hζ
    have hrew : svQuasiDecompMap d lam α β γ ζ =
        (d : Module.End ℂ (SchrodingerWitt ε)) + lam • LinearMap.id +
          (α.sum (fun t c ↦ c • svOmega t.1) + β.sum (fun t c ↦ c • svPsi t.1) +
            γ.sum (fun s c ↦ c • svTheta s)) + ζ := by
      rw [svQuasiDecompMap_def]; abel
    rw [hrew]
    exact Submodule.add_mem_sup
      (Submodule.add_mem_sup (Submodule.add_mem_sup hd_mem hlam_mem) hq_mem) hζ_mem
  · exact sup_le (sup_le (sup_le derivationEndSubmodule_le_quasiDerivationSubmodule
      (deltaHalfSubmodule_le_quasiDerivationSubmodule ε))
      (svExtraQuasiSubmodule_le_quasiDerivationSubmodule ε))
      centralMapSubmodule_le_quasiDerivationSubmodule

/-- The quasi-derivation space $\mathrm{QDer}(\mathrm{SV}(\varepsilon))$ strictly contains
$\mathrm{Der}(\mathrm{SV}(\varepsilon)) + \Delta_{1/2}(\mathrm{SV}(\varepsilon)) +
\mathrm{Hom}_{\mathbb{C}}(\mathrm{SV}(\varepsilon), Z(\mathrm{SV}(\varepsilon)))$. -/
theorem sv_der_sup_half_sup_central_lt_quasiDerivation (ε : ShiftParam) :
    derivationEndSubmodule ℂ (SchrodingerWitt ε) ⊔
      LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) (1 / 2 : ℂ) ⊔
      centralMapSubmodule ℂ (SchrodingerWitt ε) <
      quasiDerivationSubmodule ℂ (SchrodingerWitt ε) := by
  refine lt_of_le_not_ge (sup_le (sup_le derivationEndSubmodule_le_quasiDerivationSubmodule
    (deltaHalfSubmodule_le_quasiDerivationSubmodule ε))
    centralMapSubmodule_le_quasiDerivationSubmodule) fun hge ↦ ?_
  have hmem : svOmega (ε := ε) 1 ∈
      derivationEndSubmodule ℂ (SchrodingerWitt ε) ⊔
        LieAlgebra.deltaDerivationSubmodule ℂ (SchrodingerWitt ε) (1 / 2 : ℂ) ⊔
        centralMapSubmodule ℂ (SchrodingerWitt ε) :=
    hge (mem_quasiDerivationSubmodule_iff.mpr (isQuasiDerivationWith_svOmega 1).isQuasiDerivation)
  rcases Submodule.mem_sup.mp hmem with ⟨u, hu, ζ, hζ, huζ⟩
  rcases Submodule.mem_sup.mp hu with ⟨φ, hφ, ψ, hψ, rfl⟩
  obtain ⟨d, rfl⟩ := LieAlgebra.isDeltaDerivation_one_iff_exists_lieDerivation.mp
    (mem_derivationEndSubmodule_iff.mp hφ)
  obtain ⟨lam, rfl⟩ := sv_isDeltaDerivation_half_iff.mp
    (LieAlgebra.mem_deltaDerivationSubmodule_iff.mp hψ)
  have hcent : IsCentralMap ζ := mem_centralMapSubmodule_iff.mp hζ
  have h0_cent : IsCentralMap (0 : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :=
    isCentralMap_iff.mpr fun _ ↦ (LieAlgebra.center ℂ (SchrodingerWitt ε)).zero_mem
  let α₁ : {t : ℤ // t ≠ 0} →₀ ℂ := Finsupp.single ⟨1, one_ne_zero⟩ 1
  have heq : svQuasiDecompMap d lam 0 0 0 ζ = svQuasiDecompMap 0 0 α₁ 0 0 0 := by
    refine LinearMap.ext fun y ↦ ?_
    have hy := LinearMap.congr_fun huζ y
    have hα₁ : (α₁.sum fun t c ↦ c • svOmega (ε := ε) t.1) = svOmega 1 := by
      simp [α₁, Finsupp.sum_single_index]
    rw [svQuasiDecompMap_def, svQuasiDecompMap_def, hα₁]
    simpa using hy
  have huniq := sv_quasiDerivation_decomp_unique hcent h0_cent heq
  have h10 : (0 : ℂ) = 1 := by
    simpa [α₁] using DFunLike.congr_fun huniq.2.2.1 ⟨1, one_ne_zero⟩
  exact zero_ne_one h10

end Papers.arxiv_2610_23382
