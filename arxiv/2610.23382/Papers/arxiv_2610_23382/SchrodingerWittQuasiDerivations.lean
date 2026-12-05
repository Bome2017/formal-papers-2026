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

public import Mathlib.Algebra.DirectSum.Internal
public import Papers.arxiv_2610_23382.SchrodingerWittHomogeneous

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Quasi-Derivations and Derivations of the Schrödinger--Witt Algebras

This module classifies all quasi-derivations and derivations of the Schrödinger--Witt Lie algebras
$\mathrm{SV}(\varepsilon)$ over $\mathbb{C}$ (for $\varepsilon \in \{0, \tfrac{1}{2}\}$) under
standard Lean axioms, building on `SchrodingerWittHomogeneous`:

1. **Complete structure of $\mathrm{QDer}(\mathrm{SV}(\varepsilon))$**: existence, explicit basis
   formulas, associated-map formula, and uniqueness of the decomposition
   $D = d + \lambda\,\mathrm{Id} + \sum_{t \neq 0} \alpha_t \Omega_t +
   \sum_{t \neq 0} \beta_t \Psi_t + \sum_{s \in \varepsilon + \mathbb{Z}} \gamma_s \Theta_s +
   \zeta$.
2. **Derivation structure of $\mathrm{SV}(\varepsilon)$**: deduction of the decomposition
   $\mathrm{Der}(\mathrm{SV}(\varepsilon)) = \mathrm{Inn}(\mathrm{SV}(\varepsilon)) \oplus
   \mathrm{Span}_{\mathbb{C}}\{D_1\} \oplus \mathrm{Span}_{\mathbb{C}}\{D_2\} \oplus
   \mathrm{Span}_{\mathbb{C}}\{D_3\}$ as an internal direct sum of $\mathbb{C}$-submodules.

## Main declarations

* `Papers.arxiv_2610_23382.svQuasiDecompMap`,
  `Papers.arxiv_2610_23382.svQuasiDecompAssocMap`,
  `Papers.arxiv_2610_23382.isQuasiDerivationWith_svQuasiDecompMap`,
  `Papers.arxiv_2610_23382.sv_isQuasiDerivation_iff`,
  `Papers.arxiv_2610_23382.sv_quasiDerivation_decomp_unique`.
* `Papers.arxiv_2610_23382.sv_derivation_exists_inner_add_outer`,
  `Papers.arxiv_2610_23382.sv_inner_outer_unique`,
  `Papers.arxiv_2610_23382.svOuterSubspaces`,
  `Papers.arxiv_2610_23382.sv_isInternal_derivation_decomp`.

## Source correspondence

* Section 2: derivation decomposition of $\mathrm{SV}(\varepsilon)$ into inner
  derivations and outer derivations $D_1, D_2, D_3$ — `sv_derivation_exists_inner_add_outer`,
  `sv_inner_outer_unique`, `svOuterSubspaces`, `sv_isInternal_derivation_decomp`.
* Subsection 2.2, Theorem — `svQuasiDecompMap`,
  `svQuasiDecompAssocMap`, `isQuasiDerivationWith_svQuasiDecompMap`, `assocMap_svQuasiDecompMap`,
  `sv_isQuasiDerivation_iff_exists`, `sv_isQuasiDerivation_iff`,
  `sv_quasiDerivation_decomp_unique`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_23382

/-! ### 1. Assembly Map and Associated Quasi-Derivation -/

/-- Assembly map $d + \lambda\,\mathrm{Id} + \sum_{t \neq 0} \alpha_t \Omega_t +
\sum_{t \neq 0} \beta_t \Psi_t + \sum_{s \in \varepsilon + \mathbb{Z}} \gamma_s \Theta_s + \zeta$
for the classification of quasi-derivations of $\mathrm{SV}(\varepsilon)$. -/
@[expose] noncomputable def svQuasiDecompMap {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
    (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) + lam • LinearMap.id +
    α.sum (fun t c ↦ c • svOmega t.1) + β.sum (fun t c ↦ c • svPsi t.1) +
    γ.sum (fun s c ↦ c • svTheta s) + ζ

/-- Definitional unfolding of `svQuasiDecompMap`. -/
theorem svQuasiDecompMap_def {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
    (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :
    svQuasiDecompMap d lam α β γ ζ =
      (d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) + lam • LinearMap.id +
        α.sum (fun t c ↦ c • svOmega t.1) + β.sum (fun t c ↦ c • svPsi t.1) +
        γ.sum (fun s c ↦ c • svTheta s) + ζ := rfl

/-- Associated linear map $d + 2\lambda\,\mathrm{Id} + \sum_{t \neq 0} \alpha_t \Omega'_t +
\sum_{t \neq 0} \beta_t \Psi'_t + \sum_{s \in \varepsilon + \mathbb{Z}} \gamma_s \Theta'_s$
corresponding to `svQuasiDecompMap d lam α β γ ζ`. -/
@[expose] noncomputable def svQuasiDecompAssocMap {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ) :
    SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
  (d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) + ((2 : ℂ) * lam) • LinearMap.id +
    α.sum (fun t c ↦ c • svOmegaPrime t.1) + β.sum (fun t c ↦ c • svPsiPrime t.1) +
    γ.sum (fun s c ↦ c • svThetaPrime s)

/-- Definitional unfolding of `svQuasiDecompAssocMap`. -/
theorem svQuasiDecompAssocMap_def {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ) :
    svQuasiDecompAssocMap d lam α β γ =
      (d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) + ((2 : ℂ) * lam) • LinearMap.id +
        α.sum (fun t c ↦ c • svOmegaPrime t.1) + β.sum (fun t c ↦ c • svPsiPrime t.1) +
        γ.sum (fun s c ↦ c • svThetaPrime s) := rfl

private lemma finsupp_sum_linearMap_apply {ι M N : Type*} [AddCommMonoid M] [Module ℂ M]
    [AddCommMonoid N] [Module ℂ N] (f : ι →₀ ℂ) (T : ι → M →ₗ[ℂ] N) (x : M) :
    (f.sum fun i c ↦ c • T i) x = f.sum fun i c ↦ c • T i x := by
  change (∑ i ∈ f.support, f i • T i) x = ∑ i ∈ f.support, f i • T i x
  simp [LinearMap.sum_apply]

private lemma finsupp_sum_const_zero {ι M : Type*} [AddCommMonoid M] (f : ι →₀ ℂ) :
    (f.sum fun _ _ ↦ (0 : M)) = 0 := by
  simp [Finsupp.sum]

private lemma finsupp_sum_smul_add {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (f₁ f₂ : ι →₀ ℂ) (T : ι → M) :
    ((f₁ + f₂).sum fun i c ↦ c • T i) =
      (f₁.sum fun i c ↦ c • T i) + (f₂.sum fun i c ↦ c • T i) :=
  Finsupp.sum_add_index' (fun i ↦ zero_smul ℂ (T i)) (fun i c₁ c₂ ↦ add_smul c₁ c₂ (T i))

private lemma finsupp_sum_smul_sub {ι M : Type*} [AddCommGroup M] [Module ℂ M]
    (f₁ f₂ : ι →₀ ℂ) (T : ι → M) :
    ((f₁ - f₂).sum fun i c ↦ c • T i) =
      (f₁.sum fun i c ↦ c • T i) - (f₂.sum fun i c ↦ c • T i) :=
  Finsupp.sum_sub_index fun i c₁ c₂ ↦ sub_smul c₁ c₂ (T i)

private lemma svQuasiDecompMap_add {ε : ShiftParam}
    (d₁ d₂ : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam₁ lam₂ : ℂ)
    (α₁ α₂ β₁ β₂ : {t : ℤ // t ≠ 0} →₀ ℂ) (γ₁ γ₂ : ShiftedInt ε →₀ ℂ)
    (ζ₁ ζ₂ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :
    svQuasiDecompMap (d₁ + d₂) (lam₁ + lam₂) (α₁ + α₂) (β₁ + β₂) (γ₁ + γ₂) (ζ₁ + ζ₂) =
      svQuasiDecompMap d₁ lam₁ α₁ β₁ γ₁ ζ₁ + svQuasiDecompMap d₂ lam₂ α₂ β₂ γ₂ ζ₂ := by
  refine LinearMap.ext fun y ↦ ?_
  simp only [svQuasiDecompMap_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    coe_lieDerivation_apply, LieDerivation.add_apply, finsupp_sum_smul_add, add_smul]
  abel

private lemma svQuasiDecompMap_sub {ε : ShiftParam}
    (d₁ d₂ : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam₁ lam₂ : ℂ)
    (α₁ α₂ β₁ β₂ : {t : ℤ // t ≠ 0} →₀ ℂ) (γ₁ γ₂ : ShiftedInt ε →₀ ℂ)
    (ζ₁ ζ₂ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :
    svQuasiDecompMap (d₁ - d₂) (lam₁ - lam₂) (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂) (ζ₁ - ζ₂) =
      svQuasiDecompMap d₁ lam₁ α₁ β₁ γ₁ ζ₁ - svQuasiDecompMap d₂ lam₂ α₂ β₂ γ₂ ζ₂ := by
  refine LinearMap.ext fun y ↦ ?_
  simp only [svQuasiDecompMap_def, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, coe_lieDerivation_apply, LieDerivation.sub_apply, finsupp_sum_smul_sub,
    sub_smul]
  abel

/-- Explicit evaluation of `svQuasiDecompMap` on $L_m$. -/
theorem svQuasiDecompMap_svL {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
    (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) (m : ℤ) :
    svQuasiDecompMap d lam α β γ ζ (svL m) =
      d (svL m) + lam • svL m + α.sum (fun t c ↦ c • svL (m + t.1)) +
        β.sum (fun t c ↦ (c * (m : ℂ)) • svM (m + t.1)) +
        γ.sum (fun s c ↦ c • svY (shiftByInt m s)) + ζ (svL m) := by
  rw [svQuasiDecompMap_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    coe_lieDerivation_apply, finsupp_sum_linearMap_apply, svOmega_svL, svPsi_svL, svTheta_svL,
    smul_smul]

/-- Explicit evaluation of `svQuasiDecompMap` on $Y_n$. -/
theorem svQuasiDecompMap_svY {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
    (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) (n : ShiftedInt ε) :
    svQuasiDecompMap d lam α β γ ζ (svY n) =
      d (svY n) + lam • svY n +
        (1 / 2 : ℂ) • α.sum (fun t c ↦ c • svY (shiftByInt t.1 n)) +
        γ.sum (fun s c ↦ c • svM (addShiftedInt n s)) + ζ (svY n) := by
  rw [svQuasiDecompMap_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    coe_lieDerivation_apply, finsupp_sum_linearMap_apply, svOmega_svY, svPsi_svY, svTheta_svY,
    smul_zero, finsupp_sum_const_zero, add_zero]
  have hhalf : α.sum (fun t c ↦ c • (1 / 2 : ℂ) • svY (shiftByInt t.1 n)) =
      (1 / 2 : ℂ) • α.sum (fun t c ↦ c • svY (shiftByInt t.1 n)) := by
    change ∑ t ∈ α.support, α t • (1 / 2 : ℂ) • svY (shiftByInt t.1 n) =
      (1 / 2 : ℂ) • ∑ t ∈ α.support, α t • svY (shiftByInt t.1 n)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun t _ ↦ smul_comm (α t) (1 / 2 : ℂ) _
  rw [hhalf]

/-- Explicit evaluation of `svQuasiDecompMap` on $M_m$. -/
theorem svQuasiDecompMap_svM {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
    (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) (m : ℤ) :
    svQuasiDecompMap d lam α β γ ζ (svM m) =
      d (svM m) + lam • svM m + ζ (svM m) := by
  rw [svQuasiDecompMap_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    coe_lieDerivation_apply, finsupp_sum_linearMap_apply, svOmega_svM, svPsi_svM, svTheta_svM,
    smul_zero, finsupp_sum_const_zero, add_zero]

private lemma isQuasiDerivationWith_finsupp_sum {ε : ShiftParam} {ι : Type*}
    (f : ι →₀ ℂ) (T T' : ι → SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε)
    (hT : ∀ i : ι, IsQuasiDerivationWith (T i) (T' i)) :
    IsQuasiDerivationWith (f.sum fun i c ↦ c • T i) (f.sum fun i c ↦ c • T' i) := by
  classical
  change IsQuasiDerivationWith (∑ i ∈ f.support, f i • T i) (∑ i ∈ f.support, f i • T' i)
  refine Finset.induction_on f.support isQuasiDerivationWith_zero fun i s his ih ↦ ?_
  rw [Finset.sum_insert his, Finset.sum_insert his]
  exact (hT i |>.smul (f i)).add ih

/-- Whenever $\zeta$ is central, `svQuasiDecompMap d lam α β γ ζ` is a quasi-derivation of
$\mathrm{SV}(\varepsilon)$ with associated map `svQuasiDecompAssocMap d lam α β γ`. -/
theorem isQuasiDerivationWith_svQuasiDecompMap {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
    {ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} (hζ : IsCentralMap ζ) :
    IsQuasiDerivationWith (svQuasiDecompMap d lam α β γ ζ)
      (svQuasiDecompAssocMap d lam α β γ) := by
  have hd := isQuasiDerivationWith_coe_lieDerivation d
  have hlam := isQuasiDerivationWith_smul_id (R := ℂ) (L := SchrodingerWitt ε) lam
  have hα := isQuasiDerivationWith_finsupp_sum α
    (fun t ↦ svOmega (ε := ε) t.1) (fun t ↦ svOmegaPrime (ε := ε) t.1)
    (fun t ↦ isQuasiDerivationWith_svOmega t.1)
  have hβ := isQuasiDerivationWith_finsupp_sum β
    (fun t ↦ svPsi (ε := ε) t.1) (fun t ↦ svPsiPrime (ε := ε) t.1)
    (fun t ↦ isQuasiDerivationWith_svPsi t.1)
  have hγ := isQuasiDerivationWith_finsupp_sum γ svTheta svThetaPrime isQuasiDerivationWith_svTheta
  simpa only [svQuasiDecompMap_def, svQuasiDecompAssocMap_def, add_zero] using
    ((((hd.add hlam).add hα).add hβ).add hγ).add hζ.isQuasiDerivationWith_zero

/-- Formula for `assocMap` on `svQuasiDecompMap d lam α β γ ζ` when $\zeta$ is central. -/
theorem assocMap_svQuasiDecompMap {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
    {ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} (hζ : IsCentralMap ζ) :
    assocMap (sv_derivedSeries_one_eq_top ε)
      ⟨svQuasiDecompMap d lam α β γ ζ,
        mem_quasiDerivationSubmodule_iff.mpr
          (isQuasiDerivationWith_svQuasiDecompMap d lam α β γ hζ).isQuasiDerivation⟩ =
      svQuasiDecompAssocMap d lam α β γ :=
  (assocMap_eq_iff (sv_derivedSeries_one_eq_top ε)).mpr
    (isQuasiDerivationWith_svQuasiDecompMap d lam α β γ hζ)

/-! ### 2. Main Theorem on Quasi-Derivations of `SV(ε)` -/

private lemma evenDeg_zero : evenDeg 0 = 0 := by
  calc evenDeg 0 = (evenDeg 0 + evenDeg 0) - evenDeg 0 := by abel
    _ = evenDeg (0 + 0) - evenDeg 0 := by rw [evenDeg_add_evenDeg]
    _ = 0 := by rw [add_zero, sub_self]

private lemma sv_gradeProj_eq_zero_of_ne {ε : ShiftParam}
    (D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) (g : GradingGroup)
    (he : ∀ j : ℤ, g ≠ evenDeg j) (ho : ∀ s : ShiftedInt ε, g ≠ oddDeg s) :
    LieAlgebra.gradeProj (svGrading ε) D g = 0 := by
  have hev : ∀ m : ℤ, svGrading ε (g + evenDeg m) = ⊥ := fun m ↦ by
    have hgm : g + evenDeg m + evenDeg (-m) = g := by
      rw [add_assoc, evenDeg_add_evenDeg, add_neg_cancel, evenDeg_zero, add_zero]
    refine svGrading_eq_bot_of_ne ε _ (fun k hk ↦ he (k - m) ?_)
      (fun r hr ↦ ho (shiftByInt (-m) r) ?_)
    · rw [← hgm, hk, evenDeg_add_evenDeg]; congr 1
    · rw [← hgm, hr, oddDeg_add_evenDeg]
  have hod : ∀ n : ShiftedInt ε, svGrading ε (g + oddDeg n) = ⊥ := fun n ↦ by
    have hgn : g + oddDeg n + oddDeg (-n) = g := by
      rw [add_assoc, oddDeg_add_oddDeg, addShiftedInt_neg_self, evenDeg_zero, add_zero]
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

private lemma even_piece_isCentral_of_vanish {ε : ShiftParam} {j : ℤ}
    (hj0 : j ≠ 0) (hj1 : j ≠ -1) {u v μ ν : ℂ}
    {ζ F : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} (hζ : IsCentralMap ζ)
    (hsupp : ∀ i : SVBasisIdx ε, i ≠ .L (-j) → i ≠ .M (-j) → ζ (svBasis ε i) = 0)
    (hF : F = u • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svL j) +
      v • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svM j) + μ • svOmega j + ν • svPsi j + ζ)
    (hF0 : F (svL 0) = 0) (hF1 : F (svL 1) = 0) :
    IsCentralMap F := by
  have evalL : ∀ m : ℤ, F (svL m) = 0 → m ≠ -j →
      u * ((j : ℂ) - (m : ℂ)) + μ = 0 ∧ v * (j : ℂ) + ν * (m : ℂ) = 0 := fun m hFm hm ↦ by
    have hζm : ζ (svL m) = 0 := by
      rw [← svBasis_L]; exact hsupp (.L m) (fun hc ↦ hm (SVBasisIdx.L.inj hc)) (by simp)
    have hm_eq : (u * ((j : ℂ) - (m : ℂ)) + μ) • svL (ε := ε) (m + j) +
        (v * (j : ℂ) + ν * (m : ℂ)) • svM (m + j) =
        (0 : ℂ) • svL (m + j) + (0 : ℂ) • svM (m + j) := by
      rw [zero_smul, zero_smul, zero_add, ← hFm, hF]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, hζm, add_zero,
        sv_lie_L_L, sv_lie_M_L, svOmega_svL, svPsi_svL, smul_smul]
      rw [show j + m = m + j by omega, add_smul, add_smul]
      abel
    exact eq_of_svL_svM_eq hm_eq
  obtain ⟨h0L, h0M⟩ := evalL 0 hF0 (by omega)
  obtain ⟨h1L, h1M⟩ := evalL 1 hF1 (by omega)
  push_cast at h0L h0M h1L h1M
  have hu : u = 0 := by linear_combination h0L - h1L
  have hμ : μ = 0 := by rw [hu] at h0L; linear_combination h0L
  have hv : v = 0 := (mul_eq_zero.mp (by linear_combination h0M)).resolve_right
    (Int.cast_ne_zero.mpr hj0)
  have hν : ν = 0 := by rw [hv] at h1M; linear_combination h1M
  have hFζ : F = ζ := by rw [hF, hu, hv, hμ, hν]; simp
  exact hFζ ▸ hζ

private lemma odd_piece_isCentral_of_vanish {ε : ShiftParam} {s : ShiftedInt ε} {w γ : ℂ}
    {ζ F : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} (hζ : IsCentralMap ζ)
    (hsupp : ∀ i : SVBasisIdx ε, i ≠ .Y (-s) → ζ (svBasis ε i) = 0)
    (hF : F = w • LieAlgebra.ad ℂ (SchrodingerWitt ε) (svY s) + γ • svTheta s + ζ)
    (hF0 : F (svL 0) = 0) (hF1 : F (svL 1) = 0) :
    IsCentralMap F := by
  have evalL : ∀ m : ℤ, F (svL m) = 0 → w * ((s : ℂ) - (m : ℂ) / 2) + γ = 0 := fun m hFm ↦ by
    have hζm : ζ (svL m) = 0 := by rw [← svBasis_L]; exact hsupp (.L m) (by simp)
    have hm_eq : (w * ((s : ℂ) - (m : ℂ) / 2) + γ) • svY (shiftByInt m s) =
        (0 : ℂ) • svY (shiftByInt m s) := by
      rw [zero_smul, ← hFm, hF]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LieAlgebra.ad_apply, hζm, add_zero,
        sv_lie_Y_L, svTheta_svL, smul_smul, ← add_smul]
    exact eq_of_svY_eq hm_eq
  have h0 := evalL 0 hF0
  have h1 := evalL 1 hF1
  push_cast at h0 h1
  have hw : w = 0 := by linear_combination 2 * h0 - 2 * h1
  have hγ : γ = 0 := by rw [hw] at h0; linear_combination h0
  have hFζ : F = ζ := by rw [hF, hw, hγ]; simp
  exact hFζ ▸ hζ

private def svInnerOuterDecomposable {ε : ShiftParam}
    (F : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) : Prop :=
  ∃ (x : SchrodingerWitt ε) (lam₁ lam₂ lam₃ lam : ℂ)
    (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
    (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε),
    IsCentralMap ζ ∧
    F = svQuasiDecompMap
      (LieDerivation.ad ℂ (SchrodingerWitt ε) x + lam₁ • svD1 ε + lam₂ • svD2 ε + lam₃ • svD3 ε)
      lam α β γ ζ

private lemma svInnerOuterDecomposable_zero {ε : ShiftParam} :
    svInnerOuterDecomposable (0 : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0,
    isCentralMap_iff.mpr fun _ ↦ (LieAlgebra.center ℂ (SchrodingerWitt ε)).zero_mem, by
    refine LinearMap.ext fun y ↦ ?_
    simp [svQuasiDecompMap_def]⟩

private lemma svInnerOuterDecomposable_add {ε : ShiftParam}
    {F₁ F₂ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (h₁ : svInnerOuterDecomposable F₁) (h₂ : svInnerOuterDecomposable F₂) :
    svInnerOuterDecomposable (F₁ + F₂) := by
  rcases h₁ with ⟨x₁, a₁, b₁, c₁, lam₁, α₁, β₁, γ₁, ζ₁, hζ₁, rfl⟩
  rcases h₂ with ⟨x₂, a₂, b₂, c₂, lam₂, α₂, β₂, γ₂, ζ₂, hζ₂, rfl⟩
  have hζ : IsCentralMap (ζ₁ + ζ₂) := isCentralMap_iff.mpr fun y ↦
    (LieAlgebra.center ℂ (SchrodingerWitt ε)).add_mem
      (isCentralMap_iff.mp hζ₁ y) (isCentralMap_iff.mp hζ₂ y)
  refine ⟨x₁ + x₂, a₁ + a₂, b₁ + b₂, c₁ + c₂, lam₁ + lam₂, α₁ + α₂, β₁ + β₂, γ₁ + γ₂,
    ζ₁ + ζ₂, hζ, ?_⟩
  rw [← svQuasiDecompMap_add]
  congr 1
  rw [map_add, add_smul, add_smul, add_smul]
  abel

private lemma sv_quasiDerivation_exists_inner_outer {ε : ShiftParam}
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} (hD : IsQuasiDerivation D) :
    svInnerOuterDecomposable D := by
  classical
  have hsingle : ∀ g : GradingGroup,
      svInnerOuterDecomposable (LieAlgebra.gradeProj (svGrading ε) D g) := fun g ↦ by
    have hDg := hD.gradeProj (svGrading ε) g
    have hhom := isHomogeneousLinearMap_gradeProj (svGrading ε) D g
    by_cases hj : ∃ j : ℤ, g = evenDeg j
    · rcases hj with ⟨j, rfl⟩
      by_cases hj0 : j = 0
      · subst hj0
        obtain ⟨u, lam₁, lam₂, lam₃, lam, ζ, hζ, _, hEq⟩ := sv_even_quasiDerivation_zero hDg hhom
        refine ⟨u • svL 0, lam₁, lam₂, lam₃, lam, 0, 0, 0, ζ, hζ, ?_⟩
        rw [hEq, svQuasiDecompMap_def]
        refine LinearMap.ext fun y ↦ ?_
        simp [coe_lieDerivation_apply]
      · obtain ⟨u, v, μ, ν, ζ, hζ, _, hEq⟩ := sv_even_quasiDerivation_of_ne_zero hj0 hDg hhom
        refine ⟨u • svL j + v • svM j, 0, 0, 0, 0, Finsupp.single ⟨j, hj0⟩ μ,
          Finsupp.single ⟨j, hj0⟩ ν, 0, ζ, hζ, ?_⟩
        rw [hEq, svQuasiDecompMap_def]
        have ha : ((Finsupp.single ⟨j, hj0⟩ μ : {t : ℤ // t ≠ 0} →₀ ℂ).sum
            fun t c ↦ c • svOmega (ε := ε) t.1) = μ • svOmega j :=
          Finsupp.sum_single_index (zero_smul ℂ _)
        have hb : ((Finsupp.single ⟨j, hj0⟩ ν : {t : ℤ // t ≠ 0} →₀ ℂ).sum
            fun t c ↦ c • svPsi (ε := ε) t.1) = ν • svPsi j :=
          Finsupp.sum_single_index (zero_smul ℂ _)
        rw [ha, hb]
        refine LinearMap.ext fun y ↦ ?_
        simp
    · by_cases hs : ∃ s : ShiftedInt ε, g = oddDeg s
      · rcases hs with ⟨s, rfl⟩
        obtain ⟨w, γ₀, ζ, hζ, _, hEq⟩ := sv_odd_quasiDerivation s hDg hhom
        refine ⟨w • svY s, 0, 0, 0, 0, 0, 0, Finsupp.single s γ₀, ζ, hζ, ?_⟩
        rw [hEq, svQuasiDecompMap_def]
        have hc : ((Finsupp.single s γ₀ : ShiftedInt ε →₀ ℂ).sum
            fun s' c ↦ c • svTheta s') = γ₀ • svTheta s :=
          Finsupp.sum_single_index (zero_smul ℂ _)
        rw [hc]
        refine LinearMap.ext fun y ↦ ?_
        simp
      · push Not at hj hs
        rw [sv_gradeProj_eq_zero_of_ne D g hj hs]
        exact svInnerOuterDecomposable_zero
  obtain ⟨T₀, hT₀, _⟩ := exists_finset_sum_gradeProj_apply (svGrading ε) D (svL 0)
  obtain ⟨T₁, hT₁, _⟩ := exists_finset_sum_gradeProj_apply (svGrading ε) D (svL 1)
  let T' : Finset GradingGroup := insert (evenDeg 0) (insert (evenDeg (-1)) (T₀ ∪ T₁))
  have hout_cent : ∀ g ∉ T', IsCentralMap (LieAlgebra.gradeProj (svGrading ε) D g) := fun g hg ↦ by
    have hg0 : LieAlgebra.gradeProj (svGrading ε) D g (svL 0) = 0 :=
      hT₀ g fun h ↦ hg (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ h)))
    have hg1 : LieAlgebra.gradeProj (svGrading ε) D g (svL 1) = 0 :=
      hT₁ g fun h ↦ hg (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ h)))
    have hDg := hD.gradeProj (svGrading ε) g
    have hhom := isHomogeneousLinearMap_gradeProj (svGrading ε) D g
    by_cases hj : ∃ j : ℤ, g = evenDeg j
    · rcases hj with ⟨j, rfl⟩
      have hj0 : j ≠ 0 := fun h ↦ hg (h ▸ Finset.mem_insert_self _ _)
      have hj1 : j ≠ -1 := fun h ↦ hg (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      obtain ⟨u, v, μ, ν, ζ, hζ, hsupp, hEq⟩ := sv_even_quasiDerivation_of_ne_zero hj0 hDg hhom
      exact even_piece_isCentral_of_vanish hj0 hj1 hζ hsupp hEq hg0 hg1
    · by_cases hs : ∃ s : ShiftedInt ε, g = oddDeg s
      · rcases hs with ⟨s, rfl⟩
        obtain ⟨w, γ₀, ζ, hζ, hsupp, hEq⟩ := sv_odd_quasiDerivation s hDg hhom
        exact odd_piece_isCentral_of_vanish hζ hsupp hEq hg0 hg1
      · push Not at hj hs
        rw [sv_gradeProj_eq_zero_of_ne D g hj hs]
        exact isCentralMap_iff.mpr fun _ ↦ (LieAlgebra.center ℂ (SchrodingerWitt ε)).zero_mem
  have hsum_decomp : ∀ K : Finset GradingGroup,
      svInnerOuterDecomposable (∑ g ∈ K, LieAlgebra.gradeProj (svGrading ε) D g) := fun K ↦ by
    induction K using Finset.induction_on with
    | empty => simpa using svInnerOuterDecomposable_zero
    | insert g s hgs ih =>
      rw [Finset.sum_insert hgs]
      exact svInnerOuterDecomposable_add (hsingle g) ih
  let Smap : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    ∑ g ∈ T', LieAlgebra.gradeProj (svGrading ε) D g
  let R : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε := D - Smap
  have hR_cent : IsCentralMap R := by
    rw [isCentralMap_iff]
    intro y
    obtain ⟨Ty, hTy_out, hy_sum⟩ := exists_finset_sum_gradeProj_apply (svGrading ε) D y
    let U : Finset GradingGroup := Ty ∪ T'
    have hDy : D y = ∑ g ∈ U, LieAlgebra.gradeProj (svGrading ε) D g y := by
      rw [hy_sum]
      exact Finset.sum_subset Finset.subset_union_left fun g _ hgTy ↦ hTy_out g hgTy
    have hSy : Smap y = ∑ g ∈ T', LieAlgebra.gradeProj (svGrading ε) D g y :=
      LinearMap.sum_apply T' (fun g ↦ LieAlgebra.gradeProj (svGrading ε) D g) y
    have hRy : R y = ∑ g ∈ U \ T', LieAlgebra.gradeProj (svGrading ε) D g y := by
      change D y - Smap y = _
      rw [hDy, hSy, ← Finset.sum_sdiff Finset.subset_union_right, add_sub_cancel_right]
    rw [hRy]
    exact Submodule.sum_mem (LieAlgebra.center ℂ (SchrodingerWitt ε)).toSubmodule fun g hg ↦
      isCentralMap_iff.mp (hout_cent g (Finset.mem_sdiff.mp hg).2) y
  have hR_decomp : svInnerOuterDecomposable R :=
    ⟨0, 0, 0, 0, 0, 0, 0, 0, R, hR_cent, by
      refine LinearMap.ext fun y ↦ ?_
      simp [svQuasiDecompMap_def]⟩
  have hDR : Smap + R = D := add_sub_cancel Smap D
  exact hDR ▸ svInnerOuterDecomposable_add (hsum_decomp T') hR_decomp

/-- Classification of quasi-derivations of $\mathrm{SV}(\varepsilon)$ via `svQuasiDecompMap`: a
linear map $D$ is a quasi-derivation if and only if it decomposes as
`svQuasiDecompMap d lam α β γ ζ` with $\zeta$ central. -/
theorem sv_isQuasiDerivation_iff {ε : ShiftParam}
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} :
    IsQuasiDerivation D ↔
      ∃ (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
        (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
        (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε),
        IsCentralMap ζ ∧ D = svQuasiDecompMap d lam α β γ ζ := by
  constructor
  · intro hD
    obtain ⟨x, lam₁, lam₂, lam₃, lam, α, β, γ, ζ, hζ, hEq⟩ :=
      sv_quasiDerivation_exists_inner_outer hD
    exact ⟨_, lam, α, β, γ, ζ, hζ, hEq⟩
  · rintro ⟨d, lam, α, β, γ, ζ, hζ, rfl⟩
    exact (isQuasiDerivationWith_svQuasiDecompMap d lam α β γ hζ).isQuasiDerivation

/-- Expanded inline form of the quasi-derivation classification of $\mathrm{SV}(\varepsilon)$. -/
theorem sv_isQuasiDerivation_iff_exists {ε : ShiftParam}
    {D : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} :
    IsQuasiDerivation D ↔
      ∃ (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) (lam : ℂ)
        (α β : {t : ℤ // t ≠ 0} →₀ ℂ) (γ : ShiftedInt ε →₀ ℂ)
        (ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε),
        IsCentralMap ζ ∧
        D = (d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) + lam • LinearMap.id +
          α.sum (fun t c ↦ c • svOmega t.1) + β.sum (fun t c ↦ c • svPsi t.1) +
          γ.sum (fun s c ↦ c • svTheta s) + ζ :=
  sv_isQuasiDerivation_iff

private lemma repr_of_isCentralMap {ε : ShiftParam}
    {ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} (hζ : IsCentralMap ζ)
    (x : SchrodingerWitt ε) {i : SVBasisIdx ε} (hi : i ≠ .M 0) :
    (svBasis ε).repr (ζ x) i = 0 := by
  rcases (mem_sv_center_iff (ζ x)).mp (isCentralMap_iff.mp hζ x) with ⟨c, hc⟩
  simp [hc, hi]

private lemma repr_finset_sum_apply {ε : ShiftParam} {ι : Type*}
    (K : Finset ι) (f : ι → SchrodingerWitt ε) (idx : SVBasisIdx ε) :
    (svBasis ε).repr (∑ i ∈ K, f i) idx = ∑ i ∈ K, (svBasis ε).repr (f i) idx := by
  classical
  induction K using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, map_add, Finsupp.add_apply, ih, Finset.sum_insert ha]

private lemma sv_quasiDecomp_eq_zero {ε : ShiftParam}
    {d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)} {lam : ℂ}
    {α β : {t : ℤ // t ≠ 0} →₀ ℂ} {γ : ShiftedInt ε →₀ ℂ}
    {ζ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε} (hζ : IsCentralMap ζ)
    (h0 : svQuasiDecompMap d lam α β γ ζ = 0) :
    d = 0 ∧ lam = 0 ∧ α = 0 ∧ β = 0 ∧ γ = 0 ∧ ζ = 0 := by
  classical
  have hqd := isQuasiDerivationWith_svQuasiDecompMap d lam α β γ hζ
  rw [h0] at hqd
  have h0' : svQuasiDecompAssocMap d lam α β γ = 0 :=
    hqd.unique (sv_derivedSeries_one_eq_top ε) isQuasiDerivationWith_zero
  have hdiffM : ∀ n : ℤ, lam • svM (ε := ε) n + α.sum (fun t c ↦ c • svM (n + t.1)) =
      ζ (svM n) := fun n ↦ by
    have h1 := LinearMap.congr_fun h0' (svM n)
    have h2 := LinearMap.congr_fun h0 (svM n)
    rw [svQuasiDecompAssocMap_def] at h1
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.zero_apply,
      coe_lieDerivation_apply, finsupp_sum_linearMap_apply, svOmegaPrime_svM, svPsiPrime_svM,
      svThetaPrime_svM, smul_zero, finsupp_sum_const_zero, add_zero, two_mul, add_smul] at h1
    rw [svQuasiDecompMap_svM, LinearMap.zero_apply] at h2
    have h12 : (d (svM n) + (lam • svM n + lam • svM n) + α.sum fun i c ↦ c • svM (n + i.1)) -
        (d (svM n) + lam • svM n + ζ (svM n)) = 0 := by rw [h1, h2, sub_self]
    exact sub_eq_zero.mp (by rw [← h12]; abel)
  let N : ℤ := 1 + ((α.support.sup fun t ↦ t.1.natAbs : ℕ) : ℤ)
  have hN_pos : 0 < N := by positivity
  have hlam : lam = 0 := by
    have hc := congrArg (fun u ↦ (svBasis ε).repr u (.M N)) (hdiffM N)
    rw [repr_of_isCentralMap hζ (svM N) (by simp [hN_pos.ne']), map_add, map_smul,
      Finsupp.add_apply, Finsupp.smul_apply, svBasis_repr_svM, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at hc
    have hsum0 : (svBasis ε).repr (α.sum fun t c ↦ c • svM (ε := ε) (N + t.1)) (.M N) = 0 := by
      change (svBasis ε).repr (∑ t ∈ α.support, α t • svM (N + t.1)) (.M N) = 0
      rw [repr_finset_sum_apply]
      exact Finset.sum_eq_zero fun t _ ↦ by simp [t.2]
    rw [hsum0, add_zero] at hc
    exact hc
  have hα : α = 0 := by
    ext t₀
    by_cases ht₀ : t₀ ∈ α.support
    · have hle : t₀.1.natAbs ≤ α.support.sup fun t ↦ t.1.natAbs :=
        Finset.le_sup (f := fun t : {t : ℤ // t ≠ 0} ↦ t.1.natAbs) ht₀
      have hpos : 0 < N + t₀.1 := by
        have h1 : -(t₀.1.natAbs : ℤ) ≤ t₀.1 := by
          have := neg_abs_le t₀.1
          rwa [Int.abs_eq_natAbs] at this
        have h2 : (t₀.1.natAbs : ℤ) ≤ ((α.support.sup fun t ↦ t.1.natAbs : ℕ) : ℤ) :=
          Int.ofNat_le.mpr hle
        dsimp [N]
        linarith
      have hc := congrArg (fun u ↦ (svBasis ε).repr u (.M (N + t₀.1))) (hdiffM N)
      rw [hlam, zero_smul, zero_add,
        repr_of_isCentralMap hζ (svM N) (by simp [hpos.ne'])] at hc
      change (svBasis ε).repr (∑ t ∈ α.support, α t • svM (N + t.1)) (.M (N + t₀.1)) = 0 at hc
      rw [repr_finset_sum_apply, Finset.sum_eq_single t₀] at hc
      · simpa using hc
      · intro t _ hne
        have hne' : N + t.1 ≠ N + t₀.1 := fun h ↦ hne (Subtype.ext (by omega))
        simp [hne']
      · intro hnot; exact absurd ht₀ hnot
    · exact Finsupp.notMem_support_iff.mp ht₀
  have hdiffL : ∀ m : ℤ,
      β.sum (fun t c ↦ (c * (t.1 : ℂ)) • svM (ε := ε) (m + t.1)) +
        γ.sum (fun s c ↦ (c * (1 / 2 : ℂ)) • svY (shiftByInt m s)) = ζ (svL m) := fun m ↦ by
    have h1 := LinearMap.congr_fun h0' (svL m)
    have h2 := LinearMap.congr_fun h0 (svL m)
    rw [svQuasiDecompAssocMap_def, hlam, hα] at h1
    simp only [LinearMap.add_apply, LinearMap.zero_apply, coe_lieDerivation_apply,
      finsupp_sum_linearMap_apply, svPsiPrime_svL, svThetaPrime_svL, Finsupp.sum_zero_index,
      mul_zero, zero_smul, add_zero, smul_smul] at h1
    rw [svQuasiDecompMap_svL, hlam, hα, LinearMap.zero_apply, Finsupp.sum_zero_index,
      zero_smul, add_zero, add_zero] at h2
    have hβ_sub : β.sum (fun t c ↦ (c * ((m + t.1 : ℤ) : ℂ)) • svM (ε := ε) (m + t.1)) -
        β.sum (fun t c ↦ (c * (m : ℂ)) • svM (m + t.1)) =
        β.sum (fun t c ↦ (c * (t.1 : ℂ)) • svM (m + t.1)) := by
      change (∑ t ∈ β.support, _) - (∑ t ∈ β.support, _) = ∑ t ∈ β.support, _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← sub_smul]; congr 1; push_cast; ring
    have hγ_sub : γ.sum (fun s c ↦ (c * (3 / 2 : ℂ)) • svY (shiftByInt m s)) -
        γ.sum (fun s c ↦ c • svY (shiftByInt m s)) =
        γ.sum (fun s c ↦ (c * (1 / 2 : ℂ)) • svY (shiftByInt m s)) := by
      change (∑ s ∈ γ.support, _) - (∑ s ∈ γ.support, _) = ∑ s ∈ γ.support, _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      conv_lhs => rw [← one_mul (γ s), mul_comm 1 (γ s)]
      rw [← sub_smul]; congr 1; ring
    have h12 : (d (svL m) + β.sum (fun i c ↦ (c * ((m + i.1 : ℤ) : ℂ)) • svM (ε := ε) (m + i.1)) +
          γ.sum (fun i c ↦ (c * (3 / 2 : ℂ)) • svY (shiftByInt m i))) -
        (d (svL m) + β.sum (fun t c ↦ (c * (m : ℂ)) • svM (m + t.1)) +
          γ.sum (fun s c ↦ c • svY (shiftByInt m s)) + ζ (svL m)) = 0 := by
      rw [h1, h2, sub_self]
    exact sub_eq_zero.mp (by rw [← hβ_sub, ← hγ_sub, ← h12]; abel)
  have hγ : γ = 0 := by
    ext s₀
    by_cases hs₀ : s₀ ∈ γ.support
    · have hc := congrArg (fun u ↦ (svBasis ε).repr u (.Y s₀)) (hdiffL 0)
      rw [repr_of_isCentralMap hζ (svL 0) (by simp), map_add, Finsupp.add_apply] at hc
      have hβ0 : (svBasis ε).repr
          (β.sum fun t c ↦ (c * (t.1 : ℂ)) • svM (ε := ε) (0 + t.1)) (.Y s₀) = 0 := by
        change (svBasis ε).repr (∑ t ∈ β.support, _) (.Y s₀) = 0
        rw [repr_finset_sum_apply]
        exact Finset.sum_eq_zero fun _ _ ↦ by simp
      rw [hβ0, zero_add] at hc
      change (svBasis ε).repr (∑ s ∈ γ.support, _) (.Y s₀) = 0 at hc
      rw [repr_finset_sum_apply, Finset.sum_eq_single s₀] at hc
      · simp only [shiftByInt_zero, map_smul, svBasis_repr_svY, Finsupp.smul_apply,
          Finsupp.single_eq_same, smul_eq_mul, mul_one] at hc
        exact (mul_eq_zero.mp hc).resolve_right (by norm_num)
      · intro s _ hne; simp [shiftByInt_zero, hne]
      · intro hnot; exact absurd hs₀ hnot
    · exact Finsupp.notMem_support_iff.mp hs₀
  have hβ : β = 0 := by
    let M₀ : ℤ := 1 + ((β.support.sup fun t ↦ t.1.natAbs : ℕ) : ℤ)
    ext t₀
    by_cases ht₀ : t₀ ∈ β.support
    · have hle : t₀.1.natAbs ≤ β.support.sup fun t ↦ t.1.natAbs :=
        Finset.le_sup (f := fun t : {t : ℤ // t ≠ 0} ↦ t.1.natAbs) ht₀
      have hpos : 0 < M₀ + t₀.1 := by
        have h1 : -(t₀.1.natAbs : ℤ) ≤ t₀.1 := by
          have := neg_abs_le t₀.1
          rwa [Int.abs_eq_natAbs] at this
        have h2 : (t₀.1.natAbs : ℤ) ≤ ((β.support.sup fun t ↦ t.1.natAbs : ℕ) : ℤ) :=
          Int.ofNat_le.mpr hle
        dsimp [M₀]
        linarith
      have hc := congrArg (fun u ↦ (svBasis ε).repr u (.M (M₀ + t₀.1))) (hdiffL M₀)
      rw [hγ, Finsupp.sum_zero_index, add_zero,
        repr_of_isCentralMap hζ (svL M₀) (by simp [hpos.ne'])] at hc
      change (svBasis ε).repr (∑ t ∈ β.support, _) (.M (M₀ + t₀.1)) = 0 at hc
      rw [repr_finset_sum_apply, Finset.sum_eq_single t₀] at hc
      · simp only [map_smul, svBasis_repr_svM, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one] at hc
        exact (mul_eq_zero.mp hc).resolve_right (Int.cast_ne_zero.mpr t₀.2)
      · intro t _ hne
        have hne' : M₀ + t.1 ≠ M₀ + t₀.1 := fun h ↦ hne (Subtype.ext (by omega))
        simp [hne']
      · intro hnot; exact absurd ht₀ hnot
    · exact Finsupp.notMem_support_iff.mp ht₀
  have hd : d = 0 := by
    rw [svQuasiDecompAssocMap_def, hlam, hα, hβ, hγ] at h0'
    simp only [mul_zero, zero_smul, Finsupp.sum_zero_index, add_zero] at h0'
    exact LieDerivation.ext fun x ↦ LinearMap.congr_fun h0' x
  have hζ0 : ζ = 0 := by
    rw [svQuasiDecompMap_def, hd, hlam, hα, hβ, hγ] at h0
    simpa [Finsupp.sum_zero_index] using h0
  exact ⟨hd, hlam, hα, hβ, hγ, hζ0⟩

/-- Uniqueness of the decomposition of a quasi-derivation of $\mathrm{SV}(\varepsilon)$ into
derivation, scalar identity, $\Omega_t$, $\Psi_t$, $\Theta_s$, and central components. -/
theorem sv_quasiDerivation_decomp_unique {ε : ShiftParam}
    {d₁ d₂ : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)} {lam₁ lam₂ : ℂ}
    {α₁ α₂ β₁ β₂ : {t : ℤ // t ≠ 0} →₀ ℂ} {γ₁ γ₂ : ShiftedInt ε →₀ ℂ}
    {ζ₁ ζ₂ : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε}
    (hζ₁ : IsCentralMap ζ₁) (hζ₂ : IsCentralMap ζ₂)
    (heq : svQuasiDecompMap d₁ lam₁ α₁ β₁ γ₁ ζ₁ = svQuasiDecompMap d₂ lam₂ α₂ β₂ γ₂ ζ₂) :
    d₁ = d₂ ∧ lam₁ = lam₂ ∧ α₁ = α₂ ∧ β₁ = β₂ ∧ γ₁ = γ₂ ∧ ζ₁ = ζ₂ := by
  have hsub : svQuasiDecompMap (d₁ - d₂) (lam₁ - lam₂) (α₁ - α₂) (β₁ - β₂) (γ₁ - γ₂)
      (ζ₁ - ζ₂) = 0 := by
    rw [svQuasiDecompMap_sub, heq, sub_self]
  have hζ : IsCentralMap (ζ₁ - ζ₂) := isCentralMap_iff.mpr fun y ↦
    (LieAlgebra.center ℂ (SchrodingerWitt ε)).sub_mem
      (isCentralMap_iff.mp hζ₁ y) (isCentralMap_iff.mp hζ₂ y)
  obtain ⟨hd, hlam, hα, hβ, hγ, hζ0⟩ := sv_quasiDecomp_eq_zero hζ hsub
  exact ⟨sub_eq_zero.mp hd, sub_eq_zero.mp hlam, sub_eq_zero.mp hα, sub_eq_zero.mp hβ,
    sub_eq_zero.mp hγ, sub_eq_zero.mp hζ0⟩

/-! ### 3. Derivation Structure of `SV(ε)` -/

/-- Every derivation of $\mathrm{SV}(\varepsilon)$ is the sum of an inner derivation and a linear
combination of the outer derivations $D_1, D_2, D_3$. -/
theorem sv_derivation_exists_inner_add_outer {ε : ShiftParam}
    (d : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) :
    ∃ (x : SchrodingerWitt ε) (lam₁ lam₂ lam₃ : ℂ),
      d = LieDerivation.ad ℂ (SchrodingerWitt ε) x + lam₁ • svD1 ε + lam₂ • svD2 ε +
        lam₃ • svD3 ε := by
  have hD : IsQuasiDerivation (d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :=
    (isQuasiDerivationWith_coe_lieDerivation d).isQuasiDerivation
  obtain ⟨x, lam₁, lam₂, lam₃, lam, α, β, γ, ζ, hζ, hEq⟩ :=
    sv_quasiDerivation_exists_inner_outer hD
  have hd0 : (d : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) = svQuasiDecompMap d 0 0 0 0 0 := by
    simp [svQuasiDecompMap_def]
  have hzero_cent : IsCentralMap (0 : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε) :=
    isCentralMap_iff.mpr fun _ ↦ (LieAlgebra.center ℂ (SchrodingerWitt ε)).zero_mem
  have huniq := sv_quasiDerivation_decomp_unique hzero_cent hζ (hd0.symm.trans hEq)
  exact ⟨x, lam₁, lam₂, lam₃, huniq.1⟩

private lemma repr_lie_svL_M_self {ε : ShiftParam} (x : SchrodingerWitt ε) (m : ℤ) :
    (svBasis ε).repr ⁅x, svL m⁆ (.M m) = 0 := by
  let B : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    LinearMap.mk₂ ℂ (fun u v ↦ ⁅u, v⁆) add_lie (fun c u v ↦ smul_lie c u v)
      lie_add (fun c u v ↦ lie_smul c u v)
  let φ : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.M m)).comp ((svBasis ε).repr.toLinearMap.comp (B.flip (svL m)))
  have hφ : φ = 0 := by
    refine svLinearMap_ext (fun k ↦ ?_) (fun s ↦ ?_) (fun k ↦ ?_)
    · simp [φ, B]
    · simp [φ, B]
    · dsimp [φ, B]; by_cases hk : k = 0 <;> simp [hk]
  exact LinearMap.congr_fun hφ x

private lemma repr_lie_svL1_eq_svM1 {ε : ShiftParam} (x : SchrodingerWitt ε) :
    (svBasis ε).repr ⁅x, svL 1⁆ (.L 1) = (svBasis ε).repr ⁅x, svM 1⁆ (.M 1) := by
  let B : SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε →ₗ[ℂ] SchrodingerWitt ε :=
    LinearMap.mk₂ ℂ (fun u v ↦ ⁅u, v⁆) add_lie (fun c u v ↦ smul_lie c u v)
      lie_add (fun c u v ↦ lie_smul c u v)
  let φL : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.L 1)).comp ((svBasis ε).repr.toLinearMap.comp (B.flip (svL 1)))
  let φM : SchrodingerWitt ε →ₗ[ℂ] ℂ :=
    (Finsupp.lapply (.M 1)).comp ((svBasis ε).repr.toLinearMap.comp (B.flip (svM 1)))
  have heq : φL = φM := by
    refine svLinearMap_ext (fun k ↦ ?_) (fun s ↦ ?_) (fun k ↦ ?_)
    · dsimp [φL, φM, B]; by_cases hk : k = 0 <;> simp [hk]
    · simp [φL, φM, B]
    · simp [φL, φM, B]
  exact LinearMap.congr_fun heq x

/-- Uniqueness of the inner and outer components in the derivation decomposition of
$\mathrm{SV}(\varepsilon)$. -/
theorem sv_inner_outer_unique {ε : ShiftParam}
    {x₁ x₂ : SchrodingerWitt ε} {lam₁ lam₂ lam₃ μ₁ μ₂ μ₃ : ℂ}
    (h : LieDerivation.ad ℂ (SchrodingerWitt ε) x₁ + lam₁ • svD1 ε + lam₂ • svD2 ε +
      lam₃ • svD3 ε =
      LieDerivation.ad ℂ (SchrodingerWitt ε) x₂ + μ₁ • svD1 ε + μ₂ • svD2 ε + μ₃ • svD3 ε) :
    LieDerivation.ad ℂ (SchrodingerWitt ε) x₁ = LieDerivation.ad ℂ (SchrodingerWitt ε) x₂ ∧
      lam₁ = μ₁ ∧ lam₂ = μ₂ ∧ lam₃ = μ₃ := by
  let x : SchrodingerWitt ε := x₁ - x₂
  let a₁ : ℂ := lam₁ - μ₁
  let a₂ : ℂ := lam₂ - μ₂
  let a₃ : ℂ := lam₃ - μ₃
  let d₀ : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε) :=
    LieDerivation.ad ℂ (SchrodingerWitt ε) x + a₁ • svD1 ε + a₂ • svD2 ε + a₃ • svD3 ε
  have hzero : d₀ = 0 := by
    have hsub : (LieDerivation.ad ℂ (SchrodingerWitt ε) x₁ + lam₁ • svD1 ε + lam₂ • svD2 ε +
          lam₃ • svD3 ε) -
        (LieDerivation.ad ℂ (SchrodingerWitt ε) x₂ + μ₁ • svD1 ε + μ₂ • svD2 ε + μ₃ • svD3 ε) =
        0 := sub_eq_zero.mpr h
    dsimp [d₀, x, a₁, a₂, a₃]
    rw [map_sub, sub_smul, sub_smul, sub_smul, ← hsub]
    abel
  have hd_apply : ∀ y : SchrodingerWitt ε,
      d₀ y = ⁅x, y⁆ + a₁ • svD1 ε y + a₂ • svD2 ε y + a₃ • svD3 ε y := fun y ↦ by
    simp [d₀, LieDerivation.ad_apply_apply]
  have hLm : ∀ m : ℤ, a₁ + a₂ * (m : ℂ) = 0 := fun m ↦ by
    have hm := congrArg (fun d ↦ (svBasis ε).repr (d (svL m)) (.M m)) hzero
    rw [hd_apply, LieDerivation.zero_apply] at hm
    simp only [svD1_svL, svD2_svL, svD3_svL, smul_zero, add_zero, smul_smul, map_add, map_smul,
      map_zero, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.zero_apply,
      repr_lie_svL_M_self, zero_add, svBasis_repr_svM, Finsupp.single_eq_same, smul_eq_mul,
      mul_one] at hm
    exact hm
  have ha₁ : a₁ = 0 := by simpa using hLm 0
  have ha₂ : a₂ = 0 := by
    have h1 := hLm 1; rw [ha₁, zero_add, Int.cast_one, mul_one] at h1; exact h1
  have hL1 := congrArg (fun d ↦ (svBasis ε).repr (d (svL 1)) (.L 1)) hzero
  rw [hd_apply, LieDerivation.zero_apply] at hL1
  simp only [svD1_svL, svD2_svL, svD3_svL, ha₁, ha₂, zero_smul, smul_zero, add_zero, map_zero,
    Finsupp.zero_apply] at hL1
  have hM1 := congrArg (fun d ↦ (svBasis ε).repr (d (svM 1)) (.M 1)) hzero
  rw [hd_apply, LieDerivation.zero_apply] at hM1
  simp only [svD1_svM, svD2_svM, svD3_svM, smul_zero, add_zero, smul_smul, map_add, map_smul,
    map_zero, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, Finsupp.zero_apply,
    svBasis_repr_svM, Finsupp.single_eq_same, smul_eq_mul, mul_one] at hM1
  rw [repr_lie_svL1_eq_svM1 x] at hL1
  have ha₃ : a₃ = 0 := by
    have h2 : a₃ * 2 = 0 := by linear_combination hM1 - hL1
    exact (mul_eq_zero.mp h2).resolve_right (by norm_num)
  have hzero' : LieDerivation.ad ℂ (SchrodingerWitt ε) x + a₁ • svD1 ε + a₂ • svD2 ε +
      a₃ • svD3 ε = 0 := hzero
  rw [ha₁, ha₂, ha₃, zero_smul, zero_smul, zero_smul, add_zero, add_zero, add_zero] at hzero'
  have had : LieDerivation.ad ℂ (SchrodingerWitt ε) x₁ =
      LieDerivation.ad ℂ (SchrodingerWitt ε) x₂ := by
    dsimp [x] at hzero'; rw [map_sub] at hzero'; exact sub_eq_zero.mp hzero'
  exact ⟨had, sub_eq_zero.mp ha₁, sub_eq_zero.mp ha₂, sub_eq_zero.mp ha₃⟩

/-- The four $\mathbb{C}$-submodules $\mathrm{Inn}(\mathrm{SV}(\varepsilon))$,
$\mathrm{Span}_{\mathbb{C}}\{D_1\}$, $\mathrm{Span}_{\mathbb{C}}\{D_2\}$, and
$\mathrm{Span}_{\mathbb{C}}\{D_3\}$ of $\mathrm{Der}(\mathrm{SV}(\varepsilon))$. -/
noncomputable def svOuterSubspaces (ε : ShiftParam) :
    Fin 4 → Submodule ℂ (LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) :=
  ![LinearMap.range (LieDerivation.ad ℂ (SchrodingerWitt ε)).toLinearMap,
    Submodule.span ℂ {svD1 ε}, Submodule.span ℂ {svD2 ε}, Submodule.span ℂ {svD3 ε}]

/-- Internal direct sum decomposition
$\mathrm{Der}(\mathrm{SV}(\varepsilon)) = \mathrm{Inn}(\mathrm{SV}(\varepsilon)) \oplus
\mathrm{Span}_{\mathbb{C}}\{D_1\} \oplus \mathrm{Span}_{\mathbb{C}}\{D_2\} \oplus
\mathrm{Span}_{\mathbb{C}}\{D_3\}$. -/
theorem sv_isInternal_derivation_decomp (ε : ShiftParam) :
    DirectSum.IsInternal (svOuterSubspaces ε) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨(iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun s f hf hsum i hi ↦ ?_,
    eq_top_iff.mpr fun d _ ↦ ?_⟩
  · classical
    let g : Fin 4 → LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε) :=
      fun j ↦ if j ∈ s then f j else 0
    have hg_mem : ∀ j : Fin 4, g j ∈ svOuterSubspaces ε j := fun j ↦ by
      dsimp [g]; split_ifs with hj
      · exact hf j hj
      · exact (svOuterSubspaces ε j).zero_mem
    have hg_sum : ∑ j : Fin 4, g j = 0 := by
      dsimp [g]
      rw [Finset.sum_ite_mem, Finset.univ_inter]
      exact hsum
    obtain ⟨x, hx⟩ := LinearMap.mem_range.mp (hg_mem 0)
    obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp (hg_mem 1)
    obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (hg_mem 2)
    obtain ⟨c₃, hc₃⟩ := Submodule.mem_span_singleton.mp (hg_mem 3)
    change LieDerivation.ad ℂ (SchrodingerWitt ε) x = g 0 at hx
    rw [Fin.sum_univ_four, ← hx, ← hc₁, ← hc₂, ← hc₃] at hg_sum
    have h0eq : (0 : LieDerivation ℂ (SchrodingerWitt ε) (SchrodingerWitt ε)) =
        LieDerivation.ad ℂ (SchrodingerWitt ε) 0 + (0 : ℂ) • svD1 ε + (0 : ℂ) • svD2 ε +
          (0 : ℂ) • svD3 ε := by simp
    obtain ⟨had0, hc₁0, hc₂0, hc₃0⟩ := sv_inner_outer_unique (hg_sum.trans h0eq)
    have hgi : g i = 0 := by
      fin_cases i
      · change g 0 = 0; rw [← hx, had0, map_zero]
      · change g 1 = 0; rw [← hc₁, hc₁0, zero_smul]
      · change g 2 = 0; rw [← hc₂, hc₂0, zero_smul]
      · change g 3 = 0; rw [← hc₃, hc₃0, zero_smul]
    simpa [g, hi] using hgi
  · obtain ⟨x, c₁, c₂, c₃, rfl⟩ := sv_derivation_exists_inner_add_outer d
    exact add_mem (add_mem (add_mem
      (Submodule.mem_iSup_of_mem 0 (LinearMap.mem_range_self _ x))
      (Submodule.mem_iSup_of_mem 1 (Submodule.mem_span_singleton.mpr ⟨c₁, rfl⟩)))
      (Submodule.mem_iSup_of_mem 2 (Submodule.mem_span_singleton.mpr ⟨c₂, rfl⟩)))
      (Submodule.mem_iSup_of_mem 3 (Submodule.mem_span_singleton.mpr ⟨c₃, rfl⟩))

end Papers.arxiv_2610_23382
