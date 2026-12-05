module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shiheng Zhang and Jingwei Hu, "A Separable and Asymptotic-Preserving Dynamical Low-Rank Method
for the Vlasov-Poisson-Fokker-Planck System", arXiv:2601.11900, DOI 10.1051/m2an/2026047,
https://arxiv.org/abs/2601.11900. Original paper copyright (c) 2026 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2601_11900.DiscreteGrid
public import Papers.arxiv_2601_11900.DiscreteFokkerPlanck
public import Papers.arxiv_2601_11900.PeriodicPoisson
public import Papers.arxiv_2601_11900.UpwindAdvection

import PaperLib.NumericalAnalysis.ModelReduction.WeightedLowRank.Tangent

/-!
# Time Discretization and Fully Discrete First- and Second-Order Low-Rank IMEX Schemes

This module formalizes Section 4 (, lines 365–560) of
Zhang and Hu (2026), *"A Separable and Asymptotic-Preserving Dynamical Low-Rank Method for the
Vlasov--Poisson--Fokker--Planck System"* (`arXiv:2601.11900v2`,
`revised.tex`):

1. **First-order full-tensor IMEX scheme**: `IsFullTensorImex1`, explicit density update
   `densityVec_of_isFullTensorImex1` and mass conservation `sum_densityVec_of_isFullTensorImex1`,
   velocity dissipation `sum_fpOp_mul_div_discreteMaxwellian_nonpos`, unconditional invertibility
   `eq_zero_of_sub_smul_fpOp_eq_zero`, unique solvability `existsUnique_fullTensorImex1_of_field`,
   and coupled Poisson solvability `exists_fullTensorImex1_with_poisson`.
2. **First-order low-rank IMEX scheme (Algorithm 1)**: `predictedDensity1`,
   `sum_predictedDensity1_eq`, `IsKStepImex1` and `isKStepImex1_iff_decoupled`, `sStepForward1`
   and `sStepForward1_apply_separable`, `IsLStepImex1` and `isLStepImex1_iff_decoupled`, the exact
   L-step projector identity `projX_mul_fpOp_of_isLStepImex1`, thin GQR lemmas
   `exists_gqr_spatial` / `exists_gqr_velocity`, the explicit stage relation `IsImex1Stages` and
   `projX_mul_fpOp_of_isImex1Stages`, and the full step relation `IsImex1Step`.
3. **Second-order full-tensor and low-rank IMEX schemes (Algorithm 2)**: `IsFullTensorImex2`,
   `densityVec_of_isFullTensorImex2`, `existsUnique_fullTensorImex2_of_fields`, and the Strang
   projector-splitting low-rank relations `IsKStepImex2`, `sStepImex2Stage`, `IsSStepImex2`,
   `IsLStepImex2`, and `IsImex2Step`.
4. **Non-vacuity**: concrete `4 × 4` rank-2 witness `imex_witness_smallTestGrid` on
   `smallTestGrid` with non-constant initial state and non-constant background charge `eta`.

## Main declarations

* `IsFullTensorImex1`, `densityVec_of_isFullTensorImex1`, `sum_densityVec_of_isFullTensorImex1`,
  `sum_fpOp_mul_div_discreteMaxwellian_eq`, `sum_fpOp_mul_div_discreteMaxwellian_nonpos`,
  `eq_zero_of_sub_smul_fpOp_eq_zero`, `existsUnique_fullTensorImex1_of_field`,
  `exists_fullTensorImex1_with_poisson`.
* `predictedDensity1`, `sum_predictedDensity1_eq`, `kStepMat`, `kStepRhs`, `IsKStepImex1`,
  `isKStepImex1_iff_decoupled`, `sStepForward1`, `upwindAdvection1D1V_tensorProj_S_step`,
  `sStepForward1_apply_separable`, `upwindAdvection1D1V_spaceProj_L_step`, `lStepRhs`,
  `IsLStepImex1`, `isLStepImex1_iff_decoupled`, `projX_mul_fpOp_of_isLStepImex1`,
  `exists_gqr_spatial`, `exists_gqr_velocity`, `IsImex1Stages`, `isImex1Stages_def`,
  `IsImex1Step`, `projX_mul_fpOp_of_isImex1Stages`, `projX_mul_fpOp_of_isImex1Step`.
* `IsFullTensorImex2`, `densityVec_of_isFullTensorImex2`, `existsUnique_fullTensorImex2_of_fields`,
  `IsKStepImex2`, `sStepImex2Stage`, `IsSStepImex2`, `IsLStepImex2`, `IsImex2Step`,
  `isImex2Step_half_step`.
* `imex_witness_smallTestGrid`.

## Source correspondence

* `revised.tex` (`arXiv:2601.11900v2`, lines 365–560):
  * , : `IsFullTensorImex1`,
    `densityVec_of_isFullTensorImex1`, `sum_densityVec_of_isFullTensorImex1`,
    `existsUnique_fullTensorImex1_of_field`, `exists_fullTensorImex1_with_poisson`.
  * , , ,
    , : `predictedDensity1`,
    `sum_predictedDensity1_eq`, `IsKStepImex1`, `isKStepImex1_iff_decoupled`, `sStepForward1`,
    `sStepForward1_apply_separable`, `IsLStepImex1`, `isLStepImex1_iff_decoupled`,
    `projX_mul_fpOp_of_isLStepImex1`, `exists_gqr_spatial`, `exists_gqr_velocity`,
    `IsImex1Stages`, `isImex1Stages_def`, `IsImex1Step`,
    `projX_mul_fpOp_of_isImex1Stages`, `projX_mul_fpOp_of_isImex1Step`.
  * , , ,
    , : `IsFullTensorImex2`,
    `densityVec_of_isFullTensorImex2`, `existsUnique_fullTensorImex2_of_fields`, `IsKStepImex2`,
    `sStepImex2Stage`, `IsSStepImex2`, `IsLStepImex2`, `IsImex2Step`.
-/

public section

namespace Papers.arxiv_2601_11900

open scoped BigOperators Matrix ZMod Papers.arxiv_2601_11900

/-! ### 1. Operator Linearity Helpers and First-Order Full-Tensor IMEX Scheme -/

section FullTensorImex1

private lemma densityVec_add {Nx Nv : ℕ} (dv : ℝ) (F G : Matrix (Fin Nx) (Fin Nv) ℝ) :
    densityVec dv (F + G) = densityVec dv F + densityVec dv G := by
  ext p
  simp only [densityVec_apply, Matrix.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma densityVec_sub {Nx Nv : ℕ} (dv : ℝ) (F G : Matrix (Fin Nx) (Fin Nv) ℝ) :
    densityVec dv (F - G) = densityVec dv F - densityVec dv G := by
  ext p
  simp only [densityVec_apply, Matrix.sub_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma densityVec_smul {Nx Nv : ℕ} (dv c : ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ) :
    densityVec dv (c • F) = c • densityVec dv F := by
  ext p
  simp only [densityVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
    Finset.mul_sum]

private lemma fpOp_add (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (F H : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    fpOp G E (F + H) = fpOp G E F + fpOp G E H := by
  rw [fpOp_eq_separable, fpOp_eq_separable, fpOp_eq_separable]
  simp only [Matrix.mul_add, Matrix.add_mul]
  abel

private lemma fpOp_smul (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (c : ℝ)
    (F : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    fpOp G E (c • F) = c • fpOp G E F := by
  rw [fpOp_eq_separable, fpOp_eq_separable]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]

private lemma sum_densityVec_upwindAdvection1D1V (G : PhaseGrid1D1V)
    (F : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    ∑ p : Fin G.Nx, densityVec (gridStepV G) (upwindAdvection1D1V G F) p = 0 := by
  simp_rw [densityVec_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [← Finset.sum_mul, sum_x_upwindAdvection1D1V_eq_zero, zero_mul]

/-- First-order full-tensor IMEX scheme (`\eqref{eq:full_tensor_imex}`):
`dt⁻¹ • (fNext - fCurr) = 𝒜_h(fCurr) + eps⁻¹ • ℒ_h[ENext](fNext)`. -/
def IsFullTensorImex1 (G : PhaseGrid1D1V) (dt eps : ℝ)
    (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (ENext : Fin G.Nx → ℝ)
    (fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) : Prop :=
  dt⁻¹ • (fNext - fCurr) = upwindAdvection1D1V G fCurr + eps⁻¹ • fpOp G ENext fNext

theorem isFullTensorImex1_def (G : PhaseGrid1D1V) (dt eps : ℝ)
    (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (ENext : Fin G.Nx → ℝ)
    (fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    IsFullTensorImex1 G dt eps fCurr ENext fNext ↔
      dt⁻¹ • (fNext - fCurr) = upwindAdvection1D1V G fCurr + eps⁻¹ • fpOp G ENext fNext := by
  rw [IsFullTensorImex1]

/-- **Explicit density update** (`\eqref{eq:rho_explicit_update}`): taking the zeroth velocity
moment of `IsFullTensorImex1` eliminates the Fokker–Planck term via `densityVec_fpOpOfProfile` and
yields `ρ^{n+1} = ρ^n + Δt • ⟨𝒜_h(f^n), 1⟩_v^h`. -/
theorem densityVec_of_isFullTensorImex1 {G : PhaseGrid1D1V} {dt eps : ℝ} (hdt : dt ≠ 0)
    {fCurr fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ} {ENext : Fin G.Nx → ℝ}
    (h : IsFullTensorImex1 G dt eps fCurr ENext fNext) :
    densityVec (gridStepV G) fNext =
      densityVec (gridStepV G) fCurr +
        dt • densityVec (gridStepV G) (upwindAdvection1D1V G fCurr) := by
  have heq := (isFullTensorImex1_def G dt eps fCurr ENext fNext).mp h
  have hdv := congrArg (densityVec (gridStepV G)) heq
  rw [densityVec_smul, densityVec_sub, densityVec_add, densityVec_smul, fpOp_def,
    densityVec_fpOpOfProfile, smul_zero, add_zero] at hdv
  have hmul := congrArg (dt • ·) hdv
  rw [smul_smul, mul_inv_cancel₀ hdt, one_smul] at hmul
  exact eq_add_of_sub_eq' hmul

/-- **Spatial total mass conservation** for the first-order full-tensor IMEX scheme:
`∑ p, ρ^{n+1}_p = ∑ p, ρ^n_p`. -/
theorem sum_densityVec_of_isFullTensorImex1 {G : PhaseGrid1D1V} {dt eps : ℝ} (hdt : dt ≠ 0)
    {fCurr fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ} {ENext : Fin G.Nx → ℝ}
    (h : IsFullTensorImex1 G dt eps fCurr ENext fNext) :
    ∑ p : Fin G.Nx, densityVec (gridStepV G) fNext p =
      ∑ p : Fin G.Nx, densityVec (gridStepV G) fCurr p := by
  rw [densityVec_of_isFullTensorImex1 hdt h]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_densityVec_upwindAdvection1D1V, mul_zero, add_zero]

/-- **Dissipation identity** for `fpOp G E f` tested against `f / discreteMaxwellian G E`. -/
theorem sum_fpOp_mul_div_discreteMaxwellian_eq (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) :
    ∑ q : Fin G.Nv, fpOp G E f p q * (f p q / discreteMaxwellian G E p q) * gridStepV G =
      -(∑ k : Fin (G.Nv - 1),
          halfMaxwellian (discreteMaxwellian G E) p k *
            (f p ⟨k.1 + 1, by omega⟩ / discreteMaxwellian G E p ⟨k.1 + 1, by omega⟩ -
              f p ⟨k.1, by omega⟩ / discreteMaxwellian G E p ⟨k.1, by omega⟩) ^ 2 /
            gridStepV G) := by
  have hdv : gridStepV G ≠ 0 := (dv_pos G).ne'
  rw [← Finset.sum_mul, fpOp_def,
    sum_fpOpOfProfile_mul (gridStepV G) (discreteMaxwellian G E) f p
      (fun q ↦ f p q / discreteMaxwellian G E p q),
    div_mul_cancel₀ _ hdv]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [fpFlux_def]
  ring

/-- **Row-wise dissipativity** of `fpOp G E`:
`∑ q, [ℒ_h[E](f)]_{p,q} (f_{p,q} / M_{p,q}) Δv ≤ 0`. -/
theorem sum_fpOp_mul_div_discreteMaxwellian_nonpos (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ)
    (f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) :
    ∑ q : Fin G.Nv, fpOp G E f p q * (f p q / discreteMaxwellian G E p q) * gridStepV G ≤ 0 := by
  rw [sum_fpOp_mul_div_discreteMaxwellian_eq]
  refine neg_nonpos.mpr (Finset.sum_nonneg fun k _ ↦ ?_)
  exact div_nonneg
    (mul_nonneg (halfMaxwellian_pos (discreteMaxwellian_pos G E) p k).le (sq_nonneg _))
    (dv_pos G).le

/-- **Unconditional injectivity of the backward-Euler Fokker–Planck operator**: if `0 ≤ c` and
`f - c • ℒ_h[E](f) = 0`, then `f = 0`. -/
theorem eq_zero_of_sub_smul_fpOp_eq_zero {G : PhaseGrid1D1V} {E : Fin G.Nx → ℝ} {c : ℝ}
    (hc : 0 ≤ c) {f : Matrix (Fin G.Nx) (Fin G.Nv) ℝ} (hf : f - c • fpOp G E f = 0) :
    f = 0 := by
  have hfeq : f = c • fpOp G E f := sub_eq_zero.mp hf
  have hdv := dv_pos G
  ext p q
  rw [Matrix.zero_apply]
  have hnonneg : ∀ q' : Fin G.Nv,
      0 ≤ f p q' * (f p q' / discreteMaxwellian G E p q') * gridStepV G := fun q' ↦ by
    have hM := (discreteMaxwellian_pos G E p q').le
    have hsq : f p q' * (f p q' / discreteMaxwellian G E p q') =
        f p q' ^ 2 / discreteMaxwellian G E p q' := by ring
    rw [hsq]
    exact mul_nonneg (div_nonneg (sq_nonneg _) hM) hdv.le
  have hsum_nonneg :
      0 ≤ ∑ q' : Fin G.Nv, f p q' * (f p q' / discreteMaxwellian G E p q') * gridStepV G :=
    Finset.sum_nonneg fun q' _ ↦ hnonneg q'
  have hsum_nonpos :
      ∑ q' : Fin G.Nv, f p q' * (f p q' / discreteMaxwellian G E p q') * gridStepV G ≤ 0 := by
    have hrew :
        (∑ q' : Fin G.Nv, f p q' * (f p q' / discreteMaxwellian G E p q') * gridStepV G) =
          c * ∑ q' : Fin G.Nv,
            fpOp G E f p q' * (f p q' / discreteMaxwellian G E p q') * gridStepV G := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q' _ ↦ ?_
      have hpq : f p q' = c * fpOp G E f p q' := by
        simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hfeq p) q'
      calc f p q' * (f p q' / discreteMaxwellian G E p q') * gridStepV G
          = (c * fpOp G E f p q') * (f p q' / discreteMaxwellian G E p q') * gridStepV G := by
              rw [hpq]
        _ = c * (fpOp G E f p q' * (f p q' / discreteMaxwellian G E p q') * gridStepV G) := by
              ring
    rw [hrew]
    exact mul_nonpos_of_nonneg_of_nonpos hc (sum_fpOp_mul_div_discreteMaxwellian_nonpos G E f p)
  have hsum_zero :
      ∑ q' : Fin G.Nv, f p q' * (f p q' / discreteMaxwellian G E p q') * gridStepV G = 0 :=
    le_antisymm hsum_nonpos hsum_nonneg
  have hterm : f p q * (f p q / discreteMaxwellian G E p q) * gridStepV G = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun q' _ ↦ hnonneg q').mp hsum_zero q (Finset.mem_univ q)
  have hmul : f p q * (f p q / discreteMaxwellian G E p q) = 0 :=
    (mul_eq_zero.mp hterm).resolve_right hdv.ne'
  have hsq : f p q ^ 2 / discreteMaxwellian G E p q = 0 := by
    calc f p q ^ 2 / discreteMaxwellian G E p q
        = f p q * (f p q / discreteMaxwellian G E p q) := by ring
      _ = 0 := hmul
  have hMne : discreteMaxwellian G E p q ≠ 0 := (discreteMaxwellian_pos G E p q).ne'
  exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hsq).resolve_right hMne)

private noncomputable def implicitFpLin (G : PhaseGrid1D1V) (E : Fin G.Nx → ℝ) (c : ℝ) :
    Matrix (Fin G.Nx) (Fin G.Nv) ℝ →ₗ[ℝ] Matrix (Fin G.Nx) (Fin G.Nv) ℝ where
  toFun f := f - c • fpOp G E f
  map_add' f g := by
    rw [fpOp_add, smul_add]
    abel
  map_smul' a f := by
    rw [fpOp_smul, smul_sub, smul_comm, RingHom.id_apply]

private lemma implicitFpLin_bijective {G : PhaseGrid1D1V} {E : Fin G.Nx → ℝ} {c : ℝ}
    (hc : 0 ≤ c) : Function.Bijective (implicitFpLin G E c) := by
  have hinj : Function.Injective (implicitFpLin G E c) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    exact eq_zero_of_sub_smul_fpOp_eq_zero hc hf
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- **Unconditional existence and uniqueness for the 1st-order full-tensor IMEX step** given any
frozen electric field `ENext`: for `0 < dt` and `0 < eps`, there exists a unique `fNext` solving
`IsFullTensorImex1 G dt eps fCurr ENext fNext`. -/
theorem existsUnique_fullTensorImex1_of_field {G : PhaseGrid1D1V} {dt eps : ℝ}
    (hdt : 0 < dt) (heps : 0 < eps) (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (ENext : Fin G.Nx → ℝ) :
    ∃! fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ, IsFullTensorImex1 G dt eps fCurr ENext fNext := by
  have hc : 0 ≤ dt * eps⁻¹ := mul_nonneg hdt.le (inv_nonneg.mpr heps.le)
  let rhs : Matrix (Fin G.Nx) (Fin G.Nv) ℝ := fCurr + dt • upwindAdvection1D1V G fCurr
  have hiff : ∀ fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ,
      IsFullTensorImex1 G dt eps fCurr ENext fNext ↔
        implicitFpLin G ENext (dt * eps⁻¹) fNext = rhs := fun fNext ↦ by
    rw [isFullTensorImex1_def]
    constructor
    · intro h
      have hmul := congrArg (dt • ·) h
      rw [smul_smul, mul_inv_cancel₀ hdt.ne', one_smul, smul_add, smul_smul] at hmul
      change fNext - (dt * eps⁻¹) • fpOp G ENext fNext = rhs
      rw [sub_eq_iff_eq_add']
      nth_rw 1 [sub_eq_iff_eq_add'.mp hmul]
      simp only [rhs]
      abel
    · intro h
      change fNext - (dt * eps⁻¹) • fpOp G ENext fNext = rhs at h
      have hf := eq_add_of_sub_eq' h
      have hsub : fNext - fCurr =
          dt • upwindAdvection1D1V G fCurr + (dt * eps⁻¹) • fpOp G ENext fNext := by
        calc fNext - fCurr
            = ((dt * eps⁻¹) • fpOp G ENext fNext + rhs) - fCurr := by nth_rw 1 [hf]
          _ = dt • upwindAdvection1D1V G fCurr + (dt * eps⁻¹) • fpOp G ENext fNext := by
              simp only [rhs]; abel
      have hmul := congrArg (dt⁻¹ • ·) hsub
      rw [smul_add, smul_smul, inv_mul_cancel₀ hdt.ne', one_smul, smul_smul, ← mul_assoc,
        inv_mul_cancel₀ hdt.ne', one_mul] at hmul
      exact hmul
  obtain ⟨fNext, hfNext, huniq⟩ := (implicitFpLin_bijective hc).existsUnique rhs
  exact ⟨fNext, (hiff fNext).mpr hfNext, fun f hf ↦ huniq f ((hiff f).mp hf)⟩

/-- **Existence of a coupled first-order full-tensor IMEX + periodic Poisson solution**: given
`0 < dt`, `0 < eps`, `fCurr`, and a background charge `eta` satisfying global neutrality
`∑ p, (densityVec (gridStepV G) fCurr p - eta p) = 0`, there exist `(phiNext, ENext, fNext)`
solving the periodic Poisson system and `IsFullTensorImex1 G dt eps fCurr ENext fNext`. -/
theorem exists_fullTensorImex1_with_poisson {G : PhaseGrid1D1V} {dt eps : ℝ}
    (hdt : 0 < dt) (heps : 0 < eps) (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (eta : Fin G.Nx → ℝ)
    (hneutral : ∑ p : Fin G.Nx, (densityVec (gridStepV G) fCurr p - eta p) = 0) :
    ∃ (phiNext : ZMod G.Nx → ℝ) (ENext : Fin G.Nx → ℝ) (fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ),
      periodicPoissonMatrix G.Nx (gridStepX G) *ᵥ phiNext =
          (fun i ↦
            (densityVec (gridStepV G) fCurr ((finToZModEquiv G.Nx).symm i) +
              dt * densityVec (gridStepV G) (upwindAdvection1D1V G fCurr)
                ((finToZModEquiv G.Nx).symm i)) -
              eta ((finToZModEquiv G.Nx).symm i)) ∧
        ENext = periodicCentralGrad (gridStepX G) phiNext ∘ finToZModEquiv G.Nx ∧
        IsFullTensorImex1 G dt eps fCurr ENext fNext := by
  let rhoNext : Fin G.Nx → ℝ :=
    densityVec (gridStepV G) fCurr + dt • densityVec (gridStepV G) (upwindAdvection1D1V G fCurr)
  let rhs : ZMod G.Nx → ℝ :=
    fun i ↦ rhoNext ((finToZModEquiv G.Nx).symm i) - eta ((finToZModEquiv G.Nx).symm i)
  have hrhs_zero : ∑ i : ZMod G.Nx, rhs i = 0 := by
    have hcomp : ∑ i : ZMod G.Nx, rhs i = ∑ p : Fin G.Nx, (rhoNext p - eta p) := by
      simpa only [rhs] using
        Equiv.sum_comp (finToZModEquiv G.Nx).symm (fun p ↦ rhoNext p - eta p)
    rw [hcomp]
    have hsplit : ∑ p : Fin G.Nx, (rhoNext p - eta p) =
        ∑ p : Fin G.Nx, (densityVec (gridStepV G) fCurr p - eta p) +
          dt * ∑ p : Fin G.Nx, densityVec (gridStepV G) (upwindAdvection1D1V G fCurr) p := by
      simp only [rhoNext, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hsplit, hneutral, sum_densityVec_upwindAdvection1D1V, mul_zero, add_zero]
  obtain ⟨phiNext, hphi, _⟩ := exists_periodicPoisson_sol (dx_pos G).ne' hrhs_zero
  let ENext : Fin G.Nx → ℝ := periodicCentralGrad (gridStepX G) phiNext ∘ finToZModEquiv G.Nx
  obtain ⟨fNext, hfNext, _⟩ := existsUnique_fullTensorImex1_of_field hdt heps fCurr ENext
  refine ⟨phiNext, ENext, fNext, ?_, rfl, hfNext⟩
  simpa only [rhs, rhoNext, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hphi

end FullTensorImex1

/-! ### 2. First-Order Low-Rank IMEX Scheme (Algorithm 1) -/

section LowRankImex1

/-- Predicted density vector `\hat{ρ}^{n+1} = ρ^n + Δt ⟨𝒜_h(f^n), 1⟩_v^h`
(`\eqref{eq:rho_hat_update}`). -/
noncomputable def predictedDensity1 (G : PhaseGrid1D1V) (dt : ℝ)
    (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) : Fin G.Nx → ℝ :=
  densityVec (gridStepV G) fCurr + dt • densityVec (gridStepV G) (upwindAdvection1D1V G fCurr)

theorem predictedDensity1_def (G : PhaseGrid1D1V) (dt : ℝ)
    (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    predictedDensity1 G dt fCurr =
      densityVec (gridStepV G) fCurr +
        dt • densityVec (gridStepV G) (upwindAdvection1D1V G fCurr) := by
  rw [predictedDensity1]

@[simp, grind =]
theorem predictedDensity1_apply (G : PhaseGrid1D1V) (dt : ℝ)
    (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (p : Fin G.Nx) :
    predictedDensity1 G dt fCurr p =
      densityVec (gridStepV G) fCurr p +
        dt * densityVec (gridStepV G) (upwindAdvection1D1V G fCurr) p := by
  rw [predictedDensity1]; rfl

/-- Total mass conservation of the predicted density `\hat{ρ}^{n+1}`
(`\eqref{eq:rho_hat_update}`). -/
theorem sum_predictedDensity1_eq (G : PhaseGrid1D1V) (dt : ℝ)
    (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    ∑ p : Fin G.Nx, predictedDensity1 G dt fCurr p =
      ∑ p : Fin G.Nx, densityVec (gridStepV G) fCurr p := by
  simp only [predictedDensity1_apply, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_densityVec_upwindAdvection1D1V, mul_zero, add_zero]

/-- Decoupled `r × r` implicit matrix at spatial cell `p` in the 1st-order K-step. -/
noncomputable def kStepMat {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (ENext : Fin G.Nx → ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ) (p : Fin G.Nx) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun j ℓ ↦
    dt⁻¹ * (if j = ℓ then 1 else 0) -
      eps⁻¹ *
        (betaWeight G ENext p *
            innerV (gridStepV G) (velAlphaOp G *ᵥ (fun q ↦ VCurr q ℓ)) (fun q ↦ VCurr q j) +
          (betaWeight G ENext p)⁻¹ *
            innerV (gridStepV G) (velInvAlphaOp G *ᵥ (fun q ↦ VCurr q ℓ)) (fun q ↦ VCurr q j))

theorem kStepMat_def {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (ENext : Fin G.Nx → ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ) (p : Fin G.Nx) :
    kStepMat G dt eps ENext VCurr p =
      Matrix.of fun j ℓ ↦
        dt⁻¹ * (if j = ℓ then 1 else 0) -
          eps⁻¹ *
            (betaWeight G ENext p *
                innerV (gridStepV G) (velAlphaOp G *ᵥ (fun q ↦ VCurr q ℓ)) (fun q ↦ VCurr q j) +
              (betaWeight G ENext p)⁻¹ *
                innerV (gridStepV G) (velInvAlphaOp G *ᵥ (fun q ↦ VCurr q ℓ))
                  (fun q ↦ VCurr q j)) := by
  rw [kStepMat]

/-- Decoupled `r`-vector right-hand side at spatial cell `p` in the 1st-order K-step. -/
noncomputable def kStepRhs {r : ℕ} (G : PhaseGrid1D1V) (dt : ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ) (KCurr : Matrix (Fin G.Nx) (Fin r) ℝ)
    (p : Fin G.Nx) (j : Fin r) : ℝ :=
  dt⁻¹ * KCurr p j +
    ∑ ℓ : Fin r,
      ((-(KCurr p ℓ - KCurr (periodicPrev G.Nx p) ℓ) / gridStepX G) *
          innerV (gridStepV G) (fun q ↦ max (gridV G q) 0 * VCurr q ℓ) (fun q ↦ VCurr q j) +
        ((KCurr (periodicNext G.Nx p) ℓ - KCurr p ℓ) / gridStepX G) *
          innerV (gridStepV G) (fun q ↦ max (-(gridV G q)) 0 * VCurr q ℓ) (fun q ↦ VCurr q j))

theorem kStepRhs_def {r : ℕ} (G : PhaseGrid1D1V) (dt : ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ) (KCurr : Matrix (Fin G.Nx) (Fin r) ℝ)
    (p : Fin G.Nx) (j : Fin r) :
    kStepRhs G dt VCurr KCurr p j =
      dt⁻¹ * KCurr p j +
        ∑ ℓ : Fin r,
          ((-(KCurr p ℓ - KCurr (periodicPrev G.Nx p) ℓ) / gridStepX G) *
              innerV (gridStepV G) (fun q ↦ max (gridV G q) 0 * VCurr q ℓ)
                (fun q ↦ VCurr q j) +
            ((KCurr (periodicNext G.Nx p) ℓ - KCurr p ℓ) / gridStepX G) *
              innerV (gridStepV G) (fun q ↦ max (-(gridV G q)) 0 * VCurr q ℓ)
                (fun q ↦ VCurr q j)) := by
  rw [kStepRhs]

/-- First-order low-rank IMEX K-step equation (`\eqref{eq:K_fd_imex}`):
`dt⁻¹ * (KNext p j - KCurr p j)` equals the velocity projection onto `VCurr_j` of
`𝒜_h(KCurr * VCurrᵀ) + eps⁻¹ • ℒ_h[ENext](KNext * VCurrᵀ)`. -/
def IsKStepImex1 {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (ENext : Fin G.Nx → ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ)
    (KCurr KNext : Matrix (Fin G.Nx) (Fin r) ℝ) : Prop :=
  ∀ (p : Fin G.Nx) (j : Fin r),
    dt⁻¹ * (KNext p j - KCurr p j) =
      velInnerMatrix (gridStepV G) (upwindAdvection1D1V G (KCurr * VCurrᵀ))
          (fun q ↦ VCurr q j) p +
        eps⁻¹ * velInnerMatrix (gridStepV G) (fpOp G ENext (KNext * VCurrᵀ))
          (fun q ↦ VCurr q j) p

theorem isKStepImex1_def {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (ENext : Fin G.Nx → ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ) (KCurr KNext : Matrix (Fin G.Nx) (Fin r) ℝ) :
    IsKStepImex1 G dt eps ENext VCurr KCurr KNext ↔
      ∀ (p : Fin G.Nx) (j : Fin r),
        dt⁻¹ * (KNext p j - KCurr p j) =
          velInnerMatrix (gridStepV G) (upwindAdvection1D1V G (KCurr * VCurrᵀ))
              (fun q ↦ VCurr q j) p +
            eps⁻¹ * velInnerMatrix (gridStepV G) (fpOp G ENext (KNext * VCurrᵀ))
              (fun q ↦ VCurr q j) p := by
  rw [IsKStepImex1]

/-- **Decoupling of the 1st-order K-step**: `IsKStepImex1` is equivalent to `G.Nx` decoupled
`r × r` linear systems
`kStepMat G dt eps ENext VCurr p *ᵥ KNext p = kStepRhs G dt VCurr KCurr p`. -/
theorem isKStepImex1_iff_decoupled {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ)
    (ENext : Fin G.Nx → ℝ) (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ)
    (KCurr KNext : Matrix (Fin G.Nx) (Fin r) ℝ) :
    IsKStepImex1 G dt eps ENext VCurr KCurr KNext ↔
      ∀ p : Fin G.Nx, kStepMat G dt eps ENext VCurr p *ᵥ KNext p =
        kStepRhs G dt VCurr KCurr p := by
  rw [isKStepImex1_def]
  have hrow (p : Fin G.Nx) (j : Fin r) :
      (kStepMat G dt eps ENext VCurr p *ᵥ KNext p) j =
        dt⁻¹ * KNext p j -
          eps⁻¹ * velInnerMatrix (gridStepV G) (fpOp G ENext (KNext * VCurrᵀ))
            (fun q ↦ VCurr q j) p := by
    rw [Matrix.mulVec, dotProduct, kStepMat_def, fpOp_velProj_K_step]
    simp only [Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, mul_assoc, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
    congr 2
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  have hrhs (p : Fin G.Nx) (j : Fin r) :
      kStepRhs G dt VCurr KCurr p j =
        dt⁻¹ * KCurr p j +
          velInnerMatrix (gridStepV G) (upwindAdvection1D1V G (KCurr * VCurrᵀ))
            (fun q ↦ VCurr q j) p := by
    rw [kStepRhs_def, upwindAdvection1D1V_velProj_K_step]
  constructor
  · intro h p
    ext j
    rw [hrow p j, hrhs p j]
    linarith [h p j]
  · intro h p j
    have hp := congrFun (h p) j
    rw [hrow p j, hrhs p j] at hp
    linarith

/-- Explicit first-order low-rank IMEX S-step update `S^{(2)}` (`\eqref{eq:S_fd_forward}`). -/
noncomputable def sStepForward1 {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ)
    (ENext : Fin G.Nx → ℝ) (XNext : Matrix (Fin G.Nx) (Fin r) ℝ)
    (S1 : Matrix (Fin r) (Fin r) ℝ) (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j ↦
    S1 i j -
      dt *
        (innerXV (gridStepX G) (gridStepV G)
            (upwindAdvection1D1V G (lowRankAnsatz XNext S1 VCurr))
            (Matrix.vecMulVec (fun p ↦ XNext p i) (fun q ↦ VCurr q j)) +
          eps⁻¹ *
            innerXV (gridStepX G) (gridStepV G)
              (fpOp G ENext (lowRankAnsatz XNext S1 VCurr))
              (Matrix.vecMulVec (fun p ↦ XNext p i) (fun q ↦ VCurr q j)))

theorem sStepForward1_def {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (ENext : Fin G.Nx → ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (S1 : Matrix (Fin r) (Fin r) ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ) :
    sStepForward1 G dt eps ENext XNext S1 VCurr =
      Matrix.of fun i j ↦
        S1 i j -
          dt *
            (innerXV (gridStepX G) (gridStepV G)
                (upwindAdvection1D1V G (lowRankAnsatz XNext S1 VCurr))
                (Matrix.vecMulVec (fun p ↦ XNext p i) (fun q ↦ VCurr q j)) +
              eps⁻¹ *
                innerXV (gridStepX G) (gridStepV G)
                  (fpOp G ENext (lowRankAnsatz XNext S1 VCurr))
                  (Matrix.vecMulVec (fun p ↦ XNext p i) (fun q ↦ VCurr q j))) := by
  rw [sStepForward1]

@[simp, grind =]
theorem sStepForward1_apply {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (ENext : Fin G.Nx → ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (S1 : Matrix (Fin r) (Fin r) ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ) (i j : Fin r) :
    sStepForward1 G dt eps ENext XNext S1 VCurr i j =
      S1 i j -
        dt *
          (innerXV (gridStepX G) (gridStepV G)
              (upwindAdvection1D1V G (lowRankAnsatz XNext S1 VCurr))
              (Matrix.vecMulVec (fun p ↦ XNext p i) (fun q ↦ VCurr q j)) +
            eps⁻¹ *
              innerXV (gridStepX G) (gridStepV G)
                (fpOp G ENext (lowRankAnsatz XNext S1 VCurr))
                (Matrix.vecMulVec (fun p ↦ XNext p i) (fun q ↦ VCurr q j))) := by
  rw [sStepForward1]; rfl

/-- **S-step separability of upwind advection**: projecting `𝒜_h(X * S * Vᵀ)` onto `X_i V_j`
decouples into spatial difference Gram matrices and velocity moment matrices. -/
theorem upwindAdvection1D1V_tensorProj_S_step {r : ℕ} (G : PhaseGrid1D1V)
    (X : Matrix (Fin G.Nx) (Fin r) ℝ) (S : Matrix (Fin r) (Fin r) ℝ)
    (V : Matrix (Fin G.Nv) (Fin r) ℝ) (i j : Fin r) :
    innerXV (gridStepX G) (gridStepV G)
        (upwindAdvection1D1V G (lowRankAnsatz X S V))
        (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j)) =
      ∑ k : Fin r, ∑ ℓ : Fin r, S k ℓ *
        (innerX (gridStepX G)
            (fun p ↦ -(X p k - X (periodicPrev G.Nx p) k) / gridStepX G) (fun p ↦ X p i) *
            innerV (gridStepV G) (fun q ↦ max (gridV G q) 0 * V q ℓ) (fun q ↦ V q j) +
          innerX (gridStepX G)
            (fun p ↦ (X (periodicNext G.Nx p) k - X p k) / gridStepX G) (fun p ↦ X p i) *
            innerV (gridStepV G) (fun q ↦ max (-(gridV G q)) 0 * V q ℓ) (fun q ↦ V q j)) := by
  rw [innerXV_eq_innerX_velInner, innerX_apply, lowRankAnsatz_def]
  simp_rw [upwindAdvection1D1V_velProj_K_step G (X * S) V _ j]
  have hp (p : Fin G.Nx) :
      (∑ ℓ : Fin r,
          ((-( (X * S) p ℓ - (X * S) (periodicPrev G.Nx p) ℓ ) / gridStepX G) *
              innerV (gridStepV G) (fun q ↦ max (gridV G q) 0 * V q ℓ) (fun q ↦ V q j) +
            (((X * S) (periodicNext G.Nx p) ℓ - (X * S) p ℓ) / gridStepX G) *
              innerV (gridStepV G) (fun q ↦ max (-(gridV G q)) 0 * V q ℓ) (fun q ↦ V q j))) *
          X p i * gridStepX G =
        ∑ k : Fin r, ∑ ℓ : Fin r, S k ℓ *
          (((-(X p k - X (periodicPrev G.Nx p) k) / gridStepX G) * X p i * gridStepX G) *
              innerV (gridStepV G) (fun q ↦ max (gridV G q) 0 * V q ℓ) (fun q ↦ V q j) +
            (((X (periodicNext G.Nx p) k - X p k) / gridStepX G) * X p i * gridStepX G) *
              innerV (gridStepV G) (fun q ↦ max (-(gridV G q)) 0 * V q ℓ) (fun q ↦ V q j)) := by
    have hterm (ℓ : Fin r) :
        ((-( (X * S) p ℓ - (X * S) (periodicPrev G.Nx p) ℓ ) / gridStepX G) *
            innerV (gridStepV G) (fun q ↦ max (gridV G q) 0 * V q ℓ) (fun q ↦ V q j) +
          (((X * S) (periodicNext G.Nx p) ℓ - (X * S) p ℓ) / gridStepX G) *
            innerV (gridStepV G) (fun q ↦ max (-(gridV G q)) 0 * V q ℓ) (fun q ↦ V q j)) =
          ∑ k : Fin r, S k ℓ *
            ((-(X p k - X (periodicPrev G.Nx p) k) / gridStepX G) *
                innerV (gridStepV G) (fun q ↦ max (gridV G q) 0 * V q ℓ) (fun q ↦ V q j) +
              ((X (periodicNext G.Nx p) k - X p k) / gridStepX G) *
                innerV (gridStepV G) (fun q ↦ max (-(gridV G q)) 0 * V q ℓ)
                  (fun q ↦ V q j)) := by
      simp only [Matrix.mul_apply, ← Finset.sum_sub_distrib, Finset.sum_div,
        ← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    simp_rw [hterm]
    rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    ring
  simp_rw [hp]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext k
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [innerX_apply, Finset.sum_add_distrib, Finset.sum_mul]

/-- **Separable evaluation of `sStepForward1`** (`\eqref{eq:S_fd_forward}`): expresses the
explicit S-step entrywise via decoupled spatial and velocity `r × r` matrices using
`fpOp_tensorProj_S_step` and `upwindAdvection1D1V_tensorProj_S_step`. -/
theorem sStepForward1_apply_separable {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ)
    (ENext : Fin G.Nx → ℝ) (XNext : Matrix (Fin G.Nx) (Fin r) ℝ)
    (S1 : Matrix (Fin r) (Fin r) ℝ) (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ) (i j : Fin r) :
    sStepForward1 G dt eps ENext XNext S1 VCurr i j =
      S1 i j -
        dt *
          ((∑ k : Fin r, ∑ ℓ : Fin r, S1 k ℓ *
              (innerX (gridStepX G)
                  (fun p ↦ -(XNext p k - XNext (periodicPrev G.Nx p) k) / gridStepX G)
                  (fun p ↦ XNext p i) *
                  innerV (gridStepV G) (fun q ↦ max (gridV G q) 0 * VCurr q ℓ)
                    (fun q ↦ VCurr q j) +
                innerX (gridStepX G)
                  (fun p ↦ (XNext (periodicNext G.Nx p) k - XNext p k) / gridStepX G)
                  (fun p ↦ XNext p i) *
                  innerV (gridStepV G) (fun q ↦ max (-(gridV G q)) 0 * VCurr q ℓ)
                    (fun q ↦ VCurr q j))) +
            eps⁻¹ *
              (∑ k : Fin r, ∑ ℓ : Fin r, S1 k ℓ *
                (innerX (gridStepX G) (fun p ↦ betaWeight G ENext p * XNext p k)
                    (fun p ↦ XNext p i) *
                    innerV (gridStepV G) (velAlphaOp G *ᵥ (fun q ↦ VCurr q ℓ))
                      (fun q ↦ VCurr q j) +
                  innerX (gridStepX G) (fun p ↦ (betaWeight G ENext p)⁻¹ * XNext p k)
                    (fun p ↦ XNext p i) *
                    innerV (gridStepV G) (velInvAlphaOp G *ᵥ (fun q ↦ VCurr q ℓ))
                      (fun q ↦ VCurr q j)))) := by
  rw [sStepForward1_apply, upwindAdvection1D1V_tensorProj_S_step, fpOp_tensorProj_S_step]

/-- **L-step separability of upwind advection**: projecting `𝒜_h(X * Lᵀ)` onto `X_i` decouples
into spatial difference Gram matrices and pointwise velocity multipliers. -/
theorem upwindAdvection1D1V_spaceProj_L_step {r : ℕ} (G : PhaseGrid1D1V)
    (X : Matrix (Fin G.Nx) (Fin r) ℝ) (L : Matrix (Fin G.Nv) (Fin r) ℝ)
    (i : Fin r) (q : Fin G.Nv) :
    spaceInnerMatrix (gridStepX G) (upwindAdvection1D1V G (X * Lᵀ)) (fun p ↦ X p i) q =
      ∑ k : Fin r,
        (innerX (gridStepX G)
            (fun p ↦ -(X p k - X (periodicPrev G.Nx p) k) / gridStepX G) (fun p ↦ X p i) *
            max (gridV G q) 0 +
          innerX (gridStepX G)
            (fun p ↦ (X (periodicNext G.Nx p) k - X p k) / gridStepX G) (fun p ↦ X p i) *
            max (-(gridV G q)) 0) * L q k := by
  rw [spaceInnerMatrix_apply]
  have hXL (p : Fin G.Nx) : (X * Lᵀ) p q = ∑ k : Fin r, X p k * L q k := by
    rw [Matrix.mul_apply]
    simp [Matrix.transpose_apply]
  have hterm (p : Fin G.Nx) :
      upwindAdvection1D1V G (X * Lᵀ) p q * X p i * gridStepX G =
        ∑ k : Fin r,
          (((-(X p k - X (periodicPrev G.Nx p) k) / gridStepX G) * X p i * gridStepX G) *
              max (gridV G q) 0 +
            (((X (periodicNext G.Nx p) k - X p k) / gridStepX G) * X p i * gridStepX G) *
              max (-(gridV G q)) 0) * L q k := by
    have hdiff1 : (X * Lᵀ) p q - (X * Lᵀ) (periodicPrev G.Nx p) q =
        ∑ k : Fin r, (X p k - X (periodicPrev G.Nx p) k) * L q k := by
      rw [hXL, hXL, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hdiff2 : (X * Lᵀ) (periodicNext G.Nx p) q - (X * Lᵀ) p q =
        ∑ k : Fin r, (X (periodicNext G.Nx p) k - X p k) * L q k := by
      rw [hXL, hXL, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [upwindAdvection1D1V_apply, hdiff1, hdiff2, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [← Finset.sum_mul, innerX_apply, Finset.sum_add_distrib]

/-- Explicit decoupled right-hand side in the 1st-order L-step (`\eqref{eq:L_fd_imex}`). -/
noncomputable def lStepRhs {r : ℕ} (G : PhaseGrid1D1V) (dt : ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (L2 : Matrix (Fin G.Nv) (Fin r) ℝ)
    (i : Fin r) (q : Fin G.Nv) : ℝ :=
  dt⁻¹ * L2 q i +
    ∑ k : Fin r,
      (innerX (gridStepX G)
          (fun p ↦ -(XNext p k - XNext (periodicPrev G.Nx p) k) / gridStepX G)
          (fun p ↦ XNext p i) * max (gridV G q) 0 +
        innerX (gridStepX G)
          (fun p ↦ (XNext (periodicNext G.Nx p) k - XNext p k) / gridStepX G)
          (fun p ↦ XNext p i) * max (-(gridV G q)) 0) * L2 q k

theorem lStepRhs_def {r : ℕ} (G : PhaseGrid1D1V) (dt : ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (L2 : Matrix (Fin G.Nv) (Fin r) ℝ)
    (i : Fin r) (q : Fin G.Nv) :
    lStepRhs G dt XNext L2 i q =
      dt⁻¹ * L2 q i +
        ∑ k : Fin r,
          (innerX (gridStepX G)
              (fun p ↦ -(XNext p k - XNext (periodicPrev G.Nx p) k) / gridStepX G)
              (fun p ↦ XNext p i) * max (gridV G q) 0 +
            innerX (gridStepX G)
              (fun p ↦ (XNext (periodicNext G.Nx p) k - XNext p k) / gridStepX G)
              (fun p ↦ XNext p i) * max (-(gridV G q)) 0) * L2 q k := by
  rw [lStepRhs]

/-- First-order low-rank IMEX L-step equation (`\eqref{eq:L_fd_imex}`):
`dt⁻¹ * (LNext q i - L2 q i)` equals the spatial projection onto `XNext_i` of
`𝒜_h(XNext * L2ᵀ) + eps⁻¹ • ℒ_h[ENext](XNext * LNextᵀ)`. -/
def IsLStepImex1 {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (ENext : Fin G.Nx → ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ)
    (L2 LNext : Matrix (Fin G.Nv) (Fin r) ℝ) : Prop :=
  ∀ (i : Fin r) (q : Fin G.Nv),
    dt⁻¹ * (LNext q i - L2 q i) =
      spaceInnerMatrix (gridStepX G) (upwindAdvection1D1V G (XNext * L2ᵀ))
          (fun p ↦ XNext p i) q +
        eps⁻¹ * spaceInnerMatrix (gridStepX G) (fpOp G ENext (XNext * LNextᵀ))
          (fun p ↦ XNext p i) q

theorem isLStepImex1_def {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (ENext : Fin G.Nx → ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (L2 LNext : Matrix (Fin G.Nv) (Fin r) ℝ) :
    IsLStepImex1 G dt eps ENext XNext L2 LNext ↔
      ∀ (i : Fin r) (q : Fin G.Nv),
        dt⁻¹ * (LNext q i - L2 q i) =
          spaceInnerMatrix (gridStepX G) (upwindAdvection1D1V G (XNext * L2ᵀ))
              (fun p ↦ XNext p i) q +
            eps⁻¹ * spaceInnerMatrix (gridStepX G) (fpOp G ENext (XNext * LNextᵀ))
              (fun p ↦ XNext p i) q := by
  rw [IsLStepImex1]

/-- **Block-tridiagonal decoupling of the 1st-order L-step**: `IsLStepImex1` is equivalent to the
`(r N_v) × (r N_v)` velocity block-tridiagonal linear system in terms of `velAlphaOp G`,
`velInvAlphaOp G`, and `r × r` spatial Gram matrices (`fpOp_spaceProj_L_step`). -/
theorem isLStepImex1_iff_decoupled {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ)
    (ENext : Fin G.Nx → ℝ) (XNext : Matrix (Fin G.Nx) (Fin r) ℝ)
    (L2 LNext : Matrix (Fin G.Nv) (Fin r) ℝ) :
    IsLStepImex1 G dt eps ENext XNext L2 LNext ↔
      ∀ (i : Fin r) (q : Fin G.Nv),
        dt⁻¹ * LNext q i -
          eps⁻¹ *
            (∑ k : Fin r,
              (innerX (gridStepX G) (fun p ↦ betaWeight G ENext p * XNext p k)
                  (fun p ↦ XNext p i) * (velAlphaOp G *ᵥ (fun q' ↦ LNext q' k)) q +
                innerX (gridStepX G) (fun p ↦ (betaWeight G ENext p)⁻¹ * XNext p k)
                  (fun p ↦ XNext p i) * (velInvAlphaOp G *ᵥ (fun q' ↦ LNext q' k)) q)) =
          lStepRhs G dt XNext L2 i q := by
  rw [isLStepImex1_def]
  simp_rw [lStepRhs_def, ← upwindAdvection1D1V_spaceProj_L_step, ← fpOp_spaceProj_L_step]
  refine ⟨fun h i q ↦ by linarith [h i q], fun h i q ↦ by linarith [h i q]⟩

private lemma projX_mul_left_mul_transpose {Nx Nv r : ℕ} (dx : ℝ)
    {X : Matrix (Fin Nx) (Fin r) ℝ} (hX : IsXOrthonormal dx X)
    (L : Matrix (Fin Nv) (Fin r) ℝ) :
    projX dx X * (X * Lᵀ) = X * Lᵀ := by
  rw [projX_def, Matrix.qOrthProj_def]
  have hXtX : Xᵀ * (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) * X = 1 :=
    (Matrix.isQOrthonormal_def _ _).mp ((isXOrthonormal_def dx X).mp hX)
  calc X * Xᵀ * (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) * (X * Lᵀ)
      = X * (Xᵀ * (dx • (1 : Matrix (Fin Nx) (Fin Nx) ℝ)) * X) * Lᵀ := by
          simp only [Matrix.mul_assoc]
    _ = X * Lᵀ := by rw [hXtX, Matrix.mul_one]

private lemma projX_mul_apply {Nx Nv r : ℕ} (dx : ℝ)
    (X : Matrix (Fin Nx) (Fin r) ℝ) (F : Matrix (Fin Nx) (Fin Nv) ℝ)
    (p : Fin Nx) (q : Fin Nv) :
    (projX dx X * F) p q =
      ∑ i : Fin r, X p i * spaceInnerMatrix dx F (fun p' ↦ X p' i) q := by
  rw [projX_def, Matrix.qOrthProj_def, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.smul_mul,
    Matrix.one_mul, Matrix.mul_smul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, spaceInnerMatrix_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p' _ ↦ ?_
  rw [Matrix.transpose_apply]
  ring

/-- **L-step spatial projector identity (`\eqref{eq:L_fd_imex}` sign)**: for `f2 = XNext * L2ᵀ`
and `fNext = XNext * LNextᵀ` with `IsXOrthonormal (gridStepX G) XNext`,
`projX (gridStepX G) XNext * fNext = fNext` and
`projX (gridStepX G) XNext * fpOp G ENext fNext` equals
`eps • (dt⁻¹ • (fNext - f2) - projX (gridStepX G) XNext * upwindAdvection1D1V G f2)`. -/
theorem projX_mul_fpOp_of_isLStepImex1 {r : ℕ} {G : PhaseGrid1D1V} {dt eps : ℝ}
    (heps : eps ≠ 0) {ENext : Fin G.Nx → ℝ}
    {XNext : Matrix (Fin G.Nx) (Fin r) ℝ} (hX : IsXOrthonormal (gridStepX G) XNext)
    {L2 LNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    (hL : IsLStepImex1 G dt eps ENext XNext L2 LNext) :
    let f2 := XNext * L2ᵀ
    let fNext := XNext * LNextᵀ
    projX (gridStepX G) XNext * fNext = fNext ∧
      projX (gridStepX G) XNext * fpOp G ENext fNext =
        eps • (dt⁻¹ • (fNext - f2) -
          projX (gridStepX G) XNext * upwindAdvection1D1V G f2) := by
  dsimp only
  refine ⟨projX_mul_left_mul_transpose (gridStepX G) hX LNext, ?_⟩
  ext p q
  rw [projX_mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.sub_apply, projX_mul_apply]
  have hrow (i : Fin r) :
      spaceInnerMatrix (gridStepX G) (fpOp G ENext (XNext * LNextᵀ)) (fun p' ↦ XNext p' i) q =
        eps * (dt⁻¹ * (LNext q i - L2 q i) -
          spaceInnerMatrix (gridStepX G) (upwindAdvection1D1V G (XNext * L2ᵀ))
            (fun p' ↦ XNext p' i) q) := by
    have hi := (isLStepImex1_def G dt eps ENext XNext L2 LNext).mp hL i q
    have heq : eps⁻¹ * spaceInnerMatrix (gridStepX G) (fpOp G ENext (XNext * LNextᵀ))
        (fun p' ↦ XNext p' i) q =
        dt⁻¹ * (LNext q i - L2 q i) -
          spaceInnerMatrix (gridStepX G) (upwindAdvection1D1V G (XNext * L2ᵀ))
            (fun p' ↦ XNext p' i) q := by linarith
    have hmul := congrArg (eps * ·) heq
    rw [← mul_assoc, mul_inv_cancel₀ heps, one_mul] at hmul
    exact hmul
  have hf : (XNext * LNextᵀ) p q - (XNext * L2ᵀ) p q =
      ∑ i : Fin r, XNext p i * (LNext q i - L2 q i) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  simp_rw [hrow]
  rw [hf, Finset.mul_sum]
  simp only [mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- **Spatial thin GQR factorization**: when `r ≤ G.Nx`, any spatial mode matrix `K` factors as
`X * R` with `IsXOrthonormal (gridStepX G) X`, `R` upper triangular, and `0 ≤ R j j`. -/
theorem exists_gqr_spatial {r : ℕ} (G : PhaseGrid1D1V) (hr : r ≤ G.Nx)
    (K : Matrix (Fin G.Nx) (Fin r) ℝ) :
    ∃ (X : Matrix (Fin G.Nx) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ),
      IsXOrthonormal (gridStepX G) X ∧ R.IsUpperTriangular ∧ (∀ j, 0 ≤ R j j) ∧ X * R = K := by
  obtain ⟨X, R, hX, hR, hnn, hXR⟩ :=
    Matrix.exists_gqr_factorization hr (fun _ : Fin G.Nx ↦ dx_pos G) K
  refine ⟨X, R, ?_, hR, hnn, hXR⟩
  rwa [isXOrthonormal_def, Matrix.smul_one_eq_diagonal]

/-- **Velocity thin GQR factorization**: when `r ≤ G.Nv`, any velocity mode matrix `L` factors as
`V * R` with `IsVOrthonormal (gridStepV G) V`, `R` upper triangular, and `0 ≤ R j j`. -/
theorem exists_gqr_velocity {r : ℕ} (G : PhaseGrid1D1V) (hr : r ≤ G.Nv)
    (L : Matrix (Fin G.Nv) (Fin r) ℝ) :
    ∃ (V : Matrix (Fin G.Nv) (Fin r) ℝ) (R : Matrix (Fin r) (Fin r) ℝ),
      IsVOrthonormal (gridStepV G) V ∧ R.IsUpperTriangular ∧ (∀ j, 0 ≤ R j j) ∧ V * R = L := by
  obtain ⟨V, R, hV, hR, hnn, hVR⟩ :=
    Matrix.exists_gqr_factorization hr (fun _ : Fin G.Nv ↦ dv_pos G) L
  refine ⟨V, R, ?_, hR, hnn, hVR⟩
  rwa [isVOrthonormal_def, Matrix.smul_one_eq_diagonal]

/-- **Explicit intermediate-stage relation for Algorithm 1** (`\ref{alg:first_order}`): records the
predicted density Poisson solve `(phiNext, ENext)`, K-step `\eqref{eq:K_fd_imex}` solution `K1`,
spatial GQR `(XNext, S1)`, L-step `\eqref{eq:L_fd_imex}` solution `LNext` from
`VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ`, and velocity GQR `(VNext, SNext)`. -/
def IsImex1Stages {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (eta : Fin G.Nx → ℝ)
    (XCurr : Matrix (Fin G.Nx) (Fin r) ℝ) (SCurr : Matrix (Fin r) (Fin r) ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ)
    (phiNext : ZMod G.Nx → ℝ) (ENext : Fin G.Nx → ℝ)
    (K1 : Matrix (Fin G.Nx) (Fin r) ℝ) (S1 : Matrix (Fin r) (Fin r) ℝ)
    (LNext : Matrix (Fin G.Nv) (Fin r) ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (SNext : Matrix (Fin r) (Fin r) ℝ)
    (VNext : Matrix (Fin G.Nv) (Fin r) ℝ) : Prop :=
  let fCurr := lowRankAnsatz XCurr SCurr VCurr
  let rhoHat := predictedDensity1 G dt fCurr
  periodicPoissonMatrix G.Nx (gridStepX G) *ᵥ phiNext =
      (fun i ↦
        rhoHat ((finToZModEquiv G.Nx).symm i) - eta ((finToZModEquiv G.Nx).symm i)) ∧
    ENext = periodicCentralGrad (gridStepX G) phiNext ∘ finToZModEquiv G.Nx ∧
    IsKStepImex1 G dt eps ENext VCurr (XCurr * SCurr) K1 ∧
    IsXOrthonormal (gridStepX G) XNext ∧ S1.IsUpperTriangular ∧
    (∀ j : Fin r, 0 ≤ S1 j j) ∧ XNext * S1 = K1 ∧
    IsLStepImex1 G dt eps ENext XNext (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)
      LNext ∧
    IsVOrthonormal (gridStepV G) VNext ∧ SNextᵀ.IsUpperTriangular ∧
    (∀ j : Fin r, 0 ≤ SNext j j) ∧ VNext * SNextᵀ = LNext

theorem isImex1Stages_def {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (eta : Fin G.Nx → ℝ)
    (XCurr : Matrix (Fin G.Nx) (Fin r) ℝ) (SCurr : Matrix (Fin r) (Fin r) ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ)
    (phiNext : ZMod G.Nx → ℝ) (ENext : Fin G.Nx → ℝ)
    (K1 : Matrix (Fin G.Nx) (Fin r) ℝ) (S1 : Matrix (Fin r) (Fin r) ℝ)
    (LNext : Matrix (Fin G.Nv) (Fin r) ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (SNext : Matrix (Fin r) (Fin r) ℝ)
    (VNext : Matrix (Fin G.Nv) (Fin r) ℝ) :
    IsImex1Stages G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext XNext SNext VNext ↔
      let fCurr := lowRankAnsatz XCurr SCurr VCurr
      let rhoHat := predictedDensity1 G dt fCurr
      periodicPoissonMatrix G.Nx (gridStepX G) *ᵥ phiNext =
          (fun i ↦
            rhoHat ((finToZModEquiv G.Nx).symm i) - eta ((finToZModEquiv G.Nx).symm i)) ∧
        ENext = periodicCentralGrad (gridStepX G) phiNext ∘ finToZModEquiv G.Nx ∧
        IsKStepImex1 G dt eps ENext VCurr (XCurr * SCurr) K1 ∧
        IsXOrthonormal (gridStepX G) XNext ∧ S1.IsUpperTriangular ∧
        (∀ j : Fin r, 0 ≤ S1 j j) ∧ XNext * S1 = K1 ∧
        IsLStepImex1 G dt eps ENext XNext (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)
          LNext ∧
        IsVOrthonormal (gridStepV G) VNext ∧ SNextᵀ.IsUpperTriangular ∧
        (∀ j : Fin r, 0 ≤ SNext j j) ∧ VNext * SNextᵀ = LNext := by
  rw [IsImex1Stages]

/-- **First-order low-rank IMEX scheme** (Algorithm 1, `\ref{alg:first_order}`): existence of
intermediate stages `(K1, S1, LNext)` satisfying `IsImex1Stages`. -/
def IsImex1Step {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (eta : Fin G.Nx → ℝ)
    (XCurr : Matrix (Fin G.Nx) (Fin r) ℝ) (SCurr : Matrix (Fin r) (Fin r) ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ)
    (phiNext : ZMod G.Nx → ℝ) (ENext : Fin G.Nx → ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (SNext : Matrix (Fin r) (Fin r) ℝ)
    (VNext : Matrix (Fin G.Nv) (Fin r) ℝ) : Prop :=
  ∃ (K1 : Matrix (Fin G.Nx) (Fin r) ℝ) (S1 : Matrix (Fin r) (Fin r) ℝ)
    (LNext : Matrix (Fin G.Nv) (Fin r) ℝ),
    IsImex1Stages G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext XNext SNext VNext

theorem isImex1Step_def {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (eta : Fin G.Nx → ℝ)
    (XCurr : Matrix (Fin G.Nx) (Fin r) ℝ) (SCurr : Matrix (Fin r) (Fin r) ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ)
    (phiNext : ZMod G.Nx → ℝ) (ENext : Fin G.Nx → ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (SNext : Matrix (Fin r) (Fin r) ℝ)
    (VNext : Matrix (Fin G.Nv) (Fin r) ℝ) :
    IsImex1Step G dt eps eta XCurr SCurr VCurr phiNext ENext XNext SNext VNext ↔
      ∃ (K1 : Matrix (Fin G.Nx) (Fin r) ℝ) (S1 : Matrix (Fin r) (Fin r) ℝ)
        (LNext : Matrix (Fin G.Nv) (Fin r) ℝ),
        IsImex1Stages G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext
          XNext SNext VNext := by
  rw [IsImex1Step]

/-- **Projector equation for the explicit stages of Algorithm 1**: from `IsImex1Stages` with
`eps ≠ 0`, `fNext := lowRankAnsatz XNext SNext VNext` and the post-S-step state
`f2 = XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ` lie in
`ran(projX (gridStepX G) XNext)`, `(XNext, VNext)` are orthonormal, and
`projX (gridStepX G) XNext * fpOp G ENext fNext` equals
`eps • (dt⁻¹ • (fNext - f2) - projX (gridStepX G) XNext * upwindAdvection1D1V G f2)`. -/
theorem projX_mul_fpOp_of_isImex1Stages {r : ℕ} {G : PhaseGrid1D1V} {dt eps : ℝ}
    (heps : eps ≠ 0) {eta : Fin G.Nx → ℝ}
    {XCurr : Matrix (Fin G.Nx) (Fin r) ℝ} {SCurr : Matrix (Fin r) (Fin r) ℝ}
    {VCurr : Matrix (Fin G.Nv) (Fin r) ℝ}
    {phiNext : ZMod G.Nx → ℝ} {ENext : Fin G.Nx → ℝ}
    {K1 : Matrix (Fin G.Nx) (Fin r) ℝ} {S1 : Matrix (Fin r) (Fin r) ℝ}
    {LNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    {XNext : Matrix (Fin G.Nx) (Fin r) ℝ} {SNext : Matrix (Fin r) (Fin r) ℝ}
    {VNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    (hstep :
      IsImex1Stages G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext XNext SNext VNext) :
    let fNext := lowRankAnsatz XNext SNext VNext
    let f2 := XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ
    IsXOrthonormal (gridStepX G) XNext ∧ IsVOrthonormal (gridStepV G) VNext ∧
      projX (gridStepX G) XNext * fNext = fNext ∧
      projX (gridStepX G) XNext * f2 = f2 ∧
      projX (gridStepX G) XNext * fpOp G ENext fNext =
        eps • (dt⁻¹ • (fNext - f2) -
          projX (gridStepX G) XNext * upwindAdvection1D1V G f2) := by
  dsimp only
  obtain ⟨_, _, _, hX, _, _, _, hL, hV, _, _, hVS⟩ :=
    (isImex1Stages_def G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext
      XNext SNext VNext).mp hstep
  have hfNext : XNext * LNextᵀ = lowRankAnsatz XNext SNext VNext := by
    rw [← hVS, Matrix.transpose_mul, Matrix.transpose_transpose, lowRankAnsatz_def,
      Matrix.mul_assoc]
  obtain ⟨hproj, hfp⟩ := projX_mul_fpOp_of_isLStepImex1 heps hX hL
  rw [hfNext] at hproj hfp
  let L2 := VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ
  exact ⟨hX, hV, hproj, projX_mul_left_mul_transpose (gridStepX G) hX L2, hfp⟩

/-- **Projector equation for the final state of Algorithm 1**: from `IsImex1Step` with `eps ≠ 0`,
`fNext := lowRankAnsatz XNext SNext VNext` satisfies `projX (gridStepX G) XNext * fNext = fNext`,
and there exist intermediate stages `(K1, S1, LNext)` satisfying `IsImex1Stages` whose post-S-step
state `f2 = XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ` satisfies
`projX (gridStepX G) XNext * f2 = f2` and `projX (gridStepX G) XNext * fpOp G ENext fNext` equals
`eps • (dt⁻¹ • (fNext - f2) - projX (gridStepX G) XNext * upwindAdvection1D1V G f2)`. -/
theorem projX_mul_fpOp_of_isImex1Step {r : ℕ} {G : PhaseGrid1D1V} {dt eps : ℝ}
    (heps : eps ≠ 0) {eta : Fin G.Nx → ℝ}
    {XCurr : Matrix (Fin G.Nx) (Fin r) ℝ} {SCurr : Matrix (Fin r) (Fin r) ℝ}
    {VCurr : Matrix (Fin G.Nv) (Fin r) ℝ}
    {phiNext : ZMod G.Nx → ℝ} {ENext : Fin G.Nx → ℝ}
    {XNext : Matrix (Fin G.Nx) (Fin r) ℝ} {SNext : Matrix (Fin r) (Fin r) ℝ}
    {VNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    (hstep : IsImex1Step G dt eps eta XCurr SCurr VCurr phiNext ENext XNext SNext VNext) :
    let fNext := lowRankAnsatz XNext SNext VNext
    IsXOrthonormal (gridStepX G) XNext ∧ IsVOrthonormal (gridStepV G) VNext ∧
      projX (gridStepX G) XNext * fNext = fNext ∧
      ∃ (K1 : Matrix (Fin G.Nx) (Fin r) ℝ) (S1 : Matrix (Fin r) (Fin r) ℝ)
        (LNext : Matrix (Fin G.Nv) (Fin r) ℝ),
        IsImex1Stages G dt eps eta XCurr SCurr VCurr phiNext ENext K1 S1 LNext XNext SNext VNext ∧
          let f2 := XNext * (VCurr * (sStepForward1 G dt eps ENext XNext S1 VCurr)ᵀ)ᵀ
          projX (gridStepX G) XNext * f2 = f2 ∧
            projX (gridStepX G) XNext * fpOp G ENext fNext =
              eps • (dt⁻¹ • (fNext - f2) -
                projX (gridStepX G) XNext * upwindAdvection1D1V G f2) := by
  obtain ⟨K1, S1, LNext, hstages⟩ :=
    (isImex1Step_def G dt eps eta XCurr SCurr VCurr phiNext ENext XNext SNext VNext).mp hstep
  obtain ⟨hX, hV, hfNext, hf2, hfp⟩ := projX_mul_fpOp_of_isImex1Stages heps hstages
  exact ⟨hX, hV, hfNext, K1, S1, LNext, hstages, hf2, hfp⟩

end LowRankImex1

/-! ### 3. Second-Order Full-Tensor and Low-Rank IMEX Schemes (Algorithm 2) -/

section Imex2

/-- Second-order full-tensor IMEX scheme (`\eqref{eq:stage_coupled}` and `\eqref{eq:step_coupled}`):
midpoint backward-Euler stage followed by trapezoidal Fokker–Planck correction. -/
def IsFullTensorImex2 (G : PhaseGrid1D1V) (dt eps : ℝ)
    (ECurr : Fin G.Nx → ℝ) (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (EHalf : Fin G.Nx → ℝ) (fHalf : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (ENext : Fin G.Nx → ℝ) (fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) : Prop :=
  IsFullTensorImex1 G (dt / 2) eps fCurr EHalf fHalf ∧
    dt⁻¹ • (fNext - fCurr) =
      upwindAdvection1D1V G fHalf +
        (2 * eps)⁻¹ • (fpOp G ECurr fCurr + fpOp G ENext fNext)

theorem isFullTensorImex2_def (G : PhaseGrid1D1V) (dt eps : ℝ)
    (ECurr : Fin G.Nx → ℝ) (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (EHalf : Fin G.Nx → ℝ) (fHalf : Matrix (Fin G.Nx) (Fin G.Nv) ℝ)
    (ENext : Fin G.Nx → ℝ) (fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) :
    IsFullTensorImex2 G dt eps ECurr fCurr EHalf fHalf ENext fNext ↔
      IsFullTensorImex1 G (dt / 2) eps fCurr EHalf fHalf ∧
        dt⁻¹ • (fNext - fCurr) =
          upwindAdvection1D1V G fHalf +
            (2 * eps)⁻¹ • (fpOp G ECurr fCurr + fpOp G ENext fNext) := by
  rw [IsFullTensorImex2]

/-- **Density prediction and correction** (`\eqref{eq:dens_pred}` and `\eqref{eq:dens_corr}`) and
total mass conservation for the second-order full-tensor IMEX scheme. -/
theorem densityVec_of_isFullTensorImex2 {G : PhaseGrid1D1V} {dt eps : ℝ} (hdt : dt ≠ 0)
    {ECurr EHalf ENext : Fin G.Nx → ℝ}
    {fCurr fHalf fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ}
    (h : IsFullTensorImex2 G dt eps ECurr fCurr EHalf fHalf ENext fNext) :
    densityVec (gridStepV G) fHalf =
        densityVec (gridStepV G) fCurr +
          (dt / 2) • densityVec (gridStepV G) (upwindAdvection1D1V G fCurr) ∧
      densityVec (gridStepV G) fNext =
        densityVec (gridStepV G) fCurr +
          dt • densityVec (gridStepV G) (upwindAdvection1D1V G fHalf) ∧
      ∑ p : Fin G.Nx, densityVec (gridStepV G) fHalf p =
        ∑ p : Fin G.Nx, densityVec (gridStepV G) fCurr p ∧
      ∑ p : Fin G.Nx, densityVec (gridStepV G) fNext p =
        ∑ p : Fin G.Nx, densityVec (gridStepV G) fCurr p := by
  obtain ⟨hstage, hstep⟩ :=
    (isFullTensorImex2_def G dt eps ECurr fCurr EHalf fHalf ENext fNext).mp h
  have hdt2 : dt / 2 ≠ 0 := div_ne_zero hdt two_ne_zero
  have hrhoHalf := densityVec_of_isFullTensorImex1 hdt2 hstage
  have hsumHalf := sum_densityVec_of_isFullTensorImex1 hdt2 hstage
  have hdv := congrArg (densityVec (gridStepV G)) hstep
  rw [densityVec_smul, densityVec_sub, densityVec_add, densityVec_smul, densityVec_add,
    fpOp_def, densityVec_fpOpOfProfile, fpOp_def, densityVec_fpOpOfProfile, add_zero, smul_zero,
    add_zero] at hdv
  have hmul := congrArg (dt • ·) hdv
  rw [smul_smul, mul_inv_cancel₀ hdt, one_smul] at hmul
  have hrhoNext : densityVec (gridStepV G) fNext =
      densityVec (gridStepV G) fCurr +
        dt • densityVec (gridStepV G) (upwindAdvection1D1V G fHalf) :=
    eq_add_of_sub_eq' hmul
  have hsumNext : ∑ p : Fin G.Nx, densityVec (gridStepV G) fNext p =
      ∑ p : Fin G.Nx, densityVec (gridStepV G) fCurr p := by
    rw [hrhoNext]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_densityVec_upwindAdvection1D1V, mul_zero, add_zero]
  exact ⟨hrhoHalf, hrhoNext, hsumHalf, hsumNext⟩

/-- **Unconditional existence and uniqueness for the 2nd-order full-tensor IMEX step** given
fields `(ECurr, EHalf, ENext)`: for `0 < dt` and `0 < eps`, both stage `\eqref{eq:stage_coupled}`
and correction `\eqref{eq:step_coupled}` have a unique solution `(fHalf, fNext)`. -/
theorem existsUnique_fullTensorImex2_of_fields {G : PhaseGrid1D1V} {dt eps : ℝ}
    (hdt : 0 < dt) (heps : 0 < eps) (ECurr : Fin G.Nx → ℝ)
    (fCurr : Matrix (Fin G.Nx) (Fin G.Nv) ℝ) (EHalf ENext : Fin G.Nx → ℝ) :
    ∃! sol : Matrix (Fin G.Nx) (Fin G.Nv) ℝ × Matrix (Fin G.Nx) (Fin G.Nv) ℝ,
      IsFullTensorImex2 G dt eps ECurr fCurr EHalf sol.1 ENext sol.2 := by
  have hdt2 : 0 < dt / 2 := half_pos hdt
  obtain ⟨fHalf, hfHalf, huniqHalf⟩ := existsUnique_fullTensorImex1_of_field hdt2 heps fCurr EHalf
  have hc2 : 0 ≤ dt * (2 * eps)⁻¹ := mul_nonneg hdt.le (inv_nonneg.mpr (by linarith))
  let rhs2 : Matrix (Fin G.Nx) (Fin G.Nv) ℝ :=
    fCurr + dt • upwindAdvection1D1V G fHalf + (dt * (2 * eps)⁻¹) • fpOp G ECurr fCurr
  have hiff2 : ∀ fNext : Matrix (Fin G.Nx) (Fin G.Nv) ℝ,
      dt⁻¹ • (fNext - fCurr) =
          upwindAdvection1D1V G fHalf + (2 * eps)⁻¹ • (fpOp G ECurr fCurr + fpOp G ENext fNext) ↔
        implicitFpLin G ENext (dt * (2 * eps)⁻¹) fNext = rhs2 := fun fNext ↦ by
    constructor
    · intro h
      have hmul := congrArg (dt • ·) h
      rw [smul_smul, mul_inv_cancel₀ hdt.ne', one_smul, smul_add, smul_smul, smul_add] at hmul
      change fNext - (dt * (2 * eps)⁻¹) • fpOp G ENext fNext = rhs2
      rw [sub_eq_iff_eq_add']
      nth_rw 1 [sub_eq_iff_eq_add'.mp hmul]
      simp only [rhs2]
      abel
    · intro h
      change fNext - (dt * (2 * eps)⁻¹) • fpOp G ENext fNext = rhs2 at h
      have hf := eq_add_of_sub_eq' h
      have hsub : fNext - fCurr =
          dt • upwindAdvection1D1V G fHalf +
            (dt * (2 * eps)⁻¹) • (fpOp G ECurr fCurr + fpOp G ENext fNext) := by
        calc fNext - fCurr
            = ((dt * (2 * eps)⁻¹) • fpOp G ENext fNext + rhs2) - fCurr := by nth_rw 1 [hf]
          _ = dt • upwindAdvection1D1V G fHalf +
                (dt * (2 * eps)⁻¹) • (fpOp G ECurr fCurr + fpOp G ENext fNext) := by
              simp only [rhs2, smul_add]; abel
      have hmul := congrArg (dt⁻¹ • ·) hsub
      rw [smul_add, smul_smul, inv_mul_cancel₀ hdt.ne', one_smul, smul_smul, ← mul_assoc,
        inv_mul_cancel₀ hdt.ne', one_mul] at hmul
      exact hmul
  obtain ⟨fNext, hfNext, huniqNext⟩ := (implicitFpLin_bijective hc2).existsUnique rhs2
  refine ⟨(fHalf, fNext), ⟨hfHalf, (hiff2 fNext).mpr hfNext⟩, ?_⟩
  rintro ⟨fH, fN⟩ ⟨hH, hN⟩
  have hHeq : fH = fHalf := huniqHalf fH hH
  subst hHeq
  have hNeq : fN = fNext := huniqNext fN ((hiff2 fN).mp hN)
  simp only [hNeq]

/-- Second-order low-rank IMEX K-step over step `h` (`\ref{alg:second_order}`, eqs. (4.13)–(4.14)
and (4.21)–(4.22), used with `h = dt / 2`). -/
def IsKStepImex2 {r : ℕ} (G : PhaseGrid1D1V) (h eps : ℝ)
    (ECurr EHalf ENext : Fin G.Nx → ℝ) (V : Matrix (Fin G.Nv) (Fin r) ℝ)
    (KCurr KStar KNext : Matrix (Fin G.Nx) (Fin r) ℝ) : Prop :=
  (∀ (p : Fin G.Nx) (j : Fin r),
    (h / 2)⁻¹ * (KStar p j - KCurr p j) =
      velInnerMatrix (gridStepV G) (upwindAdvection1D1V G (KCurr * Vᵀ)) (fun q ↦ V q j) p +
        eps⁻¹ * velInnerMatrix (gridStepV G) (fpOp G EHalf (KStar * Vᵀ)) (fun q ↦ V q j) p) ∧
  (∀ (p : Fin G.Nx) (j : Fin r),
    h⁻¹ * (KNext p j - KCurr p j) =
      velInnerMatrix (gridStepV G) (upwindAdvection1D1V G (KStar * Vᵀ)) (fun q ↦ V q j) p +
        (2 * eps)⁻¹ *
          velInnerMatrix (gridStepV G) (fpOp G ECurr (KCurr * Vᵀ) + fpOp G ENext (KNext * Vᵀ))
            (fun q ↦ V q j) p)

theorem isKStepImex2_def {r : ℕ} (G : PhaseGrid1D1V) (h eps : ℝ)
    (ECurr EHalf ENext : Fin G.Nx → ℝ) (V : Matrix (Fin G.Nv) (Fin r) ℝ)
    (KCurr KStar KNext : Matrix (Fin G.Nx) (Fin r) ℝ) :
    IsKStepImex2 G h eps ECurr EHalf ENext V KCurr KStar KNext ↔
      (∀ (p : Fin G.Nx) (j : Fin r),
        (h / 2)⁻¹ * (KStar p j - KCurr p j) =
          velInnerMatrix (gridStepV G) (upwindAdvection1D1V G (KCurr * Vᵀ)) (fun q ↦ V q j) p +
            eps⁻¹ * velInnerMatrix (gridStepV G) (fpOp G EHalf (KStar * Vᵀ)) (fun q ↦ V q j) p) ∧
      (∀ (p : Fin G.Nx) (j : Fin r),
        h⁻¹ * (KNext p j - KCurr p j) =
          velInnerMatrix (gridStepV G) (upwindAdvection1D1V G (KStar * Vᵀ)) (fun q ↦ V q j) p +
            (2 * eps)⁻¹ *
              velInnerMatrix (gridStepV G) (fpOp G ECurr (KCurr * Vᵀ) + fpOp G ENext (KNext * Vᵀ))
                (fun q ↦ V q j) p) := by
  rw [IsKStepImex2]

/-- Implicit first stage of the second-order low-rank IMEX S-step over step `h`
(eqs. (4.15) and (4.19)). -/
def sStepImex2Stage {r : ℕ} (G : PhaseGrid1D1V) (h eps : ℝ)
    (EHalf : Fin G.Nx → ℝ) (X : Matrix (Fin G.Nx) (Fin r) ℝ)
    (V : Matrix (Fin G.Nv) (Fin r) ℝ) (SCurr SStar : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  ∀ i j : Fin r,
    (h / 2)⁻¹ * (SStar i j - SCurr i j) =
      -(innerXV (gridStepX G) (gridStepV G)
          (upwindAdvection1D1V G (lowRankAnsatz X SCurr V))
          (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j)) +
        eps⁻¹ *
          innerXV (gridStepX G) (gridStepV G)
            (fpOp G EHalf (lowRankAnsatz X SStar V))
            (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j)))

theorem sStepImex2Stage_def {r : ℕ} (G : PhaseGrid1D1V) (h eps : ℝ)
    (EHalf : Fin G.Nx → ℝ) (X : Matrix (Fin G.Nx) (Fin r) ℝ)
    (V : Matrix (Fin G.Nv) (Fin r) ℝ) (SCurr SStar : Matrix (Fin r) (Fin r) ℝ) :
    sStepImex2Stage G h eps EHalf X V SCurr SStar ↔
      ∀ i j : Fin r,
        (h / 2)⁻¹ * (SStar i j - SCurr i j) =
          -(innerXV (gridStepX G) (gridStepV G)
              (upwindAdvection1D1V G (lowRankAnsatz X SCurr V))
              (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j)) +
            eps⁻¹ *
              innerXV (gridStepX G) (gridStepV G)
                (fpOp G EHalf (lowRankAnsatz X SStar V))
                (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j))) := by
  rw [sStepImex2Stage]

/-- Second-order low-rank IMEX S-step over step `h` (`\ref{alg:second_order}`, eqs. (4.15)–(4.16)
and (4.19)–(4.20), used with `h = dt / 2`). -/
def IsSStepImex2 {r : ℕ} (G : PhaseGrid1D1V) (h eps : ℝ)
    (ECurr EHalf ENext : Fin G.Nx → ℝ) (X : Matrix (Fin G.Nx) (Fin r) ℝ)
    (V : Matrix (Fin G.Nv) (Fin r) ℝ)
    (SCurr SStar SNext : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  sStepImex2Stage G h eps EHalf X V SCurr SStar ∧
    ∀ i j : Fin r,
      h⁻¹ * (SNext i j - SCurr i j) =
        -(innerXV (gridStepX G) (gridStepV G)
            (upwindAdvection1D1V G (lowRankAnsatz X SStar V))
            (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j)) +
          (2 * eps)⁻¹ *
            innerXV (gridStepX G) (gridStepV G)
              (fpOp G ECurr (lowRankAnsatz X SCurr V) + fpOp G ENext (lowRankAnsatz X SNext V))
              (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j)))

theorem isSStepImex2_def {r : ℕ} (G : PhaseGrid1D1V) (h eps : ℝ)
    (ECurr EHalf ENext : Fin G.Nx → ℝ) (X : Matrix (Fin G.Nx) (Fin r) ℝ)
    (V : Matrix (Fin G.Nv) (Fin r) ℝ)
    (SCurr SStar SNext : Matrix (Fin r) (Fin r) ℝ) :
    IsSStepImex2 G h eps ECurr EHalf ENext X V SCurr SStar SNext ↔
      sStepImex2Stage G h eps EHalf X V SCurr SStar ∧
        ∀ i j : Fin r,
          h⁻¹ * (SNext i j - SCurr i j) =
            -(innerXV (gridStepX G) (gridStepV G)
                (upwindAdvection1D1V G (lowRankAnsatz X SStar V))
                (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j)) +
              (2 * eps)⁻¹ *
                innerXV (gridStepX G) (gridStepV G)
                  (fpOp G ECurr (lowRankAnsatz X SCurr V) + fpOp G ENext (lowRankAnsatz X SNext V))
                  (Matrix.vecMulVec (fun p ↦ X p i) (fun q ↦ V q j))) := by
  rw [IsSStepImex2]

/-- Second-order low-rank IMEX L-step over step `dt` (`\ref{alg:second_order}`,
eqs. (4.17)–(4.18)). -/
def IsLStepImex2 {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ)
    (ECurr EHalf ENext : Fin G.Nx → ℝ) (X : Matrix (Fin G.Nx) (Fin r) ℝ)
    (LCurr LStar LNext : Matrix (Fin G.Nv) (Fin r) ℝ) : Prop :=
  (∀ (i : Fin r) (q : Fin G.Nv),
    (dt / 2)⁻¹ * (LStar q i - LCurr q i) =
      spaceInnerMatrix (gridStepX G) (upwindAdvection1D1V G (X * LCurrᵀ)) (fun p ↦ X p i) q +
        eps⁻¹ * spaceInnerMatrix (gridStepX G) (fpOp G EHalf (X * LStarᵀ)) (fun p ↦ X p i) q) ∧
  (∀ (i : Fin r) (q : Fin G.Nv),
    dt⁻¹ * (LNext q i - LCurr q i) =
      spaceInnerMatrix (gridStepX G) (upwindAdvection1D1V G (X * LStarᵀ)) (fun p ↦ X p i) q +
        (2 * eps)⁻¹ *
          spaceInnerMatrix (gridStepX G)
            (fpOp G ECurr (X * LCurrᵀ) + fpOp G ENext (X * LNextᵀ)) (fun p ↦ X p i) q)

theorem isLStepImex2_def {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ)
    (ECurr EHalf ENext : Fin G.Nx → ℝ) (X : Matrix (Fin G.Nx) (Fin r) ℝ)
    (LCurr LStar LNext : Matrix (Fin G.Nv) (Fin r) ℝ) :
    IsLStepImex2 G dt eps ECurr EHalf ENext X LCurr LStar LNext ↔
      (∀ (i : Fin r) (q : Fin G.Nv),
        (dt / 2)⁻¹ * (LStar q i - LCurr q i) =
          spaceInnerMatrix (gridStepX G) (upwindAdvection1D1V G (X * LCurrᵀ)) (fun p ↦ X p i) q +
            eps⁻¹ * spaceInnerMatrix (gridStepX G) (fpOp G EHalf (X * LStarᵀ)) (fun p ↦ X p i) q) ∧
      (∀ (i : Fin r) (q : Fin G.Nv),
        dt⁻¹ * (LNext q i - LCurr q i) =
          spaceInnerMatrix (gridStepX G) (upwindAdvection1D1V G (X * LStarᵀ)) (fun p ↦ X p i) q +
            (2 * eps)⁻¹ *
              spaceInnerMatrix (gridStepX G)
                (fpOp G ECurr (X * LCurrᵀ) + fpOp G ENext (X * LNextᵀ)) (fun p ↦ X p i) q) := by
  rw [IsLStepImex2]

/-- **Second-order low-rank IMEX scheme** (Algorithm 2, `\ref{alg:second_order}`): obtains
`f^{n+1/2}` via `IsImex1Step` at step `dt / 2`, solves the corrected Poisson equation for
`(phiNext, ENext)`, and applies symmetric Strang splitting
`𝒦(dt/2) ∘ 𝒮(dt/2) ∘ ℒ(dt) ∘ 𝒮(dt/2) ∘ 𝒦(dt/2)`. -/
def IsImex2Step {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (eta ECurr : Fin G.Nx → ℝ)
    (XCurr : Matrix (Fin G.Nx) (Fin r) ℝ) (SCurr : Matrix (Fin r) (Fin r) ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ)
    (phiHalf : ZMod G.Nx → ℝ) (EHalf : Fin G.Nx → ℝ)
    (XHalf : Matrix (Fin G.Nx) (Fin r) ℝ) (SHalf : Matrix (Fin r) (Fin r) ℝ)
    (VHalf : Matrix (Fin G.Nv) (Fin r) ℝ)
    (phiNext : ZMod G.Nx → ℝ) (ENext : Fin G.Nx → ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (SNext : Matrix (Fin r) (Fin r) ℝ)
    (VNext : Matrix (Fin G.Nv) (Fin r) ℝ) : Prop :=
  let fCurr := lowRankAnsatz XCurr SCurr VCurr
  let fHalf := lowRankAnsatz XHalf SHalf VHalf
  let rhoHatNext :=
    densityVec (gridStepV G) fCurr + dt • densityVec (gridStepV G) (upwindAdvection1D1V G fHalf)
  IsImex1Step G (dt / 2) eps eta XCurr SCurr VCurr phiHalf EHalf XHalf SHalf VHalf ∧
    periodicPoissonMatrix G.Nx (gridStepX G) *ᵥ phiNext =
      (fun i ↦ rhoHatNext ((finToZModEquiv G.Nx).symm i) - eta ((finToZModEquiv G.Nx).symm i)) ∧
    ENext = periodicCentralGrad (gridStepX G) phiNext ∘ finToZModEquiv G.Nx ∧
    ∃ (K1Star K1 : Matrix (Fin G.Nx) (Fin r) ℝ) (X1 : Matrix (Fin G.Nx) (Fin r) ℝ)
      (S1 S1Star S2 S3 S3Star S4 : Matrix (Fin r) (Fin r) ℝ)
      (L2Star L3 : Matrix (Fin G.Nv) (Fin r) ℝ)
      (K4Star KNext : Matrix (Fin G.Nx) (Fin r) ℝ),
      IsKStepImex2 G (dt / 2) eps ECurr EHalf ENext VCurr (XCurr * SCurr) K1Star K1 ∧
        IsXOrthonormal (gridStepX G) X1 ∧ S1.IsUpperTriangular ∧ (∀ j : Fin r, 0 ≤ S1 j j) ∧
        X1 * S1 = K1 ∧
        IsSStepImex2 G (dt / 2) eps ECurr EHalf ENext X1 VCurr S1 S1Star S2 ∧
        IsLStepImex2 G dt eps ECurr EHalf ENext X1 (VCurr * S2ᵀ) L2Star L3 ∧
        IsVOrthonormal (gridStepV G) VNext ∧ S3ᵀ.IsUpperTriangular ∧ (∀ j : Fin r, 0 ≤ S3 j j) ∧
        VNext * S3ᵀ = L3 ∧
        IsSStepImex2 G (dt / 2) eps ECurr EHalf ENext X1 VNext S3 S3Star S4 ∧
        IsKStepImex2 G (dt / 2) eps ECurr EHalf ENext VNext (X1 * S4) K4Star KNext ∧
        IsXOrthonormal (gridStepX G) XNext ∧ SNext.IsUpperTriangular ∧
        (∀ j : Fin r, 0 ≤ SNext j j) ∧ XNext * SNext = KNext

theorem isImex2Step_def {r : ℕ} (G : PhaseGrid1D1V) (dt eps : ℝ) (eta ECurr : Fin G.Nx → ℝ)
    (XCurr : Matrix (Fin G.Nx) (Fin r) ℝ) (SCurr : Matrix (Fin r) (Fin r) ℝ)
    (VCurr : Matrix (Fin G.Nv) (Fin r) ℝ)
    (phiHalf : ZMod G.Nx → ℝ) (EHalf : Fin G.Nx → ℝ)
    (XHalf : Matrix (Fin G.Nx) (Fin r) ℝ) (SHalf : Matrix (Fin r) (Fin r) ℝ)
    (VHalf : Matrix (Fin G.Nv) (Fin r) ℝ)
    (phiNext : ZMod G.Nx → ℝ) (ENext : Fin G.Nx → ℝ)
    (XNext : Matrix (Fin G.Nx) (Fin r) ℝ) (SNext : Matrix (Fin r) (Fin r) ℝ)
    (VNext : Matrix (Fin G.Nv) (Fin r) ℝ) :
    IsImex2Step G dt eps eta ECurr XCurr SCurr VCurr phiHalf EHalf XHalf SHalf VHalf
        phiNext ENext XNext SNext VNext ↔
      let fCurr := lowRankAnsatz XCurr SCurr VCurr
      let fHalf := lowRankAnsatz XHalf SHalf VHalf
      let rhoHatNext :=
        densityVec (gridStepV G) fCurr + dt • densityVec (gridStepV G) (upwindAdvection1D1V G fHalf)
      IsImex1Step G (dt / 2) eps eta XCurr SCurr VCurr phiHalf EHalf XHalf SHalf VHalf ∧
        periodicPoissonMatrix G.Nx (gridStepX G) *ᵥ phiNext =
          (fun i ↦
            rhoHatNext ((finToZModEquiv G.Nx).symm i) - eta ((finToZModEquiv G.Nx).symm i)) ∧
        ENext = periodicCentralGrad (gridStepX G) phiNext ∘ finToZModEquiv G.Nx ∧
        ∃ (K1Star K1 : Matrix (Fin G.Nx) (Fin r) ℝ) (X1 : Matrix (Fin G.Nx) (Fin r) ℝ)
          (S1 S1Star S2 S3 S3Star S4 : Matrix (Fin r) (Fin r) ℝ)
          (L2Star L3 : Matrix (Fin G.Nv) (Fin r) ℝ)
          (K4Star KNext : Matrix (Fin G.Nx) (Fin r) ℝ),
          IsKStepImex2 G (dt / 2) eps ECurr EHalf ENext VCurr (XCurr * SCurr) K1Star K1 ∧
            IsXOrthonormal (gridStepX G) X1 ∧ S1.IsUpperTriangular ∧
            (∀ j : Fin r, 0 ≤ S1 j j) ∧ X1 * S1 = K1 ∧
            IsSStepImex2 G (dt / 2) eps ECurr EHalf ENext X1 VCurr S1 S1Star S2 ∧
            IsLStepImex2 G dt eps ECurr EHalf ENext X1 (VCurr * S2ᵀ) L2Star L3 ∧
            IsVOrthonormal (gridStepV G) VNext ∧ S3ᵀ.IsUpperTriangular ∧
            (∀ j : Fin r, 0 ≤ S3 j j) ∧ VNext * S3ᵀ = L3 ∧
            IsSStepImex2 G (dt / 2) eps ECurr EHalf ENext X1 VNext S3 S3Star S4 ∧
            IsKStepImex2 G (dt / 2) eps ECurr EHalf ENext VNext (X1 * S4) K4Star KNext ∧
            IsXOrthonormal (gridStepX G) XNext ∧ SNext.IsUpperTriangular ∧
            (∀ j : Fin r, 0 ≤ SNext j j) ∧ XNext * SNext = KNext := by
  rw [IsImex2Step]

/-- **Half-step extraction and final spatial basis orthonormality for `IsImex2Step`**:
any `IsImex2Step` step includes a valid `dt / 2` `IsImex1Step` predictor `(XHalf, SHalf, VHalf)`
and produces orthonormal final spatial and velocity bases `(XNext, VNext)`. -/
theorem isImex2Step_half_step {r : ℕ} {G : PhaseGrid1D1V} {dt eps : ℝ} {eta ECurr : Fin G.Nx → ℝ}
    {XCurr : Matrix (Fin G.Nx) (Fin r) ℝ} {SCurr : Matrix (Fin r) (Fin r) ℝ}
    {VCurr : Matrix (Fin G.Nv) (Fin r) ℝ}
    {phiHalf : ZMod G.Nx → ℝ} {EHalf : Fin G.Nx → ℝ}
    {XHalf : Matrix (Fin G.Nx) (Fin r) ℝ} {SHalf : Matrix (Fin r) (Fin r) ℝ}
    {VHalf : Matrix (Fin G.Nv) (Fin r) ℝ}
    {phiNext : ZMod G.Nx → ℝ} {ENext : Fin G.Nx → ℝ}
    {XNext : Matrix (Fin G.Nx) (Fin r) ℝ} {SNext : Matrix (Fin r) (Fin r) ℝ}
    {VNext : Matrix (Fin G.Nv) (Fin r) ℝ}
    (hstep : IsImex2Step G dt eps eta ECurr XCurr SCurr VCurr phiHalf EHalf XHalf SHalf VHalf
      phiNext ENext XNext SNext VNext) :
    IsImex1Step G (dt / 2) eps eta XCurr SCurr VCurr phiHalf EHalf XHalf SHalf VHalf ∧
      IsXOrthonormal (gridStepX G) XNext ∧ IsVOrthonormal (gridStepV G) VNext := by
  obtain ⟨hhalf, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, hV, _, _, _, _, _, hX, _⟩ :=
    (isImex2Step_def G dt eps eta ECurr XCurr SCurr VCurr phiHalf EHalf XHalf SHalf VHalf
      phiNext ENext XNext SNext VNext).mp hstep
  exact ⟨hhalf, hX, hV⟩

end Imex2

/-! ### 4. Non-Vacuity Witness on `smallTestGrid` -/

section NonVacuity

private lemma smallTestGrid_dx : gridStepX smallTestGrid = (1 / 4 : ℝ) := by
  have hxMin : smallTestGrid.xMin = 0 := rfl
  have hxMax : smallTestGrid.xMax = 1 := rfl
  have hNx : smallTestGrid.Nx = 4 := rfl
  rw [gridStepX_def, hxMin, hxMax, hNx]
  norm_num

private lemma smallTestGrid_dv : gridStepV smallTestGrid = (3 : ℝ) := by
  have hvMin : smallTestGrid.vMin = -6 := rfl
  have hvMax : smallTestGrid.vMax = 6 := rfl
  have hNv : smallTestGrid.Nv = 4 := rfl
  rw [gridStepV_def, hvMin, hvMax, hNv]
  norm_num

/-- **Concrete `4 × 4` rank-2 non-vacuity witness on `smallTestGrid`**: constructs explicit
orthonormal rank-2 spatial and velocity factors `(X₀, S₀, V₀)` (with `f₀ = X₀ S₀ V₀ᵀ` non-constant
and rank 2) and a non-constant background charge `eta` satisfying exact discrete global neutrality,
and proves inhabitation of `exists_fullTensorImex1_with_poisson` and
`existsUnique_fullTensorImex2_of_fields`. -/
theorem imex_witness_smallTestGrid :
    let X₀ : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun p i ↦ if i = 0 then 1 else (![1, 1, -1, -1] : Fin 4 → ℝ) p
    let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let V₀ : Matrix (Fin 4) (Fin 2) ℝ :=
      Matrix.of fun q j ↦
        if j = 0 then (![1 / 3, 1 / 3, 1 / 3, 0] : Fin 4 → ℝ) q
        else (![1 / 3, -1 / 3, 0, 1 / 3] : Fin 4 → ℝ) q
    let f₀ : Matrix (Fin smallTestGrid.Nx) (Fin smallTestGrid.Nv) ℝ := lowRankAnsatz X₀ S₀ V₀
    let eta : Fin smallTestGrid.Nx → ℝ := (![11, 7, 9, 9] : Fin 4 → ℝ)
    let ECurr : Fin smallTestGrid.Nx → ℝ := (![0, 1, 0, -1] : Fin 4 → ℝ)
    let EHalf : Fin smallTestGrid.Nx → ℝ := (![1 / 2, 0, -1 / 2, 0] : Fin 4 → ℝ)
    let ENext : Fin smallTestGrid.Nx → ℝ := (![-1, 0, 1, 0] : Fin 4 → ℝ)
    IsXOrthonormal (gridStepX smallTestGrid) X₀ ∧
      IsVOrthonormal (gridStepV smallTestGrid) V₀ ∧
      f₀ 0 0 ≠ f₀ 2 0 ∧
      f₀ 0 0 ≠ f₀ 0 2 ∧
      f₀ 0 0 * f₀ 2 1 - f₀ 0 1 * f₀ 2 0 ≠ 0 ∧
      eta 0 ≠ eta 1 ∧
      ∑ p : Fin smallTestGrid.Nx, (densityVec (gridStepV smallTestGrid) f₀ p - eta p) = 0 ∧
      (∃ phi1 E1 f1,
        periodicPoissonMatrix smallTestGrid.Nx (gridStepX smallTestGrid) *ᵥ phi1 =
            (fun i ↦
              (densityVec (gridStepV smallTestGrid) f₀ ((finToZModEquiv smallTestGrid.Nx).symm i) +
                (1 / 10 : ℝ) *
                  densityVec (gridStepV smallTestGrid) (upwindAdvection1D1V smallTestGrid f₀)
                    ((finToZModEquiv smallTestGrid.Nx).symm i)) -
                eta ((finToZModEquiv smallTestGrid.Nx).symm i)) ∧
          E1 = periodicCentralGrad (gridStepX smallTestGrid) phi1 ∘
            finToZModEquiv smallTestGrid.Nx ∧
          IsFullTensorImex1 smallTestGrid (1 / 10) (1 / 100) f₀ E1 f1) ∧
      (∃! sol : Matrix (Fin smallTestGrid.Nx) (Fin smallTestGrid.Nv) ℝ ×
          Matrix (Fin smallTestGrid.Nx) (Fin smallTestGrid.Nv) ℝ,
        IsFullTensorImex2 smallTestGrid (1 / 10) (1 / 100) ECurr f₀ EHalf sol.1 ENext sol.2) := by
  dsimp only
  let X₀ : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun p i ↦ if i = 0 then 1 else (![1, 1, -1, -1] : Fin 4 → ℝ) p
  let S₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
  let V₀ : Matrix (Fin 4) (Fin 2) ℝ :=
    Matrix.of fun q j ↦
      if j = 0 then (![1 / 3, 1 / 3, 1 / 3, 0] : Fin 4 → ℝ) q
      else (![1 / 3, -1 / 3, 0, 1 / 3] : Fin 4 → ℝ) q
  let f₀ : Matrix (Fin smallTestGrid.Nx) (Fin smallTestGrid.Nv) ℝ := lowRankAnsatz X₀ S₀ V₀
  let eta : Fin smallTestGrid.Nx → ℝ := (![11, 7, 9, 9] : Fin 4 → ℝ)
  let ECurr : Fin smallTestGrid.Nx → ℝ := (![0, 1, 0, -1] : Fin 4 → ℝ)
  let EHalf : Fin smallTestGrid.Nx → ℝ := (![1 / 2, 0, -1 / 2, 0] : Fin 4 → ℝ)
  let ENext : Fin smallTestGrid.Nx → ℝ := (![-1, 0, 1, 0] : Fin 4 → ℝ)
  have hX : IsXOrthonormal (gridStepX smallTestGrid) X₀ := by
    rw [isXOrthonormal_iff_innerX]
    intro i i'
    rw [innerX_apply, smallTestGrid_dx, Fin.sum_univ_four]
    fin_cases i <;> fin_cases i' <;> simp [X₀] <;> norm_num
  have hV : IsVOrthonormal (gridStepV smallTestGrid) V₀ := by
    rw [isVOrthonormal_iff_innerV]
    intro j j'
    rw [innerV_apply, smallTestGrid_dv, Fin.sum_univ_four]
    fin_cases j <;> fin_cases j' <;> simp [V₀] <;> norm_num
  have hf_ncx : f₀ 0 0 ≠ f₀ 2 0 := by
    change lowRankAnsatz X₀ S₀ V₀ (0 : Fin 4) (0 : Fin 4) ≠
      lowRankAnsatz X₀ S₀ V₀ (2 : Fin 4) (0 : Fin 4)
    simp only [lowRankAnsatz_apply, X₀, S₀, V₀, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hf_ncv : f₀ 0 0 ≠ f₀ 0 2 := by
    change lowRankAnsatz X₀ S₀ V₀ (0 : Fin 4) (0 : Fin 4) ≠
      lowRankAnsatz X₀ S₀ V₀ (0 : Fin 4) (2 : Fin 4)
    simp only [lowRankAnsatz_apply, X₀, S₀, V₀, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue]
    norm_num
  have hf_rank2 : f₀ 0 0 * f₀ 2 1 - f₀ 0 1 * f₀ 2 0 ≠ 0 := by
    change lowRankAnsatz X₀ S₀ V₀ (0 : Fin 4) (0 : Fin 4) *
        lowRankAnsatz X₀ S₀ V₀ (2 : Fin 4) (1 : Fin 4) -
      lowRankAnsatz X₀ S₀ V₀ (0 : Fin 4) (1 : Fin 4) *
        lowRankAnsatz X₀ S₀ V₀ (2 : Fin 4) (0 : Fin 4) ≠ 0
    simp only [lowRankAnsatz_apply, X₀, S₀, V₀, Matrix.of_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, Fin.isValue]
    norm_num
  have heta_nc : eta 0 ≠ eta 1 := by
    change (![11, 7, 9, 9] : Fin 4 → ℝ) 0 ≠ (![11, 7, 9, 9] : Fin 4 → ℝ) 1
    norm_num
  have hneutral :
      ∑ p : Fin smallTestGrid.Nx, (densityVec (gridStepV smallTestGrid) f₀ p - eta p) = 0 := by
    rw [show (∑ p : Fin smallTestGrid.Nx, (densityVec (gridStepV smallTestGrid) f₀ p - eta p)) =
        ∑ p : Fin 4,
          (densityVec 3 (lowRankAnsatz X₀ S₀ V₀) p - (![11, 7, 9, 9] : Fin 4 → ℝ) p) by
      rw [smallTestGrid_dv]; rfl]
    simp only [densityVec_apply, lowRankAnsatz_apply, Fin.sum_univ_four, Fin.sum_univ_two,
      Fin.isValue, X₀, S₀, V₀, Matrix.of_apply, Matrix.diagonal_apply]
    norm_num
  have h1 := exists_fullTensorImex1_with_poisson (G := smallTestGrid) (dt := 1 / 10)
    (eps := 1 / 100) (by norm_num) (by norm_num) f₀ eta hneutral
  have h2 := existsUnique_fullTensorImex2_of_fields (G := smallTestGrid) (dt := 1 / 10)
    (eps := 1 / 100) (by norm_num) (by norm_num) ECurr f₀ EHalf ENext
  exact ⟨hX, hV, hf_ncx, hf_ncv, hf_rank2, heta_nc, hneutral, h1, h2⟩

end NonVacuity

end Papers.arxiv_2601_11900
