module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiheng Zhang, Jingwei Hu, "A Reduced-Order
   Model for the High-Field Vlasov-Poisson-Fokker-Planck System Based on a Micro-Macro
   Decomposition", arXiv:2610.25569v1, https://arxiv.org/abs/2610.25569. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25569.DiscreteFieldMaps

/-!
# Online Micro-ROM Algorithm, Mass Conservation, and High-Field Limit

Formalization of the $r \times r$ implicit linear-system formulation
(, line 444) and Section 4.6 (, Algorithm 1
, Proposition 1 ,
, and ,
lines 519–586) of Shiheng Zhang and Jingwei Hu, *A Reduced-Order Model for the High-Field
Vlasov--Poisson--Fokker--Planck System Based on a Micro--Macro Decomposition*
(`main_final.tex`, `arXiv:2610.25569v1`).
Invertibility on `dipoleMode` and concrete `paperTestGrid` non-vacuity witnesses live in
`Papers.arxiv_2610_25569.MicroRomWitnesses`.

## Main declarations (`namespace Papers.arxiv_2610_25569`)

- **Reduced $r \times r$ linear system and Chebyshev surrogates**: `microRomImplicitMat`,
  `microRomImplicitMat_def`, `microRomImplicitMat_apply`, `microRomImplicitMat_eq_affine`,
  `microRomRhs`, `microRomRhs_def`, `microRomRhs_apply`, `microRomChebyshevRhs`,
  `microRomChebyshevRhs_def`, `microRomChebyshevRhs_apply`,
  `isDiscreteMicroRomMicroEq_iff_linear_system`.
- **Exact-field-map and Chebyshev online Micro-ROM steps**:
  `IsMicroRomOnlineExactStep`, `isMicroRomOnlineExactStep_def`,
  `isMicroRomOnlineExactStep_iff`, `isMicroRomOnlineExactStep_iff_isDiscreteMicroRomStep`,
  `isMicroRomOnlineExactStep_iff_linear_system`, `IsMicroRomChebyshevMicroEq`,
  `isMicroRomChebyshevMicroEq_def`, `isMicroRomChebyshevMicroEq_iff`,
  `isMicroRomChebyshevMicroEq_iff_linear_system`, `IsMicroRomChebyshevMacroEq`,
  `isMicroRomChebyshevMacroEq_def`, `isMicroRomChebyshevMacroEq_iff`,
  `IsMicroRomChebyshevStep`, `isMicroRomChebyshevStep_def`, `isMicroRomChebyshevStep_iff`,
  `IsMicroRomChebyshevTrajectory`, `isMicroRomChebyshevTrajectory_def`,
  `isMicroRomChebyshevTrajectory_iff`, `isMicroRomChebyshevTrajectory_field_eq`.
- **Discrete mass conservation**:
  `microRomMacroEq_mass_conservation`, `microRomTrajectory_mass_conservation`,
  `microRomChebyshevMacroEq_mass_conservation`, `microRomChebyshevTrajectory_mass_conservation`.
- **High-field asymptotic limit**:
  `kfvsForwardEulerUpdate`, `kfvsForwardEulerUpdate_def`, `kfvsForwardEulerUpdate_apply`,
  `kfvsForwardEulerUpdate_eq_kfvsFlux`, `tendsto_isDiscreteMicroRomMacroEq_highFieldLimit`,
  `tendsto_isMicroRomChebyshevMacroEq_highFieldLimit`,
  `abs_chebyshevHighFieldLimit_sub_kfvsForwardEulerUpdate_le`.
- **Chebyshev surrogate step perturbation bound**: `abs_microRomChebyshevRhs_sub_le`.

## Source correspondence

Coverage of `main_final.tex`:
- Section 4.5 (, line 444): $r \times r$ linear system
  $I_r - \frac{\Delta t}{\varepsilon} L_r^n$ and its affine assembly via
  `microRomImplicitMat`, `microRomImplicitMat_eq_affine`, `microRomRhs`, and
  `isDiscreteMicroRomMicroEq_iff_linear_system`.
- Section 4.6 (, lines 519–586):
  - Algorithm 1 (, lines 522–543): exact-field-map online step
    `IsMicroRomOnlineExactStep` (with `isMicroRomOnlineExactStep_iff_isDiscreteMicroRomStep`)
    and Chebyshev-surrogate online Micro-ROM `IsMicroRomChebyshevMicroEq`,
    `IsMicroRomChebyshevMacroEq`, `IsMicroRomChebyshevStep`, and `IsMicroRomChebyshevTrajectory`,
    plus surrogate RHS perturbation bound `abs_microRomChebyshevRhs_sub_le`.
  - Proposition 1 (,
    , lines 554–573):
    `microRomMacroEq_mass_conservation`, `microRomTrajectory_mass_conservation`,
    `microRomChebyshevMacroEq_mass_conservation`, and
    `microRomChebyshevTrajectory_mass_conservation`.
  - High-field asymptotic limit (, lines 575–585):
    `kfvsForwardEulerUpdate`, `kfvsForwardEulerUpdate_eq_kfvsFlux`,
    `tendsto_isDiscreteMicroRomMacroEq_highFieldLimit`,
    `tendsto_isMicroRomChebyshevMacroEq_highFieldLimit`, and
    `abs_chebyshevHighFieldLimit_sub_kfvsForwardEulerUpdate_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_25569

open Filter
open scoped BigOperators Matrix Topology

section Helpers

private lemma microEq_iff_linear_system_aux {r : ℕ} (L : Matrix (Fin r) (Fin r) ℝ)
    {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ) (c j1 j2 j3 aCurr aNext : Fin r → ℝ) :
    (∀ i : Fin r, (aNext i - aCurr i) / dt + c i + ε⁻¹ * (j1 i - j2 i) - j3 i =
        ε⁻¹ * (L *ᵥ aNext) i) ↔
      (1 - (dt / ε) • L) *ᵥ aNext =
        fun i : Fin r ↦ aCurr i - dt * c i - (dt / ε) * (j1 i - j2 i) + dt * j3 i := by
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  have hmul : ((1 - (dt / ε) • L) *ᵥ aNext) i = aNext i - (dt / ε) * (L *ᵥ aNext) i := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
  rw [hmul]
  have heq : (aNext i - aCurr i) / dt + c i + ε⁻¹ * (j1 i - j2 i) - j3 i =
      ε⁻¹ * (L *ᵥ aNext) i ↔
      dt * ((aNext i - aCurr i) / dt + c i + ε⁻¹ * (j1 i - j2 i) - j3 i) =
        dt * (ε⁻¹ * (L *ᵥ aNext) i) :=
    ⟨fun h ↦ congrArg (dt * ·) h, fun h ↦ mul_left_cancel₀ hdt h⟩
  rw [heq, mul_sub, mul_add, mul_add, mul_div_cancel₀ _ hdt, div_eq_mul_inv, mul_assoc,
    ← mul_assoc dt ε⁻¹ (j1 i - j2 i)]
  constructor <;> intro h <;> linarith

private lemma macroEq_mass_conservation_aux (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (fluxDiv ρCurr ρNext : Fin G.nx → ℝ) (aNext : Fin r → ℝ)
    (hflux : ∑ p : Fin G.nx, fluxDiv p = 0)
    (heq : ∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt + fluxDiv p +
      ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0) :
    G.dx * ∑ p : Fin G.nx, ρNext p = G.dx * ∑ p : Fin G.nx, ρCurr p := by
  have hsum : ∑ p : Fin G.nx, ((ρNext p - ρCurr p) / dt + fluxDiv p +
      ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p) = 0 :=
    Finset.sum_eq_zero fun p _ ↦ heq p
  have hmicro : ∑ p : Fin G.nx, (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0 := by
    rw [← velMoment_upwindMatrix_mulVec_basis G Φ aNext]
    exact sum_velMoment_upwindMatrix_mulVec_eq_zero G (Φ *ᵥ aNext)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
    hflux, hmicro, mul_zero, add_zero, add_zero, div_eq_zero_iff] at hsum
  have hdiff := hsum.resolve_right hdt
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hdiff
  rw [hdiff]

private lemma tendsto_eps_mul_velMomentMat_zero (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (aNext : ℝ → Fin r → ℝ)
    (hbdd : ∃ C : ℝ, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ j : Fin r, |aNext ε j| ≤ C)
    (p : Fin G.nx) :
    Tendsto (fun ε : ℝ ↦ ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext ε) p)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, hC⟩ := hbdd
  let mat := velMomentMat G (upwindMatrix G * Φ)
  let M : ℝ := ∑ j : Fin r, |mat p j| * max C 0
  have hbound : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε * (mat *ᵥ aNext ε) p| ≤ |ε| * M := by
    refine hC.mono fun ε hε ↦ ?_
    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg ε)
    rw [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hε j).trans (le_max_left C 0)) (abs_nonneg _)
  have hzero_up : Tendsto (fun ε : ℝ ↦ |ε| * M) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ |ε| * M) (𝓝 (0 : ℝ)) (𝓝 (|0| * M)) :=
      (continuous_abs.mul continuous_const).tendsto 0
    rw [abs_zero, zero_mul] at h0; exact h0.mono_left nhdsWithin_le_nhds
  have hzero_dn : Tendsto (fun ε : ℝ ↦ -(|ε| * M)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using hzero_up.neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hzero_dn hzero_up
    (hbound.mono fun _ h ↦ neg_le_of_abs_le h) (hbound.mono fun _ h ↦ le_of_abs_le h)

end Helpers

/-! ### 1. Reduced $r \times r$ Linear System, Affine Assembly, and Online Micro-ROM Algorithm -/

section LinearSystemAndOnlineAlgorithm

/-- Reduced $r \times r$ implicit collision linear-system matrix
$I_r - \frac{\Delta t}{\varepsilon} L_r[\mathbf{E}]$ (, line 444, and
 step 5). -/
noncomputable def microRomImplicitMat (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (E : Fin G.nx → ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  1 - (dt / ε) • reducedCollisionMatrix G Φ E

/-- Definitional formula for `microRomImplicitMat`. -/
theorem microRomImplicitMat_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (E : Fin G.nx → ℝ) :
    microRomImplicitMat G Φ dt ε E = 1 - (dt / ε) • reducedCollisionMatrix G Φ E := rfl

/-- Entrywise evaluation formula for `microRomImplicitMat`. -/
@[simp, grind =]
theorem microRomImplicitMat_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (E : Fin G.nx → ℝ) (i j : Fin r) :
    microRomImplicitMat G Φ dt ε E i j =
      (if i = j then 1 else 0) - (dt / ε) * reducedCollisionMatrix G Φ E i j := by
  simp [microRomImplicitMat_def, Matrix.one_apply]

/-- Exact offline--online affine assembly of `microRomImplicitMat`:
$I_r - \frac{\Delta t}{\varepsilon} \sum_p \bigl(\beta(E_p)\,B_{1,p} +
\beta(E_p)^{-1}\,B_{2,p}\bigr)$. -/
theorem microRomImplicitMat_eq_affine (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ) (E : Fin G.nx → ℝ) :
    microRomImplicitMat G Φ dt ε E =
      1 - (dt / ε) • ∑ p : Fin G.nx,
        (betaFactor G (E p) • cellCollisionBlock1 G Φ p +
          (betaFactor G (E p))⁻¹ • cellCollisionBlock2 G Φ p) := by
  rw [microRomImplicitMat_def, reducedCollisionMatrix_eq_affine]

/-- Exact right-hand side vector for the $r \times r$ linear-system formulation of
`IsDiscreteMicroRomMicroEq` (`eq:rom_fully_discrete_micro`). -/
noncomputable def microRomRhs (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) (i : Fin r) : ℝ :=
  aCurr i - dt * (reducedAdvectionMatrix G Φ *ᵥ aCurr) i -
    (dt / ε) * (J1hGrid G Φ ρCurr ECurr i - J2hGrid G Φ ρCurr ECurr i) +
    dt * J3hGrid G Φ ρCurr ECurr aCurr i

/-- Function-level definitional formula for `microRomRhs`. -/
theorem microRomRhs_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) :
    microRomRhs G Φ dt ε ρCurr ECurr aCurr = fun i : Fin r ↦
      aCurr i - dt * (reducedAdvectionMatrix G Φ *ᵥ aCurr) i -
        (dt / ε) * (J1hGrid G Φ ρCurr ECurr i - J2hGrid G Φ ρCurr ECurr i) +
        dt * J3hGrid G Φ ρCurr ECurr aCurr i := rfl

/-- Pointwise evaluation formula for `microRomRhs`. -/
@[simp, grind =]
theorem microRomRhs_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) (i : Fin r) :
    microRomRhs G Φ dt ε ρCurr ECurr aCurr i =
      aCurr i - dt * (reducedAdvectionMatrix G Φ *ᵥ aCurr) i -
        (dt / ε) * (J1hGrid G Φ ρCurr ECurr i - J2hGrid G Φ ρCurr ECurr i) +
        dt * J3hGrid G Φ ρCurr ECurr aCurr i := rfl

/-- Chebyshev-surrogate right-hand side vector for the $r \times r$ online Micro-ROM linear system
(`alg:micro_rom_step_new` steps 3 and 5), using `J1hGridApprox`, `J2hGridApprox`, and
`J3hGridApprox`. -/
noncomputable def microRomChebyshevRhs (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) (i : Fin r) : ℝ :=
  aCurr i - dt * (reducedAdvectionMatrix G Φ *ᵥ aCurr) i -
    (dt / ε) * (J1hGridApprox G Φ eMin eMax he K ρCurr ECurr i -
      J2hGridApprox G Φ eMin eMax he K ρCurr ECurr i) +
    dt * J3hGridApprox G Φ eMin eMax he K ρCurr ECurr aCurr i

/-- Function-level definitional formula for `microRomChebyshevRhs`. -/
theorem microRomChebyshevRhs_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) :
    microRomChebyshevRhs G Φ eMin eMax he K dt ε ρCurr ECurr aCurr = fun i : Fin r ↦
      aCurr i - dt * (reducedAdvectionMatrix G Φ *ᵥ aCurr) i -
        (dt / ε) * (J1hGridApprox G Φ eMin eMax he K ρCurr ECurr i -
          J2hGridApprox G Φ eMin eMax he K ρCurr ECurr i) +
        dt * J3hGridApprox G Φ eMin eMax he K ρCurr ECurr aCurr i := rfl

/-- Pointwise evaluation formula for `microRomChebyshevRhs`. -/
@[simp, grind =]
theorem microRomChebyshevRhs_apply (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) (i : Fin r) :
    microRomChebyshevRhs G Φ eMin eMax he K dt ε ρCurr ECurr aCurr i =
      aCurr i - dt * (reducedAdvectionMatrix G Φ *ᵥ aCurr) i -
        (dt / ε) * (J1hGridApprox G Φ eMin eMax he K ρCurr ECurr i -
          J2hGridApprox G Φ eMin eMax he K ρCurr ECurr i) +
        dt * J3hGridApprox G Φ eMin eMax he K ρCurr ECurr aCurr i := rfl

/-- Equivalence between `IsDiscreteMicroRomMicroEq` and the $r \times r$ linear system
$(I_r - \frac{\Delta t}{\varepsilon} L_r[\mathbf{E}^{\mathrm{curr}}])\,\mathbf{a}^{\mathrm{next}}
= \mathbf{b}$ when `dt ≠ 0` (`eq:rom_fully_discrete_micro`, line 444). -/
theorem isDiscreteMicroRomMicroEq_iff_linear_system (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (ρCurr ECurr : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsDiscreteMicroRomMicroEq G Φ dt ε ρCurr ECurr aCurr aNext ↔
      microRomImplicitMat G Φ dt ε ECurr *ᵥ aNext =
        microRomRhs G Φ dt ε ρCurr ECurr aCurr := by
  rw [isDiscreteMicroRomMicroEq_iff, microRomImplicitMat_def, microRomRhs_def]
  exact microEq_iff_linear_system_aux (reducedCollisionMatrix G Φ ECurr) hdt ε
    (reducedAdvectionMatrix G Φ *ᵥ aCurr) (J1hGrid G Φ ρCurr ECurr) (J2hGrid G Φ ρCurr ECurr)
    (J3hGrid G Φ ρCurr ECurr aCurr) aCurr aNext

/-- Exact-field-map online Micro-ROM step (, online steps 1–7)
using `H0Plus`, `H0Minus`, `H1Grid`, `H2Grid`, `dEH2Grid`,
`cellCollisionBlock1`, and `cellCollisionBlock2`. -/
def IsMicroRomOnlineExactStep (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) : Prop :=
  let F : Fin G.nx → ℝ := fun p ↦
    ρCurr p * H0Plus G (ECurr p) - ρCurr (p + 1) * H0Minus G (ECurr (p + 1))
  let dFluxM : Fin G.nx → ℝ := fun p ↦ (F p - F (p - 1)) / G.dx
  let dFluxG : Fin G.nx → ℝ := velMomentMat G (upwindMatrix G * Φ) *ᵥ aCurr
  let pFluxM : Fin G.nx → ℝ := discretePoisson G dFluxM
  let pFluxG : Fin G.nx → ℝ := discretePoisson G dFluxG
  let J1 : Fin r → ℝ := fun i ↦ G.dx * ∑ p : Fin G.nx, ρCurr p * H1Grid G Φ i p (ECurr p)
  let J2 : Fin r → ℝ := fun i ↦ G.dx * ∑ p : Fin G.nx,
    (dFluxM p * H2Grid G Φ i p (ECurr p) + ρCurr p * pFluxM p * dEH2Grid G Φ i p (ECurr p))
  let J3 : Fin r → ℝ := fun i ↦ G.dx * ∑ p : Fin G.nx,
    (dFluxG p * H2Grid G Φ i p (ECurr p) + ρCurr p * pFluxG p * dEH2Grid G Φ i p (ECurr p))
  let Lr : Matrix (Fin r) (Fin r) ℝ := ∑ p : Fin G.nx,
    (betaFactor G (ECurr p) • cellCollisionBlock1 G Φ p +
      (betaFactor G (ECurr p))⁻¹ • cellCollisionBlock2 G Φ p)
  (∀ i : Fin r, (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φ *ᵥ aCurr) i +
      ε⁻¹ * (J1 i - J2 i) - J3 i = ε⁻¹ * (Lr *ᵥ aNext) i) ∧
    (∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt + dFluxM p +
      ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0) ∧
    ENext = discretePoisson G (ρNext - η)

/-- Definitional formula for `IsMicroRomOnlineExactStep`. -/
theorem isMicroRomOnlineExactStep_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsMicroRomOnlineExactStep G Φ dt ε η ρCurr ECurr ρNext ENext aCurr aNext =
      let F := fun p : Fin G.nx ↦
        ρCurr p * H0Plus G (ECurr p) - ρCurr (p + 1) * H0Minus G (ECurr (p + 1))
      let dFluxM := fun p : Fin G.nx ↦ (F p - F (p - 1)) / G.dx
      let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ aCurr
      let J1 := fun i : Fin r ↦ G.dx * ∑ p : Fin G.nx, ρCurr p * H1Grid G Φ i p (ECurr p)
      let J2 := fun i : Fin r ↦ G.dx * ∑ p : Fin G.nx, (dFluxM p * H2Grid G Φ i p (ECurr p) +
        ρCurr p * discretePoisson G dFluxM p * dEH2Grid G Φ i p (ECurr p))
      let J3 := fun i : Fin r ↦ G.dx * ∑ p : Fin G.nx, (dFluxG p * H2Grid G Φ i p (ECurr p) +
        ρCurr p * discretePoisson G dFluxG p * dEH2Grid G Φ i p (ECurr p))
      let Lr := ∑ p : Fin G.nx, (betaFactor G (ECurr p) • cellCollisionBlock1 G Φ p +
        (betaFactor G (ECurr p))⁻¹ • cellCollisionBlock2 G Φ p)
      ((∀ i : Fin r, (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φ *ᵥ aCurr) i +
          ε⁻¹ * (J1 i - J2 i) - J3 i = ε⁻¹ * (Lr *ᵥ aNext) i) ∧
        (∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt + dFluxM p +
          ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0) ∧
        ENext = discretePoisson G (ρNext - η)) := rfl

/-- Equivalence characterization for `IsMicroRomOnlineExactStep`. -/
theorem isMicroRomOnlineExactStep_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsMicroRomOnlineExactStep G Φ dt ε η ρCurr ECurr ρNext ENext aCurr aNext ↔
      let F := fun p : Fin G.nx ↦
        ρCurr p * H0Plus G (ECurr p) - ρCurr (p + 1) * H0Minus G (ECurr (p + 1))
      let dFluxM := fun p : Fin G.nx ↦ (F p - F (p - 1)) / G.dx
      let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ aCurr
      let J1 := fun i : Fin r ↦ G.dx * ∑ p : Fin G.nx, ρCurr p * H1Grid G Φ i p (ECurr p)
      let J2 := fun i : Fin r ↦ G.dx * ∑ p : Fin G.nx, (dFluxM p * H2Grid G Φ i p (ECurr p) +
        ρCurr p * discretePoisson G dFluxM p * dEH2Grid G Φ i p (ECurr p))
      let J3 := fun i : Fin r ↦ G.dx * ∑ p : Fin G.nx, (dFluxG p * H2Grid G Φ i p (ECurr p) +
        ρCurr p * discretePoisson G dFluxG p * dEH2Grid G Φ i p (ECurr p))
      let Lr := ∑ p : Fin G.nx, (betaFactor G (ECurr p) • cellCollisionBlock1 G Φ p +
        (betaFactor G (ECurr p))⁻¹ • cellCollisionBlock2 G Φ p)
      (∀ i : Fin r, (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φ *ᵥ aCurr) i +
          ε⁻¹ * (J1 i - J2 i) - J3 i = ε⁻¹ * (Lr *ᵥ aNext) i) ∧
        (∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt + dFluxM p +
          ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0) ∧
        ENext = discretePoisson G (ρNext - η) := Iff.rfl

/-- Exact mathematical equivalence between the field-map/affine online step
`IsMicroRomOnlineExactStep` (Algorithm 1 steps 1–7) and the full-velocity discrete step
`IsDiscreteMicroRomStep`. -/
theorem isMicroRomOnlineExactStep_iff_isDiscreteMicroRomStep (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (dt ε : ℝ)
    (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsMicroRomOnlineExactStep G Φ dt ε η ρCurr ECurr ρNext ENext aCurr aNext ↔
      IsDiscreteMicroRomStep G Φ dt ε η ρCurr ECurr ρNext ENext aCurr aNext := by
  have hdFluxM :
      (fun p : Fin G.nx ↦
        ((ρCurr p * H0Plus G (ECurr p) - ρCurr (p + 1) * H0Minus G (ECurr (p + 1))) -
          (ρCurr (p - 1) * H0Plus G (ECurr (p - 1)) -
            ρCurr (p - 1 + 1) * H0Minus G (ECurr (p - 1 + 1)))) / G.dx) =
        velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) := by
    ext p
    rw [← kfvsFlux_sampledMaxwellian_eq G ρCurr ECurr p,
      ← kfvsFlux_sampledMaxwellian_eq G ρCurr ECurr (p - 1),
      ← velMoment_upwindMatrix_eq_kfvsFlux_diff]
  rw [isMicroRomOnlineExactStep_iff, isDiscreteMicroRomStep_iff, isDiscreteMicroRomMicroEq_iff,
    isDiscreteMicroRomMacroEq_iff]
  dsimp only
  simp_rw [hdFluxM, fun p ↦ congrFun hdFluxM p,
    fun i ↦ (J1hGrid_eq_sum_H1Grid G Φ ρCurr ECurr i).symm,
    fun i ↦ (J2hGrid_eq_sum_H2Grid G Φ ρCurr ECurr i).symm,
    fun i ↦ (J3hGrid_eq_sum_H2Grid G Φ ρCurr ECurr aCurr i).symm,
    (reducedCollisionMatrix_eq_affine G Φ ECurr).symm]

/-- $r \times r$ linear-system characterization of `IsMicroRomOnlineExactStep` when
`dt ≠ 0`. -/
theorem isMicroRomOnlineExactStep_iff_linear_system (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ)
    (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsMicroRomOnlineExactStep G Φ dt ε η ρCurr ECurr ρNext ENext aCurr aNext ↔
      microRomImplicitMat G Φ dt ε ECurr *ᵥ aNext = microRomRhs G Φ dt ε ρCurr ECurr aCurr ∧
        (∀ p : Fin G.nx, ρNext p = ρCurr p - dt *
          (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
            ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p)) ∧
        ENext = discretePoisson G (ρNext - η) := by
  rw [isMicroRomOnlineExactStep_iff_isDiscreteMicroRomStep, isDiscreteMicroRomStep_iff,
    isDiscreteMicroRomMicroEq_iff_linear_system G Φ hdt, isDiscreteMicroRomMacroEq_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  refine forall_congr' fun p ↦ ?_
  have heq : (ρNext p - ρCurr p) / dt +
      velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
      ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0 ↔
      dt * ((ρNext p - ρCurr p) / dt +
        velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
        ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p) = 0 :=
    ⟨fun h ↦ by rw [h, mul_zero], fun h ↦ (mul_eq_zero.mp h).resolve_left hdt⟩
  rw [heq, mul_add, mul_add, mul_div_cancel₀ _ hdt]
  constructor <;> intro h <;> linarith

/-- Chebyshev-surrogate online microscopic update equation (`alg:micro_rom_step_new` steps 3–5).
-/
def IsMicroRomChebyshevMicroEq (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) : Prop :=
  ∀ i : Fin r, (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φ *ᵥ aCurr) i +
    ε⁻¹ * (J1hGridApprox G Φ eMin eMax he K ρCurr ECurr i -
      J2hGridApprox G Φ eMin eMax he K ρCurr ECurr i) -
    J3hGridApprox G Φ eMin eMax he K ρCurr ECurr aCurr i =
    ε⁻¹ * (reducedCollisionMatrix G Φ ECurr *ᵥ aNext) i

/-- Definitional formula for `IsMicroRomChebyshevMicroEq`. -/
theorem isMicroRomChebyshevMicroEq_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsMicroRomChebyshevMicroEq G Φ eMin eMax he K dt ε ρCurr ECurr aCurr aNext =
      (∀ i : Fin r, (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φ *ᵥ aCurr) i +
        ε⁻¹ * (J1hGridApprox G Φ eMin eMax he K ρCurr ECurr i -
          J2hGridApprox G Φ eMin eMax he K ρCurr ECurr i) -
        J3hGridApprox G Φ eMin eMax he K ρCurr ECurr aCurr i =
        ε⁻¹ * (reducedCollisionMatrix G Φ ECurr *ᵥ aNext) i) := rfl

/-- Equivalence characterization for `IsMicroRomChebyshevMicroEq`. -/
theorem isMicroRomChebyshevMicroEq_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsMicroRomChebyshevMicroEq G Φ eMin eMax he K dt ε ρCurr ECurr aCurr aNext ↔
      ∀ i : Fin r, (aNext i - aCurr i) / dt + (reducedAdvectionMatrix G Φ *ᵥ aCurr) i +
        ε⁻¹ * (J1hGridApprox G Φ eMin eMax he K ρCurr ECurr i -
          J2hGridApprox G Φ eMin eMax he K ρCurr ECurr i) -
        J3hGridApprox G Φ eMin eMax he K ρCurr ECurr aCurr i =
        ε⁻¹ * (reducedCollisionMatrix G Φ ECurr *ᵥ aNext) i := Iff.rfl

/-- $r \times r$ linear-system characterization of `IsMicroRomChebyshevMicroEq` when
`dt ≠ 0`. -/
theorem isMicroRomChebyshevMicroEq_iff_linear_system (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    {dt : ℝ} (hdt : dt ≠ 0) (ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsMicroRomChebyshevMicroEq G Φ eMin eMax he K dt ε ρCurr ECurr aCurr aNext ↔
      microRomImplicitMat G Φ dt ε ECurr *ᵥ aNext =
        microRomChebyshevRhs G Φ eMin eMax he K dt ε ρCurr ECurr aCurr := by
  rw [isMicroRomChebyshevMicroEq_iff, microRomImplicitMat_def, microRomChebyshevRhs_def]
  exact microEq_iff_linear_system_aux (reducedCollisionMatrix G Φ ECurr) hdt ε
    (reducedAdvectionMatrix G Φ *ᵥ aCurr) (J1hGridApprox G Φ eMin eMax he K ρCurr ECurr)
    (J2hGridApprox G Φ eMin eMax he K ρCurr ECurr)
    (J3hGridApprox G Φ eMin eMax he K ρCurr ECurr aCurr) aCurr aNext

/-- Chebyshev-surrogate online macroscopic density update equation (`alg:micro_rom_step_new` steps 1
and 6), using `macroFluxDivApprox` and `velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext`. -/
def IsMicroRomChebyshevMacroEq (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (ρCurr ECurr ρNext : Fin G.nx → ℝ) (aNext : Fin r → ℝ) : Prop :=
  ∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt +
    macroFluxDivApprox G eMin eMax he K ρCurr ECurr p +
    ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0

/-- Definitional formula for `IsMicroRomChebyshevMacroEq`. -/
theorem isMicroRomChebyshevMacroEq_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (ρCurr ECurr ρNext : Fin G.nx → ℝ) (aNext : Fin r → ℝ) :
    IsMicroRomChebyshevMacroEq G Φ eMin eMax he K dt ε ρCurr ECurr ρNext aNext =
      (∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt +
        macroFluxDivApprox G eMin eMax he K ρCurr ECurr p +
        ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0) := rfl

/-- Equivalence characterization for `IsMicroRomChebyshevMacroEq`. -/
theorem isMicroRomChebyshevMacroEq_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (ρCurr ECurr ρNext : Fin G.nx → ℝ) (aNext : Fin r → ℝ) :
    IsMicroRomChebyshevMacroEq G Φ eMin eMax he K dt ε ρCurr ECurr ρNext aNext ↔
      ∀ p : Fin G.nx, (ρNext p - ρCurr p) / dt +
        macroFluxDivApprox G eMin eMax he K ρCurr ECurr p +
        ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext) p = 0 := Iff.rfl

/-- One online time step of the Chebyshev-surrogate Micro-ROM (`alg:micro_rom_step_new`). -/
def IsMicroRomChebyshevStep (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) : Prop :=
  IsMicroRomChebyshevMicroEq G Φ eMin eMax he K dt ε ρCurr ECurr aCurr aNext ∧
    IsMicroRomChebyshevMacroEq G Φ eMin eMax he K dt ε ρCurr ECurr ρNext aNext ∧
    ENext = discretePoisson G (ρNext - η)

/-- Definitional formula for `IsMicroRomChebyshevStep`. -/
theorem isMicroRomChebyshevStep_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsMicroRomChebyshevStep G Φ eMin eMax he K dt ε η ρCurr ECurr ρNext ENext aCurr aNext =
      (IsMicroRomChebyshevMicroEq G Φ eMin eMax he K dt ε ρCurr ECurr aCurr aNext ∧
        IsMicroRomChebyshevMacroEq G Φ eMin eMax he K dt ε ρCurr ECurr ρNext aNext ∧
        ENext = discretePoisson G (ρNext - η)) := rfl

/-- Equivalence characterization for `IsMicroRomChebyshevStep`. -/
@[simp, grind =]
theorem isMicroRomChebyshevStep_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η ρCurr ECurr ρNext ENext : Fin G.nx → ℝ) (aCurr aNext : Fin r → ℝ) :
    IsMicroRomChebyshevStep G Φ eMin eMax he K dt ε η ρCurr ECurr ρNext ENext aCurr aNext ↔
      IsMicroRomChebyshevMicroEq G Φ eMin eMax he K dt ε ρCurr ECurr aCurr aNext ∧
        IsMicroRomChebyshevMacroEq G Φ eMin eMax he K dt ε ρCurr ECurr ρNext aNext ∧
        ENext = discretePoisson G (ρNext - η) := Iff.rfl

/-- Full time-stepping trajectory predicate for the Chebyshev-surrogate online Micro-ROM. -/
def IsMicroRomChebyshevTrajectory (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η : Fin G.nx → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) (a : ℕ → Fin r → ℝ) : Prop :=
  E 0 = discretePoisson G (ρ 0 - η) ∧ ∀ n : ℕ,
    IsMicroRomChebyshevStep G Φ eMin eMax he K dt ε η (ρ n) (E n) (ρ (n + 1)) (E (n + 1))
      (a n) (a (n + 1))

/-- Definitional formula for `IsMicroRomChebyshevTrajectory`. -/
theorem isMicroRomChebyshevTrajectory_def (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η : Fin G.nx → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) (a : ℕ → Fin r → ℝ) :
    IsMicroRomChebyshevTrajectory G Φ eMin eMax he K dt ε η ρ E a =
      (E 0 = discretePoisson G (ρ 0 - η) ∧ ∀ n : ℕ, IsMicroRomChebyshevStep G Φ eMin eMax he K dt ε
        η (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (a n) (a (n + 1))) := rfl

/-- Equivalence characterization for `IsMicroRomChebyshevTrajectory`. -/
@[simp, grind =]
theorem isMicroRomChebyshevTrajectory_iff (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) (eMin eMax : ℝ) (he : eMin < eMax) (K : ℕ)
    (dt ε : ℝ) (η : Fin G.nx → ℝ) (ρ E : ℕ → Fin G.nx → ℝ) (a : ℕ → Fin r → ℝ) :
    IsMicroRomChebyshevTrajectory G Φ eMin eMax he K dt ε η ρ E a ↔
      E 0 = discretePoisson G (ρ 0 - η) ∧ ∀ n : ℕ, IsMicroRomChebyshevStep G Φ eMin eMax he K dt ε
        η (ρ n) (E n) (ρ (n + 1)) (E (n + 1)) (a n) (a (n + 1)) := Iff.rfl

/-- Every time level of `IsMicroRomChebyshevTrajectory` satisfies the discrete Poisson field
relation $\mathbf{E}^n = \mathcal{P}(\boldsymbol{\rho}^n - \boldsymbol{\eta})$. -/
theorem isMicroRomChebyshevTrajectory_field_eq {G : PhaseSpaceGrid} {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {eMin eMax : ℝ} {he : eMin < eMax} {K : ℕ}
    {dt ε : ℝ} {η : Fin G.nx → ℝ} {ρ E : ℕ → Fin G.nx → ℝ} {a : ℕ → Fin r → ℝ}
    (htraj : IsMicroRomChebyshevTrajectory G Φ eMin eMax he K dt ε η ρ E a) (n : ℕ) :
    E n = discretePoisson G (ρ n - η) := by
  rw [isMicroRomChebyshevTrajectory_iff] at htraj
  cases n with
  | zero => exact htraj.1
  | succ k =>
    exact ((isMicroRomChebyshevStep_iff G Φ eMin eMax he K dt ε η (ρ k) (E k)
      (ρ (k + 1)) (E (k + 1)) (a k) (a (k + 1))).mp (htraj.2 k)).2.2

end LinearSystemAndOnlineAlgorithm

/-! ### 2. Proposition 1: Discrete Mass Conservation -/

section MassConservation

/-- One-step discrete macroscopic mass conservation for `IsDiscreteMicroRomMacroEq` when
`dt ≠ 0` (`prop:micro_rom_mass_conservation`, `eq:micro_rom_mass_conservation`):
$\Delta x \sum_p \rho_p^{n+1} = \Delta x \sum_p \rho_p^n$. -/
theorem microRomMacroEq_mass_conservation {G : PhaseSpaceGrid} {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt ε : ℝ}
    {ρCurr ECurr ρNext : Fin G.nx → ℝ} {aNext : Fin r → ℝ}
    (hmacro : IsDiscreteMicroRomMacroEq G Φ dt ε ρCurr ECurr ρNext aNext) (hdt : dt ≠ 0) :
    G.dx * ∑ p : Fin G.nx, ρNext p = G.dx * ∑ p : Fin G.nx, ρCurr p :=
  macroEq_mass_conservation_aux G Φ hdt ε
    (velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr)) ρCurr ρNext aNext
    (sum_velMoment_upwindMatrix_mulVec_eq_zero G _)
    ((isDiscreteMicroRomMacroEq_iff G Φ dt ε ρCurr ECurr ρNext aNext).mp hmacro)

/-- Trajectory-level discrete mass conservation for `IsDiscreteMicroRomTrajectory` when
`dt ≠ 0` (`prop:micro_rom_mass_conservation`, `eq:micro_rom_mass_conservation`):
$\Delta x \sum_p \rho_p^n = \Delta x \sum_p \rho_p^0$ for every $n \in \mathbb{N}$. -/
theorem microRomTrajectory_mass_conservation {G : PhaseSpaceGrid} {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt ε : ℝ} {η : Fin G.nx → ℝ}
    {ρ E : ℕ → Fin G.nx → ℝ} {a : ℕ → Fin r → ℝ}
    (htraj : IsDiscreteMicroRomTrajectory G Φ dt ε η ρ E a) (hdt : dt ≠ 0) (n : ℕ) :
    G.dx * ∑ p : Fin G.nx, ρ n p = G.dx * ∑ p : Fin G.nx, ρ 0 p := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep := (isDiscreteMicroRomStep_iff G Φ dt ε η (ρ k) (E k) (ρ (k + 1)) (E (k + 1))
      (a k) (a (k + 1))).mp (htraj.2 k)
    exact (microRomMacroEq_mass_conservation hstep.2.1 hdt).trans ih

/-- One-step discrete macroscopic mass conservation for `IsMicroRomChebyshevMacroEq` when
`dt ≠ 0`, using `sum_macroFluxDivApprox_eq_zero`. -/
theorem microRomChebyshevMacroEq_mass_conservation {G : PhaseSpaceGrid} {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {eMin eMax : ℝ} {he : eMin < eMax} {K : ℕ}
    {dt ε : ℝ} {ρCurr ECurr ρNext : Fin G.nx → ℝ} {aNext : Fin r → ℝ}
    (hmacro : IsMicroRomChebyshevMacroEq G Φ eMin eMax he K dt ε ρCurr ECurr ρNext aNext)
    (hdt : dt ≠ 0) :
    G.dx * ∑ p : Fin G.nx, ρNext p = G.dx * ∑ p : Fin G.nx, ρCurr p :=
  macroEq_mass_conservation_aux G Φ hdt ε (macroFluxDivApprox G eMin eMax he K ρCurr ECurr)
    ρCurr ρNext aNext (sum_macroFluxDivApprox_eq_zero G eMin eMax he K ρCurr ECurr)
    ((isMicroRomChebyshevMacroEq_iff G Φ eMin eMax he K dt ε ρCurr ECurr ρNext aNext).mp hmacro)

/-- Trajectory-level discrete mass conservation for `IsMicroRomChebyshevTrajectory` when
`dt ≠ 0`: $\Delta x \sum_p \rho_p^n = \Delta x \sum_p \rho_p^0$ for every $n \in \mathbb{N}$. -/
theorem microRomChebyshevTrajectory_mass_conservation {G : PhaseSpaceGrid} {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {eMin eMax : ℝ} {he : eMin < eMax} {K : ℕ}
    {dt ε : ℝ} {η : Fin G.nx → ℝ} {ρ E : ℕ → Fin G.nx → ℝ} {a : ℕ → Fin r → ℝ}
    (htraj : IsMicroRomChebyshevTrajectory G Φ eMin eMax he K dt ε η ρ E a)
    (hdt : dt ≠ 0) (n : ℕ) :
    G.dx * ∑ p : Fin G.nx, ρ n p = G.dx * ∑ p : Fin G.nx, ρ 0 p := by
  rw [isMicroRomChebyshevTrajectory_iff] at htraj
  induction n with
  | zero => rfl
  | succ k ih =>
    have hstep := (isMicroRomChebyshevStep_iff G Φ eMin eMax he K dt ε η (ρ k) (E k)
      (ρ (k + 1)) (E (k + 1)) (a k) (a (k + 1))).mp (htraj.2 k)
    exact (microRomChebyshevMacroEq_mass_conservation hstep.2.1 hdt).trans ih

end MassConservation

/-! ### 3. High-Field Asymptotic Limit -/

section HighFieldLimit

/-- Forward-Euler KFVS update of the limiting high-field transport equation
$\boldsymbol{\rho}^n - \Delta t\,\langle A \mathbf{M}^n \rangle_{\Delta v}$
(`eq:micro_rom_high_field_limit`). -/
noncomputable def kfvsForwardEulerUpdate (G : PhaseSpaceGrid) (dt : ℝ)
    (ρCurr ECurr : Fin G.nx → ℝ) (p : Fin G.nx) : ℝ :=
  ρCurr p - dt * velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p

/-- Function-level definitional formula for `kfvsForwardEulerUpdate`. -/
theorem kfvsForwardEulerUpdate_def (G : PhaseSpaceGrid) (dt : ℝ)
    (ρCurr ECurr : Fin G.nx → ℝ) :
    kfvsForwardEulerUpdate G dt ρCurr ECurr = fun p : Fin G.nx ↦
      ρCurr p - dt * velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p := rfl

/-- Pointwise evaluation formula for `kfvsForwardEulerUpdate`. -/
@[simp, grind =]
theorem kfvsForwardEulerUpdate_apply (G : PhaseSpaceGrid) (dt : ℝ)
    (ρCurr ECurr : Fin G.nx → ℝ) (p : Fin G.nx) :
    kfvsForwardEulerUpdate G dt ρCurr ECurr p =
      ρCurr p - dt * velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p := rfl

/-- Conservative KFVS interface-flux form of `kfvsForwardEulerUpdate`. -/
theorem kfvsForwardEulerUpdate_eq_kfvsFlux (G : PhaseSpaceGrid) (dt : ℝ)
    (ρCurr ECurr : Fin G.nx → ℝ) (p : Fin G.nx) :
    kfvsForwardEulerUpdate G dt ρCurr ECurr p =
      ρCurr p - (dt / G.dx) *
        (kfvsFlux G (sampledMaxwellian G ρCurr ECurr) p -
          kfvsFlux G (sampledMaxwellian G ρCurr ECurr) (p - 1)) := by
  rw [kfvsForwardEulerUpdate_apply, velMoment_upwindMatrix_eq_kfvsFlux_diff]
  ring

/-- High-field asymptotic limit of `IsDiscreteMicroRomMacroEq` as $\varepsilon \to 0$ along
$\mathcal{N}_{\neq 0}(0)$ (`eq:micro_rom_high_field_limit`): when $\mathbf{a}^{n+1}(\varepsilon)$
remains bounded and `dt ≠ 0`, $\rho_p^{n+1}(\varepsilon)$ converges to
`kfvsForwardEulerUpdate G dt ρCurr ECurr p`. -/
theorem tendsto_isDiscreteMicroRomMacroEq_highFieldLimit {G : PhaseSpaceGrid} {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {dt : ℝ} (hdt : dt ≠ 0)
    (ρCurr ECurr : Fin G.nx → ℝ) (ρNext : ℝ → Fin G.nx → ℝ) (aNext : ℝ → Fin r → ℝ)
    (hmacro : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsDiscreteMicroRomMacroEq G Φ dt ε ρCurr ECurr (ρNext ε) (aNext ε))
    (hbdd : ∃ C : ℝ, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ j : Fin r, |aNext ε j| ≤ C)
    (p : Fin G.nx) :
    Tendsto (fun ε : ℝ ↦ ρNext ε p) (𝓝[≠] (0 : ℝ))
      (𝓝 (kfvsForwardEulerUpdate G dt ρCurr ECurr p)) := by
  have heps := tendsto_eps_mul_velMomentMat_zero G Φ aNext hbdd p
  have hlim : Tendsto (fun ε : ℝ ↦ kfvsForwardEulerUpdate G dt ρCurr ECurr p -
      dt * (ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext ε) p))
      (𝓝[≠] (0 : ℝ)) (𝓝 (kfvsForwardEulerUpdate G dt ρCurr ECurr p)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul heps)
  refine hlim.congr' (hmacro.mono fun ε hε ↦ ?_)
  have hp := (isDiscreteMicroRomMacroEq_iff G Φ dt ε ρCurr ECurr (ρNext ε) (aNext ε)).mp hε p
  have hmul : dt * ((ρNext ε p - ρCurr p) / dt + velMoment G
      (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p +
      ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext ε) p) = 0 := by rw [hp, mul_zero]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hdt] at hmul; rw [kfvsForwardEulerUpdate_apply]; linarith

/-- High-field asymptotic limit of `IsMicroRomChebyshevMacroEq` as $\varepsilon \to 0$ along
$\mathcal{N}_{\neq 0}(0)$: when $\mathbf{a}^{n+1}(\varepsilon)$ remains bounded and `dt ≠ 0`,
$\rho_p^{n+1}(\varepsilon)$ converges to the Chebyshev-surrogate forward-Euler update
`ρCurr p - dt * macroFluxDivApprox G eMin eMax he K ρCurr ECurr p`. -/
theorem tendsto_isMicroRomChebyshevMacroEq_highFieldLimit {G : PhaseSpaceGrid} {r : ℕ}
    {Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ} {eMin eMax : ℝ} (he : eMin < eMax) (K : ℕ)
    {dt : ℝ} (hdt : dt ≠ 0) (ρCurr ECurr : Fin G.nx → ℝ) (ρNext : ℝ → Fin G.nx → ℝ)
    (aNext : ℝ → Fin r → ℝ)
    (hmacro : ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      IsMicroRomChebyshevMacroEq G Φ eMin eMax he K dt ε ρCurr ECurr (ρNext ε) (aNext ε))
    (hbdd : ∃ C : ℝ, ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ∀ j : Fin r, |aNext ε j| ≤ C)
    (p : Fin G.nx) :
    Tendsto (fun ε : ℝ ↦ ρNext ε p) (𝓝[≠] (0 : ℝ))
      (𝓝 (ρCurr p - dt * macroFluxDivApprox G eMin eMax he K ρCurr ECurr p)) := by
  have heps := tendsto_eps_mul_velMomentMat_zero G Φ aNext hbdd p
  have hlim : Tendsto (fun ε : ℝ ↦
      (ρCurr p - dt * macroFluxDivApprox G eMin eMax he K ρCurr ECurr p) -
        dt * (ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext ε) p))
      (𝓝[≠] (0 : ℝ))
      (𝓝 (ρCurr p - dt * macroFluxDivApprox G eMin eMax he K ρCurr ECurr p)) := by
    simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (tendsto_const_nhds.mul heps)
  refine hlim.congr' (hmacro.mono fun ε hε ↦ ?_)
  have hp := (isMicroRomChebyshevMacroEq_iff G Φ eMin eMax he K dt ε
    ρCurr ECurr (ρNext ε) (aNext ε)).mp hε p
  have hmul : dt * ((ρNext ε p - ρCurr p) / dt + macroFluxDivApprox G eMin eMax he K ρCurr ECurr p +
      ε * (velMomentMat G (upwindMatrix G * Φ) *ᵥ aNext ε) p) = 0 := by rw [hp, mul_zero]
  rw [mul_add, mul_add, mul_div_cancel₀ _ hdt] at hmul; linarith

/-- Explicit $O(\rho^{-K})$ Bernstein-ellipse discrepancy bound between the Chebyshev high-field
limit update and `kfvsForwardEulerUpdate G dt ρCurr ECurr p`. -/
theorem abs_chebyshevHighFieldLimit_sub_kfvsForwardEulerUpdate_le (G : PhaseSpaceGrid)
    {eMin eMax ρ : ℝ} (he : eMin < eMax) (hρ : 1 < ρ) (K : ℕ) (dt : ℝ)
    (ρCurr ECurr : Fin G.nx → ℝ) (hE : ∀ p' : Fin G.nx, ECurr p' ∈ Set.Icc eMin eMax)
    (p : Fin G.nx) :
    let Cexp : ℝ := Real.exp (((eMax - eMin) * Complex.bernsteinSemiMinor ρ) ^ 2 / 8)
    let MPlus : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, vPos (G.vNode q)) *
      Cexp
    let MMinus : ℝ := (G.dv / Real.sqrt (2 * Real.pi)) * (∑ q : Fin G.nv, vNeg (G.vNode q)) *
      Cexp
    |(ρCurr p - dt * macroFluxDivApprox G eMin eMax he K ρCurr ECurr p) -
        kfvsForwardEulerUpdate G dt ρCurr ECurr p| ≤
      4 * |dt| * ((|ρCurr p| + |ρCurr (p - 1)|) * MPlus +
          (|ρCurr (p + 1)| + |ρCurr p|) * MMinus) / (G.dx * (ρ - 1)) * ρ ^ (-(K : ℤ)) := by
  intro Cexp MPlus MMinus
  have hPlus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0PlusApprox G eMin eMax he K).eval e - H0Plus G e| ≤
        4 * MPlus * ρ ^ (-(K : ℤ)) / (ρ - 1) :=
    fun e he_mem ↦ abs_eval_H0PlusApprox_sub_le G he hρ K he_mem
  have hMinus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0MinusApprox G eMin eMax he K).eval e - H0Minus G e| ≤
        4 * MMinus * ρ ^ (-(K : ℤ)) / (ρ - 1) :=
    fun e he_mem ↦ abs_eval_H0MinusApprox_sub_le G he hρ K he_mem
  have hdiv := abs_macroFluxDivApprox_sub_le G he K ρCurr ECurr hE hPlus hMinus p
  rw [kfvsForwardEulerUpdate_apply, show
    (ρCurr p - dt * macroFluxDivApprox G eMin eMax he K ρCurr ECurr p) -
      (ρCurr p - dt * velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p) =
    -(dt * (macroFluxDivApprox G eMin eMax he K ρCurr ECurr p -
      velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr) p)) by ring,
    abs_neg, abs_mul]
  refine (mul_le_mul_of_nonneg_left hdiv (abs_nonneg dt)).trans_eq ?_
  have hden : ρ - 1 ≠ 0 := (sub_pos.mpr hρ).ne'
  field_simp [G.dx_ne_zero, hden]

end HighFieldLimit

/-! ### 4. Chebyshev Surrogate Step Perturbation Bound -/

section ChebyshevPerturbation

/-- Explicit perturbation bound on the Chebyshev-surrogate reduced right-hand side
`microRomChebyshevRhs` relative to `microRomRhs`, combining
`abs_J1hGridApprox_sub_le`, `abs_J2hGridApprox_sub_le`, and
`abs_J3hGridApprox_sub_le`. -/
theorem abs_microRomChebyshevRhs_sub_le (G : PhaseSpaceGrid) {r : ℕ}
    (Φ : Matrix (Fin G.nx × Fin G.nv) (Fin r) ℝ) {eMin eMax : ℝ} (he : eMin < eMax)
    (K : ℕ) (dt ε : ℝ) (ρCurr ECurr : Fin G.nx → ℝ) (aCurr : Fin r → ℝ) (i : Fin r)
    (hE : ∀ p : Fin G.nx, ECurr p ∈ Set.Icc eMin eMax)
    {errPlus errMinus err1 err2 errdE2 : ℝ}
    (hPlus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0PlusApprox G eMin eMax he K).eval e - H0Plus G e| ≤ errPlus)
    (hMinus : ∀ e ∈ Set.Icc eMin eMax,
      |(H0MinusApprox G eMin eMax he K).eval e - H0Minus G e| ≤ errMinus)
    (h1 : ∀ p : Fin G.nx, ∀ e ∈ Set.Icc eMin eMax,
      |(H1GridApprox G Φ i p eMin eMax he K).eval e - H1Grid G Φ i p e| ≤ err1)
    (h2 : ∀ p : Fin G.nx, ∀ e ∈ Set.Icc eMin eMax,
      |(H2GridApprox G Φ i p eMin eMax he K).eval e - H2Grid G Φ i p e| ≤ err2)
    (hdE2 : ∀ p : Fin G.nx, ∀ e ∈ Set.Icc eMin eMax,
      |(dEH2GridApprox G Φ i p eMin eMax he K).eval e - dEH2Grid G Φ i p e| ≤ errdE2) :
    let dFluxM := velMoment G (upwindMatrix G *ᵥ sampledMaxwellian G ρCurr ECurr)
    let dFluxG := velMomentMat G (upwindMatrix G * Φ) *ᵥ aCurr
    let mΦ := (G.dv / Real.sqrt (2 * Real.pi)) *
      Finset.univ.sup' ⟨⟨0, G.hnx_pos⟩, Finset.mem_univ _⟩ (fun p ↦ ∑ q : Fin G.nv, |Φ (p, q) i|)
    let errJ1 := (G.dx * ∑ p : Fin G.nx, |ρCurr p|) * err1
    let errJ2 := (G.dx * ∑ p : Fin G.nx, |dFluxM p|) * err2 +
      (G.dx * ∑ p : Fin G.nx, |ρCurr p * discretePoisson G dFluxM p|) * errdE2 +
      (2 * (∑ p : Fin G.nx, |ρCurr p|) * (mΦ + err2) +
        xNorm G ρCurr ^ 2 * (mΦ + errdE2)) * (errPlus + errMinus)
    let errJ3 := (G.dx * ∑ p : Fin G.nx, |dFluxG p|) * err2 +
      (G.dx * ∑ p : Fin G.nx, |ρCurr p * discretePoisson G dFluxG p|) * errdE2
    |microRomChebyshevRhs G Φ eMin eMax he K dt ε ρCurr ECurr aCurr i -
        microRomRhs G Φ dt ε ρCurr ECurr aCurr i| ≤
      |dt / ε| * (errJ1 + errJ2) + |dt| * errJ3 := by
  intro dFluxM dFluxG mΦ errJ1 errJ2 errJ3
  have hJ1 := abs_J1hGridApprox_sub_le G Φ he K ρCurr ECurr i hE h1
  have hJ2 := abs_J2hGridApprox_sub_le G Φ he K ρCurr ECurr i hE hPlus hMinus h2 hdE2
  have hJ3 := abs_J3hGridApprox_sub_le G Φ he K ρCurr ECurr aCurr i hE h2 hdE2
  rw [microRomChebyshevRhs_apply, microRomRhs_apply]
  rw [show
    (aCurr i - dt * (reducedAdvectionMatrix G Φ *ᵥ aCurr) i -
        (dt / ε) * (J1hGridApprox G Φ eMin eMax he K ρCurr ECurr i -
          J2hGridApprox G Φ eMin eMax he K ρCurr ECurr i) +
        dt * J3hGridApprox G Φ eMin eMax he K ρCurr ECurr aCurr i) -
      (aCurr i - dt * (reducedAdvectionMatrix G Φ *ᵥ aCurr) i -
        (dt / ε) * (J1hGrid G Φ ρCurr ECurr i - J2hGrid G Φ ρCurr ECurr i) +
        dt * J3hGrid G Φ ρCurr ECurr aCurr i) =
    -(dt / ε) * ((J1hGridApprox G Φ eMin eMax he K ρCurr ECurr i - J1hGrid G Φ ρCurr ECurr i) -
        (J2hGridApprox G Φ eMin eMax he K ρCurr ECurr i - J2hGrid G Φ ρCurr ECurr i)) +
      dt * (J3hGridApprox G Φ eMin eMax he K ρCurr ECurr aCurr i -
        J3hGrid G Φ ρCurr ECurr aCurr i) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_neg]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hJ1 hJ2)) (abs_nonneg _)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hJ3 (abs_nonneg _)

end ChebyshevPerturbation

end Papers.arxiv_2610_25569
