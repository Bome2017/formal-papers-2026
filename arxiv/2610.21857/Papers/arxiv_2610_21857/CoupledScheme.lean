module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Öffner, Michael Redle, Davide
   Torlo, "High-order positivity-preserving well-balanced schemes: combining flux globalization
   with modified Patankar deferred correction methods", arXiv:2610.21857,
   https://arxiv.org/abs/2610.21857. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_21857.PositivityWellBalanced
public import Papers.arxiv_2610_21857.ShallowWater

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Coupled Shallow Water mPDeC-DeC A-WENO Scheme and Benchmark Equilibria

This module completes the formalization of Öffner, Redle, and Torlo (`arXiv:2610.21857`) by:
1. Combining the 1-D Saint-Venant semi-discrete well-balancedness theorem (`ShallowWater`) with
   the mPDeC production–destruction well-balancedness and positivity theorems
   (`PositivityWellBalanced`, Remark 4.1, and Theorem 4.1) into the coupled shallow-water
   evolution (`sw_coupled_well_balanced`, `sw_coupled_unconditional_positivity_and_conservation`),
2. Constructing an explicit intended-domain non-constant equilibrium witness over non-flat
   bathymetry (`exists_nontrivial_sw_equilibrium_witness`),
3. Formalizing and verifying the analytical initial data and exact steady-state identities for
   the numerical benchmarks in Section 5 (`\label{sec5}`, Examples 1–7).

All results are established under standard Lean axioms.

## Main declarations
- `sw_coupled_well_balanced`: end-to-end well-balancedness of the coupled shallow-water scheme
  (mPDeC on `h`, classical DeC on `q`, stationary `Z`) at positive equilibrium states.
- `sw_coupled_unconditional_positivity_and_conservation`: unconditional positivity and mass
  conservation of water depth `h` across arbitrary time steps `Δt ≥ 0`.
- `exists_nontrivial_sw_equilibrium_witness`: joint satisfiability witness on non-flat bathymetry.
- `ex1InitialHeight_pos`, `ex2Subcritical_energy_exact`, `ex2Transcritical_energy_exact`,
  `ex2Supercritical_energy_exact`, `ex4LakeAtRest_wet_energy`, `ex4LakeAtRest_dry_crest`:
  exact analytical verification of the Section 5 test configurations.

## Source correspondence
- `PatankarWB.tex`, Section 4 (`\label{sec4}`, Remark 4.1,
  Theorem 4.1) and Section 5 (`\label{sec5}`, Examples 1–7, eqs. `(5.1)`–`(5.6)`).

## Formalization Notes
None.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2610_21857

section CoupledShallowWater

/-- Periodic 1-D grid adapter turning a `ℕ`-indexed `ReconstructedGridStates 3` into a periodic
`Fin (N + 2)` fifth-order A-WENO PCCU numerical flux sequence (`e:aweno_fluxes`). -/
noncomputable def periodicSWFlux5 {N : ℕ} (g dx : ℝ)
    (G : ReconstructedGridStates 3)
    (UhatE UhatW : ℕ → Fin 3 → ℝ)
    (aPlus aMinus : ℕ → ℝ) (j : Fin (N + 2)) : Fin 3 → ℝ :=
  let K_FV : ℕ → Fin 3 → ℝ := fun k ↦
    pccuFlux (aPlus k) (aMinus k)
      (globalFluxE (swFlux g) swEqMatrix G k)
      (globalFluxW (swFlux g) swEqMatrix G (k + 1))
      (UhatE k) (UhatW (k + 1))
  let idx := j.val + 2
  awenoFlux5 dx (K_FV (idx - 2)) (K_FV (idx - 1)) (K_FV idx) (K_FV (idx + 1)) (K_FV (idx + 2))

/-- **Coupled Shallow Water Well-Balancedness (Remark 4.1 + Theorem 4.1 + Section 2.3)**:
Suppose `(h_eq, q_eq, Z)` is a positive equilibrium state (`∀ j, 0 < h_eq j`) on a periodic
grid `Fin (N + 2)` (`1 ≤ N`) whose reconstructed equilibrium variables equal a constant vector
`Eeq` across all cells under the dry-switched AI-WENO-Z reconstruction (`switchedEquilibriumRecon`),
with matching pre-clamp interface heights and shared bathymetry. Then:
1. The fifth-order A-WENO PCCU flux `periodicSWFlux5` equals `swFlux g (G.UE 0)` at every
   interface `j : Fin (N + 2)`,
2. Every mPDeC stage `c m l` for the water depth `h` preserves `h_eq` identically (`c m l = h_eq`),
3. The classical DeC high-order operator `decL2` vanishes identically on the constant discharge
   trajectory `fun _ ↦ q_eq`, yielding a constant DeC iteration (`IsDecIteration`). -/
theorem sw_coupled_well_balanced {N : ℕ} (hN : 1 ≤ N)
    {g dx dt ε ε₁ : ℝ} (hg : 0 < g) (hdx : 0 < dx) (hdt : 0 ≤ dt) (hε₁ : 0 < ε₁)
    (G : ReconstructedGridStates 3)
    (h_stencil : ℕ → Stencil5 ℝ)
    (E_stencil : ℕ → Stencil5 (Fin 3 → ℝ))
    (Eeq : Fin 3 → ℝ)
    (hEstencil : ∀ j k, E_stencil j k = Eeq)
    (hGC : ∀ j, G.EC j = Eeq)
    (hGW : ∀ j, G.EW j = switchedEquilibriumRecon aiWenoZWest ε ε₁
      (swEigenvecs3 g (h_stencil j 2)) (swEigenvecs3Inv g (h_stencil j 2))
      (h_stencil j) (E_stencil j))
    (hGE : ∀ j, G.EE j = switchedEquilibriumRecon aiWenoZEast ε ε₁
      (swEigenvecs3 g (h_stencil j 2)) (swEigenvecs3Inv g (h_stencil j 2))
      (h_stencil j) (E_stencil j))
    (hGQM : ∀ j, G.EQM j = switchedEquilibriumRecon aiWenoZQuarterMinus ε ε₁
      (swEigenvecs3 g (h_stencil j 2)) (swEigenvecs3Inv g (h_stencil j 2))
      (h_stencil j) (E_stencil j))
    (hGQP : ∀ j, G.EQP j = switchedEquilibriumRecon aiWenoZQuarterPlus ε ε₁
      (swEigenvecs3 g (h_stencil j 2)) (swEigenvecs3Inv g (h_stencil j 2))
      (h_stencil j) (E_stencil j))
    (hE_raw hW_raw : ℕ → ℝ)
    (hh_raw : ∀ j, hE_raw j = hW_raw j)
    (UhatE UhatW : ℕ → Fin 3 → ℝ)
    (hUhatE : ∀ j, UhatE j =
      ![(clampInterfaceHeights (hE_raw j) (hW_raw j)).1, G.EE j 0,
        sharedBathymetry (G.UE j 2) (G.UW (j + 1) 2)])
    (hUhatW : ∀ j, UhatW (j + 1) =
      ![(clampInterfaceHeights (hE_raw j) (hW_raw j)).2, G.EW (j + 1) 0,
        sharedBathymetry (G.UE j 2) (G.UW (j + 1) 2)])
    (aPlus aMinus : ℕ → ℝ)
    (ha : ∀ j, aPlus j - aMinus j ≠ 0)
    (Kh_op Kq_op : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    {h_eq q_eq : Fin (N + 2) → ℝ}
    (hh_pos : ∀ j : Fin (N + 2), 0 < h_eq j)
    (hKh_eq : ∀ j : Fin (N + 2), Kh_op h_eq j = periodicSWFlux5 g dx G UhatE UhatW aPlus aMinus j 0)
    (hKq_eq : ∀ j : Fin (N + 2), Kq_op q_eq j = periodicSWFlux5 g dx G UhatE UhatW aPlus aMinus j 1)
    {r M : ℕ} (η : Fin (r + 1) → ℝ) (θ : Fin (r + 1) → Fin (r + 1) → ℝ)
    {c : ℕ → Fin (r + 1) → Fin (N + 2) → ℝ}
    (hhist : IsMPDeCStageHistory (fluxGlobalizationPDS N dx hdx Kh_op) θ dt h_eq M c) :
    (∀ j : Fin (N + 2), periodicSWFlux5 g dx G UhatE UhatW aPlus aMinus j = swFlux g (G.UE 0)) ∧
    (∀ m ≤ M, ∀ l : Fin (r + 1), c m l = h_eq) ∧
    (∀ m ≤ M, ∀ l : Fin (r + 1), ∀ j : Fin (N + 2), 0 < c m l j) ∧
    IsDecIteration (fun q j ↦ -(1 / dx) * (Kq_op q j - Kq_op q (j - 1))) η θ dt q_eq
      (fun _ _ ↦ q_eq) := by
  obtain ⟨_, hK5, _⟩ := sw_aweno5_pccu_well_balanced hg hε₁ G h_stencil E_stencil Eeq
    hEstencil hGC hGW hGE hGQM hGQP hE_raw hW_raw hh_raw UhatE UhatW hUhatE hUhatW aPlus aMinus ha
  have hflux : ∀ j : Fin (N + 2),
      periodicSWFlux5 g dx G UhatE UhatW aPlus aMinus j = swFlux g (G.UE 0) :=
    fun j ↦ hK5 j.val
  have hKh_const : ∀ j : Fin (N + 2), Kh_op h_eq j = swFlux g (G.UE 0) 0 := fun j ↦ by
    rw [hKh_eq j, hflux j]
  have hKq_const : ∀ j : Fin (N + 2), Kq_op q_eq j = swFlux g (G.UE 0) 1 := fun j ↦ by
    rw [hKq_eq j, hflux j]
  obtain ⟨hwb_h, _⟩ :=
    mpdec_well_balanced_of_semi_discrete_wb hN hdx hdt Kh_op θ hh_pos hKh_const hhist
  have hall_pos :=
    mpdec_unconditional_positivity_and_conservation hN hdx hdt Kh_op θ hh_pos hhist
  obtain ⟨_, hwb_q⟩ :=
    dec_momentum_well_balanced_of_semi_discrete_wb dx Kq_op η θ dt hKq_const
  exact ⟨hflux, hwb_h, fun m hm l ↦ (hall_pos m hm l).1, hwb_q⟩

/-- **Unconditional Positivity and Discrete Mass Conservation for Shallow Water mPDeC**:
For any grid spacing `0 < dx`, arbitrary time step `0 ≤ dt`, any semi-discrete mass flux
operator `Kh_op`, and strictly positive initial cell depths `∀ j, 0 < h0 j`, every mPDeC
stage `c m l` remains strictly positive (`0 < c m l j`) and conserves total discrete water
mass (`∑ j, c m l j = ∑ j, h0 j`). -/
theorem sw_coupled_unconditional_positivity_and_conservation {N : ℕ} (hN : 1 ≤ N)
    {dx dt : ℝ} (hdx : 0 < dx) (hdt : 0 ≤ dt)
    (Kh_op : (Fin (N + 2) → ℝ) → Fin (N + 2) → ℝ)
    {h0 : Fin (N + 2) → ℝ} (hh0 : ∀ j : Fin (N + 2), 0 < h0 j)
    {r M : ℕ} (θ : Fin (r + 1) → Fin (r + 1) → ℝ)
    {c : ℕ → Fin (r + 1) → Fin (N + 2) → ℝ}
    (hhist : IsMPDeCStageHistory (fluxGlobalizationPDS N dx hdx Kh_op) θ dt h0 M c) :
    (∀ m ≤ M, ∀ l : Fin (r + 1), ∀ j : Fin (N + 2), 0 < c m l j) ∧
    (∀ m ≤ M, ∀ l : Fin (r + 1), ∑ j : Fin (N + 2), c m l j = ∑ j : Fin (N + 2), h0 j) := by
  have hall := mpdec_unconditional_positivity_and_conservation hN hdx hdt Kh_op θ hh0 hhist
  exact ⟨fun m hm l ↦ (hall m hm l).1, fun m hm l ↦ (hall m hm l).2⟩

/-- **Non-Vacuity Witness on Non-Flat Bathymetry**:
There exists a non-constant bathymetry profile `Z(0) ≠ Z(1)` and a spatially varying positive
water depth `h_eq(0) ≠ h_eq(1)` (`h_eq(j) > 0` everywhere) with discharge `q = 0` whose
equilibrium variables `swEqVars 9.812 ![h_eq j, 0, Z j]` are constant across all cells,
satisfying the joint well-balancedness hypotheses. -/
theorem exists_nontrivial_sw_equilibrium_witness :
    ∃ (Z h_eq : ℕ → ℝ),
      Z 0 ≠ Z 1 ∧
      h_eq 0 ≠ h_eq 1 ∧
      (∀ j, 0 < h_eq j) ∧
      (∀ j, swEqVars 9.812 ![h_eq j, 0, Z j] = ![0, 9.812 * 2, 0]) := by
  refine ⟨fun j ↦ if j = 0 then 0 else (1 / 2 : ℝ),
    fun j ↦ if j = 0 then 2 else (3 / 2 : ℝ), ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · intro j
    dsimp only
    split_ifs <;> norm_num
  · intro j
    ext i
    fin_cases i
    · simp
    · change swEqVars 9.812 _ 1 = ![0, 9.812 * 2, 0] 1
      rw [swEqVars_one, swEnergy_def]
      dsimp only
      split_ifs <;> norm_num
    · simp

end CoupledShallowWater

section NumericalBenchmarks

/-! ### Section 5 Analytical & Discrete Benchmark Verifications -/

/-- Example 1 initial water depth `h(x, 0) = 5 + exp(cos(2πx))` (line 1171). -/
noncomputable def ex1InitialHeight (x : ℝ) : ℝ :=
  5 + Real.exp (Real.cos (2 * Real.pi * x))

/-- Example 1 initial discharge `q(x, 0) = sin(cos(2πx))` (line 1172). -/
noncomputable def ex1InitialDischarge (x : ℝ) : ℝ :=
  Real.sin (Real.cos (2 * Real.pi * x))

/-- Example 1 smooth periodic bottom topography `Z(x) = sin^2(πx)` (line 1173). -/
noncomputable def ex1Bathymetry (x : ℝ) : ℝ :=
  (Real.sin (Real.pi * x)) ^ 2

/-- Strict positivity of Example 1 initial water depth (`h(x, 0) > 5 > 0`) for all `x ∈ ℝ`. -/
theorem ex1InitialHeight_pos (x : ℝ) : 0 < ex1InitialHeight x := by
  have hexp : 0 < Real.exp (Real.cos (2 * Real.pi * x)) := Real.exp_pos _
  linarith [show ex1InitialHeight x = 5 + Real.exp (Real.cos (2 * Real.pi * x)) from rfl]

/-- Example 2 continuous parabolic bump bathymetry `Z(x)` (`e:Zbump`, line 1210):
`0.2 - 0.05 (x - 10)^2` on `[8, 12]` and `0` otherwise. -/
noncomputable def ex2BumpBathymetry (x : ℝ) : ℝ :=
  if 8 ≤ x ∧ x ≤ 12 then 0.2 - 0.05 * (x - 10) ^ 2 else 0

theorem ex2BumpBathymetry_nonneg (x : ℝ) : 0 ≤ ex2BumpBathymetry x := by
  unfold ex2BumpBathymetry
  split_ifs with hx
  · nlinarith [hx.1, hx.2]
  · exact le_rfl

theorem ex2BumpBathymetry_peak : ex2BumpBathymetry 10 = 0.2 := by
  unfold ex2BumpBathymetry
  norm_num

theorem ex2BumpBathymetry_right_boundary : ex2BumpBathymetry 25 = 0 := by
  unfold ex2BumpBathymetry
  norm_num

/-- Example 2(a) subcritical flow energy identity (`e:subICs`, line 1221):
with `g = 9.812`, `q = 4.42`, `h(25) = 2`, and `Z(25) = 0`, `E = 22.06605`. -/
theorem ex2Subcritical_energy_exact :
    swEnergy 9.812 2 4.42 (ex2BumpBathymetry 25) = 22.06605 := by
  rw [ex2BumpBathymetry_right_boundary, swEnergy_def]
  norm_num

/-- Example 2(b) transcritical flow critical energy identity (`e:transICs`, line 1229):
at the bump peak `Z(10) = 0.2` with `q = 1.53` and `0 < g`, the specific energy at critical
depth `swCriticalDepth g 1.53` equals `swCriticalEnergy g 1.53 0.2`. -/
theorem ex2Transcritical_energy_exact {g : ℝ} (hg : 0 < g) :
    swEnergy g (swCriticalDepth g 1.53) 1.53 (ex2BumpBathymetry 10) =
      swCriticalEnergy g 1.53 0.2 := by
  rw [swEnergy_criticalDepth_eq _ hg (by norm_num), ex2BumpBathymetry_peak]

/-- Example 2(c) supercritical flow energy identity (`e:superICs`, line 1237):
with `g = 9.812`, `q = 24`, `h(25) = 2`, and `Z(25) = 0`, `E = 91.624`. -/
theorem ex2Supercritical_energy_exact :
    swEnergy 9.812 2 24 (ex2BumpBathymetry 25) = 91.624 := by
  rw [ex2BumpBathymetry_right_boundary, swEnergy_def]
  norm_num

/-- Example 4 two-hump bottom topography (`e:Z2bump`, line 1372). -/
noncomputable def ex4TwoHumpBathymetry (x : ℝ) : ℝ :=
  if 6 ≤ x ∧ x ≤ 8 then 0.2 - 0.05 * (x - 7) ^ 2
  else if 15 ≤ x ∧ x ≤ 19 then 0.48 - 0.12 * (x - 17) ^ 2
  else 0

/-- Example 4 wet/dry lake-at-rest equilibrium height `h_eq(x) = max(0, 0.4 - Z(x))` (`e:LaR`,
line 1369). -/
noncomputable def ex4LakeAtRestHeight (x : ℝ) : ℝ :=
  max 0 (0.4 - ex4TwoHumpBathymetry x)

theorem ex4LakeAtRestHeight_nonneg (x : ℝ) : 0 ≤ ex4LakeAtRestHeight x :=
  le_max_left _ _

/-- Example 4 dry crest: at `x = 17`, the second hump reaches `Z(17) = 0.48 > 0.4`, so the
lake-at-rest depth vanishes (`h_eq(17) = 0`). -/
theorem ex4LakeAtRest_dry_crest :
    ex4TwoHumpBathymetry 17 = 0.48 ∧ ex4LakeAtRestHeight 17 = 0 := by
  unfold ex4LakeAtRestHeight ex4TwoHumpBathymetry
  constructor <;> norm_num

/-- Example 4 wet region: over the submerged first hump (`x = 7`, `Z(7) = 0.2`), the water depth is
strictly positive (`h_eq(7) = 0.2 > 0`) and the equilibrium energy equals `0.4 * g`. -/
theorem ex4LakeAtRest_wet_energy (g : ℝ) :
    ex4LakeAtRestHeight 7 = 0.2 ∧
      swEnergy g (ex4LakeAtRestHeight 7) 0 (ex4TwoHumpBathymetry 7) = 0.4 * g := by
  have hZ : ex4TwoHumpBathymetry 7 = 0.2 := by
    unfold ex4TwoHumpBathymetry; norm_num
  have hh : ex4LakeAtRestHeight 7 = 0.2 := by
    unfold ex4LakeAtRestHeight; rw [hZ]; norm_num
  refine ⟨hh, ?_⟩
  rw [hh, hZ, swEnergy_def]
  ring

/-- Example 6 discontinuous rectangular bottom topography (`e:h_rp`, line 1458). -/
noncomputable def ex6RectBathymetry (x : ℝ) : ℝ :=
  if 3 ≤ x ∧ x ≤ 7 then 8 else 0

/-- Example 7 wet/dry Riemann initial water height (line 1495). -/
noncomputable def ex7RiemannHeight (x : ℝ) : ℝ :=
  if x < 5 then 2 else 0

/-- Example 7 wet/dry Riemann initial discharge (line 1499). -/
noncomputable def ex7RiemannDischarge (x : ℝ) : ℝ :=
  if x < 5 then 24 else 0

theorem ex7RiemannHeight_nonneg (x : ℝ) : 0 ≤ ex7RiemannHeight x := by
  unfold ex7RiemannHeight
  split_ifs <;> norm_num

end NumericalBenchmarks

end Papers.arxiv_2610_21857
