module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Moujaes, Dmitri Kuzmin, and
   Christian Bäumer, "Realizability-preserving finite element discretizations of the M_1 model
   for dose calculation in proton therapy", arXiv:2603.10632,
   https://arxiv.org/abs/2603.10632. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2603_10632.DoseCalculation
public import Papers.arxiv_2603_10632.MonolithicConvexLimiting
public import Papers.arxiv_2603_10632.TensorBoxQ1Mesh

/-!
# End-to-End Concrete Proton Therapy Strang-MCL Benchmarks

Joint intended-domain instantiation and end-to-end realizability and dose positivity theorems
combining the concrete 1D `P¹` water-phantom mesh, 2D `Q¹` double-beam water-phantom mesh, and 3D
`Q¹` heterogeneous multi-material patient slab mesh (`muscle`, `bone`, `lung`, `water`) with
Bragg--Kleeman stopping powers, Rossi scattering powers, Gaussian proton beam inflow boundary
conditions, realizable initial conditions at `E_{\max}`, constructive CFL-compliant multi-step
energy grids, concrete assembled Strang-MCL trajectories (`lumpedMCLBarState` and
`consistentMCLBarState`), and strictly positive finite element dose reconstructions evaluated on
the stepped Strang-MCL trajectories.

## Main declarations

* `lumpedScatteringMass_q1_pos`, `cflTimeStep_conformingMesh_satisfies_cfl`, `q1CflTimeStep`,
  `q1CflTimeStep_satisfies_cfl`, `cflStepCount`, `uniformEnergyGrid`,
  `cflStepCount_uniformEnergyGrid_props`, `braggKleemanStoppingPower_antitone_on_Ioi`,
  `endToEnd_1d_water_strangMCL_and_dose`, `endToEnd_2d_doubleBeam_water_strangMCL`,
  `endToEnd_3d_patientSlab_strangMCL_and_dose`.

## Source correspondence

* `M1Dose_MCL.tex` (`\label{sec:examples}`, Section 4.1 62 MeV
  water phantom, Section 4.2 65 MeV multi-material patient phantom, and Section 4.3 62 MeV
  double-beam water phantom, lines 750–914 of `arXiv:2603.10632`).

## Formalization Notes

None.
-/

public section

noncomputable section

open FiniteElement MeasureTheory Real Set
open scoped BigOperators

namespace Papers.arxiv_2603_10632

/-! ### 1. Lumped Scattering Mass Positivity and Constructive CFL Energy Grids -/

/-- For any conforming Lagrange basis on a compact box `q1BoxDomain a b` and any material
assignment `mat` with bounded scattering power at energy `E > 0`, the lumped scattering mass
`m_i^T` is strictly positive at every node `i`. -/
theorem lumpedScatteringMass_q1_pos {d : ℕ} {M : Fin d → ℕ} {a b : Fin d → ℝ}
    {y : (k : Fin d) → Fin (M k + 2) → ℝ}
    (hy : ∀ k, Order.IsStrictIntervalSubdivision (y k) (a k) (b k))
    (mat : EuclideanSpace ℝ (Fin d) → MaterialParams) {E : ℝ} (hE : 0 < E)
    (hT_meas : AEStronglyMeasurable (fun x ↦ slabScatteringPower mat x E)
      (volume.restrict (q1BoxDomain a b)))
    (hT_bdd : ∃ C : ℝ, ∀ᵐ x ∂volume.restrict (q1BoxDomain a b),
      |slabScatteringPower mat x E| ≤ C)
    (i : Fin (q1NumNodes M)) :
    0 < lumpedScatteringMass (q1BoxDomain a b) (fun x ↦ slabScatteringPower mat x E)
      (q1Basis y) i := by
  have := isConformingLagrangeBasis_q1 hy
  exact lumpedScatteringMass_pos (nodes := q1Nodes y) (gradφ := q1Grad y) hT_meas hT_bdd
    (Filter.Eventually.of_forall fun x ↦ slabScatteringPower_pos mat x hE) i

/-- On any conforming Lagrange mesh with `N + 1` nodes, nonempty punctured stencils, strictly
positive off-diagonal GLF viscosities, and positive nodal stopping powers `S_i > 0`, the explicit
CFL time step `cflTimeStep cfl waveRate` (`0 < cfl ≤ 1`) is strictly positive and satisfies the
CFL condition `(2 ΔE / (m_i S_i)) ∑_{j ∈ \mathcal{N}_i^*} d_{ij} ≤ 1` at every node. -/
theorem cflTimeStep_conformingMesh_satisfies_cfl {d N : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))} {nodes : Fin (N + 1) → EuclideanSpace ℝ (Fin d)}
    {φ : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradφ : Fin (N + 1) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsConformingLagrangeBasis D nodes φ gradφ]
    (hpunc : ∀ i : Fin (N + 1), (puncturedStencil φ i).Nonempty)
    (hd_pos : ∀ i : Fin (N + 1), ∀ j ∈ puncturedStencil φ i,
      0 < graphViscosity 1 D φ gradφ i j)
    {S : Fin (N + 1) → ℝ} (hS : ∀ i, 0 < S i)
    {cfl : ℝ} (hcfl0 : 0 < cfl) (hcfl1 : cfl ≤ 1) :
    let waveRate : Fin (N + 1) → ℝ := fun i ↦
      (2 / (lumpedMass D φ i * S i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j
    let ΔE := cflTimeStep cfl waveRate
    0 < ΔE ∧
      ∀ i : Fin (N + 1),
        (2 * ΔE / (lumpedMass D φ i * S i)) *
          ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j ≤ 1 := by
  intro waveRate ΔE
  have hmax_pos : 0 < Finset.univ.sup' Finset.univ_nonempty waveRate := by
    have h0 : 0 < waveRate 0 := by
      dsimp [waveRate]
      have hm0 : 0 < lumpedMass D φ 0 := lumpedMass_pos (D := D) (nodes := nodes) (φ := φ)
        (gradφ := gradφ) 0
      have hsum_pos : 0 < ∑ j ∈ puncturedStencil φ 0, graphViscosity 1 D φ gradφ 0 j :=
        Finset.sum_pos (fun j hj ↦ hd_pos 0 j hj) (hpunc 0)
      exact mul_pos (div_pos (by norm_num) (mul_pos hm0 (hS 0))) hsum_pos
    exact lt_of_lt_of_le h0 (Finset.le_sup' waveRate (Finset.mem_univ 0))
  obtain ⟨hΔE_pos, hcfl_all⟩ := cflTimeStep_satisfies_cfl hcfl0 hcfl1 hmax_pos
  refine ⟨hΔE_pos, fun i ↦ ?_⟩
  have hi := hcfl_all i
  dsimp [waveRate] at hi
  have heq :
      (2 * ΔE / (lumpedMass D φ i * S i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j =
      ΔE * ((2 / (lumpedMass D φ i * S i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j) := by ring
  rw [heq]
  exact hi

/-- Explicit CFL energy step `\Delta E = \mathrm{CFL} / \max_i \lambda_i` on a `d`-dimensional
`Q¹` mesh (`Fin (q1NumNodes M)`). -/
def q1CflTimeStep {d : ℕ} {M : Fin d → ℕ} (cfl : ℝ)
    (waveRate : Fin (q1NumNodes M) → ℝ) : ℝ :=
  cfl / Finset.univ.sup' ⟨q1IndexEquiv M (fun _ ↦ 0), Finset.mem_univ _⟩ waveRate

theorem q1CflTimeStep_def {d : ℕ} {M : Fin d → ℕ} (cfl : ℝ)
    (waveRate : Fin (q1NumNodes M) → ℝ) :
    q1CflTimeStep cfl waveRate =
      cfl / Finset.univ.sup' ⟨q1IndexEquiv M (fun _ ↦ 0), Finset.mem_univ _⟩ waveRate := by rfl

/-- Positivity and nodal CFL bound for `q1CflTimeStep` on any `Q¹` conforming mesh. -/
theorem q1CflTimeStep_satisfies_cfl {d : ℕ} {M : Fin d → ℕ}
    {D : Set (EuclideanSpace ℝ (Fin d))}
    {nodes : Fin (q1NumNodes M) → EuclideanSpace ℝ (Fin d)}
    {φ : Fin (q1NumNodes M) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradφ : Fin (q1NumNodes M) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    [IsConformingLagrangeBasis D nodes φ gradφ]
    (hpunc : ∀ i : Fin (q1NumNodes M), (puncturedStencil φ i).Nonempty)
    (hd_pos : ∀ i : Fin (q1NumNodes M), ∀ j ∈ puncturedStencil φ i,
      0 < graphViscosity 1 D φ gradφ i j)
    {S : Fin (q1NumNodes M) → ℝ} (hS : ∀ i, 0 < S i)
    {cfl : ℝ} (hcfl0 : 0 < cfl) (hcfl1 : cfl ≤ 1) :
    let waveRate : Fin (q1NumNodes M) → ℝ := fun i ↦
      (2 / (lumpedMass D φ i * S i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j
    let ΔE := q1CflTimeStep cfl waveRate
    0 < ΔE ∧
      ∀ i : Fin (q1NumNodes M),
        (2 * ΔE / (lumpedMass D φ i * S i)) *
          ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j ≤ 1 := by
  intro waveRate ΔE
  let i₀ : Fin (q1NumNodes M) := q1IndexEquiv M (fun _ ↦ 0)
  have hne : (Finset.univ : Finset (Fin (q1NumNodes M))).Nonempty := ⟨i₀, Finset.mem_univ i₀⟩
  set maxRate := Finset.univ.sup' hne waveRate
  have hmax_pos : 0 < maxRate := by
    have h0 : 0 < waveRate i₀ := by
      dsimp [waveRate]
      exact mul_pos
        (div_pos (by norm_num) (mul_pos (lumpedMass_pos (D := D) (nodes := nodes) (φ := φ)
          (gradφ := gradφ) i₀) (hS i₀)))
        (Finset.sum_pos (fun j hj ↦ hd_pos i₀ j hj) (hpunc i₀))
    exact lt_of_lt_of_le h0 (Finset.le_sup' waveRate (Finset.mem_univ i₀))
  refine ⟨div_pos hcfl0 hmax_pos, fun i ↦ ?_⟩
  have hle : waveRate i ≤ maxRate := Finset.le_sup' waveRate (Finset.mem_univ i)
  have hwnn : 0 ≤ waveRate i := by
    dsimp [waveRate]
    exact mul_nonneg
      (div_nonneg (by norm_num) (mul_pos (lumpedMass_pos (D := D) (nodes := nodes) (φ := φ)
        (gradφ := gradφ) i) (hS i)).le)
      (Finset.sum_nonneg fun j hj ↦ (hd_pos i j hj).le)
  have heq :
      (2 * ΔE / (lumpedMass D φ i * S i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j =
      (cfl * waveRate i) / maxRate := by
    dsimp [ΔE, maxRate, waveRate]; rw [q1CflTimeStep_def]; ring
  rw [heq, div_le_one hmax_pos]
  calc cfl * waveRate i ≤ 1 * waveRate i := mul_le_mul_of_nonneg_right hcfl1 hwnn
    _ = waveRate i := one_mul _
    _ ≤ maxRate := hle

/-- Antitonicity of `braggKleemanStoppingPower` on `(0, ∞)` when `1 ≤ p` (`0 < E₁ ≤ E₂` implies
`S(E₂) ≤ S(E₁)`). -/
theorem braggKleemanStoppingPower_antitone_on_Ioi {β p E₁ E₂ : ℝ}
    (hβ : 0 < β) (hp1 : 1 ≤ p) (hE₁ : 0 < E₁) (hle : E₁ ≤ E₂) :
    braggKleemanStoppingPower β p E₂ ≤ braggKleemanStoppingPower β p E₁ := by
  rw [braggKleemanStoppingPower_def, braggKleemanStoppingPower_def]
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos hE₁ hle (by linarith))
    (one_div_pos.mpr (mul_pos hβ (by linarith))).le

/-- Constructive backward energy step count
`N = ⌊(E_{\max} - E_{\min}) / \Delta E_{\mathrm{CFL}}⌋ + 1`. -/
def cflStepCount (E_min E_max ΔE_cfl : ℝ) : ℕ :=
  Nat.floor ((E_max - E_min) / ΔE_cfl) + 1

theorem cflStepCount_def (E_min E_max ΔE_cfl : ℝ) :
    cflStepCount E_min E_max ΔE_cfl = Nat.floor ((E_max - E_min) / ΔE_cfl) + 1 := by rfl

/-- Uniform ascending energy grid `E_k = E_{\min} + (k / N) (E_{\max} - E_{\min})`
(`k : Fin (N + 1)`). -/
def uniformEnergyGrid (E_min E_max : ℝ) (N : ℕ) (k : Fin (N + 1)) : ℝ :=
  E_min + ((k.val : ℝ) / (N : ℝ)) * (E_max - E_min)

theorem uniformEnergyGrid_def (E_min E_max : ℝ) (N : ℕ) (k : Fin (N + 1)) :
    uniformEnergyGrid E_min E_max N k =
      E_min + ((k.val : ℝ) / (N : ℝ)) * (E_max - E_min) := by rfl

/-- Structural and CFL step-size bounds for `(cflStepCount, uniformEnergyGrid)`: endpoints
`E_0 = E_{\min}` and `E_N = E_{\max}`, strict monotonicity, range bounds `E_{\min} ≤ E_k ≤
E_{\max}`, and uniform step bound `0 < E_{n+1} - E_n ≤ \Delta E_{\mathrm{CFL}}`. -/
theorem cflStepCount_uniformEnergyGrid_props {E_min E_max ΔE_cfl : ℝ}
    (hE_lt : E_min < E_max) (hΔE : 0 < ΔE_cfl) :
    let N := cflStepCount E_min E_max ΔE_cfl
    let E := uniformEnergyGrid E_min E_max N
    0 < N ∧
      E 0 = E_min ∧
      E (Fin.last N) = E_max ∧
      StrictMono E ∧
      (∀ k : Fin (N + 1), E_min ≤ E k ∧ E k ≤ E_max) ∧
      (∀ n : Fin N, 0 < E n.succ - E n.castSucc ∧ E n.succ - E n.castSucc ≤ ΔE_cfl) := by
  intro N E
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_rpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hE0 : E 0 = E_min := by simp [E, uniformEnergyGrid]
  have hElast : E (Fin.last N) = E_max := by
    dsimp [E, uniformEnergyGrid]
    rw [div_self hN_rpos.ne', one_mul, add_sub_cancel]
  have hstep_eq : ∀ n : Fin N, E n.succ - E n.castSucc = (E_max - E_min) / (N : ℝ) := fun n ↦ by
    dsimp [E, uniformEnergyGrid]
    push_cast
    field_simp [hN_rpos.ne']
    ring
  have hstep_pos : 0 < (E_max - E_min) / (N : ℝ) := div_pos (sub_pos.mpr hE_lt) hN_rpos
  have hstep_le : (E_max - E_min) / (N : ℝ) ≤ ΔE_cfl := by
    have hlt : (E_max - E_min) / ΔE_cfl < (N : ℝ) := by
      dsimp [N, cflStepCount]
      exact_mod_cast Nat.lt_floor_add_one ((E_max - E_min) / ΔE_cfl)
    rw [div_le_iff₀ hN_rpos]
    linarith [(div_lt_iff₀ hΔE).mp hlt]
  have hmono : StrictMono E := Fin.strictMono_iff_lt_succ.mpr fun n ↦
    sub_pos.mp (by rw [hstep_eq n]; exact hstep_pos)
  refine ⟨hN_pos, hE0, hElast, hmono, fun k ↦ ?_, fun n ↦ ?_⟩
  · exact ⟨hE0 ▸ hmono.monotone (Fin.zero_le k), hElast ▸ hmono.monotone (Fin.le_last k)⟩
  · rw [hstep_eq n]; exact ⟨hstep_pos, hstep_le⟩

private lemma cfl_bound_of_step_le_and_S_ge {ΔE ΔE_cfl m_i S_max_i S_i dSum_i : ℝ}
    (hm : 0 < m_i) (hSmax : 0 < S_max_i) (hS_ge : S_max_i ≤ S_i)
    (hΔE0 : 0 ≤ ΔE) (hΔE_le : ΔE ≤ ΔE_cfl) (hdSum : 0 ≤ dSum_i)
    (hcfl_max : (2 * ΔE_cfl / (m_i * S_max_i)) * dSum_i ≤ 1) :
    (2 * ΔE / (m_i * S_i)) * dSum_i ≤ 1 := by
  have hS : 0 < S_i := hSmax.trans_le hS_ge
  have hfrac : 2 * ΔE / (m_i * S_i) ≤ 2 * ΔE_cfl / (m_i * S_max_i) := by
    rw [div_le_div_iff₀ (mul_pos hm hS) (mul_pos hm hSmax)]
    exact mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hS_ge hm.le)
      (mul_nonneg hm.le hSmax.le) (by linarith)
  exact (mul_le_mul_of_nonneg_right hfrac hdSum).trans hcfl_max

/-! ### 2. End-to-End 1D, 2D, and 3D Concrete Benchmark Theorems -/

/-- End-to-end 1D 62 MeV water-phantom benchmark theorem on `[0, 4] cm` (`CFL = 0.5`):
1. the `P¹` mesh forms a conforming Lagrange basis with positive definite consistent `massMatrix`
   and positive off-diagonal GLF viscosities,
2. the Gaussian beam inflow state and initial condition at `E_{\max} = 1.1 × 62 MeV` belong to
   `\mathcal{R}_1`,
3. both the assembled consistent-mass (`consistentMCLBarState`) Heun Strang-MCL update and the
   multi-step assembled lumped-mass (`lumpedMCLBarState`) Strang-MCL trajectory `traj` across the
   constructive CFL energy grid `E` from `E_{\max}` down to `E_{\min} = 10^{-5} MeV` preserve
   nodal realizability at every discrete energy level,
4. the finite element dose reconstruction `D_h(x)` evaluated on the stepped Strang-MCL trajectory
   `(fun k ↦ (traj k i).1)` is strictly positive everywhere on `[0, 4]`, and
5. the 1D collimated CSD characteristic PDE solution `analyticalCollimatedFluence` has dose
   integral equal to Eq. (37) (`analyticalRefDose`), which is strictly positive for all `x ≥ 0`. -/
theorem endToEnd_1d_water_strangMCL_and_dose :
    let y := FreeKnotSpline.uniformKnots 0 4 1
    let D := p1Domain 0 4
    let φ := p1MeshBasis y
    let gradφ := p1Grad y
    let E₀ : ℝ := 62
    let E_max : ℝ := 1.1 * E₀
    let E_min : ℝ := (10 : ℝ) ^ (-(5 : ℤ))
    let S_max : Fin 3 → ℝ := fun _ ↦
      braggKleemanStoppingPower waterMaterial.beta waterMaterial.exponent E_max
    let waveRate : Fin 3 → ℝ := fun i ↦
      (2 / (lumpedMass D φ i * S_max i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j
    let ΔE_cfl := cflTimeStep (1 / 2) waveRate
    let N := cflStepCount E_min E_max ΔE_cfl
    let E := uniformEnergyGrid E_min E_max N
    let S_step : Fin N → Fin 3 → ℝ := fun n _ ↦
      braggKleemanStoppingPower waterMaterial.beta waterMaterial.exponent (E n.succ)
    let uIn := beamInflowState (d := 0) beamCollimationDefault (1.21 * 10 ^ 9) E₀ (0.01 * E₀)
      (fun _ ↦ 0) (fun _ ↦ 0.3) (EuclideanSpace.single 0 1) (p1Nodes y 0) E₀
    let Su_max : Fin 3 → M1State 1 := fun i ↦ (S_max i) • initialFluenceState 1
    let traj := strangMCLTrajectory D φ gradφ E S_step (fun _ _ ↦ 0)
      (fun _ _ ↦ 0) (fun _ _ ↦ 0) Su_max
    let gIn : ℝ → ℝ := fun e ↦ (1.21 * 10 ^ 9) * gaussian1D E₀ (0.01 * E₀) e
    IsConformingLagrangeBasis D (p1Nodes y) φ gradφ ∧
      (massMatrix D φ).PosDef ∧
      IsRealizable uIn ∧
      (∀ k : Fin (N + 1), ∀ i : Fin 3, IsRealizable (traj k i)) ∧
      (∀ i : Fin 3,
        IsRealizable (strangStep (lumpedMass D φ) (fun _ ↦ 0) (fun _ ↦ 0)
          (heunTransportStep (consistentEulerMCLStage ΔE_cfl D (fun _ ↦ 0) φ gradφ S_max))
          Su_max i)) ∧
      (∀ x ∈ D,
        0 < discreteFEMDose
          (fun i ↦ discreteNodalDose waterMaterial.density
            (residualStoppingPower waterMaterial.beta waterMaterial.exponent E_min)
            (braggKleemanStoppingPower waterMaterial.beta waterMaterial.exponent E_min)
            E (fun k ↦ (traj k i).1))
          φ x) ∧
      (∀ x ≥ 0,
        (1 / waterMaterial.density) *
          (∫ e in (0 : ℝ)..E_max,
            braggKleemanStoppingPower waterMaterial.beta waterMaterial.exponent e *
              analyticalCollimatedFluence waterMaterial.beta waterMaterial.exponent gIn x e) =
          analyticalRefDose waterMaterial.beta waterMaterial.exponent waterMaterial.density
            E_max gIn x ∧
          0 < analyticalRefDose waterMaterial.beta waterMaterial.exponent waterMaterial.density
            E_max gIn x) := by
  intro y D φ gradφ E₀ E_max E_min S_max waveRate ΔE_cfl N E S_step uIn Su_max traj gIn
  obtain ⟨hB, hpunc, hd_pos⟩ := exists_p1_benchmark_witness
  have hy : Order.IsStrictIntervalSubdivision y 0 4 := by
    dsimp [y]; exact FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots (by norm_num) 1
  have hE_min_pos : 0 < E_min := by dsimp [E_min]; positivity
  have hE_lt : E_min < E_max := by dsimp [E_min, E_max, E₀]; norm_num
  have hE_max_pos : 0 < E_max := hE_min_pos.trans hE_lt
  have hS_max_pos : ∀ i : Fin 3, 0 < S_max i := fun _ ↦
    braggKleemanStoppingPower_pos waterMaterial.beta_pos
      (by linarith [waterMaterial.exponent_mem.1]) hE_max_pos
  obtain ⟨hΔE_pos, hcfl_max⟩ :=
    cflTimeStep_conformingMesh_satisfies_cfl (nodes := p1Nodes y) (cfl := 1 / 2) hpunc hd_pos
      hS_max_pos (by norm_num) (by norm_num)
  obtain ⟨_, hE0, _, hE_mono, hE_bds, hE_steps⟩ :=
    cflStepCount_uniformEnergyGrid_props hE_lt hΔE_pos
  have huIn_real : IsRealizable uIn := by
    dsimp [uIn]
    refine beamInflowState_mem_realizable abs_beamCollimationDefault_lt_one (by norm_num)
      (by dsimp [E₀]; norm_num) (fun _ _ ↦ by norm_num) ?_ _ _
    simp [EuclideanSpace.single, PiLp.norm_single]
  have hSu_max_real : ∀ i : Fin 3, IsRealizable (Su_max i) := fun i ↦
    (initialFluenceState_mem_realizable 1 (hS_max_pos i)).2
  have hS_step_pos : ∀ n : Fin N, ∀ i : Fin 3, 0 < S_step n i := fun n _ ↦
    braggKleemanStoppingPower_pos waterMaterial.beta_pos
      (by linarith [waterMaterial.exponent_mem.1]) (hE_min_pos.trans_le (hE_bds n.succ).1)
  have hcfl_steps : ∀ n : Fin N, ∀ i : Fin 3,
      (2 * (E n.succ - E n.castSucc) / (lumpedMass D φ i * S_step n i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j ≤ 1 := fun n i ↦
    cfl_bound_of_step_le_and_S_ge
      (lumpedMass_pos (D := D) (nodes := p1Nodes y) (φ := φ) (gradφ := gradφ) i)
      (hS_max_pos i)
      (braggKleemanStoppingPower_antitone_on_Ioi waterMaterial.beta_pos
        waterMaterial.exponent_mem.1 (hE_min_pos.trans_le (hE_bds n.succ).1) (hE_bds n.succ).2)
      (hE_steps n).1.le (hE_steps n).2
      (Finset.sum_nonneg fun j hj ↦ (hd_pos i j hj).le) (hcfl_max i)
  have htraj_real : ∀ k : Fin (N + 1), ∀ i : Fin 3, IsRealizable (traj k i) := fun k i ↦
    strangMCLTrajectory_mem_realizable (nodes := p1Nodes y) hE_mono.monotone hS_step_pos
      (fun _ _ ↦ 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hd_pos hcfl_steps hSu_max_real k i
  have hcons_real : ∀ i : Fin 3,
      IsRealizable (strangStep (lumpedMass D φ) (fun _ ↦ 0) (fun _ ↦ 0)
        (heunTransportStep (consistentEulerMCLStage ΔE_cfl D (fun _ ↦ 0) φ gradφ S_max))
        Su_max i) := fun i ↦
    (strangMCL_step_mem_realizable (nodes := p1Nodes y) hΔE_pos.le (fun _ ↦ 0) hS_max_pos
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hd_pos hcfl_max hSu_max_real i).2.2.2
  refine ⟨hB, posDef_massMatrix_p1 hy, huIn_real, htraj_real, hcons_real, ?_, ?_⟩
  · intro x hx
    refine discreteFEMDose_pos (D := D) (nodes := p1Nodes y) (φ := φ) (gradφ := gradφ)
      (fun i ↦ ?_) hx
    exact discreteNodalDose_pos waterMaterial.density_pos
      (residualStoppingPower_pos waterMaterial.beta_pos hE_min_pos)
      (braggKleemanStoppingPower_pos waterMaterial.beta_pos
        (by linarith [waterMaterial.exponent_mem.1]) hE_min_pos)
      hE_mono (hE0.symm ▸ hE_min_pos)
      (fun k ↦ ((isRealizable_iff _).mp (htraj_real k i)).1)
  · intro x hx
    have hwp : 0 < waterMaterial.exponent := by linarith [waterMaterial.exponent_mem.1]
    have hg_cont : Continuous gIn := by
      dsimp [gIn]; simp_rw [gaussian1D_def]; fun_prop
    refine ⟨dose_integral_analyticalCollimatedFluence_eq_analyticalRefDose
      waterMaterial.beta_pos hwp waterMaterial.density_pos.ne' hx hE_max_pos.le gIn, ?_⟩
    refine analyticalRefDose_pos waterMaterial.beta_pos waterMaterial.exponent_mem.1
      (by rw [waterMaterial_exponent]; norm_num)
      waterMaterial.density_pos hE_max_pos hx hg_cont fun e ↦ ?_
    exact mul_pos (by norm_num) (gaussian1D_pos E₀ (by dsimp [E₀]; norm_num) e)

/-- End-to-end 2D 62 MeV double-beam water-phantom benchmark theorem on `[0, 4] × [0, 4] cm`
(`9` nodes, `CFL = 0.5`):
1. the 2D `Q¹` box mesh forms a conforming Lagrange basis with positive definite consistent
   `massMatrix` and positive off-diagonal GLF viscosities,
2. the merged double-beam state of two orthogonal unit-direction beams belongs to `\mathcal{R}_1`,
3. both the assembled consistent-mass (`consistentMCLBarState`) Heun Strang-MCL update and the
   multi-step assembled lumped-mass (`lumpedMCLBarState`) Strang-MCL trajectory `traj` with Rossi
   scattering preserve nodal realizability across all `9` nodes and all discrete energy levels, and
4. the 2D finite element dose reconstruction evaluated on the stepped Strang-MCL trajectory
   `(fun k ↦ (traj k i).1)` is strictly positive everywhere on `[0, 4] × [0, 4]`. -/
theorem endToEnd_2d_doubleBeam_water_strangMCL :
    let a : Fin 2 → ℝ := ![0, 0]
    let b : Fin 2 → ℝ := ![4, 4]
    let M : Fin 2 → ℕ := ![1, 1]
    let y : (k : Fin 2) → Fin (M k + 2) → ℝ :=
      fun k ↦ FreeKnotSpline.uniformKnots (a k) (b k) (M k)
    let D := q1BoxDomain a b
    let φ := q1Basis y
    let gradφ := q1Grad y
    let E₀ : ℝ := 62
    let E_max : ℝ := 1.1 * E₀
    let E_min : ℝ := (10 : ℝ) ^ (-(5 : ℤ))
    let S_max : Fin (q1NumNodes M) → ℝ := fun _ ↦
      braggKleemanStoppingPower waterMaterial.beta waterMaterial.exponent E_max
    let waveRate : Fin (q1NumNodes M) → ℝ := fun i ↦
      (2 / (lumpedMass D φ i * S_max i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j
    let ΔE_cfl := q1CflTimeStep (1 / 2) waveRate
    let N := cflStepCount E_min E_max ΔE_cfl
    let E := uniformEnergyGrid E_min E_max N
    let S_step : Fin N → Fin (q1NumNodes M) → ℝ := fun n _ ↦
      braggKleemanStoppingPower waterMaterial.beta waterMaterial.exponent (E n.succ)
    let T_step : Fin N → EuclideanSpace ℝ (Fin 2) → ℝ := fun n _ ↦
      rossiScatteringPower waterMaterial.scatteringLength (E n.succ)
    let intRateHalf1 : Fin N → Fin (q1NumNodes M) → ℝ := fun n i ↦
      let E_mid1 := (E n.succ + (E n.castSucc + E n.succ) / 2) / 2
      scatteringMidpointRate
        (lumpedScatteringMass D (fun _ ↦ rossiScatteringPower waterMaterial.scatteringLength E_mid1)
          φ i)
        (braggKleemanStoppingPower waterMaterial.beta waterMaterial.exponent E_mid1)
        ((E n.succ - E n.castSucc) / 2)
    let intRateHalf2 : Fin N → Fin (q1NumNodes M) → ℝ := fun n i ↦
      let E_mid2 := (E n.castSucc + (E n.castSucc + E n.succ) / 2) / 2
      scatteringMidpointRate
        (lumpedScatteringMass D (fun _ ↦ rossiScatteringPower waterMaterial.scatteringLength E_mid2)
          φ i)
        (braggKleemanStoppingPower waterMaterial.beta waterMaterial.exponent E_mid2)
        ((E n.succ - E n.castSucc) / 2)
    let Su_max : Fin (q1NumNodes M) → M1State 2 := fun i ↦ (S_max i) • initialFluenceState 2
    let traj := strangMCLTrajectory D φ gradφ E S_step T_step intRateHalf1 intRateHalf2 Su_max
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    IsConformingLagrangeBasis D (q1Nodes y) φ gradφ ∧
      (massMatrix D φ).PosDef ∧
      IsRealizable (((1 : ℝ), (1 : ℝ) • e₁) + ((1 : ℝ), (1 : ℝ) • e₂)) ∧
      (∀ k : Fin (N + 1), ∀ i : Fin (q1NumNodes M), IsRealizable (traj k i)) ∧
      (∀ i : Fin (q1NumNodes M),
        IsRealizable (strangStep (lumpedMass D φ) (fun _ ↦ 0) (fun _ ↦ 0)
          (heunTransportStep
            (consistentEulerMCLStage ΔE_cfl D
              (fun _ ↦ rossiScatteringPower waterMaterial.scatteringLength E_max) φ gradφ S_max))
          Su_max i)) ∧
      (∀ x ∈ D,
        0 < discreteFEMDose
          (fun i ↦ discreteNodalDose waterMaterial.density
            (residualStoppingPower waterMaterial.beta waterMaterial.exponent E_min)
            (braggKleemanStoppingPower waterMaterial.beta waterMaterial.exponent E_min)
            E (fun k ↦ (traj k i).1))
          φ x) := by
  intro a b M y D φ gradφ E₀ E_max E_min S_max waveRate ΔE_cfl N E S_step T_step
    intRateHalf1 intRateHalf2 Su_max traj e₁ e₂
  obtain ⟨_, hB, hpunc, hd_pos⟩ := exists_q1_2d_benchmark_witness
  have hy : ∀ k : Fin 2, Order.IsStrictIntervalSubdivision (y k) (a k) (b k) := fun k ↦ by
    dsimp [y]; exact FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots
      (by fin_cases k <;> norm_num [a, b]) (M k)
  have hE_min_pos : 0 < E_min := by dsimp [E_min]; positivity
  have hE_lt : E_min < E_max := by dsimp [E_min, E_max, E₀]; norm_num
  have hE_max_pos : 0 < E_max := hE_min_pos.trans hE_lt
  have hS_max_pos : ∀ i : Fin (q1NumNodes M), 0 < S_max i := fun _ ↦
    braggKleemanStoppingPower_pos waterMaterial.beta_pos
      (by linarith [waterMaterial.exponent_mem.1]) hE_max_pos
  obtain ⟨hΔE_pos, hcfl_max⟩ :=
    q1CflTimeStep_satisfies_cfl (nodes := q1Nodes y) (cfl := 1 / 2) hpunc hd_pos
      hS_max_pos (by norm_num) (by norm_num)
  obtain ⟨_, hE0, _, hE_mono, hE_bds, hE_steps⟩ :=
    cflStepCount_uniformEnergyGrid_props hE_lt hΔE_pos
  have horth : inner ℝ e₁ e₂ = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, e₁, e₂, EuclideanSpace.single]
  have hmerge_real : IsRealizable (((1 : ℝ), (1 : ℝ) • e₁) + ((1 : ℝ), (1 : ℝ) • e₂)) :=
    (doubleBeam_moment_merging (d := 2) (ψ₀ := 1) (by norm_num) (e₁ := e₁) (e₂ := e₂)
      (by simp [e₁, EuclideanSpace.single, PiLp.norm_single])
      (by simp [e₂, EuclideanSpace.single, PiLp.norm_single])
      horth).2.2
  have hSu_max_real : ∀ i : Fin (q1NumNodes M), IsRealizable (Su_max i) := fun i ↦
    (initialFluenceState_mem_realizable 2 (hS_max_pos i)).2
  have hS_step_pos : ∀ n : Fin N, ∀ i : Fin (q1NumNodes M), 0 < S_step n i := fun n _ ↦
    braggKleemanStoppingPower_pos waterMaterial.beta_pos
      (by linarith [waterMaterial.exponent_mem.1]) (hE_min_pos.trans_le (hE_bds n.succ).1)
  have hrate1_nn : ∀ n : Fin N, ∀ i : Fin (q1NumNodes M), 0 ≤ intRateHalf1 n i := fun n i ↦ by
    dsimp [intRateHalf1]; rw [scatteringMidpointRate_def]
    have hEc : 0 < E n.castSucc := hE_min_pos.trans_le (hE_bds n.castSucc).1
    have hEs : 0 < E n.succ := hE_min_pos.trans_le (hE_bds n.succ).1
    have hEd : 0 < E n.succ - E n.castSucc := (hE_steps n).1
    have hEmid_pos : 0 < (E n.succ + (E n.castSucc + E n.succ) / 2) / 2 :=
      div_pos (add_pos hEs (div_pos (add_pos hEc hEs) two_pos)) two_pos
    exact mul_nonneg (div_nonneg hEd.le zero_le_two)
      (div_nonneg
        (lumpedScatteringMass_nonneg (D := D) (nodes := q1Nodes y) (φ := φ) (gradφ := gradφ)
          (Filter.Eventually.of_forall fun _ ↦
            (rossiScatteringPower_pos waterMaterial.scatteringLength_pos hEmid_pos).le) i)
        (braggKleemanStoppingPower_pos waterMaterial.beta_pos
          (by linarith [waterMaterial.exponent_mem.1]) hEmid_pos).le)
  have hrate2_nn : ∀ n : Fin N, ∀ i : Fin (q1NumNodes M), 0 ≤ intRateHalf2 n i := fun n i ↦ by
    dsimp [intRateHalf2]; rw [scatteringMidpointRate_def]
    have hEc : 0 < E n.castSucc := hE_min_pos.trans_le (hE_bds n.castSucc).1
    have hEs : 0 < E n.succ := hE_min_pos.trans_le (hE_bds n.succ).1
    have hEd : 0 < E n.succ - E n.castSucc := (hE_steps n).1
    have hEmid_pos : 0 < (E n.castSucc + (E n.castSucc + E n.succ) / 2) / 2 :=
      div_pos (add_pos hEc (div_pos (add_pos hEc hEs) two_pos)) two_pos
    exact mul_nonneg (div_nonneg hEd.le zero_le_two)
      (div_nonneg
        (lumpedScatteringMass_nonneg (D := D) (nodes := q1Nodes y) (φ := φ) (gradφ := gradφ)
          (Filter.Eventually.of_forall fun _ ↦
            (rossiScatteringPower_pos waterMaterial.scatteringLength_pos hEmid_pos).le) i)
        (braggKleemanStoppingPower_pos waterMaterial.beta_pos
          (by linarith [waterMaterial.exponent_mem.1]) hEmid_pos).le)
  have hcfl_steps : ∀ n : Fin N, ∀ i : Fin (q1NumNodes M),
      (2 * (E n.succ - E n.castSucc) / (lumpedMass D φ i * S_step n i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j ≤ 1 := fun n i ↦
    cfl_bound_of_step_le_and_S_ge
      (lumpedMass_pos (D := D) (nodes := q1Nodes y) (φ := φ) (gradφ := gradφ) i)
      (hS_max_pos i)
      (braggKleemanStoppingPower_antitone_on_Ioi waterMaterial.beta_pos
        waterMaterial.exponent_mem.1 (hE_min_pos.trans_le (hE_bds n.succ).1) (hE_bds n.succ).2)
      (hE_steps n).1.le (hE_steps n).2
      (Finset.sum_nonneg fun j hj ↦ (hd_pos i j hj).le) (hcfl_max i)
  have htraj_real : ∀ k : Fin (N + 1), ∀ i : Fin (q1NumNodes M), IsRealizable (traj k i) :=
    fun k i ↦ strangMCLTrajectory_mem_realizable (nodes := q1Nodes y) hE_mono.monotone
      hS_step_pos T_step hrate1_nn hrate2_nn hd_pos hcfl_steps hSu_max_real k i
  have hcons_real : ∀ i : Fin (q1NumNodes M),
      IsRealizable (strangStep (lumpedMass D φ) (fun _ ↦ 0) (fun _ ↦ 0)
        (heunTransportStep
          (consistentEulerMCLStage ΔE_cfl D
            (fun _ ↦ rossiScatteringPower waterMaterial.scatteringLength E_max) φ gradφ S_max))
        Su_max i) := fun i ↦
    (strangMCL_step_mem_realizable (nodes := q1Nodes y) hΔE_pos.le
      (fun _ ↦ rossiScatteringPower waterMaterial.scatteringLength E_max) hS_max_pos
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hd_pos hcfl_max hSu_max_real i).2.2.2
  refine ⟨hB, posDef_massMatrix_q1 hy, hmerge_real, htraj_real, hcons_real, fun x hx ↦ ?_⟩
  refine discreteFEMDose_pos (D := D) (nodes := q1Nodes y) (φ := φ) (gradφ := gradφ)
    (fun i ↦ ?_) hx
  exact discreteNodalDose_pos waterMaterial.density_pos
    (residualStoppingPower_pos waterMaterial.beta_pos hE_min_pos)
    (braggKleemanStoppingPower_pos waterMaterial.beta_pos
      (by linarith [waterMaterial.exponent_mem.1]) hE_min_pos)
    hE_mono (hE0.symm ▸ hE_min_pos)
    (fun k ↦ ((isRealizable_iff _).mp (htraj_real k i)).1)

/-- End-to-end 3D 65 MeV heterogeneous multi-material patient-phantom benchmark theorem on
`[0, 4] × [0, 1.5] × [0, 1.5] cm` (`27` nodes, `CFL = 0.5`) with spatially varying stopping and
scattering powers (`muscle`, `bone`, `lung`, `water`):
1. the 3D `Q¹` box mesh forms a conforming Lagrange basis with positive definite consistent
   `massMatrix` and positive off-diagonal GLF viscosities,
2. the CFL energy step `ΔE_cfl` is strictly positive,
3. both the assembled consistent-mass (`consistentMCLBarState`) Heun Strang-MCL update and the
   multi-step assembled lumped-mass (`lumpedMCLBarState`) Strang-MCL trajectory `traj` with
   heterogeneous finite element scattering masses preserve nodal realizability across all `27`
   nodes and all discrete energy levels from `E_{\max}` down to `E_{\min}`, and
4. the 3D finite element dose reconstruction `D_h(x)` evaluated on the stepped Strang-MCL
   trajectory `(fun k ↦ (traj k i).1)` is strictly positive everywhere on the patient phantom. -/
theorem endToEnd_3d_patientSlab_strangMCL_and_dose :
    let a : Fin 3 → ℝ := ![0, 0, 0]
    let b : Fin 3 → ℝ := ![4, 3 / 2, 3 / 2]
    let M : Fin 3 → ℕ := ![1, 1, 1]
    let y : (k : Fin 3) → Fin (M k + 2) → ℝ :=
      fun k ↦ FreeKnotSpline.uniformKnots (a k) (b k) (M k)
    let D := q1BoxDomain a b
    let φ := q1Basis y
    let gradφ := q1Grad y
    let E₀ : ℝ := 65
    let E_max : ℝ := 1.1 * E₀
    let E_min : ℝ := (10 : ℝ) ^ (-(5 : ℤ))
    let S_max : Fin (q1NumNodes M) → ℝ := fun i ↦
      slabStoppingPower patientSlabMaterial (q1Nodes y i) E_max
    let waveRate : Fin (q1NumNodes M) → ℝ := fun i ↦
      (2 / (lumpedMass D φ i * S_max i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j
    let ΔE_cfl := q1CflTimeStep (1 / 2) waveRate
    let N := cflStepCount E_min E_max ΔE_cfl
    let E := uniformEnergyGrid E_min E_max N
    let S_step : Fin N → Fin (q1NumNodes M) → ℝ := fun n i ↦
      slabStoppingPower patientSlabMaterial (q1Nodes y i) (E n.succ)
    let T_step : Fin N → EuclideanSpace ℝ (Fin 3) → ℝ := fun n x ↦
      slabScatteringPower patientSlabMaterial x (E n.succ)
    let intRateHalf1 : Fin N → Fin (q1NumNodes M) → ℝ := fun n i ↦
      let E_mid1 := (E n.succ + (E n.castSucc + E n.succ) / 2) / 2
      scatteringMidpointRate
        (lumpedScatteringMass D (fun x ↦ slabScatteringPower patientSlabMaterial x E_mid1) φ i)
        (slabStoppingPower patientSlabMaterial (q1Nodes y i) E_mid1)
        ((E n.succ - E n.castSucc) / 2)
    let intRateHalf2 : Fin N → Fin (q1NumNodes M) → ℝ := fun n i ↦
      let E_mid2 := (E n.castSucc + (E n.castSucc + E n.succ) / 2) / 2
      scatteringMidpointRate
        (lumpedScatteringMass D (fun x ↦ slabScatteringPower patientSlabMaterial x E_mid2) φ i)
        (slabStoppingPower patientSlabMaterial (q1Nodes y i) E_mid2)
        ((E n.succ - E n.castSucc) / 2)
    let Su_max : Fin (q1NumNodes M) → M1State 3 := fun i ↦ (S_max i) • initialFluenceState 3
    let traj := strangMCLTrajectory D φ gradφ E S_step T_step intRateHalf1 intRateHalf2 Su_max
    IsConformingLagrangeBasis D (q1Nodes y) φ gradφ ∧
      (massMatrix D φ).PosDef ∧
      0 < ΔE_cfl ∧
      (∀ k : Fin (N + 1), ∀ i : Fin (q1NumNodes M), IsRealizable (traj k i)) ∧
      (∀ i : Fin (q1NumNodes M),
        IsRealizable (strangStep (lumpedMass D φ) (fun _ ↦ 0) (fun _ ↦ 0)
          (heunTransportStep
            (consistentEulerMCLStage ΔE_cfl D
              (fun x ↦ slabScatteringPower patientSlabMaterial x E_max) φ gradφ S_max))
          Su_max i)) ∧
      (∀ x ∈ D,
        0 < discreteFEMDose
          (fun i ↦ discreteNodalDose (slabDensity patientSlabMaterial (q1Nodes y i))
            (residualStoppingPower (patientSlabMaterial (q1Nodes y i)).beta
              (patientSlabMaterial (q1Nodes y i)).exponent E_min)
            (slabStoppingPower patientSlabMaterial (q1Nodes y i) E_min)
            E (fun k ↦ (traj k i).1))
          φ x) := by
  intro a b M y D φ gradφ E₀ E_max E_min S_max waveRate ΔE_cfl N E S_step T_step
    intRateHalf1 intRateHalf2 Su_max traj
  obtain ⟨_, hB, hpunc, hd_pos⟩ := exists_q1_3d_benchmark_witness
  have hy : ∀ k : Fin 3, Order.IsStrictIntervalSubdivision (y k) (a k) (b k) := fun k ↦ by
    dsimp [y]; exact FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots
      (by fin_cases k <;> norm_num [a, b]) (M k)
  have hE_min_pos : 0 < E_min := by dsimp [E_min]; positivity
  have hE_lt : E_min < E_max := by dsimp [E_min, E_max, E₀]; norm_num
  have hE_max_pos : 0 < E_max := hE_min_pos.trans hE_lt
  have hS_max_pos : ∀ i : Fin (q1NumNodes M), 0 < S_max i := fun i ↦
    slabStoppingPower_pos patientSlabMaterial (q1Nodes y i) hE_max_pos
  obtain ⟨hΔE_pos, hcfl_max⟩ :=
    q1CflTimeStep_satisfies_cfl (nodes := q1Nodes y) (cfl := 1 / 2) hpunc hd_pos
      hS_max_pos (by norm_num) (by norm_num)
  obtain ⟨_, hE0, _, hE_mono, hE_bds, hE_steps⟩ :=
    cflStepCount_uniformEnergyGrid_props hE_lt hΔE_pos
  have hSu_max_real : ∀ i : Fin (q1NumNodes M), IsRealizable (Su_max i) := fun i ↦
    (initialFluenceState_mem_realizable 3 (hS_max_pos i)).2
  have hS_step_pos : ∀ n : Fin N, ∀ i : Fin (q1NumNodes M), 0 < S_step n i := fun n i ↦
    slabStoppingPower_pos patientSlabMaterial (q1Nodes y i) (hE_min_pos.trans_le (hE_bds n.succ).1)
  have hrate1_nn : ∀ n : Fin N, ∀ i : Fin (q1NumNodes M), 0 ≤ intRateHalf1 n i := fun n i ↦ by
    dsimp [intRateHalf1]; rw [scatteringMidpointRate_def]
    have hEc : 0 < E n.castSucc := hE_min_pos.trans_le (hE_bds n.castSucc).1
    have hEs : 0 < E n.succ := hE_min_pos.trans_le (hE_bds n.succ).1
    have hEd : 0 < E n.succ - E n.castSucc := (hE_steps n).1
    have hEmid_pos : 0 < (E n.succ + (E n.castSucc + E n.succ) / 2) / 2 :=
      div_pos (add_pos hEs (div_pos (add_pos hEc hEs) two_pos)) two_pos
    exact mul_nonneg (div_nonneg hEd.le zero_le_two)
      (div_nonneg
        (lumpedScatteringMass_nonneg (D := D) (nodes := q1Nodes y) (φ := φ) (gradφ := gradφ)
          (Filter.Eventually.of_forall fun x ↦
            (slabScatteringPower_pos patientSlabMaterial x hEmid_pos).le) i)
        (slabStoppingPower_pos patientSlabMaterial (q1Nodes y i) hEmid_pos).le)
  have hrate2_nn : ∀ n : Fin N, ∀ i : Fin (q1NumNodes M), 0 ≤ intRateHalf2 n i := fun n i ↦ by
    dsimp [intRateHalf2]; rw [scatteringMidpointRate_def]
    have hEc : 0 < E n.castSucc := hE_min_pos.trans_le (hE_bds n.castSucc).1
    have hEs : 0 < E n.succ := hE_min_pos.trans_le (hE_bds n.succ).1
    have hEd : 0 < E n.succ - E n.castSucc := (hE_steps n).1
    have hEmid_pos : 0 < (E n.castSucc + (E n.castSucc + E n.succ) / 2) / 2 :=
      div_pos (add_pos hEc (div_pos (add_pos hEc hEs) two_pos)) two_pos
    exact mul_nonneg (div_nonneg hEd.le zero_le_two)
      (div_nonneg
        (lumpedScatteringMass_nonneg (D := D) (nodes := q1Nodes y) (φ := φ) (gradφ := gradφ)
          (Filter.Eventually.of_forall fun x ↦
            (slabScatteringPower_pos patientSlabMaterial x hEmid_pos).le) i)
        (slabStoppingPower_pos patientSlabMaterial (q1Nodes y i) hEmid_pos).le)
  have hcfl_steps : ∀ n : Fin N, ∀ i : Fin (q1NumNodes M),
      (2 * (E n.succ - E n.castSucc) / (lumpedMass D φ i * S_step n i)) *
        ∑ j ∈ puncturedStencil φ i, graphViscosity 1 D φ gradφ i j ≤ 1 := fun n i ↦ by
    have hS_ge : S_max i ≤ S_step n i := by
      dsimp [S_max, S_step]; rw [slabStoppingPower_def, slabStoppingPower_def]
      exact braggKleemanStoppingPower_antitone_on_Ioi
        (patientSlabMaterial (q1Nodes y i)).beta_pos
        (patientSlabMaterial (q1Nodes y i)).exponent_mem.1
        (hE_min_pos.trans_le (hE_bds n.succ).1) (hE_bds n.succ).2
    exact cfl_bound_of_step_le_and_S_ge
      (lumpedMass_pos (D := D) (nodes := q1Nodes y) (φ := φ) (gradφ := gradφ) i)
      (hS_max_pos i) hS_ge (hE_steps n).1.le (hE_steps n).2
      (Finset.sum_nonneg fun j hj ↦ (hd_pos i j hj).le) (hcfl_max i)
  have htraj_real : ∀ k : Fin (N + 1), ∀ i : Fin (q1NumNodes M), IsRealizable (traj k i) :=
    fun k i ↦ strangMCLTrajectory_mem_realizable (nodes := q1Nodes y) hE_mono.monotone
      hS_step_pos T_step hrate1_nn hrate2_nn hd_pos hcfl_steps hSu_max_real k i
  have hcons_real : ∀ i : Fin (q1NumNodes M),
      IsRealizable (strangStep (lumpedMass D φ) (fun _ ↦ 0) (fun _ ↦ 0)
        (heunTransportStep
          (consistentEulerMCLStage ΔE_cfl D
            (fun x ↦ slabScatteringPower patientSlabMaterial x E_max) φ gradφ S_max))
        Su_max i) := fun i ↦
    (strangMCL_step_mem_realizable (nodes := q1Nodes y) hΔE_pos.le
      (fun x ↦ slabScatteringPower patientSlabMaterial x E_max) hS_max_pos
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hd_pos hcfl_max hSu_max_real i).2.2.2
  refine ⟨hB, posDef_massMatrix_q1 hy, hΔE_pos, htraj_real, hcons_real, fun x hx ↦ ?_⟩
  refine discreteFEMDose_pos (D := D) (nodes := q1Nodes y) (φ := φ) (gradφ := gradφ)
    (fun i ↦ ?_) hx
  exact discreteNodalDose_pos (slabDensity_pos patientSlabMaterial (q1Nodes y i))
    (residualStoppingPower_pos (patientSlabMaterial (q1Nodes y i)).beta_pos hE_min_pos)
    (slabStoppingPower_pos patientSlabMaterial (q1Nodes y i) hE_min_pos)
    hE_mono (hE0.symm ▸ hE_min_pos)
    (fun k ↦ ((isRealizable_iff _).mp (htraj_real k i)).1)

end Papers.arxiv_2603_10632
