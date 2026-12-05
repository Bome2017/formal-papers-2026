module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omayra Yago Nieto, Alexandre Anahory
   Simoes, Leonardo Colombo, "Safety-Critical Control for Quadrotor UAVs via Decentralized
   Navigation Functions", arXiv:2608.13507 (v1), https://arxiv.org/abs/2608.13507. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13507.RobustHOCBF
public import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Intended-Domain Non-Vacuity and Parameter Witnesses

Constructs explicit non-degenerate multi-quadrotor configurations, probability spaces, and
trajectories modeled on the simulation parameters of Section V of
Omayra Yago Nieto, Alexandre Anahory Simoes, and Leonardo Colombo, *Safety-Critical Control for
Quadrotor UAVs via Decentralized Navigation Functions* (`arXiv:2608.13507v1`,
`12ago26.tex`):

- Quadrotor mass `m = 1.30`, minimum pairwise separation `d_min = 1.16`, linear HOCBF gains
  `ℓ₁ = 1.6`, `ℓ₂ = 2.0`, thrust bounds `0 ≤ fᵢ ≤ 28`, and tilted `SO(3)` attitudes (`sin θ > 0`).
- Joint satisfiability of `IsDecentralizedNavFunction`, `HasQuadrotorDynamics`, `IsExtendedClassK`,
  `HasGPForceBound` on a non-Dirac probability space (`P(E_{GP}) = 0.99 < 1` with tail realizations
  outside `E_{GP}` and leaving the bounded operating domain), `TeamHighOrderSafeSet`, and
  `IsAggregatedQPMinimizer`, confirming that `proposition_implementation_error`,
  `lemma_robust_hocbf_deviation`, `theorem_probabilistic_safety`, and
  `corollary_minimal_intervention` are non-vacuous on genuine multi-quadrotor systems.

## Main declarations

- `benchmarkMass`, `benchmarkDMin`, `benchmarkGain1`, `benchmarkGain2`, `benchmarkThrustMax`,
  `benchmarkGravity`, `benchmarkParams`.
- `benchmarkAttitude`, `isValidAttitude_benchmarkAttitude`.
- `exists_nondegenerate_implementation_error_witness`.
- `exists_nondegenerate_probabilistic_safety_witness`.

## Source correspondence

`12ago26.tex`, Section V (, lines
1260–1346): non-vacuity and parameter consistency check for Assumption 3.1, Proposition 3.2,
Assumption 4.1, Lemma 4.2, Theorem 4.5, and Corollary 4.6.

## Formalization Notes

None.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2608_13507

/-! ### 1. Simulation benchmark parameters and tilted $\mathrm{SO}(3)$ attitude -/

section BenchmarkParameters

/-- Quadrotor mass `m = 1.30 kg`. -/
noncomputable def benchmarkMass : ℝ := 13 / 10

/-- Minimum pairwise safety distance `d_min = 1.16 m`. -/
noncomputable def benchmarkDMin : ℝ := 29 / 25

/-- First linear HOCBF gain `ℓ₁ = 1.6`. -/
noncomputable def benchmarkGain1 : ℝ := 8 / 5

/-- Second linear HOCBF gain `ℓ₂ = 2.0`. -/
def benchmarkGain2 : ℝ := 2

/-- Maximum scalar thrust `f_max = 28 N`. -/
def benchmarkThrustMax : ℝ := 28

/-- Gravitational acceleration vector `g = (0, 0, -9.81)ᵀ` along `-e₃`. -/
noncomputable def benchmarkGravity : EuclideanSpace ℝ (Fin 3) :=
  (-(981 / 100 : ℝ)) • e3Vec

/-- Benchmark quadrotor physical parameters `(m, I₃, g)`. -/
noncomputable def benchmarkParams : QuadrotorParams :=
  ⟨benchmarkMass, 1, benchmarkGravity⟩

/-- Tilted `SO(3)` attitude matrix mapping
`(e₁, e₂, e₃) ↦ (e₁, (4/5) e₂ + (3/5) e₃, -(3/5) e₂ + (4/5) e₃)`
(a roll rotation by `arcsin(3/5)` with non-vertical thrust axis `R e₃ ≠ e₃`). -/
noncomputable def benchmarkAttitude : Matrix (Fin 3) (Fin 3) ℝ :=
  TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame ![1, 0, 0] ![0, 4 / 5, 3 / 5]

/-- `benchmarkAttitude` belongs to `SO(3)` and is not the identity matrix. -/
theorem isValidAttitude_benchmarkAttitude :
    IsValidAttitude benchmarkAttitude ∧ benchmarkAttitude ≠ 1 := by
  refine ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨?_, ?_, ?_⟩, fun h ↦ ?_⟩
  · simp [dotProduct, Fin.sum_univ_three]
  · simp [dotProduct, Fin.sum_univ_three]; norm_num
  · simp [dotProduct, Fin.sum_univ_three]
  · have h21 : benchmarkAttitude.col 1 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 1 :=
      congrFun (congrFun h 2) 1
    rw [benchmarkAttitude, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one] at h21
    norm_num at h21

end BenchmarkParameters

/-! ### 2. Non-degenerate intended-domain witnesses -/

section NonVacuityWitnesses

private lemma rotAct_benchmarkAttitude_e3 :
    rotAct benchmarkAttitude e3Vec = WithLp.toLp 2 ![0, -(3 / 5 : ℝ), (4 / 5 : ℝ)] := by
  have he3 : e3Vec.ofLp = Pi.single (2 : Fin 3) (1 : ℝ) := by
    ext i
    fin_cases i <;> simp
  ext i
  rw [rotAct_apply, he3, Matrix.mulVec_single_one, benchmarkAttitude,
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two]
  fin_cases i <;> simp

private lemma rotAct_benchmarkAttitude_e3_ne_e3 :
    rotAct benchmarkAttitude e3Vec ≠ e3Vec := by
  intro h
  have h1 : (rotAct benchmarkAttitude e3Vec) 1 = e3Vec 1 := congrFun (congrArg WithLp.ofLp h) 1
  rw [rotAct_benchmarkAttitude_e3] at h1
  simp at h1

/-- Intended-domain non-vacuity witness for the thrust–attitude implementation error theorem:
a two-quadrotor team with instantiated `IsDecentralizedNavFunction`, nonzero navigation feedback
force `navForce ≠ 0`, tilted `SO(3)` attitude (`Rᵢ e₃ ≠ b_{3c,i}`, `eᵢ^{att} ≠ 0`, `0 < ε`), and
nonzero GP force residual `eᵢ^{GP} ≠ 0` satisfies the exact implementation dynamics and strict
error bound of `proposition_implementation_error`. -/
theorem exists_nondegenerate_implementation_error_witness :
    let V := Fin 2
    let G : SimpleGraph V := ⊤
    ∃ (gDesired : V → QuadrotorConfig)
      (activeRel : V → (V → QuadrotorConfig) → Prop)
      (ψ : V → (V → QuadrotorConfig) → ℝ)
      (gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3))
      (params : QuadrotorParams)
      (forceDist torqueDist meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3))
      (x : ℝ → V → QuadrotorState) (u : ℝ → QuadrotorInput) (ε : ℝ),
      0 < params.mass ∧
      0 < ε ∧
      IsDecentralizedNavFunction G 1 gDesired activeRel ψ gradPos ∧
      navForce 1 1 gradPos 0 (x 0) ≠ 0 ∧
      attitudeImplError params.mass
        (desiredAccel params (navForce 1 1 gradPos 0) meanForce 0 (x 0))
        (x 0 0).attitude ≠ 0 ∧
      gpForceError forceDist meanForce (x 0 0) ≠ 0 ∧
      HasQuadrotorDynamics params forceDist torqueDist (fun s ↦ x s 0) u 0 ∧
      (u 0).thrust =
        nominalThrust params.mass
          (desiredAccel params (navForce 1 1 gradPos 0) meanForce 0 (x 0)) (x 0 0).attitude ∧
      desiredAccel params (navForce 1 1 gradPos 0) meanForce 0 (x 0) ≠ 0 ∧
      ‖rotAct (x 0 0).attitude e3Vec -
        desiredThrustDir
          (desiredAccel params (navForce 1 1 gradPos 0) meanForce 0 (x 0))‖ ≤ ε ∧
      params.mass • deriv (fun s ↦ (x s 0).vel) 0 =
        navForce 1 1 gradPos 0 (x 0) +
          attitudeImplError params.mass
            (desiredAccel params (navForce 1 1 gradPos 0) meanForce 0 (x 0))
            (x 0 0).attitude +
          gpForceError forceDist meanForce (x 0 0) := by
  intro V G
  let p0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (2 : ℝ)
  let p1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (-2 : ℝ)
  let gDesired : V → QuadrotorConfig := fun _ ↦ ⟨1, 0⟩
  let activeRel : V → (V → QuadrotorConfig) → Prop := fun _ _ ↦ False
  let ψ : V → (V → QuadrotorConfig) → ℝ :=
    fun i g ↦ (1 / 2 : ℝ) * ‖(g i).pos - (gDesired i).pos‖ ^ 2
  let gradPos : V → (V → QuadrotorConfig) → EuclideanSpace ℝ (Fin 3) :=
    fun i g ↦ (g i).pos - (gDesired i).pos
  let s0 : QuadrotorState := ⟨p0, 0, benchmarkAttitude, 0⟩
  let s1 : QuadrotorState := ⟨p1, 0, 1, 0⟩
  let xTeam0 : V → QuadrotorState := ![s0, s1]
  let meanForce : QuadrotorState → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let forceDist : QuadrotorState → EuclideanSpace ℝ (Fin 3) := fun _ ↦ (1 / 10 : ℝ) • e3Vec
  let torqueDist : QuadrotorState → EuclideanSpace ℝ (Fin 3) := fun _ ↦ 0
  let aDes : EuclideanSpace ℝ (Fin 3) :=
    desiredAccel benchmarkParams (navForce 1 1 gradPos 0) meanForce 0 xTeam0
  let acc0 : EuclideanSpace ℝ (Fin 3) :=
    ((nominalThrust benchmarkParams.mass aDes s0.attitude / benchmarkParams.mass) •
        rotAct s0.attitude e3Vec + benchmarkParams.gravity +
      (1 / benchmarkParams.mass) • forceDist s0)
  let x : ℝ → V → QuadrotorState := fun t ↦
    ![⟨s0.pos + ((1 / 2 : ℝ) * t ^ 2) • acc0, t • acc0, benchmarkAttitude, 0⟩, s1]
  let u : ℝ → QuadrotorInput := fun _ ↦
    ⟨nominalThrust benchmarkParams.mass aDes s0.attitude, 0⟩
  have hx0 : x 0 = xTeam0 := by
    ext i <;> fin_cases i <;> simp [x, xTeam0, s0, s1]
  have hx0_0 : x 0 0 = s0 := by
    rw [hx0]; rfl
  have hnav0 : navForce 1 1 gradPos 0 xTeam0 =
      EuclideanSpace.single (0 : Fin 3) (-2 : ℝ) := by
    ext k
    fin_cases k <;>
      simp [navForce_apply, gradPos, gDesired, xTeam0, s0, p0]
  have hnav0_ne : navForce 1 1 gradPos 0 (x 0) ≠ 0 := by
    rw [hx0, hnav0]
    intro h0
    have hk0 : (EuclideanSpace.single (0 : Fin 3) (-2 : ℝ)) 0 = (0 : EuclideanSpace ℝ (Fin 3)) 0 :=
      congrFun (congrArg WithLp.ofLp h0) 0
    simp at hk0
  have haDes : aDes = WithLp.toLp 2 ![-(20 / 13 : ℝ), 0, (981 / 100 : ℝ)] := by
    ext k
    fin_cases k <;>
      simp [aDes, desiredAccel_apply, gradPos, gDesired, meanForce, benchmarkParams,
        benchmarkGravity, benchmarkMass, xTeam0, s0, p0]; norm_num
  have haDes_ne : aDes ≠ 0 := by
    intro h0
    have h2 : aDes 2 = 0 := congrFun (congrArg WithLp.ofLp h0) 2
    rw [haDes] at h2
    simp at h2
  have hatt_ne : attitudeImplError benchmarkParams.mass aDes s0.attitude ≠ 0 := by
    intro h0
    have h1 : (attitudeImplError benchmarkParams.mass aDes s0.attitude) 1 = 0 :=
      congrFun (congrArg WithLp.ofLp h0) 1
    rw [attitudeImplError_apply, haDes] at h1
    simp only [s0, rotAct_benchmarkAttitude_e3, benchmarkParams, benchmarkMass,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three] at h1
    norm_num at h1
  have hgp_ne : gpForceError forceDist meanForce (x 0 0) ≠ 0 := by
    rw [hx0_0]
    intro h0
    have h2 : (gpForceError forceDist meanForce s0) 2 = 0 :=
      congrFun (congrArg WithLp.ofLp h0) 2
    simp [gpForceError_apply, forceDist, meanForce] at h2
  have hkin : HasQuadrotorKinematics (fun s ↦ x s 0) 0 := by
    refine ⟨isValidAttitude_benchmarkAttitude.1, ?_, fun a b ↦ ?_⟩
    · have hpos : HasDerivAt (fun s : ℝ ↦ s0.pos + ((1 / 2 : ℝ) * s ^ 2) • acc0)
          ((0 : ℝ) • acc0) 0 := by
        have hsq : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s ^ 2) ((1 / 2 : ℝ) * (2 * 0)) 0 :=
          ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num)
        simpa using (hsq.smul_const acc0).const_add s0.pos
      simpa [x] using hpos
    · have hzero :
          ((benchmarkAttitude * TauCeti.crossProductMatrix ℝ (0 : Fin 3 → ℝ)) a b) = 0 := by
        simp
      simpa [x, hzero] using hasDerivAt_const (0 : ℝ) (benchmarkAttitude a b)
  have hd : HasQuadrotorDynamics benchmarkParams forceDist torqueDist (fun s ↦ x s 0) u 0 := by
    refine ⟨hkin, ?_, ?_⟩
    · have hvel : HasDerivAt (fun s : ℝ ↦ s • acc0) ((1 : ℝ) • acc0) 0 :=
        (hasDerivAt_id (0 : ℝ)).smul_const acc0
      simpa [x, u, hx0_0, acc0] using hvel
    · have hzero : (WithLp.toLp 2 ((benchmarkParams.inertia)⁻¹ *ᵥ
          ((0 : EuclideanSpace ℝ (Fin 3)).ofLp + (torqueDist s0).ofLp -
            (0 : Fin 3 → ℝ) ⨯₃ (benchmarkParams.inertia *ᵥ (0 : Fin 3 → ℝ))))) =
          (0 : EuclideanSpace ℝ (Fin 3)) := by
        ext i
        simp [torqueDist]
      refine (hasDerivAt_const (0 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).congr_deriv ?_
      exact hzero.symm
  have herr_le : ‖rotAct (x 0 0).attitude e3Vec -
      desiredThrustDir (desiredAccel benchmarkParams (navForce 1 1 gradPos 0) meanForce 0 (x 0))‖ ≤
      (2 : ℝ) := by
    have htri : ‖rotAct (x 0 0).attitude e3Vec -
        desiredThrustDir
          (desiredAccel benchmarkParams (navForce 1 1 gradPos 0) meanForce 0 (x 0))‖ ≤
        ‖rotAct (x 0 0).attitude e3Vec‖ +
          ‖desiredThrustDir
            (desiredAccel benchmarkParams (navForce 1 1 gradPos 0) meanForce 0 (x 0))‖ :=
      norm_sub_le _ _
    have h1 : ‖rotAct (x 0 0).attitude e3Vec‖ = 1 := by
      rw [hx0_0]
      exact norm_rotAct_e3 isValidAttitude_benchmarkAttitude.1
    have h2 : ‖desiredThrustDir
        (desiredAccel benchmarkParams (navForce 1 1 gradPos 0) meanForce 0 (x 0))‖ = 1 := by
      rw [hx0]
      exact norm_desiredThrustDir haDes_ne
    linarith
  have haDes_x0 :
      desiredAccel benchmarkParams (navForce 1 1 gradPos 0) meanForce 0 (x 0) = aDes := by
    rw [hx0]
  refine ⟨gDesired, activeRel, ψ, gradPos, benchmarkParams, forceDist, torqueDist, meanForce,
    x, u, 2, by norm_num [benchmarkParams, benchmarkMass], by norm_num,
    isDecentralizedNavFunction_quadraticGoal G 1 gDesired,
    hnav0_ne, by rw [haDes_x0, hx0_0]; exact hatt_ne, hgp_ne, hd,
    by simp [u, hx0, hx0_0, aDes], by rw [haDes_x0]; exact haDes_ne, herr_le, ?_⟩
  exact (proposition_implementation_error (by norm_num [benchmarkParams, benchmarkMass])
    0 hd (by simp [u, hx0, hx0_0, aDes]) (by rw [haDes_x0]; exact haDes_ne) herr_le).1

/-- Intended-domain non-vacuity witness for the probabilistic safety and minimal intervention
theorems:
on a non-Dirac two-outcome probability space `Ω = Bool` (`P({true}) = 0.99`, `P({false}) = 0.01`)
with bounded velocity domain `Xᵢ = {s | ‖s.vel‖ ≤ 1}`, two interacting quadrotors (`V = Fin 2`,
`G = ⊤`, `m = 1.30`, `d_min = 1.16`, `ℓ₁ = 1.6`, `ℓ₂ = 2.0`, `0 ≤ fᵢ ≤ 28`) separated by
`4 m > 1.16 m` with tilted `SO(3)` attitude, `Δ̄ᵢ = 0.05`, and `δᵢ = 0.01` jointly inhabit
`IsDecentralizedNavFunction`, `HasGPForceBound` (`P(E_{GP}) = 0.99 < 1`, failing on the tail
realization `false`), `HasQuadrotorDynamics`, `TeamHighOrderSafeSet`, and
`IsAggregatedQPMinimizer`, yielding probabilistic collision avoidance with probability
`≥ 0.98 > 0`. -/
theorem exists_nondegenerate_probabilistic_safety_witness :
    let V := Fin 2
    let G : SimpleGraph V := ⊤
    let P : Measure Bool :=
      (99 / 100 : ℝ≥0∞) • Measure.dirac true + (1 / 100 : ℝ≥0∞) • Measure.dirac false
    let m : V → ℝ := fun _ ↦ benchmarkMass
    let J : V → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let α₁ : ℝ → ℝ := fun s ↦ benchmarkGain1 * s
    let α₁' : ℝ → ℝ := fun _ ↦ benchmarkGain1
    let α₂ : ℝ → ℝ := fun s ↦ benchmarkGain2 * s
    let pA : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (2 : ℝ)
    let pB : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (-2 : ℝ)
    let x0 : V → QuadrotorState := ![⟨pA, 0, benchmarkAttitude, 0⟩, ⟨pB, 0, 1, 0⟩]
    let meanForce : V → QuadrotorState → EuclideanSpace ℝ (Fin 3) := fun i _ ↦
      ((13 / 10 : ℝ) * (981 / 100 : ℝ)) • (e3Vec - rotAct (x0 i).attitude e3Vec)
    let forceDist : V → Bool → QuadrotorState → EuclideanSpace ℝ (Fin 3) :=
      fun i ω s ↦
        if ω then meanForce i s + (1 / 100 : ℝ) • rotAct (x0 i).attitude e3Vec
        else meanForce i s + (10 : ℝ) • e3Vec
    let torqueDist : V → Bool → QuadrotorState → EuclideanSpace ℝ (Fin 3) := fun _ _ _ ↦ 0
    let forceBound : V → QuadrotorState → ℝ := fun _ _ ↦ 1 / 20
    let domain : V → Set QuadrotorState := fun _ ↦ {s | ‖s.vel‖ ≤ 1}
    let δ : V → ℝ := fun _ ↦ 1 / 100
    let fMin : V → ℝ := fun _ ↦ 0
    let fMax : V → ℝ := fun _ ↦ benchmarkThrustMax
    let fNom : V → ℝ := ![(13 / 10 : ℝ) * (981 / 100 : ℝ) - (1 / 100 : ℝ),
      (13 / 10 : ℝ) * (981 / 100 : ℝ) - (1 / 100 : ℝ)]
    let x : Bool → ℝ → V → QuadrotorState := fun ω t ↦
      if ω then x0 else fun i ↦ ⟨(x0 i).pos + ((1 / 2 : ℝ) * t ^ 2) • e3Vec,
        t • e3Vec, (x0 i).attitude, 0⟩
    let u : Bool → ℝ → V → QuadrotorInput := fun _ _ i ↦ ⟨fNom i, 0⟩
    IsProbabilityMeasure P ∧
      P.real (teamGPConfidenceEvent forceDist meanForce forceBound domain) < 1 ∧
      IsDecentralizedNavFunction G 1 (fun i ↦ (x0 i).config) (fun _ _ ↦ False)
        (fun i g ↦ (1 / 2 : ℝ) * ‖(g i).pos - (x0 i).pos‖ ^ 2)
        (fun i g ↦ (g i).pos - (x0 i).pos) ∧
      IsExtendedClassK α₁ ∧
      IsExtendedClassK α₂ ∧
      HasGPForceBound P forceDist meanForce forceBound domain δ ∧
      (∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
        ∀ i, ∀ t ∈ Ici (0 : ℝ),
          HasQuadrotorDynamics ⟨m i, J i, benchmarkGravity⟩ (forceDist i ω) (torqueDist i ω)
            (fun s ↦ x ω s i) (fun s ↦ u ω s i) t) ∧
      x0 ∈ TeamHighOrderSafeSet G α₁ benchmarkDMin ∧
      IsAggregatedQPMinimizer G m α₁ α₁' α₂ benchmarkDMin fMin fMax meanForce forceBound x0
        fNom fNom ∧
      (98 / 100 : ℝ) ≤
        P.real {ω | ∀ t ∈ Ici (0 : ℝ),
          x ω t ∈ TeamHighOrderSafeSet G α₁ benchmarkDMin ∧
            ∀ i j, G.Adj i j → benchmarkDMin ≤ ‖(x ω t i).pos - (x ω t j).pos‖} := by
  intro V G P m J α₁ α₁' α₂ pA pB x0 meanForce forceDist torqueDist forceBound domain δ
    fMin fMax fNom x u
  have hP_univ : P Set.univ = 1 := by
    simp only [P, add_apply, smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.add_div]
    norm_num
    exact ENNReal.div_self (by norm_num) (by norm_num)
  have hAtt_valid : ∀ i : V, IsValidAttitude (x0 i).attitude := fun i ↦ by
    fin_cases i
    · exact isValidAttitude_benchmarkAttitude.1
    · exact Submonoid.one_mem _
  have hEi_eq : ∀ i : V,
      gpConfidenceEvent (forceDist i) (meanForce i) (forceBound i) (domain i) = {true} := by
    intro i
    ext ω
    cases ω
    · simp only [mem_gpConfidenceEvent_iff, Set.mem_singleton_iff, Bool.false_eq_true, iff_false,
        not_forall, forceDist, ↓reduceIte, add_sub_cancel_left, forceBound,
        domain, Set.mem_ofPred_eq]
      refine ⟨x0 i, ?_, ?_⟩
      · fin_cases i <;> simp [x0]
      · simp [norm_smul, norm_e3Vec]; norm_num
    · simp only [mem_gpConfidenceEvent_iff, Set.mem_singleton_iff, iff_true, forceDist, ↓reduceIte,
        add_sub_cancel_left, forceBound, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 100), norm_rotAct_e3 (hAtt_valid i),
        mul_one]
      intro _ _
      norm_num
  have hEgp_eq : teamGPConfidenceEvent forceDist meanForce forceBound domain = {true} := by
    ext ω
    simp [mem_teamGPConfidenceEvent_iff, hEi_eq]
  have hP_true : P.real ({true} : Set Bool) = 99 / 100 := by
    simp [Measure.real, P]
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hgp : HasGPForceBound P forceDist meanForce forceBound domain δ := by
    intro i
    refine ⟨by norm_num [δ], by norm_num [δ], fun _ _ ↦ by norm_num [forceBound],
      MeasurableSet.of_discrete, ?_⟩
    rw [hEi_eq i, hP_true]
    norm_num [δ]
  have hm : ∀ i : V, 0 < m i := fun _ ↦ by norm_num [m, benchmarkMass]
  have hα₁ : IsExtendedClassK α₁ := isExtendedClassK_mul_left (by norm_num [benchmarkGain1])
  have hα₂ : IsExtendedClassK α₂ := isExtendedClassK_mul_left (by norm_num [benchmarkGain2])
  have hα₁_deriv : ∀ r, HasDerivAt α₁ (α₁' r) r := fun r ↦ by
    simpa [α₁, α₁'] using (hasDerivAt_id r).const_mul benchmarkGain1
  have hnormAB : ‖pA - pB‖ = 4 := by
    have hdiff : pA - pB = (4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext k
      fin_cases k <;> simp [pA, pB]; norm_num
    rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), PiLp.norm_single, norm_one, mul_one]
  have hinit_pair : ∀ i j : V, G.Adj i j →
      0 ≤ hocbfPhi0 benchmarkDMin (x0 i).pos (x0 j).pos ∧
        0 ≤ hocbfPhi1 α₁ benchmarkDMin (x0 i) (x0 j) := by
    intro i j hadj
    fin_cases i <;> fin_cases j
    · exact False.elim (hadj rfl)
    · refine ⟨?_, ?_⟩
      · simp [hocbfPhi0_apply, x0, hnormAB]
        norm_num [benchmarkDMin]
      · simp [hocbfPhi1_apply, α₁, x0, hnormAB]
        norm_num [benchmarkGain1, benchmarkDMin]
    · refine ⟨?_, ?_⟩
      · simp [hocbfPhi0_apply, x0, norm_sub_rev, hnormAB]
        norm_num [benchmarkDMin]
      · simp [hocbfPhi1_apply, α₁, x0, norm_sub_rev, hnormAB]
        norm_num [benchmarkGain1, benchmarkDMin]
    · exact False.elim (hadj rfl)
  have hinit : x0 ∈ TeamHighOrderSafeSet G α₁ benchmarkDMin :=
    mem_teamHighOrderSafeSet_iff.mpr hinit_pair
  have horth01 : inner ℝ (pA - pB) (rotAct benchmarkAttitude e3Vec) = 0 := by
    have hdiff : pA - pB = (4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext k
      fin_cases k <;> simp [pA, pB]; norm_num
    rw [hdiff, inner_smul_left, RCLike.conj_to_real, rotAct_benchmarkAttitude_e3]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  have horth01_e3 : inner ℝ (pA - pB) e3Vec = 0 := by
    have hdiff : pA - pB = (4 : ℝ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) := by
      ext k
      fin_cases k <;> simp [pA, pB]; norm_num
    rw [hdiff, inner_smul_left, RCLike.conj_to_real]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hfNom_feas :
      fNom ∈ aggQPFeasibleSet G m α₁ α₁' α₂ benchmarkDMin fMin fMax meanForce forceBound x0 := by
    refine ⟨fun i ↦ ?_, fun i j hadj ↦ ?_⟩
    · fin_cases i <;> simp only [fNom, fMin, fMax, benchmarkThrustMax] <;> constructor <;> norm_num
    · fin_cases i <;> fin_cases j
      · exact False.elim (hadj rfl)
      · simp [hocbfRobustnessMargin_apply, learnedHocbfPhi2_apply, α₁, α₁', α₂, m, forceBound,
          meanForce, x0, inner_add_right, inner_sub_right, inner_smul_right,
          horth01, horth01_e3, hnormAB]
        norm_num [benchmarkGain1, benchmarkGain2, benchmarkDMin, benchmarkMass]
      · have horth10_att : inner ℝ (pB - pA) (rotAct benchmarkAttitude e3Vec) = 0 := by
          rw [← neg_sub pA pB, inner_neg_left, horth01, neg_zero]
        have horth10_e3 : inner ℝ (pB - pA) e3Vec = 0 := by
          rw [← neg_sub pA pB, inner_neg_left, horth01_e3, neg_zero]
        simp [hocbfRobustnessMargin_apply, learnedHocbfPhi2_apply, α₁, α₁', α₂, m, forceBound,
          meanForce, x0, inner_sub_right, inner_smul_right,
          horth10_att, horth10_e3, norm_sub_rev, hnormAB]
        norm_num [benchmarkGain1, benchmarkGain2, benchmarkDMin, benchmarkMass]
      · exact False.elim (hadj rfl)
  have hfNom_min :
      IsAggregatedQPMinimizer G m α₁ α₁' α₂ benchmarkDMin fMin fMax meanForce forceBound x0
        fNom fNom := by
    refine ⟨hfNom_feas, fun f _ ↦ ?_⟩
    simp only [aggQPObjective_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, Finset.sum_const_zero, mul_zero]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hd : ∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
      ∀ i, ∀ t ∈ Ici (0 : ℝ),
        HasQuadrotorDynamics ⟨m i, J i, benchmarkGravity⟩ (forceDist i ω) (torqueDist i ω)
          (fun s ↦ x ω s i) (fun s ↦ u ω s i) t := by
    intro ω hω i t _
    rw [hEgp_eq, Set.mem_singleton_iff] at hω
    subst hω
    refine ⟨⟨hAtt_valid i, ?_, fun a b ↦ ?_⟩, ?_, ?_⟩
    · dsimp only [x]
      have hvel0 : (x0 i).vel = 0 := by fin_cases i <;> simp [x0]
      simp only [↓reduceIte, hvel0]
      exact hasDerivAt_const t (x0 i).pos
    · dsimp only [x]
      have h0 : (((x0 i).attitude * TauCeti.crossProductMatrix ℝ (x0 i).angVel.ofLp) a b) = 0 := by
        fin_cases i <;> simp [x0]
      simp only [↓reduceIte, h0]
      exact hasDerivAt_const t ((x0 i).attitude a b)
    · dsimp only [x]
      have hvel0 : (x0 i).vel = 0 := by fin_cases i <;> simp [x0]
      have hacc : (((u true t i).thrust / m i) • rotAct (x0 i).attitude e3Vec +
          benchmarkGravity + (1 / m i) • forceDist i true (x0 i)) = 0 := by
        have hfNom_i : fNom i = (13 / 10 : ℝ) * (981 / 100 : ℝ) - (1 / 100 : ℝ) := by
          fin_cases i <;> rfl
        have hm_i : m i = (13 / 10 : ℝ) := by norm_num [m, benchmarkMass]
        simp only [u, hfNom_i, hm_i, forceDist, ↓reduceIte, meanForce, benchmarkGravity]
        ext k
        fin_cases k <;> simp <;> ring
      simp only [↓reduceIte, hacc, hvel0]
      exact hasDerivAt_const t 0
    · dsimp only [x]
      have hang0 : (x0 i).angVel = 0 := by fin_cases i <;> simp [x0]
      have hrot : (WithLp.toLp 2 ((J i)⁻¹ *ᵥ
          ((u true t i).torque.ofLp + (torqueDist i true (x0 i)).ofLp -
            (x0 i).angVel.ofLp ⨯₃ (J i *ᵥ (x0 i).angVel.ofLp)))) =
          (0 : EuclideanSpace ℝ (Fin 3)) := by
        ext k
        fin_cases i <;> simp [x0, u, torqueDist, J]
      rw [hang0] at hrot
      simp only [↓reduceIte, hang0]
      rw [hrot]
      exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 3))
  have hdom : ∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
      ∀ i, ∀ t ∈ Ici (0 : ℝ), x ω t i ∈ domain i := by
    intro ω hω i _ _
    rw [hEgp_eq, Set.mem_singleton_iff] at hω
    subst hω
    fin_cases i <;> simp [x, x0, domain]
  have hqp_feas : ∀ ω ∈ teamGPConfidenceEvent forceDist meanForce forceBound domain,
      ∀ t ∈ Ici (0 : ℝ),
        (fun i ↦ (u ω t i).thrust) ∈
          aggQPFeasibleSet G m α₁ α₁' α₂ benchmarkDMin fMin fMax meanForce forceBound (x ω t) := by
    intro ω hω _ _
    rw [hEgp_eq, Set.mem_singleton_iff] at hω
    subst hω
    simpa [x, u] using hfNom_feas
  have hthm := theorem_probabilistic_safety G hm hα₁ hα₂ hα₁_deriv hgp hd hdom
    (fun ω hω ↦ by
      rw [hEgp_eq, Set.mem_singleton_iff] at hω
      subst hω
      simpa [x] using hinit) hqp_feas
  refine ⟨hP_prob, by rw [hEgp_eq, hP_true]; norm_num,
    isDecentralizedNavFunction_quadraticGoal G 1 (fun i ↦ (x0 i).config),
    hα₁, hα₂, hgp, hd, hinit, hfNom_min, ?_⟩
  have hsum : (1 - ∑ i : V, δ i) = (98 / 100 : ℝ) := by
    simp only [V, Fin.sum_univ_two, δ]
    norm_num
  rw [← hsum]
  exact hthm.2

end NonVacuityWitnesses

end Papers.arxiv_2608_13507
