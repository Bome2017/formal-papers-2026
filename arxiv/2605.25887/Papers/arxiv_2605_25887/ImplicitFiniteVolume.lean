module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: León Ávila, Manuel Castro, Victor
   Michel-Dansac, José M. Gallardo, "Well-Balanced Schemes for Hyperbolic Kinetic Relaxation",
   arXiv:2605.25887, https://arxiv.org/abs/2605.25887. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.AdaptiveSplitting
public import Papers.arxiv_2605_25887.KineticSplitting
public import Papers.arxiv_2605_25887.WellBalancedReconstruction

/-!
# Implicit Finite Volume Well-Balanced Kinetic Relaxation Schemes

Implicit finite volume well-balanced kinetic relaxation schemes from Section 3.1.2 of Ávila León,
Castro Díaz, Gallardo, and Michel-Dansac (`arXiv:2605.25887v2`) under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2605.25887».implicitKineticReconstructGeneral`,
  `Papers.«arxiv-2605.25887».implicitKineticReconstruct`,
  `Papers.«arxiv-2605.25887».wbKineticReconstruct`
- `Papers.«arxiv-2605.25887».IsImplicitFVTransportSol`,
  `Papers.«arxiv-2605.25887».implicitFVSweepPos`, `Papers.«arxiv-2605.25887».implicitFVSweepNeg`,
  `Papers.«arxiv-2605.25887».periodicBidiagSolve`
- `Papers.«arxiv-2605.25887».IsImplicitFVStep`,
  `Papers.«arxiv-2605.25887».isImplicitFVStep_equilibrium`,
  `Papers.«arxiv-2605.25887».implicitFVScheme`,
  `Papers.«arxiv-2605.25887».implicitFVScheme_wellBalanced`,
  `Papers.«arxiv-2605.25887».implicitFVScheme_wellBalanced_of_lipschitzOn`,
  `Papers.«arxiv-2605.25887».IsTrapezoidalFVTransportSol`,
  `Papers.«arxiv-2605.25887».implicitStrangScheme_wellBalanced`

## Source correspondence

- `arXiv:2605.25887v2`, Section 3.1.2, eqs. (3.12)–(3.13) and Theorem 3.2.
-/

public section

namespace Papers.arxiv_2605_25887

local notation "State" m => EuclideanSpace ℝ (Fin m)

/-! ### Implicit Kinetic Variable Reconstruction -/

/-- General implicit kinetic reconstruction adding `Qtilde` of temporal fluctuations `fFluc` to an
explicit cellwise kinetic reconstruction `PKin`. -/
def implicitKineticReconstructGeneral {ι E : Type*} [Add E]
    (PKin Qtilde : ι → (ι → E) → ℝ → E) (i : ι) (f fFluc : ι → E) (x : ℝ) : E :=
  PKin i f x + Qtilde i fFluc x

lemma implicitKineticReconstructGeneral_def {ι E : Type*} [Add E]
    (PKin Qtilde : ι → (ι → E) → ℝ → E) (i : ι) (f fFluc : ι → E) (x : ℝ) :
    implicitKineticReconstructGeneral PKin Qtilde i f fFluc x = PKin i f x + Qtilde i fFluc x := by
  rfl

/-- At `fFluc = 0`, `implicitKineticReconstructGeneral` reduces to `PKin` when
`Qtilde i 0 x = 0`. -/
theorem implicitKineticReconstructGeneral_zero_fluc {ι E : Type*} [AddZeroClass E]
    (PKin Qtilde : ι → (ι → E) → ℝ → E) (i : ι) (f : ι → E) (x : ℝ) (hQ : Qtilde i 0 x = 0) :
    implicitKineticReconstructGeneral PKin Qtilde i f 0 x = PKin i f x := by
  rw [implicitKineticReconstructGeneral_def, hQ, add_zero]

section GroupReconstruction
variable {E : Type*} [AddCommGroup E]

/-- Piecewise-constant temporal-fluctuation kinetic reconstruction `PKin_i(x) + fStar_i - f_i`. -/
def implicitKineticReconstruct {ι : Type*} (PKin : ι → (ι → E) → ℝ → E) (i : ι)
    (f fStar : ι → E) (x : ℝ) : E := PKin i f x + fStar i - f i

lemma implicitKineticReconstruct_def {ι : Type*} (PKin : ι → (ι → E) → ℝ → E) (i : ι)
    (f fStar : ι → E) (x : ℝ) :
    implicitKineticReconstruct PKin i f fStar x = PKin i f x + fStar i - f i := by rfl

/-- `implicitKineticReconstruct` specializes `implicitKineticReconstructGeneral` on `fStar - f`. -/
theorem implicitKineticReconstruct_eq_general {ι : Type*} (PKin : ι → (ι → E) → ℝ → E) (i : ι)
    (f fStar : ι → E) (x : ℝ) : implicitKineticReconstruct PKin i f fStar x =
      implicitKineticReconstructGeneral PKin (fun j g _ ↦ g j) i f (fun j ↦ fStar j - f j) x := by
  rw [implicitKineticReconstruct_def, implicitKineticReconstructGeneral_def, add_sub_assoc]

/-- At `fStar = f`, `implicitKineticReconstruct` coincides with `PKin`. -/
@[simp] theorem implicitKineticReconstruct_self {ι : Type*} (PKin : ι → (ι → E) → ℝ → E) (i : ι)
    (f : ι → E) (x : ℝ) : implicitKineticReconstruct PKin i f f x = PKin i f x :=
  add_sub_cancel_right (PKin i f x) (f i)

/-- Spatial well-balanced kinetic reconstruction
`mEq(u_i^e(x)) + Q_i(x; {f_j - mEq(avg(u_i^e)_j)})`. -/
def wbKineticReconstruct (mEq : E → E) (avg : (ℝ → E) → ℤ → E) (Q : ℤ → (ℤ → E) → ℝ → E)
    (uLoc : ℤ → ℝ → E) (i : ℤ) (f : ℤ → E) (x : ℝ) : E :=
  mEq (uLoc i x) + Q i (fun j ↦ f j - mEq (avg (uLoc i) j)) x

lemma wbKineticReconstruct_def (mEq : E → E) (avg : (ℝ → E) → ℤ → E) (Q : ℤ → (ℤ → E) → ℝ → E)
    (uLoc : ℤ → ℝ → E) (i : ℤ) (f : ℤ → E) (x : ℝ) : wbKineticReconstruct mEq avg Q uLoc i f x =
      mEq (uLoc i x) + Q i (fun j ↦ f j - mEq (avg (uLoc i) j)) x := by rfl

/-- When `uLoc i = uEq` and `Q` is zero-exact, `wbKineticReconstruct` reproduces `mEq(uEq(x))`. -/
theorem wbKineticReconstruct_equilibrium (mEq : E → E) (avg : (ℝ → E) → ℤ → E)
    {Q : ℤ → (ℤ → E) → ℝ → E} (hQ : IsZeroExactReconstruction Q) {uLoc : ℤ → ℝ → E}
    {uEq : ℝ → E} {i : ℤ} (huLoc : uLoc i = uEq) (x : ℝ) :
    wbKineticReconstruct mEq avg Q uLoc i (fun j ↦ mEq (avg uEq j)) x = mEq (uEq x) := by
  rw [wbKineticReconstruct_def, huLoc]; simp only [sub_self]
  rw [show (fun _ : ℤ ↦ (0 : E)) = 0 from rfl, (isZeroExactReconstruction_iff.mp hQ) i x, add_zero]

/-- Left-going implicit upwind numerical flux `F_{-,i+1/2}^{n,*} = P_{-,i+1}^{n,*}(x_{i+1/2})`. -/
noncomputable def implicitUpwindFluxNeg (x₀ dx : ℝ) (PNeg : ℤ → (ℤ → E) → ℝ → E)
    (fNeg fNegStar : ℤ → E) (i : ℤ) : E :=
  implicitKineticReconstruct PNeg (i + 1) fNeg fNegStar (cellRight x₀ dx i)

/-- Right-going implicit upwind numerical flux `F_{+,i+1/2}^{n,*} = P_{+,i}^{n,*}(x_{i+1/2})`. -/
noncomputable def implicitUpwindFluxPos (x₀ dx : ℝ) (PPos : ℤ → (ℤ → E) → ℝ → E)
    (fPos fPosStar : ℤ → E) (i : ℤ) : E :=
  implicitKineticReconstruct PPos i fPos fPosStar (cellRight x₀ dx i)

end GroupReconstruction

/-! ### Backward Euler Implicit Upwind Fluctuation Transport and Linear Solvability -/

section ImplicitFV
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Solution predicate for backward Euler implicit upwind fluctuation transport on
`{1, ..., Nx}`. -/
def IsImplicitFVTransportSol (x₀ dx : ℝ) (Nx : ℤ) (lam dt : ℝ)
    (PNeg PPos : ℤ → (ℤ → E) → ℝ → E) (fEqNeg fEqPos : ℤ → ℝ → E)
    (fNeg fPos fNegStar fPosStar : ℤ → E) : Prop :=
  let ν := lam * dt / dx
  ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
    fNegStar i = fNeg i + ν • (implicitUpwindFluxNeg x₀ dx PNeg fNeg fNegStar i -
        implicitUpwindFluxNeg x₀ dx PNeg fNeg fNegStar (i - 1)) -
      ν • (fEqNeg i (cellRight x₀ dx i) - fEqNeg i (cellLeft x₀ dx i)) ∧
    fPosStar i = fPos i - ν • (implicitUpwindFluxPos x₀ dx PPos fPos fPosStar i -
        implicitUpwindFluxPos x₀ dx PPos fPos fPosStar (i - 1)) +
      ν • (fEqPos i (cellRight x₀ dx i) - fEqPos i (cellLeft x₀ dx i))

@[simp] lemma isImplicitFVTransportSol_iff {x₀ dx : ℝ} {Nx : ℤ} {lam dt : ℝ}
    {PNeg PPos : ℤ → (ℤ → E) → ℝ → E} {fEqNeg fEqPos : ℤ → ℝ → E}
    {fNeg fPos fNegStar fPosStar : ℤ → E} :
    IsImplicitFVTransportSol x₀ dx Nx lam dt PNeg PPos fEqNeg fEqPos fNeg fPos fNegStar fPosStar ↔
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      fNegStar i = fNeg i + (lam * dt / dx) • (implicitUpwindFluxNeg x₀ dx PNeg fNeg fNegStar i -
          implicitUpwindFluxNeg x₀ dx PNeg fNeg fNegStar (i - 1)) -
        (lam * dt / dx) • (fEqNeg i (cellRight x₀ dx i) - fEqNeg i (cellLeft x₀ dx i)) ∧
      fPosStar i = fPos i - (lam * dt / dx) • (implicitUpwindFluxPos x₀ dx PPos fPos fPosStar i -
          implicitUpwindFluxPos x₀ dx PPos fPos fPosStar (i - 1)) +
        (lam * dt / dx) • (fEqPos i (cellRight x₀ dx i) - fEqPos i (cellLeft x₀ dx i)) := by rfl

/-- Explicit time-`t^n` residual right-hand side for the left-going implicit transport system. -/
noncomputable def implicitFVRHSNeg (x₀ dx lam dt : ℝ) (PNeg : ℤ → (ℤ → E) → ℝ → E)
    (fEqNeg : ℤ → ℝ → E) (fNeg : ℤ → E) (i : ℤ) : E :=
  (lam * dt / dx) • (PNeg (i + 1) fNeg (cellRight x₀ dx i) - PNeg i fNeg (cellLeft x₀ dx i)) -
    (lam * dt / dx) • (fEqNeg i (cellRight x₀ dx i) - fEqNeg i (cellLeft x₀ dx i))

/-- Explicit time-`t^n` residual right-hand side for the right-going implicit transport system. -/
noncomputable def implicitFVRHSPos (x₀ dx lam dt : ℝ) (PPos : ℤ → (ℤ → E) → ℝ → E)
    (fEqPos : ℤ → ℝ → E) (fPos : ℤ → E) (i : ℤ) : E :=
  (lam * dt / dx) • (fEqPos i (cellRight x₀ dx i) - fEqPos i (cellLeft x₀ dx i)) -
    (lam * dt / dx) • (PPos i fPos (cellRight x₀ dx i) - PPos (i - 1) fPos (cellLeft x₀ dx i))

private lemma bidiag_fluctuation_iff (μ : ℝ) (f fStar g gStar rhs : E) :
    fStar = f + rhs + μ • ((gStar - g) - (fStar - f)) ↔
      (1 + μ) • (fStar - f) - μ • (gStar - g) = rhs := by
  constructor <;> intro h
  · calc
      (1 + μ) • (fStar - f) - μ • (gStar - g)
          = (fStar - f) - μ • ((gStar - g) - (fStar - f)) := by module
      _ = (f + rhs + μ • ((gStar - g) - (fStar - f)) - f) -
            μ • ((gStar - g) - (fStar - f)) := by nth_rw 1 [h]
      _ = rhs := by module
  · rw [← h]; module

/-- Exact linear bidiagonal reformulation of `IsImplicitFVTransportSol` in terms of `δf_±`. -/
theorem isImplicitFVTransportSol_iff_bidiag (x₀ dx : ℝ) (Nx : ℤ) (lam dt : ℝ)
    (PNeg PPos : ℤ → (ℤ → E) → ℝ → E) (fEqNeg fEqPos : ℤ → ℝ → E)
    (fNeg fPos fNegStar fPosStar : ℤ → E) :
    IsImplicitFVTransportSol x₀ dx Nx lam dt PNeg PPos fEqNeg fEqPos fNeg fPos fNegStar fPosStar ↔
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      (1 + lam * dt / dx) • (fNegStar i - fNeg i) -
          (lam * dt / dx) • (fNegStar (i + 1) - fNeg (i + 1)) =
        implicitFVRHSNeg x₀ dx lam dt PNeg fEqNeg fNeg i ∧
      (1 + lam * dt / dx) • (fPosStar i - fPos i) -
          (lam * dt / dx) • (fPosStar (i - 1) - fPos (i - 1)) =
        implicitFVRHSPos x₀ dx lam dt PPos fEqPos fPos i := by
  rw [isImplicitFVTransportSol_iff]; refine forall₂_congr fun i _ ↦ ?_
  dsimp only [implicitUpwindFluxNeg, implicitUpwindFluxPos, implicitKineticReconstruct,
    implicitFVRHSNeg, implicitFVRHSPos]
  rw [sub_add_cancel, cellRight_sub_one_eq_cellLeft, ← bidiag_fluctuation_iff,
    ← bidiag_fluctuation_iff]
  exact and_congr (iff_of_eq (congrArg (fNegStar i = ·) (by module)))
    (iff_of_eq (congrArg (fPosStar i = ·) (by module)))

private noncomputable def sweepPosAux (ν : ℝ) (rhs : ℤ → E) : ℕ → E
  | 0 => 0
  | k + 1 => (1 + ν)⁻¹ • (rhs ((k : ℤ) + 1) + ν • sweepPosAux ν rhs k)

/-- Forward bidiagonal sweep marching `1 → Nx` for `(1 + ν) δ_i - ν δ_{i-1} = rhs_i` (`δ_0 = 0`). -/
noncomputable def implicitFVSweepPos (ν : ℝ) (rhs : ℤ → E) (i : ℤ) : E := sweepPosAux ν rhs i.toNat

/-- Backward bidiagonal sweep marching `Nx → 1` for `(1 + ν) δ_i - ν δ_{i+1} = rhs_i`. -/
noncomputable def implicitFVSweepNeg (Nx : ℤ) (ν : ℝ) (rhs : ℤ → E) (i : ℤ) : E :=
  implicitFVSweepPos ν (fun j ↦ rhs (Nx + 1 - j)) (Nx + 1 - i)

@[simp] theorem implicitFVSweepPos_zero (ν : ℝ) (rhs : ℤ → E) :
    implicitFVSweepPos ν rhs 0 = 0 := by rfl

/-- Recurrence `δ_i = (1 + ν)⁻¹ (rhs_i + ν δ_{i-1})` of `implicitFVSweepPos` for all `1 ≤ i`. -/
theorem implicitFVSweepPos_step (ν : ℝ) (rhs : ℤ → E) {i : ℤ} (hi : 1 ≤ i) :
    implicitFVSweepPos ν rhs i = (1 + ν)⁻¹ • (rhs i + ν • implicitFVSweepPos ν rhs (i - 1)) := by
  unfold implicitFVSweepPos
  rw [show i.toNat = (i - 1).toNat + 1 by omega, sweepPosAux,
    show (((i - 1).toNat : ℤ) + 1) = i by omega]

/-- For `1 + ν ≠ 0` and `1 ≤ i`, `implicitFVSweepPos` solves `(1 + ν) δ_i - ν δ_{i-1} = rhs_i`. -/
theorem implicitFVSweepPos_bidiag {ν : ℝ} (hν : 1 + ν ≠ 0) (rhs : ℤ → E) {i : ℤ} (hi : 1 ≤ i) :
    (1 + ν) • implicitFVSweepPos ν rhs i - ν • implicitFVSweepPos ν rhs (i - 1) = rhs i := by
  rw [implicitFVSweepPos_step ν rhs hi, smul_smul, mul_inv_cancel₀ hν, one_smul]; abel

/-- Uniqueness of the forward bidiagonal system on `{1, ..., Nx}` with `δ 0 = 0` (`1 + ν ≠ 0`). -/
theorem eq_implicitFVSweepPos_of_bidiag {ν : ℝ} (hν : 1 + ν ≠ 0) (Nx : ℤ) {rhs δ : ℤ → E}
    (h0 : δ 0 = 0) (hsol : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, (1 + ν) • δ i - ν • δ (i - 1) = rhs i)
    {i : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) Nx) : δ i = implicitFVSweepPos ν rhs i := by
  rw [Finset.mem_Icc] at hi; obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) := ⟨i.toNat, by omega⟩
  induction k with
  | zero => simp [h0]
  | succ m ih =>
    have heq := hsol _ (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩)
    rw [Nat.cast_add, Nat.cast_one] at heq ⊢; rw [add_sub_cancel_right] at heq
    rw [implicitFVSweepPos_step ν rhs (by omega), add_sub_cancel_right,
      ← ih ⟨Nat.cast_nonneg m, by omega⟩, ← heq, sub_add_cancel, smul_smul,
      inv_mul_cancel₀ hν, one_smul]

/-- Unconditional discrete maximum (`ℓ^∞`) stability of `implicitFVSweepPos` for all `0 ≤ ν`. -/
theorem norm_implicitFVSweepPos_le {ν M : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) (Nx : ℤ) {rhs : ℤ → E}
    (hrhs : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ‖rhs i‖ ≤ M)
    {i : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) Nx) : ‖implicitFVSweepPos ν rhs i‖ ≤ M := by
  rw [Finset.mem_Icc] at hi; obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = (k : ℤ) := ⟨i.toNat, by omega⟩
  induction k with
  | zero => simpa using hM
  | succ m ih =>
    have hmem : ((m + 1 : ℕ) : ℤ) ∈ Finset.Icc (1 : ℤ) Nx := Finset.mem_Icc.mpr ⟨by omega, hi.2⟩
    have hpos : 0 < 1 + ν := by linarith
    rw [implicitFVSweepPos_step ν rhs (by omega), Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    have htri : ‖rhs ((m : ℤ) + 1) + ν • implicitFVSweepPos ν rhs (m : ℤ)‖ ≤ (1 + ν) * M := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hν, show (1 + ν) * M = M + ν * M by ring]
      exact add_le_add (by simpa [Nat.cast_add] using hrhs _ hmem)
        (mul_le_mul_of_nonneg_left (ih ⟨Nat.cast_nonneg m, by omega⟩) hν)
    exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hpos.le)).trans_eq
      (inv_mul_cancel_left₀ hpos.ne' M)

@[simp] theorem implicitFVSweepNeg_ghost (Nx : ℤ) (ν : ℝ) (rhs : ℤ → E) :
    implicitFVSweepNeg Nx ν rhs (Nx + 1) = 0 := by
  unfold implicitFVSweepNeg; rw [sub_self, implicitFVSweepPos_zero]

/-- For `1 + ν ≠ 0` and `i ≤ Nx`, `implicitFVSweepNeg` solves `(1 + ν) δ_i - ν δ_{i+1} = rhs_i`. -/
theorem implicitFVSweepNeg_bidiag {Nx : ℤ} {ν : ℝ} (hν : 1 + ν ≠ 0) (rhs : ℤ → E)
    {i : ℤ} (hi : i ≤ Nx) :
    (1 + ν) • implicitFVSweepNeg Nx ν rhs i - ν • implicitFVSweepNeg Nx ν rhs (i + 1) = rhs i := by
  unfold implicitFVSweepNeg
  rw [show Nx + 1 - (i + 1) = Nx + 1 - i - 1 by omega,
    implicitFVSweepPos_bidiag hν (fun j ↦ rhs (Nx + 1 - j)) (by omega),
    show Nx + 1 - (Nx + 1 - i) = i by omega]

/-- Uniqueness of the backward bidiagonal system on `{1, ..., Nx}` with `δ (Nx + 1) = 0`. -/
theorem eq_implicitFVSweepNeg_of_bidiag (Nx : ℤ) {ν : ℝ} (hν : 1 + ν ≠ 0) {rhs δ : ℤ → E}
    (hghost : δ (Nx + 1) = 0)
    (hsol : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, (1 + ν) • δ i - ν • δ (i + 1) = rhs i)
    {i : ℤ} (hi : i ∈ Finset.Icc (1 : ℤ) (Nx + 1)) : δ i = implicitFVSweepNeg Nx ν rhs i := by
  rw [Finset.mem_Icc] at hi; let δRef : ℤ → E := fun j ↦ δ (Nx + 1 - j)
  rw [show δ i = δRef (Nx + 1 - i) by simp [δRef]]
  refine eq_implicitFVSweepPos_of_bidiag (δ := δRef) hν Nx (by simpa [δRef] using hghost)
    (fun j hj ↦ ?_) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [Finset.mem_Icc] at hj
  simpa [δRef, show Nx + 1 - (j - 1) = Nx + 1 - j + 1 by omega] using
    hsol (Nx + 1 - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Unconditional discrete maximum (`ℓ^∞`) stability of `implicitFVSweepNeg` for all `0 ≤ ν`. -/
theorem norm_implicitFVSweepNeg_le (Nx : ℤ) {ν M : ℝ} (hν : 0 ≤ ν) (hM : 0 ≤ M) {rhs : ℤ → E}
    (hrhs : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ‖rhs i‖ ≤ M)
    {i : ℤ} (hi : i ∈ Finset.Icc (1 : ℤ) (Nx + 1)) : ‖implicitFVSweepNeg Nx ν rhs i‖ ≤ M := by
  rw [Finset.mem_Icc] at hi
  refine norm_implicitFVSweepPos_le hν hM Nx (fun j hj ↦ ?_)
    (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  rw [Finset.mem_Icc] at hj; exact hrhs _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)

/-- Explicit solver for backward Euler implicit finite volume transport on `{1, ..., Nx}`. -/
noncomputable def implicitFVTransportStep (x₀ dx : ℝ) (Nx : ℤ) (lam dt : ℝ)
    (PNeg PPos : ℤ → (ℤ → E) → ℝ → E) (fEqNeg fEqPos : ℤ → ℝ → E)
    (f : (ℤ → E) × (ℤ → E)) : (ℤ → E) × (ℤ → E) :=
  let ν := lam * dt / dx
  (fun i ↦ f.1 i + implicitFVSweepNeg Nx ν (implicitFVRHSNeg x₀ dx lam dt PNeg fEqNeg f.1) i,
   fun i ↦ f.2 i + implicitFVSweepPos ν (implicitFVRHSPos x₀ dx lam dt PPos fEqPos f.2) i)

/-- Unconditional existence and uniqueness of the backward Euler implicit transport solution on
`{1, ..., Nx}` for all `0 < dx`, `0 ≤ lam`, and `0 ≤ dt`, with zero upper time-step restriction. -/
theorem isImplicitFVTransportSol_implicitFVTransportStep_and_unique
    {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ) {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (PNeg PPos : ℤ → (ℤ → E) → ℝ → E) (fEqNeg fEqPos : ℤ → ℝ → E) (fNeg fPos : ℤ → E) :
    let sol := implicitFVTransportStep x₀ dx Nx lam dt PNeg PPos fEqNeg fEqPos (fNeg, fPos)
    IsImplicitFVTransportSol x₀ dx Nx lam dt PNeg PPos fEqNeg fEqPos fNeg fPos sol.1 sol.2 ∧
      ∀ gNeg gPos : ℤ → E,
        IsImplicitFVTransportSol x₀ dx Nx lam dt PNeg PPos fEqNeg fEqPos fNeg fPos gNeg gPos →
        gNeg (Nx + 1) = fNeg (Nx + 1) → gPos 0 = fPos 0 →
        ∀ i ∈ Finset.Icc (1 : ℤ) Nx, gNeg i = sol.1 i ∧ gPos i = sol.2 i := by
  dsimp only
  have h1ν : 1 + lam * dt / dx ≠ 0 := by linarith [div_nonneg (mul_nonneg hlam hdt) hdx.le]
  refine ⟨?_, fun gNeg gPos hsol hgN hgP i hi ↦ ?_⟩
  · rw [isImplicitFVTransportSol_iff_bidiag]; dsimp only [implicitFVTransportStep]
    intro i hi; rw [Finset.mem_Icc] at hi; simp only [add_sub_cancel_left]
    exact ⟨implicitFVSweepNeg_bidiag h1ν _ hi.2, implicitFVSweepPos_bidiag h1ν _ hi.1⟩
  · rw [isImplicitFVTransportSol_iff_bidiag] at hsol; rw [Finset.mem_Icc] at hi
    exact ⟨eq_add_of_sub_eq' (eq_implicitFVSweepNeg_of_bidiag (δ := fun j ↦ gNeg j - fNeg j)
        Nx h1ν (sub_eq_zero.mpr hgN) (fun j hj ↦ (hsol j hj).1)
        (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)),
      eq_add_of_sub_eq' (eq_implicitFVSweepPos_of_bidiag (δ := fun j ↦ gPos j - fPos j)
        h1ν Nx (sub_eq_zero.mpr hgP) (fun j hj ↦ (hsol j hj).2)
        (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩))⟩

/-! ### Periodic Cyclic Bidiagonal Solver on `Fin Nx` -/

/-- Closed-form inverse of `(1 + ν) I - ν shift` on `Fin Nx` via the cyclic Neumann sum. -/
noncomputable def periodicBidiagSolve {Nx : ℕ} (ν : ℝ)
    (shift : Fin Nx → Fin Nx) (rhs : Fin Nx → E) (i : Fin Nx) : E :=
  let r := ν / (1 + ν)
  ((1 + ν) * (1 - r ^ Nx))⁻¹ • ∑ k : Fin Nx, r ^ (k : ℕ) • rhs (shift^[(k : ℕ)] i)

lemma periodicBidiagSolve_def {Nx : ℕ} (ν : ℝ)
    (shift : Fin Nx → Fin Nx) (rhs : Fin Nx → E) (i : Fin Nx) :
    periodicBidiagSolve ν shift rhs i = ((1 + ν) * (1 - (ν / (1 + ν)) ^ Nx))⁻¹ •
      ∑ k : Fin Nx, (ν / (1 + ν)) ^ (k : ℕ) • rhs (shift^[(k : ℕ)] i) := by rfl

private lemma fin_sum_eq_sum_range {Nx : ℕ} {M : Type*} [AddCommMonoid M] (g : ℕ → M) :
    (∑ k : Fin Nx, g (k : ℕ)) = ∑ k ∈ Finset.range Nx, g k :=
  Finset.sum_bij (fun (k : Fin Nx) _ ↦ (k : ℕ)) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
    (fun _ _ _ _ h ↦ Fin.ext h) (fun b hb ↦ ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma sum_range_pow_shift_sub {Nx : ℕ} (r : ℝ) (shift : Fin Nx → Fin Nx)
    (hper : ∀ j : Fin Nx, shift^[Nx] j = j) (v : Fin Nx → E) (i : Fin Nx) :
    (∑ k ∈ Finset.range Nx, (r ^ k • v (shift^[k] i) - r ^ (k + 1) • v (shift^[k + 1] i))) =
      (1 - r ^ Nx) • v i := by
  have htel : ∀ n : ℕ, (∑ k ∈ Finset.range n,
      (r ^ k • v (shift^[k] i) - r ^ (k + 1) • v (shift^[k + 1] i))) =
        v i - r ^ n • v (shift^[n] i) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; abel
  rw [htel Nx, hper i, sub_smul, one_smul]

/-- Existence and uniqueness of `(1 + ν) δ_i - ν δ_{shift i} = rhs_i` on `Fin Nx`
(`[NeZero Nx]`). -/
theorem periodicBidiagSolve_spec_and_unique {Nx : ℕ} [NeZero Nx] {ν : ℝ} (hν : 0 ≤ ν)
    {shift : Fin Nx → Fin Nx} (hper : ∀ j : Fin Nx, shift^[Nx] j = j) (rhs : Fin Nx → E) :
    (∀ i : Fin Nx, (1 + ν) • periodicBidiagSolve ν shift rhs i -
        ν • periodicBidiagSolve ν shift rhs (shift i) = rhs i) ∧
    (∀ δ : Fin Nx → E, (∀ i : Fin Nx, (1 + ν) • δ i - ν • δ (shift i) = rhs i) →
        δ = periodicBidiagSolve ν shift rhs) := by
  set r := ν / (1 + ν); have h1ν : 0 < 1 + ν := by linarith
  have hden : 0 < 1 - r ^ Nx := sub_pos.mpr
    (pow_lt_one₀ (div_nonneg hν h1ν.le) ((div_lt_one h1ν).mpr (by linarith)) (NeZero.ne Nx))
  refine ⟨fun i ↦ ?_, fun δ hsol ↦ funext fun i ↦ ?_⟩
  · rw [periodicBidiagSolve_def, periodicBidiagSolve_def,
      fin_sum_eq_sum_range (fun n ↦ r ^ n • rhs (shift^[n] i)),
      fin_sum_eq_sum_range (fun n ↦ r ^ n • rhs (shift^[n] (shift i))), smul_smul, smul_smul,
      show (1 + ν) * ((1 + ν) * (1 - r ^ Nx))⁻¹ = (1 - r ^ Nx)⁻¹ by
        rw [mul_inv, mul_inv_cancel_left₀ h1ν.ne'],
      show ν * ((1 + ν) * (1 - r ^ Nx))⁻¹ = (1 - r ^ Nx)⁻¹ * r by
        rw [mul_inv]; dsimp only [r]; rw [div_eq_mul_inv]; ring,
      mul_smul, ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib,
      (Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul, ← pow_succ', Function.iterate_succ_apply]
        ).trans (sum_range_pow_shift_sub r shift hper rhs i),
      smul_smul, inv_mul_cancel₀ hden.ne', one_smul]
  · have hstep : ∀ k : ℕ, r ^ k • δ (shift^[k] i) - r ^ (k + 1) • δ (shift^[k + 1] i) =
        (1 + ν)⁻¹ • (r ^ k • rhs (shift^[k] i)) := fun k ↦ by
      rw [← hsol (shift^[k] i), Function.iterate_succ_apply', pow_succ,
        show r = ν * (1 + ν)⁻¹ from div_eq_mul_inv ν (1 + ν), smul_sub, smul_sub, smul_smul,
        smul_smul, smul_smul, smul_smul]
      congr 2; · field_simp [h1ν.ne']
      · ring
    have hsum := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.range Nx) ↦ hstep k)
    rw [sum_range_pow_shift_sub r shift hper δ i, ← Finset.smul_sum] at hsum
    rw [periodicBidiagSolve_def, fin_sum_eq_sum_range (fun n ↦ r ^ n • rhs (shift^[n] i)),
      show δ i = (1 - r ^ Nx)⁻¹ • ((1 - r ^ Nx) • δ i) by
        rw [smul_smul, inv_mul_cancel₀ hden.ne', one_smul],
      hsum, smul_smul, mul_inv_rev]

/-- Periodic implicit transport solution predicate on `Fin Nx` (`[NeZero Nx]`). -/
def IsPeriodicImplicitFVTransportSol {Nx : ℕ} [NeZero Nx] (x₀ dx lam dt : ℝ)
    (PNeg PPos : Fin Nx → (Fin Nx → E) → ℝ → E) (fEqNeg fEqPos : Fin Nx → ℝ → E)
    (fNeg fPos fNegStar fPosStar : Fin Nx → E) : Prop :=
  let ν := lam * dt / dx
  ∀ i : Fin Nx,
    (1 + ν) • (fNegStar i - fNeg i) - ν • (fNegStar (i + 1) - fNeg (i + 1)) =
      ν • (PNeg (i + 1) fNeg (cellLeft x₀ dx ((i + 1 : Fin Nx) : ℕ)) -
        PNeg i fNeg (cellLeft x₀ dx (i : ℕ))) -
      ν • (fEqNeg i (cellRight x₀ dx (i : ℕ)) - fEqNeg i (cellLeft x₀ dx (i : ℕ))) ∧
    (1 + ν) • (fPosStar i - fPos i) - ν • (fPosStar (i - 1) - fPos (i - 1)) =
      ν • (fEqPos i (cellRight x₀ dx (i : ℕ)) - fEqPos i (cellLeft x₀ dx (i : ℕ))) -
      ν • (PPos i fPos (cellRight x₀ dx (i : ℕ)) -
        PPos (i - 1) fPos (cellRight x₀ dx ((i - 1 : Fin Nx) : ℕ)))

private lemma fin_shift_iterate {Nx : ℕ} [NeZero Nx] (j : Fin Nx) :
    (fun k : Fin Nx ↦ k + 1)^[Nx] j = j ∧ (fun k : Fin Nx ↦ k - 1)^[Nx] j = j := by
  have hval : ∀ m : ℕ, (((fun k : Fin Nx ↦ k + 1)^[m] j) : ℕ) = (j + m) % Nx := fun m ↦ by
    induction m with
    | zero => exact (Nat.mod_eq_of_lt j.isLt).symm
    | succ n ih =>
      rw [Function.iterate_succ_apply', Fin.val_add, ih]
      exact (Nat.add_mod (j + n) 1 Nx).symm.trans (by rw [Nat.add_assoc])
  have hpos : (fun k : Fin Nx ↦ k + 1)^[Nx] j = j :=
    Fin.ext ((hval Nx).trans ((Nat.add_mod_right j Nx).trans (Nat.mod_eq_of_lt j.isLt)))
  have hinv : ∀ m : ℕ, ∀ x : Fin Nx,
      (fun k : Fin Nx ↦ k - 1)^[m] ((fun k : Fin Nx ↦ k + 1)^[m] x) = x := fun m ↦ by
    induction m with
    | zero => intro _; rfl
    | succ n ih =>
      intro x; rw [Function.iterate_succ_apply, Function.iterate_succ_apply', add_sub_cancel_right]
      exact ih x
  exact ⟨hpos, by simpa only [hpos] using hinv Nx j⟩

/-- Unconditional existence and uniqueness of the periodic implicit finite volume transport
solution on `Fin Nx` (`[NeZero Nx]`) for all `0 < dx`, `0 ≤ lam`, and `0 ≤ dt`. -/
theorem existsUnique_isPeriodicImplicitFVTransportSol {Nx : ℕ} [NeZero Nx]
    {x₀ dx lam dt : ℝ} (hdx : 0 < dx) (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (PNeg PPos : Fin Nx → (Fin Nx → E) → ℝ → E) (fEqNeg fEqPos : Fin Nx → ℝ → E)
    (fNeg fPos : Fin Nx → E) : ∃! sol : (Fin Nx → E) × (Fin Nx → E),
      IsPeriodicImplicitFVTransportSol x₀ dx lam dt PNeg PPos fEqNeg fEqPos fNeg fPos sol.1 sol.2 :=
  by
  set ν := lam * dt / dx; have hν : 0 ≤ ν := div_nonneg (mul_nonneg hlam hdt) hdx.le
  let rhsN : Fin Nx → E := fun i ↦
    ν • (PNeg (i + 1) fNeg (cellLeft x₀ dx ((i + 1 : Fin Nx) : ℕ)) -
      PNeg i fNeg (cellLeft x₀ dx (i : ℕ))) -
    ν • (fEqNeg i (cellRight x₀ dx (i : ℕ)) - fEqNeg i (cellLeft x₀ dx (i : ℕ)))
  let rhsP : Fin Nx → E := fun i ↦
    ν • (fEqPos i (cellRight x₀ dx (i : ℕ)) - fEqPos i (cellLeft x₀ dx (i : ℕ))) -
    ν • (PPos i fPos (cellRight x₀ dx (i : ℕ)) -
      PPos (i - 1) fPos (cellRight x₀ dx ((i - 1 : Fin Nx) : ℕ)))
  obtain ⟨hNsol, hNuniq⟩ :=
    periodicBidiagSolve_spec_and_unique hν (fun j : Fin Nx ↦ (fin_shift_iterate j).1) rhsN
  obtain ⟨hPsol, hPuniq⟩ :=
    periodicBidiagSolve_spec_and_unique hν (fun j : Fin Nx ↦ (fin_shift_iterate j).2) rhsP
  refine ⟨(fun i ↦ fNeg i + periodicBidiagSolve ν (· + 1) rhsN i,
    fun i ↦ fPos i + periodicBidiagSolve ν (· - 1) rhsP i),
    fun i ↦ by simp only [add_sub_cancel_left]; exact ⟨hNsol i, hPsol i⟩, ?_⟩
  rintro ⟨gNeg, gPos⟩ hsol
  have hgN := hNuniq (fun i ↦ gNeg i - fNeg i) (fun i ↦ (hsol i).1)
  have hgP := hPuniq (fun i ↦ gPos i - fPos i) (fun i ↦ (hsol i).2)
  exact Prod.ext (funext fun i ↦ eq_add_of_sub_eq' (congr_fun hgN i))
    (funext fun i ↦ eq_add_of_sub_eq' (congr_fun hgP i))

/-! ### Exact Well-Balancedness of First- and Second-Order Implicit FV Schemes -/

private lemma implicitFVRHS_equilibrium_eq_zero {x₀ dx : ℝ} (hdx : 0 ≤ dx) (lam dt : ℝ)
    (PNeg PPos : ℤ → (ℤ → E) → ℝ → E) (fEqNeg fEqPos : ℤ → ℝ → E) {fNeg fPos : ℤ → E}
    {mNegEq mPosEq : ℝ → E} {i : ℤ}
    (hNi : ∀ x ∈ closedCell x₀ dx i, PNeg i fNeg x = mNegEq x)
    (hNsucc : ∀ x ∈ closedCell x₀ dx (i + 1), PNeg (i + 1) fNeg x = mNegEq x)
    (hPpred : ∀ x ∈ closedCell x₀ dx (i - 1), PPos (i - 1) fPos x = mPosEq x)
    (hPi : ∀ x ∈ closedCell x₀ dx i, PPos i fPos x = mPosEq x)
    (hfN : fEqNeg i = mNegEq) (hfP : fEqPos i = mPosEq) :
    implicitFVRHSNeg x₀ dx lam dt PNeg fEqNeg fNeg i = 0 ∧
      implicitFVRHSPos x₀ dx lam dt PPos fEqPos fPos i = 0 := by
  dsimp only [implicitFVRHSNeg, implicitFVRHSPos]
  rw [hfN, hfP, hNi _ (cellLeft_mem_closedCell x₀ hdx i), hPi _ (cellRight_mem_closedCell x₀ hdx i)]
  have hxR : PNeg (i + 1) fNeg (cellRight x₀ dx i) = mNegEq (cellRight x₀ dx i) := by
    rw [cellRight_eq_cellLeft_add_one]; exact hNsucc _ (cellLeft_mem_closedCell x₀ hdx (i + 1))
  have hxL : PPos (i - 1) fPos (cellLeft x₀ dx i) = mPosEq (cellLeft x₀ dx i) := by
    rw [← cellRight_sub_one_eq_cellLeft]; exact hPpred _ (cellRight_mem_closedCell x₀ hdx (i - 1))
  rw [hxR, hxL, sub_self, sub_self]; exact ⟨rfl, rfl⟩

/-- Direct verification that `fNegStar = fNeg` and `fPosStar = fPos` solve the backward Euler
implicit transport system whenever `PNeg` and `PPos` reproduce `m_± ∘ uEq` on closed cells. -/
theorem isImplicitFVTransportSol_equilibrium {x₀ dx : ℝ} (hdx : 0 ≤ dx) (Nx : ℤ)
    (flux : E → E) (lam dt : ℝ) {PNeg PPos : ℤ → (ℤ → E) → ℝ → E}
    {fEqNeg fEqPos : ℤ → ℝ → E} {fNeg fPos : ℤ → E} {uEq : ℝ → E}
    (hNeg : ∀ i : ℤ, ∀ x ∈ closedCell x₀ dx i, PNeg i fNeg x = kineticEqNeg flux lam (uEq x))
    (hPos : ∀ i : ℤ, ∀ x ∈ closedCell x₀ dx i, PPos i fPos x = kineticEqPos flux lam (uEq x))
    (hfEqN : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, fEqNeg i = fun x ↦ kineticEqNeg flux lam (uEq x))
    (hfEqP : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, fEqPos i = fun x ↦ kineticEqPos flux lam (uEq x)) :
    IsImplicitFVTransportSol x₀ dx Nx lam dt PNeg PPos fEqNeg fEqPos fNeg fPos fNeg fPos := by
  rw [isImplicitFVTransportSol_iff_bidiag]; intro i hi; simp only [sub_self, smul_zero]
  obtain ⟨hN0, hP0⟩ := implicitFVRHS_equilibrium_eq_zero hdx lam dt PNeg PPos fEqNeg fEqPos
    (hNeg i) (hNeg (i + 1)) (hPos (i - 1)) (hPos i) (hfEqN i hi) (hfEqP i hi)
  exact ⟨hN0.symm, hP0.symm⟩

/-- Specialization of `isImplicitFVTransportSol_equilibrium` when `PNeg` and `PPos` satisfy
`IsClosedCellWellBalanced` for `m_± ∘ uEq`. -/
theorem isImplicitFVTransportSol_equilibrium_of_closedCellWB {x₀ dx : ℝ} (hdx : 0 ≤ dx)
    (Nx : ℤ) (flux : E → E) (lam dt : ℝ) {avg : (ℝ → E) → ℤ → E}
    {PNeg PPos : ℤ → (ℤ → E) → ℝ → E} {uEq : ℝ → E}
    (hwbNeg : IsClosedCellWellBalanced x₀ dx avg PNeg (fun x ↦ kineticEqNeg flux lam (uEq x)))
    (hwbPos : IsClosedCellWellBalanced x₀ dx avg PPos (fun x ↦ kineticEqPos flux lam (uEq x))) :
    IsImplicitFVTransportSol x₀ dx Nx lam dt PNeg PPos
      (fun _ x ↦ kineticEqNeg flux lam (uEq x)) (fun _ x ↦ kineticEqPos flux lam (uEq x))
      (avg (fun x ↦ kineticEqNeg flux lam (uEq x))) (avg (fun x ↦ kineticEqPos flux lam (uEq x)))
      (avg (fun x ↦ kineticEqNeg flux lam (uEq x)))
      (avg (fun x ↦ kineticEqPos flux lam (uEq x))) :=
  isImplicitFVTransportSol_equilibrium hdx Nx flux lam dt
    (isClosedCellWellBalanced_iff.mp hwbNeg) (isClosedCellWellBalanced_iff.mp hwbPos)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Relational step predicate for the first-order backward Euler implicit finite volume kinetic
scheme on `{1, ..., Nx}`, relating macroscopic cell averages `uBar` and `uNext` via
`IsImplicitFVTransportSol`, `IsCrankNicolsonSourceSol`, and kinetic projection without localization
domains or uniqueness hypotheses. -/
def IsImplicitFVStep {m : ℕ} (B : BalanceLaw m) (x₀ dx : ℝ) (Nx : ℤ) (lam omega dt : ℝ)
    (avg : (ℝ → State m) → ℤ → State m) (uLoc : (ℤ → State m) → ℤ → ℝ → State m)
    (PNeg PPos : ℤ → (ℤ → State m) → ℝ → State m) (uBar uNext : ℤ → State m) : Prop :=
  let fNeg := fun j ↦ kineticEqNeg B.flux lam (uBar j)
  let fPos := fun j ↦ kineticEqPos B.flux lam (uBar j)
  ∃ fNegStar fPosStar uNextStar : ℤ → State m,
    IsImplicitFVTransportSol x₀ dx Nx lam dt PNeg PPos
      (fun i x ↦ kineticEqNeg B.flux lam (uLoc uBar i x))
      (fun i x ↦ kineticEqPos B.flux lam (uLoc uBar i x)) fNeg fPos fNegStar fPosStar ∧
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i)
        (fNegStar i + fPosStar i) (avg (uLoc uBar i) i) (uNextStar i) ∧
      uNext i =
        kineticProjectionNeg B.flux lam omega (fNegStar i) (fNegStar i + fPosStar i) (uNextStar i) +
        kineticProjectionPos B.flux lam omega (fPosStar i) (fNegStar i + fPosStar i) (uNextStar i)

/-- Unconditional relational equilibrium preservation of `IsImplicitFVStep` at `(avg uEq, avg uEq)`
for any stationary solution `uEq ∈ family`, `0 ≤ dx`, and closed-cell exact kinetic reconstructions
`PNeg` and `PPos`, with zero Courant or Crank-Nicolson uniqueness restrictions. -/
theorem isImplicitFVStep_equilibrium {m : ℕ} (B : BalanceLaw m)
    {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (huEqStat : B.IsStationarySolution uEq) (huEqFam : uEq ∈ family)
    {x₀ dx : ℝ} (hdx : 0 ≤ dx) (Nx : ℤ) (lam omega dt : ℝ)
    {avg : (ℝ → State m) → ℤ → State m} (hrec : HasUniqueCellAvgRecovery family avg)
    {PNeg PPos : ℤ → (ℤ → State m) → ℝ → State m}
    (hNeg : ∀ i : ℤ, ∀ x ∈ closedCell x₀ dx i,
      PNeg i (fun j ↦ kineticEqNeg B.flux lam (avg uEq j)) x = kineticEqNeg B.flux lam (uEq x))
    (hPos : ∀ i : ℤ, ∀ x ∈ closedCell x₀ dx i,
      PPos i (fun j ↦ kineticEqPos B.flux lam (avg uEq j)) x = kineticEqPos B.flux lam (uEq x)) :
    IsImplicitFVStep B x₀ dx Nx lam omega dt avg
      (localStationary {v ∈ family | B.IsStationarySolution v} avg)
      PNeg PPos (avg uEq) (avg uEq) := by
  have hrec' : HasUniqueCellAvgRecovery {v ∈ family | B.IsStationarySolution v} avg :=
    (hasUniqueCellAvgRecovery_def _ _).mpr fun i _ hu₁ _ hu₂ h ↦
      (hasUniqueCellAvgRecovery_def _ _).mp hrec i _ hu₁.1 _ hu₂.1 h
  have huLoc := localStationary_eq_of_mem hrec' ⟨huEqFam, huEqStat⟩
  refine ⟨fun j ↦ kineticEqNeg B.flux lam (avg uEq j),
    fun j ↦ kineticEqPos B.flux lam (avg uEq j), avg uEq,
    isImplicitFVTransportSol_equilibrium hdx Nx B.flux lam dt hNeg hPos
      (fun i _ ↦ by ext x; rw [huLoc i]) (fun i _ ↦ by ext x; rw [huLoc i]),
    fun i _ ↦ ?_⟩
  rw [kineticEqNeg_add_kineticEqPos, huLoc i, kineticProjectionNeg_equilibrium,
    kineticProjectionPos_equilibrium, kineticEqNeg_add_kineticEqPos]
  exact ⟨isCrankNicolsonSourceSol_equilibrium B.source dt (cellMid x₀ dx i) (avg uEq i), rfl⟩

private lemma wbKinetic_sweeps_equilibrium_zero (flux : E → E) {x₀ dx : ℝ} (hdx : 0 ≤ dx)
    (Nx : ℤ) {lam dt μ : ℝ} (hμ : 0 ≤ μ) {avg : (ℝ → E) → ℤ → E}
    {uLoc : (ℤ → E) → ℤ → ℝ → E} {QNeg QPos : ℤ → (ℤ → E) → ℝ → E}
    (hQN : IsZeroExactReconstruction QNeg) (hQP : IsZeroExactReconstruction QPos)
    {uEq : ℝ → E} (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq) {i : ℤ}
    (hi : i ∈ Finset.Icc (1 : ℤ) Nx) :
    implicitFVSweepNeg Nx μ (implicitFVRHSNeg x₀ dx lam dt
        (wbKineticReconstruct (kineticEqNeg flux lam) avg QNeg (uLoc (avg uEq)))
        (fun k x ↦ kineticEqNeg flux lam (uLoc (avg uEq) k x))
        (fun j ↦ kineticEqNeg flux lam (avg uEq j))) i = 0 ∧
      implicitFVSweepPos μ (implicitFVRHSPos x₀ dx lam dt
        (wbKineticReconstruct (kineticEqPos flux lam) avg QPos (uLoc (avg uEq)))
        (fun k x ↦ kineticEqPos flux lam (uLoc (avg uEq) k x))
        (fun j ↦ kineticEqPos flux lam (avg uEq j))) i = 0 := by
  have hrhs := fun k : ℤ ↦ implicitFVRHS_equilibrium_eq_zero (x₀ := x₀) hdx lam dt
    (wbKineticReconstruct (kineticEqNeg flux lam) avg QNeg (uLoc (avg uEq)))
    (wbKineticReconstruct (kineticEqPos flux lam) avg QPos (uLoc (avg uEq)))
    (fun r x ↦ kineticEqNeg flux lam (uLoc (avg uEq) r x))
    (fun r x ↦ kineticEqPos flux lam (uLoc (avg uEq) r x))
    (fun x _ ↦ wbKineticReconstruct_equilibrium (kineticEqNeg flux lam) avg hQN (huLoc k) x)
    (fun x _ ↦ wbKineticReconstruct_equilibrium (kineticEqNeg flux lam) avg hQN (huLoc (k + 1)) x)
    (fun x _ ↦ wbKineticReconstruct_equilibrium (kineticEqPos flux lam) avg hQP (huLoc (k - 1)) x)
    (fun x _ ↦ wbKineticReconstruct_equilibrium (kineticEqPos flux lam) avg hQP (huLoc k) x)
    (by ext x; rw [huLoc k]) (by ext x; rw [huLoc k])
  rw [Finset.mem_Icc] at hi
  exact ⟨norm_le_zero_iff.mp (norm_implicitFVSweepNeg_le Nx hμ le_rfl
      (fun k _ ↦ by rw [(hrhs k).1, norm_zero]) (Finset.mem_Icc.mpr ⟨hi.1, by omega⟩)),
    norm_le_zero_iff.mp (norm_implicitFVSweepPos_le hμ le_rfl Nx
      (fun k _ ↦ by rw [(hrhs k).2, norm_zero]) (Finset.mem_Icc.mpr ⟨by omega, hi.2⟩))⟩

/-- First-order backward Euler implicit finite volume well-balanced kinetic scheme
`S_1^{imp,FV}(Δt) = R_2(Δt) ∘ T_1^{imp,FV}(Δt)` acting on macroscopic cell averages `uBar`. -/
noncomputable def implicitFVScheme {m : ℕ} (B : BalanceLaw m) (x₀ dx : ℝ) (Nx : ℤ) (lam omega : ℝ)
    (D : ℤ → Set (State m)) (avg : (ℝ → State m) → ℤ → State m)
    (uLoc : (ℤ → State m) → ℤ → ℝ → State m) (QNeg QPos : ℤ → (ℤ → State m) → ℝ → State m)
    (dt : ℝ) (uBar : ℤ → State m) : ℤ → State m :=
  let fInit := (fun j ↦ kineticEqNeg B.flux lam (uBar j), fun j ↦ kineticEqPos B.flux lam (uBar j))
  let uLocN := uLoc (fun j ↦ fInit.1 j + fInit.2 j)
  let fStar := implicitFVTransportStep x₀ dx Nx lam dt
    (wbKineticReconstruct (kineticEqNeg B.flux lam) avg QNeg uLocN)
    (wbKineticReconstruct (kineticEqPos B.flux lam) avg QPos uLocN)
    (fun i x ↦ kineticEqNeg B.flux lam (uLocN i x))
    (fun i x ↦ kineticEqPos B.flux lam (uLocN i x)) fInit
  let fNext := relaxationSourceStep B.flux B.source D (cellMid x₀ dx)
    (fun i ↦ avg (uLoc uBar i) i) lam omega dt fStar
  fun i ↦ fNext.1 i + fNext.2 i

/-- Equilibrium invariance of `implicitFVScheme` on `{1, ..., Nx}` for any stationary extension
selector `uLoc` recovering `uEq` at `avg uEq`, with zero upper Courant number restriction. -/
theorem implicitFVScheme_equilibrium {m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ} (hdx : 0 < dx)
    (Nx : ℤ) {lam omega dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (D : ℤ → Set (State m))
    {avg : (ℝ → State m) → ℤ → State m} {uLoc : (ℤ → State m) → ℤ → ℝ → State m}
    {QNeg QPos : ℤ → (ℤ → State m) → ℝ → State m} {uEq : ℝ → State m}
    (hQN : IsZeroExactReconstruction QNeg) (hQP : IsZeroExactReconstruction QPos)
    (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq)
    (huniq : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      implicitFVScheme B x₀ dx Nx lam omega D avg uLoc QNeg QPos dt (avg uEq) i = avg uEq i := by
  intro i hi
  obtain ⟨hN0, hP0⟩ := wbKinetic_sweeps_equilibrium_zero B.flux hdx.le Nx
    (div_nonneg (mul_nonneg hlam hdt) hdx.le) hQN hQP huLoc hi
  unfold implicitFVScheme implicitFVTransportStep; dsimp only
  rw [show (fun j ↦ kineticEqNeg B.flux lam (avg uEq j) + kineticEqPos B.flux lam (avg uEq j)) =
      avg uEq from funext fun j ↦ kineticEqNeg_add_kineticEqPos B.flux lam (avg uEq j),
    relaxationSourceStep_def]; dsimp only
  rw [hN0, hP0, add_zero, add_zero, kineticEqNeg_add_kineticEqPos, huLoc i,
    crankNicolsonSourceStep_equilibrium _ _ _ _ _ (huniq i hi),
    kineticProjectionNeg_equilibrium, kineticProjectionPos_equilibrium,
    kineticEqNeg_add_kineticEqPos]

/-- Exact well-balancedness of `implicitFVScheme` (`S_1^{imp,FV}(Δt)`) with stationary recovery
`localStationary {v ∈ family | B.IsStationarySolution v} avg` for every stationary solution
`uEq ∈ family` and all `0 < dx`, `0 ≤ lam`, `0 ≤ dt` (zero upper Courant restriction). -/
theorem implicitFVScheme_wellBalanced {m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ} (hdx : 0 < dx)
    (Nx : ℤ) {lam omega dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (D : ℤ → Set (State m))
    {avg : (ℝ → State m) → ℤ → State m} {QNeg QPos : ℤ → (ℤ → State m) → ℝ → State m}
    {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (huEqStat : B.IsStationarySolution uEq) (huEqFam : uEq ∈ family)
    (hrec : HasUniqueCellAvgRecovery family avg)
    (hQN : IsZeroExactReconstruction QNeg) (hQP : IsZeroExactReconstruction QPos)
    (huniq : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      implicitFVScheme B x₀ dx Nx lam omega D avg
        (localStationary {v ∈ family | B.IsStationarySolution v} avg) QNeg QPos dt (avg uEq) i =
        avg uEq i :=
  implicitFVScheme_equilibrium hdx Nx hlam hdt D hQN hQP
    (localStationary_eq_of_mem
      ((hasUniqueCellAvgRecovery_def {v ∈ family | B.IsStationarySolution v} avg).mpr
        fun i _ hu₁ _ hu₂ h ↦ (hasUniqueCellAvgRecovery_def family avg).mp hrec i _ hu₁.1 _ hu₂.1 h)
      ⟨huEqFam, huEqStat⟩) huniq

/-- Functional well-balancedness of `implicitFVScheme` on `{1, ..., Nx}` under cellwise local
Lipschitz continuity of `B.source` on `D i` with `|dt| * L i < 2`, with zero upper Courant
restriction on `lam * dt / dx`. -/
theorem implicitFVScheme_wellBalanced_of_lipschitzOn {m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ}
    (hdx : 0 < dx) (Nx : ℤ) {lam omega dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    (D : ℤ → Set (State m)) {avg : (ℝ → State m) → ℤ → State m}
    {QNeg QPos : ℤ → (ℤ → State m) → ℝ → State m}
    {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (huEqStat : B.IsStationarySolution uEq) (huEqFam : uEq ∈ family)
    (hrec : HasUniqueCellAvgRecovery family avg)
    (hQN : IsZeroExactReconstruction QNeg) (hQP : IsZeroExactReconstruction QPos)
    {L : ℤ → ℝ} (huEqMem : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, avg uEq i ∈ D i)
    (hlip : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, ∀ a ∈ D i, ∀ b ∈ D i,
      ‖B.source a (cellMid x₀ dx i) - B.source b (cellMid x₀ dx i)‖ ≤ L i * ‖a - b‖)
    (hstep : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, |dt| * L i < 2) :
    ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
      implicitFVScheme B x₀ dx Nx lam omega D avg
        (localStationary {v ∈ family | B.IsStationarySolution v} avg) QNeg QPos dt (avg uEq) i =
        avg uEq i :=
  implicitFVScheme_wellBalanced hdx Nx hlam hdt D huEqStat huEqFam hrec hQN hQP
    fun i hi _ hw hsol ↦
      eq_of_isCrankNicolsonSourceSol_on hw (huEqMem i hi) (hlip i hi) (hstep i hi) hsol
        (isCrankNicolsonSourceSol_equilibrium B.source dt (cellMid x₀ dx i) (avg uEq i))

/-- Solution predicate for second-order trapezoidal implicit upwind transport on `{1, ..., Nx}`. -/
def IsTrapezoidalFVTransportSol (x₀ dx : ℝ) (Nx : ℤ) (lam dt : ℝ)
    (PNeg PPos : ℤ → (ℤ → E) → ℝ → E) (fEqNeg fEqPos : ℤ → ℝ → E)
    (fNeg fPos fNegStar fPosStar : ℤ → E) : Prop :=
  let ν := lam * dt / dx
  ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
    fNegStar i = fNeg i + (ν / 2) • ((implicitUpwindFluxNeg x₀ dx PNeg fNeg fNeg i -
          implicitUpwindFluxNeg x₀ dx PNeg fNeg fNeg (i - 1)) +
        (implicitUpwindFluxNeg x₀ dx PNeg fNeg fNegStar i -
          implicitUpwindFluxNeg x₀ dx PNeg fNeg fNegStar (i - 1))) -
      ν • (fEqNeg i (cellRight x₀ dx i) - fEqNeg i (cellLeft x₀ dx i)) ∧
    fPosStar i = fPos i - (ν / 2) • ((implicitUpwindFluxPos x₀ dx PPos fPos fPos i -
          implicitUpwindFluxPos x₀ dx PPos fPos fPos (i - 1)) +
        (implicitUpwindFluxPos x₀ dx PPos fPos fPosStar i -
          implicitUpwindFluxPos x₀ dx PPos fPos fPosStar (i - 1))) +
      ν • (fEqPos i (cellRight x₀ dx i) - fEqPos i (cellLeft x₀ dx i))

/-- Equivalence of `IsTrapezoidalFVTransportSol` with the half-Courant bidiagonal system. -/
theorem isTrapezoidalFVTransportSol_iff_bidiag (x₀ dx : ℝ) (Nx : ℤ) (lam dt : ℝ)
    (PNeg PPos : ℤ → (ℤ → E) → ℝ → E) (fEqNeg fEqPos : ℤ → ℝ → E)
    (fNeg fPos fNegStar fPosStar : ℤ → E) :
    IsTrapezoidalFVTransportSol x₀ dx Nx lam dt PNeg PPos fEqNeg fEqPos
        fNeg fPos fNegStar fPosStar ↔
      ∀ i ∈ Finset.Icc (1 : ℤ) Nx,
        (1 + (lam * dt / dx) / 2) • (fNegStar i - fNeg i) -
          ((lam * dt / dx) / 2) • (fNegStar (i + 1) - fNeg (i + 1)) =
          implicitFVRHSNeg x₀ dx lam dt PNeg fEqNeg fNeg i ∧
        (1 + (lam * dt / dx) / 2) • (fPosStar i - fPos i) -
          ((lam * dt / dx) / 2) • (fPosStar (i - 1) - fPos (i - 1)) =
          implicitFVRHSPos x₀ dx lam dt PPos fEqPos fPos i := by
  unfold IsTrapezoidalFVTransportSol; dsimp only; refine forall₂_congr fun i _ ↦ ?_
  dsimp only [implicitUpwindFluxNeg, implicitUpwindFluxPos, implicitFVRHSNeg, implicitFVRHSPos]
  rw [sub_add_cancel, cellRight_sub_one_eq_cellLeft, implicitKineticReconstruct_self,
    implicitKineticReconstruct_self, implicitKineticReconstruct_self,
    implicitKineticReconstruct_self, implicitKineticReconstruct_def,
    implicitKineticReconstruct_def, implicitKineticReconstruct_def,
    implicitKineticReconstruct_def, ← bidiag_fluctuation_iff, ← bidiag_fluctuation_iff]
  exact and_congr (iff_of_eq (congrArg (fNegStar i = ·) (by module)))
    (iff_of_eq (congrArg (fPosStar i = ·) (by module)))

/-- At kinetic equilibrium, `(gNeg, gPos)` solves `IsTrapezoidalFVTransportSol` with homogeneous
ghost fluctuations if and only if `gNeg = fNeg` and `gPos = fPos` on `{1, ..., Nx}`. -/
theorem isTrapezoidalFVTransportSol_equilibrium_iff {x₀ dx : ℝ} (hdx : 0 < dx) (Nx : ℤ)
    (flux : E → E) {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    {PNeg PPos : ℤ → (ℤ → E) → ℝ → E} {fEqNeg fEqPos : ℤ → ℝ → E}
    {fNeg fPos gNeg gPos : ℤ → E} {uEq : ℝ → E}
    (hNeg : ∀ i : ℤ, ∀ x ∈ closedCell x₀ dx i, PNeg i fNeg x = kineticEqNeg flux lam (uEq x))
    (hPos : ∀ i : ℤ, ∀ x ∈ closedCell x₀ dx i, PPos i fPos x = kineticEqPos flux lam (uEq x))
    (hfEqN : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, fEqNeg i = fun x ↦ kineticEqNeg flux lam (uEq x))
    (hfEqP : ∀ i ∈ Finset.Icc (1 : ℤ) Nx, fEqPos i = fun x ↦ kineticEqPos flux lam (uEq x))
    (hgN : gNeg (Nx + 1) = fNeg (Nx + 1)) (hgP : gPos 0 = fPos 0) :
    IsTrapezoidalFVTransportSol x₀ dx Nx lam dt PNeg PPos fEqNeg fEqPos fNeg fPos gNeg gPos ↔
      ∀ i ∈ Finset.Icc (1 : ℤ) Nx, gNeg i = fNeg i ∧ gPos i = fPos i := by
  set μ := (lam * dt / dx) / 2
  have hμ : 0 ≤ μ := div_nonneg (div_nonneg (mul_nonneg hlam hdt) hdx.le) zero_le_two
  have h1μ : 1 + μ ≠ 0 := by linarith
  have hrhs := fun i (hi : i ∈ Finset.Icc (1 : ℤ) Nx) ↦
    implicitFVRHS_equilibrium_eq_zero hdx.le lam dt PNeg PPos fEqNeg fEqPos
      (hNeg i) (hNeg (i + 1)) (hPos (i - 1)) (hPos i) (hfEqN i hi) (hfEqP i hi)
  rw [isTrapezoidalFVTransportSol_iff_bidiag]; refine ⟨fun hsol i hi ↦ ?_, fun heq i hi ↦ ?_⟩
  · rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
    have hN := eq_implicitFVSweepNeg_of_bidiag (δ := fun j ↦ gNeg j - fNeg j) (rhs := fun _ ↦ 0)
      Nx h1μ (sub_eq_zero.mpr hgN) (fun j hj ↦ (hsol j hj).1.trans (hrhs j hj).1)
      (Finset.mem_Icc.mpr ⟨hlo, by omega⟩)
    have hP := eq_implicitFVSweepPos_of_bidiag (δ := fun j ↦ gPos j - fPos j) (rhs := fun _ ↦ 0)
      h1μ Nx (sub_eq_zero.mpr hgP) (fun j hj ↦ (hsol j hj).2.trans (hrhs j hj).2)
      (Finset.mem_Icc.mpr ⟨by omega, hhi⟩)
    have hN0 := norm_le_zero_iff.mp (norm_implicitFVSweepNeg_le (rhs := fun _ ↦ (0 : E))
      Nx hμ le_rfl (fun _ _ ↦ by simp) (Finset.mem_Icc.mpr ⟨hlo, by omega⟩))
    have hP0 := norm_le_zero_iff.mp (norm_implicitFVSweepPos_le (rhs := fun _ ↦ (0 : E))
      hμ le_rfl Nx (fun _ _ ↦ by simp) (Finset.mem_Icc.mpr ⟨by omega, hhi⟩))
    exact ⟨sub_eq_zero.mp (hN.trans hN0), sub_eq_zero.mp (hP.trans hP0)⟩
  · rcases Finset.mem_Icc.mp hi with ⟨hlo, hhi⟩
    have hNsucc : gNeg (i + 1) = fNeg (i + 1) := by
      rcases lt_or_eq_of_le hhi with hlt | rfl
      · exact (heq (i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1
      · exact hgN
    have hPpred : gPos (i - 1) = fPos (i - 1) := by
      rcases lt_or_eq_of_le hlo with hlt | heq1
      · exact (heq (i - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2
      · rw [← heq1, sub_self]; exact hgP
    rw [(heq i hi).1, hNsucc, (heq i hi).2, hPpred, (hrhs i hi).1, (hrhs i hi).2]; simp

/-- Explicit unique solver for the trapezoidal implicit kinetic transport stage on
`{1, ..., Nx}`. -/
noncomputable def trapezoidalFVKineticTransport (flux : E → E) (x₀ dx : ℝ) (Nx : ℤ) (lam : ℝ)
    (avg : (ℝ → E) → ℤ → E) (uLoc : (ℤ → E) → ℤ → ℝ → E)
    (QNeg QPos : ℤ → (ℤ → E) → ℝ → E) (dt : ℝ) (f : (ℤ → E) × (ℤ → E)) : (ℤ → E) × (ℤ → E) :=
  let uLocN := uLoc (fun j ↦ f.1 j + f.2 j)
  let νHalf := (lam * dt / dx) / 2
  let rhsNeg := implicitFVRHSNeg x₀ dx lam dt
    (wbKineticReconstruct (kineticEqNeg flux lam) avg QNeg uLocN)
    (fun i x ↦ kineticEqNeg flux lam (uLocN i x)) f.1
  let rhsPos := implicitFVRHSPos x₀ dx lam dt
    (wbKineticReconstruct (kineticEqPos flux lam) avg QPos uLocN)
    (fun i x ↦ kineticEqPos flux lam (uLocN i x)) f.2
  (fun i ↦ if i ∈ Finset.Icc (1 : ℤ) Nx then
      f.1 i + implicitFVSweepNeg Nx νHalf rhsNeg i else f.1 i,
   fun i ↦ if i ∈ Finset.Icc (1 : ℤ) Nx then
      f.2 i + implicitFVSweepPos νHalf rhsPos i else f.2 i)

/-- At equilibrium kinetic data `(m_- ∘ avg uEq, m_+ ∘ avg uEq)`, `trapezoidalFVKineticTransport`
fixes the equilibrium pair globally. -/
theorem trapezoidalFVKineticTransport_equilibrium (flux : E → E) {x₀ dx : ℝ} (hdx : 0 < dx)
    (Nx : ℤ) {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt)
    {avg : (ℝ → E) → ℤ → E} {uLoc : (ℤ → E) → ℤ → ℝ → E} {QNeg QPos : ℤ → (ℤ → E) → ℝ → E}
    (hQN : IsZeroExactReconstruction QNeg) (hQP : IsZeroExactReconstruction QPos)
    {uEq : ℝ → E} (huLoc : ∀ i : ℤ, uLoc (avg uEq) i = uEq) :
    trapezoidalFVKineticTransport flux x₀ dx Nx lam avg uLoc QNeg QPos dt
      (fun j ↦ kineticEqNeg flux lam (avg uEq j), fun j ↦ kineticEqPos flux lam (avg uEq j)) =
      (fun j ↦ kineticEqNeg flux lam (avg uEq j), fun j ↦ kineticEqPos flux lam (avg uEq j)) := by
  have hν : 0 ≤ (lam * dt / dx) / 2 :=
    div_nonneg (div_nonneg (mul_nonneg hlam hdt) hdx.le) zero_le_two
  unfold trapezoidalFVKineticTransport; dsimp only
  rw [show (fun j ↦ kineticEqNeg flux lam (avg uEq j) + kineticEqPos flux lam (avg uEq j)) =
      avg uEq from funext fun j ↦ kineticEqNeg_add_kineticEqPos flux lam (avg uEq j)]
  refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;> (dsimp only; split_ifs with hi)
  · rw [(wbKinetic_sweeps_equilibrium_zero flux hdx.le Nx hν hQN hQP huLoc hi).1, add_zero]
  · rfl
  · rw [(wbKinetic_sweeps_equilibrium_zero flux hdx.le Nx hν hQN hQP huLoc hi).2, add_zero]
  · rfl

/-- Second-order implicit finite volume kinetic Strang splitting scheme. -/
noncomputable def implicitStrangScheme {m : ℕ} (B : BalanceLaw m) (x₀ dx : ℝ) (Nx : ℤ)
    (lam : ℝ) (omegaOf : ℝ → ℝ) (D : ℤ → Set (State m)) (avg : (ℝ → State m) → ℤ → State m)
    (uLoc : (ℤ → State m) → ℤ → ℝ → State m) (QNeg QPos : ℤ → (ℤ → State m) → ℝ → State m)
    (dt : ℝ) (uBar : ℤ → State m) : ℤ → State m :=
  let φT := trapezoidalFVKineticTransport B.flux x₀ dx Nx lam avg uLoc QNeg QPos
  let φR := fun τ (f : (ℤ → State m) × (ℤ → State m)) ↦
    relaxationSourceStep B.flux B.source D (cellMid x₀ dx)
      (fun i ↦ avg (uLoc (fun j ↦ f.1 j + f.2 j) i) i) lam (omegaOf τ) τ f
  let fNext := strangSplitStep φT φR dt
    (fun j ↦ kineticEqNeg B.flux lam (uBar j), fun j ↦ kineticEqPos B.flux lam (uBar j))
  fun i ↦ fNext.1 i + fNext.2 i

/-- Exact well-balancedness of `implicitStrangScheme` for every stationary solution
`uEq ∈ family` and all `0 < dx`, `0 ≤ lam`, and `0 ≤ dt`. -/
theorem implicitStrangScheme_wellBalanced {m : ℕ} {B : BalanceLaw m} {x₀ dx : ℝ} (hdx : 0 < dx)
    (Nx : ℤ) {lam dt : ℝ} (hlam : 0 ≤ lam) (hdt : 0 ≤ dt) (omegaOf : ℝ → ℝ)
    (D : ℤ → Set (State m)) {avg : (ℝ → State m) → ℤ → State m}
    {QNeg QPos : ℤ → (ℤ → State m) → ℝ → State m}
    {family : Set (ℝ → State m)} {uEq : ℝ → State m}
    (huEqStat : B.IsStationarySolution uEq) (huEqFam : uEq ∈ family)
    (hrec : HasUniqueCellAvgRecovery family avg)
    (hQN : IsZeroExactReconstruction QNeg) (hQP : IsZeroExactReconstruction QPos)
    (huniq : ∀ i : ℤ, ∀ w ∈ D i,
      IsCrankNicolsonSourceSol B.source dt (cellMid x₀ dx i) (avg uEq i) (avg uEq i) w →
        w = avg uEq i) (i : ℤ) :
    implicitStrangScheme B x₀ dx Nx lam omegaOf D avg
      (localStationary {v ∈ family | B.IsStationarySolution v} avg) QNeg QPos dt (avg uEq) i =
      avg uEq i := by
  have hrec' : HasUniqueCellAvgRecovery {v ∈ family | B.IsStationarySolution v} avg :=
    (hasUniqueCellAvgRecovery_def _ _).mpr fun k _ hu₁ _ hu₂ h ↦
      (hasUniqueCellAvgRecovery_def _ _).mp hrec k _ hu₁.1 _ hu₂.1 h
  have huLoc := localStationary_eq_of_mem hrec' ⟨huEqFam, huEqStat⟩
  unfold implicitStrangScheme
  let uLoc := localStationary {v ∈ family | B.IsStationarySolution v} avg
  let φT := trapezoidalFVKineticTransport B.flux x₀ dx Nx lam avg uLoc QNeg QPos
  let φR := fun τ (f : (ℤ → State m) × (ℤ → State m)) ↦
    relaxationSourceStep B.flux B.source D (cellMid x₀ dx)
      (fun k ↦ avg (uLoc (fun j ↦ f.1 j + f.2 j) k) k) lam (omegaOf τ) τ f
  let fEq := (fun j ↦ kineticEqNeg B.flux lam (avg uEq j),
    fun j ↦ kineticEqPos B.flux lam (avg uEq j))
  have hT : φT (dt / 2) fEq = fEq :=
    trapezoidalFVKineticTransport_equilibrium B.flux hdx Nx hlam (div_nonneg hdt zero_le_two)
      hQN hQP huLoc
  have hR : φR dt fEq = fEq := by
    dsimp only [φR, fEq]
    rw [show (fun j ↦ kineticEqNeg B.flux lam (avg uEq j) + kineticEqPos B.flux lam (avg uEq j)) =
        avg uEq from funext fun j ↦ kineticEqNeg_add_kineticEqPos B.flux lam (avg uEq j),
      show (fun k ↦ avg (uLoc (avg uEq) k) k) = avg uEq from
        funext fun k ↦ by dsimp only [uLoc]; rw [huLoc k]]
    exact relaxationSourceStep_equilibrium B.flux B.source D (cellMid x₀ dx) (avg uEq)
      lam (omegaOf dt) dt huniq
  change (strangSplitStep φT φR dt fEq).1 i + (strangSplitStep φT φR dt fEq).2 i = avg uEq i
  rw [strangSplitStep_eq_self_of_fixed hT hR, kineticEqNeg_add_kineticEqPos]

end ImplicitFV

end Papers.arxiv_2605_25887
