module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Cianchi, Reza Rahimi Baghbadorani,
   Anibal Sanjab, Sergio Grammatico, "Learning-Based Stackelberg Equilibrium Seeking with
   Application to Demand-Side Energy Management", arXiv:2605.00588,
   https://arxiv.org/abs/2605.00588. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00588.Formulation
public import Papers.arxiv_2605_00588.ZerothOrder
public import Papers.arxiv_2605_00588.Surrogate
public import Papers.arxiv_2605_00588.DCProgramming

/-!
# 7-Asset Prosumer Energy Community Model and Joint Non-Vacuity

This module formalizes Section IV of `arXiv:2605.00588` under standard Lean axioms:

1. **Simulation constants and 7-asset prosumer indexing (`main.tex`, lines 142, 333–357)**:
   `ecHorizon` ($T = 24$), `ecNumUsers` ($N = 10$), `ecNumAssets` ($m_i = 7$), `ecAssetCounts`,
   DSO objective parameters `ecDSOLambda` ($\Lambda = I_{24}$), `ecDSOMu` ($\mu = 1000$),
   `ecDSOLam` ($\lambda = 50$), price sensitivity weighting `ecPriceWeight` ($\Pi_i = \pi_i I_T$),
   and coordinate accessors `ecLoad`, `ecBatCharge`, `ecEVCharge`, `ecBatSelfUse`, `ecPVSelfUse`,
   `ecBatInject`, `ecPVInject` on `AgentSpace 7 T`.
2. **Power offtake and grid-injection matrices (`main.tex`, Equation (18), lines 344–350)**:
   `ecOfftakeMatrix` ($A_i$) and `ecInjectionMatrix` ($\tilde{A}_i$) together with exact
   coordinate evaluation theorems `eucLin_ecOfftakeMatrix_apply` and
   `eucLin_ecInjectionMatrix_apply`.
3. **Operational prosumer polyhedral feasibility (`main.tex`, lines 333–338, 352)**:
   `ecLocalSet`, polyhedral matrix-RHS representation `ecLocalMatrix` and `ecLocalRHS`, exact
   equivalence `ecLocalSet_eq_polyhedron`, compactness `isCompact_ecLocalSet`, and interior
   nonemptiness under strict Slater parameters `nonempty_interior_ecLocalSet_of_slater`.
4. **Concrete joint non-vacuity instantiation (`energyCommunity_joint_instantiation`)**:
   simultaneous verification on a non-degenerate 10-user, 24-hour, 7-asset energy community that
   all main results across Sections II, III-A, III-B, III-C, and IV hold jointly without vacuity.

## Main declarations

- `ecHorizon`, `ecNumUsers`, `ecNumAssets`, `ecAssetCounts`, `ecDSOLambda`, `ecDSOMu`,
  `ecDSOLam`, `ecPriceWeight`.
- `ecLoad`, `ecBatCharge`, `ecEVCharge`, `ecBatSelfUse`, `ecPVSelfUse`, `ecBatInject`,
  `ecPVInject`.
- `ecOfftakeMatrix`, `ecInjectionMatrix`, `eucLin_ecOfftakeMatrix_apply`,
  `eucLin_ecInjectionMatrix_apply`.
- `ecLocalNumRows`, `ecLocalMatrix`, `ecLocalRHS`, `ecLocalSet`, `ecLocalSet_eq_polyhedron`,
  `isCompact_ecLocalSet`, `nonempty_interior_ecLocalSet_of_slater`.
- `energyCommunity_joint_instantiation`.

## Source correspondence

Anchored to `main.tex` (Section IV, lines 332–384):
- Horizon, user count, and DSO weights (lines 142, 354–357): `ecHorizon`, `ecNumUsers`,
  `ecNumAssets`, `ecAssetCounts`, `ecDSOLambda`, `ecDSOMu`, `ecDSOLam`, `ecPriceWeight`.
- 7-asset prosumer decision vector (Equation (17), lines 333–343): `ecLoad`, `ecBatCharge`,
  `ecEVCharge`, `ecBatSelfUse`, `ecPVSelfUse`, `ecBatInject`, `ecPVInject`.
- Offtake and injection matrices (Equation (18), lines 344–350): `ecOfftakeMatrix`,
  `ecInjectionMatrix`, `eucLin_ecOfftakeMatrix_apply`, `eucLin_ecInjectionMatrix_apply`.
- Operational prosumer constraints $\mathcal{X}_i$ (line 352): `ecLocalSet`, `ecLocalMatrix`,
  `ecLocalRHS`, `ecLocalSet_eq_polyhedron`, `isCompact_ecLocalSet`,
  `nonempty_interior_ecLocalSet_of_slater`.
- Joint energy community benchmark (lines 355–383): `energyCommunity_joint_instantiation`.
-/

public section

open Filter Set Topology Matrix
open scoped NNReal RealInnerProductSpace ContDiff

namespace Papers.arxiv_2605_00588

/-! ### Part 1: Section IV Simulation Constants and 7-Asset Coordinate Accessors -/

/-- Daily scheduling horizon $T = 24$ hourly time slots (`main.tex`, line 142). -/
@[expose, nolint defsWithUnderscore] def ecHorizon : ℕ := 24
/-- Definitional unfolding of `ecHorizon`. -/
theorem ecHorizon_def : ecHorizon = 24 := rfl

/-- Number of prosumers $N = 10$ in the Section IV energy community (`main.tex`, line 355). -/
@[expose, nolint defsWithUnderscore] def ecNumUsers : ℕ := 10
/-- Definitional unfolding of `ecNumUsers`. -/
theorem ecNumUsers_def : ecNumUsers = 10 := rfl

/-- Number of controllable energy assets $m_i = 7$ per prosumer (`main.tex`, Equation (17)). -/
@[expose, nolint defsWithUnderscore] def ecNumAssets : ℕ := 7
/-- Definitional unfolding of `ecNumAssets`. -/
theorem ecNumAssets_def : ecNumAssets = 7 := rfl

/-- Per-prosumer asset count vector $m = (7, \dots, 7) \in \mathbb{N}^{10}$. -/
@[nolint defsWithUnderscore] abbrev ecAssetCounts : Fin 10 → ℕ := fun _ ↦ 7
/-- Definitional unfolding of `ecAssetCounts`. -/
theorem ecAssetCounts_def : ecAssetCounts = fun _ ↦ 7 := rfl
/-- Coordinate evaluation of `ecAssetCounts`. -/
theorem ecAssetCounts_apply (i : Fin 10) : ecAssetCounts i = 7 := rfl

/-- DSO revenue weighting matrix $\Lambda = I_{24}$ (`main.tex`, line 357). -/
@[expose, nolint defsWithUnderscore] def ecDSOLambda : Matrix (Fin 24) (Fin 24) ℝ := 1
/-- Definitional unfolding of `ecDSOLambda`. -/
theorem ecDSOLambda_def : ecDSOLambda = 1 := rfl

/-- DSO average-tariff consistency weight $\mu = 1000$ (`main.tex`, line 357). -/
@[expose, nolint defsWithUnderscore] def ecDSOMu : ℝ := 1000
/-- Definitional unfolding of `ecDSOMu`. -/
theorem ecDSOMu_def : ecDSOMu = 1000 := rfl

/-- DSO quadratic tariff regularization weight $\lambda = 50$ (`main.tex`, line 357). -/
@[expose, nolint defsWithUnderscore] def ecDSOLam : ℝ := 50
/-- Definitional unfolding of `ecDSOLam`. -/
theorem ecDSOLam_def : ecDSOLam = 50 := rfl

/-- Scalar-isotropic user price-sensitivity weighting matrix $\Pi_i = \pi_i I_T$ (`main.tex`,
line 354). -/
@[expose, nolint defsWithUnderscore]
def ecPriceWeight {T : ℕ} (pi_i : ℝ) : Matrix (Fin T) (Fin T) ℝ := pi_i • 1
/-- Definitional unfolding of `ecPriceWeight`. -/
theorem ecPriceWeight_def {T : ℕ} (pi_i : ℝ) :
    ecPriceWeight pi_i = pi_i • (1 : Matrix (Fin T) (Fin T) ℝ) := rfl
/-- `ecPriceWeight pi_i` is symmetric. -/
@[simp] theorem ecPriceWeight_transpose (T : ℕ) (pi_i : ℝ) :
    (ecPriceWeight (T := T) pi_i)ᵀ = ecPriceWeight (T := T) pi_i := by simp [ecPriceWeight]

section AssetAccessors
variable {T : ℕ}

/-- Flexible shiftable load trajectory $\mathbf{x}_i^{\mathrm{L}} \in \mathbb{R}^T$ (asset index
`0` in Eq. (17)). -/
@[expose, nolint defsWithUnderscore] def ecLoad (x_i : AgentSpace 7 T) : TariffSpace T :=
  WithLp.toLp 2 (fun t : Fin T ↦ x_i (0, t))
/-- Definitional unfolding of `ecLoad`. -/
theorem ecLoad_def (x_i : AgentSpace 7 T) :
    ecLoad x_i = WithLp.toLp 2 (fun t : Fin T ↦ x_i (0, t)) := rfl
/-- Coordinate evaluation of `ecLoad`. -/
@[simp, grind =] theorem ecLoad_apply (x_i : AgentSpace 7 T) (t : Fin T) :
    ecLoad x_i t = x_i (0, t) := rfl

/-- Battery charging rate $\mathbf{x}_i^{\mathrm{BAT}} \in \mathbb{R}^T$ (asset index `1` in
Eq. (17)). -/
@[expose, nolint defsWithUnderscore] def ecBatCharge (x_i : AgentSpace 7 T) : TariffSpace T :=
  WithLp.toLp 2 (fun t : Fin T ↦ x_i (1, t))
/-- Definitional unfolding of `ecBatCharge`. -/
theorem ecBatCharge_def (x_i : AgentSpace 7 T) :
    ecBatCharge x_i = WithLp.toLp 2 (fun t : Fin T ↦ x_i (1, t)) := rfl
/-- Coordinate evaluation of `ecBatCharge`. -/
@[simp, grind =] theorem ecBatCharge_apply (x_i : AgentSpace 7 T) (t : Fin T) :
    ecBatCharge x_i t = x_i (1, t) := rfl

/-- Electric vehicle (EV) charging rate $\mathbf{x}_i^{\mathrm{EV}} \in \mathbb{R}^T$ (asset
index `2` in Eq. (17)). -/
@[expose, nolint defsWithUnderscore] def ecEVCharge (x_i : AgentSpace 7 T) : TariffSpace T :=
  WithLp.toLp 2 (fun t : Fin T ↦ x_i (2, t))
/-- Definitional unfolding of `ecEVCharge`. -/
theorem ecEVCharge_def (x_i : AgentSpace 7 T) :
    ecEVCharge x_i = WithLp.toLp 2 (fun t : Fin T ↦ x_i (2, t)) := rfl
/-- Coordinate evaluation of `ecEVCharge`. -/
@[simp, grind =] theorem ecEVCharge_apply (x_i : AgentSpace 7 T) (t : Fin T) :
    ecEVCharge x_i t = x_i (2, t) := rfl

/-- Battery discharge for self-consumption $\mathbf{a}_i^{\mathrm{BAT}} \in \mathbb{R}^T$ (asset
index `3` in Eq. (17)). -/
@[expose, nolint defsWithUnderscore] def ecBatSelfUse (x_i : AgentSpace 7 T) : TariffSpace T :=
  WithLp.toLp 2 (fun t : Fin T ↦ x_i (3, t))
/-- Definitional unfolding of `ecBatSelfUse`. -/
theorem ecBatSelfUse_def (x_i : AgentSpace 7 T) :
    ecBatSelfUse x_i = WithLp.toLp 2 (fun t : Fin T ↦ x_i (3, t)) := rfl
/-- Coordinate evaluation of `ecBatSelfUse`. -/
@[simp, grind =] theorem ecBatSelfUse_apply (x_i : AgentSpace 7 T) (t : Fin T) :
    ecBatSelfUse x_i t = x_i (3, t) := rfl

/-- Solar PV self-consumption $\mathbf{a}_i^{\mathrm{PV}} \in \mathbb{R}^T$ (asset index `4` in
Eq. (17)). -/
@[expose, nolint defsWithUnderscore] def ecPVSelfUse (x_i : AgentSpace 7 T) : TariffSpace T :=
  WithLp.toLp 2 (fun t : Fin T ↦ x_i (4, t))
/-- Definitional unfolding of `ecPVSelfUse`. -/
theorem ecPVSelfUse_def (x_i : AgentSpace 7 T) :
    ecPVSelfUse x_i = WithLp.toLp 2 (fun t : Fin T ↦ x_i (4, t)) := rfl
/-- Coordinate evaluation of `ecPVSelfUse`. -/
@[simp, grind =] theorem ecPVSelfUse_apply (x_i : AgentSpace 7 T) (t : Fin T) :
    ecPVSelfUse x_i t = x_i (4, t) := rfl

/-- Battery grid injection $\mathbf{i}_i^{\mathrm{BAT}} \in \mathbb{R}^T$ (asset index `5` in
Eq. (17)). -/
@[expose, nolint defsWithUnderscore] def ecBatInject (x_i : AgentSpace 7 T) : TariffSpace T :=
  WithLp.toLp 2 (fun t : Fin T ↦ x_i (5, t))
/-- Definitional unfolding of `ecBatInject`. -/
theorem ecBatInject_def (x_i : AgentSpace 7 T) :
    ecBatInject x_i = WithLp.toLp 2 (fun t : Fin T ↦ x_i (5, t)) := rfl
/-- Coordinate evaluation of `ecBatInject`. -/
@[simp, grind =] theorem ecBatInject_apply (x_i : AgentSpace 7 T) (t : Fin T) :
    ecBatInject x_i t = x_i (5, t) := rfl

/-- Solar PV grid injection $\mathbf{i}_i^{\mathrm{PV}} \in \mathbb{R}^T$ (asset index `6` in
Eq. (17)). -/
@[expose, nolint defsWithUnderscore] def ecPVInject (x_i : AgentSpace 7 T) : TariffSpace T :=
  WithLp.toLp 2 (fun t : Fin T ↦ x_i (6, t))
/-- Definitional unfolding of `ecPVInject`. -/
theorem ecPVInject_def (x_i : AgentSpace 7 T) :
    ecPVInject x_i = WithLp.toLp 2 (fun t : Fin T ↦ x_i (6, t)) := rfl
/-- Coordinate evaluation of `ecPVInject`. -/
@[simp, grind =] theorem ecPVInject_apply (x_i : AgentSpace 7 T) (t : Fin T) :
    ecPVInject x_i t = x_i (6, t) := rfl

end AssetAccessors

/-! ### Part 2: Power Offtake and Grid-Injection Matrices (Equation (18)) -/

/-- Power offtake matrix $A_i \in \mathbb{R}^{T \times 7T}$ mapping `x_i` to
$x_i^{\mathrm{L}} + x_i^{\mathrm{BAT}} + x_i^{\mathrm{EV}} - a_i^{\mathrm{BAT}} -
a_i^{\mathrm{PV}}$ (`main.tex`, Equation (18)). -/
@[expose, nolint defsWithUnderscore]
def ecOfftakeMatrix (T : ℕ) : Matrix (Fin T) (Fin 7 × Fin T) ℝ :=
  fun t p ↦ if p.2 = t then
    (match p.1 with
      | 0 | 1 | 2 => 1
      | 3 | 4 => -1
      | 5 | 6 => 0)
  else 0

/-- Definitional unfolding of `ecOfftakeMatrix`. -/
theorem ecOfftakeMatrix_def (T : ℕ) :
    ecOfftakeMatrix T = fun t p ↦ if p.2 = t then
      (match p.1 with
        | 0 | 1 | 2 => 1
        | 3 | 4 => -1
        | 5 | 6 => 0)
    else 0 := rfl

/-- Grid-injection matrix $\tilde{A}_i \in \mathbb{R}^{T \times 7T}$ mapping `x_i` to
$i_i^{\mathrm{BAT}} + i_i^{\mathrm{PV}}$ (`main.tex`, Equation (18)). -/
@[expose, nolint defsWithUnderscore]
def ecInjectionMatrix (T : ℕ) : Matrix (Fin T) (Fin 7 × Fin T) ℝ :=
  fun t p ↦ if p.2 = t then
    (match p.1 with
      | 5 | 6 => 1
      | _ => 0)
  else 0

/-- Definitional unfolding of `ecInjectionMatrix`. -/
theorem ecInjectionMatrix_def (T : ℕ) :
    ecInjectionMatrix T = fun t p ↦ if p.2 = t then
      (match p.1 with
        | 5 | 6 => 1
        | _ => 0)
    else 0 := rfl

private lemma fin_sum_univ_seven (f : Fin 7 → ℝ) :
    ∑ a : Fin 7, f a = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue]
  change f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + 0)))))) = _
  ring

/-- Exact coordinate evaluation of `eucLin (ecOfftakeMatrix T) x_i` matching Equation (18). -/
@[simp] theorem eucLin_ecOfftakeMatrix_apply {T : ℕ} (x_i : AgentSpace 7 T) (t : Fin T) :
    eucLin (ecOfftakeMatrix T) x_i t =
      ecLoad x_i t + ecBatCharge x_i t + ecEVCharge x_i t -
        ecBatSelfUse x_i t - ecPVSelfUse x_i t := by
  rw [eucLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ecOfftakeMatrix, fin_sum_univ_seven, Fin.isValue, Finset.sum_add_distrib,
    ite_mul, one_mul, neg_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ecLoad_apply, ecBatCharge_apply, ecEVCharge_apply, ecBatSelfUse_apply, ecPVSelfUse_apply]
  ring

/-- Exact coordinate evaluation of `eucLin (ecInjectionMatrix T) x_i` matching Equation (18). -/
@[simp] theorem eucLin_ecInjectionMatrix_apply {T : ℕ} (x_i : AgentSpace 7 T) (t : Fin T) :
    eucLin (ecInjectionMatrix T) x_i t = ecBatInject x_i t + ecPVInject x_i t := by
  rw [eucLin_apply, mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [ecInjectionMatrix, fin_sum_univ_seven, Fin.isValue, Finset.sum_add_distrib,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ecBatInject_apply, ecPVInject_apply]
  ring

/-! ### Part 3: Operational Prosumer Polyhedral Constraints -/

/-- Number of linear inequality rows in the 7-asset prosumer constraint polyhedron. -/
@[expose, nolint defsWithUnderscore] def ecLocalNumRows (T : ℕ) : ℕ := 18 * T + 1

/-- Definitional unfolding of `ecLocalNumRows`. -/
theorem ecLocalNumRows_def (T : ℕ) : ecLocalNumRows T = 18 * T + 1 := rfl

private abbrev EcLocalRowSum (T : ℕ) : Type :=
  (Fin 7 × Fin T) ⊕ (Fin 7 × Fin T) ⊕ Fin T ⊕ Fin T ⊕ Fin T ⊕ Fin T ⊕ Unit

private noncomputable def ecLocalRowEquiv (T : ℕ) :
    EcLocalRowSum T ≃ Fin (ecLocalNumRows T) :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin]
    simp only [EcLocalRowSum, ecLocalNumRows, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_unit]
    ring)

private def ecLocalMatrixEntry (T hMin hMax : ℕ) (r : EcLocalRowSum T)
    (p : Fin 7 × Fin T) : ℝ :=
  match r with
  | Sum.inl q => if p = q then 1 else 0
  | Sum.inr (Sum.inl q) => if p = q then -1 else 0
  | Sum.inr (Sum.inr (Sum.inl t)) =>
      if ¬(hMin ≤ t.1 ∧ t.1 ≤ hMax) ∧ p = (2, t) then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) =>
      if p = (4, t) ∨ p = (6, t) then 1 else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))) =>
      if p.2 ≤ t then (match p.1 with | 1 => 1 | 3 | 5 => -1 | _ => 0) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))) =>
      if p.2 ≤ t then (match p.1 with | 1 => -1 | 3 | 5 => 1 | _ => 0) else 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) =>
      if p.1 = 0 then -1 else 0

private def ecLocalRHSEntry (T : ℕ) (u : Fin 7 × Fin T → ℝ) (pvGen : Fin T → ℝ)
    (eInit eMax dMin : ℝ) (r : EcLocalRowSum T) : ℝ :=
  match r with
  | Sum.inl q => u q
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr (Sum.inl _)) => 0
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl t))) => pvGen t
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _)))) => eMax - eInit
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl _))))) => eInit
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))) => -dMin

/-- Constraint matrix $G_i$ representing the operational prosumer inequalities in
$\mathcal{X}_i = \{x_i \in \mathbb{R}^{7T} \mid G_i x_i \le h_i\}$. -/
@[nolint defsWithUnderscore] noncomputable def ecLocalMatrix (T hMin hMax : ℕ) :
    Matrix (Fin (ecLocalNumRows T)) (Fin 7 × Fin T) ℝ :=
  fun r p ↦ ecLocalMatrixEntry T hMin hMax ((ecLocalRowEquiv T).symm r) p

/-- Right-hand side vector $h_i$ representing the operational prosumer limits in
$\mathcal{X}_i = \{x_i \in \mathbb{R}^{7T} \mid G_i x_i \le h_i\}$. -/
@[nolint defsWithUnderscore]
noncomputable def ecLocalRHS (T : ℕ) (u : Fin 7 × Fin T → ℝ) (pvGen : Fin T → ℝ)
    (eInit eMax dMin : ℝ) : Fin (ecLocalNumRows T) → ℝ :=
  fun r ↦ ecLocalRHSEntry T u pvGen eInit eMax dMin ((ecLocalRowEquiv T).symm r)

/-- Operational prosumer feasible set $\mathcal{X}_i \subseteq \mathbb{R}^{7T}$ (`main.tex`,
lines 333–338, 352) encoding asset box bounds, EV charging window restriction, PV generation
capacity, cumulative battery state-of-charge bounds, and minimum daily load demand. -/
@[expose, nolint defsWithUnderscore]
def ecLocalSet (T : ℕ) (u : Fin 7 × Fin T → ℝ) (hMin hMax : ℕ) (pvGen : Fin T → ℝ)
    (eInit eMax dMin : ℝ) : Set (AgentSpace 7 T) :=
  {x | (∀ a : Fin 7, ∀ t : Fin T, 0 ≤ x (a, t) ∧ x (a, t) ≤ u (a, t)) ∧
       (∀ t : Fin T, ¬(hMin ≤ t.1 ∧ t.1 ≤ hMax) → ecEVCharge x t = 0) ∧
       (∀ t : Fin T, ecPVSelfUse x t + ecPVInject x t ≤ pvGen t) ∧
       (∀ t : Fin T,
         0 ≤ eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
           (ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s) ∧
         eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
           (ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s) ≤ eMax) ∧
       dMin ≤ ∑ t : Fin T, ecLoad x t}

/-- Definitional unfolding of `ecLocalSet`. -/
theorem ecLocalSet_def (T : ℕ) (u : Fin 7 × Fin T → ℝ) (hMin hMax : ℕ) (pvGen : Fin T → ℝ)
    (eInit eMax dMin : ℝ) :
    ecLocalSet T u hMin hMax pvGen eInit eMax dMin =
      {x | (∀ a : Fin 7, ∀ t : Fin T, 0 ≤ x (a, t) ∧ x (a, t) ≤ u (a, t)) ∧
           (∀ t : Fin T, ¬(hMin ≤ t.1 ∧ t.1 ≤ hMax) → ecEVCharge x t = 0) ∧
           (∀ t : Fin T, ecPVSelfUse x t + ecPVInject x t ≤ pvGen t) ∧
           (∀ t : Fin T,
             0 ≤ eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
               (ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s) ∧
             eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
               (ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s) ≤ eMax) ∧
           dMin ≤ ∑ t : Fin T, ecLoad x t} := rfl

private lemma dot_pvCap_row {T : ℕ} (x : AgentSpace 7 T) (t : Fin T) :
    (∑ p : Fin 7 × Fin T, (if p = (4, t) ∨ p = (6, t) then (1 : ℝ) else 0) * x p) =
      ecPVSelfUse x t + ecPVInject x t := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner (s : Fin T) :
      (∑ a : Fin 7, (if (a, s) = (4, t) ∨ (a, s) = (6, t) then (1 : ℝ) else 0) * x (a, s)) =
        if s = t then x (4, t) + x (6, t) else 0 := by
    by_cases hst : s = t
    · subst hst
      simp [fin_sum_univ_seven, Fin.isValue]
    · simp [hst]
  simp_rw [hinner]
  simp [ecPVSelfUse_apply, ecPVInject_apply]

private lemma dot_batUpper_row {T : ℕ} (x : AgentSpace 7 T) (t : Fin T) :
    (∑ p : Fin 7 × Fin T,
        (if p.2 ≤ t then (match p.1 with | 1 => (1 : ℝ) | 3 | 5 => -1 | _ => 0) else 0) * x p) =
      ∑ s ∈ Finset.univ.filter (· ≤ t),
        (ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner (s : Fin T) :
      (∑ a : Fin 7,
          (if (a, s).2 ≤ t then (match (a, s).1 with | 1 => (1 : ℝ) | 3 | 5 => -1 | _ => 0)
            else 0) * x (a, s)) =
        if s ≤ t then ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s else 0 := by
    by_cases hst : s ≤ t
    · simp only [hst, ↓reduceIte, fin_sum_univ_seven, Fin.isValue, ecBatCharge_apply,
        ecBatSelfUse_apply, ecBatInject_apply]
      ring
    · simp [hst]
  simp_rw [hinner, ← Finset.sum_filter]

private lemma dot_batLower_row {T : ℕ} (x : AgentSpace 7 T) (t : Fin T) :
    (∑ p : Fin 7 × Fin T,
        (if p.2 ≤ t then (match p.1 with | 1 => (-1 : ℝ) | 3 | 5 => 1 | _ => 0) else 0) * x p) =
      -(∑ s ∈ Finset.univ.filter (· ≤ t),
        (ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s)) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hinner (s : Fin T) :
      (∑ a : Fin 7,
          (if (a, s).2 ≤ t then (match (a, s).1 with | 1 => (-1 : ℝ) | 3 | 5 => 1 | _ => 0)
            else 0) * x (a, s)) =
        if s ≤ t then -(ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s) else 0 := by
    by_cases hst : s ≤ t
    · simp only [hst, ↓reduceIte, fin_sum_univ_seven, Fin.isValue, ecBatCharge_apply,
        ecBatSelfUse_apply, ecBatInject_apply]
      ring
    · simp [hst]
  simp_rw [hinner, ← Finset.sum_filter, Finset.sum_neg_distrib]

private lemma dot_loadMin_row {T : ℕ} (x : AgentSpace 7 T) :
    (∑ p : Fin 7 × Fin T, (if p.1 = 0 then (-1 : ℝ) else 0) * x p) =
      -(∑ t : Fin T, ecLoad x t) := by
  rw [Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  simp [Fin.isValue, ecLoad_apply]

/-- Exact equivalence between the operational prosumer constraints `ecLocalSet` and the convex
polyhedron `polyhedron (ecLocalMatrix ...) (ecLocalRHS ...)`. -/
theorem ecLocalSet_eq_polyhedron (T : ℕ) (u : Fin 7 × Fin T → ℝ) (hMin hMax : ℕ)
    (pvGen : Fin T → ℝ) (eInit eMax dMin : ℝ) :
    ecLocalSet T u hMin hMax pvGen eInit eMax dMin =
      polyhedron (ecLocalMatrix T hMin hMax) (ecLocalRHS T u pvGen eInit eMax dMin) := by
  ext x
  rw [ecLocalSet_def, mem_polyhedron_iff]
  have hrow (r : EcLocalRowSum T) :
      (ecLocalMatrix T hMin hMax *ᵥ x.ofLp) (ecLocalRowEquiv T r) ≤
        ecLocalRHS T u pvGen eInit eMax dMin (ecLocalRowEquiv T r) ↔
      ∑ p : Fin 7 × Fin T, ecLocalMatrixEntry T hMin hMax r p * x p ≤
        ecLocalRHSEntry T u pvGen eInit eMax dMin r := by
    simp [ecLocalMatrix, ecLocalRHS, mulVec, dotProduct, Equiv.symm_apply_apply]
  refine ⟨fun ⟨hbox, hev, hpv, hbat, hload⟩ r ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨s, rfl⟩ := (ecLocalRowEquiv T).surjective r
    rw [hrow]
    rcases s with q | q | t | t | t | t | ⟨⟩
    · simpa [ecLocalMatrixEntry, ecLocalRHSEntry] using (hbox q.1 q.2).2
    · have h0 := (hbox q.1 q.2).1
      simpa [ecLocalMatrixEntry, ecLocalRHSEntry] using h0
    · by_cases hw : hMin ≤ t.1 ∧ t.1 ≤ hMax
      · simp [ecLocalMatrixEntry, ecLocalRHSEntry, hw]
      · have hev0 := hev t hw
        simp only [ecLocalMatrixEntry, ecLocalRHSEntry, hw, not_false_eq_true, true_and,
          ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [← ecEVCharge_apply]; linarith
    · simp only [ecLocalMatrixEntry, ecLocalRHSEntry]
      rw [dot_pvCap_row]; exact hpv t
    · simp only [ecLocalMatrixEntry, ecLocalRHSEntry]
      rw [dot_batUpper_row]; linarith [(hbat t).2]
    · simp only [ecLocalMatrixEntry, ecLocalRHSEntry]
      rw [dot_batLower_row]; linarith [(hbat t).1]
    · simp only [ecLocalMatrixEntry, ecLocalRHSEntry]
      rw [dot_loadMin_row]; linarith
  · refine ⟨fun a t ↦ ⟨?_, ?_⟩, fun t hw ↦ ?_, fun t ↦ ?_, fun t ↦ ⟨?_, ?_⟩, ?_⟩
    · have h1 := (hrow (Sum.inr (Sum.inl (a, t)))).mp (hall _)
      simp only [ecLocalMatrixEntry, ecLocalRHSEntry, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h1
      linarith
    · have h2 := (hrow (Sum.inl (a, t))).mp (hall _)
      simpa [ecLocalMatrixEntry, ecLocalRHSEntry] using h2
    · have h1 := (hrow (Sum.inr (Sum.inl (2, t)))).mp (hall _)
      have h2 := (hrow (Sum.inr (Sum.inr (Sum.inl t)))).mp (hall _)
      simp only [ecLocalMatrixEntry, ecLocalRHSEntry, hw, not_false_eq_true, true_and,
        ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        at h1 h2
      rw [ecEVCharge_apply]; linarith
    · have h1 := (hrow (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))).mp (hall _)
      simp only [ecLocalMatrixEntry, ecLocalRHSEntry] at h1
      rwa [dot_pvCap_row] at h1
    · have h1 := (hrow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t))))))).mp (hall _)
      simp only [ecLocalMatrixEntry, ecLocalRHSEntry] at h1
      rw [dot_batLower_row] at h1; linarith
    · have h1 := (hrow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl t)))))).mp (hall _)
      simp only [ecLocalMatrixEntry, ecLocalRHSEntry] at h1
      rw [dot_batUpper_row] at h1; linarith
    · have h1 :=
        (hrow (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))))).mp (hall _)
      simp only [ecLocalMatrixEntry, ecLocalRHSEntry] at h1
      rw [dot_loadMin_row] at h1; linarith

/-- Every operational prosumer constraint set `ecLocalSet` is compact. -/
theorem isCompact_ecLocalSet (T : ℕ) (u : Fin 7 × Fin T → ℝ) (hMin hMax : ℕ)
    (pvGen : Fin T → ℝ) (eInit eMax dMin : ℝ) :
    IsCompact (ecLocalSet T u hMin hMax pvGen eInit eMax dMin) := by
  have hclosed : IsClosed (ecLocalSet T u hMin hMax pvGen eInit eMax dMin) := by
    rw [ecLocalSet_eq_polyhedron]; exact isClosed_polyhedron _ _
  have hbd : Bornology.IsBounded (ecLocalSet T u hMin hMax pvGen eInit eMax dMin) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : AgentSpace 7 T)]
    refine ⟨Real.sqrt (∑ p : Fin 7 × Fin T, u p ^ 2), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ ∑ p : Fin 7 × Fin T, u p ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hp := hx.1 p.1 p.2
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    exact (Real.sqrt_sq (norm_nonneg x)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbd⟩

private lemma continuous_agentCoord {T : ℕ} (p : Fin 7 × Fin T) :
    Continuous (fun x : AgentSpace 7 T ↦ x p) :=
  (continuous_apply p).comp (PiLp.continuous_ofLp 2 _)

private lemma continuous_sum_finset {α β : Type*} [TopologicalSpace α]
    (s : Finset β) (f : β → α → ℝ) (hf : ∀ b ∈ s, Continuous (f b)) :
    Continuous (fun x : α ↦ ∑ b ∈ s, f b x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hrew : (fun x : α ↦ ∑ b ∈ insert a s, f b x) = fun x ↦ f a x + ∑ b ∈ s, f b x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma ecLocalSet_slater_mem_interior (T : ℕ) (u : Fin 7 × Fin T → ℝ)
    (hMin hMax : ℕ) (pvGen : Fin T → ℝ) (eInit eMax dMin : ℝ) (x₀ : AgentSpace 7 T)
    (hbox : ∀ a : Fin 7, ∀ t : Fin T, 0 < x₀ (a, t) ∧ x₀ (a, t) < u (a, t))
    (hev : ∀ t : Fin T, hMin ≤ t.1 ∧ t.1 ≤ hMax)
    (hpv : ∀ t : Fin T, ecPVSelfUse x₀ t + ecPVInject x₀ t < pvGen t)
    (hbat : ∀ t : Fin T,
      0 < eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
        (ecBatCharge x₀ s - ecBatSelfUse x₀ s - ecBatInject x₀ s) ∧
      eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
        (ecBatCharge x₀ s - ecBatSelfUse x₀ s - ecBatInject x₀ s) < eMax)
    (hload : dMin < ∑ t : Fin T, ecLoad x₀ t) :
    x₀ ∈ interior (ecLocalSet T u hMin hMax pvGen eInit eMax dMin) := by
  let U : Set (AgentSpace 7 T) :=
    (⋂ p : Fin 7 × Fin T, {x | 0 < x p ∧ x p < u p}) ∩
    (⋂ t : Fin T, {x | ecPVSelfUse x t + ecPVInject x t < pvGen t}) ∩
    (⋂ t : Fin T, {x |
      0 < eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
        (ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s) ∧
      eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
        (ecBatCharge x s - ecBatSelfUse x s - ecBatInject x s) < eMax}) ∩
    {x | dMin < ∑ t : Fin T, ecLoad x t}
  have hU_open : IsOpen U := by
    refine (((isOpen_iInter_of_finite fun p ↦
        (isOpen_lt continuous_const (continuous_agentCoord p)).inter
        (isOpen_lt (continuous_agentCoord p) continuous_const)).inter
      (isOpen_iInter_of_finite fun t ↦ isOpen_lt
        ((continuous_agentCoord (4, t)).add (continuous_agentCoord (6, t)))
        continuous_const)).inter
      (isOpen_iInter_of_finite fun t ↦ ?_)).inter
      (isOpen_lt continuous_const
        (continuous_sum_finset Finset.univ _ fun t _ ↦ continuous_agentCoord (0, t)))
    have hcont : Continuous (fun x : AgentSpace 7 T ↦ eInit +
        ∑ s ∈ Finset.univ.filter (· ≤ t), (x (1, s) - x (3, s) - x (5, s))) :=
      continuous_const.add (continuous_sum_finset _ _ fun s _ ↦
        ((continuous_agentCoord (1, s)).sub (continuous_agentCoord (3, s))).sub
          (continuous_agentCoord (5, s)))
    exact (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
  have hx₀_U : x₀ ∈ U :=
    ⟨⟨⟨mem_iInter.mpr fun p ↦ hbox p.1 p.2, mem_iInter.mpr hpv⟩,
      mem_iInter.mpr hbat⟩, hload⟩
  have hU_sub : U ⊆ ecLocalSet T u hMin hMax pvGen eInit eMax dMin := by
    rintro x ⟨⟨⟨hbox', hpv'⟩, hbat'⟩, hload'⟩
    refine ⟨fun a t ↦ ⟨(mem_iInter.mp hbox' (a, t)).1.le, (mem_iInter.mp hbox' (a, t)).2.le⟩,
      fun t hw ↦ absurd (hev t) hw,
      fun t ↦ (mem_iInter.mp hpv' t).le,
      fun t ↦ ⟨(mem_iInter.mp hbat' t).1.le, (mem_iInter.mp hbat' t).2.le⟩,
      hload'.le⟩
  exact mem_interior.mpr ⟨U, hU_sub, hU_open, hx₀_U⟩

/-- Under a strictly interior Slater profile `x₀` (with EV charging active across all slots),
`ecLocalSet` has nonempty topological interior. -/
theorem nonempty_interior_ecLocalSet_of_slater (T : ℕ) (u : Fin 7 × Fin T → ℝ)
    (hMin hMax : ℕ) (pvGen : Fin T → ℝ) (eInit eMax dMin : ℝ) (x₀ : AgentSpace 7 T)
    (hbox : ∀ a : Fin 7, ∀ t : Fin T, 0 < x₀ (a, t) ∧ x₀ (a, t) < u (a, t))
    (hev : ∀ t : Fin T, hMin ≤ t.1 ∧ t.1 ≤ hMax)
    (hpv : ∀ t : Fin T, ecPVSelfUse x₀ t + ecPVInject x₀ t < pvGen t)
    (hbat : ∀ t : Fin T,
      0 < eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
        (ecBatCharge x₀ s - ecBatSelfUse x₀ s - ecBatInject x₀ s) ∧
      eInit + ∑ s ∈ Finset.univ.filter (· ≤ t),
        (ecBatCharge x₀ s - ecBatSelfUse x₀ s - ecBatInject x₀ s) < eMax)
    (hload : dMin < ∑ t : Fin T, ecLoad x₀ t) :
    (interior (ecLocalSet T u hMin hMax pvGen eInit eMax dMin)).Nonempty :=
  ⟨x₀, ecLocalSet_slater_mem_interior T u hMin hMax pvGen eInit eMax dMin x₀
    hbox hev hpv hbat hload⟩

/-! ### Part 4: Concrete Non-Degenerate Energy Community and Joint Instantiation -/

private noncomputable def ecSampleDesired (i : Fin 10) : AgentSpace 7 24 :=
  WithLp.toLp 2 (fun p : Fin 7 × Fin 24 ↦
    if p.1 = 0 then ((i.1 : ℝ) + 2) / 10 else (1 : ℝ) / 10)

private noncomputable def ecSampleSlaterProfile : ProfileSpace 10 ecAssetCounts 24 :=
  stackAgents 10 ecAssetCounts 24 (WithLp.toLp 2 ecSampleDesired)

private noncomputable def ecSampleSensitivity (i : Fin 10) : ℝ := ((i.1 : ℝ) + 1) / 10

private noncomputable def ecSampleRetailPrice : TariffSpace 24 := onesVec 24

private noncomputable def ecSampleGridCap : TariffSpace 24 := (20 : ℝ) • onesVec 24

private noncomputable def ecSampleLocalSets : Fin 10 → Set (AgentSpace 7 24) :=
  fun _ ↦ ecLocalSet 24 (fun _ ↦ 4) 0 23 (fun _ ↦ 1) 5 10 2

private lemma ecSampleDesired_mem_interior (i : Fin 10) :
    ecSampleDesired i ∈ interior (ecSampleLocalSets i) := by
  refine ecLocalSet_slater_mem_interior 24 (fun _ ↦ 4) 0 23 (fun _ ↦ 1) 5 10 2
    (ecSampleDesired i) ?_ ?_ ?_ ?_ ?_
  · intro a t
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    have hi9 : (i.1 : ℝ) ≤ 9 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)
    dsimp only [ecSampleDesired]; split_ifs <;> constructor <;> linarith
  · intro t; exact ⟨Nat.zero_le _, Nat.lt_succ_iff.mp t.2⟩
  · intro t; simp [ecPVSelfUse_apply, ecPVInject_apply, ecSampleDesired]; norm_num
  · intro t
    have hcard : ((Finset.univ.filter (· ≤ t)).card : ℝ) ≤ 24 := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have hsum : ∑ s ∈ Finset.univ.filter (· ≤ t),
        (ecBatCharge (ecSampleDesired i) s - ecBatSelfUse (ecSampleDesired i) s -
          ecBatInject (ecSampleDesired i) s) =
        ((Finset.univ.filter (· ≤ t)).card : ℝ) * (-(1 : ℝ) / 10) := by
      simp [ecBatCharge_apply, ecBatSelfUse_apply, ecBatInject_apply, ecSampleDesired]
      ring
    rw [hsum]; constructor <;> linarith
  · have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    simp only [ecLoad_apply, ecSampleDesired, ↓reduceIte, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith

/-- Simultaneous non-vacuity and joint instantiation theorem for Section IV (`main.tex`,
lines 332–384): on a concrete non-degenerate 10-user, 24-hour, 7-asset energy community
($N = 10$, $T = 24$, $m_i = 7$, $\Lambda = I_{24}$, $\mu = 1000$, $\lambda = 50$, pairwise
distinct positive price sensitivities $\pi_i = (i + 1) / 10 > 0$, positive desired consumption
profiles $r_i \ne 0$, positive retail prices $p = \mathbf{1}_{24}$, and positive grid capacity
$b = 20 \cdot \mathbf{1}_{24}$), all main results of Sections II, III-A, III-B, III-C, and IV
hold simultaneously:
1. the coupled feasible set $\Omega$ equals a nonempty compact polyhedron `polyhedron G h` with
   nonempty interior;
2. for every tariff $y \in \mathbb{R}^{24}$, `vGNESet` is the singleton
   `{paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) y}` whose unique element is an
   `IsFollowerGNE`;
3. there exists a global bilevel Stackelberg equilibrium `(yStar, xStar)`
   (`IsBilevelStackelbergEq`) whose tariff `yStar` is globally optimal (`IsStackelbergEq`) and
   Clarke stationary (`IsClarkeStationary`);
4. for every $\beta > 0$, the smoothed leader objective `smoothLeaderObj` is real-analytic
   (`ContDiff ℝ ω`) and obeys the quantitative approximation bound to `reducedLeaderObj`;
5. on a nonempty dataset $\mathcal{D}$ generated from true follower responses,
   `empiricalSuboptLoss` vanishes at $(\Theta_A, \Theta_b)$ and Theorem 2's trust-region jump
   bound holds;
6. Repaired Proposition 1's exact KKT-DC equivalence holds on `dcKKTSet` at `yStar`, and the
   data-consistent inner polyhedron `polyhedron G (dataConsistentRHS G D hM)` is nonempty and
   contained in `polyhedron G h`. -/
theorem energyCommunity_joint_instantiation :
    ∃ (q : ℕ) (G : Matrix (Fin q) (JointIdx 10 ecAssetCounts 24) ℝ) (h : Fin q → ℝ)
      (hne : (polyhedron G h).Nonempty)
      (localSets : Fin 10 → Set (AgentSpace 7 24))
      (r : Fin 10 → AgentSpace 7 24) (p b : TariffSpace 24)
      (W : Fin 10 → Matrix (Fin 24) (Fin 24) ℝ)
      (A : Fin 10 → Matrix (Fin 24) (Fin 7 × Fin 24) ℝ)
      (Λ : Matrix (Fin 24) (Fin 24) ℝ) (μ lam yBar : ℝ),
      Λ = ecDSOLambda ∧ μ = ecDSOMu ∧ lam = ecDSOLam ∧
      (∀ i : Fin 10, r i ≠ 0) ∧ p ≠ 0 ∧ (∀ t : Fin 24, 0 < b t) ∧
      coupledFeasibleSet localSets A b = polyhedron G h ∧
      IsCompact (polyhedron G h) ∧
      (interior (polyhedron G h)).Nonempty ∧
      (∀ y : TariffSpace 24,
        vGNESet localSets r p W A b y =
          {paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) y} ∧
        IsFollowerGNE localSets r p W A b y
          (paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) y)) ∧
      (∃ (yStar : TariffSpace 24) (xStar : ProfileSpace 10 ecAssetCounts 24),
        IsBilevelStackelbergEq localSets r p W A b Λ μ lam yBar yStar xStar ∧
        IsStackelbergEq G h hne (thetaAMatrix W A) (thetaBVec r p W A)
          (stackedOfftakeMatrix A) Λ μ lam yBar yStar ∧
        IsClarkeStationary
          (reducedLeaderObj G h hne (thetaAMatrix W A) (thetaBVec r p W A)
            (stackedOfftakeMatrix A) Λ μ lam yBar) yStar) ∧
      (∀ {β : ℝ} (hβ : 0 < β),
        ContDiff ℝ ω
          (smoothLeaderObj G h hβ (thetaAMatrix W A) (thetaBVec r p W A)
            (stackedOfftakeMatrix A) Λ μ lam yBar) ∧
        ∀ y : TariffSpace 24,
          |smoothLeaderObj G h hβ (thetaAMatrix W A) (thetaBVec r p W A)
              (stackedOfftakeMatrix A) Λ μ lam yBar y -
            reducedLeaderObj G h hne (thetaAMatrix W A) (thetaBVec r p W A)
              (stackedOfftakeMatrix A) Λ μ lam yBar y| ≤
          ‖y‖ * ‖eucLin (Λ * stackedOfftakeMatrix A)‖ *
            ‖softplusProj G h hβ (eucLin (thetaAMatrix W A) y - thetaBVec r p W A) -
              projPolyhedron G h hne (eucLin (thetaAMatrix W A) y - thetaBVec r p W A)‖) ∧
      (∃ (M : ℕ) (hM : 0 < M) (D : Fin M → TariffSpace 24 × ProfileSpace 10 ecAssetCounts 24),
        empiricalSuboptLoss G h hne (stackedOfftakeMatrix A) Λ μ lam yBar D
          (thetaAMatrix W A) (thetaBVec r p W A) = 0 ∧
        (∃ ε > 0, ∃ ρ > 0,
          (∀ y ∈ Metric.closedBall (D ⟨0, hM⟩).1 ρ,
            ‖paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) y -
              paramResponse G h hne (thetaAMatrix W A) (thetaBVec r p W A) y‖ ≤ ε) ∧
          (∃ yHatStar ∈ Metric.closedBall (D ⟨0, hM⟩).1 ρ,
            IsMinOn
              (reducedLeaderObj G h hne (thetaAMatrix W A) (thetaBVec r p W A)
                (stackedOfftakeMatrix A) Λ μ lam yBar)
              (Metric.closedBall (D ⟨0, hM⟩).1 ρ) yHatStar) ∧
          (∀ yHatStar ∈ Metric.closedBall (D ⟨0, hM⟩).1 ρ,
            IsMinOn
              (reducedLeaderObj G h hne (thetaAMatrix W A) (thetaBVec r p W A)
                (stackedOfftakeMatrix A) Λ μ lam yBar)
              (Metric.closedBall (D ⟨0, hM⟩).1 ρ) yHatStar →
            reducedLeaderObj G h hne (thetaAMatrix W A) (thetaBVec r p W A)
              (stackedOfftakeMatrix A) Λ μ lam yBar yHatStar ≤
              reducedLeaderObj G h hne (thetaAMatrix W A) (thetaBVec r p W A)
                (stackedOfftakeMatrix A) Λ μ lam yBar (D ⟨0, hM⟩).1 +
                2 * trustRegionObjLipConst (stackedOfftakeMatrix A) Λ (D ⟨0, hM⟩).1 ρ * ε)) ∧
        (polyhedron G (dataConsistentRHS G D hM)).Nonempty ∧
        polyhedron G (dataConsistentRHS G D hM) ⊆ polyhedron G h) ∧
      (∀ (yStar : TariffSpace 24) (ζ : ℝ),
        (IsStackelbergEq G h hne (thetaAMatrix W A) (thetaBVec r p W A)
          (stackedOfftakeMatrix A) Λ μ lam yBar yStar ↔
          ∃ (xStar : ProfileSpace 10 ecAssetCounts 24) (θStar : EuclideanSpace ℝ (Fin q)),
            (xStar, yStar, θStar) ∈
              dcKKTSet G h (thetaAMatrix W A) (thetaBVec r p W A) ∧
            ∀ z ∈ dcKKTSet G h (thetaAMatrix W A) (thetaBVec r p W A),
              dcG (stackedOfftakeMatrix A) Λ μ lam yBar G h ζ (xStar, yStar, θStar) -
                dcP (stackedOfftakeMatrix A) Λ G ζ (xStar, yStar, θStar) ≤
              dcG (stackedOfftakeMatrix A) Λ μ lam yBar G h ζ z -
                dcP (stackedOfftakeMatrix A) Λ G ζ z) ∧
        sInf (Set.range (reducedLeaderObj G h hne (thetaAMatrix W A) (thetaBVec r p W A)
          (stackedOfftakeMatrix A) Λ μ lam yBar)) =
        sInf ((fun z ↦ dcG (stackedOfftakeMatrix A) Λ μ lam yBar G h ζ z -
          dcP (stackedOfftakeMatrix A) Λ G ζ z) ''
          dcKKTSet G h (thetaAMatrix W A) (thetaBVec r p W A))) := by
  let q_loc : Fin 10 → ℕ := fun _ ↦ ecLocalNumRows 24
  let G_loc : ∀ i : Fin 10, Matrix (Fin (q_loc i)) (Fin (ecAssetCounts i) × Fin 24) ℝ :=
    fun _ ↦ ecLocalMatrix 24 0 23
  let h_loc : ∀ i : Fin 10, Fin (q_loc i) → ℝ :=
    fun _ ↦ ecLocalRHS 24 (fun _ ↦ 4) (fun _ ↦ 1) 5 10 2
  let A : ∀ i : Fin 10, Matrix (Fin 24) (Fin (ecAssetCounts i) × Fin 24) ℝ :=
    fun _ ↦ ecOfftakeMatrix 24
  let W : Fin 10 → Matrix (Fin 24) (Fin 24) ℝ :=
    fun i ↦ ecPriceWeight (ecSampleSensitivity i)
  let G := combinedConstraintMatrix G_loc A
  let h := combinedConstraintRHS h_loc ecSampleGridCap
  have hC : coupledFeasibleSet ecSampleLocalSets A ecSampleGridCap = polyhedron G h := by
    have hloc_eq : ecSampleLocalSets = fun i ↦ polyhedron (G_loc i) (h_loc i) := by
      ext i x
      exact Set.ext_iff.mp (ecLocalSet_eq_polyhedron 24 (fun _ ↦ 4) 0 23 (fun _ ↦ 1) 5 10 2) x
    rw [hloc_eq]
    exact coupledFeasibleSet_eq_polyhedron G_loc h_loc A ecSampleGridCap
  have hx₀_int_coupled :
      ecSampleSlaterProfile ∈
        interior (coupledFeasibleSet ecSampleLocalSets A ecSampleGridCap) := by
    let V : Set (ProfileSpace 10 ecAssetCounts 24) :=
      (⋂ i : Fin 10, {x | agentSlice x i ∈ interior (ecSampleLocalSets i)}) ∩
      (⋂ t : Fin 24, {x | (eucLin (stackedOfftakeMatrix A) x) t < ecSampleGridCap t})
    have hV_open : IsOpen V := by
      refine (isOpen_iInter_of_finite fun i ↦ isOpen_interior.preimage ?_).inter
        (isOpen_iInter_of_finite fun t ↦
          isOpen_lt
            (((continuous_apply t).comp (PiLp.continuous_ofLp 2 _)).comp
              (eucLin (stackedOfftakeMatrix A)).continuous)
            continuous_const)
      have hcoord : LipschitzWith 1 (fun u : PiLp 2 (fun _ : Fin 10 ↦ AgentSpace 7 24) ↦ u i) :=
        LipschitzWith.of_dist_le_mul fun u v ↦ by
          simpa [dist_eq_norm] using PiLp.norm_apply_le (u - v) i
      simpa only [Function.comp_def, stackAgents_symm_apply] using
        hcoord.continuous.comp (stackAgents 10 ecAssetCounts 24).symm.continuous
    have hx₀_V : ecSampleSlaterProfile ∈ V := by
      refine ⟨mem_iInter.mpr fun i ↦ ?_, mem_iInter.mpr fun t ↦ ?_⟩
      · simpa [ecSampleSlaterProfile] using ecSampleDesired_mem_interior i
      · dsimp only [Set.mem_ofPred_eq]
        rw [eucLin_stackedOfftakeMatrix, WithLp.ofLp_sum, Finset.sum_apply]
        have hterm (i : Fin 10) :
            eucLin (A i) (agentSlice ecSampleSlaterProfile i) t ≤ (11 : ℝ) / 10 := by
          have hi9 : (i.1 : ℝ) ≤ 9 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)
          simp [A, ecSampleSlaterProfile, agentSlice_stackAgents,
            eucLin_ecOfftakeMatrix_apply, ecLoad_apply, ecBatCharge_apply, ecEVCharge_apply,
            ecBatSelfUse_apply, ecPVSelfUse_apply, ecSampleDesired]
          linarith
        have hsum : (∑ i : Fin 10, eucLin (A i) (agentSlice ecSampleSlaterProfile i) t) ≤
            10 * ((11 : ℝ) / 10) := by
          calc (∑ i : Fin 10, eucLin (A i) (agentSlice ecSampleSlaterProfile i) t)
              ≤ ∑ _ : Fin 10, ((11 : ℝ) / 10) := Finset.sum_le_sum fun i _ ↦ hterm i
            _ = 10 * ((11 : ℝ) / 10) := by simp
        have hb : ecSampleGridCap t = 20 := by simp [ecSampleGridCap]
        linarith
    have hV_sub : V ⊆ coupledFeasibleSet ecSampleLocalSets A ecSampleGridCap := by
      rintro x ⟨hloc, hcap⟩
      exact mem_coupledFeasibleSet_iff.mpr
        ⟨fun i ↦ interior_subset (mem_iInter.mp hloc i), fun t ↦ (mem_iInter.mp hcap t).le⟩
    exact mem_interior.mpr ⟨V, hV_sub, hV_open, hx₀_V⟩
  have hint : (interior (polyhedron G h)).Nonempty :=
    ⟨ecSampleSlaterProfile, by rwa [← hC]⟩
  have hne : (polyhedron G h).Nonempty :=
    ⟨ecSampleSlaterProfile, interior_subset (by rwa [← hC])⟩
  have hbd : Bornology.IsBounded (polyhedron G h) := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ProfileSpace 10 ecAssetCounts 24)]
    refine ⟨Real.sqrt (∑ _ : JointIdx 10 ecAssetCounts 24, (4 : ℝ) ^ 2), fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [← hC, mem_coupledFeasibleSet_iff] at hx
    have hsq : ‖x‖ ^ 2 ≤ ∑ _ : JointIdx 10 ecAssetCounts 24, (4 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_le_sum fun idx _ ↦ ?_
      have hp := (hx.1 idx.1).1 idx.2.1 idx.2.2
      change 0 ≤ agentSlice x idx.1 (idx.2.1, idx.2.2) ∧
        agentSlice x idx.1 (idx.2.1, idx.2.2) ≤ 4 at hp
      rw [agentSlice_apply] at hp
      rw [Real.norm_eq_abs, sq_abs]
      nlinarith
    exact (Real.sqrt_sq (norm_nonneg x)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hcomp : IsCompact (polyhedron G h) :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_polyhedron G h, hbd⟩
  have hr_ne : ∀ i : Fin 10, ecSampleDesired i ≠ 0 := by
    intro i heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) (0, 0)
    have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
    simp only [ecSampleDesired, ↓reduceIte, PiLp.zero_apply] at h0
    linarith
  have hp_ne : ecSampleRetailPrice ≠ 0 := by
    intro heq
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    simp [ecSampleRetailPrice] at h0
  have hb_pos : ∀ t : Fin 24, 0 < ecSampleGridCap t := by
    intro t; simp [ecSampleGridCap]
  obtain ⟨yStar, xStar, hbilevel⟩ := exists_isBilevelStackelbergEq ecSampleDesired
    ecSampleRetailPrice W A ecSampleGridCap ecDSOLambda
    (by norm_num [ecDSOMu] : (0 : ℝ) ≤ ecDSOMu)
    (by norm_num [ecDSOLam] : (0 : ℝ) < ecDSOLam) 1 hC hne hbd
  obtain ⟨_, hstack⟩ :=
    (isBilevelStackelbergEq_iff_isStackelbergEq hC hne).mp hbilevel
  let D : Fin 2 → TariffSpace 24 × ProfileSpace 10 ecAssetCounts 24 :=
    fun k ↦
      let yk : TariffSpace 24 := if k = 0 then 0 else onesVec 24
      (yk, paramResponse G h hne (thetaAMatrix W A)
        (thetaBVec ecSampleDesired ecSampleRetailPrice W A) yk)
  refine ⟨(∑ i : Fin 10, q_loc i) + 24, G, h, hne, ecSampleLocalSets, ecSampleDesired,
    ecSampleRetailPrice, ecSampleGridCap, W, A, ecDSOLambda, ecDSOMu, ecDSOLam, 1,
    rfl, rfl, rfl, hr_ne, hp_ne, hb_pos, hC, hcomp, hint, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    refine ⟨vGNESet_eq_singleton_projPolyhedron hC hne y, ?_⟩
    have hvgne : IsFollowerVGNE ecSampleLocalSets ecSampleDesired ecSampleRetailPrice W A
        ecSampleGridCap y
        (paramResponse G h hne (thetaAMatrix W A)
          (thetaBVec ecSampleDesired ecSampleRetailPrice W A) y) := by
      rw [← mem_vGNESet_iff, vGNESet_eq_singleton_projPolyhedron hC hne y, mem_singleton_iff]
    exact hvgne.isFollowerGNE
  · exact ⟨yStar, xStar, hbilevel, hstack, isClarkeStationary_of_isStackelbergEq hstack⟩
  · intro β hβ
    exact ⟨contDiff_smoothLeaderObj G h hβ (thetaAMatrix W A)
        (thetaBVec ecSampleDesired ecSampleRetailPrice W A) (stackedOfftakeMatrix A)
        ecDSOLambda ecDSOMu ecDSOLam 1,
      abs_smoothLeaderObj_sub_reducedLeaderObj_le G h hne hβ (thetaAMatrix W A)
        (thetaBVec ecSampleDesired ecSampleRetailPrice W A) (stackedOfftakeMatrix A)
        ecDSOLambda ecDSOMu ecDSOLam 1⟩
  · refine ⟨2, by decide, D, ?_, ?_,
      nonempty_polyhedron_dataConsistentRHS G D (by decide),
      polyhedron_dataConsistentRHS_subset (by decide) fun k ↦ paramResponse_mem G h hne _ _ _⟩
    · exact empiricalSuboptLoss_eq_zero_of_exact G h hne (stackedOfftakeMatrix A)
        ecDSOLambda ecDSOMu ecDSOLam 1 D (thetaAMatrix W A)
        (thetaBVec ecSampleDesired ecSampleRetailPrice W A) fun _ ↦ rfl
    · exact theorem2_combined G h hne (thetaAMatrix W A)
        (thetaBVec ecSampleDesired ecSampleRetailPrice W A) (thetaAMatrix W A)
        (thetaBVec ecSampleDesired ecSampleRetailPrice W A) (stackedOfftakeMatrix A)
        ecDSOLambda ecDSOMu ecDSOLam 1 (D ⟨0, by decide⟩).1
  · intro yStar' ζ
    exact proposition1_kkt_dc_equivalence hne (thetaAMatrix W A)
      (thetaBVec ecSampleDesired ecSampleRetailPrice W A) (stackedOfftakeMatrix A)
      ecDSOLambda ecDSOMu ecDSOLam 1 ζ yStar'

end Papers.arxiv_2605_00588
