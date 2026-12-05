module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin R Nelson, Jonathan J Crofts,
   "Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation Analysis Approach",
   arXiv:2610.36920 (v1), https://arxiv.org/abs/2610.36920v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ConstantDelay
public import PaperLib.Analysis.ODE.DelayStability
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Core Definitions for the Delayed Wilson--Cowan Neural Mass Model

Core definitions, equilibrium predicates, characteristic matrices and quasi-polynomials, Euler
discretization maps, parameter sets, and network couplings for Martin R. Nelson and Jonathan J.
Crofts, *Exploring Neural Dynamics with Time Delays: A Numerical and Bifurcation Analysis
Approach* (`arXiv:2610.36920v1`), reusing `ODE.IsGlobalConstantDelaySol`,
`ODE.IsConstantDelaySolOn`, `ODE.delayCharMatrix`, and `ODE.delayCharQuasipoly`.

## Main declarations

* `Papers.arxiv_2610_36920.IsEquilibrium`, `constant_isGlobalConstantDelaySol_iff`:
  delay-independent equilibrium condition `F xStar xStar = 0` and equivalence with constant
  solutions of `ODE.IsGlobalConstantDelaySol`.
* `Papers.arxiv_2610_36920.eulerIterate`: uniform-grid forward Euler map approximation.
* `Papers.arxiv_2610_36920.WCParams`, `wcSigmoid`, `wcRHS`, `IsWCEquilibrium`:
  two-population Wilson--Cowan model and equilibrium predicate.
* `Papers.arxiv_2610_36920.wcJac0Real`, `wcJacDelayReal`, `wcJac0`, `wcJacDelay`:
  instantaneous and delayed Jacobians at a Wilson--Cowan equilibrium.
* `Papers.arxiv_2610_36920.inPhaseEig`, `antiPhaseEig`, `scalarCharPoly`,
  `hopfFreq`, `hopfDelay`: decoupled eigenvalues, scalar characteristic quasi-polynomial, Hopf
  frequency `ω`, and Hopf delay sequence `τ_j`.
* `Papers.arxiv_2610_36920.gentleParams`, `richParams`: benchmark parameter sets.
* `Papers.arxiv_2610_36920.networkWCRHS`, `networkEqualDelayMatrix`, `networkDelayJacReal`,
  `networkDelayJac`: multi-region coupled Wilson--Cowan network dynamics and block Jacobians.

## Source correspondence

* `DDEsSIAMRev.tex`: Equations `\eqref{eqn:dde}`,
  `\eqref{eqn:history}`, `\eqref{eqn:FP}`, `\eqref{eqn:linear}`, `\eqref{eqn:CharEqn}`,
  `\eqref{eqn:EulerMap}`, `\eqref{eqn:WC}`, `\eqref{eqn:scalarchar}`, `\eqref{eqn:HopfDelays}`,
  `\eqref{eqn:network}`, and Table `\ref{tab:params}` (`arXiv:2610.36920v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36920

/-- An equilibrium point `xStar` of the delay differential equation `dx/dt = F (x t) (x (t - τ))`
satisfies `F xStar xStar = 0`, independent of the delay `τ`. -/
def IsEquilibrium {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (xStar : Fin n → ℝ) : Prop :=
  F xStar xStar = 0

lemma isEquilibrium_def {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (xStar : Fin n → ℝ) :
    IsEquilibrium F xStar ↔ F xStar xStar = 0 := by rfl

/-- A constant trajectory `t ↦ xStar` with constant history `t ↦ xStar` is a global
constant-delay solution of `dx/dt = F (x t) (x (t - τ))` if and only if `xStar` is an
equilibrium, independently of `τ`. -/
theorem constant_isGlobalConstantDelaySol_iff {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (τ : ℝ) (xStar : Fin n → ℝ) :
    ODE.IsGlobalConstantDelaySol τ (fun _ ↦ F) (fun _ ↦ xStar) (fun _ ↦ xStar) ↔
      IsEquilibrium F xStar := by
  rw [ODE.isGlobalConstantDelaySol_iff, isEquilibrium_def]
  constructor
  · rintro ⟨_, _, hderiv⟩
    have h1 := hderiv 1 (by norm_num)
    exact ((hasDerivAt_const (1 : ℝ) xStar).unique h1).symm
  · intro heq
    refine ⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ ?_⟩
    rw [heq]
    exact hasDerivAt_const t xStar

/-- Finite-horizon analogue of `constant_isGlobalConstantDelaySol_iff` on `[-τ, T]` for `0 < T`. -/
theorem constant_isConstantDelaySolOn_iff {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    {τ T : ℝ} (hT : 0 < T) (xStar : Fin n → ℝ) :
    ODE.IsConstantDelaySolOn τ T (fun _ ↦ F) (fun _ ↦ xStar) (fun _ ↦ xStar) ↔
      IsEquilibrium F xStar := by
  rw [ODE.isConstantDelaySolOn_iff, isEquilibrium_def]
  constructor
  · rintro ⟨_, _, hderiv⟩
    have ht : T / 2 ∈ Set.Ioc 0 T := ⟨by linarith, by linarith⟩
    have hnhds : Set.Icc 0 T ∈ nhds (T / 2) := Icc_mem_nhds (by linarith) (by linarith)
    have hhalf := (hderiv (T / 2) ht).hasDerivAt hnhds
    exact ((hasDerivAt_const (T / 2) xStar).unique hhalf).symm
  · intro heq
    refine ⟨fun _ _ ↦ rfl, continuousOn_const, fun t _ ↦ ?_⟩
    rw [heq]
    exact (hasDerivAt_const t xStar).hasDerivWithinAt

/-- Forward Euler map iterates `x_k` indexed by nonnegative integer `k : ℕ`, where
`eulerIterate` at integer `j : ℤ` is defined via `eulerIterateNat` for `j ≥ 0` and
`φ (j * (τ / m))` for `j < 0`. -/
noncomputable def eulerIterateNat {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (τ : ℝ) (m : ℕ) (φ : ℝ → (Fin n → ℝ)) : ℕ → (Fin n → ℝ)
  | 0 => φ 0
  | k + 1 =>
      let xk := eulerIterateNat F τ m φ k
      let xkm :=
        if k < m then φ (((k : ℤ) - (m : ℤ) : ℤ) * (τ / (m : ℝ)))
        else eulerIterateNat F τ m φ (k - m)
      xk + (τ / (m : ℝ)) • F xk xkm
termination_by k => k

/-- Forward Euler map iterates `x_k` on the uniform grid `t_k = k * (τ / m)` for `m ≥ 1`,
initialized with `x_k = φ (k * (τ / m))` for `k ≤ 0` and updated by
`x_{k+1} = x_k + (τ / m) • F x_k x_{k - m}` for `k ≥ 0`. -/
noncomputable def eulerIterate {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (τ : ℝ) (m : ℕ) (φ : ℝ → (Fin n → ℝ)) : ℤ → (Fin n → ℝ)
  | Int.ofNat k => eulerIterateNat F τ m φ k
  | Int.negSucc k => φ ((Int.negSucc k : ℝ) * (τ / (m : ℝ)))

@[simp]
lemma eulerIterate_zero {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (τ : ℝ) (m : ℕ) (φ : ℝ → (Fin n → ℝ)) :
    eulerIterate F τ m φ 0 = φ 0 := by
  change eulerIterateNat F τ m φ 0 = φ 0
  rw [eulerIterateNat]

@[simp]
lemma eulerIterate_negSucc {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (τ : ℝ) (m : ℕ) (φ : ℝ → (Fin n → ℝ)) (k : ℕ) :
    eulerIterate F τ m φ (Int.negSucc k) = φ ((Int.negSucc k : ℝ) * (τ / (m : ℝ))) := by
  rfl

lemma eulerIterate_nonpos {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (τ : ℝ) (m : ℕ) (φ : ℝ → (Fin n → ℝ)) {k : ℤ} (hk : k ≤ 0) :
    eulerIterate F τ m φ k = φ ((k : ℝ) * (τ / (m : ℝ))) := by
  cases k with
  | ofNat j =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero (Int.ofNat_le.mp hk)
    subst hj
    simp
  | negSucc j =>
    simp

lemma eulerIterate_ofNat_succ {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (τ : ℝ) (m : ℕ) (φ : ℝ → (Fin n → ℝ)) (k : ℕ) :
    eulerIterate F τ m φ (Int.ofNat (k + 1)) =
      eulerIterate F τ m φ (Int.ofNat k) +
        (τ / (m : ℝ)) • F (eulerIterate F τ m φ (Int.ofNat k))
          (eulerIterate F τ m φ ((Int.ofNat k : ℤ) - (m : ℤ))) := by
  change eulerIterateNat F τ m φ (k + 1) = _
  rw [eulerIterateNat]
  by_cases hkm : k < m
  · have hle : (Int.ofNat k : ℤ) - (m : ℤ) ≤ 0 := by
      change (k : ℤ) - (m : ℤ) ≤ 0
      omega
    rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hkm)), eulerIterate_nonpos F τ m φ hle]
    change eulerIterateNat F τ m φ k +
      (τ / (m : ℝ)) • F (eulerIterateNat F τ m φ k)
        (φ ((((k : ℤ) - (m : ℤ) : ℤ) : ℝ) * (τ / (m : ℝ)))) = _
    simp only [Int.ofNat_eq_natCast, Int.cast_sub, Int.cast_natCast]
    rfl
  · have hge : m ≤ k := Nat.le_of_not_lt hkm
    have heq : (Int.ofNat k : ℤ) - (m : ℤ) = Int.ofNat (k - m) := by
      change (k : ℤ) - (m : ℤ) = ((k - m : ℕ) : ℤ)
      omega
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hkm h)), heq]
    rfl

/-- Starting from a constant history at an equilibrium `xStar`, every iterate of the forward
Euler map remains equal to `xStar`. -/
theorem eulerIterate_eq_const_of_isEquilibrium {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (τ : ℝ) (m : ℕ) {xStar : Fin n → ℝ} (heq : IsEquilibrium F xStar) (k : ℤ) :
    eulerIterate F τ m (fun _ ↦ xStar) k = xStar := by
  cases k with
  | negSucc j => simp
  | ofNat j =>
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      cases j with
      | zero => simp
      | succ j =>
        rw [eulerIterate_ofNat_succ, ih j (Nat.lt_succ_self j)]
        have hback : eulerIterate F τ m (fun _ ↦ xStar) ((Int.ofNat j : ℤ) - (m : ℤ)) = xStar := by
          by_cases hle : (Int.ofNat j : ℤ) - (m : ℤ) ≤ 0
          · exact eulerIterate_nonpos F τ m (fun _ ↦ xStar) hle
          · push Not at hle
            have hm : m < j := by
              change 0 < (j : ℤ) - (m : ℤ) at hle
              omega
            have heqIdx : (Int.ofNat j : ℤ) - (m : ℤ) = Int.ofNat (j - m) := by
              change (j : ℤ) - (m : ℤ) = ((j - m : ℕ) : ℤ)
              omega
            rw [heqIdx]
            exact ih (j - m) (by omega)
        rw [hback, heq, smul_zero, add_zero]

/-- Parameters `(a, b, c, d, P, Q, β)` of the two-population Wilson--Cowan neural mass model. -/
@[ext]
structure WCParams where
  /-- Self-excitation weight of population `u`. -/
  a : ℝ
  /-- Cross-coupling weight from `v` to `u`. -/
  b : ℝ
  /-- Cross-coupling weight from `u` to `v`. -/
  c : ℝ
  /-- Self-coupling weight of population `v`. -/
  d : ℝ
  /-- Basal external input to population `u`. -/
  P : ℝ
  /-- Basal external input to population `v`. -/
  Q : ℝ
  /-- Sigmoid gain steepness `β`. -/
  β : ℝ

/-- Predicate asserting that the two populations of `WCParams` have identical parameters
`a = d`, `b = c`, and `P = Q`. -/
def WCParams.IsSymmetric (p : WCParams) : Prop :=
  p.a = p.d ∧ p.b = p.c ∧ p.P = p.Q

lemma WCParams.isSymmetric_def (p : WCParams) :
    p.IsSymmetric ↔ p.a = p.d ∧ p.b = p.c ∧ p.P = p.Q := by rfl

/-- The "gentle" parameter set from Table 3.1 (`a = 10, b = -10, c = 10, d = 2, P = -2, Q = -4,
β = 1`). -/
@[expose] def gentleParams : WCParams where
  a := 10
  b := -10
  c := 10
  d := 2
  P := -2
  Q := -4
  β := 1

@[simp] lemma gentleParams_a : gentleParams.a = 10 := rfl
@[simp] lemma gentleParams_b : gentleParams.b = -10 := rfl
@[simp] lemma gentleParams_c : gentleParams.c = 10 := rfl
@[simp] lemma gentleParams_d : gentleParams.d = 2 := rfl
@[simp] lemma gentleParams_P : gentleParams.P = -2 := rfl
@[simp] lemma gentleParams_Q : gentleParams.Q = -4 := rfl
@[simp] lemma gentleParams_β : gentleParams.β = 1 := rfl

/-- The "rich" symmetric parameter set from Table 3.1 (`a = d = -6, b = c = 2.5, P = Q = 0.2,
β = 60`). -/
@[expose] def richParams : WCParams where
  a := -6
  b := 2.5
  c := 2.5
  d := -6
  P := 0.2
  Q := 0.2
  β := 60

@[simp] lemma richParams_a : richParams.a = -6 := rfl
@[simp] lemma richParams_b : richParams.b = 2.5 := rfl
@[simp] lemma richParams_c : richParams.c = 2.5 := rfl
@[simp] lemma richParams_d : richParams.d = -6 := rfl
@[simp] lemma richParams_P : richParams.P = 0.2 := rfl
@[simp] lemma richParams_Q : richParams.Q = 0.2 := rfl
@[simp] lemma richParams_β : richParams.β = 60 := rfl

lemma richParams_isSymmetric : richParams.IsSymmetric :=
  ⟨rfl, rfl, rfl⟩

/-- Firing-rate sigmoid function `f(z) = 1 / (1 + exp (-β z))` of steepness `β`. -/
noncomputable def wcSigmoid (β z : ℝ) : ℝ :=
  Real.sigmoid (β * z)

lemma wcSigmoid_def (β z : ℝ) : wcSigmoid β z = Real.sigmoid (β * z) := by rfl

lemma wcSigmoid_eq (β z : ℝ) : wcSigmoid β z = 1 / (1 + Real.exp (-β * z)) := by
  rw [wcSigmoid_def, Real.sigmoid_def, one_div, neg_mul]

lemma wcSigmoid_pos (β z : ℝ) : 0 < wcSigmoid β z := by
  rw [wcSigmoid_def]
  exact Real.sigmoid_pos (β * z)

lemma wcSigmoid_lt_one (β z : ℝ) : wcSigmoid β z < 1 := by
  rw [wcSigmoid_def]
  exact Real.sigmoid_lt_one (β * z)

lemma continuous_wcSigmoid (β : ℝ) : Continuous (wcSigmoid β) := by
  have hfn : wcSigmoid β = fun z ↦ Real.sigmoid (β * z) := by
    ext z
    exact wcSigmoid_def β z
  rw [hfn]
  exact continuous_sigmoid.comp (continuous_const.mul continuous_id)

lemma wcSigmoid_strictMono {β : ℝ} (hβ : 0 < β) : StrictMono (wcSigmoid β) := by
  intro x y hab
  rw [wcSigmoid_def, wcSigmoid_def]
  exact Real.sigmoid_strictMono (mul_lt_mul_of_pos_left hab hβ)

lemma hasDerivAt_wcSigmoid (β z : ℝ) :
    HasDerivAt (wcSigmoid β) (β * wcSigmoid β z * (1 - wcSigmoid β z)) z := by
  have hfn : wcSigmoid β = fun t ↦ Real.sigmoid (β * t) := by
    ext t
    exact wcSigmoid_def β t
  rw [hfn]
  have h1 : HasDerivAt (fun t ↦ β * t) β z := by
    simpa using (hasDerivAt_id z).const_mul β
  have h2 : HasDerivAt (fun t ↦ Real.sigmoid (β * t))
      (Real.sigmoid (β * z) * (1 - Real.sigmoid (β * z)) * β) z :=
    (Real.hasDerivAt_sigmoid (β * z)).comp z h1
  convert h2 using 1
  dsimp only
  ring

/-- Right-hand side of the two-population delayed Wilson--Cowan equations
`du/dt = -u + f(a u_τ + b v_τ + P)` and `dv/dt = -v + f(c u_τ + d v_τ + Q)`. -/
noncomputable def wcRHS (p : WCParams) (x xd : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => -x 0 + wcSigmoid p.β (p.a * xd 0 + p.b * xd 1 + p.P)
  | 1 => -x 1 + wcSigmoid p.β (p.c * xd 0 + p.d * xd 1 + p.Q)

@[simp]
lemma wcRHS_zero (p : WCParams) (x xd : Fin 2 → ℝ) :
    wcRHS p x xd 0 = -x 0 + wcSigmoid p.β (p.a * xd 0 + p.b * xd 1 + p.P) := by rfl

@[simp]
lemma wcRHS_one (p : WCParams) (x xd : Fin 2 → ℝ) :
    wcRHS p x xd 1 = -x 1 + wcSigmoid p.β (p.c * xd 0 + p.d * xd 1 + p.Q) := by rfl

/-- Equilibrium equations `u* = f(a u* + b v* + P)` and `v* = f(c u* + d v* + Q)` for the
Wilson--Cowan model. -/
def IsWCEquilibrium (p : WCParams) (uStar vStar : ℝ) : Prop :=
  uStar = wcSigmoid p.β (p.a * uStar + p.b * vStar + p.P) ∧
    vStar = wcSigmoid p.β (p.c * uStar + p.d * vStar + p.Q)

lemma isWCEquilibrium_def (p : WCParams) (uStar vStar : ℝ) :
    IsWCEquilibrium p uStar vStar ↔
      uStar = wcSigmoid p.β (p.a * uStar + p.b * vStar + p.P) ∧
        vStar = wcSigmoid p.β (p.c * uStar + p.d * vStar + p.Q) := by rfl

/-- A pair `(uStar, vStar)` satisfies `IsWCEquilibrium p uStar vStar` if and only if
`![uStar, vStar]` is an equilibrium of `wcRHS p`. -/
theorem isEquilibrium_wcRHS_iff (p : WCParams) (uStar vStar : ℝ) :
    IsEquilibrium (wcRHS p) ![uStar, vStar] ↔ IsWCEquilibrium p uStar vStar := by
  rw [isEquilibrium_def, isWCEquilibrium_def, funext_iff, Fin.forall_fin_two]
  simp only [wcRHS_zero, wcRHS_one, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Pi.zero_apply]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨by linarith, by linarith⟩

/-- Real instantaneous Jacobian `DF = -I_2` of the Wilson--Cowan vector field. -/
def wcJac0Real : Matrix (Fin 2) (Fin 2) ℝ :=
  -(1 : Matrix (Fin 2) (Fin 2) ℝ)

lemma wcJac0Real_def : wcJac0Real = -(1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl

/-- Complexified instantaneous Jacobian `DF = -I_2` of the Wilson--Cowan vector field. -/
noncomputable def wcJac0 : Matrix (Fin 2) (Fin 2) ℂ :=
  wcJac0Real.map (algebraMap ℝ ℂ)

lemma wcJac0_def : wcJac0 = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [wcJac0, wcJac0Real_def]

/-- Real delayed Jacobian `DF_τ = [[k_u a, k_u b], [k_v c, k_v d]]` of the Wilson--Cowan vector
field at an equilibrium with sigmoid slopes `k_u = β u* (1 - u*)` and `k_v = β v* (1 - v*)`. -/
def wcJacDelayReal (p : WCParams) (uStar vStar : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let ku : ℝ := p.β * uStar * (1 - uStar)
  let kv : ℝ := p.β * vStar * (1 - vStar)
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => ku * p.a
    | 0, 1 => ku * p.b
    | 1, 0 => kv * p.c
    | 1, 1 => kv * p.d

@[simp]
lemma wcJacDelayReal_00 (p : WCParams) (uStar vStar : ℝ) :
    wcJacDelayReal p uStar vStar 0 0 = p.β * uStar * (1 - uStar) * p.a := by rfl

@[simp]
lemma wcJacDelayReal_01 (p : WCParams) (uStar vStar : ℝ) :
    wcJacDelayReal p uStar vStar 0 1 = p.β * uStar * (1 - uStar) * p.b := by rfl

@[simp]
lemma wcJacDelayReal_10 (p : WCParams) (uStar vStar : ℝ) :
    wcJacDelayReal p uStar vStar 1 0 = p.β * vStar * (1 - vStar) * p.c := by rfl

@[simp]
lemma wcJacDelayReal_11 (p : WCParams) (uStar vStar : ℝ) :
    wcJacDelayReal p uStar vStar 1 1 = p.β * vStar * (1 - vStar) * p.d := by rfl

/-- Complexified delayed Jacobian `DF_τ` of the Wilson--Cowan vector field. -/
noncomputable def wcJacDelay (p : WCParams) (uStar vStar : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (wcJacDelayReal p uStar vStar).map (algebraMap ℝ ℂ)

@[simp]
lemma wcJacDelay_apply (p : WCParams) (uStar vStar : ℝ) (i j : Fin 2) :
    wcJacDelay p uStar vStar i j = (wcJacDelayReal p uStar vStar i j : ℂ) := by rfl

/-- In-phase eigenvalue `η_s = k (a + b)` of `DF_τ` in the symmetric case. -/
def inPhaseEig (p : WCParams) (uStar : ℝ) : ℝ :=
  p.β * uStar * (1 - uStar) * (p.a + p.b)

lemma inPhaseEig_def (p : WCParams) (uStar : ℝ) :
    inPhaseEig p uStar = p.β * uStar * (1 - uStar) * (p.a + p.b) := by rfl

/-- Anti-phase eigenvalue `η_a = k (a - b)` of `DF_τ` in the symmetric case. -/
def antiPhaseEig (p : WCParams) (uStar : ℝ) : ℝ :=
  p.β * uStar * (1 - uStar) * (p.a - p.b)

lemma antiPhaseEig_def (p : WCParams) (uStar : ℝ) :
    antiPhaseEig p uStar = p.β * uStar * (1 - uStar) * (p.a - p.b) := by rfl

/-- Scalar characteristic quasi-polynomial `λ + 1 - η * exp (-λ * τ)` of a single decoupled
eigenvalue mode `η ∈ ℂ`. -/
noncomputable def scalarCharPoly (η : ℂ) (τ : ℝ) (lam : ℂ) : ℂ :=
  lam + 1 - η * Complex.exp (-lam * (τ : ℂ))

lemma scalarCharPoly_def (η : ℂ) (τ : ℝ) (lam : ℂ) :
    scalarCharPoly η τ lam = lam + 1 - η * Complex.exp (-lam * (τ : ℂ)) := by rfl

/-- Critical Hopf oscillation frequency `ω = √(|η|^2 - 1)` for a characteristic mode `η ∈ ℂ`. -/
noncomputable def hopfFreq (η : ℂ) : ℝ :=
  Real.sqrt (Complex.normSq η - 1)

lemma hopfFreq_def (η : ℂ) : hopfFreq η = Real.sqrt (Complex.normSq η - 1) := by rfl

/-- Sequence of Hopf bifurcation delays `τ_j = (arg η - arctan ω + 2 π j) / ω` (`j ∈ ℤ`)
for a characteristic mode `η ∈ ℂ` with `|η| > 1`. -/
noncomputable def hopfDelay (η : ℂ) (j : ℤ) : ℝ :=
  (Complex.arg η - Real.arctan (hopfFreq η) + 2 * Real.pi * (j : ℝ)) / hopfFreq η

lemma hopfDelay_def (η : ℂ) (j : ℤ) :
    hopfDelay η j =
      (Complex.arg η - Real.arctan (hopfFreq η) + 2 * Real.pi * (j : ℝ)) / hopfFreq η := by
  rfl

/-- Right-hand side of the `N`-region coupled Wilson--Cowan network model (`eqn:network`) when
all delays are equal: `du_i/dt = -u_i + f(a u_{i,τ} + b v_{i,τ} + ε ∑_j W_{ij} u_{j,τ} + P)` and
`dv_i/dt = -v_i + f(c u_{i,τ} + d v_{i,τ} + Q)`. -/
noncomputable def networkWCRHS {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (x xd : Fin N ⊕ Fin N → ℝ) : Fin N ⊕ Fin N → ℝ
  | Sum.inl i =>
      -x (Sum.inl i) +
        wcSigmoid p.β (p.a * xd (Sum.inl i) + p.b * xd (Sum.inr i) +
          ε * ∑ j : Fin N, W i j * xd (Sum.inl j) + p.P)
  | Sum.inr i =>
      -x (Sum.inr i) + wcSigmoid p.β (p.c * xd (Sum.inl i) + p.d * xd (Sum.inr i) + p.Q)

@[simp]
lemma networkWCRHS_inl {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (x xd : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    networkWCRHS p W ε x xd (Sum.inl i) =
      -x (Sum.inl i) +
        wcSigmoid p.β (p.a * xd (Sum.inl i) + p.b * xd (Sum.inr i) +
          ε * ∑ j : Fin N, W i j * xd (Sum.inl j) + p.P) := by rfl

@[simp]
lemma networkWCRHS_inr {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) (x xd : Fin N ⊕ Fin N → ℝ) (i : Fin N) :
    networkWCRHS p W ε x xd (Sum.inr i) =
      -x (Sum.inr i) + wcSigmoid p.β (p.c * xd (Sum.inl i) + p.d * xd (Sum.inr i) + p.Q) := by rfl

/-- The `2N × 2N` block coupling matrix `M = [[a I + ε W, b I], [c I, d I]]` appearing inside
the sigmoid argument of the equal-delay `N`-region network (`Section 7.1`). -/
def networkEqualDelayMatrix {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  Matrix.fromBlocks
    (p.a • (1 : Matrix (Fin N) (Fin N) ℝ) + ε • W)
    (p.b • (1 : Matrix (Fin N) (Fin N) ℝ))
    (p.c • (1 : Matrix (Fin N) (Fin N) ℝ))
    (p.d • (1 : Matrix (Fin N) (Fin N) ℝ))

lemma networkEqualDelayMatrix_def {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε : ℝ) :
    networkEqualDelayMatrix p W ε =
      Matrix.fromBlocks
        (p.a • (1 : Matrix (Fin N) (Fin N) ℝ) + ε • W)
        (p.b • (1 : Matrix (Fin N) (Fin N) ℝ))
        (p.c • (1 : Matrix (Fin N) (Fin N) ℝ))
        (p.d • (1 : Matrix (Fin N) (Fin N) ℝ)) := by rfl

/-- Real `2N × 2N` delayed Jacobian matrix of the `N`-region network at a spatially uniform
equilibrium `(u* 1, v* 1)` with sigmoid slopes `k_u = β u* (1 - u*)` and
`k_v = β v* (1 - v*)`. -/
def networkDelayJacReal {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε uStar vStar : ℝ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ :=
  let ku : ℝ := p.β * uStar * (1 - uStar)
  let kv : ℝ := p.β * vStar * (1 - vStar)
  Matrix.fromBlocks
    (ku • (p.a • (1 : Matrix (Fin N) (Fin N) ℝ) + ε • W))
    ((ku * p.b) • (1 : Matrix (Fin N) (Fin N) ℝ))
    ((kv * p.c) • (1 : Matrix (Fin N) (Fin N) ℝ))
    ((kv * p.d) • (1 : Matrix (Fin N) (Fin N) ℝ))

lemma networkDelayJacReal_def {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε uStar vStar : ℝ) :
    networkDelayJacReal p W ε uStar vStar =
      Matrix.fromBlocks
        ((p.β * uStar * (1 - uStar)) • (p.a • (1 : Matrix (Fin N) (Fin N) ℝ) + ε • W))
        ((p.β * uStar * (1 - uStar) * p.b) • (1 : Matrix (Fin N) (Fin N) ℝ))
        ((p.β * vStar * (1 - vStar) * p.c) • (1 : Matrix (Fin N) (Fin N) ℝ))
        ((p.β * vStar * (1 - vStar) * p.d) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by rfl

/-- Complex `2N × 2N` delayed Jacobian matrix of the `N`-region network at a spatially uniform
equilibrium `(u* 1, v* 1)`. -/
noncomputable def networkDelayJac {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε uStar vStar : ℝ) : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ :=
  (networkDelayJacReal p W ε uStar vStar).map (algebraMap ℝ ℂ)

lemma networkDelayJac_def {N : ℕ} (p : WCParams) (W : Matrix (Fin N) (Fin N) ℝ)
    (ε uStar vStar : ℝ) :
    networkDelayJac p W ε uStar vStar =
      (networkDelayJacReal p W ε uStar vStar).map (algebraMap ℝ ℂ) := by rfl

end Papers.arxiv_2610_36920
