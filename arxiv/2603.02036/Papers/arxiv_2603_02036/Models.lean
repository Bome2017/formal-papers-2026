module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edward A. Turner, Francisco Crespo, Joan
   Gimeno, Ernest Fontich, Santiago F. Elena, Josep Sardanyés, "Lag-Induced Critical Transitions
   to Extinction in Replicating Systems", arXiv:2603.02036 (v1),
   https://arxiv.org/abs/2603.02036v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Quasispecies–RdRp and Minimal Replicator Delay Differential Models

Core definitions for the two delay differential equation (DDE) systems analyzed in
Turner, Crespo, Gimeno, Fontich, Elena, and Sardanyés (`arXiv:2603.02036v1`):

1. **Three-variable quasispecies–RdRp DDE model** (`\eqref{eq:DIviruses}`): tracks the master
   genome `x₀(t)`, aggregated mutant class `x₁(t)`, and viral RNA-dependent RNA polymerase
   (RdRp) `p(t)` with maturation lag `τ` and competition factor `Φ(x₀, x₁) = 1 - x₀ - x₁`.
2. **Two-variable minimal replicator–polymerase DDE model** (`\eqref{eq:simpler}`): tracks a
   self-replicating genome `x(t)` and its polymerase `y(t)` with delay `τ` and decay rate `ε`,
   together with its equilibria `P₀`, `P₋`, `P₊`, saddle-node bifurcation point `(1/3, 1/2)` at
   `ε_c = 1/3`, Jacobian matrix, and linearized DDE characteristic function `F(λ, τ)`.

## Main declarations

- `carryingCapacity`, `quasispeciesVecField`, `IsQuasispeciesDDE`, `IsQuasispeciesEquilibrium`
- `quasispeciesOrigin`, `quasispeciesDiscriminant`, `quasispeciesEqPlus`, `quasispeciesEqMinus`
- `paperAppendix2Discriminant`, `paperAppendix2EqPlus`, `paperAppendix2EqMinus`
- `minimalVecField`, `IsMinimalDDE`, `IsMinimalEquilibrium`
- `minimalOrigin`, `minimalDiscriminant`, `minimalEqPlus`, `minimalEqMinus`
- `minimalCriticalDecay`, `minimalBifurcationPoint`
- `minimalJac`, `minimalLinearA0`, `minimalLinearA1`, `minimalCharFun`

## Source correspondence

- `Sardanyes_et_al_PRE.tex`:
  - `\eqref{eq:DIviruses}` (lines 157–173): `carryingCapacity`, `quasispeciesVecField`,
    `IsQuasispeciesDDE`, `IsQuasispeciesEquilibrium`.
  - Appendix 2 (lines 229–240): `quasispeciesOrigin`, `quasispeciesDiscriminant`,
    `quasispeciesEqPlus`, `quasispeciesEqMinus`, and the unamended expressions
    `paperAppendix2Discriminant`, `paperAppendix2EqPlus`, `paperAppendix2EqMinus`.
  - `\eqref{eq:simpler}` (lines 183–190): `minimalVecField`, `IsMinimalDDE`,
    `IsMinimalEquilibrium`, `minimalOrigin`, `minimalDiscriminant`, `minimalEqPlus`,
    `minimalEqMinus`, `minimalCriticalDecay`, `minimalBifurcationPoint`.
  - Appendix 3 (`\eqref{eq:char}`, lines 248–266): `minimalJac`, `minimalLinearA0`,
    `minimalLinearA1`, `minimalCharFun`.

## Formalization Notes

- Appendix 2 (`Sardanyes_et_al_PRE.tex`, lines 233–237) prints equilibrium expressions for
  `P_± = (x_{0±}, x_{1±}, p_±)` with sign and factor swaps between `(x_0, x_1)` and `p` and inside
  the discriminant `χ`. Both the exact algebraic expressions (`quasispeciesEqPlus`,
  `quasispeciesEqMinus`) and the unamended Appendix 2 expressions (`paperAppendix2EqPlus`,
  `paperAppendix2EqMinus`) are defined here so their discrepancy is proved formally.
-/

namespace Papers.arxiv_2603_02036

@[expose] public section

open Set

/-! ### Three-variable Quasispecies–RdRp Delay Model -/

/-- Competition factor `Φ(x₀, x₁) = 1 - x₀ - x₁` under normalized carrying capacity. -/
noncomputable def carryingCapacity (x₀ x₁ : ℝ) : ℝ :=
  1 - x₀ - x₁

theorem carryingCapacity_def (x₀ x₁ : ℝ) :
    carryingCapacity x₀ x₁ = 1 - x₀ - x₁ := rfl

/-- Right-hand side vector field of the quasispecies–RdRp DDE system (`\eqref{eq:DIviruses}`):
- `dx₀/dt = (1 - μ) γ x₀ r₀ pDelayed Φ(x₀, x₁) - ε₀ x₀`
- `dx₁/dt = pDelayed (μ γ r₀ x₀ + (1 - γ) r₁ x₁) Φ(x₀, x₁) - ε₁ x₁`
- `dp/dt = k x₀ (1 - p) - εp p`. -/
noncomputable def quasispeciesVecField
    (r₀ r₁ μ γ k ε₀ ε₁ εp x₀ x₁ p pDelayed : ℝ) : ℝ × ℝ × ℝ :=
  let Φ := carryingCapacity x₀ x₁
  ( (1 - μ) * γ * x₀ * r₀ * pDelayed * Φ - ε₀ * x₀,
    pDelayed * (μ * γ * r₀ * x₀ + (1 - γ) * r₁ * x₁) * Φ - ε₁ * x₁,
    k * x₀ * (1 - p) - εp * p )

theorem quasispeciesVecField_def
    (r₀ r₁ μ γ k ε₀ ε₁ εp x₀ x₁ p pDelayed : ℝ) :
    quasispeciesVecField r₀ r₁ μ γ k ε₀ ε₁ εp x₀ x₁ p pDelayed =
      ( (1 - μ) * γ * x₀ * r₀ * pDelayed * (1 - x₀ - x₁) - ε₀ * x₀,
        pDelayed * (μ * γ * r₀ * x₀ + (1 - γ) * r₁ * x₁) * (1 - x₀ - x₁) - ε₁ * x₁,
        k * x₀ * (1 - p) - εp * p ) := rfl

/-- A triple of real functions `(x₀, x₁, p)` solves the quasispecies–RdRp DDE system with
replication delay `τ` on `[0, ∞)` if for every `t ≥ 0` their derivatives at `t` equal
`quasispeciesVecField` evaluated at `(x₀ t, x₁ t, p t, p (t - τ))`. -/
def IsQuasispeciesDDE
    (r₀ r₁ μ γ k ε₀ ε₁ εp τ : ℝ) (x₀ x₁ p : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    let v := quasispeciesVecField r₀ r₁ μ γ k ε₀ ε₁ εp (x₀ t) (x₁ t) (p t) (p (t - τ))
    HasDerivAt x₀ v.1 t ∧ HasDerivAt x₁ v.2.1 t ∧ HasDerivAt p v.2.2 t

theorem isQuasispeciesDDE_iff
    (r₀ r₁ μ γ k ε₀ ε₁ εp τ : ℝ) (x₀ x₁ p : ℝ → ℝ) :
    IsQuasispeciesDDE r₀ r₁ μ γ k ε₀ ε₁ εp τ x₀ x₁ p ↔
      ∀ t ∈ Ici (0 : ℝ),
        let v := quasispeciesVecField r₀ r₁ μ γ k ε₀ ε₁ εp (x₀ t) (x₁ t) (p t) (p (t - τ))
        HasDerivAt x₀ v.1 t ∧ HasDerivAt x₁ v.2.1 t ∧ HasDerivAt p v.2.2 t :=
  Iff.rfl

/-- Equilibrium condition for the quasispecies–RdRp DDE system (`pDelayed = p`). -/
def IsQuasispeciesEquilibrium
    (r₀ r₁ μ γ k ε₀ ε₁ εp x₀ x₁ p : ℝ) : Prop :=
  quasispeciesVecField r₀ r₁ μ γ k ε₀ ε₁ εp x₀ x₁ p p = (0, 0, 0)

theorem isQuasispeciesEquilibrium_iff
    (r₀ r₁ μ γ k ε₀ ε₁ εp x₀ x₁ p : ℝ) :
    IsQuasispeciesEquilibrium r₀ r₁ μ γ k ε₀ ε₁ εp x₀ x₁ p ↔
      (1 - μ) * γ * x₀ * r₀ * p * (1 - x₀ - x₁) - ε₀ * x₀ = 0 ∧
      p * (μ * γ * r₀ * x₀ + (1 - γ) * r₁ * x₁) * (1 - x₀ - x₁) - ε₁ * x₁ = 0 ∧
      k * x₀ * (1 - p) - εp * p = 0 := by
  simp [IsQuasispeciesEquilibrium, quasispeciesVecField_def, Prod.mk.injEq]

/-- The full-extinction equilibrium `P₀ = (0, 0, 0)` of the quasispecies–RdRp system. -/
noncomputable def quasispeciesOrigin : ℝ × ℝ × ℝ := (0, 0, 0)

theorem quasispeciesOrigin_def : quasispeciesOrigin = (0, 0, 0) := rfl

/-- Exact quadratic discriminant `Δ = k (α + β) [k (α + β) (ε + β)² + 4 β (α - γ) ε²]`
for the nontrivial equilibria of the reduced quasispecies–RdRp system (`r₀ = 1, r₁ = r,
ε₀ = ε₁ = εp = ε`), where `α = r (1 - γ)` and `β = γ (μ - 1)`. -/
noncomputable def quasispeciesDiscriminant (r μ γ k ε : ℝ) : ℝ :=
  let α := r * (1 - γ)
  let β := γ * (μ - 1)
  k * (α + β) * (k * (α + β) * (ε + β) ^ 2 + 4 * β * (α - γ) * ε ^ 2)

theorem quasispeciesDiscriminant_def (r μ γ k ε : ℝ) :
    quasispeciesDiscriminant r μ γ k ε =
      k * (r * (1 - γ) + γ * (μ - 1)) *
        (k * (r * (1 - γ) + γ * (μ - 1)) * (ε + γ * (μ - 1)) ^ 2 +
          4 * (γ * (μ - 1)) * (r * (1 - γ) - γ) * ε ^ 2) := rfl

/-- Exact genomes–RdRp persistence equilibrium `P₊ = (x₀₊, x₁₊, p₊)` of the reduced
quasispecies–RdRp system (`r₀ = 1, r₁ = r, ε₀ = ε₁ = εp = ε`). -/
noncomputable def quasispeciesEqPlus (r μ γ k ε : ℝ) : ℝ × ℝ × ℝ :=
  let α := r * (1 - γ)
  let β := γ * (μ - 1)
  let χ := Real.sqrt (quasispeciesDiscriminant r μ γ k ε)
  let dX := k * (α + β) * (ε + β) - χ
  let dP := k * (α + β) * (ε - β) + χ
  ( -2 * (α + β) * ε ^ 2 / dX,
    2 * γ * μ * ε ^ 2 / dX,
    2 * k * (α + β) * ε / dP )

theorem quasispeciesEqPlus_def (r μ γ k ε : ℝ) :
    quasispeciesEqPlus r μ γ k ε =
      let α := r * (1 - γ)
      let β := γ * (μ - 1)
      let χ := Real.sqrt (quasispeciesDiscriminant r μ γ k ε)
      let dX := k * (α + β) * (ε + β) - χ
      let dP := k * (α + β) * (ε - β) + χ
      ( -2 * (α + β) * ε ^ 2 / dX,
        2 * γ * μ * ε ^ 2 / dX,
        2 * k * (α + β) * ε / dP ) := rfl

/-- Exact interior saddle equilibrium `P₋ = (x₀₋, x₁₋, p₋)` of the reduced
quasispecies–RdRp system (`r₀ = 1, r₁ = r, ε₀ = ε₁ = εp = ε`). -/
noncomputable def quasispeciesEqMinus (r μ γ k ε : ℝ) : ℝ × ℝ × ℝ :=
  let α := r * (1 - γ)
  let β := γ * (μ - 1)
  let χ := Real.sqrt (quasispeciesDiscriminant r μ γ k ε)
  let dX := k * (α + β) * (ε + β) + χ
  let dP := k * (α + β) * (ε - β) - χ
  ( -2 * (α + β) * ε ^ 2 / dX,
    2 * γ * μ * ε ^ 2 / dX,
    2 * k * (α + β) * ε / dP )

theorem quasispeciesEqMinus_def (r μ γ k ε : ℝ) :
    quasispeciesEqMinus r μ γ k ε =
      let α := r * (1 - γ)
      let β := γ * (μ - 1)
      let χ := Real.sqrt (quasispeciesDiscriminant r μ γ k ε)
      let dX := k * (α + β) * (ε + β) + χ
      let dP := k * (α + β) * (ε - β) - χ
      ( -2 * (α + β) * ε ^ 2 / dX,
        2 * γ * μ * ε ^ 2 / dX,
        2 * k * (α + β) * ε / dP ) := rfl

/-- Unamended expression inside `χ` printed in Appendix 2 of `Sardanyes_et_al_PRE.tex`. -/
noncomputable def paperAppendix2Discriminant (r μ γ k ε : ℝ) : ℝ :=
  let α := r * (1 - γ)
  let β := γ * (μ - 1)
  (-k) * (α + β) * (4 * β * (α + γ) * ε ^ 2 - k * (α + β) * (ε - β) ^ 2)

theorem paperAppendix2Discriminant_def (r μ γ k ε : ℝ) :
    paperAppendix2Discriminant r μ γ k ε =
      let α := r * (1 - γ)
      let β := γ * (μ - 1)
      (-k) * (α + β) * (4 * β * (α + γ) * ε ^ 2 - k * (α + β) * (ε - β) ^ 2) := rfl

/-- Unamended expression for `P₊` printed in Appendix 2 of `Sardanyes_et_al_PRE.tex`
(upper sign: `+` in `x₀, x₁` denominator, `-` in `p` denominator). -/
noncomputable def paperAppendix2EqPlus (r μ γ k ε : ℝ) : ℝ × ℝ × ℝ :=
  let α := r * (1 - γ)
  let β := γ * (μ - 1)
  let χ := Real.sqrt (paperAppendix2Discriminant r μ γ k ε)
  let dX := k * (α + β) * (ε - β) + χ
  let dP := k * (α + β) * (ε + β) - χ
  ( -2 * (α + β) * ε ^ 2 / dX,
    -2 * γ * μ * ε ^ 2 / dX,
    2 * k * (α + β) * ε / dP )

theorem paperAppendix2EqPlus_def (r μ γ k ε : ℝ) :
    paperAppendix2EqPlus r μ γ k ε =
      let α := r * (1 - γ)
      let β := γ * (μ - 1)
      let χ := Real.sqrt (paperAppendix2Discriminant r μ γ k ε)
      let dX := k * (α + β) * (ε - β) + χ
      let dP := k * (α + β) * (ε + β) - χ
      ( -2 * (α + β) * ε ^ 2 / dX,
        -2 * γ * μ * ε ^ 2 / dX,
        2 * k * (α + β) * ε / dP ) := rfl

/-- Unamended expression for `P₋` printed in Appendix 2 of `Sardanyes_et_al_PRE.tex`
(lower sign: `-` in `x₀, x₁` denominator, `+` in `p` denominator). -/
noncomputable def paperAppendix2EqMinus (r μ γ k ε : ℝ) : ℝ × ℝ × ℝ :=
  let α := r * (1 - γ)
  let β := γ * (μ - 1)
  let χ := Real.sqrt (paperAppendix2Discriminant r μ γ k ε)
  let dX := k * (α + β) * (ε - β) - χ
  let dP := k * (α + β) * (ε + β) + χ
  ( -2 * (α + β) * ε ^ 2 / dX,
    -2 * γ * μ * ε ^ 2 / dX,
    2 * k * (α + β) * ε / dP )

theorem paperAppendix2EqMinus_def (r μ γ k ε : ℝ) :
    paperAppendix2EqMinus r μ γ k ε =
      let α := r * (1 - γ)
      let β := γ * (μ - 1)
      let χ := Real.sqrt (paperAppendix2Discriminant r μ γ k ε)
      let dX := k * (α + β) * (ε - β) - χ
      let dP := k * (α + β) * (ε + β) + χ
      ( -2 * (α + β) * ε ^ 2 / dX,
        -2 * γ * μ * ε ^ 2 / dX,
        2 * k * (α + β) * ε / dP ) := rfl

/-! ### Two-Variable Minimal Replicator–Polymerase Delay Model -/

/-- Right-hand side vector field of the minimal two-variable replicator–polymerase DDE
system (`\eqref{eq:simpler}`):
- `dx/dt = x · yDelayed · (1 - x) - ε x`
- `dy/dt = x · (1 - y) - ε y`. -/
noncomputable def minimalVecField (ε x y yDelayed : ℝ) : ℝ × ℝ :=
  (x * yDelayed * (1 - x) - ε * x, x * (1 - y) - ε * y)

theorem minimalVecField_def (ε x y yDelayed : ℝ) :
    minimalVecField ε x y yDelayed =
      (x * yDelayed * (1 - x) - ε * x, x * (1 - y) - ε * y) := rfl

/-- A pair of real functions `(x, y)` solves the minimal replicator–polymerase DDE system with
replication delay `τ` on `[0, ∞)` if for every `t ≥ 0` their derivatives at `t` equal
`minimalVecField ε (x t) (y t) (y (t - τ))`. -/
def IsMinimalDDE (ε τ : ℝ) (x y : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ici (0 : ℝ),
    let v := minimalVecField ε (x t) (y t) (y (t - τ))
    HasDerivAt x v.1 t ∧ HasDerivAt y v.2 t

theorem isMinimalDDE_iff (ε τ : ℝ) (x y : ℝ → ℝ) :
    IsMinimalDDE ε τ x y ↔
      ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt x (x t * y (t - τ) * (1 - x t) - ε * x t) t ∧
        HasDerivAt y (x t * (1 - y t) - ε * y t) t := by
  simp [IsMinimalDDE, minimalVecField_def]

/-- Equilibrium condition for the minimal replicator–polymerase DDE system (`yDelayed = y`). -/
def IsMinimalEquilibrium (ε x y : ℝ) : Prop :=
  minimalVecField ε x y y = (0, 0)

theorem isMinimalEquilibrium_iff (ε x y : ℝ) :
    IsMinimalEquilibrium ε x y ↔
      x * y * (1 - x) - ε * x = 0 ∧ x * (1 - y) - ε * y = 0 := by
  simp [IsMinimalEquilibrium, minimalVecField_def, Prod.mk.injEq]

/-- Extinction equilibrium `P₀ = (0, 0)` of the minimal replicator–polymerase system. -/
noncomputable def minimalOrigin : ℝ × ℝ := (0, 0)

theorem minimalOrigin_def : minimalOrigin = (0, 0) := rfl

/-- Discriminant `1 - 2ε - 3ε²` for existence of nontrivial equilibria of `\eqref{eq:simpler}`. -/
noncomputable def minimalDiscriminant (ε : ℝ) : ℝ :=
  1 - 2 * ε - 3 * ε ^ 2

theorem minimalDiscriminant_def (ε : ℝ) :
    minimalDiscriminant ε = 1 - 2 * ε - 3 * ε ^ 2 := rfl

/-- Upper nontrivial equilibrium `P₊ = (x₊, x₊ / (x₊ + ε))` of `\eqref{eq:simpler}`, where
`x₊ = ((1 - ε) + √(1 - 2ε - 3ε²)) / 2`. -/
noncomputable def minimalEqPlus (ε : ℝ) : ℝ × ℝ :=
  let xPlus := ((1 - ε) + Real.sqrt (minimalDiscriminant ε)) / 2
  (xPlus, xPlus / (xPlus + ε))

theorem minimalEqPlus_def (ε : ℝ) :
    minimalEqPlus ε =
      let xPlus := ((1 - ε) + Real.sqrt (minimalDiscriminant ε)) / 2
      (xPlus, xPlus / (xPlus + ε)) := rfl

/-- Lower nontrivial equilibrium `P₋ = (x₋, x₋ / (x₋ + ε))` of `\eqref{eq:simpler}`, where
`x₋ = ((1 - ε) - √(1 - 2ε - 3ε²)) / 2`. -/
noncomputable def minimalEqMinus (ε : ℝ) : ℝ × ℝ :=
  let xMinus := ((1 - ε) - Real.sqrt (minimalDiscriminant ε)) / 2
  (xMinus, xMinus / (xMinus + ε))

theorem minimalEqMinus_def (ε : ℝ) :
    minimalEqMinus ε =
      let xMinus := ((1 - ε) - Real.sqrt (minimalDiscriminant ε)) / 2
      (xMinus, xMinus / (xMinus + ε)) := rfl

/-- Critical saddle-node bifurcation decay rate `ε_c = 1 / 3` for `\eqref{eq:simpler}`. -/
noncomputable def minimalCriticalDecay : ℝ := 1 / 3

theorem minimalCriticalDecay_def : minimalCriticalDecay = 1 / 3 := rfl

/-- Saddle-node bifurcation point `x_c = (1 / 3, 1 / 2)` of `\eqref{eq:simpler}` at `ε_c = 1/3`. -/
noncomputable def minimalBifurcationPoint : ℝ × ℝ := (1 / 3, 1 / 2)

theorem minimalBifurcationPoint_def : minimalBifurcationPoint = (1 / 3, 1 / 2) := rfl

/-- Instantaneous (`τ = 0`) Jacobian matrix `J(x, y)` of `\eqref{eq:simpler}` at `(x, y)`. -/
noncomputable def minimalJac (ε x y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => y * (1 - 2 * x) - ε
    | 0, 1 => x * (1 - x)
    | 1, 0 => 1 - y
    | 1, 1 => -(x + ε)

theorem minimalJac_def (ε x y : ℝ) :
    minimalJac ε x y =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => y * (1 - 2 * x) - ε
        | 0, 1 => x * (1 - x)
        | 1, 0 => 1 - y
        | 1, 1 => -(x + ε) := rfl

/-- Non-delayed linear part `A₀` of the linearization of `\eqref{eq:simpler}` around `(x*, y*)`. -/
noncomputable def minimalLinearA0 (ε xStar yStar : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => ((yStar * (1 - 2 * xStar) - ε : ℝ) : ℂ)
    | 0, 1 => 0
    | 1, 0 => ((1 - yStar : ℝ) : ℂ)
    | 1, 1 => ((-(xStar + ε) : ℝ) : ℂ)

theorem minimalLinearA0_def (ε xStar yStar : ℝ) :
    minimalLinearA0 ε xStar yStar =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => ((yStar * (1 - 2 * xStar) - ε : ℝ) : ℂ)
        | 0, 1 => 0
        | 1, 0 => ((1 - yStar : ℝ) : ℂ)
        | 1, 1 => ((-(xStar + ε) : ℝ) : ℂ) := rfl

/-- Delayed linear part `A₁` of the linearization of `\eqref{eq:simpler}` around `(x*, y*)`. -/
noncomputable def minimalLinearA1 (xStar : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => ((xStar * (1 - xStar) : ℝ) : ℂ)
    | 1, 0 => 0
    | 1, 1 => 0

theorem minimalLinearA1_def (xStar : ℝ) :
    minimalLinearA1 xStar =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => ((xStar * (1 - xStar) : ℝ) : ℂ)
        | 1, 0 => 0
        | 1, 1 => 0 := rfl

/-- Linearized DDE characteristic function (`\eqref{eq:char}`):
`F(λ, τ) = (λ - a)(λ - d) - K e^{-λ τ}`, where `a = y*(1 - 2x*) - ε`, `d = -(x* + ε)`,
and `K = x*(1 - x*)(1 - y*)`. -/
noncomputable def minimalCharFun (ε xStar yStar : ℝ) (lam τ : ℂ) : ℂ :=
  let a : ℂ := ((yStar * (1 - 2 * xStar) - ε : ℝ) : ℂ)
  let d : ℂ := ((-(xStar + ε) : ℝ) : ℂ)
  let kCoeff : ℂ := ((xStar * (1 - xStar) * (1 - yStar) : ℝ) : ℂ)
  (lam - a) * (lam - d) - kCoeff * Complex.exp (-lam * τ)

theorem minimalCharFun_def (ε xStar yStar : ℝ) (lam τ : ℂ) :
    minimalCharFun ε xStar yStar lam τ =
      (lam - ((yStar * (1 - 2 * xStar) - ε : ℝ) : ℂ)) *
        (lam - ((-(xStar + ε) : ℝ) : ℂ)) -
      ((xStar * (1 - xStar) * (1 - yStar) : ℝ) : ℂ) * Complex.exp (-lam * τ) := rfl

end

end Papers.arxiv_2603_02036
