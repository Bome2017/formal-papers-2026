module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Darche, Raphaël Assier, Sébastien
   Guenneau, Bruno Lombard, Marie Touboul, "Waves within a network of slowly time-modulated
   interfaces: time-dependent effective properties, reciprocity and high-order dispersion",
   arXiv:2603.27641 (v1), https://arxiv.org/abs/2603.27641. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Order.LeftRightLim

/-!
# Core Definitions for Time-Modulated Periodic Interface Networks

Defines the unit-cell interface partition, one-sided jump and interface-mean operators,
unit-cell averaging, piecewise-continuous and piecewise-$C^1$ regularity classes, partial
derivative operators, effective leading-order and second-order homogenized parameters, cell
problems $(\mathscr{P}_1)$–$(\mathscr{P}_8)$ and $(\mathscr{Q})$, second-order forcing
coefficients, and dimensional energy/power functionals for a 1D periodic network of slowly
time-modulated spring-mass interfaces.

## Main declarations

- `Papers.«arxiv-2603.27641».InterfacePartition`: strictly increasing partition
  $0 = y_0 < y_1 < \dots < y_N = 1$ of the periodic unit cell.
- `Papers.«arxiv-2603.27641».jump`, `ifaceMean`, `cellMean`: jump, interface mean, and
  unit-cell integral average operators.
- `Papers.«arxiv-2603.27641».PiecewiseCont`, `PiecewiseC1`: 1-periodic piecewise-continuous
  and piecewise-$C^1$ function predicates on an interface partition.
- `Papers.«arxiv-2603.27641».partialX`, `partialT`: partial derivatives in space and time.
- `Papers.«arxiv-2603.27641».effectiveAlpha0`, `effectiveBeta0`, `effectiveRho0`,
  `effectiveInvE0`, `effectiveE0`, `effectiveGammaM0`, `effectiveGammaC0`: effective
  material parameters.
- `Papers.«arxiv-2603.27641».SolvesCellBVP`, `SolvesCellP1` through `SolvesCellP8`,
  `SolvesCellQ`: periodic interface cell problems.
- `Papers.«arxiv-2603.27641».willisCoupling`, `secondOrderForcing`, `bulkEnergy`,
  `externalPower`: Willis coupling coefficient, second-order forcing operator, and
  dimensional mechanical energy and power functionals.

## Source correspondence

- `main-unformat.tex` (`arXiv:2603.27641v1`):
  - Section 2 (`\label{Sec:Setting}`), eqs. `\label{def_jump_mean_dim}`, `\label{def_gpm}`.
  - Section 3 (`\label{SecLeading}`), eqs. `\label{jump_mean_uj_2}`, `\label{jump_mean_uj_1}`,
    `\label{Average}`, `\label{pb_cell_P1}`, `\label{def_effective_alpha_beta_gamma}`,
    `\label{Beta0}`, `\label{E0R0}`.
  - Section 4 (`\label{Sec:HomogOrdre2}`), eqs. `\label{FU0}`, `\label{param_limit_case}`,
    `\label{param_limit_case-Dim}`, `\label{NRJ2}`, `\label{Power-NRJ2}`.
  - Appendices A, C, D (`\label{Sec:Homog_Dissip}`, `\label{AppCellU2}`, `\label{AppCellU3}`),
    eqs. `\label{pb_cell_P2vs}`, `\label{def_effective_alpha_beta_gammavs}`,
    `\label{CellPbP2}`–`\label{CellPbP8}`.

See `README.md#formalization-notes` for formalization notes.
-/

namespace Papers.arxiv_2603_27641

open scoped Topology
open MeasureTheory Set

public section

/-! ### Unit-cell interface partition -/

/-- A partition of the periodic unit cell $[0, 1]$ by $N$ interface locations
$0 = y_0 < y_1 < \dots < y_{N-1} < y_N = 1$. Interface $\ell \in \mathrm{Fin}\,N$ lies at
`nodes ℓ.castSucc`, and the $\ell$-th bulk subinterval is `(nodes ℓ.castSucc, nodes ℓ.succ)`. -/
@[ext]
structure InterfacePartition (N : ℕ) where
  /-- Strictly increasing endpoints $0 = y_0 < y_1 < \dots < y_N = 1$. -/
  nodes : Fin (N + 1) → ℝ
  /-- The first interface lies at $y_0 = 0$. -/
  nodes_zero : nodes 0 = 0
  /-- The periodic cell closes at $y_N = 1$. -/
  nodes_last : nodes (Fin.last N) = 1
  /-- Interface positions are strictly increasing across $[0, 1]$. -/
  strictMono : StrictMono nodes

/-- The position $y_\ell \in [0, 1)$ of the $\ell$-th interface inside the unit cell. -/
def InterfacePartition.pos {N : ℕ} (P : InterfacePartition N) (ℓ : Fin N) : ℝ :=
  P.nodes ℓ.castSucc

theorem InterfacePartition.pos_def {N : ℕ} (P : InterfacePartition N) (ℓ : Fin N) :
    P.pos ℓ = P.nodes ℓ.castSucc := by
  rfl

/-- The open $\ell$-th bulk subinterval $(y_\ell, y_{\ell+1})$ between adjacent interfaces. -/
def InterfacePartition.subinterval {N : ℕ} (P : InterfacePartition N) (ℓ : Fin N) : Set ℝ :=
  Set.Ioo (P.nodes ℓ.castSucc) (P.nodes ℓ.succ)

theorem InterfacePartition.subinterval_def {N : ℕ} (P : InterfacePartition N) (ℓ : Fin N) :
    P.subinterval ℓ = Set.Ioo (P.nodes ℓ.castSucc) (P.nodes ℓ.succ) := by
  rfl

@[simp]
theorem InterfacePartition.mem_subinterval_iff {N : ℕ} (P : InterfacePartition N) (ℓ : Fin N)
    (y : ℝ) :
    y ∈ P.subinterval ℓ ↔ P.nodes ℓ.castSucc < y ∧ y < P.nodes ℓ.succ := by
  rfl

theorem InterfacePartition.isOpen_subinterval {N : ℕ} (P : InterfacePartition N) (ℓ : Fin N) :
    IsOpen (P.subinterval ℓ) := by
  rw [InterfacePartition.subinterval_def]
  exact isOpen_Ioo

/-- Every interface partition of $[0, 1]$ has at least one interface ($0 < N$). -/
theorem InterfacePartition.pos_N {N : ℕ} (P : InterfacePartition N) : 0 < N := by
  by_contra h
  have h0 : N = 0 := Nat.eq_zero_of_not_pos h
  subst h0
  have : (0 : ℝ) = 1 := by
    rw [← P.nodes_zero, ← P.nodes_last]
    rfl
  norm_num at this

/-- Adjacent partition endpoints satisfy $y_\ell < y_{\ell+1}$. -/
theorem InterfacePartition.node_lt_succ {N : ℕ} (P : InterfacePartition N) (ℓ : Fin N) :
    P.nodes ℓ.castSucc < P.nodes ℓ.succ :=
  P.strictMono Fin.castSucc_lt_succ

/-- Every partition node lies in $[0, 1]$. -/
theorem InterfacePartition.nodes_mem_Icc {N : ℕ} (P : InterfacePartition N) (k : Fin (N + 1)) :
    P.nodes k ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← P.nodes_zero]
    exact P.strictMono.monotone (Fin.zero_le k)
  · rw [← P.nodes_last]
    exact P.strictMono.monotone (Fin.le_last k)

/-- The canonical single-interface partition of $[0, 1]$ with interface at $y_0 = 0$. -/
def InterfacePartition.single : InterfacePartition 1 where
  nodes := ![0, 1]
  nodes_zero := rfl
  nodes_last := rfl
  strictMono := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

@[simp]
theorem InterfacePartition.single_nodes_zero : InterfacePartition.single.nodes 0 = 0 := by
  rfl

@[simp]
theorem InterfacePartition.single_nodes_one : InterfacePartition.single.nodes 1 = 1 := by
  rfl

@[simp]
theorem InterfacePartition.single_pos_zero : InterfacePartition.single.pos 0 = 0 := by
  rfl

@[simp]
theorem InterfacePartition.single_subinterval_zero :
    InterfacePartition.single.subinterval 0 = Set.Ioo (0 : ℝ) 1 := by
  rfl

/-! ### Jump, interface mean, and unit-cell average operators -/

/-- Jump $\llbracket f \rrbracket_x = f(x^+) - f(x^-)$ across a point $x \in \mathbb{R}$. -/
noncomputable def jump (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  Function.rightLim f x - Function.leftLim f x

theorem jump_def (f : ℝ → ℝ) (x : ℝ) :
    jump f x = Function.rightLim f x - Function.leftLim f x := by
  rfl

/-- Interface arithmetic mean $\llangle f \rrangle_x = \frac{1}{2}(f(x^+) + f(x^-))$ across $x$. -/
noncomputable def ifaceMean (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Function.rightLim f x + Function.leftLim f x) / 2

theorem ifaceMean_def (f : ℝ → ℝ) (x : ℝ) :
    ifaceMean f x = (Function.rightLim f x + Function.leftLim f x) / 2 := by
  rfl

/-- Unit-cell integral average $\langle f \rangle = \int_0^1 f(y)\,dy$. -/
noncomputable def cellMean (f : ℝ → ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, f y

theorem cellMean_def (f : ℝ → ℝ) :
    cellMean f = ∫ y in (0 : ℝ)..1, f y := by
  rfl

/-! ### Periodic piecewise regularity classes -/

/-- A 1-periodic real function continuous on each open subinterval $(y_\ell, y_{\ell+1})$
with finite one-sided limits at every interface endpoint. -/
structure PiecewiseCont {N : ℕ} (P : InterfacePartition N) (f : ℝ → ℝ) : Prop where
  /-- The function is 1-periodic on $\mathbb{R}$. -/
  periodic : Function.Periodic f 1
  /-- The function is continuous on each open bulk subinterval. -/
  continuousOn : ∀ ℓ : Fin N, ContinuousOn f (P.subinterval ℓ)
  /-- Finite right-hand limit at the left endpoint of each subinterval. -/
  hasRightLim : ∀ ℓ : Fin N, ∃ r, Filter.Tendsto f (𝓝[>] (P.nodes ℓ.castSucc)) (𝓝 r)
  /-- Finite left-hand limit at the right endpoint of each subinterval. -/
  hasLeftLim : ∀ ℓ : Fin N, ∃ l, Filter.Tendsto f (𝓝[<] (P.nodes ℓ.succ)) (𝓝 l)

/-- A 1-periodic piecewise-$C^1$ function on an interface partition: piecewise continuous,
differentiable on each open bulk subinterval, with piecewise-continuous derivative. -/
structure PiecewiseC1 {N : ℕ} (P : InterfacePartition N) (f : ℝ → ℝ) : Prop where
  /-- Underlying piecewise continuity and 1-periodicity. -/
  toPiecewiseCont : PiecewiseCont P f
  /-- Differentiability on each open bulk subinterval. -/
  differentiableOn : ∀ ℓ : Fin N, DifferentiableOn ℝ f (P.subinterval ℓ)
  /-- Piecewise continuity of `deriv f` across the partition. -/
  deriv_piecewiseCont : PiecewiseCont P (deriv f)

/-! ### Partial derivative operators on 2-variable fields -/

/-- Partial derivative with respect to the first variable (`x` or `y`). -/
noncomputable def partialX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun ξ ↦ u ξ t) x

theorem partialX_def (u : ℝ → ℝ → ℝ) :
    partialX u = fun x t ↦ deriv (fun ξ ↦ u ξ t) x := by
  rfl

@[simp]
theorem partialX_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialX u x t = deriv (fun ξ ↦ u ξ t) x := by
  rfl

/-- Partial derivative with respect to the second variable (`t`). -/
noncomputable def partialT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  deriv (fun τ ↦ u x τ) t

theorem partialT_def (u : ℝ → ℝ → ℝ) :
    partialT u = fun x t ↦ deriv (fun τ ↦ u x τ) t := by
  rfl

@[simp]
theorem partialT_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialT u x t = deriv (fun τ ↦ u x τ) t := by
  rfl

/-- Second partial derivative with respect to the first variable. -/
noncomputable def partialXX (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialX (partialX u) x t

theorem partialXX_def (u : ℝ → ℝ → ℝ) :
    partialXX u = partialX (partialX u) := by
  rfl

@[simp]
theorem partialXX_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXX u x t = partialX (partialX u) x t := by
  rfl

/-- Second partial derivative with respect to the second variable. -/
noncomputable def partialTT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT (partialT u) x t

theorem partialTT_def (u : ℝ → ℝ → ℝ) :
    partialTT u = partialT (partialT u) := by
  rfl

@[simp]
theorem partialTT_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialTT u x t = partialT (partialT u) x t := by
  rfl

/-- Mixed partial derivative $\partial_t \partial_x u$. -/
noncomputable def partialXT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT (partialX u) x t

theorem partialXT_def (u : ℝ → ℝ → ℝ) :
    partialXT u = partialT (partialX u) := by
  rfl

@[simp]
theorem partialXT_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXT u x t = partialT (partialX u) x t := by
  rfl

/-- Mixed third partial derivative $\partial_t \partial_{xx}^2 u$. -/
noncomputable def partialXXT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT (partialXX u) x t

theorem partialXXT_def (u : ℝ → ℝ → ℝ) :
    partialXXT u = partialT (partialXX u) := by
  rfl

@[simp]
theorem partialXXT_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXXT u x t = partialT (partialXX u) x t := by
  rfl

/-- Mixed fourth partial derivative $\partial_{tt}^2 \partial_{xx}^2 u$. -/
noncomputable def partialXXTT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialTT (partialXX u) x t

theorem partialXXTT_def (u : ℝ → ℝ → ℝ) :
    partialXXTT u = partialTT (partialXX u) := by
  rfl

@[simp]
theorem partialXXTT_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialXXTT u x t = partialTT (partialXX u) x t := by
  rfl

/-- Third time derivative $\partial_{ttt}^3 u$. -/
noncomputable def partialTTT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialT (partialTT u) x t

theorem partialTTT_def (u : ℝ → ℝ → ℝ) :
    partialTTT u = partialT (partialTT u) := by
  rfl

@[simp]
theorem partialTTT_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialTTT u x t = partialT (partialTT u) x t := by
  rfl

/-- Fourth time derivative $\partial_{tttt}^4 u$. -/
noncomputable def partialTTTT (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  partialTT (partialTT u) x t

theorem partialTTTT_def (u : ℝ → ℝ → ℝ) :
    partialTTTT u = partialTT (partialTT u) := by
  rfl

@[simp]
theorem partialTTTT_apply (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    partialTTTT u x t = partialTT (partialTT u) x t := by
  rfl

/-! ### Leading-order effective parameters -/

/-- Non-dimensionalized effective mass density
$\alpha_0(t) = \langle \alpha \rangle + \sum_{\ell} m_\ell(t)$. -/
noncomputable def effectiveAlpha0 {N : ℕ} (α : ℝ → ℝ) (m : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean α + ∑ ℓ : Fin N, m ℓ t

theorem effectiveAlpha0_def {N : ℕ} (α : ℝ → ℝ) (m : Fin N → ℝ → ℝ) (t : ℝ) :
    effectiveAlpha0 α m t = cellMean α + ∑ ℓ : Fin N, m ℓ t := by
  rfl

/-- Non-dimensionalized effective rigidity
$\beta_0(t) = \left(\langle 1 / \beta \rangle + \sum_{\ell} c_\ell(t)\right)^{-1}$. -/
noncomputable def effectiveBeta0 {N : ℕ} (β : ℝ → ℝ) (c : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ t)⁻¹

theorem effectiveBeta0_def {N : ℕ} (β : ℝ → ℝ) (c : Fin N → ℝ → ℝ) (t : ℝ) :
    effectiveBeta0 β c t = (cellMean (fun y ↦ (β y)⁻¹) + ∑ ℓ : Fin N, c ℓ t)⁻¹ := by
  rfl

/-- Dimensional effective mass density
$\rho_0(T) = \langle \rho \rangle + \frac{1}{h} \sum_{\ell} M_\ell(T)$. -/
noncomputable def effectiveRho0 {N : ℕ} (h : ℝ) (ρ : ℝ → ℝ) (M : Fin N → ℝ → ℝ) (T : ℝ) : ℝ :=
  cellMean ρ + h⁻¹ * ∑ ℓ : Fin N, M ℓ T

theorem effectiveRho0_def {N : ℕ} (h : ℝ) (ρ : ℝ → ℝ) (M : Fin N → ℝ → ℝ) (T : ℝ) :
    effectiveRho0 h ρ M T = cellMean ρ + h⁻¹ * ∑ ℓ : Fin N, M ℓ T := by
  rfl

/-- Inverse dimensional effective Young's modulus
$1 / E_0(T) = \langle 1 / E \rangle + \frac{1}{h} \sum_{\ell} C_\ell(T)$. -/
noncomputable def effectiveInvE0 {N : ℕ} (h : ℝ) (E : ℝ → ℝ) (C : Fin N → ℝ → ℝ) (T : ℝ) : ℝ :=
  cellMean (fun y ↦ (E y)⁻¹) + h⁻¹ * ∑ ℓ : Fin N, C ℓ T

theorem effectiveInvE0_def {N : ℕ} (h : ℝ) (E : ℝ → ℝ) (C : Fin N → ℝ → ℝ) (T : ℝ) :
    effectiveInvE0 h E C T = cellMean (fun y ↦ (E y)⁻¹) + h⁻¹ * ∑ ℓ : Fin N, C ℓ T := by
  rfl

/-- Dimensional effective Young's modulus $E_0(T) = (\text{effectiveInvE0})^{-1}$. -/
noncomputable def effectiveE0 {N : ℕ} (h : ℝ) (E : ℝ → ℝ) (C : Fin N → ℝ → ℝ) (T : ℝ) : ℝ :=
  (effectiveInvE0 h E C T)⁻¹

theorem effectiveE0_def {N : ℕ} (h : ℝ) (E : ℝ → ℝ) (C : Fin N → ℝ → ℝ) (T : ℝ) :
    effectiveE0 h E C T = (effectiveInvE0 h E C T)⁻¹ := by
  rfl

/-- Non-dimensionalized effective mass dissipation parameter
$\gamma_{m,0}(t) = \sum_\ell q_{m,\ell}(t)$. -/
def effectiveGammaM0 {N : ℕ} (qM : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ ℓ : Fin N, qM ℓ t

theorem effectiveGammaM0_def {N : ℕ} (qM : Fin N → ℝ → ℝ) (t : ℝ) :
    effectiveGammaM0 qM t = ∑ ℓ : Fin N, qM ℓ t := by
  rfl

/-- Non-dimensionalized effective compliance dissipation parameter
$\gamma_{c,0}(t) = -\beta_0(t) \sum_\ell (c_\ell'(t) + q_{c,\ell}(t))$. -/
noncomputable def effectiveGammaC0 {N : ℕ} (β : ℝ → ℝ) (c qC : Fin N → ℝ → ℝ) (t : ℝ) : ℝ :=
  -effectiveBeta0 β c t * ∑ ℓ : Fin N, (deriv (c ℓ) t + qC ℓ t)

theorem effectiveGammaC0_def {N : ℕ} (β : ℝ → ℝ) (c qC : Fin N → ℝ → ℝ) (t : ℝ) :
    effectiveGammaC0 β c qC t =
      -effectiveBeta0 β c t * ∑ ℓ : Fin N, (deriv (c ℓ) t + qC ℓ t) := by
  rfl

/-- Dimensional effective velocity-relaxation coefficient
$\Gamma_{M,0}(T) = -\frac{1}{h} \sum_\ell (M_\ell'(T) + Q_{M,\ell}(T))$. -/
noncomputable def effectiveDimGammaM0 {N : ℕ} (h : ℝ) (M QM : Fin N → ℝ → ℝ) (T : ℝ) : ℝ :=
  -h⁻¹ * ∑ ℓ : Fin N, (deriv (M ℓ) T + QM ℓ T)

theorem effectiveDimGammaM0_def {N : ℕ} (h : ℝ) (M QM : Fin N → ℝ → ℝ) (T : ℝ) :
    effectiveDimGammaM0 h M QM T = -h⁻¹ * ∑ ℓ : Fin N, (deriv (M ℓ) T + QM ℓ T) := by
  rfl

/-- Dimensional effective stress-relaxation coefficient
$\Gamma_{C,0}(T) = -\frac{1}{h} \sum_\ell (C_\ell'(T) + Q_{C,\ell}(T))$. -/
noncomputable def effectiveDimGammaC0 {N : ℕ} (h : ℝ) (C QC : Fin N → ℝ → ℝ) (T : ℝ) : ℝ :=
  -h⁻¹ * ∑ ℓ : Fin N, (deriv (C ℓ) T + QC ℓ T)

theorem effectiveDimGammaC0_def {N : ℕ} (h : ℝ) (C QC : Fin N → ℝ → ℝ) (T : ℝ) :
    effectiveDimGammaC0 h C QC T = -h⁻¹ * ∑ ℓ : Fin N, (deriv (C ℓ) T + QC ℓ T) := by
  rfl

/-! ### Generic periodic elliptic interface cell problem and cell problems P1..P8, Q -/

/-- General 1D periodic elliptic interface cell problem on partition `P` with bulk stiffness `β`,
flux shift `s`, bulk source `g`, compliance `c`, displacement-jump forcing `jU`, and flux-jump
forcing `jS`:
- $\partial_y(\beta(s + \partial_y p)) + g = 0$ on each subinterval,
- $\llbracket p \rrbracket_\ell =
  j_{U,\ell} + c_\ell \llangle \beta(s + \partial_y p) \rrangle_\ell$,
- $\llbracket \beta(s + \partial_y p) \rrbracket_\ell = j_{S,\ell}$,
- $\langle p \rangle = 0$ and $p, \beta(s + \partial_y p)$ are piecewise $C^1$. -/
structure SolvesCellBVP {N : ℕ} (P : InterfacePartition N)
    (β s g : ℝ → ℝ) (c jU jS : Fin N → ℝ) (p : ℝ → ℝ) : Prop where
  /-- Piecewise-$C^1$ regularity of the corrector `p`. -/
  reg : PiecewiseC1 P p
  /-- Piecewise-$C^1$ regularity of the associated flux $\sigma = \beta (s + p')$. -/
  flux_reg : PiecewiseC1 P (fun y ↦ β y * (s y + deriv p y))
  /-- Bulk ODE $\partial_y(\beta(s + p')) + g = 0$ on each open subinterval. -/
  ode : ∀ ℓ : Fin N, ∀ y ∈ P.subinterval ℓ,
    deriv (fun z ↦ β z * (s z + deriv p z)) y + g y = 0
  /-- Displacement jump condition across each interface. -/
  jump_val : ∀ ℓ : Fin N,
    jump p (P.pos ℓ) =
      jU ℓ + c ℓ * ifaceMean (fun z ↦ β z * (s z + deriv p z)) (P.pos ℓ)
  /-- Flux jump condition across each interface. -/
  jump_flux : ∀ ℓ : Fin N,
    jump (fun z ↦ β z * (s z + deriv p z)) (P.pos ℓ) = jS ℓ
  /-- Zero unit-cell mean normalization $\langle p \rangle = 0$. -/
  mean_zero : cellMean p = 0

/-- Cell problem $(\mathscr{P}_1)$ at fixed time:
$\partial_y(\beta(\partial_y P_1 + 1)) = 0$,
$\llbracket P_1 \rrbracket_\ell = c_\ell \llangle \beta(\partial_y P_1 + 1) \rrangle_\ell$,
$\llbracket \beta(\partial_y P_1 + 1) \rrbracket_\ell = 0$, $\langle P_1 \rangle = 0$. -/
def SolvesCellP1 {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c : Fin N → ℝ) (p₁ : ℝ → ℝ) : Prop :=
  SolvesCellBVP P β (fun _ ↦ 1) (fun _ ↦ 0) c (fun _ ↦ 0) (fun _ ↦ 0) p₁

theorem solvesCellP1_iff {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c : Fin N → ℝ) (p₁ : ℝ → ℝ) :
    SolvesCellP1 P β c p₁ ↔
      SolvesCellBVP P β (fun _ ↦ 1) (fun _ ↦ 0) c (fun _ ↦ 0) (fun _ ↦ 0) p₁ := by
  rfl

/-- Cell problem $(\mathscr{P}_2)$ at fixed time:
$\partial_y(\beta(P_1 + \partial_y P_2)) = 0$,
$\llbracket P_2 \rrbracket_\ell = c_\ell \llangle \beta(P_1 + \partial_y P_2) \rrangle_\ell$,
$\llbracket \beta(P_1 + \partial_y P_2) \rrbracket_\ell = 0$, $\langle P_2 \rangle = 0$. -/
def SolvesCellP2 {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c : Fin N → ℝ) (p₁ p₂ : ℝ → ℝ) : Prop :=
  SolvesCellBVP P β p₁ (fun _ ↦ 0) c (fun _ ↦ 0) (fun _ ↦ 0) p₂

theorem solvesCellP2_iff {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c : Fin N → ℝ) (p₁ p₂ : ℝ → ℝ) :
    SolvesCellP2 P β c p₁ p₂ ↔
      SolvesCellBVP P β p₁ (fun _ ↦ 0) c (fun _ ↦ 0) (fun _ ↦ 0) p₂ := by
  rfl

/-- Cell problem $(\mathscr{P}_3)$ at fixed time:
$\partial_y(\beta \partial_y P_3) + \alpha_0 - \alpha = 0$,
$\llbracket P_3 \rrbracket_\ell = c_\ell \llangle \beta \partial_y P_3 \rrangle_\ell$,
$\llbracket \beta \partial_y P_3 \rrbracket_\ell = m_\ell$, $\langle P_3 \rangle = 0$. -/
def SolvesCellP3 {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (c m : Fin N → ℝ) (p₃ : ℝ → ℝ) : Prop :=
  SolvesCellBVP P β (fun _ ↦ 0) (fun y ↦ (cellMean α + ∑ ℓ, m ℓ) - α y)
    c (fun _ ↦ 0) m p₃

theorem solvesCellP3_iff {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (c m : Fin N → ℝ) (p₃ : ℝ → ℝ) :
    SolvesCellP3 P α β c m p₃ ↔
      SolvesCellBVP P β (fun _ ↦ 0) (fun y ↦ (cellMean α + ∑ ℓ, m ℓ) - α y)
        c (fun _ ↦ 0) m p₃ := by
  rfl

/-- Cell problem $(\mathscr{P}_4)$ at fixed time:
$\partial_y(\beta \partial_y P_4) + \alpha_0' = 0$,
$\llbracket P_4 \rrbracket_\ell = c_\ell \llangle \beta \partial_y P_4 \rrangle_\ell$,
$\llbracket \beta \partial_y P_4 \rrbracket_\ell = m_\ell'$, $\langle P_4 \rangle = 0$. -/
def SolvesCellP4 {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c m' : Fin N → ℝ) (p₄ : ℝ → ℝ) : Prop :=
  SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ ∑ ℓ, m' ℓ) c (fun _ ↦ 0) m' p₄

theorem solvesCellP4_iff {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c m' : Fin N → ℝ) (p₄ : ℝ → ℝ) :
    SolvesCellP4 P β c m' p₄ ↔
      SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ ∑ ℓ, m' ℓ) c (fun _ ↦ 0) m' p₄ := by
  rfl

/-- Cell problem $(\mathscr{P}_5)$ at fixed time:
$\partial_y(\beta(P_2 + \partial_y P_5)) = 0$,
$\llbracket P_5 \rrbracket_\ell = c_\ell \llangle \beta(P_2 + \partial_y P_5) \rrangle_\ell$,
$\llbracket \beta(P_2 + \partial_y P_5) \rrbracket_\ell = 0$, $\langle P_5 \rangle = 0$. -/
def SolvesCellP5 {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c : Fin N → ℝ) (p₂ p₅ : ℝ → ℝ) : Prop :=
  SolvesCellBVP P β p₂ (fun _ ↦ 0) c (fun _ ↦ 0) (fun _ ↦ 0) p₅

theorem solvesCellP5_iff {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c : Fin N → ℝ) (p₂ p₅ : ℝ → ℝ) :
    SolvesCellP5 P β c p₂ p₅ ↔
      SolvesCellBVP P β p₂ (fun _ ↦ 0) c (fun _ ↦ 0) (fun _ ↦ 0) p₅ := by
  rfl

/-- Cell problem $(\mathscr{P}_6)$ at fixed time:
$\partial_y(\beta(P_3 + \partial_y P_6)) + \beta \partial_y P_3 - \alpha P_1 = 0$,
$\llbracket P_6 \rrbracket_\ell = c_\ell \llangle \beta(P_3 + \partial_y P_6) \rrangle_\ell$,
$\llbracket \beta(P_3 + \partial_y P_6) \rrbracket_\ell = m_\ell \llangle P_1 \rrangle_\ell$,
$\langle P_6 \rangle = 0$. -/
def SolvesCellP6 {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (c m : Fin N → ℝ) (p₁ p₃ p₆ : ℝ → ℝ) : Prop :=
  SolvesCellBVP P β p₃ (fun y ↦ β y * deriv p₃ y - α y * p₁ y)
    c (fun _ ↦ 0) (fun ℓ ↦ m ℓ * ifaceMean p₁ (P.pos ℓ)) p₆

theorem solvesCellP6_iff {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (c m : Fin N → ℝ) (p₁ p₃ p₆ : ℝ → ℝ) :
    SolvesCellP6 P α β c m p₁ p₃ p₆ ↔
      SolvesCellBVP P β p₃ (fun y ↦ β y * deriv p₃ y - α y * p₁ y)
        c (fun _ ↦ 0) (fun ℓ ↦ m ℓ * ifaceMean p₁ (P.pos ℓ)) p₆ := by
  rfl

/-- Cell problem $(\mathscr{P}_7)$ at fixed time:
$\partial_y(\beta(P_4 + \partial_y P_7)) + \beta \partial_y P_4 - 2 \alpha \partial_t P_1 = 0$,
$\llbracket P_7 \rrbracket_\ell = c_\ell \llangle \beta(P_4 + \partial_y P_7) \rrangle_\ell$,
$\llbracket \beta(P_4 + \partial_y P_7) \rrbracket_\ell =
  m_\ell' \llangle P_1 \rrangle_\ell + 2 m_\ell \llangle \partial_t P_1 \rrangle_\ell$,
$\langle P_7 \rangle = 0$. -/
def SolvesCellP7 {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (c m m' : Fin N → ℝ) (p₁ dtP₁ p₄ p₇ : ℝ → ℝ) : Prop :=
  SolvesCellBVP P β p₄ (fun y ↦ β y * deriv p₄ y - 2 * α y * dtP₁ y)
    c (fun _ ↦ 0)
    (fun ℓ ↦ m' ℓ * ifaceMean p₁ (P.pos ℓ) + 2 * m ℓ * ifaceMean dtP₁ (P.pos ℓ)) p₇

theorem solvesCellP7_iff {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (c m m' : Fin N → ℝ) (p₁ dtP₁ p₄ p₇ : ℝ → ℝ) :
    SolvesCellP7 P α β c m m' p₁ dtP₁ p₄ p₇ ↔
      SolvesCellBVP P β p₄ (fun y ↦ β y * deriv p₄ y - 2 * α y * dtP₁ y)
        c (fun _ ↦ 0)
        (fun ℓ ↦ m' ℓ * ifaceMean p₁ (P.pos ℓ) + 2 * m ℓ * ifaceMean dtP₁ (P.pos ℓ))
        p₇ := by
  rfl

/-- Cell problem $(\mathscr{P}_8)$ at fixed time:
$\partial_y(\beta \partial_y P_8) - \alpha \partial_{tt}^2 P_1 = 0$,
$\llbracket P_8 \rrbracket_\ell = c_\ell \llangle \beta \partial_y P_8 \rrangle_\ell$,
$\llbracket \beta \partial_y P_8 \rrbracket_\ell =
  m_\ell' \llangle \partial_t P_1 \rrangle_\ell
  + m_\ell \llangle \partial_{tt}^2 P_1 \rrangle_\ell$,
$\langle P_8 \rangle = 0$. -/
def SolvesCellP8 {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (c m m' : Fin N → ℝ) (dtP₁ dttP₁ p₈ : ℝ → ℝ) : Prop :=
  SolvesCellBVP P β (fun _ ↦ 0) (fun y ↦ -(α y * dttP₁ y))
    c (fun _ ↦ 0)
    (fun ℓ ↦ m' ℓ * ifaceMean dtP₁ (P.pos ℓ) + m ℓ * ifaceMean dttP₁ (P.pos ℓ)) p₈

theorem solvesCellP8_iff {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (c m m' : Fin N → ℝ) (dtP₁ dttP₁ p₈ : ℝ → ℝ) :
    SolvesCellP8 P α β c m m' dtP₁ dttP₁ p₈ ↔
      SolvesCellBVP P β (fun _ ↦ 0) (fun y ↦ -(α y * dttP₁ y))
        c (fun _ ↦ 0)
        (fun ℓ ↦ m' ℓ * ifaceMean dtP₁ (P.pos ℓ) + m ℓ * ifaceMean dttP₁ (P.pos ℓ))
        p₈ := by
  rfl

/-- Dissipative cell problem $(\mathscr{Q})$ at fixed time:
$\partial_y(\beta \partial_y Q) = 0$,
$\llbracket \beta \partial_y Q \rrbracket_\ell = 0$,
$\llbracket Q \rrbracket_\ell =
  c_\ell' + q_{c,\ell} + c_\ell \llangle \beta \partial_y Q \rrangle_\ell$,
$\langle Q \rangle = 0$. -/
def SolvesCellQ {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c c' qC : Fin N → ℝ) (q : ℝ → ℝ) : Prop :=
  SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c (fun ℓ ↦ c' ℓ + qC ℓ) (fun _ ↦ 0) q

theorem solvesCellQ_iff {N : ℕ} (P : InterfacePartition N) (β : ℝ → ℝ)
    (c c' qC : Fin N → ℝ) (q : ℝ → ℝ) :
    SolvesCellQ P β c c' qC q ↔
      SolvesCellBVP P β (fun _ ↦ 0) (fun _ ↦ 0) c (fun ℓ ↦ c' ℓ + qC ℓ) (fun _ ↦ 0) q := by
  rfl

/-! ### First-order Willis coupling coefficient and second-order forcing operator -/

/-- The first-order Willis coupling coefficient
$W(t) = -\langle \alpha \partial_t P_1(\cdot, t) \rangle
  - \sum_\ell m_\ell(t) \llangle \partial_t P_1(\cdot, t) \rrangle_\ell$. -/
noncomputable def willisCoupling {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  -cellMean (fun y ↦ α y * partialT P₁ y t) -
    ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ)

theorem willisCoupling_def {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₁ : ℝ → ℝ → ℝ) (t : ℝ) :
    willisCoupling P α m P₁ t =
      -cellMean (fun y ↦ α y * partialT P₁ y t) -
        ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ partialT P₁ y t) (P.pos ℓ) := by
  rfl

/-- Second-order forcing operator $\mathcal{F}(u)$ with time-dependent coefficients
$\mathfrak{A}, \mathfrak{B}, \mathfrak{C}, \mathfrak{D}, \mathfrak{E}, \mathfrak{F}, \mathfrak{G}$
acting on the even-order spatial derivatives of $u(x, t)$. -/
noncomputable def secondOrderForcing (A B C D E F G : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  A t * partialXXTT u x t + B t * partialTTTT u x t + C t * partialXXT u x t +
    D t * partialTTT u x t + E t * partialXX u x t + F t * partialTT u x t +
    G t * partialT u x t

theorem secondOrderForcing_def (A B C D E F G : ℝ → ℝ) (u : ℝ → ℝ → ℝ) (x t : ℝ) :
    secondOrderForcing A B C D E F G u x t =
      A t * partialXXTT u x t + B t * partialTTTT u x t + C t * partialXXT u x t +
        D t * partialTTT u x t + E t * partialXX u x t + F t * partialTT u x t +
        G t * partialT u x t := by
  rfl

/-- Coefficient $\mathfrak{A}(t)$ of $\partial_{xxtt}^4 \overline{u}_0$ in $\mathcal{F}$. -/
noncomputable def coeffA {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₂ P₃ P₆ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean (fun y ↦ β y * (P₃ y t + partialX P₆ y t) - α y * P₂ y t) -
    ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ P₂ y t) (P.pos ℓ)

theorem coeffA_def {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₂ P₃ P₆ : ℝ → ℝ → ℝ) (t : ℝ) :
    coeffA P α β m P₂ P₃ P₆ t =
      cellMean (fun y ↦ β y * (P₃ y t + partialX P₆ y t) - α y * P₂ y t) -
        ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ P₂ y t) (P.pos ℓ) := by
  rfl

/-- Coefficient $\mathfrak{B}(t)$ of $\partial_{tttt}^4 \overline{u}_0$ in $\mathcal{F}$. -/
noncomputable def coeffB {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₃ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean (fun y ↦ -(α y * P₃ y t)) -
    ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ P₃ y t) (P.pos ℓ)

theorem coeffB_def {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₃ : ℝ → ℝ → ℝ) (t : ℝ) :
    coeffB P α m P₃ t =
      cellMean (fun y ↦ -(α y * P₃ y t)) -
        ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ P₃ y t) (P.pos ℓ) := by
  rfl

/-- Coefficient $\mathfrak{C}(t)$ of $\partial_{txx}^3 \overline{u}_0$ in $\mathcal{F}$. -/
noncomputable def coeffC {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₂ P₄ P₇ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean (fun y ↦ β y * (P₄ y t + partialX P₇ y t) - 2 * α y * partialT P₂ y t) -
    ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ P₂ y t) (P.pos ℓ) -
    ∑ ℓ : Fin N, m ℓ t * (2 * ifaceMean (fun y ↦ partialT P₂ y t) (P.pos ℓ))

theorem coeffC_def {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₂ P₄ P₇ : ℝ → ℝ → ℝ) (t : ℝ) :
    coeffC P α β m P₂ P₄ P₇ t =
      cellMean (fun y ↦ β y * (P₄ y t + partialX P₇ y t) - 2 * α y * partialT P₂ y t) -
        ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ P₂ y t) (P.pos ℓ) -
        ∑ ℓ : Fin N, m ℓ t * (2 * ifaceMean (fun y ↦ partialT P₂ y t) (P.pos ℓ)) := by
  rfl

/-- Coefficient $\mathfrak{D}(t)$ of $\partial_{ttt}^3 \overline{u}_0$ in $\mathcal{F}$. -/
noncomputable def coeffD {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₃ P₄ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean (fun y ↦ -(α y * P₄ y t) - 2 * α y * partialT P₃ y t) -
    ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ P₃ y t) (P.pos ℓ) -
    ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ 2 * partialT P₃ y t + P₄ y t) (P.pos ℓ)

theorem coeffD_def {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₃ P₄ : ℝ → ℝ → ℝ) (t : ℝ) :
    coeffD P α m P₃ P₄ t =
      cellMean (fun y ↦ -(α y * P₄ y t) - 2 * α y * partialT P₃ y t) -
        ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ P₃ y t) (P.pos ℓ) -
        ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ 2 * partialT P₃ y t + P₄ y t) (P.pos ℓ) := by
  rfl

/-- Coefficient $\mathfrak{E}(t)$ of $\partial_{xx}^2 \overline{u}_0$ in $\mathcal{F}$. -/
noncomputable def coeffE {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₂ P₈ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean (fun y ↦ -(α y * partialTT P₂ y t) + β y * partialX P₈ y t) -
    ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₂ y t) (P.pos ℓ) -
    ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ partialTT P₂ y t) (P.pos ℓ)

theorem coeffE_def {N : ℕ} (P : InterfacePartition N) (α β : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₂ P₈ : ℝ → ℝ → ℝ) (t : ℝ) :
    coeffE P α β m P₂ P₈ t =
      cellMean (fun y ↦ -(α y * partialTT P₂ y t) + β y * partialX P₈ y t) -
        ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₂ y t) (P.pos ℓ) -
        ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ partialTT P₂ y t) (P.pos ℓ) := by
  rfl

/-- Coefficient $\mathfrak{F}(t)$ of $\partial_{tt}^2 \overline{u}_0$ in $\mathcal{F}$. -/
noncomputable def coeffF {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₃ P₄ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean (fun y ↦ -(α y * partialTT P₃ y t) - 2 * α y * partialT P₄ y t) -
    ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₃ y t + P₄ y t) (P.pos ℓ) -
    ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ partialTT P₃ y t + 2 * partialT P₄ y t) (P.pos ℓ)

theorem coeffF_def {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₃ P₄ : ℝ → ℝ → ℝ) (t : ℝ) :
    coeffF P α m P₃ P₄ t =
      cellMean (fun y ↦ -(α y * partialTT P₃ y t) - 2 * α y * partialT P₄ y t) -
        ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₃ y t + P₄ y t) (P.pos ℓ) -
        ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ partialTT P₃ y t + 2 * partialT P₄ y t) (P.pos ℓ) :=
  by rfl

/-- Coefficient $\mathfrak{G}(t)$ of $\partial_t \overline{u}_0$ in $\mathcal{F}$. -/
noncomputable def coeffG {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₄ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean (fun y ↦ -(α y * partialTT P₄ y t)) -
    ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₄ y t) (P.pos ℓ) -
    ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ partialTT P₄ y t) (P.pos ℓ)

theorem coeffG_def {N : ℕ} (P : InterfacePartition N) (α : ℝ → ℝ)
    (m : Fin N → ℝ → ℝ) (P₄ : ℝ → ℝ → ℝ) (t : ℝ) :
    coeffG P α m P₄ t =
      cellMean (fun y ↦ -(α y * partialTT P₄ y t)) -
        ∑ ℓ : Fin N, deriv (m ℓ) t * ifaceMean (fun y ↦ partialT P₄ y t) (P.pos ℓ) -
        ∑ ℓ : Fin N, m ℓ t * ifaceMean (fun y ↦ partialTT P₄ y t) (P.pos ℓ) := by
  rfl

/-! ### Limit-case effective parameters and dimensional energy functionals -/

/-- Limit-case effective parameter $\mathfrak{b}_1(t) = \langle P_1 \partial_{tt}^2 P_1 \rangle$. -/
noncomputable def limitParamB1 (P₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean (fun y ↦ P₁ y t * partialTT P₁ y t)

theorem limitParamB1_def (P₁ : ℝ → ℝ → ℝ) (t : ℝ) :
    limitParamB1 P₁ t = cellMean (fun y ↦ P₁ y t * partialTT P₁ y t) := by
  rfl

/-- Limit-case effective parameter $\mathfrak{b}_2(t) = \langle P_1^2 \rangle$. -/
noncomputable def limitParamB2 (P₁ : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  cellMean (fun y ↦ (P₁ y t) ^ 2)

theorem limitParamB2_def (P₁ : ℝ → ℝ → ℝ) (t : ℝ) :
    limitParamB2 P₁ t = cellMean (fun y ↦ (P₁ y t) ^ 2) := by
  rfl

/-- Bulk mechanical energy $\mathcal{E}(T)$ of the dimensional second-order effective model:
$\mathcal{E}(T) = \frac{1}{2} \int_\mathbb{R} \rho (\partial_T U)^2\,dX
  + \frac{1}{2} \int_\mathbb{R} (E_0(T) + h^2 \rho \mathcal{B}_1(T)) (\partial_X U)^2\,dX
  + \frac{h^2}{2} \int_\mathbb{R} \rho \mathcal{B}_2(T) (\partial_{XT}^2 U)^2\,dX$. -/
noncomputable def bulkEnergy (ρ h : ℝ) (E₀ B₁ B₂ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (T : ℝ) : ℝ :=
  (1 / 2) * (∫ X, ρ * (partialT U X T) ^ 2) +
    (1 / 2) * (∫ X, (E₀ T + h ^ 2 * ρ * B₁ T) * (partialX U X T) ^ 2) +
    (h ^ 2 / 2) * (∫ X, ρ * B₂ T * (partialXT U X T) ^ 2)

theorem bulkEnergy_def (ρ h : ℝ) (E₀ B₁ B₂ : ℝ → ℝ) (U : ℝ → ℝ → ℝ) (T : ℝ) :
    bulkEnergy ρ h E₀ B₁ B₂ U T =
      (1 / 2) * (∫ X, ρ * (partialT U X T) ^ 2) +
        (1 / 2) * (∫ X, (E₀ T + h ^ 2 * ρ * B₁ T) * (partialX U X T) ^ 2) +
        (h ^ 2 / 2) * (∫ X, ρ * B₂ T * (partialXT U X T) ^ 2) := by
  rfl

/-- Power of external forces $\mathcal{P}(T) = \int_\mathbb{R} F(X, T) \partial_T U(X, T)\,dX$. -/
noncomputable def externalPower (F U : ℝ → ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ X, F X T * partialT U X T

theorem externalPower_def (F U : ℝ → ℝ → ℝ) (T : ℝ) :
    externalPower F U T = ∫ X, F X T * partialT U X T := by
  rfl

end

end Papers.arxiv_2603_27641
