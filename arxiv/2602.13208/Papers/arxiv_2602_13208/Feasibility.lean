module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.Defs
import PaperLib.Analysis.SpecialFunctions.MittagLefflerDecay
import PaperLib.Probability.Distributions.MittagLeffler
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Positivity and Invariant Regions for the Monkeypox Model

Formalizes the biologically feasible state-space regions, boundary quasi-positivity identities,
and forward positivity invariance for both classical Atangana–Baleanu–Caputo (ABC) differential
solutions and Atangana–Baleanu (AB) Volterra integral solutions under standard Lean axioms:

1. **Feasible regions**: defines the nonnegative human, rodent, and combined orthants
   `humanNonnegRegion`, `rodentNonnegRegion`, and `nonnegRegion`, the strictly positive interior
   orthant `positiveInteriorRegion`, and the population-bounded regions `humanBoundedRegion`,
   `rodentBoundedRegion`, and `feasibleBoundedRegion`.
2. **Boundary quasi-positivity**: proves exact boundary evaluations and nonnegativity (or strict
   positivity for susceptible compartments) of all eight components of `controlledDrift` on
   `nonnegRegion`.
3. **Forward positivity invariance (ABC)**: proves forward invariance of
   `positiveInteriorRegion` (and hence `nonnegRegion`) for `IsControlledABCSolution` and
   `IsControlledABCSolutionOnIoo` trajectories, together with `continuousOn_controlledDrift_comp`
   (Volterra invariance and Theorem 2 bounds live in `FeasibilityVolterra` and
   `FeasibilityBounds`).

## Main declarations

- `Papers.«arxiv-2602.13208».humanNonnegRegion`,
  `Papers.«arxiv-2602.13208».rodentNonnegRegion`,
  `Papers.«arxiv-2602.13208».nonnegRegion`,
  `Papers.«arxiv-2602.13208».positiveInteriorRegion`,
  `Papers.«arxiv-2602.13208».humanBoundedRegion`,
  `Papers.«arxiv-2602.13208».rodentBoundedRegion`,
  `Papers.«arxiv-2602.13208».feasibleBoundedRegion`:
  biologically feasible orthants and bounded invariant regions.
- `Papers.«arxiv-2602.13208».sh_controlledDrift_of_sh_eq_zero` ..
  `Papers.«arxiv-2602.13208».ir_controlledDrift_nonneg_of_ir_eq_zero`:
  exact boundary evaluations and quasi-positivity inequalities for all eight compartments.
- `Papers.«arxiv-2602.13208».positiveInteriorRegion_invariant_of_abcDeriv_eq_on_Ioc`,
  `Papers.«arxiv-2602.13208».positiveInteriorRegion_invariant_of_abcSolution`,
  `Papers.«arxiv-2602.13208».positiveInteriorRegion_invariant_of_abcSolutionOnIoo`:
  forward invariance of `positiveInteriorRegion` (and `nonnegRegion`) for ABC solutions.
- `Papers.«arxiv-2602.13208».nonnegRegion_of_abcSolution_of_mem_positiveInteriorRegion`,
  `Papers.«arxiv-2602.13208».continuousOn_controlledDrift_comp`:
  nonnegativity/population positivity and continuity of the composed controlled drift.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`:
  - Section 4.1 (`\label{sec:4}`, Theorem 1 `\label{Theorem1}`, `\label{eq13a}`, `\label{eq13b}`,
    lines 387–430): nonnegative orthant regions $\Omega_h$, $\Omega_r$, $\Omega$, boundary
    evaluations on lines 412–426, and positive invariance.
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology

/-! ### Part 1: Biologically Feasible Orthants and Bounded Regions -/

/-- Nonnegative human-compartment region
$\Omega_h = \{x \in \mathbb{R}^8 : S_h, E_h, I_h, Q_h, R_h \ge 0\}$. -/
def humanNonnegRegion : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x | 0 ≤ sh x ∧ 0 ≤ eh x ∧ 0 ≤ ih x ∧ 0 ≤ qh x ∧ 0 ≤ rh x}

/-- Unapplied definitional equality for `humanNonnegRegion`. -/
theorem humanNonnegRegion_def :
    humanNonnegRegion = {x | 0 ≤ sh x ∧ 0 ≤ eh x ∧ 0 ≤ ih x ∧ 0 ≤ qh x ∧ 0 ≤ rh x} := by rfl

/-- Membership characterization for `humanNonnegRegion`. -/
@[simp] theorem mem_humanNonnegRegion_iff {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ humanNonnegRegion ↔ 0 ≤ sh x ∧ 0 ≤ eh x ∧ 0 ≤ ih x ∧ 0 ≤ qh x ∧ 0 ≤ rh x := by rfl

/-- Nonnegativity of `totalHuman` on `humanNonnegRegion`. -/
theorem totalHuman_nonneg_of_mem_humanNonnegRegion {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ humanNonnegRegion) : 0 ≤ totalHuman x := by
  rw [mem_humanNonnegRegion_iff] at hx
  rcases hx with ⟨h0, h1, h2, h3, h4⟩
  rw [totalHuman_apply]
  linarith

/-- Nonnegative rodent-compartment region
$\Omega_r = \{x \in \mathbb{R}^8 : S_r, E_r, I_r \ge 0\}$. -/
def rodentNonnegRegion : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x | 0 ≤ sr x ∧ 0 ≤ er x ∧ 0 ≤ ir x}

/-- Unapplied definitional equality for `rodentNonnegRegion`. -/
theorem rodentNonnegRegion_def :
    rodentNonnegRegion = {x | 0 ≤ sr x ∧ 0 ≤ er x ∧ 0 ≤ ir x} := by rfl

/-- Membership characterization for `rodentNonnegRegion`. -/
@[simp] theorem mem_rodentNonnegRegion_iff {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ rodentNonnegRegion ↔ 0 ≤ sr x ∧ 0 ≤ er x ∧ 0 ≤ ir x := by rfl

/-- Nonnegativity of `totalRodent` on `rodentNonnegRegion`. -/
theorem totalRodent_nonneg_of_mem_rodentNonnegRegion {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ rodentNonnegRegion) : 0 ≤ totalRodent x := by
  rw [mem_rodentNonnegRegion_iff] at hx
  rcases hx with ⟨h5, h6, h7⟩
  rw [totalRodent_apply]
  linarith

/-- Nonnegative eight-compartment orthant $\Omega = \Omega_h \cap \Omega_r = \mathbb{R}_+^8$. -/
def nonnegRegion : Set (EuclideanSpace ℝ (Fin 8)) :=
  humanNonnegRegion ∩ rodentNonnegRegion

/-- Unapplied definitional equality for `nonnegRegion`. -/
theorem nonnegRegion_def : nonnegRegion = humanNonnegRegion ∩ rodentNonnegRegion := by rfl

/-- Membership characterization for `nonnegRegion`. -/
@[simp] theorem mem_nonnegRegion_iff {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ nonnegRegion ↔ x ∈ humanNonnegRegion ∧ x ∈ rodentNonnegRegion := by rfl

/-- Coordinatewise characterization of `nonnegRegion` across all eight indices `Fin 8`. -/
theorem mem_nonnegRegion_iff_forall {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ nonnegRegion ↔ ∀ i : Fin 8, 0 ≤ x i := by
  rw [mem_nonnegRegion_iff, mem_humanNonnegRegion_iff, mem_rodentNonnegRegion_iff,
    sh_apply, eh_apply, ih_apply, qh_apply, rh_apply, sr_apply, er_apply, ir_apply]
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4⟩, ⟨h5, h6, h7⟩⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨⟨h 0, h 1, h 2, h 3, h 4⟩, ⟨h 5, h 6, h 7⟩⟩

/-- Topological closedness of `nonnegRegion`. -/
theorem isClosed_nonnegRegion : IsClosed nonnegRegion := by
  have heq : nonnegRegion = ⋂ i : Fin 8, {x : EuclideanSpace ℝ (Fin 8) | 0 ≤ x i} := by
    ext x; rw [mem_nonnegRegion_iff_forall, mem_iInter]; rfl
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const (EuclideanSpace.proj i).continuous

/-- The benchmark initial state `section7InitialPoint` belongs to `nonnegRegion`. -/
theorem section7InitialPoint_mem_nonnegRegion : section7InitialPoint ∈ nonnegRegion := by
  rw [section7InitialPoint_def, mem_nonnegRegion_iff, mem_humanNonnegRegion_iff,
    mem_rodentNonnegRegion_iff]
  norm_num

/-- Strictly positive interior orthant
$\{x \in \mathbb{R}^8 : S_h, E_h, I_h, Q_h, R_h, S_r, E_r, I_r > 0\}$. -/
def positiveInteriorRegion : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x | 0 < sh x ∧ 0 < eh x ∧ 0 < ih x ∧ 0 < qh x ∧ 0 < rh x ∧ 0 < sr x ∧ 0 < er x ∧ 0 < ir x}

/-- Unapplied definitional equality for `positiveInteriorRegion`. -/
theorem positiveInteriorRegion_def :
    positiveInteriorRegion =
      {x | 0 < sh x ∧ 0 < eh x ∧ 0 < ih x ∧ 0 < qh x ∧ 0 < rh x ∧
        0 < sr x ∧ 0 < er x ∧ 0 < ir x} := by rfl

/-- Membership characterization for `positiveInteriorRegion`. -/
@[simp] theorem mem_positiveInteriorRegion_iff {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ positiveInteriorRegion ↔
      0 < sh x ∧ 0 < eh x ∧ 0 < ih x ∧ 0 < qh x ∧ 0 < rh x ∧
        0 < sr x ∧ 0 < er x ∧ 0 < ir x := by rfl

/-- Coordinatewise characterization of `positiveInteriorRegion` across `Fin 8`. -/
theorem mem_positiveInteriorRegion_iff_forall {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ positiveInteriorRegion ↔ ∀ i : Fin 8, 0 < x i := by
  rw [mem_positiveInteriorRegion_iff, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply,
    sr_apply, er_apply, ir_apply]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ i
    fin_cases i <;> assumption
  · intro h
    exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩

/-- Topological openness of `positiveInteriorRegion`. -/
theorem isOpen_positiveInteriorRegion : IsOpen positiveInteriorRegion := by
  have heq : positiveInteriorRegion = ⋂ i : Fin 8, {x : EuclideanSpace ℝ (Fin 8) | 0 < x i} := by
    ext x; rw [mem_positiveInteriorRegion_iff_forall, mem_iInter]; rfl
  rw [heq]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (EuclideanSpace.proj i).continuous

/-- Every point in `positiveInteriorRegion` belongs to `nonnegRegion`. -/
theorem positiveInteriorRegion_subset_nonnegRegion :
    positiveInteriorRegion ⊆ nonnegRegion := fun x hx ↦ by
  rw [mem_nonnegRegion_iff_forall]
  rw [mem_positiveInteriorRegion_iff_forall] at hx
  exact fun i ↦ (hx i).le

/-- Strict positivity of `totalHuman` on `positiveInteriorRegion`. -/
theorem totalHuman_pos_of_mem_positiveInteriorRegion {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ positiveInteriorRegion) : 0 < totalHuman x := by
  rw [mem_positiveInteriorRegion_iff] at hx
  rcases hx with ⟨h0, h1, h2, h3, h4, -, -, -⟩
  rw [totalHuman_apply]
  linarith

/-- Strict positivity of `totalRodent` on `positiveInteriorRegion`. -/
theorem totalRodent_pos_of_mem_positiveInteriorRegion {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ positiveInteriorRegion) : 0 < totalRodent x := by
  rw [mem_positiveInteriorRegion_iff] at hx
  rcases hx with ⟨-, -, -, -, -, h5, h6, h7⟩
  rw [totalRodent_apply]
  linarith

/-- Population-bounded nonnegative human region
$\{x \in \Omega_h : N_h(x) \le \theta_h^\alpha / \mu_h^\alpha\}$. -/
def humanBoundedRegion (p : MonkeypoxRates) (α : ℝ) : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x | x ∈ humanNonnegRegion ∧ totalHuman x ≤ p.θh ^ α / p.μh ^ α}

/-- Unapplied definitional equality for `humanBoundedRegion`. -/
theorem humanBoundedRegion_def (p : MonkeypoxRates) (α : ℝ) :
    humanBoundedRegion p α =
      {x | x ∈ humanNonnegRegion ∧ totalHuman x ≤ p.θh ^ α / p.μh ^ α} := by rfl

/-- Membership characterization for `humanBoundedRegion`. -/
@[simp] theorem mem_humanBoundedRegion_iff {p : MonkeypoxRates} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ humanBoundedRegion p α ↔
      x ∈ humanNonnegRegion ∧ totalHuman x ≤ p.θh ^ α / p.μh ^ α := by rfl

/-- Population-bounded nonnegative rodent region
$\{x \in \Omega_r : N_r(x) \le \theta_r^\alpha / \mu_r^\alpha\}$. -/
def rodentBoundedRegion (p : MonkeypoxRates) (α : ℝ) : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x | x ∈ rodentNonnegRegion ∧ totalRodent x ≤ p.θr ^ α / p.μr ^ α}

/-- Unapplied definitional equality for `rodentBoundedRegion`. -/
theorem rodentBoundedRegion_def (p : MonkeypoxRates) (α : ℝ) :
    rodentBoundedRegion p α =
      {x | x ∈ rodentNonnegRegion ∧ totalRodent x ≤ p.θr ^ α / p.μr ^ α} := by rfl

/-- Membership characterization for `rodentBoundedRegion`. -/
@[simp] theorem mem_rodentBoundedRegion_iff {p : MonkeypoxRates} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ rodentBoundedRegion p α ↔
      x ∈ rodentNonnegRegion ∧ totalRodent x ≤ p.θr ^ α / p.μr ^ α := by rfl

/-- Combined population-bounded feasible region
$\Omega = \Omega_h \cap \Omega_r$ with $N_h \le \theta_h^\alpha / \mu_h^\alpha$ and
$N_r \le \theta_r^\alpha / \mu_r^\alpha$. -/
def feasibleBoundedRegion (p : MonkeypoxRates) (α : ℝ) : Set (EuclideanSpace ℝ (Fin 8)) :=
  humanBoundedRegion p α ∩ rodentBoundedRegion p α

/-- Unapplied definitional equality for `feasibleBoundedRegion`. -/
theorem feasibleBoundedRegion_def (p : MonkeypoxRates) (α : ℝ) :
    feasibleBoundedRegion p α = humanBoundedRegion p α ∩ rodentBoundedRegion p α := by rfl

/-- Membership characterization for `feasibleBoundedRegion`. -/
@[simp] theorem mem_feasibleBoundedRegion_iff {p : MonkeypoxRates} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ feasibleBoundedRegion p α ↔
      x ∈ humanBoundedRegion p α ∧ x ∈ rodentBoundedRegion p α := by rfl

/-- Every state in `feasibleBoundedRegion p α` belongs to `nonnegRegion`. -/
theorem feasibleBoundedRegion_subset_nonnegRegion (p : MonkeypoxRates) (α : ℝ) :
    feasibleBoundedRegion p α ⊆ nonnegRegion :=
  fun _ ⟨hx_h, hx_r⟩ ↦ ⟨hx_h.1, hx_r.1⟩

/-- Individual compartment upper bounds on `feasibleBoundedRegion p α`: each human compartment is
at most $\theta_h^\alpha / \mu_h^\alpha$ and each rodent compartment is at most
$\theta_r^\alpha / \mu_r^\alpha$. -/
theorem compartment_le_of_mem_feasibleBoundedRegion {p : MonkeypoxRates} {α : ℝ}
    {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ feasibleBoundedRegion p α) :
    sh x ≤ p.θh ^ α / p.μh ^ α ∧ eh x ≤ p.θh ^ α / p.μh ^ α ∧
      ih x ≤ p.θh ^ α / p.μh ^ α ∧ qh x ≤ p.θh ^ α / p.μh ^ α ∧
      rh x ≤ p.θh ^ α / p.μh ^ α ∧ sr x ≤ p.θr ^ α / p.μr ^ α ∧
      er x ≤ p.θr ^ α / p.μr ^ α ∧ ir x ≤ p.θr ^ α / p.μr ^ α := by
  rcases hx with ⟨⟨⟨h0, h1, h2, h3, h4⟩, hNh⟩, ⟨⟨h5, h6, h7⟩, hNr⟩⟩
  rw [totalHuman_apply] at hNh
  rw [totalRodent_apply] at hNr
  exact ⟨by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith⟩

/-! ### Part 2: Boundary Quasi-Positivity Identities and Inequalities -/

/-- Boundary evaluation of the susceptible-human drift when $S_h(x) = 0$. -/
theorem sh_controlledDrift_of_sh_eq_zero (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hsh : sh x = 0) :
    sh (controlledDrift p α u x) = p.θh ^ α + p.φ ^ α * qh x := by
  rw [sh_controlledDrift, hsh]; ring

/-- Nonnegativity of the susceptible-human drift on the boundary $S_h(x) = 0$. -/
theorem sh_controlledDrift_nonneg_of_sh_eq_zero {p : MonkeypoxRates} (hp : p.IsNonneg) (α : ℝ)
    (u : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ nonnegRegion) (hsh : sh x = 0) :
    0 ≤ sh (controlledDrift p α u x) := by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  have hθh : 0 ≤ p.θh ^ α := Real.rpow_nonneg hp.1 α
  have hφ : 0 ≤ p.φ ^ α := Real.rpow_nonneg hp.2.2.2.2.2.2.2.2.1 α
  have hqh : 0 ≤ qh x := hx.1.2.2.2.1
  rw [sh_controlledDrift_of_sh_eq_zero p α u hsh]
  positivity

/-- Strict positivity of the susceptible-human drift on $S_h(x) = 0$ for positive rates. -/
theorem sh_controlledDrift_pos_of_sh_eq_zero {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    (u : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ nonnegRegion) (hsh : sh x = 0) :
    0 < sh (controlledDrift p α u x) := by
  have hθh : 0 < p.θh ^ α := hp.θh_rpow_pos α
  have hφ : 0 ≤ p.φ ^ α := (hp.φ_rpow_pos α).le
  have hqh : 0 ≤ qh x := hx.1.2.2.2.1
  rw [sh_controlledDrift_of_sh_eq_zero p α u hsh]
  positivity

/-- Boundary evaluation of the exposed-human drift when $E_h(x) = 0$. -/
theorem eh_controlledDrift_of_eh_eq_zero (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (heh : eh x = 0) :
    eh (controlledDrift p α u x) =
      (p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x := by
  rw [eh_controlledDrift, heh]; ring

/-- Nonnegativity of the exposed-human drift on the boundary $E_h(x) = 0$ when $N_h(x) > 0$. -/
theorem eh_controlledDrift_nonneg_of_eh_eq_zero {p : MonkeypoxRates} (hp : p.IsNonneg) (α : ℝ)
    (u : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ nonnegRegion)
    (hNh : 0 < totalHuman x) (heh : eh x = 0) :
    0 ≤ eh (controlledDrift p α u x) := by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  have hβ1 : 0 ≤ p.β1 ^ α := Real.rpow_nonneg hp.2.2.1 α
  have hβ2 : 0 ≤ p.β2 ^ α := Real.rpow_nonneg hp.2.2.2.1 α
  have hsh : 0 ≤ sh x := hx.1.1
  have hih : 0 ≤ ih x := hx.1.2.2.1
  have hir : 0 ≤ ir x := hx.2.2.2
  rw [eh_controlledDrift_of_eh_eq_zero p α u heh]
  exact div_nonneg (by positivity) hNh.le

/-- Boundary evaluation of the infected-human drift when $I_h(x) = 0$. -/
theorem ih_controlledDrift_of_ih_eq_zero (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hih : ih x = 0) :
    ih (controlledDrift p α u x) = p.α1 ^ α * eh x := by
  rw [ih_controlledDrift, hih]; ring

/-- Nonnegativity of the infected-human drift on the boundary $I_h(x) = 0$. -/
theorem ih_controlledDrift_nonneg_of_ih_eq_zero {p : MonkeypoxRates} (hp : p.IsNonneg) (α : ℝ)
    (u : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ nonnegRegion) (hih : ih x = 0) :
    0 ≤ ih (controlledDrift p α u x) := by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  have hα1 : 0 ≤ p.α1 ^ α := Real.rpow_nonneg hp.2.2.2.2.2.1 α
  have heh : 0 ≤ eh x := hx.1.2.1
  rw [ih_controlledDrift_of_ih_eq_zero p α u hih]
  positivity

/-- Boundary evaluation of the isolated-human drift when $Q_h(x) = 0$. -/
theorem qh_controlledDrift_of_qh_eq_zero (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hqh : qh x = 0) :
    qh (controlledDrift p α u x) = p.α2 ^ α * eh x + u 2 * ih x := by
  rw [qh_controlledDrift, hqh]; ring

/-- Nonnegativity of the isolated-human drift on the boundary $Q_h(x) = 0$. -/
theorem qh_controlledDrift_nonneg_of_qh_eq_zero {p : MonkeypoxRates} (hp : p.IsNonneg) (α : ℝ)
    {u : Fin 3 → ℝ} (hu : ∀ k, 0 ≤ u k) {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ nonnegRegion) (hqh : qh x = 0) :
    0 ≤ qh (controlledDrift p α u x) := by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  have hα2 : 0 ≤ p.α2 ^ α := Real.rpow_nonneg hp.2.2.2.2.2.2.1 α
  have heh : 0 ≤ eh x := hx.1.2.1
  have hih : 0 ≤ ih x := hx.1.2.2.1
  have hu2 : 0 ≤ u 2 := hu 2
  rw [qh_controlledDrift_of_qh_eq_zero p α u hqh]
  positivity

/-- Boundary evaluation of the recovered-human drift when $R_h(x) = 0$. -/
theorem rh_controlledDrift_of_rh_eq_zero (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hrh : rh x = 0) :
    rh (controlledDrift p α u x) =
      p.γ ^ α * ih x + p.τ ^ α * qh x + u 0 * sh x + u 1 * ih x := by
  rw [rh_controlledDrift, hrh]; ring

/-- Nonnegativity of the recovered-human drift on the boundary $R_h(x) = 0$. -/
theorem rh_controlledDrift_nonneg_of_rh_eq_zero {p : MonkeypoxRates} (hp : p.IsNonneg) (α : ℝ)
    {u : Fin 3 → ℝ} (hu : ∀ k, 0 ≤ u k) {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ nonnegRegion) (hrh : rh x = 0) :
    0 ≤ rh (controlledDrift p α u x) := by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  have hτ : 0 ≤ p.τ ^ α := Real.rpow_nonneg hp.2.2.2.2.2.2.2.2.2.1 α
  have hγ : 0 ≤ p.γ ^ α := Real.rpow_nonneg hp.2.2.2.2.2.2.2.2.2.2.1 α
  have hsh : 0 ≤ sh x := hx.1.1
  have hih : 0 ≤ ih x := hx.1.2.2.1
  have hqh : 0 ≤ qh x := hx.1.2.2.2.1
  have hu0 : 0 ≤ u 0 := hu 0
  have hu1 : 0 ≤ u 1 := hu 1
  rw [rh_controlledDrift_of_rh_eq_zero p α u hrh]
  positivity

/-- Boundary evaluation of the susceptible-rodent drift when $S_r(x) = 0$. -/
theorem sr_controlledDrift_of_sr_eq_zero (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hsr : sr x = 0) :
    sr (controlledDrift p α u x) = p.θr ^ α := by
  rw [sr_controlledDrift, hsr]; ring

/-- Nonnegativity of the susceptible-rodent drift on the boundary $S_r(x) = 0$. -/
theorem sr_controlledDrift_nonneg_of_sr_eq_zero {p : MonkeypoxRates} (hp : p.IsNonneg) (α : ℝ)
    (u : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 8)} (hsr : sr x = 0) :
    0 ≤ sr (controlledDrift p α u x) := by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  rw [sr_controlledDrift_of_sr_eq_zero p α u hsr]
  exact Real.rpow_nonneg hp.2.1 α

/-- Strict positivity of the susceptible-rodent drift on $S_r(x) = 0$ for positive rates. -/
theorem sr_controlledDrift_pos_of_sr_eq_zero {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    (u : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 8)} (hsr : sr x = 0) :
    0 < sr (controlledDrift p α u x) := by
  rw [sr_controlledDrift_of_sr_eq_zero p α u hsr]
  exact hp.θr_rpow_pos α

/-- Boundary evaluation of the exposed-rodent drift when $E_r(x) = 0$. -/
theorem er_controlledDrift_of_er_eq_zero (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (her : er x = 0) :
    er (controlledDrift p α u x) = p.β3 ^ α * sr x * ir x / totalRodent x := by
  rw [er_controlledDrift, her]; ring

/-- Nonnegativity of the exposed-rodent drift on the boundary $E_r(x) = 0$ when $N_r(x) > 0$. -/
theorem er_controlledDrift_nonneg_of_er_eq_zero {p : MonkeypoxRates} (hp : p.IsNonneg) (α : ℝ)
    (u : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ nonnegRegion)
    (hNr : 0 < totalRodent x) (her : er x = 0) :
    0 ≤ er (controlledDrift p α u x) := by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  have hβ3 : 0 ≤ p.β3 ^ α := Real.rpow_nonneg hp.2.2.2.2.1 α
  have hsr : 0 ≤ sr x := hx.2.1
  have hir : 0 ≤ ir x := hx.2.2.2
  rw [er_controlledDrift_of_er_eq_zero p α u her]
  exact div_nonneg (by positivity) hNr.le

/-- Boundary evaluation of the infected-rodent drift when $I_r(x) = 0$. -/
theorem ir_controlledDrift_of_ir_eq_zero (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    {x : EuclideanSpace ℝ (Fin 8)} (hir : ir x = 0) :
    ir (controlledDrift p α u x) = p.α3 ^ α * er x := by
  rw [ir_controlledDrift, hir]; ring

/-- Nonnegativity of the infected-rodent drift on the boundary $I_r(x) = 0$. -/
theorem ir_controlledDrift_nonneg_of_ir_eq_zero {p : MonkeypoxRates} (hp : p.IsNonneg) (α : ℝ)
    (u : Fin 3 → ℝ) {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ nonnegRegion) (hir : ir x = 0) :
    0 ≤ ir (controlledDrift p α u x) := by
  rw [MonkeypoxRates.isNonneg_iff] at hp
  have hα3 : 0 ≤ p.α3 ^ α := Real.rpow_nonneg hp.2.2.2.2.2.2.2.1 α
  have her : 0 ≤ er x := hx.2.2.1
  rw [ir_controlledDrift_of_ir_eq_zero p α u hir]
  positivity

/-! ### Part 3: Forward Positivity Invariance for ABC Solutions -/

/-- Global $C^1$ scalar extension of `L ∘ x` outside $[0, T]$ by clamping `deriv x`, avoiding any
assumption that `x` is two-sided differentiable at the endpoints $0$ and $T$. -/
private lemma exists_c1_extension_of_clm (L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hT : 0 ≤ T)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc 0 T)) :
    ∃ g : ℝ → ℝ, (∀ t ∈ Icc 0 T, g t = L (x t)) ∧ Differentiable ℝ g ∧
      Continuous (deriv g) ∧
      ∀ α B : ℝ, ∀ t ∈ Icc 0 T,
        MeasureTheory.abcDeriv α B 0 g t =
          MeasureTheory.abcDeriv α B 0 (fun s ↦ L (x s)) t := by
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min T u)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ u, clamp u ∈ Icc 0 T := fun u ↦ by
    dsimp only [clamp]
    exact ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_id : ∀ u ∈ Icc 0 T, clamp u = u := fun u hu ↦ by
    dsimp only [clamp]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  let d : ℝ → ℝ := fun u ↦ L (deriv x (clamp u))
  have hd_cont : Continuous d :=
    L.continuous.comp (hx_deriv.comp_continuous hclamp_cont hclamp_mem)
  let g : ℝ → ℝ := fun t ↦ L (x 0) + ∫ u in (0 : ℝ)..t, d u
  have hg_hasDeriv : ∀ t : ℝ, HasDerivAt g (d t) t := fun t ↦ by
    simpa only [zero_add] using
      (hd_cont.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (L (x 0))
  have hg_diff : Differentiable ℝ g := fun t ↦ (hg_hasDeriv t).differentiableAt
  have hg_deriv : Continuous (deriv g) := by
    have heq : deriv g = d := funext fun t ↦ (hg_hasDeriv t).deriv
    rwa [heq]
  have hg_eq : ∀ t ∈ Icc 0 T, g t = L (x t) := fun t ht ↦ by
    dsimp only [g]
    have hint_eq : (∫ u in (0 : ℝ)..t, d u) = ∫ u in (0 : ℝ)..t, L (deriv x u) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le ht.1] at hu
        dsimp only [d]
        rw [hclamp_id u ⟨hu.1, hu.2.trans ht.2⟩]
    rw [hint_eq]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (L.continuous.comp_continuousOn (hx_cont.mono (Icc_subset_Icc_right ht.2)))
      (fun s hs ↦ L.hasFDerivAt.comp_hasDerivAt s
        (hx_diff s ⟨hs.1, hs.2.trans_le ht.2⟩).hasDerivAt)
      ((L.continuous.comp_continuousOn
        (hx_deriv.mono (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1)
    simp only [Function.comp_apply] at hftc
    linarith
  refine ⟨g, hg_eq, hg_diff, hg_deriv, fun α B t ht ↦ ?_⟩
  exact MeasureTheory.abcDeriv_congr fun s hs ↦ hg_eq s ⟨hs.1.le, hs.2.le.trans ht.2⟩

/-- Strict negativity of a projected ABC derivative at the first positive time $t_0 \in (0, T]$
where a nonnegative projection with strictly positive initial value hits zero. -/
private lemma abcDeriv_proj_neg_of_eq_zero (L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ)
    {α B T t₀ : ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (ht₀ : t₀ ∈ Ioc 0 T)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc 0 T))
    (hx0_pos : 0 < L (x 0))
    (hx_nn : ∀ s ∈ Ioo 0 t₀, 0 ≤ L (x s))
    (hxt₀ : L (x t₀) = 0) :
    L (MeasureTheory.abcDeriv α B 0 x t₀) < 0 := by
  have hT : 0 ≤ T := ht₀.1.le.trans ht₀.2
  obtain ⟨g, hg_eq, hg_diff, hg_deriv, hg_abc⟩ :=
    exists_c1_extension_of_clm L hT hx_cont hx_diff hx_deriv
  have hcomm := clm_comp_abcDeriv (B := B) L hα0
    (fun s hs ↦ hx_diff s ⟨hs.1, hs.2.trans_le ht₀.2⟩)
    (hx_deriv.mono (Icc_subset_Icc_right ht₀.2))
  rw [← hcomm, ← hg_abc α B t₀ ⟨ht₀.1.le, ht₀.2⟩]
  have hbar := MeasureTheory.abcDeriv_nonpos_of_nonneg_of_eq_zero hα0 hα1 hB.le ht₀.1
    hg_diff.continuous.continuousOn (fun s _ ↦ hg_diff s) hg_deriv.continuousOn
    (fun θ hθ ↦ by rw [hg_eq θ ⟨hθ.1.le, hθ.2.le.trans ht₀.2⟩]; exact hx_nn θ hθ)
    (by rw [hg_eq t₀ ⟨ht₀.1.le, ht₀.2⟩]; exact hxt₀)
  rw [hg_eq 0 ⟨le_rfl, hT⟩] at hbar
  have hml_pos : 0 < Real.mittagLefflerOne α (-α / (1 - α) * (t₀ - 0) ^ α) := by
    rw [Real.mittagLefflerOne_def, show -α / (1 - α) * (t₀ - 0) ^ α =
        -((α / (1 - α)) * t₀ ^ α) by rw [sub_zero]; ring]
    exact Real.mittagLeffler_neg_pos hα0 hα1.le (by linarith)
      (mul_nonneg (div_nonneg hα0.le (sub_pos.mpr hα1).le) (Real.rpow_nonneg ht₀.1.le α))
  have hrhs_neg :
      -(B / (1 - α)) * Real.mittagLefflerOne α (-α / (1 - α) * (t₀ - 0) ^ α) * L (x 0) < 0 := by
    have hB1 : 0 < B / (1 - α) := div_pos hB (sub_pos.mpr hα1)
    nlinarith [mul_pos (mul_pos hB1 hml_pos) hx0_pos]
  exact hbar.trans_lt hrhs_neg

/-- Forward invariance of `positiveInteriorRegion` for any $C^1$ trajectory on $[0, T]$ satisfying
the controlled ABC fractional monkeypox system on $(0, T]$. -/
theorem positiveInteriorRegion_invariant_of_abcDeriv_eq_on_Ioc {p : MonkeypoxRates}
    {α B T : ℝ} {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hx₀ : x₀ ∈ positiveInteriorRegion)
    (hx0_eq : x 0 = x₀) (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_diff : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ x t)
    (hx_deriv : ContinuousOn (deriv x) (Icc 0 T))
    (heq : ∀ t ∈ Ioc 0 T, MeasureTheory.abcDeriv α B 0 x t = controlledDrift p α (u t) (x t)) :
    ∀ t ∈ Icc 0 T, x t ∈ positiveInteriorRegion := by
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨t₁, ht₁, hxt₁⟩
  let S : Set ℝ := Icc 0 T ∩ x ⁻¹' positiveInteriorRegionᶜ
  have hS_ne : S.Nonempty := ⟨t₁, ht₁, hxt₁⟩
  have hS_closed : IsClosed S :=
    hx_cont.preimage_isClosed_of_isClosed isClosed_Icc isOpen_positiveInteriorRegion.isClosed_compl
  have hS_compact : IsCompact S := isCompact_Icc.of_isClosed_subset hS_closed inter_subset_left
  let t₀ : ℝ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_compact.sInf_mem hS_ne
  have ht₀_Icc : t₀ ∈ Icc 0 T := ht₀_mem.1
  have hxt₀_not : x t₀ ∉ positiveInteriorRegion := ht₀_mem.2
  have ht₀_ne_zero : t₀ ≠ 0 := by
    intro h0; rw [h0, hx0_eq] at hxt₀_not; exact hxt₀_not hx₀
  have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_Icc.1 ht₀_ne_zero.symm
  have ht₀_Ioc : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, ht₀_Icc.2⟩
  have hbefore : ∀ s ∈ Ioo 0 t₀, x s ∈ positiveInteriorRegion := fun s hs ↦ by
    by_contra hs_not
    exact hs.2.not_ge (csInf_le hS_compact.bddBelow ⟨⟨hs.1.le, hs.2.le.trans ht₀_Icc.2⟩, hs_not⟩)
  have hxt₀_nn : x t₀ ∈ nonnegRegion := by
    rw [mem_nonnegRegion_iff_forall]
    intro i
    have hcl : t₀ ∈ closure (Ioo 0 t₀) := by
      rw [closure_Ioo ht₀_pos.ne]; exact ⟨ht₀_pos.le, le_rfl⟩
    have hne : (𝓝[Ioo 0 t₀] t₀).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hcont_i : Tendsto (fun s ↦ x s i) (𝓝[Ioo 0 t₀] t₀) (𝓝 (x t₀ i)) :=
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont t₀ ht₀_Icc).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht₀_Icc.2))
    exact isClosed_Ici.mem_of_tendsto hcont_i (eventually_nhdsWithin_iff.mpr
      (Filter.Eventually.of_forall fun s hs ↦
        (mem_positiveInteriorRegion_iff_forall.mp (hbefore s hs) i).le))
  rw [mem_admissibleControls_iff] at hu
  have hu_nn : ∀ k : Fin 3, 0 ≤ u t₀ k := fun k ↦ (hu t₀ ht₀_Icc k).1
  have hx0_pos : x 0 ∈ positiveInteriorRegion := hx0_eq ▸ hx₀
  have hsh_ne : sh (x t₀) ≠ 0 := fun hzero ↦ by
    have hneg := abcDeriv_proj_neg_of_eq_zero shCLM hα0 hα1 hB ht₀_Ioc hx_cont hx_diff hx_deriv
      (by simpa only [shCLM_apply] using hx0_pos.1)
      (fun s hs ↦ by simpa only [shCLM_apply] using (hbefore s hs).1.le)
      (by simpa only [shCLM_apply] using hzero)
    rw [shCLM_apply, heq t₀ ht₀_Ioc] at hneg
    linarith [sh_controlledDrift_pos_of_sh_eq_zero hp α (u t₀) hxt₀_nn hzero]
  have hsh_pos : 0 < sh (x t₀) := lt_of_le_of_ne hxt₀_nn.1.1 hsh_ne.symm
  have hNh_pos : 0 < totalHuman (x t₀) := by
    rcases hxt₀_nn.1 with ⟨-, h1, h2, h3, h4⟩; rw [totalHuman_apply]; linarith
  have hsr_ne : sr (x t₀) ≠ 0 := fun hzero ↦ by
    have hneg := abcDeriv_proj_neg_of_eq_zero srCLM hα0 hα1 hB ht₀_Ioc hx_cont hx_diff hx_deriv
      (by simpa only [srCLM_apply] using hx0_pos.2.2.2.2.2.1)
      (fun s hs ↦ by simpa only [srCLM_apply] using (hbefore s hs).2.2.2.2.2.1.le)
      (by simpa only [srCLM_apply] using hzero)
    rw [srCLM_apply, heq t₀ ht₀_Ioc] at hneg
    linarith [sr_controlledDrift_pos_of_sr_eq_zero hp α (u t₀) hzero]
  have hsr_pos : 0 < sr (x t₀) := lt_of_le_of_ne hxt₀_nn.2.1 hsr_ne.symm
  have hNr_pos : 0 < totalRodent (x t₀) := by
    rcases hxt₀_nn.2 with ⟨-, h6, h7⟩; rw [totalRodent_apply]; linarith
  have heh_pos : 0 < eh (x t₀) := lt_of_le_of_ne hxt₀_nn.1.2.1 (Ne.symm fun hzero ↦ by
    have hneg := abcDeriv_proj_neg_of_eq_zero ehCLM hα0 hα1 hB ht₀_Ioc hx_cont hx_diff hx_deriv
      (by simpa only [ehCLM_apply] using hx0_pos.2.1)
      (fun s hs ↦ by simpa only [ehCLM_apply] using (hbefore s hs).2.1.le)
      (by simpa only [ehCLM_apply] using hzero)
    rw [ehCLM_apply, heq t₀ ht₀_Ioc] at hneg
    linarith [eh_controlledDrift_nonneg_of_eh_eq_zero hp.isNonneg α (u t₀) hxt₀_nn hNh_pos hzero])
  have hih_pos : 0 < ih (x t₀) := lt_of_le_of_ne hxt₀_nn.1.2.2.1 (Ne.symm fun hzero ↦ by
    have hneg := abcDeriv_proj_neg_of_eq_zero ihCLM hα0 hα1 hB ht₀_Ioc hx_cont hx_diff hx_deriv
      (by simpa only [ihCLM_apply] using hx0_pos.2.2.1)
      (fun s hs ↦ by simpa only [ihCLM_apply] using (hbefore s hs).2.2.1.le)
      (by simpa only [ihCLM_apply] using hzero)
    rw [ihCLM_apply, heq t₀ ht₀_Ioc] at hneg
    linarith [ih_controlledDrift_nonneg_of_ih_eq_zero hp.isNonneg α (u t₀) hxt₀_nn hzero])
  have hqh_pos : 0 < qh (x t₀) := lt_of_le_of_ne hxt₀_nn.1.2.2.2.1 (Ne.symm fun hzero ↦ by
    have hneg := abcDeriv_proj_neg_of_eq_zero qhCLM hα0 hα1 hB ht₀_Ioc hx_cont hx_diff hx_deriv
      (by simpa only [qhCLM_apply] using hx0_pos.2.2.2.1)
      (fun s hs ↦ by simpa only [qhCLM_apply] using (hbefore s hs).2.2.2.1.le)
      (by simpa only [qhCLM_apply] using hzero)
    rw [qhCLM_apply, heq t₀ ht₀_Ioc] at hneg
    linarith [qh_controlledDrift_nonneg_of_qh_eq_zero hp.isNonneg α hu_nn hxt₀_nn hzero])
  have hrh_pos : 0 < rh (x t₀) := lt_of_le_of_ne hxt₀_nn.1.2.2.2.2 (Ne.symm fun hzero ↦ by
    have hneg := abcDeriv_proj_neg_of_eq_zero rhCLM hα0 hα1 hB ht₀_Ioc hx_cont hx_diff hx_deriv
      (by simpa only [rhCLM_apply] using hx0_pos.2.2.2.2.1)
      (fun s hs ↦ by simpa only [rhCLM_apply] using (hbefore s hs).2.2.2.2.1.le)
      (by simpa only [rhCLM_apply] using hzero)
    rw [rhCLM_apply, heq t₀ ht₀_Ioc] at hneg
    linarith [rh_controlledDrift_nonneg_of_rh_eq_zero hp.isNonneg α hu_nn hxt₀_nn hzero])
  have her_pos : 0 < er (x t₀) := lt_of_le_of_ne hxt₀_nn.2.2.1 (Ne.symm fun hzero ↦ by
    have hneg := abcDeriv_proj_neg_of_eq_zero erCLM hα0 hα1 hB ht₀_Ioc hx_cont hx_diff hx_deriv
      (by simpa only [erCLM_apply] using hx0_pos.2.2.2.2.2.2.1)
      (fun s hs ↦ by simpa only [erCLM_apply] using (hbefore s hs).2.2.2.2.2.2.1.le)
      (by simpa only [erCLM_apply] using hzero)
    rw [erCLM_apply, heq t₀ ht₀_Ioc] at hneg
    linarith [er_controlledDrift_nonneg_of_er_eq_zero hp.isNonneg α (u t₀) hxt₀_nn hNr_pos hzero])
  have hir_pos : 0 < ir (x t₀) := lt_of_le_of_ne hxt₀_nn.2.2.2 (Ne.symm fun hzero ↦ by
    have hneg := abcDeriv_proj_neg_of_eq_zero irCLM hα0 hα1 hB ht₀_Ioc hx_cont hx_diff hx_deriv
      (by simpa only [irCLM_apply] using hx0_pos.2.2.2.2.2.2.2)
      (fun s hs ↦ by simpa only [irCLM_apply] using (hbefore s hs).2.2.2.2.2.2.2.le)
      (by simpa only [irCLM_apply] using hzero)
    rw [irCLM_apply, heq t₀ ht₀_Ioc] at hneg
    linarith [ir_controlledDrift_nonneg_of_ir_eq_zero hp.isNonneg α (u t₀) hxt₀_nn hzero])
  exact hxt₀_not ⟨hsh_pos, heh_pos, hih_pos, hqh_pos, hrh_pos, hsr_pos, her_pos, hir_pos⟩

/-- Forward invariance of `positiveInteriorRegion` for classical `IsControlledABCSolution`
trajectories starting in `positiveInteriorRegion` under admissible controls. -/
theorem positiveInteriorRegion_invariant_of_abcSolution {p : MonkeypoxRates}
    {α B T : ℝ} {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hx₀ : x₀ ∈ positiveInteriorRegion)
    (hsol : IsControlledABCSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t ∈ positiveInteriorRegion := by
  rw [isControlledABCSolution_iff] at hsol
  rcases hsol with ⟨hx0_eq, hx_cont, hx_diff, hx_deriv, heq⟩
  exact positiveInteriorRegion_invariant_of_abcDeriv_eq_on_Ioc hp hα0 hα1 hB hu hx₀
    hx0_eq hx_cont hx_diff hx_deriv (fun t ht ↦ heq t (Ioc_subset_Icc_self ht))

/-- Endpoint positivity propagation for `positiveInteriorRegion_invariant_of_abcSolutionOnIoo`:
if $L(x(s))$ satisfies $L(\mathrm{abcDeriv}(x)(s)) \ge -C\,L(x(s))$ on $(t_1, T)$,
then $L(x(T)) = 0$ is impossible when $L(x(0)) > 0$. -/
private lemma proj_pos_at_end_of_abc_lower {α B T t₁ C : ℝ}
    (L : EuclideanSpace ℝ (Fin 8) →L[ℝ] ℝ) {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B) (ht₁ : t₁ < T) (ht₁0 : 0 ≤ t₁)
    (hx_cont : ContinuousOn x (Icc 0 T))
    (hx_diff : ∀ s ∈ Ioo 0 T, DifferentiableAt ℝ x s)
    (hx_deriv : ContinuousOn (deriv x) (Icc 0 T))
    (hx0_pos : 0 < L (x 0))
    (hbefore : ∀ s ∈ Ioo 0 T, 0 ≤ L (x s))
    (hL_nn : 0 ≤ L (x T))
    (hlower : ∀ s ∈ Ioo t₁ T, -C * L (x s) ≤ L (MeasureTheory.abcDeriv α B 0 x s)) :
    0 < L (x T) := by
  refine lt_of_le_of_ne hL_nn (Ne.symm fun hzero ↦ ?_)
  have hT_pos : 0 < T := ht₁0.trans_lt ht₁
  have hneg := abcDeriv_proj_neg_of_eq_zero L hα0 hα1 hB ⟨hT_pos, le_rfl⟩
    hx_cont hx_diff hx_deriv hx0_pos hbefore hzero
  have hcont_abc : ContinuousOn (fun s ↦ L (MeasureTheory.abcDeriv α B 0 x s)) (Icc 0 T) :=
    L.continuous.comp_continuousOn (MeasureTheory.ContinuousOn.abcDeriv hα0 hT_pos.le hx_deriv)
  have hcont_x : ContinuousOn (fun s ↦ -C * L (x s)) (Icc 0 T) :=
    continuousOn_const.mul (L.continuous.comp_continuousOn hx_cont)
  have ht_abc : Tendsto (fun s ↦ L (MeasureTheory.abcDeriv α B 0 x s))
      (𝓝[Ioo t₁ T] T) (𝓝 (L (MeasureTheory.abcDeriv α B 0 x T))) :=
    (hcont_abc T ⟨hT_pos.le, le_rfl⟩).mono_left
      (nhdsWithin_mono T (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht₁0)))
  have ht_rhs : Tendsto (fun s ↦ -C * L (x s)) (𝓝[Ioo t₁ T] T) (𝓝 (-C * L (x T))) :=
    (hcont_x T ⟨hT_pos.le, le_rfl⟩).mono_left
      (nhdsWithin_mono T (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left ht₁0)))
  have hcl : T ∈ closure (Ioo t₁ T) := by
    rw [closure_Ioo ht₁.ne]; exact ⟨ht₁.le, le_rfl⟩
  have hne : (𝓝[Ioo t₁ T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hle : -C * L (x T) ≤ L (MeasureTheory.abcDeriv α B 0 x T) :=
    le_of_tendsto_of_tendsto ht_rhs ht_abc
      (eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall hlower))
  rw [hzero, mul_zero] at hle
  linarith

/-- Forward invariance of `positiveInteriorRegion` for `IsControlledABCSolutionOnIoo` trajectories
(with the ABC equation required on $(0, T)$ and propagated to $T$ by continuity). -/
theorem positiveInteriorRegion_invariant_of_abcSolutionOnIoo {p : MonkeypoxRates}
    {α B T : ℝ} {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hx₀ : x₀ ∈ positiveInteriorRegion)
    (hsol : IsControlledABCSolutionOnIoo p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T, x t ∈ positiveInteriorRegion := by
  rw [isControlledABCSolutionOnIoo_iff] at hsol
  rcases hsol with ⟨hx0_eq, hx_cont, hx_diff, hx_deriv, heq⟩
  have hbefore : ∀ t ∈ Ico 0 T, x t ∈ positiveInteriorRegion := fun t ht ↦ by
    have hu_t : u ∈ admissibleControls t := mem_admissibleControls_iff.mpr fun y hy k ↦
      (mem_admissibleControls_iff.mp hu) y ⟨hy.1, hy.2.trans ht.2.le⟩ k
    exact positiveInteriorRegion_invariant_of_abcDeriv_eq_on_Ioc hp hα0 hα1 hB hu_t hx₀ hx0_eq
      (hx_cont.mono (Icc_subset_Icc_right ht.2.le))
      (fun y hy ↦ hx_diff y ⟨hy.1, hy.2.trans ht.2⟩)
      (hx_deriv.mono (Icc_subset_Icc_right ht.2.le))
      (fun y hy ↦ heq y ⟨hy.1, hy.2.trans_lt ht.2⟩) t ⟨ht.1, le_rfl⟩
  intro t ht
  rcases eq_or_lt_of_le ht.2 with ht_eq | htT
  · rw [ht_eq]
    rcases eq_or_lt_of_le (ht_eq ▸ ht.1 : (0 : ℝ) ≤ T) with h0 | hT_pos
    · rw [← h0, hx0_eq]; exact hx₀
    · have hIoo_pos : ∀ s ∈ Ioo 0 T, x s ∈ positiveInteriorRegion := fun s hs ↦
        hbefore s ⟨hs.1.le, hs.2⟩
      have hxT_nn : x T ∈ nonnegRegion := by
        rw [mem_nonnegRegion_iff_forall]
        intro i
        have hcl : T ∈ closure (Ioo 0 T) := by
          rw [closure_Ioo hT_pos.ne]; exact ⟨hT_pos.le, le_rfl⟩
        have hne : (𝓝[Ioo 0 T] T).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
        have hcont_i : Tendsto (fun s ↦ x s i) (𝓝[Ioo 0 T] T) (𝓝 (x T i)) :=
          ((EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont T
            ⟨hT_pos.le, le_rfl⟩).mono Ioo_subset_Icc_self
        exact isClosed_Ici.mem_of_tendsto hcont_i (eventually_nhdsWithin_iff.mpr
          (Filter.Eventually.of_forall fun s hs ↦
            (mem_positiveInteriorRegion_iff_forall.mp (hIoo_pos s hs) i).le))
      have hNh0 : 0 < totalHuman (x 0) := by
        rw [hx0_eq]; exact totalHuman_pos_of_mem_positiveInteriorRegion hx₀
      have hNr0 : 0 < totalRodent (x 0) := by
        rw [hx0_eq]; exact totalRodent_pos_of_mem_positiveInteriorRegion hx₀
      have hNh_pos : 0 < totalHuman (x T) := by
        rw [← totalHumanCLM_apply]
        refine proj_pos_at_end_of_abc_lower totalHumanCLM hα0 hα1 hB
          (C := p.μh ^ α + p.δh ^ α) hT_pos le_rfl
          hx_cont hx_diff hx_deriv (by simpa only [totalHumanCLM_apply] using hNh0)
          (fun s hs ↦ by
            simpa only [totalHumanCLM_apply] using
              (totalHuman_pos_of_mem_positiveInteriorRegion (hIoo_pos s hs)).le)
          (by
            simpa only [totalHumanCLM_apply] using
              totalHuman_nonneg_of_mem_humanNonnegRegion hxT_nn.1)
          fun s hs ↦ ?_
        rw [totalHumanCLM_apply, totalHumanCLM_apply, heq s hs, totalHuman_controlledDrift]
        have hs_pos := hIoo_pos s hs
        have hsum_le : ih (x s) + qh (x s) ≤ totalHuman (x s) := by
          rw [totalHuman_apply]; linarith [hs_pos.1, hs_pos.2.1, hs_pos.2.2.2.2.1]
        have hθh : 0 ≤ p.θh ^ α := (hp.θh_rpow_pos α).le
        have hδh : 0 ≤ p.δh ^ α := (hp.δh_rpow_pos α).le
        nlinarith [mul_le_mul_of_nonneg_left hsum_le hδh]
      have hNr_pos : 0 < totalRodent (x T) := by
        rw [← totalRodentCLM_apply]
        refine proj_pos_at_end_of_abc_lower totalRodentCLM hα0 hα1 hB
          (C := p.μr ^ α + p.δr ^ α) hT_pos le_rfl
          hx_cont hx_diff hx_deriv (by simpa only [totalRodentCLM_apply] using hNr0)
          (fun s hs ↦ by
            simpa only [totalRodentCLM_apply] using
              (totalRodent_pos_of_mem_positiveInteriorRegion (hIoo_pos s hs)).le)
          (by
            simpa only [totalRodentCLM_apply] using
              totalRodent_nonneg_of_mem_rodentNonnegRegion hxT_nn.2)
          fun s hs ↦ ?_
        rw [totalRodentCLM_apply, totalRodentCLM_apply, heq s hs, totalRodent_controlledDrift]
        have hs_pos := hIoo_pos s hs
        have hir_le : ir (x s) ≤ totalRodent (x s) := by
          rw [totalRodent_apply]; linarith [hs_pos.2.2.2.2.2.1, hs_pos.2.2.2.2.2.2.1]
        have hθr : 0 ≤ p.θr ^ α := (hp.θr_rpow_pos α).le
        have hδr : 0 ≤ p.δr ^ α := (hp.δr_rpow_pos α).le
        nlinarith [mul_le_mul_of_nonneg_left hir_le hδr]
      obtain ⟨M_x, hMx⟩ := isCompact_Icc.exists_bound_of_continuousOn hx_cont
      have hM_nn : 0 ≤ M_x := (norm_nonneg (x 0)).trans (hMx 0 ⟨le_rfl, hT_pos.le⟩)
      have hNh_nhds : ∃ t₁ ∈ Ico 0 T, ∀ s ∈ Ioo t₁ T, totalHuman (x T) / 2 ≤ totalHuman (x s) := by
        have hcont : ContinuousWithinAt (fun s ↦ totalHuman (x s)) (Icc 0 T) T := by
          simpa only [Function.comp_def, totalHumanCLM_apply] using
            (totalHumanCLM.continuous.comp_continuousOn hx_cont) T ⟨hT_pos.le, le_rfl⟩
        rcases Metric.continuousWithinAt_iff.mp hcont (totalHuman (x T) / 2) (half_pos hNh_pos) with
          ⟨δ, hδ, hδ_le⟩
        let t₁ := max 0 (T - δ / 2)
        refine ⟨t₁, ⟨le_max_left _ _, max_lt hT_pos (by linarith)⟩, fun s hs ↦ ?_⟩
        have hs_Icc : s ∈ Icc 0 T := ⟨(le_max_left _ _).trans hs.1.le, hs.2.le⟩
        have hdist : dist s T < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
          linarith [hs.1, le_max_right (0 : ℝ) (T - δ / 2)]
        have hsub := hδ_le hs_Icc hdist
        rw [Real.dist_eq] at hsub
        linarith [(abs_sub_le_iff.mp hsub.le).2]
      have hNr_nhds :
          ∃ t₂ ∈ Ico 0 T, ∀ s ∈ Ioo t₂ T, totalRodent (x T) / 2 ≤ totalRodent (x s) := by
        have hcont : ContinuousWithinAt (fun s ↦ totalRodent (x s)) (Icc 0 T) T := by
          simpa only [Function.comp_def, totalRodentCLM_apply] using
            (totalRodentCLM.continuous.comp_continuousOn hx_cont) T ⟨hT_pos.le, le_rfl⟩
        rcases Metric.continuousWithinAt_iff.mp hcont (totalRodent (x T) / 2)
            (half_pos hNr_pos) with
          ⟨δ, hδ, hδ_le⟩
        let t₂ := max 0 (T - δ / 2)
        refine ⟨t₂, ⟨le_max_left _ _, max_lt hT_pos (by linarith)⟩, fun s hs ↦ ?_⟩
        have hs_Icc : s ∈ Icc 0 T := ⟨(le_max_left _ _).trans hs.1.le, hs.2.le⟩
        have hdist : dist s T < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
          linarith [hs.1, le_max_right (0 : ℝ) (T - δ / 2)]
        have hsub := hδ_le hs_Icc hdist
        rw [Real.dist_eq] at hsub
        linarith [(abs_sub_le_iff.mp hsub.le).2]
      rcases hNh_nhds with ⟨t₁, ht₁, ht₁_bd⟩
      rcases hNr_nhds with ⟨t₂, ht₂, ht₂_bd⟩
      have hx0_pos : x 0 ∈ positiveInteriorRegion := hx0_eq ▸ hx₀
      have hir_le_Mx : ∀ s ∈ Icc 0 T, ir (x s) ≤ M_x := fun s hs ↦ by
        rw [ir_apply]
        exact (Real.le_norm_self _).trans ((PiLp.norm_apply_le (x s) 7).trans (hMx s hs))
      have hih_le_Mx : ∀ s ∈ Icc 0 T, ih (x s) ≤ M_x := fun s hs ↦ by
        rw [ih_apply]
        exact (Real.le_norm_self _).trans ((PiLp.norm_apply_le (x s) 2).trans (hMx s hs))
      have hsh_pos : 0 < sh (x T) := by
        let C := (p.β1 ^ α * M_x + p.β2 ^ α * M_x) / (totalHuman (x T) / 2) + p.μh ^ α + 1
        rw [← shCLM_apply]
        refine proj_pos_at_end_of_abc_lower shCLM hα0 hα1 hB (C := C) ht₁.2 ht₁.1
          hx_cont hx_diff hx_deriv (by simpa only [shCLM_apply] using hx0_pos.1)
          (fun s hs ↦ by simpa only [shCLM_apply] using (hIoo_pos s hs).1.le)
          (by simpa only [shCLM_apply] using hxT_nn.1.1) fun s hs ↦ ?_
        have hs0T : s ∈ Ioo 0 T := ⟨ht₁.1.trans_lt hs.1, hs.2⟩
        have hsIcc : s ∈ Icc 0 T := ⟨hs0T.1.le, hs0T.2.le⟩
        have hs_pos := hIoo_pos s hs0T
        have hsh_s : 0 ≤ sh (x s) := hs_pos.1.le
        have hNh_s : totalHuman (x T) / 2 ≤ totalHuman (x s) := ht₁_bd s hs
        have hNh_sp : 0 < totalHuman (x T) / 2 := half_pos hNh_pos
        have hu0 : u s 0 ≤ 1 := ((mem_admissibleControls_iff.mp hu s hsIcc 0).2).trans (by norm_num)
        have hβ1M : 0 ≤ p.β1 ^ α * M_x := mul_nonneg (hp.β1_rpow_pos α).le hM_nn
        have hβ2M : 0 ≤ p.β2 ^ α * M_x := mul_nonneg (hp.β2_rpow_pos α).le hM_nn
        have hinc : (p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s)) / totalHuman (x s) ≤
            (p.β1 ^ α * M_x + p.β2 ^ α * M_x) / (totalHuman (x T) / 2) :=
          div_le_div₀ (add_nonneg hβ1M hβ2M)
            (add_le_add (mul_le_mul_of_nonneg_left (hir_le_Mx s hsIcc) (hp.β1_rpow_pos α).le)
              (mul_le_mul_of_nonneg_left (hih_le_Mx s hsIcc) (hp.β2_rpow_pos α).le))
            hNh_sp hNh_s
        rw [shCLM_apply, shCLM_apply, heq s hs0T, sh_controlledDrift]
        have hθh : 0 ≤ p.θh ^ α := (hp.θh_rpow_pos α).le
        have hφq : 0 ≤ p.φ ^ α * qh (x s) := mul_nonneg (hp.φ_rpow_pos α).le hs_pos.2.2.2.1.le
        have hdiv_eq : (p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s)) * sh (x s) / totalHuman (x s) =
            ((p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s)) / totalHuman (x s)) * sh (x s) := by ring
        rw [hdiv_eq]
        dsimp only [C]
        nlinarith [mul_le_mul_of_nonneg_right hinc hsh_s, mul_le_mul_of_nonneg_right hu0 hsh_s]
      have heh_pos : 0 < eh (x T) := by
        rw [← ehCLM_apply]
        refine proj_pos_at_end_of_abc_lower ehCLM hα0 hα1 hB (C := k1 p α) hT_pos le_rfl
          hx_cont hx_diff hx_deriv (by simpa only [ehCLM_apply] using hx0_pos.2.1)
          (fun s hs ↦ by simpa only [ehCLM_apply] using (hIoo_pos s hs).2.1.le)
          (by simpa only [ehCLM_apply] using hxT_nn.1.2.1) fun s hs ↦ ?_
        have hs_pos := hIoo_pos s hs
        have hNh_s : 0 ≤ totalHuman (x s) :=
          (totalHuman_pos_of_mem_positiveInteriorRegion hs_pos).le
        have hinc : 0 ≤ (p.β1 ^ α * ir (x s) + p.β2 ^ α * ih (x s)) * sh (x s) / totalHuman (x s) :=
          div_nonneg (mul_nonneg (add_nonneg
            (mul_nonneg (hp.β1_rpow_pos α).le hs_pos.2.2.2.2.2.2.2.le)
            (mul_nonneg (hp.β2_rpow_pos α).le hs_pos.2.2.1.le)) hs_pos.1.le) hNh_s
        rw [ehCLM_apply, ehCLM_apply, heq s hs, eh_controlledDrift, k1_apply]
        linarith
      have hih_pos : 0 < ih (x T) := by
        rw [← ihCLM_apply]
        refine proj_pos_at_end_of_abc_lower ihCLM hα0 hα1 hB
          (C := p.μh ^ α + p.δh ^ α + p.γ ^ α + 2) hT_pos le_rfl
          hx_cont hx_diff hx_deriv (by simpa only [ihCLM_apply] using hx0_pos.2.2.1)
          (fun s hs ↦ by simpa only [ihCLM_apply] using (hIoo_pos s hs).2.2.1.le)
          (by simpa only [ihCLM_apply] using hxT_nn.1.2.2.1) fun s hs ↦ ?_
        have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have hs_pos := hIoo_pos s hs
        have hu1 : u s 1 ≤ 1 := ((mem_admissibleControls_iff.mp hu s hsIcc 1).2).trans (by norm_num)
        have hu2 : u s 2 ≤ 1 := ((mem_admissibleControls_iff.mp hu s hsIcc 2).2).trans (by norm_num)
        rw [ihCLM_apply, ihCLM_apply, heq s hs, ih_controlledDrift]
        have h1 : 0 ≤ p.α1 ^ α * eh (x s) := mul_nonneg (hp.α1_rpow_pos α).le hs_pos.2.1.le
        nlinarith [mul_le_mul_of_nonneg_right (add_le_add hu1 hu2) hs_pos.2.2.1.le]
      have hqh_pos : 0 < qh (x T) := by
        rw [← qhCLM_apply]
        refine proj_pos_at_end_of_abc_lower qhCLM hα0 hα1 hB (C := k3 p α) hT_pos le_rfl
          hx_cont hx_diff hx_deriv (by simpa only [qhCLM_apply] using hx0_pos.2.2.2.1)
          (fun s hs ↦ by simpa only [qhCLM_apply] using (hIoo_pos s hs).2.2.2.1.le)
          (by simpa only [qhCLM_apply] using hxT_nn.1.2.2.2.1) fun s hs ↦ ?_
        have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have hs_pos := hIoo_pos s hs
        have hu2 : 0 ≤ u s 2 := (mem_admissibleControls_iff.mp hu s hsIcc 2).1
        rw [qhCLM_apply, qhCLM_apply, heq s hs, qh_controlledDrift, k3_apply]
        have hpos : 0 ≤ p.α2 ^ α * eh (x s) + u s 2 * ih (x s) :=
          add_nonneg (mul_nonneg (hp.α2_rpow_pos α).le hs_pos.2.1.le)
            (mul_nonneg hu2 hs_pos.2.2.1.le)
        linarith
      have hrh_pos : 0 < rh (x T) := by
        rw [← rhCLM_apply]
        refine proj_pos_at_end_of_abc_lower rhCLM hα0 hα1 hB (C := p.μh ^ α) hT_pos le_rfl
          hx_cont hx_diff hx_deriv (by simpa only [rhCLM_apply] using hx0_pos.2.2.2.2.1)
          (fun s hs ↦ by simpa only [rhCLM_apply] using (hIoo_pos s hs).2.2.2.2.1.le)
          (by simpa only [rhCLM_apply] using hxT_nn.1.2.2.2.2) fun s hs ↦ ?_
        have hsIcc : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
        have hs_pos := hIoo_pos s hs
        have hu0 : 0 ≤ u s 0 := (mem_admissibleControls_iff.mp hu s hsIcc 0).1
        have hu1 : 0 ≤ u s 1 := (mem_admissibleControls_iff.mp hu s hsIcc 1).1
        have hγ : 0 ≤ p.γ ^ α := (hp.γ_rpow_pos α).le
        have hτ : 0 ≤ p.τ ^ α := (hp.τ_rpow_pos α).le
        have hsh_s : 0 ≤ sh (x s) := hs_pos.1.le
        have hih_s : 0 ≤ ih (x s) := hs_pos.2.2.1.le
        have hqh_s : 0 ≤ qh (x s) := hs_pos.2.2.2.1.le
        rw [rhCLM_apply, rhCLM_apply, heq s hs, rh_controlledDrift]
        have hpos : 0 ≤ p.γ ^ α * ih (x s) + p.τ ^ α * qh (x s) +
            u s 0 * sh (x s) + u s 1 * ih (x s) := by positivity
        linarith
      have hsr_pos : 0 < sr (x T) := by
        let C := p.β3 ^ α * M_x / (totalRodent (x T) / 2) + p.μr ^ α
        rw [← srCLM_apply]
        refine proj_pos_at_end_of_abc_lower srCLM hα0 hα1 hB (C := C) ht₂.2 ht₂.1
          hx_cont hx_diff hx_deriv (by simpa only [srCLM_apply] using hx0_pos.2.2.2.2.2.1)
          (fun s hs ↦ by simpa only [srCLM_apply] using (hIoo_pos s hs).2.2.2.2.2.1.le)
          (by simpa only [srCLM_apply] using hxT_nn.2.1) fun s hs ↦ ?_
        have hs0T : s ∈ Ioo 0 T := ⟨ht₂.1.trans_lt hs.1, hs.2⟩
        have hsIcc : s ∈ Icc 0 T := ⟨hs0T.1.le, hs0T.2.le⟩
        have hs_pos := hIoo_pos s hs0T
        have hsr_s : 0 ≤ sr (x s) := hs_pos.2.2.2.2.2.1.le
        have hNr_s : totalRodent (x T) / 2 ≤ totalRodent (x s) := ht₂_bd s hs
        have hNr_sp : 0 < totalRodent (x T) / 2 := half_pos hNr_pos
        have hβ3M : 0 ≤ p.β3 ^ α * M_x := mul_nonneg (hp.β3_rpow_pos α).le hM_nn
        have hinc : p.β3 ^ α * ir (x s) / totalRodent (x s) ≤
            p.β3 ^ α * M_x / (totalRodent (x T) / 2) :=
          div_le_div₀ hβ3M
            (mul_le_mul_of_nonneg_left (hir_le_Mx s hsIcc) (hp.β3_rpow_pos α).le)
            hNr_sp hNr_s
        rw [srCLM_apply, srCLM_apply, heq s hs0T, sr_controlledDrift]
        have hθr : 0 ≤ p.θr ^ α := (hp.θr_rpow_pos α).le
        have hdiv_eq : p.β3 ^ α * sr (x s) * ir (x s) / totalRodent (x s) =
            (p.β3 ^ α * ir (x s) / totalRodent (x s)) * sr (x s) := by ring
        rw [hdiv_eq]
        dsimp only [C]
        nlinarith [mul_le_mul_of_nonneg_right hinc hsr_s]
      have her_pos : 0 < er (x T) := by
        rw [← erCLM_apply]
        refine proj_pos_at_end_of_abc_lower erCLM hα0 hα1 hB (C := k4 p α) hT_pos le_rfl
          hx_cont hx_diff hx_deriv (by simpa only [erCLM_apply] using hx0_pos.2.2.2.2.2.2.1)
          (fun s hs ↦ by simpa only [erCLM_apply] using (hIoo_pos s hs).2.2.2.2.2.2.1.le)
          (by simpa only [erCLM_apply] using hxT_nn.2.2.1) fun s hs ↦ ?_
        have hs_pos := hIoo_pos s hs
        have hNr_s : 0 ≤ totalRodent (x s) :=
          (totalRodent_pos_of_mem_positiveInteriorRegion hs_pos).le
        have hinc : 0 ≤ p.β3 ^ α * sr (x s) * ir (x s) / totalRodent (x s) :=
          div_nonneg (mul_nonneg (mul_nonneg (hp.β3_rpow_pos α).le
            hs_pos.2.2.2.2.2.1.le) hs_pos.2.2.2.2.2.2.2.le) hNr_s
        rw [erCLM_apply, erCLM_apply, heq s hs, er_controlledDrift, k4_apply]
        linarith
      have hir_pos : 0 < ir (x T) := by
        rw [← irCLM_apply]
        refine proj_pos_at_end_of_abc_lower irCLM hα0 hα1 hB (C := k5 p α) hT_pos le_rfl
          hx_cont hx_diff hx_deriv (by simpa only [irCLM_apply] using hx0_pos.2.2.2.2.2.2.2)
          (fun s hs ↦ by simpa only [irCLM_apply] using (hIoo_pos s hs).2.2.2.2.2.2.2.le)
          (by simpa only [irCLM_apply] using hxT_nn.2.2.2) fun s hs ↦ ?_
        have hs_pos := hIoo_pos s hs
        rw [irCLM_apply, irCLM_apply, heq s hs, ir_controlledDrift, k5_apply]
        have hpos : 0 ≤ p.α3 ^ α * er (x s) :=
          mul_nonneg (hp.α3_rpow_pos α).le hs_pos.2.2.2.2.2.2.1.le
        linarith
      exact ⟨hsh_pos, heh_pos, hih_pos, hqh_pos, hrh_pos, hsr_pos, her_pos, hir_pos⟩
  · exact hbefore t ⟨ht.1, htT⟩

/-- Every `IsControlledABCSolution` starting in `positiveInteriorRegion` remains in `nonnegRegion`
with strictly positive total human and rodent populations throughout $[0, T]$. -/
theorem nonnegRegion_of_abcSolution_of_mem_positiveInteriorRegion {p : MonkeypoxRates}
    {α B T : ℝ} {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsPositive) (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    (hu : u ∈ admissibleControls T) (hx₀ : x₀ ∈ positiveInteriorRegion)
    (hsol : IsControlledABCSolution p α B T u x₀ x) :
    ∀ t ∈ Icc 0 T,
      x t ∈ nonnegRegion ∧ 0 < totalHuman (x t) ∧ 0 < totalRodent (x t) := fun t ht ↦ by
  have hpos := positiveInteriorRegion_invariant_of_abcSolution hp hα0 hα1 hB hu hx₀ hsol t ht
  exact ⟨positiveInteriorRegion_subset_nonnegRegion hpos,
    totalHuman_pos_of_mem_positiveInteriorRegion hpos,
    totalRodent_pos_of_mem_positiveInteriorRegion hpos⟩

/-- Continuity of the composed controlled monkeypox drift `t ↦ controlledDrift p α (u t) (x t)` on
any set where `u` and `x` are continuous and `totalHuman (x t)`, `totalRodent (x t)` are nonzero. -/
theorem continuousOn_controlledDrift_comp {p : MonkeypoxRates} {α : ℝ} {s : Set ℝ}
    {u : ℝ → Fin 3 → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hu_cont : ContinuousOn u s) (hx_cont : ContinuousOn x s)
    (hNh : ∀ t ∈ s, totalHuman (x t) ≠ 0) (hNr : ∀ t ∈ s, totalRodent (x t) ≠ 0) :
    ContinuousOn (fun t ↦ controlledDrift p α (u t) (x t)) s := by
  have hsh : ContinuousOn (fun t ↦ sh (x t)) s := by
    simpa only [Function.comp_def, shCLM_apply] using shCLM.continuous.comp_continuousOn hx_cont
  have heh : ContinuousOn (fun t ↦ eh (x t)) s := by
    simpa only [Function.comp_def, ehCLM_apply] using ehCLM.continuous.comp_continuousOn hx_cont
  have hih : ContinuousOn (fun t ↦ ih (x t)) s := by
    simpa only [Function.comp_def, ihCLM_apply] using ihCLM.continuous.comp_continuousOn hx_cont
  have hqh : ContinuousOn (fun t ↦ qh (x t)) s := by
    simpa only [Function.comp_def, qhCLM_apply] using qhCLM.continuous.comp_continuousOn hx_cont
  have hrh : ContinuousOn (fun t ↦ rh (x t)) s := by
    simpa only [Function.comp_def, rhCLM_apply] using rhCLM.continuous.comp_continuousOn hx_cont
  have hsr : ContinuousOn (fun t ↦ sr (x t)) s := by
    simpa only [Function.comp_def, srCLM_apply] using srCLM.continuous.comp_continuousOn hx_cont
  have her : ContinuousOn (fun t ↦ er (x t)) s := by
    simpa only [Function.comp_def, erCLM_apply] using erCLM.continuous.comp_continuousOn hx_cont
  have hir : ContinuousOn (fun t ↦ ir (x t)) s := by
    simpa only [Function.comp_def, irCLM_apply] using irCLM.continuous.comp_continuousOn hx_cont
  have htotH : ContinuousOn (fun t ↦ totalHuman (x t)) s := by
    simpa only [Function.comp_def, totalHumanCLM_apply] using
      totalHumanCLM.continuous.comp_continuousOn hx_cont
  have htotR : ContinuousOn (fun t ↦ totalRodent (x t)) s := by
    simpa only [Function.comp_def, totalRodentCLM_apply] using
      totalRodentCLM.continuous.comp_continuousOn hx_cont
  have hu0 : ContinuousOn (fun t ↦ u t 0) s := (continuous_apply 0).comp_continuousOn hu_cont
  have hu1 : ContinuousOn (fun t ↦ u t 1) s := (continuous_apply 1).comp_continuousOn hu_cont
  have hu2 : ContinuousOn (fun t ↦ u t 2) s := (continuous_apply 2).comp_continuousOn hu_cont
  have hdivH : ContinuousOn
      (fun t ↦ (p.β1 ^ α * ir (x t) + p.β2 ^ α * ih (x t)) * sh (x t) / totalHuman (x t)) s :=
    (((continuousOn_const.mul hir).add (continuousOn_const.mul hih)).mul hsh).div htotH hNh
  have hdivR : ContinuousOn (fun t ↦ p.β3 ^ α * sr (x t) * ir (x t) / totalRodent (x t)) s :=
    ((continuousOn_const.mul hsr).mul hir).div htotR hNr
  have heq : (fun t ↦ controlledDrift p α (u t) (x t)) =
      fun t ↦ (EuclideanSpace.equiv (Fin 8) ℝ).symm
        (fun i ↦ controlledDrift p α (u t) (x t) i) := by
    ext t i; simp
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 8) ℝ).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]
  intro i
  fin_cases i
  · change ContinuousOn (fun y ↦ controlledDrift p α (u y) (x y) 0) s
    simp only [← sh_apply, sh_controlledDrift]
    exact ((((continuousOn_const (c := p.θh ^ α)).sub hdivH).sub
      ((continuousOn_const (c := p.μh ^ α)).mul hsh)).add
      ((continuousOn_const (c := p.φ ^ α)).mul hqh)).sub (hu0.mul hsh)
  · change ContinuousOn (fun y ↦ controlledDrift p α (u y) (x y) 1) s
    simp only [← eh_apply, eh_controlledDrift]
    exact hdivH.sub ((continuousOn_const (c := p.α1 ^ α + p.α2 ^ α + p.μh ^ α)).mul heh)
  · change ContinuousOn (fun y ↦ controlledDrift p α (u y) (x y) 2) s
    simp only [← ih_apply, ih_controlledDrift]
    exact ((((continuousOn_const (c := p.α1 ^ α)).mul heh).sub
      ((continuousOn_const (c := p.μh ^ α + p.δh ^ α + p.γ ^ α)).mul hih)).sub
      (hu1.mul hih)).sub (hu2.mul hih)
  · change ContinuousOn (fun y ↦ controlledDrift p α (u y) (x y) 3) s
    simp only [← qh_apply, qh_controlledDrift]
    exact (((continuousOn_const (c := p.α2 ^ α)).mul heh).sub
      ((continuousOn_const (c := p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α)).mul hqh)).add
      (hu2.mul hih)
  · change ContinuousOn (fun y ↦ controlledDrift p α (u y) (x y) 4) s
    simp only [← rh_apply, rh_controlledDrift]
    exact (((((continuousOn_const (c := p.γ ^ α)).mul hih).add
      ((continuousOn_const (c := p.τ ^ α)).mul hqh)).sub
      ((continuousOn_const (c := p.μh ^ α)).mul hrh)).add (hu0.mul hsh)).add (hu1.mul hih)
  · change ContinuousOn (fun y ↦ controlledDrift p α (u y) (x y) 5) s
    simp only [← sr_apply, sr_controlledDrift]
    exact ((continuousOn_const (c := p.θr ^ α)).sub hdivR).sub
      ((continuousOn_const (c := p.μr ^ α)).mul hsr)
  · change ContinuousOn (fun y ↦ controlledDrift p α (u y) (x y) 6) s
    simp only [← er_apply, er_controlledDrift]
    exact hdivR.sub ((continuousOn_const (c := p.μr ^ α + p.α3 ^ α)).mul her)
  · change ContinuousOn (fun y ↦ controlledDrift p α (u y) (x y) 7) s
    simp only [← ir_apply, ir_controlledDrift]
    exact ((continuousOn_const (c := p.α3 ^ α)).mul her).sub
      ((continuousOn_const (c := p.μr ^ α + p.δr ^ α)).mul hir)


end Papers.arxiv_2602_13208
