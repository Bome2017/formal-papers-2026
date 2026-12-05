module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Artiano, Hendrik Ranocha, Saurav
   Samantaray, "Asymptotic-Preserving and Well-Balanced Linearly Implicit IMEX Schemes for the
   Anelastic Limit of the Isentropic Euler Equations with Gravity", arXiv:2604.11573,
   https://arxiv.org/abs/2604.11573v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11573.FullyDiscrete

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fully Discrete Well-Balancing of the IMEX-RK Finite-Volume Scheme

Formalization of the main well-balancing proposition in Section 4.4 (`ex_article.tex:810–820`)
and the Section 5.1 Case 1 joint non-vacuity verification for `DP2-A(2,4,2)`
of Artiano, Ranocha, and Samantaray, *Asymptotic-Preserving and Well-Balanced Linearly Implicit
IMEX Schemes for the Anelastic Limit of the Isentropic Euler Equations with Gravity*
(`arXiv:2604.11573`):

- `balancePreservingMomentumFlux`, `applyReflectingBC`, and
  `balancePreservingMomentumFluxNeumann`: balance-preserving Rusanov interface momentum flux
  constructed from `balancePreservingVar`, `reconstructPressure`, `reconstructDensity`, and
  `rusanovMomentumFlux`;
- `fullyDiscrete_wellBalanced_reformulated` and `fullyDiscrete_wellBalanced`: stagewise and
  full-step preservation of hydrostatic equilibrium $(\rho_{\mathrm{eq}}, 0)$ across all stages by
  strong induction on the stage index $k$ using `wb_pressure_source`, `wb_density_source`,
  `wb_elliptic_existence`, and `wb_elliptic_unique_of_strictRowDiagDominant`;
- `fullyDiscrete_wellBalanced_global`: global-$\mathbb{Z}$ variant directly applying
  `isFullyDiscreteIMEXFV_iff_reformulated`;
- `fullyDiscrete_wellBalanced_periodic`: periodic column-diagonal-dominance variant via
  `wb_elliptic_unique_periodic_of_strictColDiagDominant`;
- `fullyDiscrete_wellBalanced_minAbsDerivSelector`: specialization with slopes constructed from
  `NumericalAnalysis.FiniteVolume.minAbsDerivSelector` on forward and backward differences;
- `fullyDiscrete_wellBalanced_noFlux_neumann`: zero-flux Neumann well-balancing with reflecting
  mass-flux boundary conditions on bounded $[0, 1]$;
- `section5_case1_wellBalanced_dp2a2_witness`: Section 5.1 Case 1 joint non-vacuity witness for
  `DP2-A(2,4,2)` with $\beta = 7/10$, $\gamma = 7/5$, $C_0 = 1$, $N = 100$, $\Delta x = 1/100$,
  $\Delta t = 1/200$, $\varepsilon = 1$, $\phi(x) = x$, and Dirichlet BCs.

## Main declarations

- `Papers.arxiv_2604_11573.balancePreservingMomentumFlux`,
  `Papers.arxiv_2604_11573.applyReflectingBC`,
  `Papers.arxiv_2604_11573.balancePreservingMomentumFluxNeumann`.
- `Papers.arxiv_2604_11573.fullyDiscrete_wellBalanced_reformulated`,
  `Papers.arxiv_2604_11573.fullyDiscrete_wellBalanced`,
  `Papers.arxiv_2604_11573.fullyDiscrete_wellBalanced_global`,
  `Papers.arxiv_2604_11573.fullyDiscrete_wellBalanced_periodic`,
  `Papers.arxiv_2604_11573.fullyDiscrete_wellBalanced_minAbsDerivSelector`,
  `Papers.arxiv_2604_11573.fullyDiscrete_wellBalanced_noFlux_neumann`,
  `Papers.arxiv_2604_11573.section5_case1_wellBalanced_dp2a2_witness`.

## Source correspondence

- `ex_article.tex`:
  - Section 4.2–4.3:
    `balancePreservingMomentumFlux`, `applyReflectingBC`,
    `balancePreservingMomentumFluxNeumann`.
  - Section 4.4 (Proposition in `\label{sec:fully-disc}`):
    `fullyDiscrete_wellBalanced_reformulated`, `fullyDiscrete_wellBalanced`,
    `fullyDiscrete_wellBalanced_global`, `fullyDiscrete_wellBalanced_periodic`,
    `fullyDiscrete_wellBalanced_minAbsDerivSelector`, `fullyDiscrete_wellBalanced_noFlux_neumann`.
  - Section 5.1 Case 1:
    `section5_case1_wellBalanced_dp2a2_witness`.
-/

namespace Papers.arxiv_2604_11573

open NumericalAnalysis.FiniteVolume
open scoped Real

public section

section BalancePreservingFluxes

/-- Balance-preserving interface Rusanov momentum flux $\mathcal{F}_{2, j+1/2}$ obtained by
reconstructing $\boldsymbol{\omega} = (p e^{-H}, u)$ (`balancePreservingVar`), recovering
interface pressures and densities (`reconstructPressure`, `reconstructDensity`), and applying
`rusanovMomentumFlux`. -/
@[expose] noncomputable def balancePreservingMomentumFlux
    (γ β ε dx : ℝ) (φ : ℝ → ℝ) (ρ q slopeW₁ slopeU : ℤ → ℝ) (j : ℤ) : ℝ :=
  let w₁ : ℤ → ℝ := fun m ↦
    (balancePreservingVar γ β φ (cellCenter dx m) (ρ m) (q m / ρ m)).1
  let u : ℤ → ℝ := fun m ↦
    (balancePreservingVar γ β φ (cellCenter dx m) (ρ m) (q m / ρ m)).2
  let pL := reconstructPressure γ β φ (cellRightEdge dx j)
    (linearReconstructLeft dx w₁ slopeW₁ j)
  let pR := reconstructPressure γ β φ (cellRightEdge dx j)
    (linearReconstructRight dx w₁ slopeW₁ j)
  let ρL := reconstructDensity γ pL
  let ρR := reconstructDensity γ pR
  let qL := ρL * linearReconstructLeft dx u slopeU j
  let qR := ρR * linearReconstructRight dx u slopeU j
  rusanovMomentumFlux γ ε ρL qL ρR qR

lemma balancePreservingMomentumFlux_def
    (γ β ε dx : ℝ) (φ : ℝ → ℝ) (ρ q slopeW₁ slopeU : ℤ → ℝ) (j : ℤ) :
    balancePreservingMomentumFlux γ β ε dx φ ρ q slopeW₁ slopeU j =
      let w₁ : ℤ → ℝ := fun m ↦
        (balancePreservingVar γ β φ (cellCenter dx m) (ρ m) (q m / ρ m)).1
      let u : ℤ → ℝ := fun m ↦
        (balancePreservingVar γ β φ (cellCenter dx m) (ρ m) (q m / ρ m)).2
      let pL := reconstructPressure γ β φ (cellRightEdge dx j)
        (linearReconstructLeft dx w₁ slopeW₁ j)
      let pR := reconstructPressure γ β φ (cellRightEdge dx j)
        (linearReconstructRight dx w₁ slopeW₁ j)
      let ρL := reconstructDensity γ pL
      let ρR := reconstructDensity γ pR
      let qL := ρL * linearReconstructLeft dx u slopeU j
      let qR := ρR * linearReconstructRight dx u slopeU j
      rusanovMomentumFlux γ ε ρL qL ρR qR := rfl

/-- Reflecting wall boundary extension on `ℤ` for normal velocity/momentum over cells
`0, ..., N - 1`, negating boundary values across `x_{-1/2}` and `x_{N-1/2}`. -/
@[expose] def applyReflectingBC {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) (j : ℤ) : ℝ :=
  if h : 0 ≤ j ∧ j < N then u ⟨j.toNat, by omega⟩
  else if j < 0 then -u ⟨0, hN⟩
  else -u ⟨N - 1, by omega⟩

lemma applyReflectingBC_def {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) (j : ℤ) :
    applyReflectingBC hN u j =
      if h : 0 ≤ j ∧ j < N then u ⟨j.toNat, by omega⟩
      else if j < 0 then -u ⟨0, hN⟩
      else -u ⟨N - 1, by omega⟩ := rfl

/-- On interior cells `i : Fin N`, `applyReflectingBC hN u i` recovers `u i`. -/
@[simp]
theorem applyReflectingBC_interior {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) (i : Fin N) :
    applyReflectingBC hN u i = u i := by
  rw [applyReflectingBC_def]
  split_ifs with h
  · exact congrArg u (Fin.ext (Int.toNat_natCast i.1))
  · exfalso; exact h ⟨Int.natCast_nonneg i.1, Int.ofNat_lt.mpr i.isLt⟩
  · exfalso; exact h ⟨Int.natCast_nonneg i.1, Int.ofNat_lt.mpr i.isLt⟩

/-- Reflecting boundary extension vanishes identically when the interior profile is zero. -/
theorem applyReflectingBC_eq_zero {N : ℕ} (hN : 0 < N) {u : Fin N → ℝ}
    (hu : ∀ i : Fin N, u i = 0) (j : ℤ) :
    applyReflectingBC hN u j = 0 := by
  rw [applyReflectingBC_def]; split_ifs <;> simp [hu]

/-- Reflecting mass flux across the left wall interface `x_{-1/2}` vanishes identically. -/
@[simp]
theorem centralMassFlux_applyReflectingBC_left {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    centralMassFlux (applyReflectingBC hN u) (-1) = 0 := by
  rw [centralMassFlux_def, applyReflectingBC_def, applyReflectingBC_def,
    show (-1 + 1 : ℤ) = 0 by ring]
  split_ifs <;> try (exfalso; omega)
  have h0idx : (⟨(0 : ℤ).toNat, by omega⟩ : Fin N) = ⟨0, hN⟩ := rfl
  rw [h0idx]; ring

/-- Reflecting mass flux across the right wall interface `x_{N-1/2}` vanishes identically. -/
@[simp]
theorem centralMassFlux_applyReflectingBC_right {N : ℕ} (hN : 0 < N) (u : Fin N → ℝ) :
    centralMassFlux (applyReflectingBC hN u) ((N : ℤ) - 1) = 0 := by
  rw [centralMassFlux_def, applyReflectingBC_def, applyReflectingBC_def]
  split_ifs <;> try (exfalso; omega)
  have hidx : (⟨((N : ℤ) - 1).toNat, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ :=
    Fin.ext (show ((N : ℤ) - 1).toNat = N - 1 by omega)
  rw [hidx]; ring

/-- Zero-order Neumann / reflecting balance-preserving interface momentum flux on `[0, 1]`:
evaluates $\boldsymbol{\omega} = (pe^{-H}, u)$ on interior cells `Fin N`, extends $w_1$ by
zero-order Neumann clamping and $u$ by reflection, and applies `rusanovMomentumFlux`. -/
@[expose] noncomputable def balancePreservingMomentumFluxNeumann
    {N : ℕ} (hN : 0 < N) (γ β ε dx : ℝ) (φ : ℝ → ℝ)
    (ρ q slopeW₁ slopeU : ℤ → ℝ) (j : ℤ) : ℝ :=
  let w₁Int : Fin N → ℝ := fun i ↦
    (balancePreservingVar γ β φ (cellCenter dx i) (ρ i) (q i / ρ i)).1
  let uInt : Fin N → ℝ := fun i ↦
    (balancePreservingVar γ β φ (cellCenter dx i) (ρ i) (q i / ρ i)).2
  let w₁ : ℤ → ℝ := applyEllipticBC .neumann hN (fun _ ↦ 1) w₁Int
  let u : ℤ → ℝ := applyReflectingBC hN uInt
  let pL := reconstructPressure γ β φ (cellRightEdge dx j)
    (linearReconstructLeft dx w₁ slopeW₁ j)
  let pR := reconstructPressure γ β φ (cellRightEdge dx j)
    (linearReconstructRight dx w₁ slopeW₁ j)
  let ρL := reconstructDensity γ pL
  let ρR := reconstructDensity γ pR
  let qL := ρL * linearReconstructLeft dx u slopeU j
  let qR := ρR * linearReconstructRight dx u slopeU j
  rusanovMomentumFlux γ ε ρL qL ρR qR

lemma balancePreservingMomentumFluxNeumann_def
    {N : ℕ} (hN : 0 < N) (γ β ε dx : ℝ) (φ : ℝ → ℝ)
    (ρ q slopeW₁ slopeU : ℤ → ℝ) (j : ℤ) :
    balancePreservingMomentumFluxNeumann hN γ β ε dx φ ρ q slopeW₁ slopeU j =
      let w₁Int : Fin N → ℝ := fun i ↦
        (balancePreservingVar γ β φ (cellCenter dx i) (ρ i) (q i / ρ i)).1
      let uInt : Fin N → ℝ := fun i ↦
        (balancePreservingVar γ β φ (cellCenter dx i) (ρ i) (q i / ρ i)).2
      let w₁ : ℤ → ℝ := applyEllipticBC .neumann hN (fun _ ↦ 1) w₁Int
      let u : ℤ → ℝ := applyReflectingBC hN uInt
      let pL := reconstructPressure γ β φ (cellRightEdge dx j)
        (linearReconstructLeft dx w₁ slopeW₁ j)
      let pR := reconstructPressure γ β φ (cellRightEdge dx j)
        (linearReconstructRight dx w₁ slopeW₁ j)
      let ρL := reconstructDensity γ pL
      let ρR := reconstructDensity γ pR
      let qL := ρL * linearReconstructLeft dx u slopeU j
      let qR := ρR * linearReconstructRight dx u slopeU j
      rusanovMomentumFlux γ ε ρL qL ρR qR := rfl

end BalancePreservingFluxes

section PrivateHelpers

private lemma linearReconstructLeft_eq (dx : ℝ) (w slope : ℤ → ℝ) (i : ℤ) :
    linearReconstructLeft dx w slope i = w i + (dx / 2) * slope i := rfl

private lemma linearReconstructRight_eq (dx : ℝ) (w slope : ℤ → ℝ) (i : ℤ) :
    linearReconstructRight dx w slope i = w (i + 1) - (dx / 2) * slope (i + 1) := rfl

private lemma applyEllipticBC_zero
    (bc : EllipticBCKind) {N : ℕ} (hN : 0 < N) {qInt : Fin N → ℝ}
    (hq : ∀ i : Fin N, qInt i = 0) (j : ℤ) :
    applyEllipticBC bc hN (fun _ ↦ 0) qInt j = 0 := by
  cases bc
  · rw [applyEllipticBC_dirichlet]; split_ifs <;> simp [hq]
  · rw [applyEllipticBC_periodic]; exact hq _
  · rw [applyEllipticBC_neumann]; exact hq _

private lemma applyEllipticBC_periodic_of_periodic
    {N : ℕ} (hN : 0 < N) {f : ℤ → ℝ} (hper : ∀ j : ℤ, f (j + N) = f j) (j : ℤ) :
    applyEllipticBC .periodic hN f (fun i : Fin N ↦ f i) j = f j := by
  rw [applyEllipticBC_periodic]
  have hpos : (0 : ℤ) < N := Int.natCast_pos.mpr hN
  have hmod_nn : 0 ≤ j % N := Int.emod_nonneg j hpos.ne'
  have hmod_lt : j % N < N := Int.emod_lt_of_pos j hpos
  let idx : Fin N := ⟨(j % N).toNat, by omega⟩
  have hcast : (idx : ℤ) = j % N := Int.toNat_of_nonneg hmod_nn
  change f (idx : ℤ) = f j
  rw [hcast]
  have hf_mul : ∀ (m : ℤ) (x : ℤ), f (x + (N : ℤ) * m) = f x := by
    intro m
    induction m using Int.induction_on with
    | zero => intro x; simp
    | succ m hm =>
      intro x; rw [show x + (N : ℤ) * ((m : ℤ) + 1) = (x + (N : ℤ) * m) + N by ring, hper, hm]
    | pred m hm =>
      intro x
      have hx : (x + (N : ℤ) * (-(m : ℤ) - 1)) + N = x + (N : ℤ) * (-(m : ℤ)) := by ring
      rw [← hper (x + (N : ℤ) * (-(m : ℤ) - 1)), hx, hm]
  conv_rhs => rw [← Int.emod_add_mul_ediv j N, hf_mul]

private noncomputable def safePotential (γ C₀ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < C₀ - (γ - 1) / γ * φ x then φ x else C₀ * γ / (γ - 1) - 1

private lemma safePotential_pos {γ C₀ : ℝ} (hγ : 1 < γ) (φ : ℝ → ℝ) (x : ℝ) :
    0 < C₀ - (γ - 1) / γ * safePotential γ C₀ φ x := by
  rw [safePotential]; split_ifs with h
  · exact h
  · have hγ0 : γ ≠ 0 := by linarith
    have hγ1 : γ - 1 ≠ 0 := by linarith
    rw [show C₀ - (γ - 1) / γ * (C₀ * γ / (γ - 1) - 1) = (γ - 1) / γ by
      field_simp [hγ0, hγ1]; ring]
    exact div_pos (by linarith) (by linarith)

private lemma safePotential_eq {γ C₀ : ℝ} {φ : ℝ → ℝ} {x : ℝ}
    (hx : 0 < C₀ - (γ - 1) / γ * φ x) : φ x = safePotential γ C₀ φ x := by
  symm; rw [safePotential, ite_eq_left_iff]; exact fun h ↦ False.elim (h hx)

private lemma gravTransformH_congr {γ β : ℝ} {φ φ' : ℝ → ℝ} {x : ℝ} (hx : φ x = φ' x) :
    gravTransformH γ β φ x = gravTransformH γ β φ' x := by
  rw [gravTransformH_def, gravTransformH_def, hx]

private lemma wb_pressure_source_with
    {γ C₀ ε : ℝ} (dt : ℝ) {dx : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    {φ : ℝ → ℝ} {ρ F2 : ℤ → ℝ} {m : ℤ}
    (hbase_m : 0 < C₀ - (γ - 1) / γ * φ (cellCenter dx m))
    (hbase_i0 : 0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx m))
    (hbase_im1 : 0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx (m - 1)))
    (hρ_m : ρ m = (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1)))
    (hF : ∀ j ∈ ({m, m - 1} : Finset ℤ), F2 j =
      rusanovMomentumFlux γ ε
        (reconstructDensity γ (reconstructPressure γ (gravTransformBeta γ C₀) φ
          (cellRightEdge dx j) 1)) 0
        (reconstructDensity γ (reconstructPressure γ (gravTransformBeta γ C₀) φ
          (cellRightEdge dx j) 1)) 0) :
    (dt / dx) * staggeredDiff F2 m +
      (dt / ε ^ 2) * discreteGravSource γ (gravTransformBeta γ C₀) dx φ
        (fun j ↦ isentropicPressure γ (ρ j)) m = 0 := by
  let φ' := safePotential γ C₀ φ
  let β := gravTransformBeta γ C₀
  have hbase'_c : ∀ j : ℤ, 0 < C₀ - (γ - 1) / γ * φ' (cellCenter dx j) :=
    fun j ↦ safePotential_pos hγ φ (cellCenter dx j)
  have hbase'_i : ∀ j : ℤ, 0 < C₀ - (γ - 1) / γ * φ' (cellRightEdge dx j) :=
    fun j ↦ safePotential_pos hγ φ (cellRightEdge dx j)
  have hwb := wb_pressure_source (ε := ε) (dt := dt) hγ hdx hε (slope := fun _ ↦ 0)
    (fun _ ↦ rfl) hbase'_c hbase'_i m
  dsimp only at hwb
  have hw1' : ∀ k : ℤ, (balancePreservingVar γ β φ' (cellCenter dx k)
      ((C₀ - (γ - 1) / γ * φ' (cellCenter dx k)) ^ (1 / (γ - 1))) 0).1 = 1 := fun k ↦
    congrArg Prod.fst (balancePreservingVar_eqDensity_eq hγ (hbase'_c k))
  have hlinL : ∀ j : ℤ, linearReconstructLeft dx (fun k ↦
      (balancePreservingVar γ β φ' (cellCenter dx k)
        ((C₀ - (γ - 1) / γ * φ' (cellCenter dx k)) ^ (1 / (γ - 1))) 0).1)
      (fun _ ↦ 0) j = 1 := fun j ↦ by
    rw [linearReconstructLeft_eq, hw1' j]; simp
  have hlinR : ∀ j : ℤ, linearReconstructRight dx (fun k ↦
      (balancePreservingVar γ β φ' (cellCenter dx k)
        ((C₀ - (γ - 1) / γ * φ' (cellCenter dx k)) ^ (1 / (γ - 1))) 0).1)
      (fun _ ↦ 0) j = 1 := fun j ↦ by
    rw [linearReconstructRight_eq, hw1' (j + 1)]; simp
  have hp_eq (j : ℤ) (hφj : φ (cellRightEdge dx j) = φ' (cellRightEdge dx j)) :
      reconstructPressure γ β φ (cellRightEdge dx j) 1 =
        reconstructPressure γ β φ' (cellRightEdge dx j) 1 := by
    rw [reconstructPressure_def, reconstructPressure_def, gravTransformH_congr hφj]
  have hleft : cellLeftEdge dx m = cellRightEdge dx (m - 1) := by
    rw [cellLeftEdge_def, cellRightEdge_def, Int.cast_sub, Int.cast_one]; ring
  have hS_eq : discreteGravSource γ β dx φ (fun j ↦ isentropicPressure γ (ρ j)) m =
      discreteGravSource γ β dx φ' (fun j ↦ isentropicPressure γ
        ((C₀ - (γ - 1) / γ * φ' (cellCenter dx j)) ^ (1 / (γ - 1)))) m := by
    rw [discreteGravSource_def, discreteGravSource_def, hρ_m, safePotential_eq hbase_m,
      gravTransformH_congr (safePotential_eq hbase_m),
      gravTransformH_congr (safePotential_eq hbase_i0), hleft,
      gravTransformH_congr (safePotential_eq hbase_im1)]
  change (dt / dx) * staggeredDiff F2 m +
      (dt / ε ^ 2) * discreteGravSource γ β dx φ (fun j ↦ isentropicPressure γ (ρ j)) m = 0
  rw [staggeredDiff_def, hF m (by simp), hF (m - 1) (by simp),
    hp_eq m (safePotential_eq hbase_i0), hp_eq (m - 1) (safePotential_eq hbase_im1), hS_eq]
  rw [staggeredDiff_def] at hwb
  rwa [hlinL m, hlinR m, hlinL (m - 1), hlinR (m - 1)] at hwb

private lemma wb_pressure_source_at
    {γ C₀ ε : ℝ} (dt : ℝ) {dx : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    {φ : ℝ → ℝ} {ρ q slopeW₁ slopeU : ℤ → ℝ} {m : ℤ}
    (hbase_center : ∀ k : ℤ, m - 1 ≤ k → k ≤ m + 1 →
      0 < C₀ - (γ - 1) / γ * φ (cellCenter dx k))
    (hbase_iface : ∀ j : ℤ, m - 1 ≤ j → j ≤ m →
      0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (hρ_on : ∀ k : ℤ, m - 1 ≤ k → k ≤ m + 1 →
      ρ k = (C₀ - (γ - 1) / γ * φ (cellCenter dx k)) ^ (1 / (γ - 1)))
    (hq_on : ∀ k : ℤ, m - 1 ≤ k → k ≤ m + 1 → q k = 0)
    (hslopeW₁ : ∀ k : ℤ, m - 1 ≤ k → k ≤ m + 1 → slopeW₁ k = 0)
    (hslopeU : ∀ k : ℤ, m - 1 ≤ k → k ≤ m + 1 → slopeU k = 0) :
    (dt / dx) * staggeredDiff
      (balancePreservingMomentumFlux γ (gravTransformBeta γ C₀) ε dx φ ρ q slopeW₁ slopeU) m +
      (dt / ε ^ 2) * discreteGravSource γ (gravTransformBeta γ C₀) dx φ
        (fun j ↦ isentropicPressure γ (ρ j)) m = 0 := by
  refine wb_pressure_source_with dt hγ hdx hε
    (hbase_center m (by omega) (by omega)) (hbase_iface m (by omega) (by omega))
    (hbase_iface (m - 1) (by omega) (by omega)) (hρ_on m (by omega) (by omega)) fun j hj ↦ ?_
  have hj_rng : m - 1 ≤ j ∧ j ≤ m := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  have hw : ∀ k : ℤ, m - 1 ≤ k → k ≤ m + 1 →
      (balancePreservingVar γ (gravTransformBeta γ C₀) φ (cellCenter dx k)
        (ρ k) (q k / ρ k)).1 = 1 := fun k hk1 hk2 ↦ by
    rw [hρ_on k hk1 hk2, hq_on k hk1 hk2, zero_div]
    exact congrArg Prod.fst (balancePreservingVar_eqDensity_eq hγ (hbase_center k hk1 hk2))
  rw [balancePreservingMomentumFlux_def]; dsimp only
  rw [linearReconstructLeft_eq, linearReconstructRight_eq, linearReconstructLeft_eq,
    linearReconstructRight_eq, hw j hj_rng.1 (by omega), hw (j + 1) (by omega) (by omega),
    hslopeW₁ j hj_rng.1 (by omega), hslopeW₁ (j + 1) (by omega) (by omega),
    hslopeU j hj_rng.1 (by omega), hslopeU (j + 1) (by omega) (by omega)]
  simp [balancePreservingVar_snd, hq_on j hj_rng.1 (by omega),
    hq_on (j + 1) (by omega) (by omega)]

private lemma wb_pressure_source_neumann_on
    {N : ℕ} (hN : 0 < N) {γ C₀ ε : ℝ} (dt : ℝ) {dx : ℝ}
    (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    {φ : ℝ → ℝ} {ρ q slopeW₁ slopeU : ℤ → ℝ}
    (hbase_center : ∀ i : Fin N, 0 < C₀ - (γ - 1) / γ * φ (cellCenter dx i))
    (hbase_iface : ∀ j ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) - 1),
      0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (hρ_int : ∀ i : Fin N,
      ρ i = (C₀ - (γ - 1) / γ * φ (cellCenter dx i)) ^ (1 / (γ - 1)))
    (hq_int : ∀ i : Fin N, q i = 0)
    (hslopeW₁ : ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), slopeW₁ j = 0)
    (hslopeU : ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), slopeU j = 0)
    (i : Fin N) :
    (dt / dx) * staggeredDiff
      (balancePreservingMomentumFluxNeumann hN γ (gravTransformBeta γ C₀) ε dx φ ρ q
        slopeW₁ slopeU) i +
      (dt / ε ^ 2) * discreteGravSource γ (gravTransformBeta γ C₀) dx φ
        (fun j ↦ isentropicPressure γ (ρ j)) i = 0 := by
  refine wb_pressure_source_with dt hγ hdx hε (hbase_center i)
    (hbase_iface i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (hbase_iface ((i : ℤ) - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    (hρ_int i) fun j hj ↦ ?_
  have hj_rng : -1 ≤ j ∧ j ≤ (N : ℤ) - 1 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  have hw_neumann : ∀ m : ℤ,
      applyEllipticBC .neumann hN (fun _ ↦ 1) (fun k : Fin N ↦ (balancePreservingVar γ
        (gravTransformBeta γ C₀) φ (cellCenter dx k) (ρ k) (q k / ρ k)).1) m = 1 := fun m ↦ by
    rw [applyEllipticBC_neumann, hρ_int _, hq_int _, zero_div]
    exact congrArg Prod.fst (balancePreservingVar_eqDensity_eq hγ (hbase_center _))
  have hu_refl : ∀ m : ℤ,
      applyReflectingBC hN (fun k : Fin N ↦ (balancePreservingVar γ (gravTransformBeta γ C₀) φ
        (cellCenter dx k) (ρ k) (q k / ρ k)).2) m = 0 := fun m ↦
    applyReflectingBC_eq_zero hN (fun k ↦ by simp [balancePreservingVar_snd, hq_int k]) m
  rw [balancePreservingMomentumFluxNeumann_def]; dsimp only
  rw [linearReconstructLeft_eq, linearReconstructRight_eq, linearReconstructLeft_eq,
    linearReconstructRight_eq, hw_neumann j, hw_neumann (j + 1), hu_refl j, hu_refl (j + 1),
    hslopeW₁ j (Finset.mem_Icc.mpr ⟨hj_rng.1, by omega⟩),
    hslopeW₁ (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
    hslopeU j (Finset.mem_Icc.mpr ⟨hj_rng.1, by omega⟩),
    hslopeU (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
  simp

private lemma wb_density_source_on
    (dt : ℝ) {dx : ℝ} (hdx : dx ≠ 0) {ρeq ρ : ℤ → ℝ} {m : ℤ}
    (hm : ρ m = ρeq m) (hp1 : ρ (m + 1) = ρeq (m + 1)) (hm1 : ρ (m - 1) = ρeq (m - 1))
    (hρeq_ne : ρeq m ≠ 0) :
    (dt / dx) * staggeredDiff (centralDensityFlux ρ) m -
      dt * discretePenalizationSource dx ρeq ρ m = 0 := by
  let ρ' : ℤ → ℝ := fun j ↦ if j = m ∨ j = m + 1 ∨ j = m - 1 then ρ j else ρeq j
  have hρ'_eq : ∀ j, ρ' j = ρeq j := fun j ↦ by
    dsimp only [ρ']; split_ifs with h
    · rcases h with rfl | rfl | rfl <;> assumption
    · rfl
  have hwb := wb_density_source (dt := dt) hdx hρ'_eq hρeq_ne
  have hm0 : ρ' m = ρ m := by
    dsimp only [ρ']; rw [ite_eq_left_iff]; exact fun h ↦ False.elim (h (Or.inl rfl))
  have hp1' : ρ' (m + 1) = ρ (m + 1) := by
    dsimp only [ρ']; rw [ite_eq_left_iff]; exact fun h ↦ False.elim (h (Or.inr (Or.inl rfl)))
  have hm1' : ρ' (m - 1) = ρ (m - 1) := by
    dsimp only [ρ']; rw [ite_eq_left_iff]; exact fun h ↦ False.elim (h (Or.inr (Or.inr rfl)))
  rw [staggeredDiff_centralDensityFlux, hp1', hm1', ← staggeredDiff_centralDensityFlux] at hwb
  rwa [discretePenalizationSource_def, hm0, ← discretePenalizationSource_def] at hwb

private lemma explicitMomentum_eq_zero_at
    {s : ℕ} (T : IMEXButcherTableau (s + 1)) {γ β ε dt dx : ℝ} (hdx : dx ≠ 0)
    (φ : ℝ → ℝ) (ρeq qₙ : ℤ → ℝ) (ρStg F2Stg : Fin (s + 1) → ℤ → ℝ)
    (k : Fin (s + 1)) (m : ℤ) (hqn : qₙ m = 0) (hρeq_ne : ρeq m ≠ 0)
    (hpres : ∀ ℓ < k, (dt / dx) * staggeredDiff (F2Stg ℓ) m +
      (dt / ε ^ 2) * discreteGravSource γ β dx φ
        (fun r ↦ isentropicPressure γ (ρStg ℓ r)) m = 0)
    (hρ_prev : ∀ ℓ < k,
      ρStg ℓ m = ρeq m ∧ ρStg ℓ (m + 1) = ρeq (m + 1) ∧ ρStg ℓ (m - 1) = ρeq (m - 1)) :
    fullyDiscreteExplicitMomentum T γ β ε dt dx (dt / dx) φ ρeq qₙ
      ρStg F2Stg k m = 0 := by
  rw [fullyDiscreteExplicitMomentum_def]; dsimp only; rw [hqn, zero_sub]
  have hsum1 : ∑ ℓ ∈ Finset.univ.filter (· < k), T.explicit.matrix k ℓ *
      ((dt / dx) * (staggeredDiff (F2Stg ℓ) m -
          staggeredDiff (centralDensityFlux (ρStg ℓ)) m / ε ^ 2) +
        (dt / ε ^ 2) *
          (discreteGravSource γ β dx φ (fun r ↦ isentropicPressure γ (ρStg ℓ r)) m +
            discretePenalizationSource dx ρeq (ρStg ℓ) m)) = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hℓ_lt : ℓ < k := (Finset.mem_filter.mp hℓ).2
    have hρℓ := hρ_prev ℓ hℓ_lt
    have hdens := wb_density_source_on dt hdx hρℓ.1 hρℓ.2.1 hρℓ.2.2 hρeq_ne
    have hcomb :
        (dt / dx) * (staggeredDiff (F2Stg ℓ) m -
            staggeredDiff (centralDensityFlux (ρStg ℓ)) m / ε ^ 2) +
          (dt / ε ^ 2) *
            (discreteGravSource γ β dx φ (fun r ↦ isentropicPressure γ (ρStg ℓ r)) m +
              discretePenalizationSource dx ρeq (ρStg ℓ) m) =
        ((dt / dx) * staggeredDiff (F2Stg ℓ) m + (dt / ε ^ 2) *
            discreteGravSource γ β dx φ (fun r ↦ isentropicPressure γ (ρStg ℓ r)) m) -
          ((dt / dx) * staggeredDiff (centralDensityFlux (ρStg ℓ)) m -
            dt * discretePenalizationSource dx ρeq (ρStg ℓ) m) / ε ^ 2 := by ring
    rw [hcomb, hpres ℓ hℓ_lt, hdens, zero_div, sub_zero, mul_zero]
  have hsum2 : ∑ ℓ ∈ Finset.univ.filter (· < k), (T.implicit.matrix k ℓ / ε ^ 2) *
      ((dt / dx) * staggeredDiff (centralDensityFlux (ρStg ℓ)) m -
        dt * discretePenalizationSource dx ρeq (ρStg ℓ) m) = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hρℓ := hρ_prev ℓ (Finset.mem_filter.mp hℓ).2
    rw [wb_density_source_on dt hdx hρℓ.1 hρℓ.2.1 hρℓ.2.2 hρeq_ne, mul_zero]
  rw [hsum1, hsum2, sub_zero, neg_zero]

private lemma explicitDensity_eq_at
    {s : ℕ} (T : IMEXButcherTableau (s + 1)) (νx₁ : ℝ)
    (ρₙ : ℤ → ℝ) (qStg : Fin (s + 1) → ℤ → ℝ) (k : Fin (s + 1)) (m : ℤ) {val : ℝ}
    (hρn : ρₙ m = val) (hq_prev : ∀ ℓ < k, qStg ℓ (m + 1) = 0 ∧ qStg ℓ (m - 1) = 0) :
    fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k m = val := by
  rw [fullyDiscreteExplicitDensity_def, hρn]
  have hsum0 : ∑ ℓ ∈ Finset.univ.filter (· < k),
      T.implicit.matrix k ℓ * νx₁ * staggeredDiff (centralMassFlux (qStg ℓ)) m = 0 := by
    refine Finset.sum_eq_zero fun ℓ hℓ ↦ ?_
    have hqℓ := hq_prev ℓ (Finset.mem_filter.mp hℓ).2
    rw [staggeredDiff_centralMassFlux, hqℓ.1, hqℓ.2]; ring
  rw [hsum0, sub_zero]

private lemma isFullyDiscreteIMEXFV_to_reformulated_on
    {s N : ℕ} (T : IMEXButcherTableau (s + 1)) (γ β ε dt dx νx₁ : ℝ)
    (φ : ℝ → ℝ) (ρeq ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ) (ρStg qStg F2Stg : Fin (s + 1) → ℤ → ℝ)
    (hscheme : ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ),
      IsFullyDiscreteIMEXFV T γ β ε dt dx νx₁ φ ρeq ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg j)
    (i : Fin N) :
    IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx νx₁ φ ρeq ρₙ qₙ ρₙ₁ qₙ₁
      ρStg qStg F2Stg i := by
  have hi := isFullyDiscreteIMEXFV_iff.mp (hscheme i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hip1 := isFullyDiscreteIMEXFV_iff.mp
    (hscheme ((i : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have him1 := isFullyDiscreteIMEXFV_iff.mp
    (hscheme ((i : ℤ) - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  rw [isFullyDiscreteReformulatedIMEXFV_iff]
  refine ⟨fun k ↦ ⟨?_, (hi.1 k).2⟩, hi.2.1, hi.2.2⟩
  let a := T.implicit.matrix k k
  let ρHat := fullyDiscreteExplicitDensity T νx₁ ρₙ qStg k i
  let qHat := fun j ↦
    fullyDiscreteExplicitMomentum T γ β ε dt dx νx₁ φ ρeq qₙ ρStg F2Stg k j
  let spen := fun j ↦ discretePenalizationSource dx ρeq (ρStg k) j
  have h1 : ((i : ℤ) + 1) - 1 = (i : ℤ) := by ring
  have h2 : ((i : ℤ) - 1) + 1 = (i : ℤ) := by ring
  have hdiff_id :
      -(νx₁ ^ 2 * a ^ 2 / ε ^ 2) * centeredCellDiff (centeredCellDiff (ρStg k)) i +
        (νx₁ * dt * a ^ 2 / ε ^ 2) * centeredCellDiff spen i + ρStg k i -
        (ρHat - a * νx₁ * staggeredDiff (centralMassFlux qHat) i) =
      ρStg k i - (ρHat - a * νx₁ * staggeredDiff (centralMassFlux (qStg k)) i) := by
    rw [centeredCellDiff_def, centeredCellDiff_def, centeredCellDiff_def, centeredCellDiff_def,
      staggeredDiff_centralMassFlux, staggeredDiff_centralMassFlux, (hip1.1 k).2,
      (him1.1 k).2, staggeredDiff_centralDensityFlux, staggeredDiff_centralDensityFlux, h1, h2]
    ring
  rw [discreteEllipticLHS_def]
  have h0 : ρStg k i - (ρHat - a * νx₁ * staggeredDiff (centralMassFlux (qStg k)) i) = 0 :=
    sub_eq_zero.mpr (hi.1 k).1
  rw [← hdiff_id] at h0; exact sub_eq_zero.mp h0

private lemma minAbsDerivSelector_forwardDiff_backwardDiff_eq_const_on
    {dx c : ℝ} {f : ℤ → ℝ} {j : ℤ}
    (hm1 : f (j - 1) = c) (h0 : f j = c) (hp1 : f (j + 1) = c) :
    minAbsDerivSelector (forwardDiff dx f j) (backwardDiff dx f j) = 0 := by
  have hf : forwardDiff dx f j = forwardDiff dx (fun _ ↦ c) j := by
    rw [forwardDiff_def, forwardDiff_def, hp1, h0]
  have hb : backwardDiff dx f j = backwardDiff dx (fun _ ↦ c) j := by
    rw [backwardDiff_def, backwardDiff_def, h0, hm1]
  rw [hf, hb]
  exact minAbsDerivSelector_forwardDiff_backwardDiff_const dx c j

private lemma dp2a2Tableau_implicit_diag (β : ℝ) (k : Fin 4) :
    (dp2a2Tableau β).implicit.matrix k k = β := by
  fin_cases k <;> rfl

private lemma wb_reformulated_core
    {s N : ℕ} (hN : 0 < N) (bc : EllipticBCKind)
    (T : IMEXButcherTableau (s + 1))
    {ε dt dx : ℝ} (hdx : dx ≠ 0)
    (ρeq ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStgInt : Fin (s + 1) → Fin N → ℝ)
    (ρStg qStg : Fin (s + 1) → ℤ → ℝ)
    (hρeq_ne : ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), ρeq j ≠ 0)
    (hbc_eq : ∀ j : ℤ, applyEllipticBC bc hN ρeq (fun i : Fin N ↦ ρeq i) j = ρeq j)
    (huniq : ∀ (k : Fin (s + 1)) (ρ₁ ρ₂ : Fin N → ℝ),
      (∀ i : Fin N,
        discreteEllipticLHS ε dt dx (dt / dx) (T.implicit.matrix k k) ρeq
          (applyEllipticBC bc hN ρeq ρ₁) i =
        discreteEllipticLHS ε dt dx (dt / dx) (T.implicit.matrix k k) ρeq
          (applyEllipticBC bc hN ρeq ρ₂) i) →
      ρ₁ = ρ₂)
    (hρStg_bc : ∀ k : Fin (s + 1), ρStg k = applyEllipticBC bc hN ρeq (ρStgInt k))
    (hρ_stage_lhs : ∀ (k : Fin (s + 1)) (i : Fin N),
      (∀ ℓ < k, ∀ j : ℤ, ρStg ℓ j = ρeq j ∧ qStg ℓ j = 0) →
      discreteEllipticLHS ε dt dx (dt / dx) (T.implicit.matrix k k) ρeq
        (applyEllipticBC bc hN ρeq (ρStgInt k)) i = ρeq i)
    (hq_stage : ∀ k : Fin (s + 1),
      (∀ ℓ < k, ∀ j : ℤ, ρStg ℓ j = ρeq j ∧ qStg ℓ j = 0) →
      (∀ j : ℤ, ρStg k j = ρeq j) →
      ∀ j : ℤ, qStg k j = 0)
    (hgsa : (∀ j : ℤ, ρStg (Fin.last s) j = ρeq j ∧ qStg (Fin.last s) j = 0) →
      ∀ j : ℤ, ρₙ₁ j = ρeq j ∧ qₙ₁ j = 0) :
    (∀ (k : Fin (s + 1)) (j : ℤ), ρStg k j = ρeq j ∧ qStg k j = 0) ∧
    (∀ j : ℤ, ρₙ₁ j = ρeq j ∧ qₙ₁ j = 0) := by
  have hstage : ∀ (n : ℕ) (hn : n < s + 1),
      let k : Fin (s + 1) := ⟨n, hn⟩
      ∀ j : ℤ, ρStg k j = ρeq j ∧ qStg k j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      let k : Fin (s + 1) := ⟨n, hn⟩
      have ih' : ∀ ℓ < k, ∀ j : ℤ, ρStg ℓ j = ρeq j ∧ qStg ℓ j = 0 :=
        fun ℓ hℓ ↦ ih ℓ.1 hℓ ℓ.2
      have hell_eq : ∀ i : Fin N,
          discreteEllipticLHS ε dt dx (dt / dx) (T.implicit.matrix k k) ρeq
            (applyEllipticBC bc hN ρeq (ρStgInt k)) i =
          discreteEllipticLHS ε dt dx (dt / dx) (T.implicit.matrix k k) ρeq
            (applyEllipticBC bc hN ρeq (fun m : Fin N ↦ ρeq m)) i := by
        intro i
        rw [hρ_stage_lhs k i ih',
          show applyEllipticBC bc hN ρeq (fun m : Fin N ↦ ρeq m) = ρeq from funext hbc_eq]
        exact (wb_elliptic_existence hdx
          (hρeq_ne ((i : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (hρeq_ne ((i : ℤ) - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))).symm
      have hρInt_eq : ρStgInt k = fun m : Fin N ↦ ρeq m :=
        huniq k (ρStgInt k) (fun m : Fin N ↦ ρeq m) hell_eq
      have hρ_all : ∀ j : ℤ, ρStg k j = ρeq j := fun j ↦ by
        rw [hρStg_bc k, hρInt_eq]; exact hbc_eq j
      exact fun j ↦ ⟨hρ_all j, hq_stage k ih' hρ_all j⟩
  have hstages : ∀ (k : Fin (s + 1)) (j : ℤ), ρStg k j = ρeq j ∧ qStg k j = 0 :=
    fun k j ↦ hstage k.1 k.2 j
  exact ⟨hstages, hgsa (hstages (Fin.last s))⟩

private lemma wb_reformulated_scheme_aux
    {s N : ℕ} (hN : 0 < N) (bc bcQ : EllipticBCKind) (T : IMEXButcherTableau (s + 1))
    {γ dt dx ε C₀ : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    (φ : ℝ → ℝ) (ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStgInt qStgInt : Fin (s + 1) → Fin N → ℝ)
    (ρStg qStg slopeW₁ slopeU : Fin (s + 1) → ℤ → ℝ)
    (hbase_center : ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j))
    (hbase_iface : ∀ j ∈ Finset.Icc (-2 : ℤ) (N : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (hbc_eq : ∀ j : ℤ,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      applyEllipticBC bc hN ρeqRaw (fun i : Fin N ↦ ρeqRaw i) j = ρeqRaw j)
    (huniq : ∀ (k : Fin (s + 1)) (ρ₁ ρ₂ : Fin N → ℝ),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      (∀ i : Fin N,
        discreteEllipticLHS ε dt dx (dt / dx) (T.implicit.matrix k k) ρeqRaw
          (applyEllipticBC bc hN ρeqRaw ρ₁) i =
        discreteEllipticLHS ε dt dx (dt / dx) (T.implicit.matrix k k) ρeqRaw
          (applyEllipticBC bc hN ρeqRaw ρ₂) i) →
      ρ₁ = ρ₂)
    (hslope_of_eq : ∀ ℓ : Fin (s + 1),
      (∀ j : ℤ, ρStg ℓ j =
        (C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ^ (1 / (γ - 1)) ∧ qStg ℓ j = 0) →
      ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), slopeW₁ ℓ j = 0 ∧ slopeU ℓ j = 0)
    (hinit_ρ : ∀ i : Fin N,
      ρₙ i = (C₀ - (γ - 1) / γ * φ (cellCenter dx i)) ^ (1 / (γ - 1)))
    (hinit_q : ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), qₙ j = 0)
    (hρStg_bc : ∀ k : Fin (s + 1),
      ρStg k = applyEllipticBC bc hN
        (fun m ↦ (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) (ρStgInt k))
    (hqStg_bc : ∀ k : Fin (s + 1), qStg k = applyEllipticBC bcQ hN (fun _ ↦ 0) (qStgInt k))
    (hscheme : ∀ i : Fin N,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let β := gravTransformBeta γ C₀
      let F2Stg : Fin (s + 1) → ℤ → ℝ := fun k j ↦
        balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) j
      IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx (dt / dx) φ
        ρeqRaw ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg i)
    (hgsa_ρ : ρₙ₁ = ρStg (Fin.last s)) (hgsa_q : qₙ₁ = qStg (Fin.last s)) :
    let ρeqRaw : ℤ → ℝ := fun m ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
    (∀ (k : Fin (s + 1)) (j : ℤ), ρStg k j = ρeqRaw j ∧ qStg k j = 0) ∧
    (∀ j : ℤ, ρₙ₁ j = ρeqRaw j ∧ qₙ₁ j = 0) := by
  dsimp only
  let ρeqRaw : ℤ → ℝ := fun m ↦
    (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
  let β := gravTransformBeta γ C₀
  let F2Stg : Fin (s + 1) → ℤ → ℝ := fun k j ↦
    balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) j
  have hρeq_ne : ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), ρeqRaw j ≠ 0 := fun j hj ↦
    (Real.rpow_pos_of_pos (hbase_center j hj) _).ne'
  have hqHat : ∀ (k : Fin (s + 1)),
      (∀ ℓ < k, ∀ j : ℤ, ρStg ℓ j = ρeqRaw j ∧ qStg ℓ j = 0) →
      ∀ m ∈ Finset.Icc (-1 : ℤ) (N : ℤ),
      fullyDiscreteExplicitMomentum T γ β ε dt dx (dt / dx) φ ρeqRaw qₙ
        ρStg F2Stg k m = 0 := fun k ih' m hm ↦ by
    have hm' := Finset.mem_Icc.mp hm
    exact explicitMomentum_eq_zero_at T hdx φ ρeqRaw qₙ ρStg F2Stg k m (hinit_q m hm)
      (hρeq_ne m (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
      (fun ℓ hℓ ↦ wb_pressure_source_at dt hγ hdx hε
        (fun r hr1 hr2 ↦ hbase_center r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (fun r hr1 hr2 ↦ hbase_iface r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (fun r _ _ ↦ (ih' ℓ hℓ r).1) (fun r _ _ ↦ (ih' ℓ hℓ r).2)
        (fun r hr1 hr2 ↦
          (hslope_of_eq ℓ (ih' ℓ hℓ) r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).1)
        (fun r hr1 hr2 ↦
          (hslope_of_eq ℓ (ih' ℓ hℓ) r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).2))
      (fun ℓ hℓ ↦ ⟨(ih' ℓ hℓ m).1, (ih' ℓ hℓ (m + 1)).1, (ih' ℓ hℓ (m - 1)).1⟩)
  refine wb_reformulated_core hN bc T hdx ρeqRaw ρₙ₁ qₙ₁ ρStgInt ρStg qStg hρeq_ne
    hbc_eq huniq hρStg_bc ?_ ?_ (fun h j ↦ by rw [hgsa_ρ, hgsa_q]; exact h j)
  · intro k i ih'
    have hsi := (isFullyDiscreteReformulatedIMEXFV_iff.mp (hscheme i)).1 k
    dsimp only at hsi
    have hρHat := explicitDensity_eq_at T (dt / dx) ρₙ qStg k i (hinit_ρ i)
      (fun ℓ hℓ ↦ ⟨(ih' ℓ hℓ ((i : ℤ) + 1)).2, (ih' ℓ hℓ ((i : ℤ) - 1)).2⟩)
    rw [← hρStg_bc k, hsi.1, hρHat, staggeredDiff_centralMassFlux,
      hqHat k ih' ((i : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
      hqHat k ih' ((i : ℤ) - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    ring
  · intro k ih' hρ_all j
    rw [hqStg_bc k]
    refine applyEllipticBC_zero bcQ hN (fun i ↦ ?_) j
    have hsi := (isFullyDiscreteReformulatedIMEXFV_iff.mp (hscheme i)).1 k
    dsimp only at hsi
    have hdens := wb_density_source_on dt hdx (m := i)
      (hρ_all i) (hρ_all ((i : ℤ) + 1)) (hρ_all ((i : ℤ) - 1))
      (hρeq_ne i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
    have hqi : qStg k i = 0 := by
      rw [hsi.2, hqHat k ih' i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
        hdens, mul_zero, sub_zero]
    rw [hqStg_bc k, applyEllipticBC_interior] at hqi
    exact hqi

end PrivateHelpers

section WellBalancedTheorems

/-- Proposition in Section 4.4, reformulated elliptic scheme:
for any boundary condition `bc : EllipticBCKind` preserving the hydrostatic equilibrium profile
`ρeqRaw` (`hbc_eq`), strict row diagonal dominance (`hdom`), zero-slope balance-preserving
reconstruction (`hslopeW₁`, `hslopeU`), and equilibrium initial data `(ρeqRaw, 0)`, every stage
solution `(ρStg k, qStg k)` of `IsFullyDiscreteReformulatedIMEXFV` on interior cells `Fin N`
coincides with `(ρeqRaw, 0)` across all stages `k` and cells `j : ℤ`, hence `(ρₙ₁, qₙ₁) =
(ρeqRaw, 0)`. -/
theorem fullyDiscrete_wellBalanced_reformulated
    {s N : ℕ} (hN : 0 < N) (bc bcQ : EllipticBCKind) (T : IMEXButcherTableau (s + 1))
    {γ dt dx ε C₀ : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    (φ : ℝ → ℝ) (ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStgInt qStgInt : Fin (s + 1) → Fin N → ℝ)
    (ρStg qStg slopeW₁ slopeU : Fin (s + 1) → ℤ → ℝ)
    (hbase_center : ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j))
    (hbase_iface : ∀ j ∈ Finset.Icc (-2 : ℤ) (N : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (hbc_eq : ∀ j : ℤ,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      applyEllipticBC bc hN ρeqRaw (fun i : Fin N ↦ ρeqRaw i) j = ρeqRaw j)
    (hdom : ∀ (k : Fin (s + 1)) (i : Fin N),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let α := (dt / dx) ^ 2 * (T.implicit.matrix k k) ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun j ↦ (ρeqRaw (j + 1) - ρeqRaw (j - 1)) / (2 * ρeqRaw j)
      (α / 2) * (|B ((i : ℤ) + 1)| + |B ((i : ℤ) - 1)|) < 1)
    (hslopeW₁ : ∀ (k : Fin (s + 1)), ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), slopeW₁ k j = 0)
    (hslopeU : ∀ (k : Fin (s + 1)), ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), slopeU k j = 0)
    (hinit_ρ : ∀ i : Fin N,
      ρₙ i = (C₀ - (γ - 1) / γ * φ (cellCenter dx i)) ^ (1 / (γ - 1)))
    (hinit_q : ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), qₙ j = 0)
    (hρStg_bc : ∀ k : Fin (s + 1),
      ρStg k = applyEllipticBC bc hN
        (fun m ↦ (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) (ρStgInt k))
    (hqStg_bc : ∀ k : Fin (s + 1), qStg k = applyEllipticBC bcQ hN (fun _ ↦ 0) (qStgInt k))
    (hscheme : ∀ i : Fin N,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let β := gravTransformBeta γ C₀
      let F2Stg : Fin (s + 1) → ℤ → ℝ := fun k j ↦
        balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) j
      IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx (dt / dx) φ
        ρeqRaw ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg i)
    (hgsa_ρ : ρₙ₁ = ρStg (Fin.last s)) (hgsa_q : qₙ₁ = qStg (Fin.last s)) :
    let ρeqRaw : ℤ → ℝ := fun m ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
    (∀ (k : Fin (s + 1)) (j : ℤ), ρStg k j = ρeqRaw j ∧ qStg k j = 0) ∧
    (∀ j : ℤ, ρₙ₁ j = ρeqRaw j ∧ qₙ₁ j = 0) :=
  wb_reformulated_scheme_aux hN bc bcQ T hγ hdx hε φ ρₙ qₙ ρₙ₁ qₙ₁ ρStgInt qStgInt
    ρStg qStg slopeW₁ slopeU hbase_center hbase_iface hbc_eq
    (fun k ρ₁ ρ₂ hell ↦ wb_elliptic_unique_of_strictRowDiagDominant bc hN hdx _ _ ρ₁ ρ₂
      (hdom k) hell)
    (fun ℓ _ j hj ↦ ⟨hslopeW₁ ℓ j hj, hslopeU ℓ j hj⟩)
    hinit_ρ hinit_q hρStg_bc hqStg_bc hscheme hgsa_ρ hgsa_q

/-- Proposition in Section 4.4, coupled mass-momentum scheme:
starting from `IsFullyDiscreteIMEXFV` on cells `Finset.Icc (-1 : ℤ) N`, every stage profile and
final GSA state preserves the hydrostatic equilibrium `(ρeqRaw, 0)`. -/
theorem fullyDiscrete_wellBalanced
    {s N : ℕ} (hN : 0 < N) (bc bcQ : EllipticBCKind) (T : IMEXButcherTableau (s + 1))
    {γ dt dx ε C₀ : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    (φ : ℝ → ℝ) (ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStgInt qStgInt : Fin (s + 1) → Fin N → ℝ)
    (ρStg qStg slopeW₁ slopeU : Fin (s + 1) → ℤ → ℝ)
    (hbase_center : ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j))
    (hbase_iface : ∀ j ∈ Finset.Icc (-2 : ℤ) (N : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (hbc_eq : ∀ j : ℤ,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      applyEllipticBC bc hN ρeqRaw (fun i : Fin N ↦ ρeqRaw i) j = ρeqRaw j)
    (hdom : ∀ (k : Fin (s + 1)) (i : Fin N),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let α := (dt / dx) ^ 2 * (T.implicit.matrix k k) ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun j ↦ (ρeqRaw (j + 1) - ρeqRaw (j - 1)) / (2 * ρeqRaw j)
      (α / 2) * (|B ((i : ℤ) + 1)| + |B ((i : ℤ) - 1)|) < 1)
    (hslopeW₁ : ∀ (k : Fin (s + 1)), ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), slopeW₁ k j = 0)
    (hslopeU : ∀ (k : Fin (s + 1)), ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), slopeU k j = 0)
    (hinit_ρ : ∀ i : Fin N,
      ρₙ i = (C₀ - (γ - 1) / γ * φ (cellCenter dx i)) ^ (1 / (γ - 1)))
    (hinit_q : ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), qₙ j = 0)
    (hρStg_bc : ∀ k : Fin (s + 1),
      ρStg k = applyEllipticBC bc hN
        (fun m ↦ (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) (ρStgInt k))
    (hqStg_bc : ∀ k : Fin (s + 1), qStg k = applyEllipticBC bcQ hN (fun _ ↦ 0) (qStgInt k))
    (hscheme : ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let β := gravTransformBeta γ C₀
      let F2Stg : Fin (s + 1) → ℤ → ℝ := fun k m ↦
        balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) m
      IsFullyDiscreteIMEXFV T γ β ε dt dx (dt / dx) φ
        ρeqRaw ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg j)
    (hgsa_ρ : ρₙ₁ = ρStg (Fin.last s)) (hgsa_q : qₙ₁ = qStg (Fin.last s)) :
    let ρeqRaw : ℤ → ℝ := fun m ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
    (∀ (k : Fin (s + 1)) (j : ℤ), ρStg k j = ρeqRaw j ∧ qStg k j = 0) ∧
    (∀ j : ℤ, ρₙ₁ j = ρeqRaw j ∧ qₙ₁ j = 0) :=
  fullyDiscrete_wellBalanced_reformulated hN bc bcQ T hγ hdx hε φ ρₙ qₙ ρₙ₁ qₙ₁
    ρStgInt qStgInt ρStg qStg slopeW₁ slopeU hbase_center hbase_iface hbc_eq hdom
    hslopeW₁ hslopeU hinit_ρ hinit_q hρStg_bc hqStg_bc
    (fun i ↦ isFullyDiscreteIMEXFV_to_reformulated_on T γ (gravTransformBeta γ C₀) ε dt dx
      (dt / dx) φ _ ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg _ hscheme i)
    hgsa_ρ hgsa_q

/-- Global-$\mathbb{Z}$ variant of `fullyDiscrete_wellBalanced` directly invoking
`isFullyDiscreteIMEXFV_iff_reformulated` when `IsFullyDiscreteIMEXFV` and the momentum recovery
step hold at every cell $j \in \mathbb{Z}$. -/
theorem fullyDiscrete_wellBalanced_global
    {s N : ℕ} (hN : 0 < N) (bc : EllipticBCKind) (T : IMEXButcherTableau (s + 1))
    {γ dt dx ε C₀ : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    (φ : ℝ → ℝ) (ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStgInt : Fin (s + 1) → Fin N → ℝ)
    (ρStg qStg slopeW₁ slopeU : Fin (s + 1) → ℤ → ℝ)
    (hbase_center : ∀ j : ℤ, 0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j))
    (hbase_iface : ∀ j : ℤ, 0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (hbc_eq : ∀ j : ℤ,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      applyEllipticBC bc hN ρeqRaw (fun i : Fin N ↦ ρeqRaw i) j = ρeqRaw j)
    (hdom : ∀ (k : Fin (s + 1)) (i : Fin N),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let α := (dt / dx) ^ 2 * (T.implicit.matrix k k) ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun j ↦ (ρeqRaw (j + 1) - ρeqRaw (j - 1)) / (2 * ρeqRaw j)
      (α / 2) * (|B ((i : ℤ) + 1)| + |B ((i : ℤ) - 1)|) < 1)
    (hslopeW₁ : ∀ (k : Fin (s + 1)) (j : ℤ), slopeW₁ k j = 0)
    (hslopeU : ∀ (k : Fin (s + 1)) (j : ℤ), slopeU k j = 0)
    (hinit_ρ : ∀ j : ℤ,
      ρₙ j = (C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ^ (1 / (γ - 1)))
    (hinit_q : ∀ j : ℤ, qₙ j = 0)
    (hρStg_bc : ∀ k : Fin (s + 1),
      ρStg k = applyEllipticBC bc hN
        (fun m ↦ (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) (ρStgInt k))
    (hscheme : ∀ j : ℤ,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let β := gravTransformBeta γ C₀
      let F2Stg : Fin (s + 1) → ℤ → ℝ := fun k m ↦
        balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) m
      IsFullyDiscreteIMEXFV T γ β ε dt dx (dt / dx) φ
        ρeqRaw ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg j) :
    let ρeqRaw : ℤ → ℝ := fun m ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
    (∀ (k : Fin (s + 1)) (j : ℤ), ρStg k j = ρeqRaw j ∧ qStg k j = 0) ∧
    (∀ j : ℤ, ρₙ₁ j = ρeqRaw j ∧ qₙ₁ j = 0) := by
  dsimp only
  let ρeqRaw : ℤ → ℝ := fun m ↦
    (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
  let β := gravTransformBeta γ C₀
  let F2Stg : Fin (s + 1) → ℤ → ℝ := fun k m ↦
    balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) m
  have href := (isFullyDiscreteIMEXFV_iff_reformulated T γ β ε dt dx (dt / dx) φ
    ρeqRaw ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg).mp hscheme
  have hρeq_ne : ∀ j : ℤ, ρeqRaw j ≠ 0 :=
    fun j ↦ (Real.rpow_pos_of_pos (hbase_center j) _).ne'
  have hqHat : ∀ (k : Fin (s + 1)),
      (∀ ℓ < k, ∀ j : ℤ, ρStg ℓ j = ρeqRaw j ∧ qStg ℓ j = 0) →
      ∀ j : ℤ, fullyDiscreteExplicitMomentum T γ β ε dt dx (dt / dx) φ ρeqRaw qₙ
        ρStg F2Stg k j = 0 := fun k ih' j ↦
    explicitMomentum_eq_zero_at T hdx φ ρeqRaw qₙ ρStg F2Stg k j (hinit_q j) (hρeq_ne j)
      (fun ℓ hℓ ↦ wb_pressure_source_at dt hγ hdx hε
        (fun r _ _ ↦ hbase_center r) (fun r _ _ ↦ hbase_iface r)
        (fun r _ _ ↦ (ih' ℓ hℓ r).1) (fun r _ _ ↦ (ih' ℓ hℓ r).2)
        (fun r _ _ ↦ hslopeW₁ ℓ r) (fun r _ _ ↦ hslopeU ℓ r))
      (fun ℓ hℓ ↦ ⟨(ih' ℓ hℓ j).1, (ih' ℓ hℓ (j + 1)).1, (ih' ℓ hℓ (j - 1)).1⟩)
  refine wb_reformulated_core hN bc T hdx ρeqRaw ρₙ₁ qₙ₁ ρStgInt ρStg qStg
    (fun j _ ↦ hρeq_ne j) hbc_eq
    (fun k ρ₁ ρ₂ hell ↦ wb_elliptic_unique_of_strictRowDiagDominant bc hN hdx _ _ ρ₁ ρ₂
      (hdom k) hell)
    hρStg_bc ?_ ?_ ?_
  · intro k i ih'
    have hsi := (isFullyDiscreteReformulatedIMEXFV_iff.mp (href i)).1 k
    dsimp only at hsi
    have hρHat := explicitDensity_eq_at T (dt / dx) ρₙ qStg k i (hinit_ρ i)
      (fun ℓ hℓ ↦ ⟨(ih' ℓ hℓ ((i : ℤ) + 1)).2, (ih' ℓ hℓ ((i : ℤ) - 1)).2⟩)
    rw [← hρStg_bc k, hsi.1, hρHat, staggeredDiff_centralMassFlux,
      hqHat k ih' ((i : ℤ) + 1), hqHat k ih' ((i : ℤ) - 1)]
    ring
  · intro k ih' hρ_all j
    have hsj := (isFullyDiscreteReformulatedIMEXFV_iff.mp (href j)).1 k
    dsimp only at hsj
    have hdens := wb_density_source (dt := dt) hdx hρ_all (hρeq_ne j)
    rw [hsj.2, hqHat k ih' j, hdens, mul_zero, sub_zero]
  · intro h j
    have hj := isFullyDiscreteReformulatedIMEXFV_iff.mp (href j)
    rw [hj.2.1, hj.2.2]
    exact h j

/-- Periodic column-diagonal-dominance variant of Section 4.4 well-balancing using
`wb_elliptic_unique_periodic_of_strictColDiagDominant` (`α * |B_j| < 1` at each cell `j`). -/
theorem fullyDiscrete_wellBalanced_periodic
    {s N : ℕ} (hN : 0 < N) (bcQ : EllipticBCKind) (T : IMEXButcherTableau (s + 1))
    {γ dt dx ε C₀ : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    (φ : ℝ → ℝ) (ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStgInt qStgInt : Fin (s + 1) → Fin N → ℝ)
    (ρStg qStg slopeW₁ slopeU : Fin (s + 1) → ℤ → ℝ)
    (hbase_center : ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j))
    (hbase_iface : ∀ j ∈ Finset.Icc (-2 : ℤ) (N : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (hper_eq : ∀ j : ℤ,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      ρeqRaw (j + N) = ρeqRaw j)
    (hdom : ∀ (k : Fin (s + 1)) (j : Fin N),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let α := (dt / dx) ^ 2 * (T.implicit.matrix k k) ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun m ↦ (ρeqRaw (m + 1) - ρeqRaw (m - 1)) / (2 * ρeqRaw m)
      α * |B j| < 1)
    (hslopeW₁ : ∀ (k : Fin (s + 1)), ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), slopeW₁ k j = 0)
    (hslopeU : ∀ (k : Fin (s + 1)), ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), slopeU k j = 0)
    (hinit_ρ : ∀ i : Fin N,
      ρₙ i = (C₀ - (γ - 1) / γ * φ (cellCenter dx i)) ^ (1 / (γ - 1)))
    (hinit_q : ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), qₙ j = 0)
    (hρStg_bc : ∀ k : Fin (s + 1),
      ρStg k = applyEllipticBC .periodic hN
        (fun m ↦ (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) (ρStgInt k))
    (hqStg_bc : ∀ k : Fin (s + 1), qStg k = applyEllipticBC bcQ hN (fun _ ↦ 0) (qStgInt k))
    (hscheme : ∀ i : Fin N,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let β := gravTransformBeta γ C₀
      let F2Stg : Fin (s + 1) → ℤ → ℝ := fun k j ↦
        balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) j
      IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx (dt / dx) φ
        ρeqRaw ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg i)
    (hgsa_ρ : ρₙ₁ = ρStg (Fin.last s)) (hgsa_q : qₙ₁ = qStg (Fin.last s)) :
    let ρeqRaw : ℤ → ℝ := fun m ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
    (∀ (k : Fin (s + 1)) (j : ℤ), ρStg k j = ρeqRaw j ∧ qStg k j = 0) ∧
    (∀ j : ℤ, ρₙ₁ j = ρeqRaw j ∧ qₙ₁ j = 0) :=
  wb_reformulated_scheme_aux hN .periodic bcQ T hγ hdx hε φ ρₙ qₙ ρₙ₁ qₙ₁ ρStgInt qStgInt
    ρStg qStg slopeW₁ slopeU hbase_center hbase_iface
    (applyEllipticBC_periodic_of_periodic hN hper_eq)
    (fun k ρ₁ ρ₂ hell ↦ wb_elliptic_unique_periodic_of_strictColDiagDominant hN hdx _ hper_eq
      ρ₁ ρ₂ (hdom k) hell)
    (fun ℓ _ j hj ↦ ⟨hslopeW₁ ℓ j hj, hslopeU ℓ j hj⟩)
    hinit_ρ hinit_q hρStg_bc hqStg_bc hscheme hgsa_ρ hgsa_q

/-- Specialization of well-balancing where interface slopes are built directly from
`NumericalAnalysis.FiniteVolume.minAbsDerivSelector` on forward and backward finite differences of
$\boldsymbol{\omega} = (pe^{-H}, u)$, discharging slope vanishing inductively via
`balancePreservingVar_eqDensity_eq` and `minAbsDerivSelector_forwardDiff_backwardDiff_const`. -/
theorem fullyDiscrete_wellBalanced_minAbsDerivSelector
    {s N : ℕ} (hN : 0 < N) (bc bcQ : EllipticBCKind) (T : IMEXButcherTableau (s + 1))
    {γ dt dx ε C₀ : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    (φ : ℝ → ℝ) (ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStgInt qStgInt : Fin (s + 1) → Fin N → ℝ)
    (ρStg qStg : Fin (s + 1) → ℤ → ℝ)
    (hbase_center : ∀ j ∈ Finset.Icc (-3 : ℤ) (N + 2 : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j))
    (hbase_iface : ∀ j ∈ Finset.Icc (-2 : ℤ) (N : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (hbc_eq : ∀ j : ℤ,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      applyEllipticBC bc hN ρeqRaw (fun i : Fin N ↦ ρeqRaw i) j = ρeqRaw j)
    (hdom : ∀ (k : Fin (s + 1)) (i : Fin N),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let α := (dt / dx) ^ 2 * (T.implicit.matrix k k) ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun j ↦ (ρeqRaw (j + 1) - ρeqRaw (j - 1)) / (2 * ρeqRaw j)
      (α / 2) * (|B ((i : ℤ) + 1)| + |B ((i : ℤ) - 1)|) < 1)
    (hinit_ρ : ∀ i : Fin N,
      ρₙ i = (C₀ - (γ - 1) / γ * φ (cellCenter dx i)) ^ (1 / (γ - 1)))
    (hinit_q : ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), qₙ j = 0)
    (hρStg_bc : ∀ k : Fin (s + 1),
      ρStg k = applyEllipticBC bc hN
        (fun m ↦ (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) (ρStgInt k))
    (hqStg_bc : ∀ k : Fin (s + 1), qStg k = applyEllipticBC bcQ hN (fun _ ↦ 0) (qStgInt k))
    (hscheme : ∀ i : Fin N,
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let β := gravTransformBeta γ C₀
      let w₁ : Fin (s + 1) → ℤ → ℝ := fun k m ↦
        (balancePreservingVar γ β φ (cellCenter dx m) (ρStg k m) (qStg k m / ρStg k m)).1
      let u : Fin (s + 1) → ℤ → ℝ := fun k m ↦
        (balancePreservingVar γ β φ (cellCenter dx m) (ρStg k m) (qStg k m / ρStg k m)).2
      let slopeW₁ : Fin (s + 1) → ℤ → ℝ := fun k j ↦
        minAbsDerivSelector (forwardDiff dx (w₁ k) j) (backwardDiff dx (w₁ k) j)
      let slopeU : Fin (s + 1) → ℤ → ℝ := fun k j ↦
        minAbsDerivSelector (forwardDiff dx (u k) j) (backwardDiff dx (u k) j)
      let F2Stg : Fin (s + 1) → ℤ → ℝ := fun k j ↦
        balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) j
      IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx (dt / dx) φ
        ρeqRaw ρₙ qₙ ρₙ₁ qₙ₁ ρStg qStg F2Stg i)
    (hgsa_ρ : ρₙ₁ = ρStg (Fin.last s)) (hgsa_q : qₙ₁ = qStg (Fin.last s)) :
    let ρeqRaw : ℤ → ℝ := fun m ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
    (∀ (k : Fin (s + 1)) (j : ℤ), ρStg k j = ρeqRaw j ∧ qStg k j = 0) ∧
    (∀ j : ℤ, ρₙ₁ j = ρeqRaw j ∧ qₙ₁ j = 0) := by
  let β := gravTransformBeta γ C₀
  let w₁ : Fin (s + 1) → ℤ → ℝ := fun k m ↦
    (balancePreservingVar γ β φ (cellCenter dx m) (ρStg k m) (qStg k m / ρStg k m)).1
  let u : Fin (s + 1) → ℤ → ℝ := fun k m ↦
    (balancePreservingVar γ β φ (cellCenter dx m) (ρStg k m) (qStg k m / ρStg k m)).2
  let slopeW₁ : Fin (s + 1) → ℤ → ℝ := fun k j ↦
    minAbsDerivSelector (forwardDiff dx (w₁ k) j) (backwardDiff dx (w₁ k) j)
  let slopeU : Fin (s + 1) → ℤ → ℝ := fun k j ↦
    minAbsDerivSelector (forwardDiff dx (u k) j) (backwardDiff dx (u k) j)
  have hbase_c2 : ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ),
      0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j) := fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    exact hbase_center j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hslope_of_eq : ∀ ℓ : Fin (s + 1),
      (∀ j : ℤ, ρStg ℓ j =
        (C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ^ (1 / (γ - 1)) ∧ qStg ℓ j = 0) →
      ∀ j ∈ Finset.Icc (-2 : ℤ) (N + 1 : ℤ), slopeW₁ ℓ j = 0 ∧ slopeU ℓ j = 0 := by
    intro ℓ hℓ j hj
    have hj' := Finset.mem_Icc.mp hj
    have hw_eq : ∀ m ∈ Finset.Icc (-3 : ℤ) (N + 2 : ℤ), w₁ ℓ m = 1 := fun m hm ↦ by
      dsimp only [w₁]; rw [(hℓ m).1, (hℓ m).2, zero_div]
      exact congrArg Prod.fst (balancePreservingVar_eqDensity_eq hγ (hbase_center m hm))
    have hu_eq : ∀ m ∈ Finset.Icc (-3 : ℤ) (N + 2 : ℤ), u ℓ m = 0 := fun m _ ↦ by
      dsimp only [u]; simp [balancePreservingVar_snd, (hℓ m).2]
    refine ⟨minAbsDerivSelector_forwardDiff_backwardDiff_eq_const_on
        (hw_eq (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hw_eq j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hw_eq (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)),
      minAbsDerivSelector_forwardDiff_backwardDiff_eq_const_on
        (hu_eq (j - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hu_eq j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
        (hu_eq (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))⟩
  exact wb_reformulated_scheme_aux hN bc bcQ T hγ hdx hε φ ρₙ qₙ ρₙ₁ qₙ₁ ρStgInt qStgInt
    ρStg qStg slopeW₁ slopeU hbase_c2 hbase_iface hbc_eq
    (fun k ρ₁ ρ₂ hell ↦ wb_elliptic_unique_of_strictRowDiagDominant bc hN hdx _ _ ρ₁ ρ₂
      (hdom k) hell)
    hslope_of_eq hinit_ρ hinit_q hρStg_bc hqStg_bc hscheme hgsa_ρ hgsa_q

/-- Zero-flux Neumann well-balancing on bounded `[0, 1]` for arbitrary non-periodic / non-constant
potentials: `ρeqExt` is the zero-order Neumann extension of interior equilibrium values `ρeqRaw`,
interior cells satisfy the Neumann elliptic system and momentum recovery with reflecting mass-flux
boundary conditions (`centralMassFlux (qHat k) (-1) = 0`, `centralMassFlux (qHat k) (N - 1) = 0`),
and interface fluxes use `balancePreservingMomentumFluxNeumann`. -/
theorem fullyDiscrete_wellBalanced_noFlux_neumann
    {s N : ℕ} (hN : 0 < N) (T : IMEXButcherTableau (s + 1))
    {γ dt dx ε C₀ : ℝ} (hγ : 1 < γ) (hdx : dx ≠ 0) (hε : ε ≠ 0)
    (φ : ℝ → ℝ) (ρₙ qₙ ρₙ₁ qₙ₁ : ℤ → ℝ)
    (ρStgInt qStgInt : Fin (s + 1) → Fin N → ℝ)
    (ρStg qStg qHat slopeW₁ slopeU : Fin (s + 1) → ℤ → ℝ)
    (hbase_center : ∀ i : Fin N, 0 < C₀ - (γ - 1) / γ * φ (cellCenter dx i))
    (hbase_iface : ∀ j ∈ Finset.Icc (-1 : ℤ) ((N : ℤ) - 1),
      0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j))
    (hdom : ∀ (k : Fin (s + 1)) (i : Fin N),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let ρeqExt := applyEllipticBC .neumann hN ρeqRaw (fun m : Fin N ↦ ρeqRaw m)
      let α := (dt / dx) ^ 2 * (T.implicit.matrix k k) ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun j ↦ (ρeqExt (j + 1) - ρeqExt (j - 1)) / (2 * ρeqExt j)
      (α / 2) * (|B ((i : ℤ) + 1)| + |B ((i : ℤ) - 1)|) < 1)
    (hslopeW₁ : ∀ (k : Fin (s + 1)), ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), slopeW₁ k j = 0)
    (hslopeU : ∀ (k : Fin (s + 1)), ∀ j ∈ Finset.Icc (-1 : ℤ) (N : ℤ), slopeU k j = 0)
    (hinit_ρ : ∀ i : Fin N,
      ρₙ i = (C₀ - (γ - 1) / γ * φ (cellCenter dx i)) ^ (1 / (γ - 1)))
    (hinit_q : ∀ i : Fin N, qₙ i = 0)
    (hρStg_bc : ∀ k : Fin (s + 1),
      ρStg k = applyEllipticBC .neumann hN
        (fun m ↦ (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))) (ρStgInt k))
    (hqStg_bc : ∀ k : Fin (s + 1), qStg k = applyReflectingBC hN (qStgInt k))
    (hqHat_int : ∀ (k : Fin (s + 1)) (i : Fin N),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let ρeqExt := applyEllipticBC .neumann hN ρeqRaw (fun m : Fin N ↦ ρeqRaw m)
      let β := gravTransformBeta γ C₀
      let F2Stg : Fin (s + 1) → ℤ → ℝ := fun ℓ j ↦
        balancePreservingMomentumFluxNeumann hN γ β ε dx φ
          (ρStg ℓ) (qStg ℓ) (slopeW₁ ℓ) (slopeU ℓ) j
      qHat k i =
        fullyDiscreteExplicitMomentum T γ β ε dt dx (dt / dx) φ ρeqExt qₙ ρStg F2Stg k i)
    (hqHat_fluxL : ∀ k : Fin (s + 1), centralMassFlux (qHat k) (-1) = 0)
    (hqHat_fluxR : ∀ k : Fin (s + 1), centralMassFlux (qHat k) ((N : ℤ) - 1) = 0)
    (helliptic : ∀ (k : Fin (s + 1)) (i : Fin N),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let ρeqExt := applyEllipticBC .neumann hN ρeqRaw (fun m : Fin N ↦ ρeqRaw m)
      discreteEllipticLHS ε dt dx (dt / dx) (T.implicit.matrix k k) ρeqExt (ρStg k) i =
        fullyDiscreteExplicitDensity T (dt / dx) ρₙ qStg k i -
          T.implicit.matrix k k * (dt / dx) * staggeredDiff (centralMassFlux (qHat k)) i)
    (hmom_rec : ∀ (k : Fin (s + 1)) (i : Fin N),
      let ρeqRaw : ℤ → ℝ := fun m ↦
        (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
      let ρeqExt := applyEllipticBC .neumann hN ρeqRaw (fun m : Fin N ↦ ρeqRaw m)
      qStg k i = qHat k i -
        (T.implicit.matrix k k / ε ^ 2) *
          ((dt / dx) * staggeredDiff (centralDensityFlux (ρStg k)) i -
            dt * discretePenalizationSource dx ρeqExt (ρStg k) i))
    (hgsa_ρ : ρₙ₁ = ρStg (Fin.last s)) (hgsa_q : qₙ₁ = qStg (Fin.last s)) :
    let ρeqRaw : ℤ → ℝ := fun m ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
    let ρeqExt := applyEllipticBC .neumann hN ρeqRaw (fun m : Fin N ↦ ρeqRaw m)
    (∀ (k : Fin (s + 1)) (j : ℤ), ρStg k j = ρeqExt j ∧ qStg k j = 0) ∧
    (∀ j : ℤ, ρₙ₁ j = ρeqExt j ∧ qₙ₁ j = 0) := by
  dsimp only
  let ρeqRaw : ℤ → ℝ := fun m ↦
    (C₀ - (γ - 1) / γ * φ (cellCenter dx m)) ^ (1 / (γ - 1))
  let ρeqExt := applyEllipticBC .neumann hN ρeqRaw (fun m : Fin N ↦ ρeqRaw m)
  let β := gravTransformBeta γ C₀
  let F2Stg : Fin (s + 1) → ℤ → ℝ := fun ℓ j ↦
    balancePreservingMomentumFluxNeumann hN γ β ε dx φ
      (ρStg ℓ) (qStg ℓ) (slopeW₁ ℓ) (slopeU ℓ) j
  have hρeqExt_int : ∀ i : Fin N, ρeqExt i = ρeqRaw i := fun i ↦
    applyEllipticBC_interior .neumann hN ρeqRaw (fun m : Fin N ↦ ρeqRaw m) i
  have hρeqExt_ne : ∀ j : ℤ, ρeqExt j ≠ 0 := fun j ↦ by
    change applyEllipticBC .neumann hN ρeqRaw (fun m : Fin N ↦ ρeqRaw m) j ≠ 0
    rw [applyEllipticBC_neumann]
    exact (Real.rpow_pos_of_pos (hbase_center _) _).ne'
  have hρStg_ext : ∀ k : Fin (s + 1),
      ρStg k = applyEllipticBC .neumann hN ρeqExt (ρStgInt k) := fun k ↦ by
    ext j; rw [hρStg_bc k, applyEllipticBC_neumann, applyEllipticBC_neumann]
  have hqHat_eq0 : ∀ (k : Fin (s + 1)),
      (∀ ℓ < k, ∀ j : ℤ, ρStg ℓ j = ρeqExt j ∧ qStg ℓ j = 0) →
      ∀ i : Fin N, qHat k i = 0 := fun k ih' i ↦ by
    rw [hqHat_int k i]
    exact explicitMomentum_eq_zero_at T hdx φ ρeqExt qₙ ρStg F2Stg k i (hinit_q i)
      (hρeqExt_ne i)
      (fun ℓ hℓ ↦ wb_pressure_source_neumann_on hN dt hγ hdx hε hbase_center hbase_iface
        (fun m ↦ (ih' ℓ hℓ m).1.trans (hρeqExt_int m)) (fun m ↦ (ih' ℓ hℓ m).2)
        (hslopeW₁ ℓ) (hslopeU ℓ) i)
      (fun ℓ hℓ ↦ ⟨(ih' ℓ hℓ i).1, (ih' ℓ hℓ ((i : ℤ) + 1)).1, (ih' ℓ hℓ ((i : ℤ) - 1)).1⟩)
  refine wb_reformulated_core hN .neumann T hdx ρeqExt ρₙ₁ qₙ₁ ρStgInt ρStg qStg
    (fun j _ ↦ hρeqExt_ne j) (fun j ↦ by rw [applyEllipticBC_neumann]; exact hρeqExt_int _)
    (fun k ρ₁ ρ₂ hell ↦ wb_elliptic_unique_of_strictRowDiagDominant .neumann hN hdx _ _ ρ₁ ρ₂
      (hdom k) hell)
    hρStg_ext ?_ ?_ (fun h j ↦ by rw [hgsa_ρ, hgsa_q]; exact h j)
  · intro k i ih'
    have hflux_diff : staggeredDiff (centralMassFlux (qHat k)) i = 0 := by
      rw [staggeredDiff_def]
      have hR : centralMassFlux (qHat k) i = 0 := by
        by_cases hi : (i : ℤ) = (N : ℤ) - 1
        · rw [hi]; exact hqHat_fluxR k
        · let ip1 : Fin N := ⟨i.1 + 1, by omega⟩
          rw [centralMassFlux_def, show (i : ℤ) + 1 = (ip1 : ℤ) by simp [ip1],
            hqHat_eq0 k ih' i, hqHat_eq0 k ih' ip1]; ring
      have hL : centralMassFlux (qHat k) ((i : ℤ) - 1) = 0 := by
        by_cases hi : (i : ℤ) = 0
        · rw [hi, zero_sub]; exact hqHat_fluxL k
        · let im1 : Fin N := ⟨i.1 - 1, by omega⟩
          rw [centralMassFlux_def, show (i : ℤ) - 1 = (im1 : ℤ) by simp [im1]; omega,
            show ((im1 : ℤ) + 1) = (i : ℤ) by simp [im1]; omega,
            hqHat_eq0 k ih' im1, hqHat_eq0 k ih' i]; ring
      rw [hR, hL, sub_zero]
    have hρHat := explicitDensity_eq_at T (dt / dx) ρₙ qStg k i
      ((hinit_ρ i).trans (hρeqExt_int i).symm)
      (fun ℓ hℓ ↦ ⟨(ih' ℓ hℓ ((i : ℤ) + 1)).2, (ih' ℓ hℓ ((i : ℤ) - 1)).2⟩)
    rw [← hρStg_ext k, helliptic k i, hρHat, hflux_diff, mul_zero, sub_zero]
  · intro k ih' hρ_all j
    rw [hqStg_bc k]
    refine applyReflectingBC_eq_zero hN (fun i ↦ ?_) j
    have hdens := wb_density_source_on dt hdx (m := i)
      (hρ_all i) (hρ_all ((i : ℤ) + 1)) (hρ_all ((i : ℤ) - 1)) (hρeqExt_ne i)
    have hqi : qStg k i = 0 := by
      rw [hmom_rec k i, hqHat_eq0 k ih' i, hdens, mul_zero, sub_zero]
    rw [hqStg_bc k, applyReflectingBC_interior] at hqi
    exact hqi

end WellBalancedTheorems

section Section5Case1Witness

/-- Section 5.1 Case 1 joint non-vacuity witness for `DP2-A(2,4,2)` with
$\beta = 7/10$, $\gamma = 7/5$, $C_0 = 1$, $N = 100$, $\Delta x = 1/100$, $\Delta t = 1/200$,
$\varepsilon = 1$, $\phi = \mathrm{id}$, and Dirichlet boundary conditions:
1. All structural, positivity, boundary-invariance, and strict row diagonal-dominance hypotheses
   hold simultaneously (proved via $|B_j| < 2$ and $\alpha = 49/400 < 1/8$ from
   $(11/7)^{5/2} \le (11/7)^3 < 4$);
2. The equilibrium trajectory `(fun _ ↦ ρeqRaw, fun _ _ ↦ 0, ρeqRaw, fun _ ↦ 0)` satisfies both
   `IsFullyDiscreteIMEXFV` on `Finset.Icc (-1 : ℤ) 100` and `IsFullyDiscreteReformulatedIMEXFV`
   on `Fin 100`;
3. Any solution satisfying either scheme preserves `(ρeqRaw, 0)` across all stages and at
   time level $n + 1$ via `fullyDiscrete_wellBalanced_reformulated` and
   `fullyDiscrete_wellBalanced`. -/
theorem section5_case1_wellBalanced_dp2a2_witness :
    let T := dp2a2Tableau (7 / 10)
    let γ : ℝ := 7 / 5
    let C₀ : ℝ := 1
    let N : ℕ := 100
    let hN : 0 < N := by norm_num
    let dx : ℝ := 1 / 100
    let dt : ℝ := 1 / 200
    let ε : ℝ := 1
    let φ : ℝ → ℝ := id
    let bc : EllipticBCKind := .dirichlet
    let β := gravTransformBeta γ C₀
    let ρeqRaw : ℤ → ℝ := fun j ↦
      (C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ^ (1 / (γ - 1))
    let slopeZero : Fin 4 → ℤ → ℝ := fun _ _ ↦ 0
    let ρStgEq : Fin 4 → ℤ → ℝ := fun _ ↦ ρeqRaw
    let qStgEq : Fin 4 → ℤ → ℝ := fun _ _ ↦ 0
    let F2StgEq : Fin 4 → ℤ → ℝ := fun k j ↦
      balancePreservingMomentumFlux γ β ε dx φ
        (ρStgEq k) (qStgEq k) (slopeZero k) (slopeZero k) j
    T.IsDIRKExplicit ∧ T.IsStifflyAccurate ∧ T.IsIMEXOrderTwo ∧ IsTypeAIMEX T ∧
    SatisfiesHyperbolicCFL dt dx (1 / 2) ρeqRaw (fun _ ↦ 0) 0 99 ∧
    (∀ j ∈ Finset.Icc (-3 : ℤ) (102 : ℤ), 0 < C₀ - (γ - 1) / γ * φ (cellCenter dx j)) ∧
    (∀ j ∈ Finset.Icc (-2 : ℤ) (100 : ℤ), 0 < C₀ - (γ - 1) / γ * φ (cellRightEdge dx j)) ∧
    (∀ j : ℤ, applyEllipticBC bc hN ρeqRaw (fun i : Fin N ↦ ρeqRaw i) j = ρeqRaw j) ∧
    (∀ (k : Fin 4) (i : Fin N),
      let α := (dt / dx) ^ 2 * (T.implicit.matrix k k) ^ 2 / ε ^ 2
      let B : ℤ → ℝ := fun j ↦ (ρeqRaw (j + 1) - ρeqRaw (j - 1)) / (2 * ρeqRaw j)
      (α / 2) * (|B ((i : ℤ) + 1)| + |B ((i : ℤ) - 1)|) < 1) ∧
    (∀ j ∈ Finset.Icc (-1 : ℤ) (100 : ℤ),
      IsFullyDiscreteIMEXFV T γ β ε dt dx (dt / dx) φ
        ρeqRaw ρeqRaw (fun _ ↦ 0) ρeqRaw (fun _ ↦ 0) ρStgEq qStgEq F2StgEq j) ∧
    (∀ i : Fin N,
      IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx (dt / dx) φ
        ρeqRaw ρeqRaw (fun _ ↦ 0) ρeqRaw (fun _ ↦ 0) ρStgEq qStgEq F2StgEq i) ∧
    (∀ (ρₙ₁ qₙ₁ : ℤ → ℝ) (ρStgInt qStgInt : Fin 4 → Fin N → ℝ)
      (ρStg qStg slopeW₁ slopeU : Fin 4 → ℤ → ℝ),
      (∀ k, ∀ j ∈ Finset.Icc (-2 : ℤ) (101 : ℤ), slopeW₁ k j = 0 ∧ slopeU k j = 0) →
      (∀ k, ρStg k = applyEllipticBC bc hN ρeqRaw (ρStgInt k)) →
      (∀ k, qStg k = applyEllipticBC bc hN (fun _ ↦ 0) (qStgInt k)) →
      (∀ i : Fin N,
        let F2 : Fin 4 → ℤ → ℝ := fun k j ↦
          balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) j
        IsFullyDiscreteReformulatedIMEXFV T γ β ε dt dx (dt / dx) φ
          ρeqRaw ρeqRaw (fun _ ↦ 0) ρₙ₁ qₙ₁ ρStg qStg F2 i) →
      ρₙ₁ = ρStg (Fin.last 3) → qₙ₁ = qStg (Fin.last 3) →
      ∀ j : ℤ, ρₙ₁ j = ρeqRaw j ∧ qₙ₁ j = 0) ∧
    (∀ (ρₙ₁ qₙ₁ : ℤ → ℝ) (ρStgInt qStgInt : Fin 4 → Fin N → ℝ)
      (ρStg qStg slopeW₁ slopeU : Fin 4 → ℤ → ℝ),
      (∀ k, ∀ j ∈ Finset.Icc (-2 : ℤ) (101 : ℤ), slopeW₁ k j = 0 ∧ slopeU k j = 0) →
      (∀ k, ρStg k = applyEllipticBC bc hN ρeqRaw (ρStgInt k)) →
      (∀ k, qStg k = applyEllipticBC bc hN (fun _ ↦ 0) (qStgInt k)) →
      (∀ j ∈ Finset.Icc (-1 : ℤ) (100 : ℤ),
        let F2 : Fin 4 → ℤ → ℝ := fun k m ↦
          balancePreservingMomentumFlux γ β ε dx φ (ρStg k) (qStg k) (slopeW₁ k) (slopeU k) m
        IsFullyDiscreteIMEXFV T γ β ε dt dx (dt / dx) φ
          ρeqRaw ρeqRaw (fun _ ↦ 0) ρₙ₁ qₙ₁ ρStg qStg F2 j) →
      ρₙ₁ = ρStg (Fin.last 3) → qₙ₁ = qStg (Fin.last 3) →
      ∀ j : ℤ, ρₙ₁ j = ρeqRaw j ∧ qₙ₁ j = 0) := by
  dsimp only
  have hT := dp2a2Tableau_properties (β := (7 / 10 : ℝ)) (by norm_num)
  have hγ : (1 : ℝ) < 7 / 5 := by norm_num
  have hdx : (1 / 100 : ℝ) ≠ 0 := by norm_num
  have hε : (1 : ℝ) ≠ 0 := by norm_num
  let ρeqRaw : ℤ → ℝ := fun j ↦
    ((1 : ℝ) - ((7 / 5 : ℝ) - 1) / (7 / 5) * id (cellCenter (1 / 100) j)) ^
      (1 / ((7 / 5 : ℝ) - 1))
  have hbase_form : ∀ x : ℝ,
      (1 : ℝ) - ((7 / 5 : ℝ) - 1) / (7 / 5) * id x = 1 - (2 / 7 : ℝ) * x := fun x ↦ by
    norm_num [id]
  have hbase_c : ∀ j ∈ Finset.Icc (-3 : ℤ) (102 : ℤ),
      0 < (1 : ℝ) - ((7 / 5 : ℝ) - 1) / (7 / 5) * id (cellCenter (1 / 100) j) := fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    rw [hbase_form, cellCenter_def]
    linarith [show (-3 : ℝ) ≤ j by exact_mod_cast hj'.1,
      show (j : ℝ) ≤ 102 by exact_mod_cast hj'.2]
  have hbase_c2 : ∀ j ∈ Finset.Icc (-2 : ℤ) (101 : ℤ),
      0 < (1 : ℝ) - ((7 / 5 : ℝ) - 1) / (7 / 5) * id (cellCenter (1 / 100) j) := fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    exact hbase_c j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hρeq_pos : ∀ j ∈ Finset.Icc (-2 : ℤ) (101 : ℤ), 0 < ρeqRaw j :=
    fun j hj ↦ Real.rpow_pos_of_pos (hbase_c2 j hj) _
  have hbase_i : ∀ j ∈ Finset.Icc (-2 : ℤ) (100 : ℤ),
      0 < (1 : ℝ) - ((7 / 5 : ℝ) - 1) / (7 / 5) * id (cellRightEdge (1 / 100) j) := fun j hj ↦ by
    have hj' := Finset.mem_Icc.mp hj
    rw [hbase_form, cellRightEdge_def]
    linarith [show (-2 : ℝ) ≤ j by exact_mod_cast hj'.1,
      show (j : ℝ) ≤ 100 by exact_mod_cast hj'.2]
  have hbc_eq : ∀ j : ℤ, applyEllipticBC .dirichlet (by norm_num : 0 < 100) ρeqRaw
      (fun i : Fin 100 ↦ ρeqRaw i) j = ρeqRaw j := fun j ↦ by
    rw [applyEllipticBC_dirichlet]
    split_ifs with h
    · let idx : Fin 100 := ⟨j.toNat, by omega⟩
      have hcast : (idx : ℤ) = j := Int.toNat_of_nonneg h.1
      change ρeqRaw (idx : ℤ) = ρeqRaw j; rw [hcast]
    · rfl
  have hB_bound : ∀ j ∈ Finset.Icc (-1 : ℤ) (100 : ℤ),
      |(ρeqRaw (j + 1) - ρeqRaw (j - 1)) / (2 * ρeqRaw j)| < 2 := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hjm1 : j - 1 ∈ Finset.Icc (-2 : ℤ) (101 : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hj0 : j ∈ Finset.Icc (-2 : ℤ) (101 : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hjp1 : j + 1 ∈ Finset.Icc (-2 : ℤ) (101 : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let base : ℤ → ℝ := fun m ↦
      (1 : ℝ) - ((7 / 5 : ℝ) - 1) / (7 / 5) * id (cellCenter (1 / 100) m)
    have hbase_b : ∀ m ∈ Finset.Icc (-2 : ℤ) (101 : ℤ),
        (7 / 10 : ℝ) < base m ∧ base m < (11 / 10 : ℝ) := fun m hm ↦ by
      have hm' := Finset.mem_Icc.mp hm
      simp only [base, hbase_form, cellCenter_def]
      constructor <;> linarith [show (-2 : ℝ) ≤ m by exact_mod_cast hm'.1,
        show (m : ℝ) ≤ 101 by exact_mod_cast hm'.2]
    have hbase_mono : base (j + 1) ≤ base (j - 1) := by
      simp only [base, hbase_form, cellCenter_def, Int.cast_add, Int.cast_sub, Int.cast_one]
      linarith
    have hexp_eq : (1 / ((7 / 5 : ℝ) - 1)) = (5 / 2 : ℝ) := by norm_num
    have hρ_le : ρeqRaw (j + 1) ≤ ρeqRaw (j - 1) := by
      change (base (j + 1)) ^ (1 / ((7 / 5 : ℝ) - 1)) ≤ (base (j - 1)) ^ (1 / ((7 / 5 : ℝ) - 1))
      rw [hexp_eq]
      exact Real.rpow_le_rpow (hbase_c2 (j + 1) hjp1).le hbase_mono (by norm_num)
    have hnum_abs : |ρeqRaw (j + 1) - ρeqRaw (j - 1)| ≤ ρeqRaw (j - 1) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hρ_le), neg_sub]
      linarith [hρeq_pos (j + 1) hjp1]
    have hratio : ρeqRaw (j - 1) / ρeqRaw j < 4 := by
      have hb_m1 := hbase_b (j - 1) hjm1
      have hb_j := hbase_b j hj0
      have hquot : base (j - 1) / base j < 11 / 7 := by
        rw [div_lt_iff₀ (by linarith [hb_j.1])]; nlinarith [hb_m1.2, hb_j.1]
      have hrpow_div : ρeqRaw (j - 1) / ρeqRaw j = (base (j - 1) / base j) ^ (5 / 2 : ℝ) := by
        change (base (j - 1)) ^ (1 / ((7 / 5 : ℝ) - 1)) / (base j) ^ (1 / ((7 / 5 : ℝ) - 1)) = _
        rw [hexp_eq, Real.div_rpow (hbase_c2 (j - 1) hjm1).le (hbase_c2 j hj0).le]
      have h3 : (11 / 7 : ℝ) ^ (3 : ℝ) < 4 := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
      calc ρeqRaw (j - 1) / ρeqRaw j
          = (base (j - 1) / base j) ^ (5 / 2 : ℝ) := hrpow_div
        _ ≤ (11 / 7 : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow
            (div_nonneg (hbase_c2 (j - 1) hjm1).le (hbase_c2 j hj0).le) hquot.le (by norm_num)
        _ ≤ (11 / 7 : ℝ) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ < 4 := h3
    rw [abs_div, abs_of_pos (mul_pos two_pos (hρeq_pos j hj0))]
    have hdiv_le : |ρeqRaw (j + 1) - ρeqRaw (j - 1)| / (2 * ρeqRaw j) ≤
        ρeqRaw (j - 1) / (2 * ρeqRaw j) :=
      div_le_div_of_nonneg_right hnum_abs (mul_pos two_pos (hρeq_pos j hj0)).le
    have hhalf : ρeqRaw (j - 1) / (2 * ρeqRaw j) = (ρeqRaw (j - 1) / ρeqRaw j) / 2 := by ring
    linarith
  have hdom : ∀ (k : Fin 4) (i : Fin 100),
      let α := ((1 / 200 : ℝ) / (1 / 100)) ^ 2 *
        ((dp2a2Tableau (7 / 10)).implicit.matrix k k) ^ 2 / (1 : ℝ) ^ 2
      let B : ℤ → ℝ := fun j ↦ (ρeqRaw (j + 1) - ρeqRaw (j - 1)) / (2 * ρeqRaw j)
      (α / 2) * (|B ((i : ℤ) + 1)| + |B ((i : ℤ) - 1)|) < 1 := fun k i ↦ by
    dsimp only
    rw [dp2a2Tableau_implicit_diag, show ((1 / 200 : ℝ) / (1 / 100)) ^ 2 *
      (7 / 10 : ℝ) ^ 2 / (1 : ℝ) ^ 2 = 49 / 400 by norm_num]
    have hp1 := hB_bound ((i : ℤ) + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hm1 := hB_bound ((i : ℤ) - 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    linarith
  let F2eq : Fin 4 → ℤ → ℝ := fun _ m ↦ balancePreservingMomentumFlux (7 / 5)
    (gravTransformBeta (7 / 5) 1) 1 (1 / 100) id ρeqRaw (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) m
  have hsat_imex : ∀ j ∈ Finset.Icc (-1 : ℤ) (100 : ℤ),
      IsFullyDiscreteIMEXFV (dp2a2Tableau (7 / 10)) (7 / 5) (gravTransformBeta (7 / 5) 1)
        1 (1 / 200) (1 / 100) ((1 / 200 : ℝ) / (1 / 100)) id
        ρeqRaw ρeqRaw (fun _ ↦ 0) ρeqRaw (fun _ ↦ 0) (fun _ ↦ ρeqRaw) (fun _ _ ↦ 0) F2eq j := by
    intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hj_ne : ρeqRaw j ≠ 0 := (hρeq_pos j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).ne'
    have hqHat : ∀ k : Fin 4,
        fullyDiscreteExplicitMomentum (dp2a2Tableau (7 / 10)) (7 / 5)
          (gravTransformBeta (7 / 5) 1) 1 (1 / 200) (1 / 100) ((1 / 200 : ℝ) / (1 / 100)) id
          ρeqRaw (fun _ ↦ 0) (fun _ ↦ ρeqRaw) F2eq k j = 0 := fun k ↦
      explicitMomentum_eq_zero_at (dp2a2Tableau (7 / 10)) hdx id ρeqRaw (fun _ ↦ 0)
        (fun _ ↦ ρeqRaw) _ k j rfl hj_ne
        (fun ℓ _ ↦ wb_pressure_source_at (1 / 200) hγ hdx hε
          (fun r hr1 hr2 ↦ hbase_c2 r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (fun r hr1 hr2 ↦ hbase_i r (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl))
        (fun _ _ ↦ ⟨rfl, rfl, rfl⟩)
    rw [isFullyDiscreteIMEXFV_iff]
    refine ⟨fun k ↦ ⟨?_, ?_⟩, rfl, rfl⟩
    · rw [fullyDiscreteExplicitDensity_def]; simp [staggeredDiff_centralMassFlux]
    · rw [hqHat k, wb_density_source_on (1 / 200) hdx (m := j) rfl rfl rfl hj_ne]; ring
  have hsat_ref : ∀ i : Fin 100,
      IsFullyDiscreteReformulatedIMEXFV (dp2a2Tableau (7 / 10)) (7 / 5)
        (gravTransformBeta (7 / 5) 1) 1 (1 / 200) (1 / 100) ((1 / 200 : ℝ) / (1 / 100)) id
        ρeqRaw ρeqRaw (fun _ ↦ 0) ρeqRaw (fun _ ↦ 0) (fun _ ↦ ρeqRaw) (fun _ _ ↦ 0) F2eq i :=
    fun i ↦ isFullyDiscreteIMEXFV_to_reformulated_on (dp2a2Tableau (7 / 10)) (7 / 5)
      (gravTransformBeta (7 / 5) 1) 1 (1 / 200) (1 / 100) ((1 / 200 : ℝ) / (1 / 100)) id
      ρeqRaw ρeqRaw (fun _ ↦ 0) ρeqRaw (fun _ ↦ 0) _ _ _ hsat_imex i
  have hcfl : SatisfiesHyperbolicCFL (1 / 200) (1 / 100) (1 / 2) ρeqRaw (fun _ ↦ 0) 0 99 := by
    rw [satisfiesHyperbolicCFL_iff]
    refine ⟨0, fun _ _ ↦ by norm_num, ?_⟩
    rw [satisfiesCFLCondition_iff]
    norm_num
  refine ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, hcfl, hbase_c, hbase_i, hbc_eq, hdom,
    hsat_imex, hsat_ref, ?_, ?_⟩
  · intro ρₙ₁ qₙ₁ ρStgInt qStgInt ρStg qStg slopeW₁ slopeU hslope hρbc hqbc href hgsaρ hgsaq
    exact (fullyDiscrete_wellBalanced_reformulated (by norm_num : 0 < 100) .dirichlet .dirichlet
      (dp2a2Tableau (7 / 10)) hγ hdx hε id ρeqRaw (fun _ ↦ 0) ρₙ₁ qₙ₁ ρStgInt qStgInt
      ρStg qStg slopeW₁ slopeU hbase_c2 hbase_i hbc_eq hdom
      (fun k j hj ↦ (hslope k j hj).1) (fun k j hj ↦ (hslope k j hj).2)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) hρbc hqbc href hgsaρ hgsaq).2
  · intro ρₙ₁ qₙ₁ ρStgInt qStgInt ρStg qStg slopeW₁ slopeU hslope hρbc hqbc hcoupled hgsaρ hgsaq
    exact (fullyDiscrete_wellBalanced (by norm_num : 0 < 100) .dirichlet .dirichlet
      (dp2a2Tableau (7 / 10)) hγ hdx hε id ρeqRaw (fun _ ↦ 0) ρₙ₁ qₙ₁ ρStgInt qStgInt
      ρStg qStg slopeW₁ slopeU hbase_c2 hbase_i hbc_eq hdom
      (fun k j hj ↦ (hslope k j hj).1) (fun k j hj ↦ (hslope k j hj).2)
      (fun _ ↦ rfl) (fun _ _ ↦ rfl) hρbc hqbc hcoupled hgsaρ hgsaq).2

end Section5Case1Witness

end

end Papers.arxiv_2604_11573
