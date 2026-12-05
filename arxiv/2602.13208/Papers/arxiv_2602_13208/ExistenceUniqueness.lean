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

public import Papers.arxiv_2602_13208.Feasibility
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Existence, Uniqueness, and Counterexamples for the Monkeypox System

Formalizes the trajectory Banach space $F = C([0, T])^8$, coordinatewise and full coupled Lipschitz
bounds, Atangana–Baleanu Volterra Picard iteration, local existence and cylinder uniqueness
theorems, benchmark solvability, and Section 4.2 errata counterexamples under standard Lean axioms:

- **Trajectory Banach space**: `TrajectorySpace`, `TrajectorySpace.norm_eq_sum`,
  `TrajectorySpace.toStatePath`, `TrajectorySpace.ofStatePath`.
- **Coordinatewise Lipschitz & contraction**: `CylinderSet`, `partialLipschitzConst`,
  `sh_controlledDrift_lipschitz_and_contraction`, `coord_frozenDrift_lipschitz_and_contraction`.
- **Coupled Lipschitz, Picard iteration & repaired theorems**: `coupledLipschitzConst`,
  `sum_abs_controlledDrift_sub_le`, `abPicardMap`, `picardIter`, `picardDiff`,
  `unique_controlledABVolterraSolution_on_cylinder`, `exists_controlledABVolterraSolution_on_ball`,
  `exists_unique_section7_local_solution`.
- **Errata counterexamples**: `no_c1_abcSolution_of_nonzero_initial_drift`,
  `controlledDrift_section7_ne_zero` (with the diagonal-Lipschitz nonuniqueness counterexample
  in `Papers.«arxiv-2602.13208».VolterraCounterexamples`).

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 4.2
  (`\label{sec:4}`, lines 528–1133): AB Volterra system and kernels (`\label{eq17}`, `\label{eq18}`,
  `\label{eq20}`, lines 533–631, 720–747), Banach space $F = C([0, T])^8$ (`\label{eq19}`, lines
  633–659), Theorem 3 (lines 661–718), Picard differences (`\label{eq21}`–`\label{eq23b}`, lines
  748–980), Theorem 4 (`\label{eq26}`, `\label{eq27}`, lines 982–1093), Theorem 5 (`\label{thm:5}`,
  lines 1098–1133).

## Formalization notes

- Any $C^1$ function on $[0, T]$ ($T > 0$, $0 < \alpha < 1$) satisfies
  $(\prescript{\mathrm{ABC}}{0}D^\alpha x)(0) = 0$, so classical $C^1$ ABC solutions on $[0, T]$ do
  not exist when $G(0, x_0) \ne 0$ (`no_c1_abcSolution_of_nonzero_initial_drift`); Section 4.2
  solves the AB Volterra integral equation `\label{eq20}`.
- Bounding only the diagonal partial Lipschitz constants $L_1, \dots, L_8$ in Theorems 4 and 5
  omits cross-compartment couplings and fails uniqueness even at $t = 0$ (formalized in
  `VolterraCounterexamples.lean`); `coupledLipschitzConst` gives the sharp coupled repairs.
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Set
open scoped Topology NNReal

private lemma fin8_forall {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) : ∀ i : Fin 8, P i := by
  intro i; fin_cases i; exacts [h0, h1, h2, h3, h4, h5, h6, h7]

/-! ### Part 1: Canonical Trajectory Banach Space $F = C([0, T])^8$ -/

/-- Canonical Banach space $F = C([0, T], \mathbb{R})^8$ with the $\ell^1$-sum of sup norms. -/
abbrev TrajectorySpace (T : ℝ) : Type := PiLp 1 (fun _ : Fin 8 ↦ C(Icc (0 : ℝ) T, ℝ))

/-- Exact $\ell^1$-sum formula for the norm on `TrajectorySpace T`. -/
theorem TrajectorySpace.norm_eq_sum (T : ℝ) (X : TrajectorySpace T) :
    ‖X‖ = ∑ i : Fin 8, ‖X i‖ := PiLp.norm_eq_of_L1 X

/-- Extends an element of `TrajectorySpace T` to `ℝ → EuclideanSpace ℝ (Fin 8)` by `0` outside
`[0, T]`. -/
noncomputable def TrajectorySpace.toStatePath (T : ℝ) (X : TrajectorySpace T) :
    ℝ → EuclideanSpace ℝ (Fin 8) := by
  classical
  exact fun t ↦ if ht : t ∈ Icc (0 : ℝ) T then
    (EuclideanSpace.equiv (Fin 8) ℝ).symm (fun i ↦ X i ⟨t, ht⟩) else 0

/-- Coordinate evaluation of `TrajectorySpace.toStatePath` on `[0, T]`. -/
@[simp] theorem TrajectorySpace.toStatePath_apply {T : ℝ} (X : TrajectorySpace T) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (i : Fin 8) :
    TrajectorySpace.toStatePath T X t i = X i ⟨t, ht⟩ := by
  classical
  dsimp only [TrajectorySpace.toStatePath]; split_ifs; simp

/-- Continuity of `TrajectorySpace.toStatePath T X` on `[0, T]`. -/
theorem TrajectorySpace.continuousOn_toStatePath (T : ℝ) (X : TrajectorySpace T) :
    ContinuousOn (TrajectorySpace.toStatePath T X) (Icc (0 : ℝ) T) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Icc (0 : ℝ) T).domRestrict (TrajectorySpace.toStatePath T X) =
      fun t : Icc (0 : ℝ) T ↦ (EuclideanSpace.equiv (Fin 8) ℝ).symm (fun i ↦ X i t) := by
    ext ⟨t, ht⟩ i; exact TrajectorySpace.toStatePath_apply X ht i
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 8) ℝ).symm.continuous.comp
    (continuous_pi fun i ↦ (X i).continuous)

/-- Restricts a continuous trajectory `x : ℝ → EuclideanSpace ℝ (Fin 8)` on `[0, T]` to
`TrajectorySpace T`. -/
noncomputable def TrajectorySpace.ofStatePath {T : ℝ} (x : ℝ → EuclideanSpace ℝ (Fin 8))
    (hx : ContinuousOn x (Icc (0 : ℝ) T)) : TrajectorySpace T :=
  WithLp.toLp 1 fun i ↦ ⟨fun t : Icc (0 : ℝ) T ↦ x t.1 i,
    continuousOn_iff_continuous_domRestrict.mp
      ((EuclideanSpace.proj i).continuous.comp_continuousOn hx)⟩

/-- Coordinate evaluation of `TrajectorySpace.ofStatePath`. -/
@[simp] theorem TrajectorySpace.ofStatePath_apply {T : ℝ} (x : ℝ → EuclideanSpace ℝ (Fin 8))
    (hx : ContinuousOn x (Icc (0 : ℝ) T)) (i : Fin 8) (t : Icc (0 : ℝ) T) :
    TrajectorySpace.ofStatePath x hx i t = x t.1 i := by rfl

/-- Left-inverse round-trip identity on `TrajectorySpace T`. -/
@[simp] theorem TrajectorySpace.ofStatePath_toStatePath (T : ℝ) (X : TrajectorySpace T) :
    TrajectorySpace.ofStatePath (TrajectorySpace.toStatePath T X)
      (TrajectorySpace.continuousOn_toStatePath T X) = X := by
  ext i ⟨t, ht⟩; exact TrajectorySpace.toStatePath_apply X ht i

/-- Right-inverse round-trip identity on `[0, T]` for continuous state paths. -/
@[simp] theorem TrajectorySpace.toStatePath_ofStatePath {T : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin 8)} (hx : ContinuousOn x (Icc (0 : ℝ) T)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) :
    TrajectorySpace.toStatePath T (TrajectorySpace.ofStatePath x hx) t = x t := by
  ext i; exact TrajectorySpace.toStatePath_apply (TrajectorySpace.ofStatePath x hx) ht i

/-- Constant trajectory in `TrajectorySpace T` taking value `x₀` throughout `[0, T]`. -/
noncomputable def TrajectorySpace.const (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 8)) :
    TrajectorySpace T := WithLp.toLp 1 fun i ↦ ContinuousMap.const (Icc (0 : ℝ) T) (x₀ i)

/-- Coordinate evaluation of `TrajectorySpace.const`. -/
@[simp] theorem TrajectorySpace.const_apply (T : ℝ) (x₀ : EuclideanSpace ℝ (Fin 8))
    (i : Fin 8) (t : Icc (0 : ℝ) T) : TrajectorySpace.const T x₀ i t = x₀ i := by rfl

/-- On `[0, T]`, `toStatePath` of `TrajectorySpace.const T x₀` equals `x₀`. -/
@[simp] theorem TrajectorySpace.toStatePath_const {T : ℝ} (x₀ : EuclideanSpace ℝ (Fin 8))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    TrajectorySpace.toStatePath T (TrajectorySpace.const T x₀) t = x₀ := by
  ext i; rw [TrajectorySpace.toStatePath_apply _ ht, TrajectorySpace.const_apply]

/-! ### Part 2: Cylinder Sets, Partial Lipschitz Constants, and Coordinatewise Contraction -/

/-- Bounded nonnegative state-space cylinder with positive population lower bounds `NhMin`,
`NrMin` and coordinate upper bounds `m`. -/
def CylinderSet (m : Fin 8 → ℝ) (NhMin NrMin : ℝ) : Set (EuclideanSpace ℝ (Fin 8)) :=
  {x | x ∈ nonnegRegion ∧ NhMin ≤ totalHuman x ∧ NrMin ≤ totalRodent x ∧ ∀ i : Fin 8, x i ≤ m i}

/-- Unapplied definitional equality for `CylinderSet`. -/
theorem cylinderSet_def (m : Fin 8 → ℝ) (NhMin NrMin : ℝ) :
    CylinderSet m NhMin NrMin = {x | x ∈ nonnegRegion ∧ NhMin ≤ totalHuman x ∧
      NrMin ≤ totalRodent x ∧ ∀ i : Fin 8, x i ≤ m i} := by rfl

/-- Membership characterization for `CylinderSet`. -/
@[simp] theorem mem_cylinderSet_iff {m : Fin 8 → ℝ} {NhMin NrMin : ℝ}
    {x : EuclideanSpace ℝ (Fin 8)} :
    x ∈ CylinderSet m NhMin NrMin ↔
      x ∈ nonnegRegion ∧ NhMin ≤ totalHuman x ∧ NrMin ≤ totalRodent x ∧
        ∀ i : Fin 8, x i ≤ m i := by rfl

private lemma cyl_nonneg {m : Fin 8 → ℝ} {NhMin NrMin : ℝ} {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ CylinderSet m NhMin NrMin) : x ∈ nonnegRegion := (mem_cylinderSet_iff.mp hx).1
private lemma cyl_nh_le {m : Fin 8 → ℝ} {NhMin NrMin : ℝ} {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ CylinderSet m NhMin NrMin) : NhMin ≤ totalHuman x := (mem_cylinderSet_iff.mp hx).2.1
private lemma cyl_nr_le {m : Fin 8 → ℝ} {NhMin NrMin : ℝ} {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ CylinderSet m NhMin NrMin) : NrMin ≤ totalRodent x :=
  (mem_cylinderSet_iff.mp hx).2.2.1
private lemma cyl_coord_le {m : Fin 8 → ℝ} {NhMin NrMin : ℝ} {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ CylinderSet m NhMin NrMin) (i : Fin 8) : x i ≤ m i :=
  (mem_cylinderSet_iff.mp hx).2.2.2 i

/-- Diagonal partial Lipschitz constants $L_1, \dots, L_8$ for $G_1, \dots, G_8$. -/
noncomputable def partialLipschitzConst (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) : Fin 8 → ℝ
  | 0 => (p.β1 ^ α * m 7 + p.β2 ^ α * m 2) / NhMin + p.μh ^ α + uMax 0
  | 1 => k1 p α
  | 2 => p.μh ^ α + p.δh ^ α + p.γ ^ α + uMax 1 + uMax 2
  | 3 => k3 p α
  | 4 => p.μh ^ α
  | 5 => p.β3 ^ α * m 7 / NrMin + p.μr ^ α
  | 6 => k4 p α
  | 7 => k5 p α

/-- Partial Lipschitz constant $L_1$. -/
@[simp] theorem partialLipschitzConst_zero (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) : partialLipschitzConst p α m NhMin NrMin uMax 0 =
      (p.β1 ^ α * m 7 + p.β2 ^ α * m 2) / NhMin + p.μh ^ α + uMax 0 := by rfl
/-- Partial Lipschitz constant $L_2$. -/
@[simp] theorem partialLipschitzConst_one (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) :
    partialLipschitzConst p α m NhMin NrMin uMax 1 = k1 p α := by rfl
/-- Partial Lipschitz constant $L_3$. -/
@[simp] theorem partialLipschitzConst_two (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) : partialLipschitzConst p α m NhMin NrMin uMax 2 =
      p.μh ^ α + p.δh ^ α + p.γ ^ α + uMax 1 + uMax 2 := by rfl
/-- Partial Lipschitz constant $L_4$. -/
@[simp] theorem partialLipschitzConst_three (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) :
    partialLipschitzConst p α m NhMin NrMin uMax 3 = k3 p α := by rfl
/-- Partial Lipschitz constant $L_5$. -/
@[simp] theorem partialLipschitzConst_four (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) :
    partialLipschitzConst p α m NhMin NrMin uMax 4 = p.μh ^ α := by rfl
/-- Partial Lipschitz constant $L_6$. -/
@[simp] theorem partialLipschitzConst_five (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) : partialLipschitzConst p α m NhMin NrMin uMax 5 =
      p.β3 ^ α * m 7 / NrMin + p.μr ^ α := by rfl
/-- Partial Lipschitz constant $L_7$. -/
@[simp] theorem partialLipschitzConst_six (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) :
    partialLipschitzConst p α m NhMin NrMin uMax 6 = k4 p α := by rfl
/-- Partial Lipschitz constant $L_8$. -/
@[simp] theorem partialLipschitzConst_seven (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) :
    partialLipschitzConst p α m NhMin NrMin uMax 7 = k5 p α := by rfl

/-- Nonnegativity of `partialLipschitzConst` under nonnegative rates, bounds, and positive minimum
populations. -/
theorem partialLipschitzConst_nonneg {p : MonkeypoxRates} {α : ℝ} {m : Fin 8 → ℝ}
    {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ}
    (hp : p.IsNonneg) (hm : ∀ j, 0 ≤ m j) (hNh : 0 < NhMin) (hNr : 0 < NrMin)
    (hu : ∀ k, 0 ≤ uMax k) (i : Fin 8) :
    0 ≤ partialLipschitzConst p α m NhMin NrMin uMax i := by
  rcases MonkeypoxRates.isNonneg_iff.mp hp with
    ⟨_, _, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hm2 := hm 2; have hm7 := hm 7; have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
  revert i; refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [partialLipschitzConst] <;>
    try simp only [k1_apply, k3_apply, k4_apply, k5_apply]
  all_goals positivity

/-- Coordinate kernel $G_i(t, z)$ holding the ambient state `x` (including denominators $N_h(x)$,
$N_r(x)$ and all other compartments) fixed while varying the $i$-th scalar variable `z`. -/
noncomputable def frozenCoordDrift (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) (z : ℝ) : ℝ :=
  match i with
  | 0 => p.θh ^ α - (p.β1 ^ α * ir x + p.β2 ^ α * ih x) * z / totalHuman x -
      p.μh ^ α * z + p.φ ^ α * qh x - u 0 * z
  | 1 => (p.β1 ^ α * ir x + p.β2 ^ α * ih x) * sh x / totalHuman x - k1 p α * z
  | 2 => p.α1 ^ α * eh x - (p.μh ^ α + p.δh ^ α + p.γ ^ α) * z - u 1 * z - u 2 * z
  | 3 => p.α2 ^ α * eh x - k3 p α * z + u 2 * ih x
  | 4 => p.γ ^ α * ih x + p.τ ^ α * qh x - p.μh ^ α * z + u 0 * sh x + u 1 * ih x
  | 5 => p.θr ^ α - p.β3 ^ α * z * ir x / totalRodent x - p.μr ^ α * z
  | 6 => p.β3 ^ α * sr x * ir x / totalRodent x - k4 p α * z
  | 7 => p.α3 ^ α * er x - k5 p α * z

private noncomputable def frozenCoordSlope (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) : ℝ :=
  match i with
  | 0 => -((p.β1 ^ α * ir x + p.β2 ^ α * ih x) / totalHuman x + p.μh ^ α + u 0)
  | 1 => -k1 p α
  | 2 => -(p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2)
  | 3 => -k3 p α
  | 4 => -p.μh ^ α
  | 5 => -(p.β3 ^ α * ir x / totalRodent x + p.μr ^ α)
  | 6 => -k4 p α
  | 7 => -k5 p α

private lemma frozenCoordDrift_eq_add_slope (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) (z : ℝ) :
    frozenCoordDrift p α u x i z =
      controlledDrift p α u x i + frozenCoordSlope p α u x i * (z - x i) := by
  revert i; refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp only [frozenCoordDrift, frozenCoordSlope, ← sh_apply, sh_controlledDrift]; ring
  · simp only [frozenCoordDrift, frozenCoordSlope, ← eh_apply, eh_controlledDrift, k1_apply]; ring
  · simp only [frozenCoordDrift, frozenCoordSlope, ← ih_apply, ih_controlledDrift]; ring
  · simp only [frozenCoordDrift, frozenCoordSlope, ← qh_apply, qh_controlledDrift, k3_apply]; ring
  · simp only [frozenCoordDrift, frozenCoordSlope, ← rh_apply, rh_controlledDrift]; ring
  · simp only [frozenCoordDrift, frozenCoordSlope, ← sr_apply, sr_controlledDrift]; ring
  · simp only [frozenCoordDrift, frozenCoordSlope, ← er_apply, er_controlledDrift, k4_apply]; ring
  · simp only [frozenCoordDrift, frozenCoordSlope, ← ir_apply, ir_controlledDrift, k5_apply]; ring

/-- At $z = x_i$, `frozenCoordDrift` coincides with the $i$-th coordinate of `controlledDrift`. -/
@[simp] theorem frozenCoordDrift_self (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ)
    (x : EuclideanSpace ℝ (Fin 8)) (i : Fin 8) :
    frozenCoordDrift p α u x i (x i) = controlledDrift p α u x i := by
  rw [frozenCoordDrift_eq_add_slope, sub_self, mul_zero, add_zero]

/-- Induced Nemytskii operator on `C(Icc 0 T, ℝ)` for the $i$-th frozen-denominator coordinate
kernel along continuous ambient state and control paths. -/
noncomputable def frozenCoordMap {T : ℝ} (p : MonkeypoxRates) (α : ℝ)
    (u : ℝ → Fin 3 → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8))
    (hu_cont : ContinuousOn u (Icc 0 T)) (hx_cont : ContinuousOn x (Icc 0 T))
    (hNh : ∀ t ∈ Icc 0 T, totalHuman (x t) ≠ 0) (hNr : ∀ t ∈ Icc 0 T, totalRodent (x t) ≠ 0)
    (i : Fin 8) (z : C(Icc (0 : ℝ) T, ℝ)) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t ↦ frozenCoordDrift p α (u t.1) (x t.1) i (z t), by
    have hsl : ContinuousOn (fun s ↦ frozenCoordSlope p α (u s) (x s) i) (Icc 0 T) := by
      have hih : ContinuousOn (fun s ↦ ih (x s)) (Icc 0 T) := by
        simpa only [Function.comp_def, ihCLM_apply] using ihCLM.continuous.comp_continuousOn hx_cont
      have hir : ContinuousOn (fun s ↦ ir (x s)) (Icc 0 T) := by
        simpa only [Function.comp_def, irCLM_apply] using irCLM.continuous.comp_continuousOn hx_cont
      have hH : ContinuousOn (fun s ↦ totalHuman (x s)) (Icc 0 T) := by
        simpa only [Function.comp_def, totalHumanCLM_apply] using
          totalHumanCLM.continuous.comp_continuousOn hx_cont
      have hR : ContinuousOn (fun s ↦ totalRodent (x s)) (Icc 0 T) := by
        simpa only [Function.comp_def, totalRodentCLM_apply] using
          totalRodentCLM.continuous.comp_continuousOn hx_cont
      revert i; refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · exact (((((continuousOn_const.mul hir).add (continuousOn_const.mul hih)).div hH hNh).add
          continuousOn_const).add ((continuous_apply 0).comp_continuousOn hu_cont)).neg
      · exact continuousOn_const
      · exact ((continuousOn_const.add ((continuous_apply 1).comp_continuousOn hu_cont)).add
          ((continuous_apply 2).comp_continuousOn hu_cont)).neg
      · exact continuousOn_const
      · exact continuousOn_const
      · exact (((continuousOn_const.mul hir).div hR hNr).add continuousOn_const).neg
      · exact continuousOn_const
      · exact continuousOn_const
    have hg := (EuclideanSpace.proj i).continuous.comp_continuousOn
      (continuousOn_controlledDrift_comp (p := p) (α := α) hu_cont hx_cont hNh hNr)
    have hxi := (EuclideanSpace.proj i).continuous.comp_continuousOn hx_cont
    have heq : (fun t : Icc (0 : ℝ) T ↦ frozenCoordDrift p α (u t.1) (x t.1) i (z t)) =
        fun t : Icc (0 : ℝ) T ↦ controlledDrift p α (u t.1) (x t.1) i +
          frozenCoordSlope p α (u t.1) (x t.1) i * (z t - x t.1 i) := by
      ext t; exact frozenCoordDrift_eq_add_slope _ _ _ _ _ _
    rw [heq]
    exact (continuousOn_iff_continuous_domRestrict.mp hg).add
      ((continuousOn_iff_continuous_domRestrict.mp hsl).mul
        (z.continuous.sub (continuousOn_iff_continuous_domRestrict.mp hxi)))⟩

/-- Pointwise Lipschitz bound for `frozenCoordDrift` with constant `partialLipschitzConst`. -/
theorem abs_frozenCoordDrift_sub_le {p : MonkeypoxRates} {α : ℝ} {m : Fin 8 → ℝ}
    {NhMin NrMin : ℝ} {uMax u : Fin 3 → ℝ} {x : EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsNonneg) (hNh : 0 < NhMin) (hNr : 0 < NrMin) (hx : x ∈ CylinderSet m NhMin NrMin)
    (hu : ∀ k, 0 ≤ u k ∧ u k ≤ uMax k) (i : Fin 8) (z z₁ : ℝ) :
    |frozenCoordDrift p α u x i z - frozenCoordDrift p α u x i z₁| ≤
      partialLipschitzConst p α m NhMin NrMin uMax i * |z - z₁| := by
  have hsub : frozenCoordDrift p α u x i z - frozenCoordDrift p α u x i z₁ =
      frozenCoordSlope p α u x i * (z - z₁) := by
    rw [frozenCoordDrift_eq_add_slope, frozenCoordDrift_eq_add_slope]; ring
  rw [hsub, abs_mul]; clear hsub
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rcases MonkeypoxRates.isNonneg_iff.mp hp with
    ⟨_, _, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hx_nn := mem_nonnegRegion_iff_forall.mp (cyl_nonneg hx)
  have hx_Nh := cyl_nh_le hx; have hx_Nr := cyl_nr_le hx
  have hih0 : 0 ≤ ih x := by rw [ih_apply]; exact hx_nn 2
  have hir0 : 0 ≤ ir x := by rw [ir_apply]; exact hx_nn 7
  have hih_m : ih x ≤ m 2 := by rw [ih_apply]; exact cyl_coord_le hx 2
  have hir_m : ir x ≤ m 7 := by rw [ir_apply]; exact cyl_coord_le hx 7
  have hm2 : 0 ≤ m 2 := hih0.trans hih_m; have hm7 : 0 ≤ m 7 := hir0.trans hir_m
  have rβ1 := Real.rpow_nonneg hβ1 α; have rβ2 := Real.rpow_nonneg hβ2 α
  have rβ3 := Real.rpow_nonneg hβ3 α; have rγ := Real.rpow_nonneg hγ α
  have rμh := Real.rpow_nonneg hμh α; have rμr := Real.rpow_nonneg hμr α
  have rδh := Real.rpow_nonneg hδh α
  have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
  revert i; refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [frozenCoordSlope, partialLipschitzConst] <;> rw [abs_neg]
  · rw [abs_of_nonneg (add_nonneg (add_nonneg (div_nonneg
      (add_nonneg (mul_nonneg rβ1 hir0) (mul_nonneg rβ2 hih0)) (hNh.trans_le hx_Nh).le) rμh)
      hu0.1)]
    have hdiv := div_le_div₀ (add_nonneg (mul_nonneg rβ1 hm7) (mul_nonneg rβ2 hm2))
      (add_le_add (mul_le_mul_of_nonneg_left hir_m rβ1) (mul_le_mul_of_nonneg_left hih_m rβ2))
      hNh hx_Nh
    linarith [hu0.2]
  · rw [k1_apply, abs_of_nonneg (by positivity)]
  · rw [abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg rμh rδh) rγ)
      hu1.1) hu2.1)]; linarith [hu1.2, hu2.2]
  · rw [k3_apply, abs_of_nonneg (by positivity)]
  · rw [abs_of_nonneg rμh]
  · rw [abs_of_nonneg (add_nonneg (div_nonneg (mul_nonneg rβ3 hir0) (hNr.trans_le hx_Nr).le) rμr)]
    linarith [div_le_div₀ (mul_nonneg rβ3 hm7) (mul_le_mul_of_nonneg_left hir_m rβ3) hNr hx_Nr]
  · rw [k4_apply, abs_of_nonneg (by positivity)]
  · rw [k5_apply, abs_of_nonneg (by positivity)]

/-- Supremum-norm `LipschitzWith` and `ContractingWith` bounds on `C(Icc 0 T, ℝ)` for all eight
coordinate kernels $G_1, \dots, G_8$ with constants $L_1, \dots, L_8$. -/
theorem coord_frozenDrift_lipschitz_and_contraction {p : MonkeypoxRates} {α T : ℝ}
    {m : Fin 8 → ℝ} {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ}
    {u : ℝ → Fin 3 → ℝ} {x : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsNonneg) (hm : ∀ j, 0 ≤ m j) (hNh : 0 < NhMin) (hNr : 0 < NrMin)
    (huMax : ∀ k, 0 ≤ uMax k) (hu_c : ContinuousOn u (Icc 0 T)) (hx_c : ContinuousOn x (Icc 0 T))
    (hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k ∧ u t k ≤ uMax k)
    (hx : ∀ t ∈ Icc 0 T, x t ∈ CylinderSet m NhMin NrMin) (i : Fin 8) :
    let Lᵢ := partialLipschitzConst p α m NhMin NrMin uMax i
    let Fᵢ := frozenCoordMap p α u x hu_c hx_c
      (fun t ht ↦ (hNh.trans_le (mem_cylinderSet_iff.mp (hx t ht)).2.1).ne')
      (fun t ht ↦ (hNr.trans_le (mem_cylinderSet_iff.mp (hx t ht)).2.2.1).ne') i
    LipschitzWith (Real.toNNReal Lᵢ) Fᵢ ∧
      (Lᵢ < 1 → ContractingWith (Real.toNNReal Lᵢ) Fᵢ) := by
  intro Lᵢ Fᵢ
  have hL_nn : 0 ≤ Lᵢ := partialLipschitzConst_nonneg hp hm hNh hNr huMax i
  have hlip : LipschitzWith (Real.toNNReal Lᵢ) Fᵢ := by
    refine LipschitzWith.of_dist_le' fun z z₁ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, ContinuousMap.norm_le _ (mul_nonneg hL_nn (norm_nonneg _))]
    intro ⟨t, ht⟩
    exact (abs_frozenCoordDrift_sub_le hp hNh hNr (hx t ht) (hu t ht) i _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (z - z₁) ⟨t, ht⟩) hL_nn)
  exact ⟨hlip, fun hlt ↦ ⟨Real.toNNReal_lt_one.mpr hlt, hlip⟩⟩

private lemma abs_incidence_sub_le {Bx By Bmax sx sy Ax Ay Nmin : ℝ}
    (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) (hAx : 0 ≤ Ax) (hAy : 0 ≤ Ay)
    (hBy0 : 0 ≤ By) (hBy : By ≤ Bmax) (hN : 0 < Nmin)
    (h1 : Nmin ≤ sx + Ax) (h2 : Nmin ≤ sy + Ay) :
    |Bx * sx / (sx + Ax) - By * sy / (sy + Ay)| ≤
      |Bx - By| + (Bmax / Nmin) * (|sx - sy| + |Ax - Ay|) := by
  have hNx : 0 < sx + Ax := hN.trans_le h1
  have hNy : 0 < sy + Ay := hN.trans_le h2
  have hprod : 0 < (sx + Ax) * (sy + Ay) := mul_pos hNx hNy
  have hBmax0 : 0 ≤ Bmax := hBy0.trans hBy
  have hq : |sx / (sx + Ax) - sy / (sy + Ay)| ≤ (|sx - sy| + |Ax - Ay|) / Nmin := by
    have heq : sx / (sx + Ax) - sy / (sy + Ay) =
        (Ay * (sx - sy) - sy * (Ax - Ay)) / ((sx + Ax) * (sy + Ay)) := by
      field_simp [hNx.ne', hNy.ne']; ring
    rw [heq, abs_div, abs_of_pos hprod]
    have hnum : |Ay * (sx - sy) - sy * (Ax - Ay)| ≤ (sy + Ay) * (|sx - sy| + |Ax - Ay|) := by
      have hsub := abs_sub (Ay * (sx - sy)) (sy * (Ax - Ay))
      rw [abs_mul, abs_mul, abs_of_nonneg hAy, abs_of_nonneg hsy] at hsub
      linarith [mul_le_mul_of_nonneg_right (show Ay ≤ sy + Ay by linarith) (abs_nonneg (sx - sy)),
        mul_le_mul_of_nonneg_right (show sy ≤ sy + Ay by linarith) (abs_nonneg (Ax - Ay))]
    calc |Ay * (sx - sy) - sy * (Ax - Ay)| / ((sx + Ax) * (sy + Ay))
        ≤ (sy + Ay) * (|sx - sy| + |Ax - Ay|) / ((sx + Ax) * (sy + Ay)) :=
          div_le_div_of_nonneg_right hnum hprod.le
      _ = (|sx - sy| + |Ax - Ay|) / (sx + Ax) := by
          rw [mul_comm (sx + Ax) (sy + Ay)]; exact mul_div_mul_left _ _ hNy.ne'
      _ ≤ (|sx - sy| + |Ax - Ay|) / Nmin :=
          div_le_div_of_nonneg_left (add_nonneg (abs_nonneg _) (abs_nonneg _)) hN h1
  have hsplit : Bx * sx / (sx + Ax) - By * sy / (sy + Ay) =
      (Bx - By) * (sx / (sx + Ax)) + By * (sx / (sx + Ax) - sy / (sy + Ay)) := by ring
  have hfrac : |sx / (sx + Ax)| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hsx hNx.le)]; exact (div_le_one hNx).mpr (by linarith)
  have hp1 : |(Bx - By) * (sx / (sx + Ax))| ≤ |Bx - By| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)).trans_eq (mul_one _)
  have hp2 : |By * (sx / (sx + Ax) - sy / (sy + Ay))| ≤
      (Bmax / Nmin) * (|sx - sy| + |Ax - Ay|) := by
    rw [abs_mul, abs_of_nonneg hBy0]
    exact (mul_le_mul hBy hq (abs_nonneg _) hBmax0).trans_eq (by ring)
  rw [hsplit]
  linarith [abs_add_le ((Bx - By) * (sx / (sx + Ax))) (By * (sx / (sx + Ax) - sy / (sy + Ay)))]

/-- Lipschitz and Banach contraction properties for $G_1$ (`sh`) with constant $L_1$, covering
both frozen denominators (pointwise and on `C(Icc 0 T, ℝ)`) and the true coupled denominator
$N_h = S_h + E_h + I_h + Q_h + R_h$ on `CylinderSet`. -/
theorem sh_controlledDrift_lipschitz_and_contraction {p : MonkeypoxRates} {α T : ℝ}
    {m : Fin 8 → ℝ} {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ}
    (hp : p.IsNonneg) (hm : ∀ j, 0 ≤ m j) (hNh : 0 < NhMin) (hNr : 0 < NrMin)
    (huMax : ∀ k, 0 ≤ uMax k) :
    let L₁ := partialLipschitzConst p α m NhMin NrMin uMax 0
    (∀ (u : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 8)) (z z₁ : ℝ),
      (∀ k, 0 ≤ u k ∧ u k ≤ uMax k) → x ∈ CylinderSet m NhMin NrMin →
      |frozenCoordDrift p α u x 0 z - frozenCoordDrift p α u x 0 z₁| ≤ L₁ * |z - z₁|) ∧
    (∀ (u : Fin 3 → ℝ) (x x₁ : EuclideanSpace ℝ (Fin 8)),
      (∀ k, 0 ≤ u k ∧ u k ≤ uMax k) →
      x ∈ CylinderSet m NhMin NrMin → x₁ ∈ CylinderSet m NhMin NrMin →
      eh x = eh x₁ → ih x = ih x₁ → qh x = qh x₁ → rh x = rh x₁ → ir x = ir x₁ →
      |sh (controlledDrift p α u x) - sh (controlledDrift p α u x₁)| ≤ L₁ * |sh x - sh x₁|) ∧
    (∀ (u : ℝ → Fin 3 → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin 8))
      (hu_c : ContinuousOn u (Icc 0 T)) (hx_c : ContinuousOn x (Icc 0 T))
      (_hu : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k ∧ u t k ≤ uMax k)
      (hx : ∀ t ∈ Icc 0 T, x t ∈ CylinderSet m NhMin NrMin),
      let F₁ := frozenCoordMap p α u x hu_c hx_c
        (fun t ht ↦ (hNh.trans_le (mem_cylinderSet_iff.mp (hx t ht)).2.1).ne')
        (fun t ht ↦ (hNr.trans_le (mem_cylinderSet_iff.mp (hx t ht)).2.2.1).ne') 0
      LipschitzWith (Real.toNNReal L₁) F₁ ∧
        (L₁ < 1 → ContractingWith (Real.toNNReal L₁) F₁)) := by
  intro L₁
  refine ⟨fun u x z z₁ hu hx ↦ abs_frozenCoordDrift_sub_le hp hNh hNr hx hu 0 z z₁, ?_,
    fun u x hu_c hx_c hu hx ↦
      coord_frozenDrift_lipschitz_and_contraction hp hm hNh hNr huMax hu_c hx_c hu hx 0⟩
  intro u x x₁ hu hx hx₁ heh hih hqh hrh hir
  rcases MonkeypoxRates.isNonneg_iff.mp hp with ⟨_, _, hβ1, hβ2, _, _, _, _, _, _, _, hμh, _, _, _⟩
  have hx_nn := mem_nonnegRegion_iff_forall.mp (cyl_nonneg hx)
  have hx₁_nn := mem_nonnegRegion_iff_forall.mp (cyl_nonneg hx₁)
  let A : ℝ := eh x + ih x + qh x + rh x
  have hA_nn : 0 ≤ A := by
    dsimp only [A]; rw [eh_apply, ih_apply, qh_apply, rh_apply]
    linarith [hx_nn 1, hx_nn 2, hx_nn 3, hx_nn 4]
  have hNh_x : totalHuman x = sh x + A := by rw [totalHuman_apply]; dsimp only [A]; ring
  have hNh_x₁ : totalHuman x₁ = sh x₁ + A := by
    rw [totalHuman_apply, ← heh, ← hih, ← hqh, ← hrh]; dsimp only [A]; ring
  let B := p.β1 ^ α * ir x + p.β2 ^ α * ih x
  have hdiff : sh (controlledDrift p α u x) - sh (controlledDrift p α u x₁) =
      -((B * sh x / (sh x + A) - B * sh x₁ / (sh x₁ + A)) + (p.μh ^ α + u 0) * (sh x - sh x₁)) := by
    dsimp only [B]; rw [sh_controlledDrift, sh_controlledDrift, hNh_x, hNh_x₁, ← hir, ← hih, ← hqh]
    ring
  have hB0 : 0 ≤ B := add_nonneg
    (mul_nonneg (Real.rpow_nonneg hβ1 α) (by rw [ir_apply]; exact hx_nn 7))
    (mul_nonneg (Real.rpow_nonneg hβ2 α) (by rw [ih_apply]; exact hx_nn 2))
  have hBle : B ≤ p.β1 ^ α * m 7 + p.β2 ^ α * m 2 := add_le_add
    (mul_le_mul_of_nonneg_left (by rw [ir_apply]; exact cyl_coord_le hx 7) (Real.rpow_nonneg hβ1 α))
    (mul_le_mul_of_nonneg_left (by rw [ih_apply]; exact cyl_coord_le hx 2) (Real.rpow_nonneg hβ2 α))
  have ht1 := abs_incidence_sub_le (Bx := B) (By := B)
    (by rw [sh_apply]; exact hx_nn 0) (by rw [sh_apply]; exact hx₁_nn 0) hA_nn hA_nn hB0 hBle hNh
    (hNh_x ▸ cyl_nh_le hx) (hNh_x₁ ▸ cyl_nh_le hx₁)
  rw [sub_self, sub_self, abs_zero, zero_add, add_zero] at ht1
  have ht2 : |(p.μh ^ α + u 0) * (sh x - sh x₁)| ≤ (p.μh ^ α + uMax 0) * |sh x - sh x₁| := by
    rw [abs_mul, abs_of_nonneg (add_nonneg (Real.rpow_nonneg hμh α) (hu 0).1)]
    exact mul_le_mul_of_nonneg_right (by linarith [(hu 0).2]) (abs_nonneg _)
  rw [hdiff, abs_neg]; dsimp only [L₁, partialLipschitzConst]
  linarith [abs_add_le (B * sh x / (sh x + A) - B * sh x₁ / (sh x₁ + A))
    ((p.μh ^ α + u 0) * (sh x - sh x₁))]

/-! ### Part 3: Full Coupled Lipschitz Matrix, Picard Iteration, and Repaired Theorems -/

private noncomputable def driftLipschitzMatrix (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) (i j : Fin 8) : ℝ :=
  let Hm := (p.β1 ^ α * m 7 + p.β2 ^ α * m 2) / NhMin
  let Rm := p.β3 ^ α * m 7 / NrMin
  match i with
  | 0 => match j with
    | 0 => Hm + p.μh ^ α + uMax 0 | 1 => Hm | 2 => Hm + p.β2 ^ α | 3 => Hm + p.φ ^ α
    | 4 => Hm | 5 => 0 | 6 => 0 | 7 => p.β1 ^ α
  | 1 => match j with
    | 0 => Hm | 1 => Hm + (p.α1 ^ α + p.α2 ^ α + p.μh ^ α) | 2 => Hm + p.β2 ^ α | 3 => Hm
    | 4 => Hm | 5 => 0 | 6 => 0 | 7 => p.β1 ^ α
  | 2 => match j with
    | 0 => 0 | 1 => p.α1 ^ α | 2 => p.μh ^ α + p.δh ^ α + p.γ ^ α + uMax 1 + uMax 2 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
  | 3 => match j with
    | 0 => 0 | 1 => p.α2 ^ α | 2 => uMax 2 | 3 => p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α
    | 4 => 0 | 5 => 0 | 6 => 0 | 7 => 0
  | 4 => match j with
    | 0 => uMax 0 | 1 => 0 | 2 => p.γ ^ α + uMax 1 | 3 => p.τ ^ α
    | 4 => p.μh ^ α | 5 => 0 | 6 => 0 | 7 => 0
  | 5 => match j with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => Rm + p.μr ^ α | 6 => Rm | 7 => Rm + p.β3 ^ α
  | 6 => match j with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => Rm | 6 => Rm + (p.μr ^ α + p.α3 ^ α) | 7 => Rm + p.β3 ^ α
  | 7 => match j with
    | 0 => 0 | 1 => 0 | 2 => 0 | 3 => 0
    | 4 => 0 | 5 => 0 | 6 => p.α3 ^ α | 7 => p.μr ^ α + p.δr ^ α

/-- Explicit column-sum Lipschitz constants on `CylinderSet m NhMin NrMin` accounting for all
cross-compartment and population-denominator couplings in `controlledDrift`. -/
noncomputable def coupledLipschitzConst (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) : Fin 8 → ℝ :=
  let Hm := (p.β1 ^ α * m 7 + p.β2 ^ α * m 2) / NhMin
  let Rm := p.β3 ^ α * m 7 / NrMin
  fun
  | 0 => 2 * Hm + p.μh ^ α + 2 * uMax 0
  | 1 => 2 * Hm + 2 * p.α1 ^ α + 2 * p.α2 ^ α + p.μh ^ α
  | 2 => 2 * Hm + 2 * p.β2 ^ α + p.μh ^ α + p.δh ^ α + 2 * p.γ ^ α + 2 * uMax 1 + 2 * uMax 2
  | 3 => 2 * Hm + 2 * p.φ ^ α + 2 * p.τ ^ α + p.μh ^ α + p.δh ^ α
  | 4 => 2 * Hm + p.μh ^ α
  | 5 => 2 * Rm + p.μr ^ α
  | 6 => 2 * Rm + p.μr ^ α + 2 * p.α3 ^ α
  | 7 => 2 * p.β1 ^ α + 2 * Rm + 2 * p.β3 ^ α + p.μr ^ α + p.δr ^ α

/-- Definitional evaluation of `coupledLipschitzConst`. -/
theorem coupledLipschitzConst_def (p : MonkeypoxRates) (α : ℝ) (m : Fin 8 → ℝ)
    (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) :
    coupledLipschitzConst p α m NhMin NrMin uMax =
      let Hm := (p.β1 ^ α * m 7 + p.β2 ^ α * m 2) / NhMin
      let Rm := p.β3 ^ α * m 7 / NrMin
      fun
      | 0 => 2 * Hm + p.μh ^ α + 2 * uMax 0
      | 1 => 2 * Hm + 2 * p.α1 ^ α + 2 * p.α2 ^ α + p.μh ^ α
      | 2 => 2 * Hm + 2 * p.β2 ^ α + p.μh ^ α + p.δh ^ α + 2 * p.γ ^ α + 2 * uMax 1 +
          2 * uMax 2
      | 3 => 2 * Hm + 2 * p.φ ^ α + 2 * p.τ ^ α + p.μh ^ α + p.δh ^ α
      | 4 => 2 * Hm + p.μh ^ α
      | 5 => 2 * Rm + p.μr ^ α
      | 6 => 2 * Rm + p.μr ^ α + 2 * p.α3 ^ α
      | 7 => 2 * p.β1 ^ α + 2 * Rm + 2 * p.β3 ^ α + p.μr ^ α + p.δr ^ α := by rfl

private lemma sum_driftLipschitzMatrix_eq_coupledLipschitzConst (p : MonkeypoxRates) (α : ℝ)
    (m : Fin 8 → ℝ) (NhMin NrMin : ℝ) (uMax : Fin 3 → ℝ) (j : Fin 8) :
    ∑ i : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax i j =
      coupledLipschitzConst p α m NhMin NrMin uMax j := by
  rw [Fin.sum_univ_eight]; revert j; refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [driftLipschitzMatrix, coupledLipschitzConst]; ring)

private lemma driftLipschitzMatrix_nonneg {p : MonkeypoxRates} {α : ℝ} {m : Fin 8 → ℝ}
    {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ}
    (hp : p.IsNonneg) (hm : ∀ j, 0 ≤ m j) (hNh : 0 < NhMin) (hNr : 0 < NrMin)
    (hu : ∀ k, 0 ≤ uMax k) (i j : Fin 8) :
    0 ≤ driftLipschitzMatrix p α m NhMin NrMin uMax i j := by
  rcases MonkeypoxRates.isNonneg_iff.mp hp with
    ⟨_, _, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hm2 := hm 2; have hm7 := hm 7; have hu0 := hu 0; have hu1 := hu 1; have hu2 := hu 2
  revert i j; refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    dsimp only [driftLipschitzMatrix] <;> positivity

/-- Nonnegativity of `coupledLipschitzConst` under nonnegative parameters and positive minimum
populations. -/
theorem coupledLipschitzConst_nonneg {p : MonkeypoxRates} {α : ℝ} {m : Fin 8 → ℝ}
    {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ}
    (hp : p.IsNonneg) (hm : ∀ j, 0 ≤ m j) (hNh : 0 < NhMin) (hNr : 0 < NrMin)
    (hu : ∀ k, 0 ≤ uMax k) (j : Fin 8) :
    0 ≤ coupledLipschitzConst p α m NhMin NrMin uMax j := by
  rw [← sum_driftLipschitzMatrix_eq_coupledLipschitzConst]
  exact Finset.sum_nonneg fun i _ ↦ driftLipschitzMatrix_nonneg hp hm hNh hNr hu i j

private lemma abs_lin4 {a b c d x y z w A B C D : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B)
    (hc : |c| ≤ C) (hd : |d| ≤ D) :
    |a * x + b * y + c * z + d * w| ≤ A * |x| + B * |y| + C * |z| + D * |w| := by
  have h1 := abs_add_le (a * x + b * y + c * z) (d * w)
  have h2 := abs_add_le (a * x + b * y) (c * z)
  have h3 := abs_add_le (a * x) (b * y)
  rw [abs_mul] at h1 h2; rw [abs_mul, abs_mul] at h3
  linarith [mul_le_mul_of_nonneg_right ha (abs_nonneg x),
    mul_le_mul_of_nonneg_right hb (abs_nonneg y),
    mul_le_mul_of_nonneg_right hc (abs_nonneg z),
    mul_le_mul_of_nonneg_right hd (abs_nonneg w)]

private lemma abs_controlledDrift_coord_sub_le {p : MonkeypoxRates} {α : ℝ} {m : Fin 8 → ℝ}
    {NhMin NrMin : ℝ} {uMax u : Fin 3 → ℝ} {x y : EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsNonneg) (hNh : 0 < NhMin) (hNr : 0 < NrMin) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ uMax k)
    (hx : x ∈ CylinderSet m NhMin NrMin) (hy : y ∈ CylinderSet m NhMin NrMin) (i : Fin 8) :
    |controlledDrift p α u x i - controlledDrift p α u y i| ≤
      ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax i j * |x j - y j| := by
  rcases MonkeypoxRates.isNonneg_iff.mp hp with
    ⟨_, _, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have rβ1 := Real.rpow_nonneg hβ1 α; have rβ2 := Real.rpow_nonneg hβ2 α
  have rβ3 := Real.rpow_nonneg hβ3 α; have rα1 := Real.rpow_nonneg hα1 α
  have rα2 := Real.rpow_nonneg hα2 α; have rα3 := Real.rpow_nonneg hα3 α
  have rφ := Real.rpow_nonneg hφ α; have rτ := Real.rpow_nonneg hτ α
  have rγ := Real.rpow_nonneg hγ α; have rμh := Real.rpow_nonneg hμh α
  have rμr := Real.rpow_nonneg hμr α
  have hx_nn := mem_nonnegRegion_iff_forall.mp (cyl_nonneg hx)
  have hy_nn := mem_nonnegRegion_iff_forall.mp (cyl_nonneg hy)
  let Hm := (p.β1 ^ α * m 7 + p.β2 ^ α * m 2) / NhMin
  let Rm := p.β3 ^ α * m 7 / NrMin
  have hHm_nn : 0 ≤ Hm := div_nonneg (add_nonneg
    (mul_nonneg rβ1 ((hy_nn 7).trans (cyl_coord_le hy 7)))
    (mul_nonneg rβ2 ((hy_nn 2).trans (cyl_coord_le hy 2)))) hNh.le
  have hRm_nn : 0 ≤ Rm :=
    div_nonneg (mul_nonneg rβ3 ((hy_nn 7).trans (cyl_coord_le hy 7))) hNr.le
  let Λh : EuclideanSpace ℝ (Fin 8) → ℝ :=
    fun z ↦ (p.β1 ^ α * ir z + p.β2 ^ α * ih z) * sh z / totalHuman z
  let Λr : EuclideanSpace ℝ (Fin 8) → ℝ :=
    fun z ↦ p.β3 ^ α * sr z * ir z / totalRodent z
  have hΛh_le : |Λh x - Λh y| ≤
      Hm * (|x 0 - y 0| + |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3| + |x 4 - y 4|) +
        p.β2 ^ α * |x 2 - y 2| + p.β1 ^ α * |x 7 - y 7| := by
    let Ax := x 1 + x 2 + x 3 + x 4; let Ay := y 1 + y 2 + y 3 + y 4
    have hNhx : totalHuman x = x 0 + Ax := by
      rw [totalHuman_apply, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply]; dsimp only [Ax]; ring
    have hNhy : totalHuman y = y 0 + Ay := by
      rw [totalHuman_apply, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply]; dsimp only [Ay]; ring
    have hinc := abs_incidence_sub_le (Bx := p.β1 ^ α * x 7 + p.β2 ^ α * x 2)
      (By := p.β1 ^ α * y 7 + p.β2 ^ α * y 2) (Bmax := p.β1 ^ α * m 7 + p.β2 ^ α * m 2)
      (hx_nn 0) (hy_nn 0)
      (add_nonneg (add_nonneg (add_nonneg (hx_nn 1) (hx_nn 2)) (hx_nn 3)) (hx_nn 4))
      (add_nonneg (add_nonneg (add_nonneg (hy_nn 1) (hy_nn 2)) (hy_nn 3)) (hy_nn 4))
      (add_nonneg (mul_nonneg rβ1 (hy_nn 7)) (mul_nonneg rβ2 (hy_nn 2)))
      (add_le_add (mul_le_mul_of_nonneg_left (cyl_coord_le hy 7) rβ1)
        (mul_le_mul_of_nonneg_left (cyl_coord_le hy 2) rβ2))
      hNh (hNhx ▸ cyl_nh_le hx) (hNhy ▸ cyl_nh_le hy)
    have hrew : Λh x - Λh y = (p.β1 ^ α * x 7 + p.β2 ^ α * x 2) * x 0 / (x 0 + Ax) -
        (p.β1 ^ α * y 7 + p.β2 ^ α * y 2) * y 0 / (y 0 + Ay) := by
      dsimp only [Λh]; rw [sh_apply, sh_apply, ih_apply, ih_apply, ir_apply, ir_apply, hNhx, hNhy]
    have hBdiff : |(p.β1 ^ α * x 7 + p.β2 ^ α * x 2) - (p.β1 ^ α * y 7 + p.β2 ^ α * y 2)| ≤
        p.β1 ^ α * |x 7 - y 7| + p.β2 ^ α * |x 2 - y 2| := by
      rw [show (p.β1 ^ α * x 7 + p.β2 ^ α * x 2) - (p.β1 ^ α * y 7 + p.β2 ^ α * y 2) =
          p.β1 ^ α * (x 7 - y 7) + p.β2 ^ α * (x 2 - y 2) by ring]
      simpa only [abs_mul, abs_of_nonneg rβ1, abs_of_nonneg rβ2] using
        abs_add_le (p.β1 ^ α * (x 7 - y 7)) (p.β2 ^ α * (x 2 - y 2))
    have hAdiff : |Ax - Ay| ≤ |x 1 - y 1| + |x 2 - y 2| + |x 3 - y 3| + |x 4 - y 4| := by
      rw [show Ax - Ay =
          1 * (x 1 - y 1) + 1 * (x 2 - y 2) + 1 * (x 3 - y 3) + 1 * (x 4 - y 4) by
        dsimp only [Ax, Ay]; ring]
      simpa only [one_mul] using abs_lin4 (a := 1) (b := 1) (c := 1) (d := 1)
        (A := 1) (B := 1) (C := 1) (D := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (x := x 1 - y 1) (y := x 2 - y 2) (z := x 3 - y 3) (w := x 4 - y 4)
    rw [hrew]; dsimp only [Hm] at hHm_nn ⊢
    linarith [mul_le_mul_of_nonneg_left hAdiff hHm_nn]
  have hΛr_le : |Λr x - Λr y| ≤
      Rm * (|x 5 - y 5| + |x 6 - y 6| + |x 7 - y 7|) + p.β3 ^ α * |x 7 - y 7| := by
    let Arx := x 6 + x 7; let Ary := y 6 + y 7
    have hNrx : totalRodent x = x 5 + Arx := by
      rw [totalRodent_apply, sr_apply, er_apply, ir_apply]; dsimp only [Arx]; ring
    have hNry : totalRodent y = y 5 + Ary := by
      rw [totalRodent_apply, sr_apply, er_apply, ir_apply]; dsimp only [Ary]; ring
    have hinc := abs_incidence_sub_le (Bx := p.β3 ^ α * x 7) (By := p.β3 ^ α * y 7)
      (Bmax := p.β3 ^ α * m 7) (hx_nn 5) (hy_nn 5) (add_nonneg (hx_nn 6) (hx_nn 7))
      (add_nonneg (hy_nn 6) (hy_nn 7)) (mul_nonneg rβ3 (hy_nn 7))
      (mul_le_mul_of_nonneg_left (cyl_coord_le hy 7) rβ3) hNr
      (hNrx ▸ cyl_nr_le hx) (hNry ▸ cyl_nr_le hy)
    have hrew : Λr x - Λr y = (p.β3 ^ α * x 7) * x 5 / (x 5 + Arx) -
        (p.β3 ^ α * y 7) * y 5 / (y 5 + Ary) := by
      dsimp only [Λr]; rw [sr_apply, sr_apply, ir_apply, ir_apply, hNrx, hNry]; ring
    have hBdiff : |p.β3 ^ α * x 7 - p.β3 ^ α * y 7| = p.β3 ^ α * |x 7 - y 7| := by
      rw [← mul_sub, abs_mul, abs_of_nonneg rβ3]
    have hAdiff : |Arx - Ary| ≤ |x 6 - y 6| + |x 7 - y 7| := by
      simpa only [Arx, Ary, show x 6 + x 7 - (y 6 + y 7) = (x 6 - y 6) + (x 7 - y 7) by ring] using
        abs_add_le (x 6 - y 6) (x 7 - y 7)
    rw [hrew]; dsimp only [Rm] at hRm_nn ⊢
    linarith [mul_le_mul_of_nonneg_left hAdiff hRm_nn]
  rw [Fin.sum_univ_eight]; revert i; refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hrow : ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax 0 j * |x j - y j| =
        (Hm + p.μh ^ α + uMax 0) * |x 0 - y 0| + Hm * |x 1 - y 1| +
          (Hm + p.β2 ^ α) * |x 2 - y 2| + (Hm + p.φ ^ α) * |x 3 - y 3| +
          Hm * |x 4 - y 4| + p.β1 ^ α * |x 7 - y 7| := by
      rw [Fin.sum_univ_eight]; dsimp only [driftLipschitzMatrix]; ring
    rw [Fin.sum_univ_eight] at hrow; rw [hrow, ← sh_apply, ← sh_apply]
    rw [show sh (controlledDrift p α u x) - sh (controlledDrift p α u y) =
        (-1) * (Λh x - Λh y) + (-(p.μh ^ α + u 0)) * (x 0 - y 0) +
          p.φ ^ α * (x 3 - y 3) + 0 * 0 by
      dsimp only [Λh]; rw [sh_controlledDrift, sh_controlledDrift, sh_apply, sh_apply, qh_apply,
        qh_apply]; ring]
    have hb := abs_lin4 (a := -1) (b := -(p.μh ^ α + u 0)) (c := p.φ ^ α) (d := 0)
      (A := 1) (B := p.μh ^ α + uMax 0) (C := p.φ ^ α) (D := 0) (by norm_num)
      (by rw [abs_neg, abs_of_nonneg (add_nonneg rμh (hu 0).1)]; linarith [(hu 0).2])
      (abs_of_nonneg rφ).le (by norm_num) (x := Λh x - Λh y) (y := x 0 - y 0) (z := x 3 - y 3)
      (w := 0)
    simp only [add_zero, abs_zero, mul_zero, one_mul] at hb ⊢
    dsimp only [Hm] at hΛh_le; linarith
  · have hrow : ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax 1 j * |x j - y j| =
        Hm * |x 0 - y 0| + (Hm + (p.α1 ^ α + p.α2 ^ α + p.μh ^ α)) * |x 1 - y 1| +
          (Hm + p.β2 ^ α) * |x 2 - y 2| + Hm * |x 3 - y 3| + Hm * |x 4 - y 4| +
          p.β1 ^ α * |x 7 - y 7| := by
      rw [Fin.sum_univ_eight]; dsimp only [driftLipschitzMatrix]; ring
    rw [Fin.sum_univ_eight] at hrow; rw [hrow, ← eh_apply, ← eh_apply]
    rw [show eh (controlledDrift p α u x) - eh (controlledDrift p α u y) =
        1 * (Λh x - Λh y) + (-(p.α1 ^ α + p.α2 ^ α + p.μh ^ α)) * (x 1 - y 1) + 0 * 0 + 0 * 0 by
      dsimp only [Λh]; rw [eh_controlledDrift, eh_controlledDrift, eh_apply, eh_apply]; ring]
    have hb := abs_lin4 (a := 1) (b := -(p.α1 ^ α + p.α2 ^ α + p.μh ^ α)) (c := 0) (d := 0)
      (A := 1) (B := p.α1 ^ α + p.α2 ^ α + p.μh ^ α) (C := 0) (D := 0) (by norm_num)
      (by rw [abs_neg, abs_of_nonneg (by positivity)]) (by norm_num) (by norm_num)
      (x := Λh x - Λh y) (y := x 1 - y 1) (z := 0) (w := 0)
    simp only [add_zero, abs_zero, mul_zero, one_mul] at hb ⊢
    dsimp only [Hm] at hΛh_le; linarith
  · have hrow : ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax 2 j * |x j - y j| =
        p.α1 ^ α * |x 1 - y 1| +
          (p.μh ^ α + p.δh ^ α + p.γ ^ α + uMax 1 + uMax 2) * |x 2 - y 2| := by
      rw [Fin.sum_univ_eight]; dsimp only [driftLipschitzMatrix]; ring
    rw [Fin.sum_univ_eight] at hrow; rw [hrow, ← ih_apply, ← ih_apply]
    rw [show ih (controlledDrift p α u x) - ih (controlledDrift p α u y) =
        p.α1 ^ α * (x 1 - y 1) +
          (-(p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2)) * (x 2 - y 2) + 0 * 0 + 0 * 0 by
      rw [ih_controlledDrift, ih_controlledDrift, eh_apply, eh_apply, ih_apply, ih_apply]; ring]
    have hb := abs_lin4 (a := p.α1 ^ α) (b := -(p.μh ^ α + p.δh ^ α + p.γ ^ α + u 1 + u 2))
      (c := 0) (d := 0) (A := p.α1 ^ α) (B := p.μh ^ α + p.δh ^ α + p.γ ^ α + uMax 1 + uMax 2)
      (C := 0) (D := 0) (abs_of_nonneg rα1).le
      (by rw [abs_neg, abs_of_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg rμh
        (Real.rpow_nonneg hδh α)) rγ) (hu 1).1) (hu 2).1)]; linarith [(hu 1).2, (hu 2).2])
      (by norm_num) (by norm_num) (x := x 1 - y 1) (y := x 2 - y 2) (z := 0) (w := 0)
    simp only [add_zero, abs_zero, mul_zero] at hb ⊢; exact hb
  · have hrow : ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax 3 j * |x j - y j| =
        p.α2 ^ α * |x 1 - y 1| + uMax 2 * |x 2 - y 2| +
          (p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) * |x 3 - y 3| := by
      rw [Fin.sum_univ_eight]; dsimp only [driftLipschitzMatrix]; ring
    rw [Fin.sum_univ_eight] at hrow; rw [hrow, ← qh_apply, ← qh_apply]
    rw [show qh (controlledDrift p α u x) - qh (controlledDrift p α u y) =
        p.α2 ^ α * (x 1 - y 1) + u 2 * (x 2 - y 2) +
          (-(p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α)) * (x 3 - y 3) + 0 * 0 by
      rw [qh_controlledDrift, qh_controlledDrift, eh_apply, eh_apply, ih_apply, ih_apply,
        qh_apply, qh_apply]; ring]
    have hb := abs_lin4 (a := p.α2 ^ α) (b := u 2)
      (c := -(p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α)) (d := 0)
      (A := p.α2 ^ α) (B := uMax 2)
      (C := p.φ ^ α + p.τ ^ α + p.μh ^ α + p.δh ^ α) (D := 0) (abs_of_nonneg rα2).le
      (by rw [abs_of_nonneg (hu 2).1]; exact (hu 2).2)
      (by rw [abs_neg, abs_of_nonneg (by positivity)]) (by norm_num)
      (x := x 1 - y 1) (y := x 2 - y 2) (z := x 3 - y 3) (w := 0)
    simp only [add_zero, abs_zero, mul_zero] at hb ⊢; exact hb
  · have hrow : ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax 4 j * |x j - y j| =
        uMax 0 * |x 0 - y 0| + (p.γ ^ α + uMax 1) * |x 2 - y 2| + p.τ ^ α * |x 3 - y 3| +
          p.μh ^ α * |x 4 - y 4| := by
      rw [Fin.sum_univ_eight]; dsimp only [driftLipschitzMatrix]; ring
    rw [Fin.sum_univ_eight] at hrow; rw [hrow, ← rh_apply, ← rh_apply]
    rw [show rh (controlledDrift p α u x) - rh (controlledDrift p α u y) =
        u 0 * (x 0 - y 0) + (p.γ ^ α + u 1) * (x 2 - y 2) + p.τ ^ α * (x 3 - y 3) +
          (-p.μh ^ α) * (x 4 - y 4) by
      rw [rh_controlledDrift, rh_controlledDrift, sh_apply, sh_apply, ih_apply, ih_apply,
        qh_apply, qh_apply, rh_apply, rh_apply]; ring]
    exact abs_lin4 (a := u 0) (b := p.γ ^ α + u 1) (c := p.τ ^ α) (d := -p.μh ^ α)
      (A := uMax 0) (B := p.γ ^ α + uMax 1) (C := p.τ ^ α) (D := p.μh ^ α)
      (by rw [abs_of_nonneg (hu 0).1]; exact (hu 0).2)
      (by rw [abs_of_nonneg (add_nonneg rγ (hu 1).1)]; linarith [(hu 1).2])
      (abs_of_nonneg rτ).le (by rw [abs_neg, abs_of_nonneg rμh])
  · have hrow : ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax 5 j * |x j - y j| =
        (Rm + p.μr ^ α) * |x 5 - y 5| + Rm * |x 6 - y 6| + (Rm + p.β3 ^ α) * |x 7 - y 7| := by
      rw [Fin.sum_univ_eight]; dsimp only [driftLipschitzMatrix]; ring
    rw [Fin.sum_univ_eight] at hrow; rw [hrow, ← sr_apply, ← sr_apply]
    rw [show sr (controlledDrift p α u x) - sr (controlledDrift p α u y) =
        (-1) * (Λr x - Λr y) + (-p.μr ^ α) * (x 5 - y 5) + 0 * 0 + 0 * 0 by
      dsimp only [Λr]; rw [sr_controlledDrift, sr_controlledDrift, sr_apply, sr_apply]; ring]
    have hb := abs_lin4 (a := -1) (b := -p.μr ^ α) (c := 0) (d := 0)
      (A := 1) (B := p.μr ^ α) (C := 0) (D := 0)
      (by norm_num) (by rw [abs_neg, abs_of_nonneg rμr]) (by norm_num) (by norm_num)
      (x := Λr x - Λr y) (y := x 5 - y 5) (z := 0) (w := 0)
    simp only [add_zero, abs_zero, mul_zero, one_mul] at hb ⊢
    dsimp only [Rm] at hΛr_le; linarith
  · have hrow : ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax 6 j * |x j - y j| =
        Rm * |x 5 - y 5| + (Rm + (p.μr ^ α + p.α3 ^ α)) * |x 6 - y 6| +
          (Rm + p.β3 ^ α) * |x 7 - y 7| := by
      rw [Fin.sum_univ_eight]; dsimp only [driftLipschitzMatrix]; ring
    rw [Fin.sum_univ_eight] at hrow; rw [hrow, ← er_apply, ← er_apply]
    rw [show er (controlledDrift p α u x) - er (controlledDrift p α u y) =
        1 * (Λr x - Λr y) + (-(p.μr ^ α + p.α3 ^ α)) * (x 6 - y 6) + 0 * 0 + 0 * 0 by
      dsimp only [Λr]; rw [er_controlledDrift, er_controlledDrift, er_apply, er_apply]; ring]
    have hb := abs_lin4 (a := 1) (b := -(p.μr ^ α + p.α3 ^ α)) (c := 0) (d := 0)
      (A := 1) (B := p.μr ^ α + p.α3 ^ α) (C := 0) (D := 0)
      (by norm_num) (by rw [abs_neg, abs_of_nonneg (by positivity)]) (by norm_num) (by norm_num)
      (x := Λr x - Λr y) (y := x 6 - y 6) (z := 0) (w := 0)
    simp only [add_zero, abs_zero, mul_zero, one_mul] at hb ⊢
    dsimp only [Rm] at hΛr_le; linarith
  · have hrow : ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax 7 j * |x j - y j| =
        p.α3 ^ α * |x 6 - y 6| + (p.μr ^ α + p.δr ^ α) * |x 7 - y 7| := by
      rw [Fin.sum_univ_eight]; dsimp only [driftLipschitzMatrix]; ring
    rw [Fin.sum_univ_eight] at hrow; rw [hrow, ← ir_apply, ← ir_apply]
    rw [show ir (controlledDrift p α u x) - ir (controlledDrift p α u y) =
        p.α3 ^ α * (x 6 - y 6) + (-(p.μr ^ α + p.δr ^ α)) * (x 7 - y 7) + 0 * 0 + 0 * 0 by
      rw [ir_controlledDrift, ir_controlledDrift, er_apply, er_apply, ir_apply, ir_apply]; ring]
    have hb := abs_lin4 (a := p.α3 ^ α) (b := -(p.μr ^ α + p.δr ^ α)) (c := 0) (d := 0)
      (A := p.α3 ^ α) (B := p.μr ^ α + p.δr ^ α) (C := 0) (D := 0)
      (abs_of_nonneg rα3).le (by rw [abs_neg, abs_of_nonneg (by positivity)]) (by norm_num)
      (by norm_num) (x := x 6 - y 6) (y := x 7 - y 7) (z := 0) (w := 0)
    simp only [add_zero, abs_zero, mul_zero] at hb ⊢; exact hb

/-- Full coupled $\ell^1$ Lipschitz continuity of `controlledDrift` on `CylinderSet m NhMin NrMin`
with explicit column-sum constants `coupledLipschitzConst`. -/
theorem sum_abs_controlledDrift_sub_le {p : MonkeypoxRates} {α : ℝ} {m : Fin 8 → ℝ}
    {NhMin NrMin : ℝ} {uMax u : Fin 3 → ℝ} {x y : EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsNonneg) (hNh : 0 < NhMin) (hNr : 0 < NrMin) (hu : ∀ k, 0 ≤ u k ∧ u k ≤ uMax k)
    (hx : x ∈ CylinderSet m NhMin NrMin) (hy : y ∈ CylinderSet m NhMin NrMin) :
    ∑ i : Fin 8, |controlledDrift p α u x i - controlledDrift p α u y i| ≤
      ∑ j : Fin 8, coupledLipschitzConst p α m NhMin NrMin uMax j * |x j - y j| := by
  calc ∑ i : Fin 8, |controlledDrift p α u x i - controlledDrift p α u y i|
      ≤ ∑ i : Fin 8, ∑ j : Fin 8,
          driftLipschitzMatrix p α m NhMin NrMin uMax i j * |x j - y j| :=
        Finset.sum_le_sum fun i _ ↦ abs_controlledDrift_coord_sub_le hp hNh hNr hu hx hy i
    _ = ∑ j : Fin 8, (∑ i : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax i j) *
          |x j - y j| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
    _ = ∑ j : Fin 8, coupledLipschitzConst p α m NhMin NrMin uMax j * |x j - y j| :=
        Finset.sum_congr rfl fun j _ ↦ by rw [sum_driftLipschitzMatrix_eq_coupledLipschitzConst]

/-- Atangana–Baleanu Volterra Picard operator mapping `x` to
$t \mapsto x_0 + \prescript{\mathrm{AB}}{0}I^\alpha(s \mapsto G(s, x(s)))(t)$. -/
noncomputable def abPicardMap (p : MonkeypoxRates) (α B : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (x : ℝ → EuclideanSpace ℝ (Fin 8)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 8) :=
  x₀ + MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (x s)) t

/-- Recursive Picard sequence $X_0(t) = x_0$, $X_{n+1} = \mathrm{abPicardMap}(X_n)$. -/
noncomputable def picardIter (p : MonkeypoxRates) (α B : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) : ℕ → ℝ → EuclideanSpace ℝ (Fin 8)
  | 0 => fun _ ↦ x₀
  | n + 1 => abPicardMap p α B u x₀ (picardIter p α B u x₀ n)

/-- Consecutive Picard differences $\Psi_0 = X_0$ and $\Psi_{n+1} = X_{n+1} - X_n$. -/
noncomputable def picardDiff (p : MonkeypoxRates) (α B : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) : ℕ → ℝ → EuclideanSpace ℝ (Fin 8)
  | 0 => picardIter p α B u x₀ 0
  | n + 1 => fun t ↦ picardIter p α B u x₀ (n + 1) t - picardIter p α B u x₀ n t

/-- Exact telescoping sum recovering the $n$-th Picard iterate from $\Psi_0, \dots, \Psi_n$. -/
theorem picardIter_eq_sum_picardDiff (p : MonkeypoxRates) (α B : ℝ) (u : ℝ → Fin 3 → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 8)) (n : ℕ) (t : ℝ) :
    picardIter p α B u x₀ n t = ∑ k ∈ Finset.range (n + 1), picardDiff p α B u x₀ k t := by
  induction n with
  | zero => simp [picardDiff]
  | succ n ih_rec => rw [Finset.sum_range_succ, ← ih_rec]; dsimp only [picardDiff]; abel

/-- Integral difference representation for consecutive Picard differences $\Psi_{n+2}$. -/
theorem picardDiff_succ_eq_abIntegral_sub {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} {n : ℕ} (hα0 : 0 < α)
    (hg_n : ContinuousOn (fun s ↦ controlledDrift p α (u s) (picardIter p α B u x₀ n s)) (Icc 0 T))
    (hg_succ : ContinuousOn
      (fun s ↦ controlledDrift p α (u s) (picardIter p α B u x₀ (n + 1) s)) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
      picardDiff p α B u x₀ (n + 2) t =
        MeasureTheory.abIntegral α B 0
          (fun s ↦ controlledDrift p α (u s) (picardIter p α B u x₀ (n + 1) s) -
            controlledDrift p α (u s) (picardIter p α B u x₀ n s)) t := fun t ht ↦ by
  change abPicardMap p α B u x₀ (picardIter p α B u x₀ (n + 1)) t -
      abPicardMap p α B u x₀ (picardIter p α B u x₀ n) t = _
  dsimp only [abPicardMap]
  rw [add_sub_add_left_eq_sub, ← MeasureTheory.abIntegral_sub
    ((hg_succ.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0)
    ((hg_n.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0)]
  rfl

private lemma abs_abIntegral_le_of_bdd {α B T t M : ℝ} {g : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (ht : t ∈ Icc (0 : ℝ) T) (hM0 : 0 ≤ M)
    (hM : ∀ s ∈ Icc (0 : ℝ) T, |g s| ≤ M) :
    |MeasureTheory.abIntegral α B 0 g t| ≤
      ((1 - α) / B + T ^ α / (B * Real.Gamma α)) * M := by
  have h1 := MeasureTheory.norm_abIntegral_le (a := 0) hα0 hα1 hB ht.1 fun s hs ↦
    (Real.norm_eq_abs (g s)).trans_le (hM s ⟨hs.1, hs.2.trans ht.2⟩)
  rw [Real.norm_eq_abs, sub_zero] at h1
  have hBG : 0 < B * Real.Gamma α := mul_pos hB (Real.Gamma_pos_of_pos hα0)
  exact h1.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (div_le_div_of_nonneg_right (Real.rpow_le_rpow ht.1 ht.2 hα0.le) hBG.le))
    hM0)

private noncomputable def abPicardTrajectory {T : ℝ} (p : MonkeypoxRates) (α B : ℝ)
    (u : ℝ → Fin 3 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 8)) (X : TrajectorySpace T)
    (hα0 : 0 < α) (hT : 0 ≤ T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hNh : ∀ t ∈ Icc 0 T, totalHuman (TrajectorySpace.toStatePath T X t) ≠ 0)
    (hNr : ∀ t ∈ Icc 0 T, totalRodent (TrajectorySpace.toStatePath T X t) ≠ 0) :
    TrajectorySpace T :=
  TrajectorySpace.ofStatePath (abPicardMap p α B u x₀ (TrajectorySpace.toStatePath T X))
    (continuousOn_const.add ((continuousOn_controlledDrift_comp (p := p) (α := α) hu_cont
      (TrajectorySpace.continuousOn_toStatePath T X) hNh hNr).abIntegral hα0 hT))

private lemma abPicardTrajectory_apply {T : ℝ} (p : MonkeypoxRates) (α B : ℝ)
    (u : ℝ → Fin 3 → ℝ) (x₀ : EuclideanSpace ℝ (Fin 8)) (X : TrajectorySpace T)
    (hα0 : 0 < α) (hT : 0 ≤ T) (hu_cont : ContinuousOn u (Icc 0 T))
    (hNh : ∀ t ∈ Icc 0 T, totalHuman (TrajectorySpace.toStatePath T X t) ≠ 0)
    (hNr : ∀ t ∈ Icc 0 T, totalRodent (TrajectorySpace.toStatePath T X t) ≠ 0)
    (i : Fin 8) (t : Icc (0 : ℝ) T) :
    abPicardTrajectory p α B u x₀ X hα0 hT hu_cont hNh hNr i t =
      abPicardMap p α B u x₀ (TrajectorySpace.toStatePath T X) t.1 i := rfl

private lemma trajectory_picard_diff_le {p : MonkeypoxRates} {α B T : ℝ}
    {m : Fin 8 → ℝ} {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {X Y : TrajectorySpace T}
    (hp : p.IsNonneg) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (hT : 0 ≤ T)
    (hNh : 0 < NhMin) (hNr : 0 < NrMin) (hu_cont : ContinuousOn u (Icc 0 T))
    (hu_bdd : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k ∧ u t k ≤ uMax k)
    (hX_cyl : ∀ t ∈ Icc 0 T, TrajectorySpace.toStatePath T X t ∈ CylinderSet m NhMin NrMin)
    (hY_cyl : ∀ t ∈ Icc 0 T, TrajectorySpace.toStatePath T Y t ∈ CylinderSet m NhMin NrMin) :
    let FX := abPicardTrajectory p α B u x₀ X hα0 hT hu_cont
      (fun s hs ↦ (hNh.trans_le (cyl_nh_le (hX_cyl s hs))).ne')
      (fun s hs ↦ (hNr.trans_le (cyl_nr_le (hX_cyl s hs))).ne')
    let FY := abPicardTrajectory p α B u x₀ Y hα0 hT hu_cont
      (fun s hs ↦ (hNh.trans_le (cyl_nh_le (hY_cyl s hs))).ne')
      (fun s hs ↦ (hNr.trans_le (cyl_nr_le (hY_cyl s hs))).ne')
    ∑ i : Fin 8, ‖FX i - FY i‖ ≤
      ∑ j : Fin 8, (((1 - α) / B + T ^ α / (B * Real.Gamma α)) *
        coupledLipschitzConst p α m NhMin NrMin uMax j) * ‖X j - Y j‖ := by
  intro FX FY
  let x := TrajectorySpace.toStatePath T X; let y := TrajectorySpace.toStatePath T Y
  have hgx : ContinuousOn (fun s ↦ controlledDrift p α (u s) (x s)) (Icc 0 T) :=
    continuousOn_controlledDrift_comp hu_cont (TrajectorySpace.continuousOn_toStatePath T X)
      (fun s hs ↦ (hNh.trans_le (cyl_nh_le (hX_cyl s hs))).ne')
      (fun s hs ↦ (hNr.trans_le (cyl_nr_le (hX_cyl s hs))).ne')
  have hgy : ContinuousOn (fun s ↦ controlledDrift p α (u s) (y s)) (Icc 0 T) :=
    continuousOn_controlledDrift_comp hu_cont (TrajectorySpace.continuousOn_toStatePath T Y)
      (fun s hs ↦ (hNh.trans_le (cyl_nh_le (hY_cyl s hs))).ne')
      (fun s hs ↦ (hNr.trans_le (cyl_nr_le (hY_cyl s hs))).ne')
  let K := (1 - α) / B + T ^ α / (B * Real.Gamma α)
  have hK_nn : 0 ≤ K := add_nonneg (div_nonneg (sub_nonneg.mpr hα1) hB.le)
    (div_nonneg (Real.rpow_nonneg hT α) (mul_pos hB (Real.Gamma_pos_of_pos hα0)).le)
  have hm_nn : ∀ j, 0 ≤ m j := fun j ↦
    (mem_nonnegRegion_iff_forall.mp (cyl_nonneg (hX_cyl 0 ⟨le_rfl, hT⟩)) j).trans
      (cyl_coord_le (hX_cyl 0 ⟨le_rfl, hT⟩) j)
  have huMax_nn : ∀ k, 0 ≤ uMax k := fun k ↦
    (hu_bdd 0 ⟨le_rfl, hT⟩ k).1.trans (hu_bdd 0 ⟨le_rfl, hT⟩ k).2
  have hcoord : ∀ i : Fin 8, ‖FX i - FY i‖ ≤
      K * ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax i j * ‖X j - Y j‖ := fun i ↦ by
    let Mi := ∑ j : Fin 8, driftLipschitzMatrix p α m NhMin NrMin uMax i j * ‖X j - Y j‖
    have hMi_nn : 0 ≤ Mi := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (driftLipschitzMatrix_nonneg hp hm_nn hNh hNr huMax_nn i j) (norm_nonneg _)
    rw [ContinuousMap.norm_le _ (mul_nonneg hK_nn hMi_nn)]
    intro ⟨t, ht⟩
    have hdiff_t : (FX i - FY i) ⟨t, ht⟩ = MeasureTheory.abIntegral α B 0
        (fun s ↦ controlledDrift p α (u s) (x s) i - controlledDrift p α (u s) (y s) i) t := by
      change abPicardMap p α B u x₀ x t i - abPicardMap p α B u x₀ y t i = _
      dsimp only [abPicardMap]
      have h1 : (x₀ + MeasureTheory.abIntegral α B 0
            (fun s ↦ controlledDrift p α (u s) (x s)) t) i -
          (x₀ + MeasureTheory.abIntegral α B 0
            (fun s ↦ controlledDrift p α (u s) (y s)) t) i =
          (EuclideanSpace.proj i)
            (MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (x s)) t -
              MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (y s)) t) := by
        simp [map_sub]
      rw [h1, ← MeasureTheory.abIntegral_sub
        ((hgx.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0)
        ((hgy.mono (Icc_subset_Icc_right ht.2)).riemannLiouvilleIntegrable hα0),
        ← clm_comp_abIntegral_of_continuousOn (EuclideanSpace.proj i) hα0
          ((hgx.sub hgy).mono (Icc_subset_Icc_right ht.2))]
      rfl
    change |(FX i - FY i) ⟨t, ht⟩| ≤ K * Mi; rw [hdiff_t]
    refine abs_abIntegral_le_of_bdd hα0 hα1 hB ht hMi_nn fun s hs ↦ ?_
    refine (abs_controlledDrift_coord_sub_le hp hNh hNr (hu_bdd s hs) (hX_cyl s hs)
      (hY_cyl s hs) i).trans (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_
        (driftLipschitzMatrix_nonneg hp hm_nn hNh hNr huMax_nn i j))
    simpa only [x, y, TrajectorySpace.toStatePath_apply X hs j,
      TrajectorySpace.toStatePath_apply Y hs j, ContinuousMap.sub_apply, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (X j - Y j) ⟨s, hs⟩
  refine (Finset.sum_le_sum fun i _ ↦ hcoord i).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hswap : K * ∑ j : Fin 8, ∑ i : Fin 8,
        driftLipschitzMatrix p α m NhMin NrMin uMax i j * ‖X j - Y j‖ =
      ∑ j : Fin 8, (K * coupledLipschitzConst p α m NhMin NrMin uMax j) * ‖X j - Y j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_mul, sum_driftLipschitzMatrix_eq_coupledLipschitzConst, mul_assoc]
  exact hswap.le

/-- Uniqueness of continuous `IsControlledABVolterraSolution` trajectories remaining in
`CylinderSet m NhMin NrMin` under the coupled column-sum contraction condition. -/
theorem unique_controlledABVolterraSolution_on_cylinder {p : MonkeypoxRates} {α B T : ℝ}
    {m : Fin 8 → ℝ} {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)} {x y : ℝ → EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsNonneg) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (hNh : 0 < NhMin) (hNr : 0 < NrMin)
    (hu_cont : ContinuousOn u (Icc 0 T)) (hu_bdd : ∀ t ∈ Icc 0 T, ∀ k, 0 ≤ u t k ∧ u t k ≤ uMax k)
    (hx_sol : IsControlledABVolterraSolution p α B T u x₀ x)
    (hy_sol : IsControlledABVolterraSolution p α B T u x₀ y)
    (hx_cyl : ∀ t ∈ Icc 0 T, x t ∈ CylinderSet m NhMin NrMin)
    (hy_cyl : ∀ t ∈ Icc 0 T, y t ∈ CylinderSet m NhMin NrMin)
    (hcontr : ∀ j : Fin 8,
      ((1 - α) / B + T ^ α / (B * Real.Gamma α)) *
        coupledLipschitzConst p α m NhMin NrMin uMax j < 1) :
    ∀ t ∈ Icc 0 T, x t = y t := by
  intro t₀ ht₀
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  rcases isControlledABVolterraSolution_iff.mp hx_sol with ⟨hx_cont, hx_eq⟩
  rcases isControlledABVolterraSolution_iff.mp hy_sol with ⟨hy_cont, hy_eq⟩
  let X := TrajectorySpace.ofStatePath x hx_cont; let Y := TrajectorySpace.ofStatePath y hy_cont
  have hX_cyl : ∀ t ∈ Icc 0 T, TrajectorySpace.toStatePath T X t ∈ CylinderSet m NhMin NrMin :=
    fun t ht ↦ by rw [TrajectorySpace.toStatePath_ofStatePath hx_cont ht]; exact hx_cyl t ht
  have hY_cyl : ∀ t ∈ Icc 0 T, TrajectorySpace.toStatePath T Y t ∈ CylinderSet m NhMin NrMin :=
    fun t ht ↦ by rw [TrajectorySpace.toStatePath_ofStatePath hy_cont ht]; exact hy_cyl t ht
  have hle := trajectory_picard_diff_le (x₀ := x₀) hp hα0 hα1 hB hT hNh hNr hu_cont hu_bdd
    hX_cyl hY_cyl
  have hfix : ∀ (z : ℝ → EuclideanSpace ℝ (Fin 8)) (hz_c : ContinuousOn z (Icc 0 T))
      (hz_eq : ∀ t ∈ Icc 0 T,
        z t = x₀ + MeasureTheory.abIntegral α B 0 (fun s ↦ controlledDrift p α (u s) (z s)) t)
      (hNhz : ∀ s ∈ Icc 0 T,
        totalHuman (TrajectorySpace.toStatePath T (TrajectorySpace.ofStatePath z hz_c) s) ≠ 0)
      (hNrz : ∀ s ∈ Icc 0 T,
        totalRodent (TrajectorySpace.toStatePath T (TrajectorySpace.ofStatePath z hz_c) s) ≠ 0)
      (i : Fin 8),
      abPicardTrajectory p α B u x₀ (TrajectorySpace.ofStatePath z hz_c) hα0 hT hu_cont hNhz
        hNrz i = TrajectorySpace.ofStatePath z hz_c i := by
    intro z hz_c _ _ _ i; ext ⟨t, ht⟩
    rw [abPicardTrajectory_apply, TrajectorySpace.ofStatePath_apply]
    suffices hvec : abPicardMap p α B u x₀
        (TrajectorySpace.toStatePath T (TrajectorySpace.ofStatePath z hz_c)) t = z t by
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) hvec
    dsimp only [abPicardMap]; rw [‹∀ t ∈ Icc 0 T, z t = _› t ht]; congr 1
    exact MeasureTheory.abIntegral_congr
      (by rw [TrajectorySpace.toStatePath_ofStatePath hz_c ht]) fun s hs ↦ by
        rw [TrajectorySpace.toStatePath_ofStatePath hz_c ⟨hs.1.le, hs.2.le.trans ht.2⟩]
  have hsum_le : ∑ i : Fin 8, ‖X i - Y i‖ ≤
      ∑ j : Fin 8, (((1 - α) / B + T ^ α / (B * Real.Gamma α)) *
        coupledLipschitzConst p α m NhMin NrMin uMax j) * ‖X j - Y j‖ := by
    simpa only [X, Y, hfix x hx_cont hx_eq, hfix y hy_cont hy_eq] using hle
  have hzero : ∀ j : Fin 8, ‖X j - Y j‖ = 0 := by
    by_contra hnot; push Not at hnot; rcases hnot with ⟨j₀, hj₀⟩
    have hj₀_pos : 0 < ‖X j₀ - Y j₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj₀)
    have hlt : ∑ j : Fin 8, (((1 - α) / B + T ^ α / (B * Real.Gamma α)) *
        coupledLipschitzConst p α m NhMin NrMin uMax j) * ‖X j - Y j‖ <
        ∑ j : Fin 8, ‖X j - Y j‖ :=
      Finset.sum_lt_sum (fun j _ ↦ mul_le_of_le_one_left (norm_nonneg _) (hcontr j).le)
        ⟨j₀, Finset.mem_univ j₀, (mul_lt_iff_lt_one_left hj₀_pos).mpr (hcontr j₀)⟩
    linarith
  ext i
  exact sub_eq_zero.mp (norm_le_zero_iff.mp
    ((ContinuousMap.norm_coe_le_norm (X i - Y i) ⟨t₀, ht₀⟩).trans_eq (hzero i)))

/-- Closed $\ell^1$-ball inclusion lemma: if $r \le x_{0,i}$, $N_{h,\min} + r \le N_h(x_0)$,
$N_{r,\min} + r \le N_r(x_0)$, and $x_{0,i} + r \le m_i$, then every
`X ∈ Metric.closedBall (TrajectorySpace.const M₀ x₀) r` takes values in `CylinderSet`. -/
theorem closedBall_const_subset_cylinderSet {M₀ r : ℝ} {m : Fin 8 → ℝ} {NhMin NrMin : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)}
    (hx₀_r : ∀ i : Fin 8, r ≤ x₀ i) (hNh_r : NhMin + r ≤ totalHuman x₀)
    (hNr_r : NrMin + r ≤ totalRodent x₀) (hm_r : ∀ i : Fin 8, x₀ i + r ≤ m i)
    {X : TrajectorySpace M₀} (hX : X ∈ Metric.closedBall (TrajectorySpace.const M₀ x₀) r)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) M₀) :
    TrajectorySpace.toStatePath M₀ X t ∈ CylinderSet m NhMin NrMin := by
  rw [Metric.mem_closedBall, dist_eq_norm, TrajectorySpace.norm_eq_sum] at hX
  let xt := TrajectorySpace.toStatePath M₀ X t
  have hcoord : ∀ i : Fin 8, |xt i - x₀ i| ≤ ‖(X - TrajectorySpace.const M₀ x₀) i‖ := fun i ↦ by
    change |TrajectorySpace.toStatePath M₀ X t i - x₀ i| ≤ ‖X i - TrajectorySpace.const M₀ x₀ i‖
    simpa only [TrajectorySpace.toStatePath_apply X ht i, ContinuousMap.sub_apply,
      TrajectorySpace.const_apply, Real.norm_eq_abs] using
      ContinuousMap.norm_coe_le_norm (X i - TrajectorySpace.const M₀ x₀ i) ⟨t, ht⟩
  have hsum_le : ∑ i : Fin 8, |xt i - x₀ i| ≤ r :=
    (Finset.sum_le_sum fun i _ ↦ hcoord i).trans hX
  have hi_le_r : ∀ i : Fin 8, |xt i - x₀ i| ≤ r := fun i ↦
    (Finset.single_le_sum (fun j _ ↦ abs_nonneg (xt j - x₀ j)) (Finset.mem_univ i)).trans hsum_le
  rw [Fin.sum_univ_eight] at hsum_le; rw [mem_cylinderSet_iff]
  refine ⟨mem_nonnegRegion_iff_forall.mpr fun i ↦ by
      linarith [(abs_le.mp (hi_le_r i)).1, hx₀_r i], ?_, ?_, fun i ↦ by
      linarith [(abs_le.mp (hi_le_r i)).2, hm_r i]⟩
  · have hH : |totalHuman xt - totalHuman x₀| ≤
        |xt 0 - x₀ 0| + |xt 1 - x₀ 1| + |xt 2 - x₀ 2| + |xt 3 - x₀ 3| + |xt 4 - x₀ 4| := by
      have h1 := abs_lin4 (a := 1) (b := 1) (c := 1) (d := 1) (A := 1) (B := 1) (C := 1) (D := 1)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (x := xt 0 - x₀ 0) (y := xt 1 - x₀ 1) (z := xt 2 - x₀ 2) (w := xt 3 - x₀ 3)
      have h2 := abs_add_le (1 * (xt 0 - x₀ 0) + 1 * (xt 1 - x₀ 1) + 1 * (xt 2 - x₀ 2) +
        1 * (xt 3 - x₀ 3)) (xt 4 - x₀ 4)
      rw [totalHuman_apply, totalHuman_apply, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply,
        sh_apply, eh_apply, ih_apply, qh_apply, rh_apply,
        show xt 0 + xt 1 + xt 2 + xt 3 + xt 4 - (x₀ 0 + x₀ 1 + x₀ 2 + x₀ 3 + x₀ 4) =
          1 * (xt 0 - x₀ 0) + 1 * (xt 1 - x₀ 1) + 1 * (xt 2 - x₀ 2) +
            1 * (xt 3 - x₀ 3) + (xt 4 - x₀ 4) by ring]
      linarith
    linarith [(abs_le.mp hH).1, abs_nonneg (xt 5 - x₀ 5), abs_nonneg (xt 6 - x₀ 6),
      abs_nonneg (xt 7 - x₀ 7)]
  · have hR : |totalRodent xt - totalRodent x₀| ≤
        |xt 5 - x₀ 5| + |xt 6 - x₀ 6| + |xt 7 - x₀ 7| := by
      rw [totalRodent_apply, totalRodent_apply, sr_apply, er_apply, ir_apply, sr_apply, er_apply,
        ir_apply, show xt 5 + xt 6 + xt 7 - (x₀ 5 + x₀ 6 + x₀ 7) =
          1 * (xt 5 - x₀ 5) + 1 * (xt 6 - x₀ 6) + 1 * (xt 7 - x₀ 7) + 0 * 0 by ring]
      simpa only [one_mul, zero_mul, add_zero] using abs_lin4 (a := 1) (b := 1) (c := 1) (d := 0)
        (A := 1) (B := 1) (C := 1) (D := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (x := xt 5 - x₀ 5) (y := xt 6 - x₀ 6) (z := xt 7 - x₀ 7) (w := 0)
    linarith [(abs_le.mp hR).1, abs_nonneg (xt 0 - x₀ 0), abs_nonneg (xt 1 - x₀ 1),
      abs_nonneg (xt 2 - x₀ 2), abs_nonneg (xt 3 - x₀ 3), abs_nonneg (xt 4 - x₀ 4)]

/-- Banach fixed-point existence, uniqueness, geometric Picard difference decay, and remainder
convergence to zero on a closed ball in `TrajectorySpace M₀` lying inside `CylinderSet`. -/
theorem exists_controlledABVolterraSolution_on_ball {p : MonkeypoxRates} {α B M₀ r Lmax : ℝ}
    {m gMax : Fin 8 → ℝ} {NhMin NrMin : ℝ} {uMax : Fin 3 → ℝ} {u : ℝ → Fin 3 → ℝ}
    {x₀ : EuclideanSpace ℝ (Fin 8)}
    (hp : p.IsNonneg) (hα0 : 0 < α) (hα1 : α ≤ 1) (hB : 0 < B) (hM₀ : 0 ≤ M₀) (hr : 0 ≤ r)
    (hNh : 0 < NhMin) (hNr : 0 < NrMin) (hu_cont : ContinuousOn u (Icc 0 M₀))
    (hu_bdd : ∀ t ∈ Icc 0 M₀, ∀ k, 0 ≤ u t k ∧ u t k ≤ uMax k)
    (hball_cyl : ∀ X ∈ Metric.closedBall (TrajectorySpace.const M₀ x₀) r,
      ∀ t ∈ Icc 0 M₀, TrajectorySpace.toStatePath M₀ X t ∈ CylinderSet m NhMin NrMin)
    (hgMax_nn : ∀ i, 0 ≤ gMax i)
    (hgMax : ∀ t ∈ Icc 0 M₀, ∀ x ∈ CylinderSet m NhMin NrMin, ∀ i : Fin 8,
      |controlledDrift p α (u t) x i| ≤ gMax i)
    (hself : ((1 - α) / B + M₀ ^ α / (B * Real.Gamma α)) * (∑ i : Fin 8, gMax i) ≤ r)
    (hLmax_nn : 0 ≤ Lmax)
    (hLmax : ∀ j : Fin 8, coupledLipschitzConst p α m NhMin NrMin uMax j ≤ Lmax)
    (hcontr : ((1 - α) / B + M₀ ^ α / (B * Real.Gamma α)) * Lmax < 1) :
    let X₀ := TrajectorySpace.const M₀ x₀
    let q := ((1 - α) / B + M₀ ^ α / (B * Real.Gamma α)) * Lmax
    ∃ Xstar ∈ Metric.closedBall X₀ r,
      IsControlledABVolterraSolution p α B M₀ u x₀ (TrajectorySpace.toStatePath M₀ Xstar) ∧
      (∀ t ∈ Icc 0 M₀, TrajectorySpace.toStatePath M₀ Xstar t ∈ CylinderSet m NhMin NrMin) ∧
      (∀ Y ∈ Metric.closedBall X₀ r,
        IsControlledABVolterraSolution p α B M₀ u x₀ (TrajectorySpace.toStatePath M₀ Y) →
          Y = Xstar) ∧
      (∀ n : ℕ, ∀ t ∈ Icc 0 M₀,
        ∑ i : Fin 8, |picardDiff p α B u x₀ (n + 1) t i| ≤ r * q ^ n) ∧
      (∀ n : ℕ, ∀ t ∈ Icc 0 M₀,
        ∑ i : Fin 8, |TrajectorySpace.toStatePath M₀ Xstar t i - picardIter p α B u x₀ n t i| ≤
          r * q ^ n / (1 - q)) ∧
      (∀ t ∈ Icc 0 M₀, ∀ i : Fin 8,
        Tendsto (fun n : ℕ ↦
          |TrajectorySpace.toStatePath M₀ Xstar t i - picardIter p α B u x₀ n t i|)
          atTop (𝓝 0)) := by
  intro X₀ q
  let K := (1 - α) / B + M₀ ^ α / (B * Real.Gamma α)
  have hK_nn : 0 ≤ K := add_nonneg (div_nonneg (sub_nonneg.mpr hα1) hB.le)
    (div_nonneg (Real.rpow_nonneg hM₀ α) (mul_pos hB (Real.Gamma_pos_of_pos hα0)).le)
  have hq_nn : 0 ≤ q := mul_nonneg hK_nn hLmax_nn
  let Ball := Metric.closedBall X₀ r
  have hX₀_mem : X₀ ∈ Ball := Metric.mem_closedBall_self hr
  let _ : Nonempty Ball := ⟨⟨X₀, hX₀_mem⟩⟩
  have _ : CompleteSpace Ball := Metric.isClosed_closedBall.completeSpace_coe
  let Fval : Ball → TrajectorySpace M₀ := fun Z ↦
    abPicardTrajectory p α B u x₀ Z.1 hα0 hM₀ hu_cont
      (fun s hs ↦ (hNh.trans_le (cyl_nh_le (hball_cyl Z.1 Z.2 s hs))).ne')
      (fun s hs ↦ (hNr.trans_le (cyl_nr_le (hball_cyl Z.1 Z.2 s hs))).ne')
  have hF_mem : ∀ Z : Ball, Fval Z ∈ Ball := fun Z ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm, TrajectorySpace.norm_eq_sum]
    have hcoord : ∀ i : Fin 8, ‖(Fval Z - X₀) i‖ ≤ K * gMax i := fun i ↦ by
      change ‖Fval Z i - X₀ i‖ ≤ K * gMax i
      rw [ContinuousMap.norm_le _ (mul_nonneg hK_nn (hgMax_nn i))]
      intro ⟨t, ht⟩
      have hgx : ContinuousOn
          (fun s ↦ controlledDrift p α (u s) (TrajectorySpace.toStatePath M₀ Z.1 s)) (Icc 0 M₀) :=
        continuousOn_controlledDrift_comp hu_cont (TrajectorySpace.continuousOn_toStatePath M₀ Z.1)
          (fun s hs ↦ (hNh.trans_le (cyl_nh_le (hball_cyl Z.1 Z.2 s hs))).ne')
          (fun s hs ↦ (hNr.trans_le (cyl_nr_le (hball_cyl Z.1 Z.2 s hs))).ne')
      have heq_t : (Fval Z i - X₀ i) ⟨t, ht⟩ = MeasureTheory.abIntegral α B 0
          (fun s ↦ controlledDrift p α (u s) (TrajectorySpace.toStatePath M₀ Z.1 s) i) t := by
        change (x₀ + MeasureTheory.abIntegral α B 0
            (fun s ↦ controlledDrift p α (u s) (TrajectorySpace.toStatePath M₀ Z.1 s)) t) i -
          x₀ i = _
        have hp_eq : (x₀ + MeasureTheory.abIntegral α B 0
            (fun s ↦ controlledDrift p α (u s) (TrajectorySpace.toStatePath M₀ Z.1 s)) t) i - x₀ i =
            (EuclideanSpace.proj i) (MeasureTheory.abIntegral α B 0
              (fun s ↦ controlledDrift p α (u s) (TrajectorySpace.toStatePath M₀ Z.1 s)) t) := by
          simp
        rw [hp_eq, ← clm_comp_abIntegral_of_continuousOn (EuclideanSpace.proj i) hα0
          (hgx.mono (Icc_subset_Icc_right ht.2))]
        rfl
      change |(Fval Z i - X₀ i) ⟨t, ht⟩| ≤ K * gMax i; rw [heq_t]
      exact abs_abIntegral_le_of_bdd hα0 hα1 hB ht (hgMax_nn i) fun s hs ↦
        hgMax s hs _ (hball_cyl Z.1 Z.2 s hs) i
    exact (Finset.sum_le_sum fun i _ ↦ hcoord i).trans
      ((Finset.mul_sum _ _ _).symm.trans_le hself)
  let F : Ball → Ball := fun Z ↦ ⟨Fval Z, hF_mem Z⟩
  have hF_lip : LipschitzWith (Real.toNNReal q) F := by
    refine LipschitzWith.of_dist_le' fun Z W ↦ ?_
    change dist (Fval Z) (Fval W) ≤ q * dist Z.1 W.1
    rw [dist_eq_norm, dist_eq_norm, TrajectorySpace.norm_eq_sum, TrajectorySpace.norm_eq_sum]
    have h1 := trajectory_picard_diff_le (x₀ := x₀) hp hα0 hα1 hB hM₀ hNh hNr hu_cont hu_bdd
      (hball_cyl Z.1 Z.2) (hball_cyl W.1 W.2)
    calc ∑ i : Fin 8, ‖(Fval Z - Fval W) i‖
        = ∑ i : Fin 8, ‖Fval Z i - Fval W i‖ := rfl
      _ ≤ ∑ j : Fin 8, (K * coupledLipschitzConst p α m NhMin NrMin uMax j) * ‖Z.1 j - W.1 j‖ := h1
      _ ≤ ∑ j : Fin 8, q * ‖Z.1 j - W.1 j‖ := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hLmax j) hK_nn) (norm_nonneg _)
      _ = q * ∑ j : Fin 8, ‖(Z.1 - W.1) j‖ := by rw [← Finset.mul_sum]; rfl
  have hF_contr : ContractingWith (Real.toNNReal q) F :=
    ⟨Real.toNNReal_lt_one.mpr hcontr, hF_lip⟩
  let Zstar : Ball := hF_contr.fixedPoint F
  have hZ_fix : F Zstar = Zstar := hF_contr.fixedPoint_isFixedPt
  have hsol : IsControlledABVolterraSolution p α B M₀ u x₀
      (TrajectorySpace.toStatePath M₀ Zstar.1) := by
    rw [isControlledABVolterraSolution_iff]
    refine ⟨TrajectorySpace.continuousOn_toStatePath M₀ Zstar.1, fun t ht ↦ ?_⟩
    calc TrajectorySpace.toStatePath M₀ Zstar.1 t
        = TrajectorySpace.toStatePath M₀ (Fval Zstar) t := by rw [← congrArg Subtype.val hZ_fix]
      _ = abPicardMap p α B u x₀ (TrajectorySpace.toStatePath M₀ Zstar.1) t := by
          dsimp only [Fval, abPicardTrajectory]; exact TrajectorySpace.toStatePath_ofStatePath _ ht
  have hiter_eq : ∀ n : ℕ, ∀ t ∈ Icc 0 M₀,
      TrajectorySpace.toStatePath M₀ (F^[n] ⟨X₀, hX₀_mem⟩).1 t =
        picardIter p α B u x₀ n t := by
    intro n; induction n with
    | zero => intro t ht; exact TrajectorySpace.toStatePath_const x₀ ht
    | succ n ih_iter =>
      intro t ht; rw [Function.iterate_succ_apply']
      ext i; rw [TrajectorySpace.toStatePath_apply _ ht i]
      dsimp only [Fval]; rw [abPicardTrajectory_apply]
      suffices hvec : abPicardMap p α B u x₀
          (TrajectorySpace.toStatePath M₀ (F^[n] ⟨X₀, hX₀_mem⟩).1) t =
          picardIter p α B u x₀ (n + 1) t from
        congrArg (fun v : EuclideanSpace ℝ (Fin 8) ↦ v i) hvec
      dsimp only [picardIter, abPicardMap]; congr 1
      exact MeasureTheory.abIntegral_congr (by rw [ih_iter t ht]) fun s hs ↦ by
        rw [ih_iter s ⟨hs.1.le, hs.2.le.trans ht.2⟩]
  have hdist0 : dist (⟨X₀, hX₀_mem⟩ : Ball) (F ⟨X₀, hX₀_mem⟩) ≤ r := by
    rw [Subtype.dist_eq, dist_comm]; exact Metric.mem_closedBall.mp (hF_mem ⟨X₀, hX₀_mem⟩)
  have hK_coe : ((Real.toNNReal q : ℝ≥0) : ℝ) = q := Real.coe_toNNReal q hq_nn
  have h1q : 0 < 1 - q := sub_pos.mpr hcontr
  have hrem : ∀ n : ℕ, ∀ t ∈ Icc 0 M₀,
      ∑ i : Fin 8, |TrajectorySpace.toStatePath M₀ Zstar.1 t i - picardIter p α B u x₀ n t i| ≤
        r * q ^ n / (1 - q) := fun n t ht ↦ by
    have hap := hF_contr.apriori_dist_iterate_fixedPoint_le (⟨X₀, hX₀_mem⟩ : Ball) n
    rw [hK_coe] at hap
    have hpt : ∑ i : Fin 8,
        |TrajectorySpace.toStatePath M₀ Zstar.1 t i - picardIter p α B u x₀ n t i| ≤
        dist (F^[n] ⟨X₀, hX₀_mem⟩) Zstar := by
      rw [Subtype.dist_eq, dist_comm, dist_eq_norm, TrajectorySpace.norm_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← hiter_eq n t ht]
      change |TrajectorySpace.toStatePath M₀ Zstar.1 t i -
          TrajectorySpace.toStatePath M₀ (F^[n] ⟨X₀, hX₀_mem⟩).1 t i| ≤
        ‖Zstar.1 i - (F^[n] ⟨X₀, hX₀_mem⟩).1 i‖
      simpa only [TrajectorySpace.toStatePath_apply _ ht i, ContinuousMap.sub_apply,
        Real.norm_eq_abs] using
        ContinuousMap.norm_coe_le_norm (Zstar.1 i - (F^[n] ⟨X₀, hX₀_mem⟩).1 i) ⟨t, ht⟩
    exact hpt.trans (hap.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdist0 (pow_nonneg hq_nn n)) h1q.le))
  refine ⟨Zstar.1, Zstar.2, hsol, hball_cyl Zstar.1 Zstar.2, ?_, ?_, hrem, fun t ht i ↦ ?_⟩
  · intro Y hY hY_sol
    have hFY_eq : Function.IsFixedPt F ⟨Y, hY⟩ := by
      ext i ⟨t, ht⟩
      change abPicardMap p α B u x₀ (TrajectorySpace.toStatePath M₀ Y) t i = Y i ⟨t, ht⟩
      dsimp only [abPicardMap]
      rw [← (isControlledABVolterraSolution_iff.mp hY_sol).2 t ht,
        TrajectorySpace.toStatePath_apply Y ht i]
    exact congrArg Subtype.val (hF_contr.fixedPoint_unique hFY_eq)
  · intro n t ht
    have hgeom := hF_lip.dist_iterate_succ_le_geometric (⟨X₀, hX₀_mem⟩ : Ball) n
    rw [hK_coe] at hgeom
    have hpt : ∑ i : Fin 8, |picardDiff p α B u x₀ (n + 1) t i| ≤
        dist (F^[n] ⟨X₀, hX₀_mem⟩) (F^[n + 1] ⟨X₀, hX₀_mem⟩) := by
      rw [Subtype.dist_eq, dist_eq_norm, TrajectorySpace.norm_eq_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [picardDiff]; rw [← hiter_eq (n + 1) t ht, ← hiter_eq n t ht]
      change |TrajectorySpace.toStatePath M₀ (F^[n + 1] ⟨X₀, hX₀_mem⟩).1 t i -
          TrajectorySpace.toStatePath M₀ (F^[n] ⟨X₀, hX₀_mem⟩).1 t i| ≤
        ‖(F^[n] ⟨X₀, hX₀_mem⟩).1 i - (F^[n + 1] ⟨X₀, hX₀_mem⟩).1 i‖
      rw [abs_sub_comm]
      simpa only [TrajectorySpace.toStatePath_apply _ ht i, ContinuousMap.sub_apply,
        Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm
          ((F^[n] ⟨X₀, hX₀_mem⟩).1 i - (F^[n + 1] ⟨X₀, hX₀_mem⟩).1 i) ⟨t, ht⟩
    exact hpt.trans (hgeom.trans (mul_le_mul_of_nonneg_right hdist0 (pow_nonneg hq_nn n)))
  · refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ (Finset.single_le_sum
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans (hrem n t ht)) ?_
    simpa only [mul_zero, zero_mul, zero_div] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hcontr).const_mul r).div_const (1 - q)

private lemma rpow_half_le_three_of_le_nine {c : ℝ} (hc0 : 0 ≤ c) (hc9 : c ≤ 9) :
    c ^ (1 / 2 : ℝ) ≤ 3 := by
  have h9 : (9 : ℝ) ^ (1 / 2 : ℝ) = 3 := by
    rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (Real.rpow_le_rpow hc0 hc9 (by norm_num)).trans_eq h9

private lemma mul_coord_bounds {a b A : ℝ} (ha0 : 0 ≤ a) (ha : a ≤ A) (hb0 : 0 ≤ b)
    (hb : b ≤ 3 / 2) : 0 ≤ a * b ∧ a * b ≤ A * (3 / 2) :=
  ⟨mul_nonneg ha0 hb0, mul_le_mul ha hb hb0 (ha0.trans ha)⟩

private lemma one_le_gamma_one_half : (1 : ℝ) ≤ Real.Gamma (1 / 2) := by
  rw [Real.Gamma_one_half_eq]
  simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith [Real.two_le_pi] : 1 ≤ Real.pi)

private lemma section7Rates_rpow_bounds :
    section7Rates.θh ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.θr ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.β1 ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.β2 ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.β3 ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.α1 ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.α2 ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.α3 ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.φ ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.τ ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.γ ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.μh ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.μr ^ (1 / 2 : ℝ) ≤ 3 ∧ section7Rates.δh ^ (1 / 2 : ℝ) ≤ 3 ∧
    section7Rates.δr ^ (1 / 2 : ℝ) ≤ 3 := by
  have hp := section7Rates_isPositive
  exact ⟨rpow_half_le_three_of_le_nine hp.θh_pos.le (by rw [section7Rates_θh]; norm_num),
    rpow_half_le_three_of_le_nine hp.θr_pos.le (by rw [section7Rates_θr]; norm_num),
    rpow_half_le_three_of_le_nine hp.β1_pos.le (by rw [section7Rates_β1]; norm_num),
    rpow_half_le_three_of_le_nine hp.β2_pos.le (by rw [section7Rates_β2]),
    rpow_half_le_three_of_le_nine hp.β3_pos.le (by rw [section7Rates_β3]; norm_num),
    rpow_half_le_three_of_le_nine hp.α1_pos.le (by rw [section7Rates_α1]; norm_num),
    rpow_half_le_three_of_le_nine hp.α2_pos.le (by rw [section7Rates_α2]; norm_num),
    rpow_half_le_three_of_le_nine hp.α3_pos.le (by rw [section7Rates_α3]; norm_num),
    rpow_half_le_three_of_le_nine hp.φ_pos.le (by rw [section7Rates_φ]; norm_num),
    rpow_half_le_three_of_le_nine hp.τ_pos.le (by rw [section7Rates_τ]; norm_num),
    rpow_half_le_three_of_le_nine hp.γ_pos.le (by rw [section7Rates_γ]; norm_num),
    rpow_half_le_three_of_le_nine hp.μh_pos.le (by rw [section7Rates_μh]; norm_num),
    rpow_half_le_three_of_le_nine hp.μr_pos.le (by rw [section7Rates_μr]; norm_num),
    rpow_half_le_three_of_le_nine hp.δh_pos.le (by rw [section7Rates_δh]; norm_num),
    rpow_half_le_three_of_le_nine hp.δr_pos.le (by rw [section7Rates_δr]; norm_num)⟩

private lemma section7_coupledLipschitz_le (j : Fin 8) :
    coupledLipschitzConst section7Rates (1 / 2) (fun _ ↦ 3 / 2) 4 2 0 j ≤ 40 := by
  rcases section7Rates_rpow_bounds with
    ⟨_, _, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have hu0 : (0 : Fin 3 → ℝ) 0 = 0 := rfl
  have hu1 : (0 : Fin 3 → ℝ) 1 = 0 := rfl
  have hu2 : (0 : Fin 3 → ℝ) 2 = 0 := rfl
  revert j; refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (dsimp only [coupledLipschitzConst]; linarith)

private lemma section7_drift_abs_le {x : EuclideanSpace ℝ (Fin 8)}
    (hx : x ∈ CylinderSet (fun _ ↦ 3 / 2) 4 2) (i : Fin 8) :
    |controlledDrift section7Rates (1 / 2) 0 x i| ≤ 25 := by
  have hp := section7Rates_isPositive
  rcases section7Rates_rpow_bounds with
    ⟨hθh, hθr, hβ1, hβ2, hβ3, hα1, hα2, hα3, hφ, hτ, hγ, hμh, hμr, hδh, hδr⟩
  have h0 := mem_nonnegRegion_iff_forall.mp (cyl_nonneg hx)
  have hm := cyl_coord_le hx; have hNh := cyl_nh_le hx; have hNr := cyl_nr_le hx
  have pβ1 := mul_coord_bounds (hp.β1_rpow_pos _).le hβ1 (h0 7) (hm 7)
  have pβ2 := mul_coord_bounds (hp.β2_rpow_pos _).le hβ2 (h0 2) (hm 2)
  have pβ3 := mul_coord_bounds (hp.β3_rpow_pos _).le hβ3 (h0 7) (hm 7)
  have hΛh : 0 ≤ (section7Rates.β1 ^ (1 / 2 : ℝ) * x 7 +
      section7Rates.β2 ^ (1 / 2 : ℝ) * x 2) * x 0 / totalHuman x ∧
      (section7Rates.β1 ^ (1 / 2 : ℝ) * x 7 +
        section7Rates.β2 ^ (1 / 2 : ℝ) * x 2) * x 0 / totalHuman x ≤ 9 := by
    refine ⟨div_nonneg (mul_nonneg (by linarith only [pβ1.1, pβ2.1]) (h0 0))
      (by linarith only [hNh]), ?_⟩
    have hq : x 0 / totalHuman x ≤ 1 := (div_le_one (by linarith only [hNh])).mpr
      (by have c1 := h0 1; have c2 := h0 2; have c3 := h0 3; have c4 := h0 4
          rw [totalHuman_apply, sh_apply, eh_apply, ih_apply, qh_apply, rh_apply]
          linarith only [c1, c2, c3, c4])
    rw [mul_div_assoc]
    exact (mul_le_mul (by linarith only [pβ1.2, pβ2.2] : _ ≤ (9 : ℝ)) hq
      (div_nonneg (h0 0) (by linarith only [hNh])) (by norm_num)).trans_eq (mul_one _)
  have hΛr : 0 ≤ section7Rates.β3 ^ (1 / 2 : ℝ) * x 5 * x 7 / totalRodent x ∧
      section7Rates.β3 ^ (1 / 2 : ℝ) * x 5 * x 7 / totalRodent x ≤ 9 / 2 := by
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg (hp.β3_rpow_pos _).le (h0 5)) (h0 7))
      (by linarith only [hNr]), ?_⟩
    have hq : x 5 / totalRodent x ≤ 1 := (div_le_one (by linarith only [hNr])).mpr
      (by have c6 := h0 6; have c7 := h0 7
          rw [totalRodent_apply, sr_apply, er_apply, ir_apply]; linarith only [c6, c7])
    rw [show section7Rates.β3 ^ (1 / 2 : ℝ) * x 5 * x 7 / totalRodent x =
        (section7Rates.β3 ^ (1 / 2 : ℝ) * x 7) * (x 5 / totalRodent x) by ring]
    exact (mul_le_mul (by linarith only [pβ3.2] : _ ≤ (9 / 2 : ℝ)) hq
      (div_nonneg (h0 5) (by linarith only [hNr])) (by norm_num)).trans_eq (mul_one _)
  have hu0 : (0 : Fin 3 → ℝ) 0 = 0 := rfl
  have hu1 : (0 : Fin 3 → ℝ) 1 = 0 := rfl
  have hu2 : (0 : Fin 3 → ℝ) 2 = 0 := rfl
  revert i; refine fin8_forall ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have a := mul_coord_bounds (hp.μh_rpow_pos _).le hμh (h0 0) (hm 0)
    have b := mul_coord_bounds (hp.φ_rpow_pos _).le hφ (h0 3) (hm 3)
    have c := hp.θh_rpow_pos (1 / 2)
    rw [← sh_apply, sh_controlledDrift, sh_apply, qh_apply, ih_apply, ir_apply, hu0, zero_mul,
      sub_zero, abs_le]
    constructor <;> linarith only [c, hθh, hΛh.1, hΛh.2, a.1, a.2, b.1, b.2]
  · have s0 : 0 ≤ section7Rates.α1 ^ (1 / 2 : ℝ) + section7Rates.α2 ^ (1 / 2 : ℝ) +
        section7Rates.μh ^ (1 / 2 : ℝ) := by
      have ha1 := (hp.α1_rpow_pos (1 / 2)).le; have ha2 := (hp.α2_rpow_pos (1 / 2)).le
      have hmh := (hp.μh_rpow_pos (1 / 2)).le; linarith only [ha1, ha2, hmh]
    have a := mul_coord_bounds (A := 9) s0 (by linarith only [hα1, hα2, hμh]) (h0 1) (hm 1)
    rw [← eh_apply, eh_controlledDrift, sh_apply, eh_apply, ih_apply, ir_apply, abs_le]
    constructor <;> linarith only [hΛh.1, hΛh.2, a.1, a.2]
  · have a := mul_coord_bounds (A := 3) (hp.α1_rpow_pos _).le hα1 (h0 1) (hm 1)
    have s0 : 0 ≤ section7Rates.μh ^ (1 / 2 : ℝ) + section7Rates.δh ^ (1 / 2 : ℝ) +
        section7Rates.γ ^ (1 / 2 : ℝ) := by
      have hmh := (hp.μh_rpow_pos (1 / 2)).le; have hdh := (hp.δh_rpow_pos (1 / 2)).le
      have hgm := (hp.γ_rpow_pos (1 / 2)).le; linarith only [hmh, hdh, hgm]
    have b := mul_coord_bounds (A := 9) s0 (by linarith only [hμh, hδh, hγ]) (h0 2) (hm 2)
    rw [← ih_apply, ih_controlledDrift, eh_apply, ih_apply, hu1, hu2, zero_mul, sub_zero,
      sub_zero, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2]
  · have a := mul_coord_bounds (A := 3) (hp.α2_rpow_pos _).le hα2 (h0 1) (hm 1)
    have s0 : 0 ≤ section7Rates.φ ^ (1 / 2 : ℝ) + section7Rates.τ ^ (1 / 2 : ℝ) +
        section7Rates.μh ^ (1 / 2 : ℝ) + section7Rates.δh ^ (1 / 2 : ℝ) := by
      have hp1 := (hp.φ_rpow_pos (1 / 2)).le; have hp2 := (hp.τ_rpow_pos (1 / 2)).le
      have hp3 := (hp.μh_rpow_pos (1 / 2)).le; have hp4 := (hp.δh_rpow_pos (1 / 2)).le
      linarith only [hp1, hp2, hp3, hp4]
    have b := mul_coord_bounds (A := 12) s0 (by linarith only [hφ, hτ, hμh, hδh]) (h0 3) (hm 3)
    rw [← qh_apply, qh_controlledDrift, eh_apply, qh_apply, hu2, zero_mul, add_zero, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2]
  · have a := mul_coord_bounds (A := 3) (hp.γ_rpow_pos _).le hγ (h0 2) (hm 2)
    have b := mul_coord_bounds (A := 3) (hp.τ_rpow_pos _).le hτ (h0 3) (hm 3)
    have c := mul_coord_bounds (A := 3) (hp.μh_rpow_pos _).le hμh (h0 4) (hm 4)
    rw [← rh_apply, rh_controlledDrift, ih_apply, qh_apply, rh_apply, hu0, hu1, zero_mul,
      zero_mul, add_zero, add_zero, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2, c.1, c.2]
  · have a := mul_coord_bounds (A := 3) (hp.μr_rpow_pos _).le hμr (h0 5) (hm 5)
    have c := hp.θr_rpow_pos (1 / 2)
    rw [← sr_apply, sr_controlledDrift, sr_apply, ir_apply, abs_le]
    constructor <;> linarith only [c, hθr, hΛr.1, hΛr.2, a.1, a.2]
  · have s0 : 0 ≤ section7Rates.μr ^ (1 / 2 : ℝ) + section7Rates.α3 ^ (1 / 2 : ℝ) := by
      have hp1 := (hp.μr_rpow_pos (1 / 2)).le; have hp2 := (hp.α3_rpow_pos (1 / 2)).le
      linarith only [hp1, hp2]
    have a := mul_coord_bounds (A := 6) s0 (by linarith only [hμr, hα3]) (h0 6) (hm 6)
    rw [← er_apply, er_controlledDrift, sr_apply, er_apply, ir_apply, abs_le]
    constructor <;> linarith only [hΛr.1, hΛr.2, a.1, a.2]
  · have a := mul_coord_bounds (A := 3) (hp.α3_rpow_pos _).le hα3 (h0 6) (hm 6)
    have s0 : 0 ≤ section7Rates.μr ^ (1 / 2 : ℝ) + section7Rates.δr ^ (1 / 2 : ℝ) := by
      have hp1 := (hp.μr_rpow_pos (1 / 2)).le; have hp2 := (hp.δr_rpow_pos (1 / 2)).le
      linarith only [hp1, hp2]
    have b := mul_coord_bounds (A := 6) s0 (by linarith only [hμr, hδr]) (h0 7) (hm 7)
    rw [← ir_apply, ir_controlledDrift, er_apply, ir_apply, abs_le]
    constructor <;> linarith only [a.1, a.2, b.1, b.2]

/-- Non-vacuity sanity verification on `section7Rates`: at fractional order $\alpha = 1 / 2$,
normalization $B = 1000$, positive horizon $M_0 = 1$, zero control, and strictly positive interior
initial data, all hypotheses of `exists_controlledABVolterraSolution_on_ball` and
`unique_controlledABVolterraSolution_on_cylinder` hold simultaneously. -/
theorem exists_unique_section7_local_solution :
    let x₀ := mkCompartments 1 1 1 1 1 1 1 1
    let m : Fin 8 → ℝ := fun _ ↦ 3 / 2
    x₀ ∈ positiveInteriorRegion ∧
      ∃ x : ℝ → EuclideanSpace ℝ (Fin 8),
        IsControlledABVolterraSolution section7Rates (1 / 2) 1000 1 0 x₀ x ∧
        (∀ t ∈ Icc (0 : ℝ) 1, x t ∈ CylinderSet m 4 2) ∧
        (∀ y : ℝ → EuclideanSpace ℝ (Fin 8),
          IsControlledABVolterraSolution section7Rates (1 / 2) 1000 1 0 x₀ y →
          (∀ t ∈ Icc (0 : ℝ) 1, y t ∈ CylinderSet m 4 2) →
          ∀ t ∈ Icc (0 : ℝ) 1, y t = x t) := by
  intro x₀ m
  have hx₀_pos : x₀ ∈ positiveInteriorRegion := by
    rw [mem_positiveInteriorRegion_iff]; simp only [x₀, sh_mkCompartments, eh_mkCompartments,
      ih_mkCompartments, qh_mkCompartments, rh_mkCompartments, sr_mkCompartments,
      er_mkCompartments, ir_mkCompartments]; norm_num
  refine ⟨hx₀_pos, ?_⟩
  have hx₀_eq : ∀ i : Fin 8, x₀ i = 1 :=
    fin8_forall (by rw [← sh_apply]; simp [x₀]) (by rw [← eh_apply]; simp [x₀])
      (by rw [← ih_apply]; simp [x₀]) (by rw [← qh_apply]; simp [x₀])
      (by rw [← rh_apply]; simp [x₀]) (by rw [← sr_apply]; simp [x₀])
      (by rw [← er_apply]; simp [x₀]) (by rw [← ir_apply]; simp [x₀])
  have hball : ∀ X ∈ Metric.closedBall (TrajectorySpace.const 1 x₀) (1 / 2),
      ∀ t ∈ Icc (0 : ℝ) 1, TrajectorySpace.toStatePath 1 X t ∈ CylinderSet m 4 2 :=
    fun X hX t ht ↦ closedBall_const_subset_cylinderSet
      (fun i ↦ by rw [hx₀_eq i]; norm_num)
      (by simp only [x₀, totalHuman_mkCompartments]; norm_num)
      (by simp only [x₀, totalRodent_mkCompartments]; norm_num)
      (fun i ↦ by rw [hx₀_eq i]; dsimp only [m]; norm_num) hX ht
  have hp_pos := section7Rates_isPositive
  have hK_le : (1 - (1 / 2 : ℝ)) / 1000 + (1 : ℝ) ^ (1 / 2 : ℝ) / (1000 * Real.Gamma (1 / 2)) ≤
      3 / 2000 := by
    rw [Real.one_rpow]
    have hd : (1 : ℝ) / (1000 * Real.Gamma (1 / 2)) ≤ 1 / 1000 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith [one_le_gamma_one_half])
    linarith
  have hsum25 : (∑ _ : Fin 8, (25 : ℝ)) = 200 := by norm_num
  obtain ⟨Xstar, _, hx_sol, hx_cyl, -, -, -, -⟩ :=
    exists_controlledABVolterraSolution_on_ball (B := 1000) (gMax := fun _ ↦ 25) (Lmax := 40)
      (uMax := 0) hp_pos.isNonneg (by norm_num) (by norm_num) (by norm_num) zero_le_one
      (by norm_num) (by norm_num) (by norm_num) continuousOn_const (fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩)
      hball (fun _ ↦ by norm_num) (fun _ _ x hx i ↦ section7_drift_abs_le hx i)
      (by rw [hsum25]; linarith only [hK_le])
      (by norm_num) section7_coupledLipschitz_le (by linarith only [hK_le])
  refine ⟨TrajectorySpace.toStatePath 1 Xstar, hx_sol, hx_cyl, fun y hy_sol hy_cyl ↦ ?_⟩
  exact unique_controlledABVolterraSolution_on_cylinder (uMax := 0) hp_pos.isNonneg (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) continuousOn_const
    (fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩) hy_sol hx_sol hy_cyl hx_cyl fun j ↦ by
      have hj := section7_coupledLipschitz_le j
      have hj0 := coupledLipschitzConst_nonneg (α := 1 / 2) (m := m) (NhMin := 4) (NrMin := 2)
        (uMax := 0) hp_pos.isNonneg (fun _ ↦ by dsimp only [m]; norm_num) (by norm_num)
        (by norm_num) (fun _ ↦ le_rfl) j
      exact (mul_le_mul hK_le hj hj0 (by norm_num)).trans_lt (by norm_num)

/-! ### Part 4: Errata Counterexamples for Classical $C^1$ ABC vs. Uncoupled Diagonal Bounds -/

/-- Non-existence of classical $C^1$ `IsControlledABCSolution` trajectories on $[0, T]$ ($T \ge 0$)
whenever the initial drift `controlledDrift p α (u 0) x₀` is nonzero, since
$(\prescript{\mathrm{ABC}}{0}D^\alpha x)(0) = 0$. -/
theorem no_c1_abcSolution_of_nonzero_initial_drift {p : MonkeypoxRates} {α B T : ℝ}
    {u : ℝ → Fin 3 → ℝ} {x₀ : EuclideanSpace ℝ (Fin 8)} (hT : 0 ≤ T)
    (hne : controlledDrift p α (u 0) x₀ ≠ 0) :
    ¬ ∃ x : ℝ → EuclideanSpace ℝ (Fin 8), IsControlledABCSolution p α B T u x₀ x := by
  rintro ⟨x, hsol⟩
  rcases isControlledABCSolution_iff.mp hsol with ⟨hx0, -, -, -, heq⟩
  have h0 := heq 0 ⟨le_rfl, hT⟩
  rw [MeasureTheory.abcDeriv_same, hx0] at h0
  exact hne h0.symm

/-- Nonvanishing of `controlledDrift` at the benchmark parameters `section7Rates`, order
$\alpha = 9 / 10$, zero control, and `section7InitialPoint` (hence no classical $C^1$ ABC solution
exists on $[0, T]$ for any $T > 0$ and $B > 0$). -/
theorem controlledDrift_section7_ne_zero :
    controlledDrift section7Rates (9 / 10) 0 section7InitialPoint ≠ 0 ∧
      ∀ B > 0, ∀ T > 0,
        ¬ ∃ x, IsControlledABCSolution section7Rates (9 / 10) B T 0 section7InitialPoint x := by
  have hne : controlledDrift section7Rates (9 / 10) 0 section7InitialPoint ≠ 0 := by
    intro h0
    have hrh := congrArg rh h0
    rw [rh_zero, rh_controlledDrift, section7InitialPoint_def] at hrh
    simp only [ih_mkCompartments, qh_mkCompartments, rh_mkCompartments, sh_mkCompartments,
      Pi.zero_apply, mul_zero, zero_mul, add_zero, sub_zero, section7Rates_γ] at hrh
    have hpos : 0 < (1 / 21 : ℝ) ^ (9 / 10 : ℝ) * (1 / 10) := by positivity
    linarith
  exact ⟨hne, fun _ _ _ hT ↦ no_c1_abcSolution_of_nonzero_initial_drift hT.le hne⟩

end Papers.arxiv_2602_13208
