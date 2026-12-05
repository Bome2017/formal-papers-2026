module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manh Tuan Hoang, Thi Kim Quy Ngo, Benjamin
   Wacker, "On a Generalized Compartment Model for Ethanol Metabolism in the Human Body",
   arXiv:2606.30439, https://arxiv.org/abs/2606.30439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Compartmental
public import Papers.arxiv_2606_30439.Rates

/-!
# Three-Compartment Ethanol Metabolism State Space, Vector Fields, and Equilibria

This module formalizes the state-space constructors, total-ethanol functional, compact orthant
sublevel regions, continuous-time and discrete-time evolution operators, dissipation identities,
and equilibrium characterizations for the generalized three-compartment model of human ethanol
metabolism studied by Manh Tuan Hoang, Thi Kim Quy Ngo, and Benjamin Wacker (`arXiv:2606.30439`).

## Main declarations

- `state3`, `state2`: three- and two-compartment state constructors on `EuclideanSpace ℝ (Fin 3)`
  and `EuclideanSpace ℝ (Fin 2)`.
- `totalEthanol`, `ethanolSublevel`: the total body ethanol functional `A + B + C` and the compact
  nonnegative sublevel tetrahedron `{x ∈ ODE.nonnegOrthant (Fin 3) | totalEthanol x ≤ S₀}`, with
  norm bounds, compactness, convexity, and closedness.
- `zeroExtRate`: canonical continuous zero-extension `C ↦ f (max C 0)` of a metabolism rate from
  `[0, ∞)` to `ℝ`.
- `ethanolField`, `wackerEthanolField`, `bloodLiverField`, `discreteEthanolStep`: continuous-time
  generalized and Michaelis–Menten 3D vector fields, reduced 2D blood-liver subsystem field, and
  forward-Euler discrete-time step map, together with total-ethanol dissipation formulas and
  uniqueness of the trivial equilibrium `(0, 0, 0)` on `ODE.nonnegOrthant (Fin 3)`.

## Source correspondence

- Source file: `HoangMT_July2026_Updated.tex` (`arXiv:2606.30439`).
- Section 1:
  - `\eqref{eq:1}`: `wackerEthanolField`.
  - `\eqref{eq:1new}`: `ethanolField`, `totalEthanol_ethanolField`.
  - `\eqref{eq:DE1}`: `discreteEthanolStep`, `discreteEthanolStep_eq_add_smul`,
    `totalEthanol_discreteEthanolStep`.
- Section 2:
  - `\eqref{eq:5}`: `ODE.nonnegOrthant (Fin 3)`, `state3`, `totalEthanol`, `ethanolSublevel`.
  - `\eqref{eq:EQ1}`: `ethanolField_eq_zero_iff`.
  - `\eqref{eq:2new}`: `bloodLiverField`, `bloodLiverField_eq_zero_iff`.
- Section 3:
  - Discrete equilibrium characterization (line 483): `discreteEthanolStep_eq_self_iff`.

## Formalization Notes

None.
-/

@[expose] public section

open Metric Real Set
open scoped Topology

namespace Papers.arxiv_2606_30439

/-! ## State Constructors, Total Ethanol Functional, and Compact Sublevels -/

section StateSpace

/-- Three-compartment state vector `(A, B, C) ∈ EuclideanSpace ℝ (Fin 3)` representing ethanol
amounts in the gastrointestinal route (`A`), blood system (`B`), and liver (`C`). -/
noncomputable def state3 (A B C : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![A, B, C]

/-- Defining equality for `state3`. -/
theorem state3_def (A B C : ℝ) : state3 A B C = WithLp.toLp 2 ![A, B, C] := rfl

@[simp, grind =]
theorem state3_zero_idx (A B C : ℝ) : state3 A B C 0 = A := rfl

@[simp, grind =]
theorem state3_one_idx (A B C : ℝ) : state3 A B C 1 = B := rfl

@[simp, grind =]
theorem state3_two_idx (A B C : ℝ) : state3 A B C 2 = C := rfl

@[simp, grind =]
theorem state3_zero_zero_zero : state3 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- `state3 A B C` lies in the nonnegative orthant if and only if `A`, `B`, and `C` are
nonnegative. -/
@[simp, grind =]
theorem mem_nonnegOrthant_state3_iff {A B C : ℝ} :
    state3 A B C ∈ ODE.nonnegOrthant (Fin 3) ↔ 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C := by
  rw [ODE.mem_nonnegOrthant_iff, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp

/-- Two-compartment reduced state vector `(B, C) ∈ EuclideanSpace ℝ (Fin 2)` for the blood-liver
subsystem. -/
noncomputable def state2 (B C : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![B, C]

/-- Defining equality for `state2`. -/
theorem state2_def (B C : ℝ) : state2 B C = WithLp.toLp 2 ![B, C] := rfl

@[simp, grind =]
theorem state2_zero_idx (B C : ℝ) : state2 B C 0 = B := rfl

@[simp, grind =]
theorem state2_one_idx (B C : ℝ) : state2 B C 1 = C := rfl

@[simp, grind =]
theorem state2_zero_zero : state2 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

/-- `state2 B C` lies in the nonnegative orthant if and only if `B` and `C` are nonnegative. -/
@[simp, grind =]
theorem mem_nonnegOrthant_state2_iff {B C : ℝ} :
    state2 B C ∈ ODE.nonnegOrthant (Fin 2) ↔ 0 ≤ B ∧ 0 ≤ C := by
  rw [ODE.mem_nonnegOrthant_iff, Fin.forall_fin_two]
  simp

/-- Total ethanol `x 0 + x 1 + x 2` across the gastrointestinal route, blood system, and liver. -/
def totalEthanol (x : EuclideanSpace ℝ (Fin 3)) : ℝ := x 0 + x 1 + x 2

/-- Defining equality for `totalEthanol`. -/
theorem totalEthanol_def (x : EuclideanSpace ℝ (Fin 3)) :
    totalEthanol x = x 0 + x 1 + x 2 := rfl

@[simp, grind =]
theorem totalEthanol_zero : totalEthanol 0 = 0 := by
  simp [totalEthanol]

@[simp, grind =]
theorem totalEthanol_state3 (A B C : ℝ) : totalEthanol (state3 A B C) = A + B + C := by
  simp [totalEthanol]

/-- `totalEthanol` is continuous on `EuclideanSpace ℝ (Fin 3)`. -/
theorem continuous_totalEthanol : Continuous totalEthanol := by
  have h0 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous
  have h1 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous
  have h2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous
  exact (h0.add h1).add h2

/-- Total ethanol is nonnegative on `ODE.nonnegOrthant (Fin 3)`. -/
theorem totalEthanol_nonneg {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) : 0 ≤ totalEthanol x := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  rw [totalEthanol_def]
  linarith [hx 0, hx 1, hx 2]

/-- Every compartment concentration is bounded above by `totalEthanol x` on
`ODE.nonnegOrthant (Fin 3)`. -/
theorem coord_le_totalEthanol {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) (i : Fin 3) : x i ≤ totalEthanol x := by
  rw [ODE.mem_nonnegOrthant_iff] at hx
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
  rw [totalEthanol_def]
  fin_cases i
  · change x 0 ≤ x 0 + x 1 + x 2; linarith
  · change x 1 ≤ x 0 + x 1 + x 2; linarith
  · change x 2 ≤ x 0 + x 1 + x 2; linarith

/-- On `ODE.nonnegOrthant (Fin 3)`, the Euclidean norm `‖x‖` is at most `totalEthanol x`. -/
theorem norm_le_totalEthanol {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) : ‖x‖ ≤ totalEthanol x := by
  rw [← sq_le_sq₀ (norm_nonneg x) (totalEthanol_nonneg hx), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, totalEthanol_def]
  rw [ODE.mem_nonnegOrthant_iff] at hx
  nlinarith [hx 0, hx 1, hx 2]

/-- Global Cauchy–Schwarz bound `|totalEthanol x| ≤ 3 * ‖x‖` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem abs_totalEthanol_le_three_mul_norm (x : EuclideanSpace ℝ (Fin 3)) :
    |totalEthanol x| ≤ 3 * ‖x‖ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg x)), sq_abs, mul_pow,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, totalEthanol_def]
  nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2), sq_nonneg (x 2 - x 0),
    sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

/-- Compact nonnegative orthant sublevel set
`{x ∈ ODE.nonnegOrthant (Fin 3) | totalEthanol x ≤ S₀}`. -/
def ethanolSublevel (S₀ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x ∈ ODE.nonnegOrthant (Fin 3) ∧ totalEthanol x ≤ S₀}

/-- Defining equality for `ethanolSublevel`. -/
theorem ethanolSublevel_def (S₀ : ℝ) :
    ethanolSublevel S₀ = {x | x ∈ ODE.nonnegOrthant (Fin 3) ∧ totalEthanol x ≤ S₀} := rfl

@[simp, grind =]
theorem mem_ethanolSublevel_iff {S₀ : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ ethanolSublevel S₀ ↔ x ∈ ODE.nonnegOrthant (Fin 3) ∧ totalEthanol x ≤ S₀ := Iff.rfl

/-- The origin belongs to `ethanolSublevel S₀` whenever `0 ≤ S₀`. -/
theorem zero_mem_ethanolSublevel {S₀ : ℝ} (hS₀ : 0 ≤ S₀) : (0 : EuclideanSpace ℝ (Fin 3)) ∈
    ethanolSublevel S₀ :=
  ⟨ODE.zero_mem_nonnegOrthant (Fin 3), by simpa using hS₀⟩

/-- Every point of `ethanolSublevel S₀` lies in `ODE.boxCube (Fin 3) 0 S₀`. -/
theorem ethanolSublevel_subset_boxCube (S₀ : ℝ) :
    ethanolSublevel S₀ ⊆ ODE.boxCube (Fin 3) 0 S₀ := fun _ hx i ↦
  ⟨ODE.mem_nonnegOrthant_iff.mp hx.1 i, (coord_le_totalEthanol hx.1 i).trans hx.2⟩

/-- `ethanolSublevel S₀` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isClosed_ethanolSublevel (S₀ : ℝ) : IsClosed (ethanolSublevel S₀) :=
  (ODE.isClosed_nonnegOrthant (Fin 3)).inter (isClosed_le continuous_totalEthanol continuous_const)

/-- `ethanolSublevel S₀` is compact in `EuclideanSpace ℝ (Fin 3)`. -/
theorem isCompact_ethanolSublevel (S₀ : ℝ) : IsCompact (ethanolSublevel S₀) := by
  refine isCompact_of_isClosed_isBounded (isClosed_ethanolSublevel S₀) ?_
  exact isBounded_iff_forall_norm_le.mpr ⟨S₀, fun _ hx ↦ (norm_le_totalEthanol hx.1).trans hx.2⟩

/-- For `0 < S₀`, every orthant point in `ball 0 (S₀ / 3)` belongs to `ethanolSublevel S₀`. -/
theorem mem_ethanolSublevel_of_norm_lt {S₀ : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) (hnorm : ‖x‖ < S₀ / 3) :
    x ∈ ethanolSublevel S₀ := by
  refine ⟨hx, ?_⟩
  have habs := abs_totalEthanol_le_three_mul_norm x
  rw [abs_of_nonneg (totalEthanol_nonneg hx)] at habs
  linarith

end StateSpace

/-! ## Canonical Zero-Extension, Vector Fields, Discrete Step Map, and Equilibria -/

section DynamicsOperators

/-- Canonical continuous extension of a rate function `f : ℝ → ℝ` from `[0, ∞)` to `ℝ`, setting
`zeroExtRate f C = f (max C 0)`. -/
def zeroExtRate (f : ℝ → ℝ) (C : ℝ) : ℝ := f (max C 0)

/-- Defining equality for `zeroExtRate`. -/
theorem zeroExtRate_def (f : ℝ → ℝ) (C : ℝ) : zeroExtRate f C = f (max C 0) := rfl

/-- `zeroExtRate f` agrees with `f` on `[0, ∞)`. -/
theorem zeroExtRate_of_nonneg (f : ℝ → ℝ) {C : ℝ} (hC : 0 ≤ C) : zeroExtRate f C = f C := by
  rw [zeroExtRate_def, max_eq_left hC]

/-- `zeroExtRate f` equals `0` on `(-∞, 0]` whenever `f 0 = 0`. -/
theorem zeroExtRate_of_nonpos {f : ℝ → ℝ} (hf0 : f 0 = 0) {C : ℝ} (hC : C ≤ 0) :
    zeroExtRate f C = 0 := by
  rw [zeroExtRate_def, max_eq_right hC, hf0]

/-- `zeroExtRate f` is globally continuous on `ℝ` whenever `f` is continuous on `[0, ∞)`. -/
theorem continuous_zeroExtRate {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    Continuous (zeroExtRate f) :=
  hf.comp_continuous (continuous_id.max continuous_const) fun _ ↦ le_max_right _ _

/-- `zeroExtRate f` satisfies `IsMetabolismRate` whenever `f` does. -/
theorem isMetabolismRate_zeroExtRate {f : ℝ → ℝ} (hf : IsMetabolismRate f) :
    IsMetabolismRate (zeroExtRate f) :=
  ⟨(continuous_zeroExtRate hf.continuousOn).continuousOn,
    fun _ hx ↦ by rw [zeroExtRate_of_nonneg f hx]; exact hf.nonneg hx,
    fun _ hx ↦ by rw [zeroExtRate_of_nonneg f hx]; exact hf.eq_zero_iff hx⟩

/-- Generalized continuous-time three-compartment ethanol vector field
`(A, B, C) ↦ (-a * A, b * C - b * B + a * A, b * B - b * C - f C)`. -/
noncomputable def ethanolField (a b : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-a * x 0, b * x 2 - b * x 1 + a * x 0, b * x 1 - b * x 2 - f (x 2)]

/-- Defining equality for `ethanolField`. -/
theorem ethanolField_def (a b : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ethanolField a b f x =
      WithLp.toLp 2 ![-a * x 0, b * x 2 - b * x 1 + a * x 0, b * x 1 - b * x 2 - f (x 2)] := rfl

@[simp, grind =]
theorem ethanolField_apply_zero (a b : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ethanolField a b f x 0 = -a * x 0 := rfl

@[simp, grind =]
theorem ethanolField_apply_one (a b : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ethanolField a b f x 1 = b * x 2 - b * x 1 + a * x 0 := rfl

@[simp, grind =]
theorem ethanolField_apply_two (a b : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    ethanolField a b f x 2 = b * x 1 - b * x 2 - f (x 2) := rfl

/-- Continuity of `ethanolField a b f` on `ODE.nonnegOrthant (Fin 3)` whenever `f` is continuous
on `[0, ∞)`. -/
theorem continuousOn_ethanolField (a b : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (ethanolField a b f) (ODE.nonnegOrthant (Fin 3)) := by
  have h0 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 0) (ODE.nonnegOrthant (Fin 3)) :=
    (EuclideanSpace.proj (0 : Fin 3)).continuous.continuousOn
  have h1 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 1) (ODE.nonnegOrthant (Fin 3)) :=
    (EuclideanSpace.proj (1 : Fin 3)).continuous.continuousOn
  have h2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x 2) (ODE.nonnegOrthant (Fin 3)) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.continuousOn
  have hf2 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ f (x 2))
      (ODE.nonnegOrthant (Fin 3)) :=
    hf.comp h2 fun _ hx ↦ ODE.mem_nonnegOrthant_iff.mp hx 2
  refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp_continuousOn ?_
  rw [continuousOn_pi]
  intro i; fin_cases i
  · exact continuousOn_const.mul h0
  · exact ((continuousOn_const.mul h2).sub (continuousOn_const.mul h1)).add
      (continuousOn_const.mul h0)
  · exact ((continuousOn_const.mul h1).sub (continuousOn_const.mul h2)).sub hf2

/-- Total ethanol dissipation identity: all internal transport cancels, leaving `-f (x 2)`. -/
theorem totalEthanol_ethanolField (a b : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    totalEthanol (ethanolField a b f x) = -f (x 2) := by
  simp only [totalEthanol_def, ethanolField_apply_zero, ethanolField_apply_one,
    ethanolField_apply_two]
  ring

/-- Whenever `f 0 = 0`, the origin is an equilibrium of `ethanolField a b f`. -/
theorem ethanolField_zero_of_map_zero {a b : ℝ} {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    ethanolField a b f 0 = 0 := by
  ext i; fin_cases i <;> simp [hf0]

/-- Uniqueness of the trivial equilibrium `(0, 0, 0)` on `ODE.nonnegOrthant (Fin 3)` for the
generalized continuous-time ethanol model with `a ≠ 0`, `b ≠ 0`, and `IsMetabolismRate f`. -/
theorem ethanolField_eq_zero_iff {a b : ℝ} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hf : IsMetabolismRate f) (hx : x ∈ ODE.nonnegOrthant (Fin 3)) :
    ethanolField a b f x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0_eq : -a * x 0 = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have hx0 : x 0 = 0 := by
      rcases mul_eq_zero.mp h0_eq with hneg | hx0
      · exact absurd (neg_eq_zero.mp hneg) ha
      · exact hx0
    have hsum : totalEthanol (ethanolField a b f x) = 0 := by rw [h, totalEthanol_zero]
    rw [totalEthanol_ethanolField, neg_eq_zero] at hsum
    have hx2_nonneg : 0 ≤ x 2 := (ODE.mem_nonnegOrthant_iff.mp hx) 2
    have hx2 : x 2 = 0 := (hf.eq_zero_iff hx2_nonneg).mp hsum
    have h1_eq : b * x 2 - b * x 1 + a * x 0 = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    rw [hx0, hx2] at h1_eq
    have hbx1 : b * x 1 = 0 := by linarith
    have hx1 : x 1 = 0 := (mul_eq_zero.mp hbx1).resolve_left hb
    ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  · rintro rfl
    exact ethanolField_zero_of_map_zero hf.map_zero

/-- Wacker's three-compartment ethanol vector field with Michaelis–Menten hepatic metabolism rate
`michaelisMentenRate c d`. -/
noncomputable def wackerEthanolField (a b c d : ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  ethanolField a b (michaelisMentenRate c d)

/-- Defining equality for `wackerEthanolField`. -/
theorem wackerEthanolField_def (a b c d : ℝ) :
    wackerEthanolField a b c d = ethanolField a b (michaelisMentenRate c d) := rfl

@[simp, grind =]
theorem wackerEthanolField_apply_zero (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    wackerEthanolField a b c d x 0 = -a * x 0 := rfl

@[simp, grind =]
theorem wackerEthanolField_apply_one (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    wackerEthanolField a b c d x 1 = b * x 2 - b * x 1 + a * x 0 := rfl

@[simp, grind =]
theorem wackerEthanolField_apply_two (a b c d : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    wackerEthanolField a b c d x 2 = b * x 1 - b * x 2 - michaelisMentenRate c d (x 2) := rfl

/-- Reduced two-compartment blood-liver subsystem vector field
`(B, C) ↦ (b * C - b * B, b * B - b * C - f C)` obtained when `A = 0`. -/
noncomputable def bloodLiverField (b : ℝ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![b * y 1 - b * y 0, b * y 0 - b * y 1 - f (y 1)]

/-- Defining equality for `bloodLiverField`. -/
theorem bloodLiverField_def (b : ℝ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    bloodLiverField b f y =
      WithLp.toLp 2 ![b * y 1 - b * y 0, b * y 0 - b * y 1 - f (y 1)] := rfl

@[simp, grind =]
theorem bloodLiverField_apply_zero (b : ℝ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    bloodLiverField b f y 0 = b * y 1 - b * y 0 := rfl

@[simp, grind =]
theorem bloodLiverField_apply_one (b : ℝ) (f : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    bloodLiverField b f y 1 = b * y 0 - b * y 1 - f (y 1) := rfl

/-- Whenever `f 0 = 0`, the origin `(0, 0)` is an equilibrium of `bloodLiverField b f`. -/
theorem bloodLiverField_zero_of_map_zero {b : ℝ} {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    bloodLiverField b f 0 = 0 := by
  ext i; fin_cases i <;> simp [hf0]

/-- Uniqueness of the trivial equilibrium `(0, 0)` on `ODE.nonnegOrthant (Fin 2)` for the reduced
blood-liver subsystem with `b ≠ 0` and `IsMetabolismRate f`. -/
theorem bloodLiverField_eq_zero_iff {b : ℝ} {f : ℝ → ℝ} {y : EuclideanSpace ℝ (Fin 2)}
    (hb : b ≠ 0) (hf : IsMetabolismRate f) (hy : y ∈ ODE.nonnegOrthant (Fin 2)) :
    bloodLiverField b f y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 : b * y 1 - b * y 0 = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    have h1 : b * y 0 - b * y 1 - f (y 1) = 0 := by
      simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    have hf_zero : f (y 1) = 0 := by linarith
    have hy1_nonneg : 0 ≤ y 1 := (ODE.mem_nonnegOrthant_iff.mp hy) 1
    have hy1 : y 1 = 0 := (hf.eq_zero_iff hy1_nonneg).mp hf_zero
    rw [hy1, mul_zero, zero_sub, neg_eq_zero, mul_eq_zero] at h0
    have hy0 : y 0 = 0 := h0.resolve_left hb
    ext i; fin_cases i <;> simp [hy0, hy1]
  · rintro rfl
    exact bloodLiverField_zero_of_map_zero hf.map_zero

/-- Forward-Euler discrete-time step map of the generalized ethanol metabolism model with time step
`Δt`. -/
noncomputable def discreteEthanolStep (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 - a * Δt * x 0, x 1 + b * Δt * x 2 - b * Δt * x 1 + a * Δt * x 0,
    x 2 + b * Δt * x 1 - b * Δt * x 2 - Δt * f (x 2)]

/-- Defining equality for `discreteEthanolStep`. -/
theorem discreteEthanolStep_def (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteEthanolStep a b Δt f x =
      WithLp.toLp 2 ![x 0 - a * Δt * x 0, x 1 + b * Δt * x 2 - b * Δt * x 1 + a * Δt * x 0,
        x 2 + b * Δt * x 1 - b * Δt * x 2 - Δt * f (x 2)] := rfl

@[simp, grind =]
theorem discreteEthanolStep_apply_zero (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteEthanolStep a b Δt f x 0 = x 0 - a * Δt * x 0 := rfl

@[simp, grind =]
theorem discreteEthanolStep_apply_one (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteEthanolStep a b Δt f x 1 = x 1 + b * Δt * x 2 - b * Δt * x 1 + a * Δt * x 0 := rfl

@[simp, grind =]
theorem discreteEthanolStep_apply_two (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteEthanolStep a b Δt f x 2 = x 2 + b * Δt * x 1 - b * Δt * x 2 - Δt * f (x 2) := rfl

/-- Forward-Euler representation `x_{n+1} = x_n + Δt • ethanolField a b f x_n`. -/
theorem discreteEthanolStep_eq_add_smul (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    discreteEthanolStep a b Δt f x = x + Δt • ethanolField a b f x := by
  ext i; fin_cases i
  · change discreteEthanolStep a b Δt f x 0 = x 0 + Δt * ethanolField a b f x 0
    rw [discreteEthanolStep_apply_zero, ethanolField_apply_zero]; ring
  · change discreteEthanolStep a b Δt f x 1 = x 1 + Δt * ethanolField a b f x 1
    rw [discreteEthanolStep_apply_one, ethanolField_apply_one]; ring
  · change discreteEthanolStep a b Δt f x 2 = x 2 + Δt * ethanolField a b f x 2
    rw [discreteEthanolStep_apply_two, ethanolField_apply_two]; ring

/-- Continuity of `discreteEthanolStep a b Δt f` on `ODE.nonnegOrthant (Fin 3)` whenever `f` is
continuous on `[0, ∞)`. -/
theorem continuousOn_discreteEthanolStep (a b Δt : ℝ) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) :
    ContinuousOn (discreteEthanolStep a b Δt f) (ODE.nonnegOrthant (Fin 3)) := by
  have heq : discreteEthanolStep a b Δt f = fun x ↦ x + Δt • ethanolField a b f x :=
    funext (discreteEthanolStep_eq_add_smul a b Δt f)
  rw [heq]
  exact continuousOn_id.add ((continuousOn_ethanolField a b hf).const_smul Δt)

/-- One-step total ethanol balance `totalEthanol (x_{n+1}) = totalEthanol x_n - Δt * f (x_n 2)`. -/
theorem totalEthanol_discreteEthanolStep (a b Δt : ℝ) (f : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    totalEthanol (discreteEthanolStep a b Δt f x) = totalEthanol x - Δt * f (x 2) := by
  simp only [totalEthanol_def, discreteEthanolStep_apply_zero, discreteEthanolStep_apply_one,
    discreteEthanolStep_apply_two]
  ring

/-- Whenever `f 0 = 0`, the origin is a fixed point of `discreteEthanolStep a b Δt f`. -/
theorem discreteEthanolStep_zero_of_map_zero {a b Δt : ℝ} {f : ℝ → ℝ} (hf0 : f 0 = 0) :
    discreteEthanolStep a b Δt f 0 = 0 := by
  rw [discreteEthanolStep_eq_add_smul, ethanolField_zero_of_map_zero hf0, smul_zero, add_zero]

/-- Uniqueness of the trivial fixed point `(0, 0, 0)` on `ODE.nonnegOrthant (Fin 3)` for the
discrete-time ethanol model when `a ≠ 0`, `b ≠ 0`, `Δt ≠ 0`, and `IsMetabolismRate f`. -/
theorem discreteEthanolStep_eq_self_iff {a b Δt : ℝ} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (ha : a ≠ 0) (hb : b ≠ 0) (hΔt : Δt ≠ 0) (hf : IsMetabolismRate f)
    (hx : x ∈ ODE.nonnegOrthant (Fin 3)) :
    discreteEthanolStep a b Δt f x = x ↔ x = 0 := by
  rw [discreteEthanolStep_eq_add_smul, add_eq_left, smul_eq_zero, or_iff_right hΔt,
    ethanolField_eq_zero_iff ha hb hf hx]

end DynamicsOperators

end Papers.arxiv_2606_30439
