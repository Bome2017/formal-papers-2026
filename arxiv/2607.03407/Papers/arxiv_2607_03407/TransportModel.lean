module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan Valyou, Jeremy Brandman, Sanghyun
   Lee, "Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi
   approach", arXiv:2607.03407 (v1), https://arxiv.org/abs/2607.03407v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PolarHarmonic
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar UUV Transport Model and Maximum Ground Speed

Formalization of the planar unmanned underwater vehicle (UUV) transport ODEs, maximum ground speed
along a heading angle, and optimal propulsion vector from Section 2 (`\label{sec:2}`, Sections 2.1,
2.2, and 2.4 `\label{subsec:max}`) of Jonathan Valyou, Jeremy Brandman, and Sanghyun Lee,
*Optimal mean-time path planning for unmanned underwater vehicles: a Hamilton-Jacobi approach*
(`arXiv:2607.03407v1`), verified under standard Lean axioms.

Planar heading and orthogonal tangent unit vectors reuse
`InnerProductSpace.polarUnitVec` and `InnerProductSpace.polarTanVec`
(`PaperLib.Analysis.PDE.PolarHarmonic`), and ensemble forecast probability weights reuse
`ProbabilityTheory.IsProbDist` (`PaperLib.Probability.ProbabilityMassFunction.Basic`).

## Main declarations

- **Planar `ℝ²` coordinates & polar-frame periodicity/surjectivity**:
  `Papers.arxiv_2607_03407.euclid2_inner_eq`,
  `Papers.arxiv_2607_03407.euclid2_norm_sq_eq`,
  `Papers.arxiv_2607_03407.polarUnitVec_add_two_pi`,
  `Papers.arxiv_2607_03407.vec_eq_inner_polarUnitVec_add_polarTanVec`,
  `Papers.arxiv_2607_03407.inner_polarUnitVec_sq_add_polarTanVec_sq`,
  `Papers.arxiv_2607_03407.continuous_polarUnitVec`,
  `Papers.arxiv_2607_03407.continuous_polarTanVec`,
  `Papers.arxiv_2607_03407.exists_polarUnitVec_eq_of_norm_eq_one`.
- **Transport ODE predicates**: `Papers.arxiv_2607_03407.IsUUVTransportOn`,
  `Papers.arxiv_2607_03407.IsEnsembleTransportOn`,
  `Papers.arxiv_2607_03407.isEnsembleTransportOn_iff_forall`,
  `Papers.arxiv_2607_03407.IsControlDirectionTrajOn` (each with `_def`, `_iff`, and accessors).
- **Maximum ground speed & optimal propulsion**:
  `Papers.arxiv_2607_03407.maxGroundSpeed`, `Papers.arxiv_2607_03407.optPropulsion`
  (`_def`, `_apply`, `2π`-periodicity, `maxGroundSpeed_eq_of_polarUnitVec_eq`, zero-current laws).

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`, Section 2 `\label{sec:2}`):
- Section 2.1 (`\eqref{eqn:det-ode}`–`\eqref{eqn:transport_ode_condition}`): `IsUUVTransportOn`.
- Section 2.2 (`\eqref{eqn:det-ode_i}`–`\eqref{eqn:ode_condition}`): `ProbabilityTheory.IsProbDist`,
  `IsEnsembleTransportOn`.
- Section 2.4 (`\label{subsec:max}`, `\eqref{eqn:speed}`–`\eqref{eq:ODE_ic_rewritten}`):
  `InnerProductSpace.polarUnitVec`, `InnerProductSpace.polarTanVec`, `maxGroundSpeed`,
  `optPropulsion`, `IsControlDirectionTrajOn`.

## Formalization Notes

None.
-/

public section

open InnerProductSpace ProbabilityTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2607_03407

/-! ### 1. Planar polar-frame properties and `ℝ²` coordinates -/

section PlanarDirections

/-- Coordinate formula for the Euclidean inner product on `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclid2_inner_eq (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, mul_comm]

/-- Coordinate formula for the squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem euclid2_norm_sq_eq (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, euclid2_inner_eq]
  ring

/-- `InnerProductSpace.polarUnitVec` is `2π`-periodic. -/
theorem polarUnitVec_add_two_pi (θ : ℝ) : polarUnitVec (θ + 2 * Real.pi) = polarUnitVec θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma polarTanVec_add_two_pi (θ : ℝ) : polarTanVec (θ + 2 * Real.pi) = polarTanVec θ := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma polarTanVec_eq_of_polarUnitVec_eq {θ₁ θ₂ : ℝ}
    (h : polarUnitVec θ₁ = polarUnitVec θ₂) :
    polarTanVec θ₁ = polarTanVec θ₂ := by
  have h0 : Real.cos θ₁ = Real.cos θ₂ := by
    simpa [polarUnitVec_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  have h1 : Real.sin θ₁ = Real.sin θ₂ := by
    simpa [polarUnitVec_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
  ext i; fin_cases i <;> simp [h0, h1]

/-- Orthonormal basis decomposition of any `v : EuclideanSpace ℝ (Fin 2)` in the frame
`{polarUnitVec θ, polarTanVec θ}`. -/
theorem vec_eq_inner_polarUnitVec_add_polarTanVec (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    v = ⟪v, polarUnitVec θ⟫_ℝ • polarUnitVec θ + ⟪v, polarTanVec θ⟫_ℝ • polarTanVec θ := by
  simpa [Fin.sum_univ_two, real_inner_comm] using ((polarOrthonormalBasis θ).sum_repr' v).symm

/-- Parseval identity for `v : EuclideanSpace ℝ (Fin 2)` in the orthonormal frame
`{polarUnitVec θ, polarTanVec θ}`. -/
theorem inner_polarUnitVec_sq_add_polarTanVec_sq (v : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    ⟪v, polarUnitVec θ⟫_ℝ ^ 2 + ⟪v, polarTanVec θ⟫_ℝ ^ 2 = ‖v‖ ^ 2 := by
  rw [euclid2_inner_eq, euclid2_inner_eq, euclid2_norm_sq_eq]
  simp only [polarUnitVec_apply, polarTanVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- `InnerProductSpace.polarUnitVec` is continuous on `ℝ`. -/
theorem continuous_polarUnitVec : Continuous polarUnitVec :=
  (contDiff_polarUnitVec (n := 0)).continuous

/-- `InnerProductSpace.polarTanVec` is continuous on `ℝ`. -/
theorem continuous_polarTanVec : Continuous polarTanVec :=
  (contDiff_polarTanVec (n := 0)).continuous

/-- Every unit vector `u : EuclideanSpace ℝ (Fin 2)` equals
`InnerProductSpace.polarUnitVec θ` for some angle `θ ∈ Set.Ico 0 (2 * Real.pi)`. -/
theorem exists_polarUnitVec_eq_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ θ ∈ Set.Ico 0 (2 * Real.pi), polarUnitVec θ = u := by
  let z : ℂ := ⟨u 0, u 1⟩
  have hu_sq : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← euclid2_norm_sq_eq, hu, one_pow]
  have hz_norm : ‖z‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp only [z, ← sq]; rw [hu_sq, Real.sqrt_one]
  have hz_ne : z ≠ 0 := by
    intro hz0; rw [hz0, norm_zero] at hz_norm; norm_num at hz_norm
  refine ⟨if 0 ≤ z.arg then z.arg else z.arg + 2 * Real.pi, ?_, ?_⟩
  · split_ifs with harg
    · exact ⟨harg, lt_of_le_of_lt (Complex.arg_le_pi z) (by linarith [Real.pi_pos])⟩
    · push Not at harg
      exact ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos], by linarith⟩
  · ext i
    fin_cases i
    · change Real.cos _ = u 0
      split_ifs
      · simpa [hz_norm, z] using Complex.cos_arg hz_ne
      · simpa [Real.cos_add_two_pi, hz_norm, z] using Complex.cos_arg hz_ne
    · change Real.sin _ = u 1
      split_ifs
      · simpa [hz_norm, z] using Complex.sin_arg z
      · simpa [Real.sin_add_two_pi, hz_norm, z] using Complex.sin_arg z

end PlanarDirections

/-! ### 2. Transport ODE predicates -/

section TransportODE

/-- A UUV trajectory `y : ℝ → EuclideanSpace ℝ (Fin 2)` driven by propulsion velocity
`vw : ℝ → EuclideanSpace ℝ (Fin 2)` and ocean current `vc` on `[0, Tf]` starting at `xS`,
satisfying `y'(t) = vw(t) + vc(y(t), t)` on `(0, Tf)` with propulsion speed bound
`‖vw t‖ ≤ sMax`. -/
def IsUUVTransportOn
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS : EuclideanSpace ℝ (Fin 2)) (Tf : ℝ)
    (y vw : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < Tf ∧ y 0 = xS ∧ ContinuousOn y (Set.Icc 0 Tf) ∧
    (∀ t ∈ Set.Icc 0 Tf, ‖vw t‖ ≤ sMax) ∧
    (∀ t ∈ Set.Ioo 0 Tf, HasDerivAt y (vw t + vc (y t) t) t)

/-- Definitional characterization of `Papers.arxiv_2607_03407.IsUUVTransportOn`. -/
theorem isUUVTransportOn_def
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS : EuclideanSpace ℝ (Fin 2)) (Tf : ℝ)
    (y vw : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsUUVTransportOn vc sMax xS Tf y vw =
      (0 < Tf ∧ y 0 = xS ∧ ContinuousOn y (Set.Icc 0 Tf) ∧
        (∀ t ∈ Set.Icc 0 Tf, ‖vw t‖ ≤ sMax) ∧
        (∀ t ∈ Set.Ioo 0 Tf, HasDerivAt y (vw t + vc (y t) t) t)) := (rfl)

/-- Characterization of `Papers.arxiv_2607_03407.IsUUVTransportOn`. -/
@[simp, grind =]
lemma isUUVTransportOn_iff {vc sMax xS Tf y vw} :
    IsUUVTransportOn vc sMax xS Tf y vw ↔
      0 < Tf ∧ y 0 = xS ∧ ContinuousOn y (Set.Icc 0 Tf) ∧
        (∀ t ∈ Set.Icc 0 Tf, ‖vw t‖ ≤ sMax) ∧
        (∀ t ∈ Set.Ioo 0 Tf, HasDerivAt y (vw t + vc (y t) t) t) :=
  Iff.rfl

/-- The travel horizon `Tf` of an `IsUUVTransportOn` trajectory is positive. -/
lemma IsUUVTransportOn.tf_pos {vc sMax xS Tf y vw}
    (h : IsUUVTransportOn vc sMax xS Tf y vw) : 0 < Tf := h.1

/-- An `IsUUVTransportOn` trajectory satisfies the initial condition `y 0 = xS`. -/
lemma IsUUVTransportOn.initial {vc sMax xS Tf y vw}
    (h : IsUUVTransportOn vc sMax xS Tf y vw) : y 0 = xS := h.2.1

/-- An `IsUUVTransportOn` trajectory is continuous on `Set.Icc 0 Tf`. -/
lemma IsUUVTransportOn.continuousOn {vc sMax xS Tf y vw}
    (h : IsUUVTransportOn vc sMax xS Tf y vw) : ContinuousOn y (Set.Icc 0 Tf) := h.2.2.1

/-- The propulsion velocity of an `IsUUVTransportOn` trajectory obeys `‖vw t‖ ≤ sMax` on
`Set.Icc 0 Tf`. -/
lemma IsUUVTransportOn.norm_vw_le {vc sMax xS Tf y vw}
    (h : IsUUVTransportOn vc sMax xS Tf y vw) {t : ℝ} (ht : t ∈ Set.Icc 0 Tf) :
    ‖vw t‖ ≤ sMax := h.2.2.2.1 t ht

/-- An `IsUUVTransportOn` trajectory satisfies the transport ODE on `Set.Ioo 0 Tf`. -/
lemma IsUUVTransportOn.hasDerivAt {vc sMax xS Tf y vw}
    (h : IsUUVTransportOn vc sMax xS Tf y vw) {t : ℝ} (ht : t ∈ Set.Ioo 0 Tf) :
    HasDerivAt y (vw t + vc (y t) t) t := h.2.2.2.2 t ht

/-- An ensemble of `n` UUV trajectories `y i` under forecasted ocean currents `vc i`, sharing a
common propulsion control `vw` on `[0, Tf]` starting from `xS` with speed bound `sMax`. -/
def IsEnsembleTransportOn {n : ℕ}
    (vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS : EuclideanSpace ℝ (Fin 2)) (Tf : ℝ)
    (y : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (vw : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  0 < Tf ∧ (∀ t ∈ Set.Icc 0 Tf, ‖vw t‖ ≤ sMax) ∧
    ∀ i : Fin n, IsUUVTransportOn (vc i) sMax xS Tf (y i) vw

/-- Definitional characterization of `Papers.arxiv_2607_03407.IsEnsembleTransportOn`. -/
theorem isEnsembleTransportOn_def {n : ℕ}
    (vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS : EuclideanSpace ℝ (Fin 2)) (Tf : ℝ)
    (y : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)) (vw : ℝ → EuclideanSpace ℝ (Fin 2)) :
    IsEnsembleTransportOn vc sMax xS Tf y vw =
      (0 < Tf ∧ (∀ t ∈ Set.Icc 0 Tf, ‖vw t‖ ≤ sMax) ∧
        ∀ i : Fin n, IsUUVTransportOn (vc i) sMax xS Tf (y i) vw) := (rfl)

/-- Characterization of `Papers.arxiv_2607_03407.IsEnsembleTransportOn`. -/
@[simp, grind =]
lemma isEnsembleTransportOn_iff {n : ℕ} {vc sMax xS Tf y vw} :
    IsEnsembleTransportOn (n := n) vc sMax xS Tf y vw ↔
      0 < Tf ∧ (∀ t ∈ Set.Icc 0 Tf, ‖vw t‖ ≤ sMax) ∧
        ∀ i : Fin n, IsUUVTransportOn (vc i) sMax xS Tf (y i) vw :=
  Iff.rfl

/-- The travel horizon `Tf` of an `IsEnsembleTransportOn` trajectory family is positive. -/
lemma IsEnsembleTransportOn.tf_pos {n : ℕ} {vc sMax xS Tf y vw}
    (h : IsEnsembleTransportOn (n := n) vc sMax xS Tf y vw) : 0 < Tf := h.1

/-- The shared propulsion velocity of an `IsEnsembleTransportOn` trajectory family obeys
`‖vw t‖ ≤ sMax` on `Set.Icc 0 Tf`. -/
lemma IsEnsembleTransportOn.norm_vw_le {n : ℕ} {vc sMax xS Tf y vw}
    (h : IsEnsembleTransportOn (n := n) vc sMax xS Tf y vw) {t : ℝ}
    (ht : t ∈ Set.Icc 0 Tf) : ‖vw t‖ ≤ sMax := h.2.1 t ht

/-- Each ensemble member of an `IsEnsembleTransportOn` trajectory family solves the
corresponding single-model transport ODE. -/
lemma IsEnsembleTransportOn.member {n : ℕ} {vc sMax xS Tf y vw}
    (h : IsEnsembleTransportOn (n := n) vc sMax xS Tf y vw) (i : Fin n) :
    IsUUVTransportOn (vc i) sMax xS Tf (y i) vw := h.2.2 i

/-- For nonempty ensembles (`[NeZero n]`), `IsEnsembleTransportOn` is equivalent to every
member `i : Fin n` satisfying `IsUUVTransportOn`. -/
theorem isEnsembleTransportOn_iff_forall {n : ℕ} [NeZero n] {vc sMax xS Tf y vw} :
    IsEnsembleTransportOn (n := n) vc sMax xS Tf y vw ↔
      ∀ i : Fin n, IsUUVTransportOn (vc i) sMax xS Tf (y i) vw := by
  constructor
  · intro h i; exact h.member i
  · intro h; have h0 := h 0; exact ⟨h0.tf_pos, fun t ht ↦ h0.norm_vw_le ht, h⟩

end TransportODE

/-! ### 3. Maximum ground speed and optimal propulsion -/

section MaxGroundSpeed

/-- Maximum ground speed of a UUV with maximum propulsion speed `sMax` in heading direction
`θ` under ocean current `vc`:
`⟪vc, polarUnitVec θ⟫_ℝ + Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2)`. -/
noncomputable def maxGroundSpeed (θ : ℝ) (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) : ℝ :=
  ⟪vc, polarUnitVec θ⟫_ℝ + Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2607_03407.maxGroundSpeed`. -/
theorem maxGroundSpeed_def (θ : ℝ) (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) :
    maxGroundSpeed θ vc sMax =
      ⟪vc, polarUnitVec θ⟫_ℝ + Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) := (rfl)

/-- Evaluation formula for `Papers.arxiv_2607_03407.maxGroundSpeed`. -/
@[simp, grind =]
lemma maxGroundSpeed_apply (θ : ℝ) (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) :
    maxGroundSpeed θ vc sMax =
      ⟪vc, polarUnitVec θ⟫_ℝ + Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) := (rfl)

/-- Optimal propulsion vector relative to the water realizing
`Papers.arxiv_2607_03407.maxGroundSpeed` in heading direction `θ` under current `vc` and speed
bound `sMax`. -/
noncomputable def optPropulsion (θ : ℝ) (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) • polarUnitVec θ -
    ⟪vc, polarTanVec θ⟫_ℝ • polarTanVec θ

/-- Definitional unfolding of `Papers.arxiv_2607_03407.optPropulsion`. -/
theorem optPropulsion_def (θ : ℝ) (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) :
    optPropulsion θ vc sMax =
      Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) • polarUnitVec θ -
        ⟪vc, polarTanVec θ⟫_ℝ • polarTanVec θ := (rfl)

/-- Evaluation formula for `Papers.arxiv_2607_03407.optPropulsion`. -/
@[simp, grind =]
lemma optPropulsion_apply (θ : ℝ) (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) :
    optPropulsion θ vc sMax =
      Real.sqrt (sMax ^ 2 - ⟪vc, polarTanVec θ⟫_ℝ ^ 2) • polarUnitVec θ -
        ⟪vc, polarTanVec θ⟫_ℝ • polarTanVec θ := (rfl)

/-- Trajectory predicate for the control-direction transport ODE
`y'(t) = maxGroundSpeed (θ t) (vc (y t) t) sMax • polarUnitVec (θ t)` on `(0, Tf)` with initial
position `y 0 = xS`. -/
def IsControlDirectionTrajOn
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS : EuclideanSpace ℝ (Fin 2)) (Tf : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) : Prop :=
  0 < Tf ∧ y 0 = xS ∧ ContinuousOn y (Set.Icc 0 Tf) ∧
    ∀ t ∈ Set.Ioo 0 Tf,
      HasDerivAt y (maxGroundSpeed (θ t) (vc (y t) t) sMax • polarUnitVec (θ t)) t

/-- Definitional characterization of `Papers.arxiv_2607_03407.IsControlDirectionTrajOn`. -/
theorem isControlDirectionTrajOn_def
    (vc : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS : EuclideanSpace ℝ (Fin 2)) (Tf : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin 2)) (θ : ℝ → ℝ) :
    IsControlDirectionTrajOn vc sMax xS Tf y θ =
      (0 < Tf ∧ y 0 = xS ∧ ContinuousOn y (Set.Icc 0 Tf) ∧
        ∀ t ∈ Set.Ioo 0 Tf,
          HasDerivAt y (maxGroundSpeed (θ t) (vc (y t) t) sMax • polarUnitVec (θ t)) t) := (rfl)

/-- Characterization of `Papers.arxiv_2607_03407.IsControlDirectionTrajOn`. -/
@[simp, grind =]
lemma isControlDirectionTrajOn_iff {vc sMax xS Tf y θ} :
    IsControlDirectionTrajOn vc sMax xS Tf y θ ↔
      0 < Tf ∧ y 0 = xS ∧ ContinuousOn y (Set.Icc 0 Tf) ∧
        ∀ t ∈ Set.Ioo 0 Tf,
          HasDerivAt y (maxGroundSpeed (θ t) (vc (y t) t) sMax • polarUnitVec (θ t)) t :=
  Iff.rfl

/-- The travel horizon `Tf` of an `IsControlDirectionTrajOn` trajectory is positive. -/
lemma IsControlDirectionTrajOn.tf_pos {vc sMax xS Tf y θ}
    (h : IsControlDirectionTrajOn vc sMax xS Tf y θ) : 0 < Tf := h.1

/-- An `IsControlDirectionTrajOn` trajectory satisfies `y 0 = xS`. -/
lemma IsControlDirectionTrajOn.initial {vc sMax xS Tf y θ}
    (h : IsControlDirectionTrajOn vc sMax xS Tf y θ) : y 0 = xS := h.2.1

/-- An `IsControlDirectionTrajOn` trajectory is continuous on `Set.Icc 0 Tf`. -/
lemma IsControlDirectionTrajOn.continuousOn {vc sMax xS Tf y θ}
    (h : IsControlDirectionTrajOn vc sMax xS Tf y θ) : ContinuousOn y (Set.Icc 0 Tf) := h.2.2.1

/-- An `IsControlDirectionTrajOn` trajectory solves the control-direction ODE on
`Set.Ioo 0 Tf`. -/
lemma IsControlDirectionTrajOn.hasDerivAt {vc sMax xS Tf y θ}
    (h : IsControlDirectionTrajOn vc sMax xS Tf y θ) {t : ℝ} (ht : t ∈ Set.Ioo 0 Tf) :
    HasDerivAt y (maxGroundSpeed (θ t) (vc (y t) t) sMax • polarUnitVec (θ t)) t := h.2.2.2 t ht

/-- `Papers.arxiv_2607_03407.maxGroundSpeed` is `2π`-periodic in the heading angle `θ`. -/
theorem maxGroundSpeed_add_two_pi (θ : ℝ) (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) :
    maxGroundSpeed (θ + 2 * Real.pi) vc sMax = maxGroundSpeed θ vc sMax := by
  simp only [maxGroundSpeed_apply, polarUnitVec_add_two_pi, polarTanVec_add_two_pi]

/-- `Papers.arxiv_2607_03407.optPropulsion` is `2π`-periodic in the heading angle `θ`. -/
theorem optPropulsion_add_two_pi (θ : ℝ) (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ) :
    optPropulsion (θ + 2 * Real.pi) vc sMax = optPropulsion θ vc sMax := by
  simp only [optPropulsion_apply, polarUnitVec_add_two_pi, polarTanVec_add_two_pi]

/-- `Papers.arxiv_2607_03407.maxGroundSpeed` depends on `θ` only through `polarUnitVec θ`. -/
theorem maxGroundSpeed_eq_of_polarUnitVec_eq {θ₁ θ₂ : ℝ} (vc : EuclideanSpace ℝ (Fin 2)) (sMax : ℝ)
    (h : polarUnitVec θ₁ = polarUnitVec θ₂) :
    maxGroundSpeed θ₁ vc sMax = maxGroundSpeed θ₂ vc sMax := by
  simp only [maxGroundSpeed_apply, h, polarTanVec_eq_of_polarUnitVec_eq h]

/-- Zero-current law: when `vc = 0` and `0 ≤ sMax`, `Papers.arxiv_2607_03407.maxGroundSpeed`
reduces to `sMax` in every direction `θ`. -/
theorem maxGroundSpeed_zero (θ : ℝ) {sMax : ℝ} (hs : 0 ≤ sMax) :
    maxGroundSpeed θ 0 sMax = sMax := by
  simp only [maxGroundSpeed_apply, inner_zero_left, zero_pow (by decide : 2 ≠ 0), sub_zero,
    zero_add]
  exact Real.sqrt_sq hs

/-- Zero-current law for propulsion: when `vc = 0` and `0 ≤ sMax`,
`Papers.arxiv_2607_03407.optPropulsion` equals `sMax • polarUnitVec θ`. -/
theorem optPropulsion_zero (θ : ℝ) {sMax : ℝ} (hs : 0 ≤ sMax) :
    optPropulsion θ 0 sMax = sMax • polarUnitVec θ := by
  simp only [optPropulsion_apply, inner_zero_left, zero_pow (by decide : 2 ≠ 0), sub_zero,
    zero_smul, sub_zero]
  rw [Real.sqrt_sq hs]

end MaxGroundSpeed

end Papers.arxiv_2607_03407
