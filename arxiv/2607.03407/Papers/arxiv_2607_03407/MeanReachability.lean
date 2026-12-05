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

public import Papers.arxiv_2607_03407.IndepTravelTime
public import Papers.arxiv_2607_03407.TimeDepTravel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Ensemble Mean Reachability Time, Bellman Inequalities, and Witnesses

Formalization of the time-independent / time-dependent travel-time agreement for stationary
currents, ensemble mean reachability times, minimal mean reachability time value functions,
boundary conditions, uniform lower and straight-line upper bounds, fast-sweeping initialization
bounds, Bellman concatenation inequalities, identical-ensemble deterministic reductions,
constant-current straight-line optimality, and non-vacuity / symmetry witnesses for Jonathan
Valyou, Jeremy Brandman, and Sanghyun Lee, *Optimal mean-time path planning for unmanned
underwater vehicles: a Hamilton-Jacobi approach* (`arXiv:2607.03407v1`), verified under
standard Lean axioms.

## Main declarations

- **Stationary agreement**: `Papers.arxiv_2607_03407.timeDepTravelTime_eq_indepTravelTime`,
  `Papers.arxiv_2607_03407.timeDepMeanReachabilityTime_eq_indepMeanReachabilityTime`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTime_eq_indep`.
- **Ensemble mean and minimal reachability times**:
  `Papers.arxiv_2607_03407.indepMeanReachabilityTime`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep`,
  `Papers.arxiv_2607_03407.timeDepMeanReachabilityTime`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTime` (with `_def`, `_trivial`, `_nonneg`, and
  boundary conditions `_self_eq_zero`).
- **Bounds and Bellman inequalities**:
  `Papers.arxiv_2607_03407.norm_sub_div_le_minMeanReachabilityTimeIndep`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep_le_straight`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep_le_div_sub`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep_le_two_div`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep_concat_le`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep_triangle`,
  `Papers.arxiv_2607_03407.norm_sub_div_le_minMeanReachabilityTime`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTime_le_straight`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTime_le_two_div`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTime_concat_le`.
- **Identical-ensemble deterministic reduction**:
  `Papers.arxiv_2607_03407.indepMeanReachabilityTime_eq_of_const_ensemble`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep_eq_deterministic`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep_eq_singleton`,
  `Papers.arxiv_2607_03407.timeDepMeanReachabilityTime_eq_of_const_ensemble`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTime_eq_deterministic`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTime_eq_singleton`.
- **Constant-current ensemble optimality & witnesses**:
  `Papers.arxiv_2607_03407.indepMeanReachabilityTime_constant_straight_le`,
  `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep_constant_eq_straight`,
  `Papers.arxiv_2607_03407.witness_reachability_on_open_convex_domain`,
  `Papers.arxiv_2607_03407.example4a_symmetric_ensemble_witness`.

## Source correspondence

Anchored to `SpringerJournal/revision_v1_nocolor_nocomments.tex`
(`arXiv:2607.03407v1`):
- Section 2.3 (`\label{sec:mrt}`, `\eqref{eq:weighted-time}`, `\eqref{eq:u-def}`): ensemble mean
  and minimal mean reachability time.
- Section 2.5 (`\eqref{eqn:bc-hj}`): boundary condition `u(xS, xS) = 0`.
- Section 3.6: fast-sweeping initialization upper bound `(2 / sMax) * ‖x - xS‖`.
- Section 4.1: identical-ensemble deterministic reduction.
- Section 4.4a: constant-current straight-line optimality and
  five-member symmetric ensemble.

## Formalization Notes

None.
-/

public section

open InnerProductSpace ProbabilityTheory

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2607_03407

/-! ### 1. Ensemble mean and minimal mean reachability time -/

section MeanReachabilityTime

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}

/-- Agreement of `Papers.arxiv_2607_03407.timeDepTravelTime` and
`Papers.arxiv_2607_03407.indepTravelTime` when `vc` is independent of time. -/
theorem timeDepTravelTime_eq_indepTravelTime
    {sMax r : ℝ} {vc₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (γ : UnitSpeedPath Ω) (hvc_cont : ContinuousOn vc₀ Ω)
    (hr : r < sMax) (hvc_bound : ∀ x ∈ Ω, ‖vc₀ x‖ ≤ r) :
    timeDepTravelTime (fun x _ ↦ vc₀ x) sMax γ = indepTravelTime vc₀ sMax γ := by
  rw [timeDepTravelTime_def, indepTravelTime_def]
  exact timeDepTravelFun_eq_indepTravel γ hvc_cont hr hvc_bound γ.len ⟨γ.len_nonneg, le_rfl⟩

/-- Ensemble mean travel time along `γ` for time-independent currents `vc₀` and weights `p`. -/
noncomputable def indepMeanReachabilityTime (p : Fin n → ℝ)
    (vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) : ℝ :=
  ∑ i : Fin n, p i * indepTravelTime (vc₀ i) sMax γ

/-- Definitional unfolding of `Papers.arxiv_2607_03407.indepMeanReachabilityTime`. -/
theorem indepMeanReachabilityTime_def (p : Fin n → ℝ)
    (vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) : indepMeanReachabilityTime p vc₀ sMax γ =
      ∑ i : Fin n, p i * indepTravelTime (vc₀ i) sMax γ := by
  rfl

/-- Ensemble mean time-independent travel time along a zero-length trivial path vanishes. -/
@[simp, grind =]
theorem indepMeanReachabilityTime_trivial (p : Fin n → ℝ)
    (vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) :
    indepMeanReachabilityTime p vc₀ sMax (UnitSpeedPath.trivial x hx) = 0 := by
  simp [indepMeanReachabilityTime_def]

/-- Minimal mean reachability time `u(x, xS)` from `xS` to `x` in `Ω` under time-independent
ensemble currents `vc₀` and probability weights `p`. -/
noncomputable def minMeanReachabilityTimeIndep
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin n → ℝ)
    (vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (indepMeanReachabilityTime p vc₀ sMax ''
    {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = x})

/-- Definitional unfolding of `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep`. -/
theorem minMeanReachabilityTimeIndep_def
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin n → ℝ)
    (vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS x : EuclideanSpace ℝ (Fin 2)) :
    minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x =
      sInf (indepMeanReachabilityTime p vc₀ sMax ''
        {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = x}) := by
  rfl

/-- Ensemble mean travel time along `γ` for time-dependent currents `vc` and weights `p`. -/
noncomputable def timeDepMeanReachabilityTime (p : Fin n → ℝ)
    (vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) : ℝ :=
  ∑ i : Fin n, p i * timeDepTravelTime (vc i) sMax γ

/-- Definitional unfolding of `Papers.arxiv_2607_03407.timeDepMeanReachabilityTime`. -/
theorem timeDepMeanReachabilityTime_def (p : Fin n → ℝ)
    (vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (γ : UnitSpeedPath Ω) : timeDepMeanReachabilityTime p vc sMax γ =
      ∑ i : Fin n, p i * timeDepTravelTime (vc i) sMax γ := by
  rfl

/-- Ensemble mean time-dependent travel time along a zero-length trivial path vanishes. -/
@[simp, grind =]
theorem timeDepMeanReachabilityTime_trivial (p : Fin n → ℝ)
    (vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ Ω) :
    timeDepMeanReachabilityTime p vc sMax (UnitSpeedPath.trivial x hx) = 0 := by
  simp [timeDepMeanReachabilityTime_def]

/-- Minimal mean reachability time `u(x, xS)` from `xS` to `x` in `Ω` under time-dependent
ensemble currents `vc` and probability weights `p`. -/
noncomputable def minMeanReachabilityTime
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin n → ℝ)
    (vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  sInf (timeDepMeanReachabilityTime p vc sMax ''
    {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = x})

/-- Definitional unfolding of `Papers.arxiv_2607_03407.minMeanReachabilityTime`. -/
theorem minMeanReachabilityTime_def
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (p : Fin n → ℝ)
    (vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
    (sMax : ℝ) (xS x : EuclideanSpace ℝ (Fin 2)) :
    minMeanReachabilityTime Ω p vc sMax xS x =
      sInf (timeDepMeanReachabilityTime p vc sMax ''
        {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = x}) := by
  rfl

/-- Agreement of `Papers.arxiv_2607_03407.timeDepMeanReachabilityTime` and
`Papers.arxiv_2607_03407.indepMeanReachabilityTime` when the ensemble currents are independent
of time. -/
theorem timeDepMeanReachabilityTime_eq_indepMeanReachabilityTime {p : Fin n → ℝ}
    {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {sMax r : ℝ}
    (γ : UnitSpeedPath Ω) (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω)
    (hr : r < sMax) (hvc_bound : ∀ i, ∀ x ∈ Ω, ‖vc₀ i x‖ ≤ r) :
    timeDepMeanReachabilityTime p (fun i x _ ↦ vc₀ i x) sMax γ =
      indepMeanReachabilityTime p vc₀ sMax γ := by
  rw [timeDepMeanReachabilityTime_def, indepMeanReachabilityTime_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [timeDepTravelTime_eq_indepTravelTime γ (hvc_cont i) hr (hvc_bound i)]

/-- Agreement of `Papers.arxiv_2607_03407.minMeanReachabilityTime` and
`Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep` when the ensemble currents are
independent of time. -/
theorem minMeanReachabilityTime_eq_indep {p : Fin n → ℝ}
    {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {sMax r : ℝ}
    (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω) (hr : r < sMax)
    (hvc_bound : ∀ i, ∀ x ∈ Ω, ‖vc₀ i x‖ ≤ r) (xS x : EuclideanSpace ℝ (Fin 2)) :
    minMeanReachabilityTime Ω p (fun i x _ ↦ vc₀ i x) sMax xS x =
      minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x := by
  rw [minMeanReachabilityTime_def, minMeanReachabilityTimeIndep_def,
    show timeDepMeanReachabilityTime p (fun i x _ ↦ vc₀ i x) sMax =
        indepMeanReachabilityTime p vc₀ sMax from
      funext fun γ ↦ timeDepMeanReachabilityTime_eq_indepMeanReachabilityTime
        γ hvc_cont hr hvc_bound]

private lemma inv_sub_le_two_div {sMax r : ℝ} (hr0 : 0 ≤ r) (hr : r < sMax)
    (hr_half : r ≤ sMax / 2) : (sMax - r)⁻¹ ≤ 2 / sMax := by
  have hs_pos : 0 < sMax := hr0.trans_lt hr
  have hinv := (inv_le_inv₀ (sub_pos.mpr hr) (by positivity : 0 < sMax / 2)).mpr (by linarith)
  simpa only [one_div, inv_div] using hinv

private lemma sInf_eq_zero_of_zero_mem_nonneg {f : UnitSpeedPath Ω → ℝ}
    {xS : EuclideanSpace ℝ (Fin 2)} (hxS : xS ∈ Ω)
    (hf_triv : f (UnitSpeedPath.trivial xS hxS) = 0)
    (hf_nn : ∀ γ : UnitSpeedPath Ω, 0 ≤ f γ) :
    sInf (f '' {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = xS}) = 0 :=
  le_antisymm
    (csInf_le ⟨0, by rintro t ⟨γ, _, rfl⟩; exact hf_nn γ⟩
      ⟨UnitSpeedPath.trivial xS hxS,
        ⟨UnitSpeedPath.trivial_start xS hxS, UnitSpeedPath.trivial_endpoint xS hxS⟩, hf_triv⟩)
    (le_csInf
      ⟨0, UnitSpeedPath.trivial xS hxS,
        ⟨UnitSpeedPath.trivial_start xS hxS, UnitSpeedPath.trivial_endpoint xS hxS⟩, hf_triv⟩
      (by rintro t ⟨γ, _, rfl⟩; exact hf_nn γ))

/-- Nonnegativity of `Papers.arxiv_2607_03407.indepMeanReachabilityTime` under probability
weights and uniformly subcritical currents. -/
theorem indepMeanReachabilityTime_nonneg {p : Fin n → ℝ}
    {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (hp : IsProbDist p) (hvc : ∀ i, ∀ x ∈ Ω, ‖vc₀ i x‖ < sMax)
    (γ : UnitSpeedPath Ω) : 0 ≤ indepMeanReachabilityTime p vc₀ sMax γ :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.nonneg i) (indepTravelTime_nonneg γ (hvc i))

/-- Nonnegativity of `Papers.arxiv_2607_03407.timeDepMeanReachabilityTime` under probability
weights and ensemble regularity. -/
theorem timeDepMeanReachabilityTime_nonneg {p : Fin n → ℝ}
    {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax r K : ℝ} (hp : IsProbDist p) (hreg : IsEnsembleRegularOn Ω sMax r K vc)
    (γ : UnitSpeedPath Ω) : 0 ≤ timeDepMeanReachabilityTime p vc sMax γ :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hp.nonneg i) (timeDepTravelTime_nonneg γ (hreg.member i))

/-- Boundary condition `u(xS, xS) = 0` for the time-independent minimal mean reachability
time. -/
theorem minMeanReachabilityTimeIndep_self_eq_zero {p : Fin n → ℝ}
    {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hp : IsProbDist p) (hvc : ∀ i, ∀ x ∈ Ω, ‖vc₀ i x‖ < sMax)
    {xS : EuclideanSpace ℝ (Fin 2)} (hxS : xS ∈ Ω) :
    minMeanReachabilityTimeIndep Ω p vc₀ sMax xS xS = 0 :=
  sInf_eq_zero_of_zero_mem_nonneg hxS (indepMeanReachabilityTime_trivial p vc₀ sMax xS hxS)
    (indepMeanReachabilityTime_nonneg hp hvc)

/-- Boundary condition `u(xS, xS) = 0` for the time-dependent minimal mean reachability time. -/
theorem minMeanReachabilityTime_self_eq_zero {p : Fin n → ℝ}
    {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)} {sMax r K : ℝ}
    (hp : IsProbDist p) (hreg : IsEnsembleRegularOn Ω sMax r K vc)
    {xS : EuclideanSpace ℝ (Fin 2)} (hxS : xS ∈ Ω) :
    minMeanReachabilityTime Ω p vc sMax xS xS = 0 :=
  sInf_eq_zero_of_zero_mem_nonneg hxS (timeDepMeanReachabilityTime_trivial p vc sMax xS hxS)
    (timeDepMeanReachabilityTime_nonneg hp hreg)

private lemma norm_sub_div_le_sInf_weighted {p : Fin n → ℝ} {T : Fin n → UnitSpeedPath Ω → ℝ}
    {sMax r : ℝ} (hp : IsProbDist p) (hr : r < sMax) (hr0 : 0 ≤ r)
    (hT_lo : ∀ i (γ : UnitSpeedPath Ω), γ.len / (sMax + r) ≤ T i γ)
    {xS x : EuclideanSpace ℝ (Fin 2)}
    (hreach : ∃ γ : UnitSpeedPath Ω, γ.curve 0 = xS ∧ γ.curve γ.len = x) :
    ‖x - xS‖ / (sMax + r) ≤ sInf ((fun γ ↦ ∑ i : Fin n, p i * T i γ) ''
        {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = x}) := by
  obtain ⟨γ₀, hγ₀⟩ := hreach
  refine le_csInf ⟨∑ i : Fin n, p i * T i γ₀, γ₀, hγ₀, rfl⟩ fun t ⟨γ, ⟨h0, hlen⟩, ht⟩ ↦ ?_
  have hchord : ‖x - xS‖ / (sMax + r) ≤ γ.len / (sMax + r) := by
    rw [← h0, ← hlen]; exact div_le_div_of_nonneg_right γ.norm_sub_le_len (by linarith)
  calc ‖x - xS‖ / (sMax + r)
    _ = ∑ i : Fin n, p i * (‖x - xS‖ / (sMax + r)) := by
        rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
    _ ≤ t := ht ▸ Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hchord.trans (hT_lo i γ)) (hp.nonneg i)

section IndepBounds

variable {p : Fin n → ℝ} {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
  {sMax r : ℝ}

/-- Reachable lower bound
`‖x - xS‖ / (sMax + r) ≤ minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x`. -/
theorem norm_sub_div_le_minMeanReachabilityTimeIndep
    (hp : IsProbDist p) (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω) (hr : r < sMax)
    (hvc_bound : ∀ i, ∀ z ∈ Ω, ‖vc₀ i z‖ ≤ r) {xS x : EuclideanSpace ℝ (Fin 2)}
    (hreach : ∃ γ : UnitSpeedPath Ω, γ.curve 0 = xS ∧ γ.curve γ.len = x) :
    ‖x - xS‖ / (sMax + r) ≤ minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x := by
  obtain ⟨γ₀, hγ₀⟩ := hreach; obtain ⟨i₀⟩ := hp.nonempty
  exact norm_sub_div_le_sInf_weighted hp hr
    ((norm_nonneg _).trans (hvc_bound i₀ _ (γ₀.mem_domain 0 ⟨le_rfl, γ₀.len_nonneg⟩)))
    (fun i γ ↦ (indepTravelTime_bounds γ (hvc_cont i) hr (hvc_bound i)).1) ⟨γ₀, hγ₀⟩

/-- Straight-segment upper bound on `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep`. -/
theorem minMeanReachabilityTimeIndep_le_straight
    (hp : IsProbDist p) (hvc : ∀ i, ∀ z ∈ Ω, ‖vc₀ i z‖ < sMax)
    {xS x : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ xS x ⊆ Ω) :
    minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x ≤
      indepMeanReachabilityTime p vc₀ sMax (UnitSpeedPath.straight xS x hseg) := by
  rw [minMeanReachabilityTimeIndep_def]
  exact csInf_le
    ⟨0, by rintro t ⟨γ, _, rfl⟩; exact indepMeanReachabilityTime_nonneg hp hvc γ⟩
    ⟨UnitSpeedPath.straight xS x hseg,
      ⟨UnitSpeedPath.straight_start xS x hseg,
        UnitSpeedPath.straight_endpoint xS x hseg⟩, rfl⟩

/-- Explicit upper bound `minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x ≤ ‖x - xS‖ / (sMax - r)`
along a straight segment contained in `Ω`. -/
theorem minMeanReachabilityTimeIndep_le_div_sub
    (hp : IsProbDist p) (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω) (hr : r < sMax)
    (hvc_bound : ∀ i, ∀ z ∈ Ω, ‖vc₀ i z‖ ≤ r) {xS x : EuclideanSpace ℝ (Fin 2)}
    (hseg : segment ℝ xS x ⊆ Ω) :
    minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x ≤ ‖x - xS‖ / (sMax - r) := by
  refine (minMeanReachabilityTimeIndep_le_straight hp
    (fun i z hz ↦ (hvc_bound i z hz).trans_lt hr) hseg).trans ?_
  rw [indepMeanReachabilityTime_def]
  calc ∑ i : Fin n, p i * indepTravelTime (vc₀ i) sMax (UnitSpeedPath.straight xS x hseg)
    _ ≤ ∑ i : Fin n, p i * (‖x - xS‖ / (sMax - r)) := Finset.sum_le_sum fun i _ ↦ by
        have hbd := (indepTravelTime_bounds (UnitSpeedPath.straight xS x hseg) (hvc_cont i) hr
          (hvc_bound i)).2
        rw [UnitSpeedPath.straight_len] at hbd
        exact mul_le_mul_of_nonneg_left hbd (hp.nonneg i)
    _ = ‖x - xS‖ / (sMax - r) := by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- Fast-sweeping initialization bound: when `r ≤ sMax / 2`, the minimal mean reachability time
is bounded above by `(2 / sMax) * ‖x - xS‖` along any straight segment contained in `Ω`. -/
theorem minMeanReachabilityTimeIndep_le_two_div
    (hp : IsProbDist p) (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω) (hr : r < sMax)
    (hr_half : r ≤ sMax / 2) (hvc_bound : ∀ i, ∀ z ∈ Ω, ‖vc₀ i z‖ ≤ r)
    {xS x : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ xS x ⊆ Ω) :
    minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x ≤ (2 / sMax) * ‖x - xS‖ := by
  obtain ⟨i₀⟩ := hp.nonempty
  have hr0 : 0 ≤ r := (norm_nonneg _).trans (hvc_bound i₀ xS (hseg (left_mem_segment ℝ xS x)))
  refine (minMeanReachabilityTimeIndep_le_div_sub hp hvc_cont hr hvc_bound hseg).trans ?_
  rw [div_eq_mul_inv, mul_comm ‖x - xS‖]
  exact mul_le_mul_of_nonneg_right (inv_sub_le_two_div hr0 hr hr_half) (norm_nonneg _)

/-- Dynamic-programming / Bellman concatenation inequality for
`Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep`: if `z` is reachable from `xS` and `γ₂`
connects `z` to `x`, then `u(x, xS) ≤ u(z, xS) + indepMeanReachabilityTime p vc₀ sMax γ₂`. -/
theorem minMeanReachabilityTimeIndep_concat_le
    (hp : IsProbDist p) (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω) (hr : r < sMax)
    (hvc_bound : ∀ i, ∀ y ∈ Ω, ‖vc₀ i y‖ ≤ r) {xS z x : EuclideanSpace ℝ (Fin 2)}
    (hreach : ∃ γ₁ : UnitSpeedPath Ω, γ₁.curve 0 = xS ∧ γ₁.curve γ₁.len = z)
    (γ₂ : UnitSpeedPath Ω) (hγ₂_start : γ₂.curve 0 = z) (hγ₂_end : γ₂.curve γ₂.len = x) :
    minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x ≤
      minMeanReachabilityTimeIndep Ω p vc₀ sMax xS z +
        indepMeanReachabilityTime p vc₀ sMax γ₂ := by
  obtain ⟨γ₁₀, hγ₁₀⟩ := hreach
  have hbdd : BddBelow (indepMeanReachabilityTime p vc₀ sMax ''
      {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = x}) :=
    ⟨0, fun t ⟨γ, _, ht⟩ ↦ ht ▸ indepMeanReachabilityTime_nonneg hp
      (fun i y hy ↦ (hvc_bound i y hy).trans_lt hr) γ⟩
  rw [← sub_le_iff_le_add, minMeanReachabilityTimeIndep_def, minMeanReachabilityTimeIndep_def]
  refine le_csInf ⟨indepMeanReachabilityTime p vc₀ sMax γ₁₀, γ₁₀, hγ₁₀, rfl⟩ ?_
  rintro t ⟨γ₁, ⟨hγ₁_start, hγ₁_end⟩, rfl⟩
  rw [sub_le_iff_le_add]
  have hjoin : γ₁.curve γ₁.len = γ₂.curve 0 := hγ₁_end.trans hγ₂_start.symm
  have hcat_sum : indepMeanReachabilityTime p vc₀ sMax (γ₁.concat γ₂ hjoin) =
      indepMeanReachabilityTime p vc₀ sMax γ₁ + indepMeanReachabilityTime p vc₀ sMax γ₂ := by
    simp only [indepMeanReachabilityTime_def, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [indepTravelTime_concat γ₁ γ₂ hjoin (hvc_cont i) hr (hvc_bound i)]
  rw [← hcat_sum]
  exact csInf_le hbdd ⟨γ₁.concat γ₂ hjoin, ⟨by simp [hγ₁_start], by
    rw [UnitSpeedPath.concat_endpoint, hγ₂_end]⟩, rfl⟩

/-- Triangle inequality for `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep` across
reachable `xS`, `z`, `x`. -/
theorem minMeanReachabilityTimeIndep_triangle
    (hp : IsProbDist p) (hvc_cont : ∀ i, ContinuousOn (vc₀ i) Ω) (hr : r < sMax)
    (hvc_bound : ∀ i, ∀ y ∈ Ω, ‖vc₀ i y‖ ≤ r) {xS z x : EuclideanSpace ℝ (Fin 2)}
    (hreach₁ : ∃ γ₁ : UnitSpeedPath Ω, γ₁.curve 0 = xS ∧ γ₁.curve γ₁.len = z)
    (hreach₂ : ∃ γ₂ : UnitSpeedPath Ω, γ₂.curve 0 = z ∧ γ₂.curve γ₂.len = x) :
    minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x ≤
      minMeanReachabilityTimeIndep Ω p vc₀ sMax xS z +
        minMeanReachabilityTimeIndep Ω p vc₀ sMax z x := by
  obtain ⟨γ₂₀, hγ₂₀⟩ := hreach₂
  rw [← sub_le_iff_le_add']; nth_rw 2 [minMeanReachabilityTimeIndep_def]
  refine le_csInf ⟨indepMeanReachabilityTime p vc₀ sMax γ₂₀, γ₂₀, hγ₂₀, rfl⟩ ?_
  rintro t ⟨γ₂, ⟨hγ₂_start, hγ₂_end⟩, rfl⟩
  rw [sub_le_iff_le_add']
  exact minMeanReachabilityTimeIndep_concat_le hp hvc_cont hr hvc_bound hreach₁ γ₂
    hγ₂_start hγ₂_end

end IndepBounds

section TimeDepBounds

variable {p : Fin n → ℝ} {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
  {sMax r K : ℝ}

/-- Reachable lower bound `‖x - xS‖ / (sMax + r) ≤ minMeanReachabilityTime Ω p vc sMax xS x` in
the time-dependent case. -/
theorem norm_sub_div_le_minMeanReachabilityTime
    (hp : IsProbDist p) (hreg : IsEnsembleRegularOn Ω sMax r K vc)
    {xS x : EuclideanSpace ℝ (Fin 2)}
    (hreach : ∃ γ : UnitSpeedPath Ω, γ.curve 0 = xS ∧ γ.curve γ.len = x) :
    ‖x - xS‖ / (sMax + r) ≤ minMeanReachabilityTime Ω p vc sMax xS x := by
  obtain ⟨γ₀, hγ₀⟩ := hreach; obtain ⟨i₀⟩ := hp.nonempty
  exact norm_sub_div_le_sInf_weighted hp hreg.lt
    ((norm_nonneg _).trans
      ((hreg.member i₀).norm_le (γ₀.mem_domain 0 ⟨le_rfl, γ₀.len_nonneg⟩) 0))
    (fun i γ ↦ (timeDepTravelTime_bounds γ (hreg.member i)).1) ⟨γ₀, hγ₀⟩

/-- Straight-segment upper bound on `Papers.arxiv_2607_03407.minMeanReachabilityTime`. -/
theorem minMeanReachabilityTime_le_straight
    (hp : IsProbDist p) (hreg : IsEnsembleRegularOn Ω sMax r K vc)
    {xS x : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ xS x ⊆ Ω) :
    minMeanReachabilityTime Ω p vc sMax xS x ≤
      timeDepMeanReachabilityTime p vc sMax (UnitSpeedPath.straight xS x hseg) := by
  rw [minMeanReachabilityTime_def]
  exact csInf_le
    ⟨0, by rintro t ⟨γ, _, rfl⟩; exact timeDepMeanReachabilityTime_nonneg hp hreg γ⟩
    ⟨UnitSpeedPath.straight xS x hseg,
      ⟨UnitSpeedPath.straight_start xS x hseg,
        UnitSpeedPath.straight_endpoint xS x hseg⟩, rfl⟩

/-- Fast-sweeping initialization bound in the time-dependent case when `r ≤ sMax / 2`. -/
theorem minMeanReachabilityTime_le_two_div
    (hp : IsProbDist p) (hreg : IsEnsembleRegularOn Ω sMax r K vc) (hr_half : r ≤ sMax / 2)
    {xS x : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ xS x ⊆ Ω) :
    minMeanReachabilityTime Ω p vc sMax xS x ≤ (2 / sMax) * ‖x - xS‖ := by
  obtain ⟨i₀⟩ := hp.nonempty
  have hr0 : 0 ≤ r :=
    (norm_nonneg _).trans ((hreg.member i₀).norm_le (hseg (left_mem_segment ℝ xS x)) 0)
  refine (minMeanReachabilityTime_le_straight hp hreg hseg).trans ?_
  rw [timeDepMeanReachabilityTime_def]
  calc ∑ i : Fin n, p i * timeDepTravelTime (vc i) sMax (UnitSpeedPath.straight xS x hseg)
    _ ≤ ∑ i : Fin n, p i * (‖x - xS‖ / (sMax - r)) := Finset.sum_le_sum fun i _ ↦ by
        have hbd :=
          (timeDepTravelTime_bounds (UnitSpeedPath.straight xS x hseg) (hreg.member i)).2
        rw [UnitSpeedPath.straight_len] at hbd
        exact mul_le_mul_of_nonneg_left hbd (hp.nonneg i)
    _ = (sMax - r)⁻¹ * ‖x - xS‖ := by
        rw [← Finset.sum_mul, hp.sum_eq_one, one_mul, div_eq_mul_inv, mul_comm]
    _ ≤ (2 / sMax) * ‖x - xS‖ :=
        mul_le_mul_of_nonneg_right (inv_sub_le_two_div hr0 hreg.lt hr_half) (norm_nonneg _)

/-- Time-dependent Bellman concatenation inequality for
`Papers.arxiv_2607_03407.minMeanReachabilityTime` along concatenated paths `γ₁.concat γ₂`. -/
theorem minMeanReachabilityTime_concat_le
    (hp : IsProbDist p) (hreg : IsEnsembleRegularOn Ω sMax r K vc)
    (γ₁ γ₂ : UnitSpeedPath Ω) (hjoin : γ₁.curve γ₁.len = γ₂.curve 0) :
    minMeanReachabilityTime Ω p vc sMax (γ₁.curve 0) (γ₂.curve γ₂.len) ≤
      ∑ i : Fin n, p i * (timeDepTravelTime (vc i) sMax γ₁ +
        timeDepTravelTime (fun y t ↦ vc i y (timeDepTravelTime (vc i) sMax γ₁ + t))
          sMax γ₂) := by
  rw [minMeanReachabilityTime_def]
  have hbdd : BddBelow (timeDepMeanReachabilityTime p vc sMax ''
      {γ : UnitSpeedPath Ω | γ.curve 0 = γ₁.curve 0 ∧ γ.curve γ.len = γ₂.curve γ₂.len}) :=
    ⟨0, fun t ⟨γ, _, ht⟩ ↦ ht ▸ timeDepMeanReachabilityTime_nonneg hp hreg γ⟩
  refine csInf_le hbdd ⟨γ₁.concat γ₂ hjoin,
    ⟨UnitSpeedPath.concat_start γ₁ γ₂ hjoin, UnitSpeedPath.concat_endpoint γ₁ γ₂ hjoin⟩, ?_⟩
  rw [timeDepMeanReachabilityTime_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [timeDepTravelTime_concat γ₁ γ₂ hjoin (hreg.member i)]

end TimeDepBounds

/-! ### 2. Identical-ensemble deterministic reduction and constant-current optimality -/

section DeterministicAndConstantOptimality

/-- When all time-independent ensemble currents agree (`vc₀ i = vc_single`), the ensemble mean
travel time reduces to the single-model travel time `indepTravelTime vc_single sMax γ`. -/
theorem indepMeanReachabilityTime_eq_of_const_ensemble {p : Fin n → ℝ}
    {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vc_single : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (hp : IsProbDist p) (hconst : ∀ i, vc₀ i = vc_single)
    (γ : UnitSpeedPath Ω) :
    indepMeanReachabilityTime p vc₀ sMax γ = indepTravelTime vc_single sMax γ := by
  rw [indepMeanReachabilityTime_def]
  simp_rw [hconst]
  rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- When all time-independent ensemble currents agree (`vc₀ i = vc_single`), the minimal mean
reachability time reduces to the deterministic infimum of `indepTravelTime vc_single sMax`. -/
theorem minMeanReachabilityTimeIndep_eq_deterministic {p : Fin n → ℝ}
    {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vc_single : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (hp : IsProbDist p) (hconst : ∀ i, vc₀ i = vc_single)
    (xS x : EuclideanSpace ℝ (Fin 2)) :
    minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x =
      sInf (indepTravelTime vc_single sMax ''
        {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = x}) := by
  rw [minMeanReachabilityTimeIndep_def,
    show indepMeanReachabilityTime p vc₀ sMax = indepTravelTime vc_single sMax from
      funext (indepMeanReachabilityTime_eq_of_const_ensemble hp hconst)]

/-- When all time-independent ensemble currents agree (`vc₀ i = vc_single`), the minimal mean
reachability time equals the singleton-ensemble minimal reachability time. -/
theorem minMeanReachabilityTimeIndep_eq_singleton {p : Fin n → ℝ}
    {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {vc_single : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (hp : IsProbDist p) (hconst : ∀ i, vc₀ i = vc_single)
    (xS x : EuclideanSpace ℝ (Fin 2)) :
    minMeanReachabilityTimeIndep Ω p vc₀ sMax xS x =
      minMeanReachabilityTimeIndep Ω ![1] ![vc_single] sMax xS x := by
  have hp1 : IsProbDist (![1] : Fin 1 → ℝ) :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i; norm_num, by simp⟩
  rw [minMeanReachabilityTimeIndep_eq_deterministic hp hconst,
    minMeanReachabilityTimeIndep_eq_deterministic (vc_single := vc_single) hp1
      (fun i ↦ by fin_cases i; rfl)]

/-- When all time-dependent ensemble currents agree (`vc i = vc_single`), the ensemble mean
travel time reduces to the single-model travel time `timeDepTravelTime vc_single sMax γ`. -/
theorem timeDepMeanReachabilityTime_eq_of_const_ensemble {p : Fin n → ℝ}
    {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {vc_single : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (hp : IsProbDist p) (hconst : ∀ i, vc i = vc_single)
    (γ : UnitSpeedPath Ω) :
    timeDepMeanReachabilityTime p vc sMax γ = timeDepTravelTime vc_single sMax γ := by
  rw [timeDepMeanReachabilityTime_def]
  simp_rw [hconst]
  rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]

/-- When all time-dependent ensemble currents agree (`vc i = vc_single`), the minimal mean
reachability time reduces to the deterministic infimum of `timeDepTravelTime vc_single sMax`. -/
theorem minMeanReachabilityTime_eq_deterministic {p : Fin n → ℝ}
    {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {vc_single : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (hp : IsProbDist p) (hconst : ∀ i, vc i = vc_single)
    (xS x : EuclideanSpace ℝ (Fin 2)) :
    minMeanReachabilityTime Ω p vc sMax xS x =
      sInf (timeDepTravelTime vc_single sMax ''
        {γ : UnitSpeedPath Ω | γ.curve 0 = xS ∧ γ.curve γ.len = x}) := by
  rw [minMeanReachabilityTime_def,
    show timeDepMeanReachabilityTime p vc sMax = timeDepTravelTime vc_single sMax from
      funext (timeDepMeanReachabilityTime_eq_of_const_ensemble hp hconst)]

/-- When all time-dependent ensemble currents agree (`vc i = vc_single`), the minimal mean
reachability time equals the singleton-ensemble minimal reachability time. -/
theorem minMeanReachabilityTime_eq_singleton {p : Fin n → ℝ}
    {vc : Fin n → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {vc_single : EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2)}
    {sMax : ℝ} (hp : IsProbDist p) (hconst : ∀ i, vc i = vc_single)
    (xS x : EuclideanSpace ℝ (Fin 2)) :
    minMeanReachabilityTime Ω p vc sMax xS x =
      minMeanReachabilityTime Ω ![1] ![vc_single] sMax xS x := by
  have hp1 : IsProbDist (![1] : Fin 1 → ℝ) :=
    isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i; norm_num, by simp⟩
  rw [minMeanReachabilityTime_eq_deterministic hp hconst,
    minMeanReachabilityTime_eq_deterministic (vc_single := vc_single) hp1
      (fun i ↦ by fin_cases i; rfl)]

/-- Straight-line optimality for an ensemble of subcritical spatially constant currents:
whenever `vc₀ i = fun _ ↦ v₀ i` with `‖v₀ i‖ < sMax`, the straight segment from `xS` to `x`
minimizes `Papers.arxiv_2607_03407.indepMeanReachabilityTime` among all paths in `Ω`
connecting `xS` to `x`. -/
theorem indepMeanReachabilityTime_constant_straight_le {p : Fin n → ℝ}
    {vc₀ : Fin n → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v₀ : Fin n → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hp : IsProbDist p) (hconst : ∀ i, vc₀ i = fun _ ↦ v₀ i) (hv₀ : ∀ i, ‖v₀ i‖ < sMax)
    {xS x : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ xS x ⊆ Ω)
    (γ : UnitSpeedPath Ω) (hγ₀ : γ.curve 0 = xS) (hγ₁ : γ.curve γ.len = x) :
    indepMeanReachabilityTime p vc₀ sMax (UnitSpeedPath.straight xS x hseg) ≤
      indepMeanReachabilityTime p vc₀ sMax γ := by
  rw [indepMeanReachabilityTime_def, indepMeanReachabilityTime_def]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hconst i]
  exact mul_le_mul_of_nonneg_left
    (indepTravelTime_constant_straight_le (hv₀ i) hseg γ hγ₀ hγ₁) (hp.nonneg i)

/-- Exact straight-line formula for `Papers.arxiv_2607_03407.minMeanReachabilityTimeIndep`
when every ensemble member is a subcritical constant current `fun _ ↦ v₀ i`. -/
theorem minMeanReachabilityTimeIndep_constant_eq_straight {p : Fin n → ℝ}
    {v₀ : Fin n → EuclideanSpace ℝ (Fin 2)} {sMax : ℝ}
    (hp : IsProbDist p) (hv₀ : ∀ i, ‖v₀ i‖ < sMax)
    {xS x : EuclideanSpace ℝ (Fin 2)} (hseg : segment ℝ xS x ⊆ Ω) :
    minMeanReachabilityTimeIndep Ω p (fun i _ ↦ v₀ i) sMax xS x =
      indepMeanReachabilityTime p (fun i _ ↦ v₀ i) sMax
        (UnitSpeedPath.straight xS x hseg) := by
  refine le_antisymm
    (minMeanReachabilityTimeIndep_le_straight hp (fun i _ _ ↦ hv₀ i) hseg) ?_
  rw [minMeanReachabilityTimeIndep_def]
  refine le_csInf
    ⟨_, UnitSpeedPath.straight xS x hseg,
      ⟨UnitSpeedPath.straight_start xS x hseg,
        UnitSpeedPath.straight_endpoint xS x hseg⟩, rfl⟩ ?_
  rintro t ⟨γ, ⟨hγ₀, hγ₁⟩, rfl⟩
  exact indepMeanReachabilityTime_constant_straight_le hp (fun _ ↦ rfl) hv₀ hseg γ hγ₀ hγ₁

end DeterministicAndConstantOptimality

end MeanReachabilityTime

/-! ### 3. Non-vacuity and symmetric constant-current ensemble witnesses -/

section Witness

/-- Non-vacuity witness on the open convex ball `Ω = Metric.ball 0 10 ⊂ ℝ²` with `sMax = 2`,
`r = 1`, `K = 1 / 4`, two non-zero spatially and time-varying currents `vc 0, vc 1` (and their
time-independent slices `vc₀ 0, vc₀ 1`) weighted by `(1 / 2, 1 / 2)`, verifying `IsOpen Ω`,
`Convex ℝ Ω`, `IsProbDist`, `IsEnsembleRegularOn`, piecewise-`C^1` concatenation with a
nonempty break set, `exists_transport_of_indepTravelTime`, and sharp bounds on both
`minMeanReachabilityTimeIndep` and `minMeanReachabilityTime`. -/
theorem witness_reachability_on_open_convex_domain :
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 10
    let sMax : ℝ := 2
    let r : ℝ := 1
    let K : ℝ := 1 / 4
    let p : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let vc : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      ![fun _ t ↦ WithLp.toLp 2 ![1 / 2, (1 / 4) * Real.sin t],
        fun x _ ↦ WithLp.toLp 2 ![-1 / 2, (1 / 4) * Real.cos (x 0)]]
    let vc₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun i x ↦ vc i x 0
    let xS : EuclideanSpace ℝ (Fin 2) := 0
    let xE : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    IsOpen Ω ∧ Convex ℝ Ω ∧ IsProbDist p ∧ IsEnsembleRegularOn Ω sMax r K vc ∧
      (∀ i x t, i = 0 → vc i x t ≠ 0) ∧
      (∃ γ : UnitSpeedPath Ω, γ.curve 0 = xS ∧ γ.curve γ.len = xE ∧ γ.breaks.Nonempty) ∧
      (∃ y θ, ∃ hseg : segment ℝ xS xE ⊆ Ω,
        IsControlDirectionTrajOn (fun x _ ↦ vc₀ 0 x) sMax xS
          (indepTravelTime (vc₀ 0) sMax (UnitSpeedPath.straight xS xE hseg)) y θ ∧
        y (indepTravelTime (vc₀ 0) sMax (UnitSpeedPath.straight xS xE hseg)) = xE) ∧
      (2 / 3 ≤ minMeanReachabilityTimeIndep Ω p vc₀ sMax xS xE ∧
        minMeanReachabilityTimeIndep Ω p vc₀ sMax xS xE ≤ 2) ∧
      (2 / 3 ≤ minMeanReachabilityTime Ω p vc sMax xS xE ∧
        minMeanReachabilityTime Ω p vc sMax xS xE ≤ 2) := by
  intro Ω sMax r K p vc vc₀ xS xE
  let z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hmem : ∀ a b : ℝ, a ^ 2 + b ^ 2 < 100 → WithLp.toLp 2 ![a, b] ∈ Ω := fun a b h ↦ by
    rw [Metric.mem_ball, dist_zero_right,
      ← sq_lt_sq₀ (norm_nonneg _) (by norm_num), euclid2_norm_sq_eq]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using lt_of_lt_of_le h (by norm_num)
  have hxS : xS ∈ Ω := Metric.mem_ball_self (by norm_num)
  have hz : z ∈ Ω := hmem 1 1 (by norm_num)
  have hxE : xE ∈ Ω := hmem 2 0 (by norm_num)
  have hconv : Convex ℝ Ω := convex_ball 0 10
  have hp : IsProbDist p := isProbDist_iff.mpr
    ⟨fun i ↦ by fin_cases i <;> norm_num [p], by simp [p, Fin.sum_univ_two]; norm_num⟩
  have hvc_norm : ∀ i, ∀ x ∈ Ω, ∀ t : ℝ, ‖vc i x t‖ ≤ r := fun i x _ t ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ r), euclid2_norm_sq_eq]
    fin_cases i
    · change (1 / 2 : ℝ) ^ 2 + ((1 / 4) * Real.sin t) ^ 2 ≤ 1 ^ 2
      nlinarith [Real.sin_sq_le_one t]
    · change (-1 / 2 : ℝ) ^ 2 + ((1 / 4) * Real.cos (x 0)) ^ 2 ≤ 1 ^ 2
      nlinarith [Real.cos_sq_le_one (x 0)]
  have hvc_cont : ∀ i, ∀ t : ℝ, ContinuousOn (fun x ↦ vc i x t) Ω := fun i t ↦ by
    fin_cases i
    · exact continuousOn_const
    · exact (continuous_const.add ((continuous_const.mul (Real.continuous_cos.comp
        (PiLp.continuous_apply 2 _ 0))).smul continuous_const) : Continuous fun x :
        EuclideanSpace ℝ (Fin 2) ↦ (-1 / 2 : ℝ) • WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ) +
          ((1 / 4) * Real.cos (x 0)) •
            WithLp.toLp 2 (![0, 1] : Fin 2 → ℝ)).continuousOn.congr
        fun x _ ↦ by ext k; fin_cases k <;> simp [vc]
  have hvc_lip : ∀ i, ∀ x ∈ Ω, ∀ t₁ t₂ : ℝ, ‖vc i x t₁ - vc i x t₂‖ ≤ K * |t₁ - t₂| :=
    fun i x _ t₁ t₂ ↦ by
      fin_cases i
      · have hnorm : ‖vc 0 x t₁ - vc 0 x t₂‖ =
            |(1 / 4 : ℝ) * (Real.sin t₁ - Real.sin t₂)| := by
          rw [← Real.norm_eq_abs, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), euclid2_norm_sq_eq]
          simp only [vc, Matrix.cons_val_zero, PiLp.sub_apply, Matrix.cons_val_one,
            Real.norm_eq_abs, sq_abs]
          ring
        change ‖vc 0 x t₁ - vc 0 x t₂‖ ≤ K * |t₁ - t₂|
        rw [hnorm, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le t₁ t₂) (by norm_num)
      · change ‖vc 1 x t₁ - vc 1 x t₂‖ ≤ K * |t₁ - t₂|
        rw [show vc 1 x t₁ - vc 1 x t₂ = 0 by simp [vc], norm_zero]
        exact mul_nonneg (by norm_num [K]) (abs_nonneg _)
  have hreg : IsEnsembleRegularOn Ω sMax r K vc := isEnsembleRegularOn_iff.mpr
    ⟨by norm_num [r, sMax], fun i ↦ isCurrentRegularOn_iff.mpr
      ⟨by norm_num [r, sMax], hvc_norm i, hvc_cont i, hvc_lip i⟩⟩
  have hnz : ∀ i x t, i = 0 → vc i x t ≠ 0 := fun i x t hi h0 ↦ by
    subst hi; have hv := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0; simp [vc] at hv
  let γ₁ := UnitSpeedPath.straight xS z (hconv.segment_subset hxS hz)
  let γ₂ := UnitSpeedPath.straight z xE (hconv.segment_subset hz hxE)
  let γ_pw := γ₁.concat γ₂
    (by rw [UnitSpeedPath.straight_endpoint, UnitSpeedPath.straight_start])
  have hseg : segment ℝ xS xE ⊆ Ω := hconv.segment_subset hxS hxE
  let γ_str := UnitSpeedPath.straight xS xE hseg
  have hxE_norm : ‖xE - xS‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), euclid2_norm_sq_eq]
    change ((2 : ℝ) - 0) ^ 2 + (0 - 0) ^ 2 = 2 ^ 2; norm_num
  have hvc₀_cont : ∀ i, ContinuousOn (vc₀ i) Ω := fun i ↦ hvc_cont i 0
  have hvc₀_bound : ∀ i, ∀ x ∈ Ω, ‖vc₀ i x‖ ≤ r := fun i x hx ↦ hvc_norm i x hx 0
  obtain ⟨y, θ, hctrl, _, hy_end, _⟩ := exists_transport_of_indepTravelTime
    (sMax := sMax) (r := r) γ_str (UnitSpeedPath.straight_breaks xS xE hseg)
    (by rw [UnitSpeedPath.straight_len, hxE_norm]; norm_num) (hvc₀_cont 0)
    (by norm_num [r, sMax]) (hvc₀_bound 0)
  have hreach : ∃ γ : UnitSpeedPath Ω, γ.curve 0 = xS ∧ γ.curve γ.len = xE :=
    ⟨γ_str, UnitSpeedPath.straight_start _ _ _, UnitSpeedPath.straight_endpoint _ _ _⟩
  refine ⟨Metric.isOpen_ball, hconv, hp, hreg, hnz,
    ⟨γ_pw, UnitSpeedPath.concat_start _ _ _ |>.trans (UnitSpeedPath.straight_start _ _ _),
      (UnitSpeedPath.concat_endpoint _ _ _).trans (UnitSpeedPath.straight_endpoint _ _ _),
      ⟨γ₁.len, by rw [UnitSpeedPath.concat_breaks]; exact Finset.mem_insert_self _ _⟩⟩,
    ⟨y, θ, hseg, by simpa [γ_str] using hctrl,
      hy_end.trans (UnitSpeedPath.straight_endpoint xS xE hseg)⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have h := norm_sub_div_le_minMeanReachabilityTimeIndep (sMax := sMax) (r := r)
      hp hvc₀_cont (by norm_num [r, sMax]) hvc₀_bound hreach
    rw [hxE_norm] at h; norm_num [sMax, r] at h; exact h
  · have h := minMeanReachabilityTimeIndep_le_two_div (sMax := sMax) (r := r)
      hp hvc₀_cont (by norm_num [r, sMax]) (by norm_num [r, sMax]) hvc₀_bound hseg
    rw [hxE_norm] at h; norm_num [sMax] at h; exact h
  · have h := norm_sub_div_le_minMeanReachabilityTime (sMax := sMax) (r := r) (K := K)
      hp hreg hreach
    rw [hxE_norm] at h; norm_num [sMax, r] at h; exact h
  · have h := minMeanReachabilityTime_le_two_div (sMax := sMax) (r := r) (K := K)
      hp hreg (by norm_num [r, sMax]) hseg
    rw [hxE_norm] at h; norm_num [sMax] at h; exact h

/-- Concrete five-member symmetric constant-current ensemble witness with uniform weights `1 / 5`,
unit propulsion speed `sMax = 1`, zero vector sum, subcriticality `‖v₀ i‖ < sMax`, and
straight-line optimality for every individual ensemble member, the ensemble mean travel time,
and both minimal mean reachability time functions on any convex domain `Ω`. -/
theorem example4a_symmetric_ensemble_witness :
    let v₀ : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![0, -1 / 5], WithLp.toLp 2 ![0, 1 / 5],
        WithLp.toLp 2 ![1 / 5, 0], WithLp.toLp 2 ![-1 / 5, 0], 0]
    let p : Fin 5 → ℝ := fun _ ↦ 1 / 5
    let sMax : ℝ := 1
    IsProbDist p ∧ ∑ i : Fin 5, v₀ i = 0 ∧ (∀ i : Fin 5, ‖v₀ i‖ < sMax) ∧
      ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (hconv : Convex ℝ Ω)
        {xS x : EuclideanSpace ℝ (Fin 2)} (hxS : xS ∈ Ω) (hx : x ∈ Ω),
        (∀ i : Fin 5, ∀ γ : UnitSpeedPath Ω,
          γ.curve 0 = xS → γ.curve γ.len = x →
          indepTravelTime (fun _ ↦ v₀ i) sMax
            (UnitSpeedPath.straight xS x (hconv.segment_subset hxS hx)) ≤
            indepTravelTime (fun _ ↦ v₀ i) sMax γ) ∧
        (∀ γ : UnitSpeedPath Ω, γ.curve 0 = xS → γ.curve γ.len = x →
          indepMeanReachabilityTime p (fun i _ ↦ v₀ i) sMax
            (UnitSpeedPath.straight xS x (hconv.segment_subset hxS hx)) ≤
            indepMeanReachabilityTime p (fun i _ ↦ v₀ i) sMax γ) ∧
        minMeanReachabilityTimeIndep Ω p (fun i _ ↦ v₀ i) sMax xS x =
          indepMeanReachabilityTime p (fun i _ ↦ v₀ i) sMax
            (UnitSpeedPath.straight xS x (hconv.segment_subset hxS hx)) ∧
        minMeanReachabilityTime Ω p (fun i _ _ ↦ v₀ i) sMax xS x =
          indepMeanReachabilityTime p (fun i _ ↦ v₀ i) sMax
            (UnitSpeedPath.straight xS x (hconv.segment_subset hxS hx)) := by
  intro v₀ p sMax
  have hp : IsProbDist p := isProbDist_iff.mpr
    ⟨fun _ ↦ by norm_num [p], by simp [p]⟩
  have hsum : ∑ i : Fin 5, v₀ i = 0 := by
    rw [Fin.sum_univ_five]
    ext k
    fin_cases k <;> simp [v₀] <;> norm_num
  have hv₀_le : ∀ i : Fin 5, ‖v₀ i‖ ≤ 1 / 5 := fun i ↦ by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), euclid2_norm_sq_eq]
    fin_cases i <;> simp [v₀] <;> norm_num
  have hv₀ : ∀ i : Fin 5, ‖v₀ i‖ < sMax :=
    fun i ↦ (hv₀_le i).trans_lt (by norm_num [sMax])
  refine ⟨hp, hsum, hv₀, fun Ω hconv {xS x} hxS hx ↦ ?_⟩
  have hseg : segment ℝ xS x ⊆ Ω := hconv.segment_subset hxS hx
  refine ⟨fun i γ hγ₀ hγ₁ ↦ indepTravelTime_constant_straight_le (hv₀ i) hseg γ hγ₀ hγ₁,
    fun γ hγ₀ hγ₁ ↦
      indepMeanReachabilityTime_constant_straight_le hp (fun _ ↦ rfl) hv₀ hseg γ hγ₀ hγ₁,
    minMeanReachabilityTimeIndep_constant_eq_straight hp hv₀ hseg, ?_⟩
  rw [minMeanReachabilityTime_eq_indep (fun _ ↦ continuousOn_const)
      (by norm_num [sMax] : (1 / 5 : ℝ) < sMax) (fun i _ _ ↦ hv₀_le i),
    minMeanReachabilityTimeIndep_constant_eq_straight hp hv₀ hseg]

end Witness

end Papers.arxiv_2607_03407
