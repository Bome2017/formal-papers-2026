module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Noorizadegan, Sifan Wang, Leevan Ling,
   "Making Gaussian Kolmogorov-Arnold Networks Reliable and Accurate", arXiv:2604.21174 (v3),
   https://arxiv.org/abs/2604.21174, DOI: https://doi.org/10.1016/j.neucom.2026.134771. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Papers.arxiv_2604_21174.Defs
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Finance.BlackScholes.Basic
public import TauCeti.Probability.Finance.BlackScholes.Limits
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Matérn Scale Derivation and Physics-Informed PDE Benchmarks

This module formalizes three analytical components of Noorizadegan, Wang, and Ling
(`arXiv:2604.21174v3`):

* **Overlap-based lower scales for Gaussian and Matérn bases (Section 4.11 & Appendix D)**:
  the Gaussian overlap condition (`gaussianProfile_eq_exp_neg_one_iff`), the closed-form Matérn
  polynomials and feature map (`maternPoly`, `maternFeature`, `matern5Profile`), the auxiliary
  profile `matern5Aux`, existence and uniqueness of the positive Matérn-5 overlap root
  `matern5OverlapRoot` (`eq:app_matern5_root_equation`) with rigorous enclosure
  `2.90462 < matern5OverlapRoot < 2.90464`, and the resulting Matérn-5 lower scale
  `matern5LowerScale h = √10 / matern5OverlapRoot * h` with rigorous coefficient bounds
  `1.08865 < √10 / matern5OverlapRoot < 1.08875` (`eq:matern5_lower_main`,
  `eq:app_matern5_lower`, `eq:app_matern5_lower_final`).
* **Helmholtz benchmark exact solution (Section 4.9)**: the manufactured solution
  `helmholtzExact` and forcing term `helmholtzForcing`, verifying the homogeneous Dirichlet
  boundary condition (`helmholtzExact_boundary_zero`) and the two-dimensional Helmholtz PDE
  (`helmholtzExact_pde`, `eq:helmholtz_pde`–`eq:helmholtz_forcing`).
* **Black–Scholes digital call option exact solution (Section 4.10)**: the exact pricing formula
  `digitalCallExact` in terms of `TauCeti.BlackScholes.dMinus` and the standard normal CDF,
  verifying the `d₂` formula (`digitalCallExact_d2_eq`), the Black–Scholes PDE
  (`digitalCallExact_pde`), the zero-spot boundary limit (`tendsto_digitalCallExact_spot_zero`),
  and the discontinuous terminal payoff limits (`tendsto_digitalCallExact_terminal_gt`,
  `tendsto_digitalCallExact_terminal_lt`, `eq:bs_pde`–`eq:bs_d2`).

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21174

open Filter Topology

/-! ### Part A: Overlap-Based Lower Scales for Gaussian and Matérn Bases -/

/-- Radial Gaussian basis profile `ϕ(d; ε) = exp(-d^2 / ε^2)` as a function of distance `d` from
a center and scale `ε`. -/
def gaussianProfile (d ε : ℝ) : ℝ :=
  Real.exp (-(d ^ 2 / ε ^ 2))

theorem gaussianProfile_def :
    gaussianProfile = fun d ε ↦ Real.exp (-(d ^ 2 / ε ^ 2)) := by rfl

@[simp]
theorem gaussianProfile_apply (d ε : ℝ) :
    gaussianProfile d ε = Real.exp (-(d ^ 2 / ε ^ 2)) := by rfl

/-- Adjacent-center overlap criterion for the Gaussian basis (`eq:app_overlap_rule`): for positive
spacing `h > 0` and scale `ε > 0`, `exp(-h^2 / ε^2) = exp(-1)` holds if and only if `ε = h`.
For uniform centers on `[0, 1]` with `h = 1 / (G - 1)`, this gives `ε_min = 1 / (G - 1)`. -/
theorem gaussianProfile_eq_exp_neg_one_iff {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    gaussianProfile h ε = Real.exp (-1) ↔ ε = h := by
  rw [gaussianProfile_apply, Real.exp_eq_exp, neg_inj,
    div_eq_one_iff_eq (ne_of_gt (sq_pos_of_pos hε))]
  constructor
  · intro hsq
    exact ((sq_eq_sq₀ (le_of_lt hh) (le_of_lt hε)).mp hsq).symm
  · rintro rfl
    rfl

/-- Closed-form Matérn polynomials `P_1(r) = 1`, `P_3(r) = 1 + r`, `P_5(r) = 1 + r + r^2 / 3`
(`eq:matern_polynomial_cases`). -/
def maternPoly (ν : ℕ) (r : ℝ) : ℝ :=
  match ν with
  | 1 => 1
  | 3 => 1 + r
  | 5 => 1 + r + r ^ 2 / 3
  | _ => 1

theorem maternPoly_def :
    maternPoly = fun ν r ↦
      match ν with
      | 1 => 1
      | 3 => 1 + r
      | 5 => 1 + r + r ^ 2 / 3
      | _ => 1 := by rfl

@[simp]
theorem maternPoly_one (r : ℝ) : maternPoly 1 r = 1 := by rfl

@[simp]
theorem maternPoly_three (r : ℝ) : maternPoly 3 r = 1 + r := by rfl

@[simp]
theorem maternPoly_five (r : ℝ) : maternPoly 5 r = 1 + r + r ^ 2 / 3 := by rfl

/-- The Matérn feature map `φ_{M,ν} : ℝ → ℝ^G` (`eq:matern_scaled_distance`,
`eq:matern_feature_map`): `φ_{M,ν}(t)_g = P_ν(r_g(t)) * exp(-r_g(t))` where
`r_g(t) = √(2ν) * |t - c_g| / ε`. -/
def maternFeature {G : ℕ} (ν : ℕ) (c : Fin G → ℝ) (ε t : ℝ) : Fin G → ℝ :=
  fun g ↦
    let r := Real.sqrt (2 * (ν : ℝ)) * |t - c g| / ε
    maternPoly ν r * Real.exp (-r)

theorem maternFeature_def {G : ℕ} (ν : ℕ) (c : Fin G → ℝ) (ε t : ℝ) :
    maternFeature ν c ε t = fun g ↦
      let r := Real.sqrt (2 * (ν : ℝ)) * |t - c g| / ε
      maternPoly ν r * Real.exp (-r) := by rfl

@[simp]
theorem maternFeature_apply {G : ℕ} (ν : ℕ) (c : Fin G → ℝ) (ε t : ℝ) (g : Fin G) :
    maternFeature ν c ε t g =
      maternPoly ν (Real.sqrt (2 * (ν : ℝ)) * |t - c g| / ε) *
        Real.exp (-(Real.sqrt (2 * (ν : ℝ)) * |t - c g| / ε)) := by rfl

/-- Auxiliary dimensionless Matérn-5 profile `s ↦ (1 + s + s^2 / 3) * exp(-s)`. -/
def matern5Aux (s : ℝ) : ℝ :=
  (1 + s + s ^ 2 / 3) * Real.exp (-s)

theorem matern5Aux_def :
    matern5Aux = fun s ↦ (1 + s + s ^ 2 / 3) * Real.exp (-s) := by rfl

@[simp]
theorem matern5Aux_apply (s : ℝ) :
    matern5Aux s = (1 + s + s ^ 2 / 3) * Real.exp (-s) := by rfl

/-- Radial Matérn-5 basis profile (`eq:matern5_basis_profile_main`, `eq:app_matern5_profile`):
`ϕ_{M5}(d; ε) = (1 + r + r^2 / 3) * exp(-r)` with `r = √10 * d / ε`. -/
def matern5Profile (d ε : ℝ) : ℝ :=
  matern5Aux (Real.sqrt 10 * d / ε)

theorem matern5Profile_def :
    matern5Profile = fun d ε ↦ matern5Aux (Real.sqrt 10 * d / ε) := by rfl

theorem matern5Profile_eq_aux (d ε : ℝ) :
    matern5Profile d ε = matern5Aux (Real.sqrt 10 * d / ε) := by rfl

@[simp]
theorem matern5Profile_apply (d ε : ℝ) :
    matern5Profile d ε =
      (1 + Real.sqrt 10 * d / ε + (Real.sqrt 10 * d / ε) ^ 2 / 3) *
        Real.exp (-(Real.sqrt 10 * d / ε)) := by rfl

/-- Each coordinate of the Matérn-5 feature map equals `matern5Profile |t - c g| ε`. -/
theorem maternFeature_five_eq_matern5Profile {G : ℕ} (c : Fin G → ℝ) (ε t : ℝ) (g : Fin G) :
    maternFeature 5 c ε t g = matern5Profile |t - c g| ε := by
  rw [maternFeature_apply, matern5Profile_apply, maternPoly_five]
  have h10 : (2 : ℝ) * (5 : ℕ) = 10 := by norm_num
  rw [h10]

/-- Derivative of the auxiliary Matérn-5 profile:
`d/ds [(1 + s + s^2 / 3) * exp(-s)] = -(s * (1 + s) / 3) * exp(-s)`. -/
theorem hasDerivAt_matern5Aux (s : ℝ) :
    HasDerivAt matern5Aux (-(s * (1 + s) / 3) * Real.exp (-s)) s := by
  have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x + x ^ 2 / 3) (1 + 2 * s / 3) s := by
    have h1 : HasDerivAt (fun x : ℝ ↦ (1 : ℝ) + x) (0 + 1) s :=
      (hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_id s)
    have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 3) (2 * s ^ (2 - 1) / 3) s :=
      (hasDerivAt_pow 2 s).div_const 3
    convert h1.add h2 using 1
    ring
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-s) * (-1)) s :=
    (hasDerivAt_id s).neg.exp
  have hprod : HasDerivAt matern5Aux
      ((1 + 2 * s / 3) * Real.exp (-s) + (1 + s + s ^ 2 / 3) * (Real.exp (-s) * (-1))) s :=
    hpoly.mul hexp
  convert hprod using 1
  ring

/-- The auxiliary Matérn-5 profile `matern5Aux` is strictly antitone on `[0, ∞)`. -/
theorem strictAntiOn_matern5Aux : StrictAntiOn matern5Aux (Set.Ici (0 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · exact (fun s _ ↦ (hasDerivAt_matern5Aux s).continuousAt.continuousWithinAt)
  · intro s hs
    simp only [interior_Ici, Set.mem_Ioi] at hs
    rw [(hasDerivAt_matern5Aux s).deriv]
    have hs1 : 0 < 1 + s := by linarith
    have hexp : 0 < Real.exp (-s) := Real.exp_pos (-s)
    have hpos : 0 < s * (1 + s) / 3 * Real.exp (-s) := by positivity
    linarith

private lemma matern5Aux_gt_exp_neg_one_iff (s : ℝ) :
    Real.exp (-1) < matern5Aux s ↔ Real.exp (s - 1) < 1 + s + s ^ 2 / 3 := by
  rw [matern5Aux_apply]
  have hpos : 0 < Real.exp s := Real.exp_pos s
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hpos
    rw [← Real.exp_add, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h1
    have h2 : (-1 : ℝ) + s = s - 1 := by ring
    rwa [h2] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (Real.exp_pos (-s))
    rw [← Real.exp_add] at h1
    have h2 : s - 1 + -s = -1 := by ring
    rwa [h2] at h1

private lemma matern5Aux_lt_exp_neg_one_iff (s : ℝ) :
    matern5Aux s < Real.exp (-1) ↔ 1 + s + s ^ 2 / 3 < Real.exp (s - 1) := by
  rw [matern5Aux_apply]
  have hpos : 0 < Real.exp s := Real.exp_pos s
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hpos
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at h1
    have h2 : (-1 : ℝ) + s = s - 1 := by ring
    rwa [h2] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (Real.exp_pos (-s))
    rw [← Real.exp_add] at h1
    have h2 : s - 1 + -s = -1 := by ring
    rwa [h2] at h1

private lemma exp_sub_one_lt_at_lower :
    Real.exp ((2.90462 : ℝ) - 1) < 1 + (2.90462 : ℝ) + (2.90462 : ℝ) ^ 2 / 3 := by
  set x : ℝ := (2.90462 - 1) / 2
  have hx_abs : |x| ≤ 1 := by
    rw [abs_le]
    constructor <;> norm_num [x]
  have hbound := Real.exp_bound hx_abs (n := 10) (by norm_num)
  have hle : Real.exp x ≤
      (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) +
        |x| ^ 10 * ((10 : ℝ) + 1) / ((Nat.factorial 10 : ℝ) * 10) := by
    have hab := (abs_sub_le_iff.mp hbound).1
    linarith
  have hx_pos : 0 ≤ Real.exp x := le_of_lt (Real.exp_pos x)
  have hsum_upper :
      (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) +
        |x| ^ 10 * ((10 : ℝ) + 1) / ((Nat.factorial 10 : ℝ) * 10) < 2.59169 := by
    have hx_eq : |x| = x := abs_of_nonneg (by norm_num [x])
    rw [hx_eq]
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have hexp_lt : Real.exp x < 2.59169 := lt_of_le_of_lt hle hsum_upper
  have hsq : Real.exp ((2.90462 : ℝ) - 1) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq]
  have hmul : Real.exp x * Real.exp x < 2.59169 * 2.59169 :=
    mul_lt_mul'' hexp_lt hexp_lt hx_pos hx_pos
  linarith [hmul]

private lemma exp_sub_one_gt_at_upper :
    1 + (2.90464 : ℝ) + (2.90464 : ℝ) ^ 2 / 3 < Real.exp ((2.90464 : ℝ) - 1) := by
  set x : ℝ := (2.90464 - 1) / 2
  have hx_nonneg : 0 ≤ x := by norm_num [x]
  have hsum_le : ∑ m ∈ Finset.range 11, x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx_nonneg 11
  have hsum_gt : (2.591714 : ℝ) < ∑ m ∈ Finset.range 11, x ^ m / (m.factorial : ℝ) := by
    norm_num [x, Finset.sum_range_succ, Nat.factorial]
  have hexp_gt : (2.591714 : ℝ) < Real.exp x := lt_of_lt_of_le hsum_gt hsum_le
  have hsq : Real.exp ((2.90464 : ℝ) - 1) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsq]
  have hmul : (2.591714 : ℝ) * 2.591714 < Real.exp x * Real.exp x :=
    mul_lt_mul'' hexp_gt hexp_gt (by norm_num) (by norm_num)
  linarith [hmul]

private lemma matern5Aux_gt_exp_neg_one_at_lower :
    Real.exp (-1) < matern5Aux 2.90462 :=
  (matern5Aux_gt_exp_neg_one_iff 2.90462).2 exp_sub_one_lt_at_lower

private lemma matern5Aux_lt_exp_neg_one_at_upper :
    matern5Aux 2.90464 < Real.exp (-1) :=
  (matern5Aux_lt_exp_neg_one_iff 2.90464).2 exp_sub_one_gt_at_upper

/-- Existence and uniqueness of the positive solution to the Matérn-5 overlap equation
`(1 + s + s^2 / 3) * exp(-s) = exp(-1)` (`eq:app_matern5_root_equation`). -/
theorem existsUnique_matern5OverlapRoot :
    ∃! s : ℝ, 0 < s ∧ matern5Aux s = Real.exp (-1) := by
  have hcont : ContinuousOn matern5Aux (Set.Icc (2.90462 : ℝ) 2.90464) :=
    fun s _ ↦ (hasDerivAt_matern5Aux s).continuousAt.continuousWithinAt
  have hmem : Real.exp (-1) ∈ Set.Icc (matern5Aux 2.90464) (matern5Aux 2.90462) :=
    ⟨le_of_lt matern5Aux_lt_exp_neg_one_at_upper, le_of_lt matern5Aux_gt_exp_neg_one_at_lower⟩
  obtain ⟨s, hsIcc, hs_eq⟩ := intermediate_value_Icc' (by norm_num) hcont hmem
  have hs_nonneg : (0 : ℝ) ≤ s := by linarith [hsIcc.1]
  refine ⟨s, ⟨by linarith [hsIcc.1], hs_eq⟩, fun t ⟨ht_pos, ht_eq⟩ ↦ ?_⟩
  rcases lt_trichotomy t s with hlt | rfl | hgt
  · have hstrict := strictAntiOn_matern5Aux (le_of_lt ht_pos) hs_nonneg hlt
    linarith
  · rfl
  · have hstrict := strictAntiOn_matern5Aux hs_nonneg (le_of_lt ht_pos) hgt
    linarith

/-- The unique positive solution `s > 0` to `(1 + s + s^2 / 3) * exp(-s) = exp(-1)`
(`eq:app_matern5_root_equation`, `eq:app_matern5_root_value`). -/
def matern5OverlapRoot : ℝ :=
  Classical.choose existsUnique_matern5OverlapRoot.exists

theorem matern5OverlapRoot_pos : 0 < matern5OverlapRoot :=
  (Classical.choose_spec existsUnique_matern5OverlapRoot.exists).1

theorem matern5OverlapRoot_spec : matern5Aux matern5OverlapRoot = Real.exp (-1) :=
  (Classical.choose_spec existsUnique_matern5OverlapRoot.exists).2

/-- Rigorous enclosure `2.90462 < s < 2.90464` for the Matérn-5 overlap root `s ≈ 2.90463`
(`eq:app_matern5_root_value`). -/
theorem matern5OverlapRoot_bounds :
    (2.90462 : ℝ) < matern5OverlapRoot ∧ matern5OverlapRoot < 2.90464 := by
  constructor
  · by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hanti := strictAntiOn_matern5Aux (le_of_lt matern5OverlapRoot_pos) (by norm_num) hlt
      rw [matern5OverlapRoot_spec] at hanti
      linarith [matern5Aux_gt_exp_neg_one_at_lower]
    · have hlo := matern5Aux_gt_exp_neg_one_at_lower
      rw [← heq, matern5OverlapRoot_spec] at hlo
      exact lt_irrefl _ hlo
  · by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · have hanti := strictAntiOn_matern5Aux (by norm_num) (le_of_lt matern5OverlapRoot_pos) hlt
      rw [matern5OverlapRoot_spec] at hanti
      linarith [matern5Aux_lt_exp_neg_one_at_upper]
    · have hhi := matern5Aux_lt_exp_neg_one_at_upper
      rw [heq, matern5OverlapRoot_spec] at hhi
      exact lt_irrefl _ hhi

/-- Matérn-5 lower scale `ε_low^{M5}(h) = (√10 / s) * h` determined by the adjacent-center
overlap condition `ϕ_{M5}(h; ε) = exp(-1)` (`eq:app_matern5_lower`). -/
def matern5LowerScale (h : ℝ) : ℝ :=
  Real.sqrt 10 / matern5OverlapRoot * h

theorem matern5LowerScale_def :
    matern5LowerScale = fun h ↦ Real.sqrt 10 / matern5OverlapRoot * h := by rfl

@[simp]
theorem matern5LowerScale_apply (h : ℝ) :
    matern5LowerScale h = Real.sqrt 10 / matern5OverlapRoot * h := by rfl

/-- For every positive spacing `h > 0`, `matern5LowerScale h` is the unique positive scale `ε`
solving the Matérn-5 adjacent-center overlap equation `ϕ_{M5}(h; ε) = exp(-1)`
(`eq:app_overlap_rule`, `eq:app_matern5_lower`). -/
theorem existsUnique_matern5LowerScale {h : ℝ} (hh : 0 < h) :
    ∃! ε : ℝ, 0 < ε ∧ matern5Profile h ε = Real.exp (-1) := by
  have hs : 0 < matern5OverlapRoot := matern5OverlapRoot_pos
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  refine ⟨matern5LowerScale h, ⟨?_, ?_⟩, ?_⟩
  · rw [matern5LowerScale_apply]
    positivity
  · rw [matern5Profile_eq_aux, matern5LowerScale_apply]
    have harg :
        Real.sqrt 10 * h / (Real.sqrt 10 / matern5OverlapRoot * h) = matern5OverlapRoot := by
      field_simp [ne_of_gt hsq10, ne_of_gt hs, ne_of_gt hh]
    rw [harg, matern5OverlapRoot_spec]
  · intro ε ⟨hε_pos, hε_eq⟩
    rw [matern5Profile_eq_aux] at hε_eq
    have hr_pos : 0 < Real.sqrt 10 * h / ε := by positivity
    have hr_eq : Real.sqrt 10 * h / ε = matern5OverlapRoot :=
      existsUnique_matern5OverlapRoot.unique ⟨hr_pos, hε_eq⟩ ⟨hs, matern5OverlapRoot_spec⟩
    rw [matern5LowerScale_apply]
    have hmul : Real.sqrt 10 * h = matern5OverlapRoot * ε :=
      (div_eq_iff (ne_of_gt hε_pos)).mp hr_eq
    field_simp [ne_of_gt hs]
    linarith

/-- Explicit characterization of the Matérn-5 overlap condition (`eq:app_overlap_rule`,
`eq:app_matern5_lower`): for `h > 0` and `ε > 0`, `ϕ_{M5}(h; ε) = exp(-1)` if and only if
`ε = matern5LowerScale h = (√10 / s) * h`. -/
theorem matern5Profile_eq_exp_neg_one_iff {h ε : ℝ} (hh : 0 < h) (hε : 0 < ε) :
    matern5Profile h ε = Real.exp (-1) ↔ ε = matern5LowerScale h := by
  have hs : 0 < matern5OverlapRoot := matern5OverlapRoot_pos
  have hsq10 : 0 < Real.sqrt 10 := Real.sqrt_pos.2 (by norm_num)
  have hsol : 0 < matern5LowerScale h ∧ matern5Profile h (matern5LowerScale h) = Real.exp (-1) := by
    refine ⟨?_, ?_⟩
    · rw [matern5LowerScale_apply]
      positivity
    · rw [matern5Profile_eq_aux, matern5LowerScale_apply]
      have harg :
          Real.sqrt 10 * h / (Real.sqrt 10 / matern5OverlapRoot * h) = matern5OverlapRoot := by
        field_simp [ne_of_gt hsq10, ne_of_gt hs, ne_of_gt hh]
      rw [harg, matern5OverlapRoot_spec]
  constructor
  · intro hEq
    exact (existsUnique_matern5LowerScale hh).unique ⟨hε, hEq⟩ hsol
  · rintro rfl
    exact hsol.2

/-- Rigorous enclosure `1.08865 < √10 / s < 1.08875` for the Matérn-5 lower-scale constant
`√10 / s ≈ 1.0887` (`eq:matern5_lower_main`, `eq:app_matern5_lower`). -/
theorem matern5LowerScale_coeff_bounds :
    (1.08865 : ℝ) < Real.sqrt 10 / matern5OverlapRoot ∧
      Real.sqrt 10 / matern5OverlapRoot < 1.08875 := by
  obtain ⟨hlo, hhi⟩ := matern5OverlapRoot_bounds
  have hs : 0 < matern5OverlapRoot := matern5OverlapRoot_pos
  constructor
  · rw [lt_div_iff₀ hs]
    have h1 : (1.08865 : ℝ) * matern5OverlapRoot < 1.08865 * 2.90464 := by linarith
    have h2 : (1.08865 : ℝ) * 2.90464 < Real.sqrt 10 := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    exact lt_trans h1 h2
  · rw [div_lt_iff₀ hs]
    have h1 : Real.sqrt 10 < (1.08875 : ℝ) * 2.90462 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2 : (1.08875 : ℝ) * 2.90462 < (1.08875 : ℝ) * matern5OverlapRoot := by linarith
    exact lt_trans h1 h2

/-- Rigorous enclosure of the Matérn-5 lower scale for a uniform grid of `G ≥ 2` centers on
`[0, 1]` with spacing `h = 1 / (G - 1)` (`eq:matern5_lower_main`, `eq:app_matern5_lower_final`):
`1.08865 / (G - 1) < ε_low^{M5}(1 / (G - 1)) < 1.08875 / (G - 1)`. -/
theorem matern5LowerScale_uniform_bounds {G : ℕ} (hG : 2 ≤ G) :
    (1.08865 : ℝ) / ((G : ℝ) - 1) < matern5LowerScale (1 / ((G : ℝ) - 1)) ∧
      matern5LowerScale (1 / ((G : ℝ) - 1)) < 1.08875 / ((G : ℝ) - 1) := by
  have hden : (0 : ℝ) < (G : ℝ) - 1 := by
    have hG' : (2 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    linarith
  obtain ⟨hlo, hhi⟩ := matern5LowerScale_coeff_bounds
  rw [matern5LowerScale_apply]
  constructor
  · have hmul := mul_lt_mul_of_pos_right hlo (inv_pos.mpr hden)
    simpa [div_eq_mul_inv] using hmul
  · have hmul := mul_lt_mul_of_pos_right hhi (inv_pos.mpr hden)
    simpa [div_eq_mul_inv] using hmul

/-! ### Part B: Helmholtz Benchmark Exact Solution (Section 4.9) -/

/-- Exact manufactured solution `u(x, y) = sin(a₁ π x) sin(a₂ π y)` for the two-dimensional
Helmholtz benchmark (`eq:helmholtz_exact_solution`). -/
def helmholtzExact (a₁ a₂ : ℤ) (x y : ℝ) : ℝ :=
  Real.sin ((a₁ : ℝ) * Real.pi * x) * Real.sin ((a₂ : ℝ) * Real.pi * y)

theorem helmholtzExact_def :
    helmholtzExact = fun (a₁ a₂ : ℤ) (x y : ℝ) ↦
      Real.sin ((a₁ : ℝ) * Real.pi * x) * Real.sin ((a₂ : ℝ) * Real.pi * y) := by rfl

@[simp]
theorem helmholtzExact_apply (a₁ a₂ : ℤ) (x y : ℝ) :
    helmholtzExact a₁ a₂ x y =
      Real.sin ((a₁ : ℝ) * Real.pi * x) * Real.sin ((a₂ : ℝ) * Real.pi * y) := by rfl

/-- Forcing term `f(x, y) = ((a₁² + a₂²) π² - λ) sin(a₁ π x) sin(a₂ π y)` for the two-dimensional
Helmholtz benchmark (`eq:helmholtz_forcing`). -/
def helmholtzForcing (a₁ a₂ : ℤ) (lam x y : ℝ) : ℝ :=
  (((a₁ : ℝ) ^ 2 + (a₂ : ℝ) ^ 2) * Real.pi ^ 2 - lam) *
    Real.sin ((a₁ : ℝ) * Real.pi * x) * Real.sin ((a₂ : ℝ) * Real.pi * y)

theorem helmholtzForcing_def :
    helmholtzForcing = fun (a₁ a₂ : ℤ) (lam x y : ℝ) ↦
      (((a₁ : ℝ) ^ 2 + (a₂ : ℝ) ^ 2) * Real.pi ^ 2 - lam) *
        Real.sin ((a₁ : ℝ) * Real.pi * x) * Real.sin ((a₂ : ℝ) * Real.pi * y) := by rfl

@[simp]
theorem helmholtzForcing_apply (a₁ a₂ : ℤ) (lam x y : ℝ) :
    helmholtzForcing a₁ a₂ lam x y =
      (((a₁ : ℝ) ^ 2 + (a₂ : ℝ) ^ 2) * Real.pi ^ 2 - lam) *
        Real.sin ((a₁ : ℝ) * Real.pi * x) * Real.sin ((a₂ : ℝ) * Real.pi * y) := by rfl

/-- The manufactured Helmholtz solution satisfies the homogeneous Dirichlet boundary condition
`u = 0` on `∂([0, 1]²)` (`eq:helmholtz_bc`). -/
theorem helmholtzExact_boundary_zero (a₁ a₂ : ℤ) {x y : ℝ}
    (hb : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) :
    helmholtzExact a₁ a₂ x y = 0 := by
  rw [helmholtzExact_apply]
  rcases hb with rfl | rfl | rfl | rfl
  · simp
  · simp [Real.sin_int_mul_pi]
  · simp
  · simp [Real.sin_int_mul_pi]

private lemma deriv_deriv_sin_mul_const (c A t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ Real.sin (c * s) * A)) t = -(c ^ 2) * Real.sin (c * t) * A := by
  have h1 : deriv (fun s : ℝ ↦ Real.sin (c * s) * A) =
      fun s : ℝ ↦ (c * A) * Real.cos (c * s) := by
    funext s
    have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c s := by
      simpa using (hasDerivAt_id s).const_mul c
    have h := (hlin.sin).mul_const A
    rw [h.deriv]
    ring
  rw [h1]
  have hlin : HasDerivAt (fun u : ℝ ↦ c * u) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have h2 := (hlin.cos).const_mul (c * A)
  rw [h2.deriv]
  ring

private lemma deriv_deriv_const_mul_sin (A c t : ℝ) :
    deriv (deriv (fun s : ℝ ↦ A * Real.sin (c * s))) t = -(c ^ 2) * A * Real.sin (c * t) := by
  have hfun : (fun s : ℝ ↦ A * Real.sin (c * s)) = fun s : ℝ ↦ Real.sin (c * s) * A := by
    funext s
    ring
  rw [hfun, deriv_deriv_sin_mul_const]
  ring

/-- The manufactured solution `helmholtzExact` satisfies the two-dimensional Helmholtz PDE
`-Δu - λu = f` (`eq:helmholtz_pde`–`eq:helmholtz_forcing`). -/
theorem helmholtzExact_pde (a₁ a₂ : ℤ) (lam x y : ℝ) :
    -(deriv (deriv (fun x' ↦ helmholtzExact a₁ a₂ x' y)) x +
      deriv (deriv (fun y' ↦ helmholtzExact a₁ a₂ x y')) y) -
        lam * helmholtzExact a₁ a₂ x y =
      helmholtzForcing a₁ a₂ lam x y := by
  have hx : deriv (deriv (fun x' ↦ helmholtzExact a₁ a₂ x' y)) x =
      -((a₁ : ℝ) * Real.pi) ^ 2 *
        Real.sin ((a₁ : ℝ) * Real.pi * x) * Real.sin ((a₂ : ℝ) * Real.pi * y) := by
    simpa [helmholtzExact_apply] using
      deriv_deriv_sin_mul_const ((a₁ : ℝ) * Real.pi) (Real.sin ((a₂ : ℝ) * Real.pi * y)) x
  have hy : deriv (deriv (fun y' ↦ helmholtzExact a₁ a₂ x y')) y =
      -((a₂ : ℝ) * Real.pi) ^ 2 *
        Real.sin ((a₁ : ℝ) * Real.pi * x) * Real.sin ((a₂ : ℝ) * Real.pi * y) := by
    simpa [helmholtzExact_apply] using
      deriv_deriv_const_mul_sin (Real.sin ((a₁ : ℝ) * Real.pi * x)) ((a₂ : ℝ) * Real.pi) y
  rw [hx, hy, helmholtzExact_apply, helmholtzForcing_apply]
  ring

/-! ### Part C: Black–Scholes Digital Call Option Exact Solution (Section 4.10) -/

/-- Exact solution `u_exact(S, t) = exp(-r (T - t)) Φ(d₂)` for the Black–Scholes digital
cash-or-nothing call option (`eq:bs_exact_solution`). -/
def digitalCallExact (r σ K T S t : ℝ) : ℝ :=
  Real.exp (-r * (T - t)) *
    ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
      (TauCeti.BlackScholes.dMinus S r σ K (T - t))

theorem digitalCallExact_def :
    digitalCallExact = fun r σ K T S t ↦
      Real.exp (-r * (T - t)) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (TauCeti.BlackScholes.dMinus S r σ K (T - t)) := by rfl

@[simp]
theorem digitalCallExact_apply (r σ K T S t : ℝ) :
    digitalCallExact r σ K T S t =
      Real.exp (-r * (T - t)) *
        ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
          (TauCeti.BlackScholes.dMinus S r σ K (T - t)) := by rfl

/-- Identification of the standardized argument `d₂` (`eq:bs_d2`) with
`TauCeti.BlackScholes.dMinus S r σ K (T - t)`. -/
theorem digitalCallExact_d2_eq (r σ K T S t : ℝ) :
    TauCeti.BlackScholes.dMinus S r σ K (T - t) =
      (Real.log (S / K) + (r - (1 / 2) * σ ^ 2) * (T - t)) /
        (σ * Real.sqrt (T - t)) := by
  rw [TauCeti.BlackScholes.dMinus_eq]
  ring

private lemma hasDerivAt_const_sub_id (T t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ T - u) (-1) t := by
  have h : HasDerivAt (fun u : ℝ ↦ T + -u) (-1) t := (hasDerivAt_id t).neg.const_add T
  simpa [sub_eq_add_neg] using h

private lemma hasDerivAt_dMinus_spot {S r σ K τ : ℝ} (hS : 0 < S) (hK : 0 < K)
    (hσ : σ ≠ 0) (hτ : 0 < τ) :
    HasDerivAt (fun x ↦ TauCeti.BlackScholes.dMinus x r σ K τ)
      (1 / (S * (σ * Real.sqrt τ))) S := by
  have hfun : (fun x ↦ TauCeti.BlackScholes.dMinus x r σ K τ) =
      fun x ↦ (Real.log (x / K) + (r - σ ^ 2 / 2) * τ) / (σ * Real.sqrt τ) := by
    funext x
    exact TauCeti.BlackScholes.dMinus_eq x r σ K τ
  rw [hfun]
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / K) (1 / K) S := (hasDerivAt_id S).div_const K
  have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / K)) ((1 / K) / (S / K)) S :=
    hdiv.log (ne_of_gt (div_pos hS hK))
  have hnum : HasDerivAt (fun x : ℝ ↦ Real.log (x / K) + (r - σ ^ 2 / 2) * τ)
      ((1 / K) / (S / K)) S := by
    simpa using hlog.add_const ((r - σ ^ 2 / 2) * τ)
  have hq := hnum.div_const (σ * Real.sqrt τ)
  convert hq using 1
  have hK' : K ≠ 0 := ne_of_gt hK
  have hS' : S ≠ 0 := ne_of_gt hS
  have hsq : Real.sqrt τ ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hτ)
  field_simp [hK', hS', hσ, hsq]

private lemma hasDerivAt_dMinus_time {S r σ K T t : ℝ} (hσ : σ ≠ 0) (ht : t < T) :
    HasDerivAt (fun u ↦ TauCeti.BlackScholes.dMinus S r σ K (T - u))
      (TauCeti.BlackScholes.dMinus S r σ K (T - t) / (2 * (T - t)) -
        (r - σ ^ 2 / 2) / (σ * Real.sqrt (T - t))) t := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hsq_pos : 0 < Real.sqrt (T - t) := Real.sqrt_pos.2 hτ
  have hsq_ne : Real.sqrt (T - t) ≠ 0 := ne_of_gt hsq_pos
  have hτ_ne : T - t ≠ 0 := ne_of_gt hτ
  have hfun : (fun u ↦ TauCeti.BlackScholes.dMinus S r σ K (T - u)) =
      fun u ↦ (Real.log (S / K) + (r - σ ^ 2 / 2) * (T - u)) / (σ * Real.sqrt (T - u)) := by
    funext u
    exact TauCeti.BlackScholes.dMinus_eq S r σ K (T - u)
  rw [hfun]
  have hsub : HasDerivAt (fun u : ℝ ↦ T - u) (-1) t := hasDerivAt_const_sub_id T t
  have hnum : HasDerivAt (fun u : ℝ ↦ Real.log (S / K) + (r - σ ^ 2 / 2) * (T - u))
      ((r - σ ^ 2 / 2) * (-1)) t :=
    (hsub.const_mul (r - σ ^ 2 / 2)).const_add (Real.log (S / K))
  have hsqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (T - u)) (-1 / (2 * Real.sqrt (T - t))) t :=
    hsub.sqrt hτ_ne
  have hden : HasDerivAt (fun u : ℝ ↦ σ * Real.sqrt (T - u))
      (σ * (-1 / (2 * Real.sqrt (T - t)))) t :=
    hsqrt.const_mul σ
  have hq := hnum.div hden (mul_ne_zero hσ hsq_ne)
  convert hq using 1
  rw [TauCeti.BlackScholes.dMinus_eq]
  have hsq2 : Real.sqrt (T - t) ^ 2 = T - t := Real.sq_sqrt (le_of_lt hτ)
  field_simp [hσ, hsq_ne, hτ_ne]
  rw [hsq2]
  ring

private lemma hasDerivAt_digitalCallExact_spot {r σ K T S t : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσ : σ ≠ 0) (ht : t < T) :
    HasDerivAt (fun x ↦ digitalCallExact r σ K T x t)
      (Real.exp (-r * (T - t)) *
        ProbabilityTheory.gaussianPDFReal 0 1 (TauCeti.BlackScholes.dMinus S r σ K (T - t)) /
          (S * (σ * Real.sqrt (T - t)))) S := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hcdf : HasDerivAt (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1))
      (ProbabilityTheory.gaussianPDFReal 0 1 (TauCeti.BlackScholes.dMinus S r σ K (T - t)))
      (TauCeti.BlackScholes.dMinus S r σ K (T - t)) :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _
  have hd : HasDerivAt (fun x ↦ TauCeti.BlackScholes.dMinus x r σ K (T - t))
      (1 / (S * (σ * Real.sqrt (T - t)))) S :=
    hasDerivAt_dMinus_spot hS hK hσ hτ
  have hcomp : HasDerivAt (fun x ↦ digitalCallExact r σ K T x t)
      (Real.exp (-r * (T - t)) *
        (ProbabilityTheory.gaussianPDFReal 0 1 (TauCeti.BlackScholes.dMinus S r σ K (T - t)) *
          (1 / (S * (σ * Real.sqrt (T - t)))))) S :=
    (hcdf.comp S hd).const_mul (Real.exp (-r * (T - t)))
  convert hcomp using 1
  ring

private lemma hasDerivAt_deriv_digitalCallExact_spot {r σ K T S t : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσ : σ ≠ 0) (ht : t < T) :
    HasDerivAt (deriv (fun x ↦ digitalCallExact r σ K T x t))
      (-(Real.exp (-r * (T - t)) *
          ProbabilityTheory.gaussianPDFReal 0 1 (TauCeti.BlackScholes.dMinus S r σ K (T - t)) /
            (S ^ 2 * (σ * Real.sqrt (T - t))) *
          (1 + TauCeti.BlackScholes.dMinus S r σ K (T - t) / (σ * Real.sqrt (T - t))))) S := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hS_ne : S ≠ 0 := ne_of_gt hS
  have hsq_ne : Real.sqrt (T - t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hτ)
  have hev : deriv (fun x ↦ digitalCallExact r σ K T x t) =ᶠ[𝓝 S]
      fun x ↦ (Real.exp (-r * (T - t)) / (σ * Real.sqrt (T - t))) *
        (ProbabilityTheory.gaussianPDFReal 0 1 (TauCeti.BlackScholes.dMinus x r σ K (T - t)) /
          x) := by
    filter_upwards [Ioi_mem_nhds hS] with x hx
    rw [(hasDerivAt_digitalCallExact_spot hx hK hσ ht).deriv]
    ring
  have hpdf : HasDerivAt (ProbabilityTheory.gaussianPDFReal 0 1)
      (-(TauCeti.BlackScholes.dMinus S r σ K (T - t)) *
        ProbabilityTheory.gaussianPDFReal 0 1 (TauCeti.BlackScholes.dMinus S r σ K (T - t)))
      (TauCeti.BlackScholes.dMinus S r σ K (T - t)) := by
    simpa using TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1
      (TauCeti.BlackScholes.dMinus S r σ K (T - t))
  have hd : HasDerivAt (fun x ↦ TauCeti.BlackScholes.dMinus x r σ K (T - t))
      (1 / (S * (σ * Real.sqrt (T - t)))) S :=
    hasDerivAt_dMinus_spot hS hK hσ hτ
  have hnum := hpdf.comp S hd
  have hq := (hnum.div (hasDerivAt_id S) hS_ne).const_mul
    (Real.exp (-r * (T - t)) / (σ * Real.sqrt (T - t)))
  refine (hq.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Function.comp_apply, id_eq]
  field_simp [hS_ne, hσ, hsq_ne]
  ring

private lemma hasDerivAt_digitalCallExact_time {r σ K T S t : ℝ}
    (hσ : σ ≠ 0) (ht : t < T) :
    HasDerivAt (fun u ↦ digitalCallExact r σ K T S u)
      (r * digitalCallExact r σ K T S t +
        Real.exp (-r * (T - t)) *
          ProbabilityTheory.gaussianPDFReal 0 1 (TauCeti.BlackScholes.dMinus S r σ K (T - t)) *
          (TauCeti.BlackScholes.dMinus S r σ K (T - t) / (2 * (T - t)) -
            (r - σ ^ 2 / 2) / (σ * Real.sqrt (T - t)))) t := by
  have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-r * (T - u)))
      (r * Real.exp (-r * (T - t))) t := by
    have hlin : HasDerivAt (fun u : ℝ ↦ -r * (T - u)) r t := by
      convert (hasDerivAt_const_sub_id T t).const_mul (-r) using 1
      ring
    simpa [mul_comm] using hlin.exp
  have hcdf : HasDerivAt (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1))
      (ProbabilityTheory.gaussianPDFReal 0 1 (TauCeti.BlackScholes.dMinus S r σ K (T - t)))
      (TauCeti.BlackScholes.dMinus S r σ K (T - t)) :=
    TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero _
  have hcomp := hcdf.comp t (hasDerivAt_dMinus_time hσ ht)
  have hprod : HasDerivAt (fun u ↦ digitalCallExact r σ K T S u)
      (r * Real.exp (-r * (T - t)) *
          ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
            (TauCeti.BlackScholes.dMinus S r σ K (T - t)) +
        Real.exp (-r * (T - t)) *
          (ProbabilityTheory.gaussianPDFReal 0 1 (TauCeti.BlackScholes.dMinus S r σ K (T - t)) *
            (TauCeti.BlackScholes.dMinus S r σ K (T - t) / (2 * (T - t)) -
              (r - σ ^ 2 / 2) / (σ * Real.sqrt (T - t))))) t :=
    hexp.mul hcomp
  convert hprod using 1
  rw [digitalCallExact_apply]
  ring

/-- The digital call option formula `u_exact(S, t) = exp(-r (T - t)) Φ(d₂)` satisfies the
Black–Scholes PDE `u_t + (1/2) σ² S² u_{SS} + r S u_S - r u = 0` (`eq:bs_pde`,
`eq:bs_exact_solution`, `eq:bs_d2`). -/
theorem digitalCallExact_pde {r σ K T S t : ℝ}
    (hS : 0 < S) (hK : 0 < K) (hσ : σ ≠ 0) (ht : t < T) :
    deriv (fun u ↦ digitalCallExact r σ K T S u) t +
      (1 / 2) * σ ^ 2 * S ^ 2 * deriv (deriv (fun x ↦ digitalCallExact r σ K T x t)) S +
      r * S * deriv (fun x ↦ digitalCallExact r σ K T x t) S -
      r * digitalCallExact r σ K T S t = 0 := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hS_ne : S ≠ 0 := ne_of_gt hS
  have hτ_ne : T - t ≠ 0 := ne_of_gt hτ
  have hsq_ne : Real.sqrt (T - t) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hτ)
  have hsq2 : Real.sqrt (T - t) ^ 2 = T - t := Real.sq_sqrt (le_of_lt hτ)
  rw [(hasDerivAt_digitalCallExact_time hσ ht).deriv,
    (hasDerivAt_deriv_digitalCallExact_spot hS hK hσ ht).deriv,
    (hasDerivAt_digitalCallExact_spot hS hK hσ ht).deriv]
  field_simp [hS_ne, hσ, hsq_ne, hτ_ne]
  ring_nf
  rw [hsq2]
  ring

/-- Boundary limit at zero asset price (`eq:bs_boundary_conditions`): for `K > 0`, `σ > 0`,
and `t < T`, `u_exact(S, t) → 0` as `S → 0⁺`. -/
theorem tendsto_digitalCallExact_spot_zero {r σ K T t : ℝ}
    (hK : 0 < K) (hσ : 0 < σ) (ht : t < T) :
    Tendsto (fun S ↦ digitalCallExact r σ K T S t) (𝓝[>] 0) (𝓝 0) := by
  have hτ : 0 < T - t := sub_pos.2 ht
  have hden_pos : 0 < σ * Real.sqrt (T - t) := mul_pos hσ (Real.sqrt_pos.2 hτ)
  have hdiv : Tendsto (fun S : ℝ ↦ S / K) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun S : ℝ ↦ S / K) 0 :=
        (continuousAt_id (x := (0 : ℝ))).div_const K
      simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont.tendsto
    · filter_upwards [self_mem_nhdsWithin] with S hS
      exact div_pos hS hK
  have hlog : Tendsto (fun S : ℝ ↦ Real.log (S / K)) (𝓝[>] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hdiv
  have hadd : Tendsto (fun S : ℝ ↦ Real.log (S / K) + (r - σ ^ 2 / 2) * (T - t))
      (𝓝[>] 0) atBot :=
    hlog.atBot_add tendsto_const_nhds
  have hd : Tendsto (fun S : ℝ ↦ TauCeti.BlackScholes.dMinus S r σ K (T - t))
      (𝓝[>] 0) atBot := by
    have hfun : (fun S : ℝ ↦ TauCeti.BlackScholes.dMinus S r σ K (T - t)) =
        fun S ↦ (Real.log (S / K) + (r - σ ^ 2 / 2) * (T - t)) / (σ * Real.sqrt (T - t)) := by
      funext S
      exact TauCeti.BlackScholes.dMinus_eq S r σ K (T - t)
    rw [hfun]
    exact Tendsto.atBot_div_const hden_pos hadd
  have hcdf : Tendsto (fun S : ℝ ↦
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (TauCeti.BlackScholes.dMinus S r σ K (T - t))) (𝓝[>] 0) (𝓝 0) :=
    (ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).comp hd
  have hmul := hcdf.const_mul (Real.exp (-r * (T - t)))
  simpa [digitalCallExact_apply] using hmul

private lemma tendsto_sub_nhdsLT_to_nhdsGT (T : ℝ) :
    Tendsto (fun t : ℝ ↦ T - t) (𝓝[<] T) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have hcont : ContinuousAt (fun t : ℝ ↦ T - t) T := continuousAt_const.sub continuousAt_id
    simpa using tendsto_nhdsWithin_of_tendsto_nhds hcont
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact sub_pos.2 ht

private lemma tendsto_exp_discount_nhdsLT (r T : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-r * (T - t))) (𝓝[<] T) (𝓝 1) := by
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (-r * (T - t))) := by fun_prop
  simpa using tendsto_nhdsWithin_of_tendsto_nhds (hcont.continuousAt (x := T)).tendsto

/-- Terminal payoff limit in the in-the-money region `S > K` (`eq:bs_terminal_condition`):
for `0 < K < S` and `σ > 0`, `u_exact(S, t) → 1` as `t → T⁻`. -/
theorem tendsto_digitalCallExact_terminal_gt {r σ K T S : ℝ}
    (hK : 0 < K) (hKS : K < S) (hσ : 0 < σ) :
    Tendsto (fun t ↦ digitalCallExact r σ K T S t) (𝓝[<] T) (𝓝 1) := by
  have hsub := tendsto_sub_nhdsLT_to_nhdsGT T
  have hd : Tendsto (fun t ↦ TauCeti.BlackScholes.dMinus S r σ K (T - t)) (𝓝[<] T) atTop :=
    (TauCeti.BlackScholes.tendsto_dMinus_maturity_atTop hσ hK hKS).comp hsub
  have hcdf : Tendsto (fun t ↦
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (TauCeti.BlackScholes.dMinus S r σ K (T - t))) (𝓝[<] T) (𝓝 1) :=
    (ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.gaussianReal 0 1)).comp hd
  simpa [digitalCallExact_apply] using (tendsto_exp_discount_nhdsLT r T).mul hcdf

/-- Terminal payoff limit in the out-of-the-money region `0 < S < K` (`eq:bs_terminal_condition`):
for `0 < S < K` and `σ > 0`, `u_exact(S, t) → 0` as `t → T⁻`. -/
theorem tendsto_digitalCallExact_terminal_lt {r σ K T S : ℝ}
    (hS : 0 < S) (hSK : S < K) (hσ : 0 < σ) :
    Tendsto (fun t ↦ digitalCallExact r σ K T S t) (𝓝[<] T) (𝓝 0) := by
  have hsub := tendsto_sub_nhdsLT_to_nhdsGT T
  have hd : Tendsto (fun t ↦ TauCeti.BlackScholes.dMinus S r σ K (T - t)) (𝓝[<] T) atBot :=
    (TauCeti.BlackScholes.tendsto_dMinus_maturity_atBot hσ hS hSK).comp hsub
  have hcdf : Tendsto (fun t ↦
      ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)
        (TauCeti.BlackScholes.dMinus S r σ K (T - t))) (𝓝[<] T) (𝓝 0) :=
    (ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)).comp hd
  simpa [digitalCallExact_apply] using (tendsto_exp_discount_nhdsLT r T).mul hcdf

end Papers.arxiv_2604_21174

end
