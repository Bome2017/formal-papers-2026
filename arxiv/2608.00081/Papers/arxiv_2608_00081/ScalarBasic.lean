module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexey Yashunsky, Dmitrii Tabalin, "Value
   distributions for read-once polynomials on finite fields", arXiv:2608.00081v1
   (arXiv:2608.00081), https://arxiv.org/abs/2608.00081. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Scalar Profiles, Cap Point, and Volume Rate Functions (`arXiv:2608.00081v1`)

This module develops the one-dimensional scalar functions and inequalities underlying the
invariant body in Alexey Yashunsky and Dmitrii Tabalin, *Value distributions for read-once
polynomials on finite fields* (`arXiv:2608.00081v1`), under standard Lean axioms, and is
re-exported by `Papers.«arxiv-2608.00081».Defs`.

## Main Declarations

* Scalar lower-bound profile `psi`, real-exponent extension `psiReal`, derivative `psiDeriv`,
  and gap `delta`, together with concavity, tangent bounds, convexity, monotonicity, and
  Lipschitz estimates.
* Sharp complementary atom `sharpComp`, sharp boundary profile `sharpProfile`, increasing-branch
  endpoint `branchEnd`, cap function `capFunc`, and cap root `capRoot`, including the cap-branch
  bound `capRoot_le_branchEnd` and monotonicity `monotoneOn_psi_capRoot` for `4 ≤ k`.
* Scalar quantities for quantitative nonvacuity and exact relative volume: `uniformSlack`,
  `fractionRadius`, `positivePart`, `volumeSliceTerm`, `exactVolumeIntegrand`,
  `exactVolumeIntegral`, `IsVolumeSaddle`, `volumeLogRate`, and `volumeRootRate`.

## Source Correspondence

* `eq:psi-def` (`all_q_standalone.tex:141-143`): `psi`, `psiReal`.
* `eq:psi-derivatives`, `eq:psi-identities`, `eq:star-shaped`, `eq:tstar`, `eq:cap-root`,
  `eq:cap-increasing` (`all_q_standalone.tex:464-490`): `delta`, `psiDeriv`, `branchEnd`,
  `capFunc`, `capRoot`, `capRoot_le_branchEnd`, `monotoneOn_psi_capRoot`.
* `prop:B-interior` (`all_q_standalone.tex:515-531`): `uniformSlack`, `fractionRadius`.
* `eq:sharp-family`, `eq:sharp-H` (`all_q_standalone.tex:598-613`): `sharpProfile`, `sharpComp`.
* `prop:B-volume-exact` (`all_q_standalone.tex:2186-2204`): `positivePart`, `volumeSliceTerm`,
  `exactVolumeIntegrand`, `exactVolumeIntegral`, `IsVolumeSaddle`, `volumeLogRate`,
  `volumeRootRate`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2608_00081

open scoped BigOperators Interval

/-! ## Scalar profile, derivative, and gap -/

/-- The scalar lower-bound profile `(1 - t - (1 - t) ^ k) / (k - 1)` governing the invariant
body on a carrier of cardinality `k`. -/
noncomputable def psi (k : ℕ) (t : ℝ) : ℝ :=
  (1 - t - (1 - t) ^ k) / ((k : ℝ) - 1)

theorem psi_def : psi = fun (k : ℕ) (t : ℝ) ↦ (1 - t - (1 - t) ^ k) / ((k : ℝ) - 1) := by rfl

theorem psi_eq (k : ℕ) (t : ℝ) :
    psi k t = (1 - t - (1 - t) ^ k) / ((k : ℝ) - 1) := by rfl

@[simp, grind =]
theorem psi_zero (k : ℕ) : psi k 0 = 0 := by
  simp [psi]

@[simp]
theorem psi_one {k : ℕ} (hk : 1 ≤ k) : psi k 1 = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp [psi, zero_pow hk0]

theorem continuous_psi (k : ℕ) : Continuous (psi k) := by
  unfold psi
  fun_prop

theorem one_sub_sub_mul_psi {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    1 - t - ((k : ℝ) - 1) * psi k t = (1 - t) ^ k := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  rw [psi_eq, mul_div_cancel₀ _ hk1]
  ring

theorem psi_one_sub (k : ℕ) (u : ℝ) :
    psi k (1 - u) = (u - u ^ k) / ((k : ℝ) - 1) := by
  simp [psi]

/-- Real-exponent extension `(1 - t - (1 - t) ^ k) / (k - 1)` of `psi`. -/
noncomputable def psiReal (k t : ℝ) : ℝ :=
  (1 - t - Real.rpow (1 - t) k) / (k - 1)

theorem psiReal_def :
    psiReal = fun k t : ℝ ↦ (1 - t - Real.rpow (1 - t) k) / (k - 1) := by rfl

theorem psiReal_eq (k t : ℝ) :
    psiReal k t = (1 - t - Real.rpow (1 - t) k) / (k - 1) := by rfl

@[simp, grind =]
theorem psiReal_natCast (k : ℕ) (t : ℝ) : psiReal (k : ℝ) t = psi k t := by
  simp [psiReal, psi, Real.rpow_natCast]

/-- Explicit derivative `(k * (1 - t) ^ (k - 1) - 1) / (k - 1)` of `psi k`. -/
noncomputable def psiDeriv (k : ℕ) (t : ℝ) : ℝ :=
  ((k : ℝ) * (1 - t) ^ (k - 1) - 1) / ((k : ℝ) - 1)

theorem psiDeriv_def :
    psiDeriv = fun (k : ℕ) (t : ℝ) ↦ ((k : ℝ) * (1 - t) ^ (k - 1) - 1) / ((k : ℝ) - 1) := by
  rfl

theorem psiDeriv_eq (k : ℕ) (t : ℝ) :
    psiDeriv k t = ((k : ℝ) * (1 - t) ^ (k - 1) - 1) / ((k : ℝ) - 1) := by rfl

@[simp]
theorem psiDeriv_zero {k : ℕ} (hk : 2 ≤ k) : psiDeriv k 0 = 1 := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  simp [psiDeriv, div_self hk1]

theorem hasDerivAt_psi (k : ℕ) (t : ℝ) :
    HasDerivAt (psi k) (psiDeriv k t) t := by
  have hsub : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
  have hpow : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ k)
      ((k : ℝ) * (1 - t) ^ (k - 1) * (-1)) t := hsub.pow k
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - x - (1 - x) ^ k)
      ((k : ℝ) * (1 - t) ^ (k - 1) - 1) t := by
    convert hsub.fun_sub hpow using 1
    ring
  simpa [psi_def, psiDeriv_eq] using hnum.div_const ((k : ℝ) - 1)

@[simp]
theorem deriv_psi (k : ℕ) (t : ℝ) :
    deriv (psi k) t = psiDeriv k t :=
  (hasDerivAt_psi k t).deriv

theorem neg_inv_le_psiDeriv {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ≤ 1) :
    -1 / ((k : ℝ) - 1) ≤ psiDeriv k t := by
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hpow : 0 ≤ (k : ℝ) * (1 - t) ^ (k - 1) := by
    have : 0 ≤ 1 - t := sub_nonneg.mpr ht
    positivity
  rw [psiDeriv_eq, div_le_div_iff_of_pos_right hk1]
  linarith

theorem psiDeriv_le_one {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    psiDeriv k t ≤ 1 := by
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hpow : (1 - t) ^ (k - 1) ≤ 1 :=
    pow_le_one₀ (by linarith [ht.2]) (by linarith [ht.1])
  rw [psiDeriv_eq, div_le_one hk1]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem abs_psiDeriv_le_one {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    |psiDeriv k t| ≤ 1 := by
  refine abs_le.mpr ⟨?_, psiDeriv_le_one hk ht⟩
  have hk1 : 1 ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hlow := neg_inv_le_psiDeriv hk ht.2
  have hinv : -1 ≤ -1 / ((k : ℝ) - 1) := by
    rw [neg_div, neg_le_neg_iff, div_le_one (by linarith)]
    exact hk1
  linarith

theorem antitoneOn_psiDeriv {k : ℕ} (hk : 2 ≤ k) :
    AntitoneOn (psiDeriv k) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  rw [psiDeriv_eq, psiDeriv_eq, div_le_div_iff_of_pos_right hk1]
  have hpow : (1 - y) ^ (k - 1) ≤ (1 - x) ^ (k - 1) :=
    pow_le_pow_left₀ (by linarith [hy.2]) (by linarith) (k - 1)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

theorem concaveOn_psi {k : ℕ} (hk : 2 ≤ k) : ConcaveOn ℝ (Set.Icc 0 1) (psi k) := by
  refine AntitoneOn.concaveOn_of_deriv (convex_Icc 0 1) (continuous_psi k).continuousOn
    (fun x _ ↦ (hasDerivAt_psi k x).differentiableAt.differentiableWithinAt) ?_
  intro x hx y hy hxy
  rw [deriv_psi k, deriv_psi k]
  exact antitoneOn_psiDeriv hk (interior_subset hx) (interior_subset hy) hxy

theorem psi_le_add_psiDeriv {k : ℕ} (hk : 2 ≤ k) {s t : ℝ}
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    psi k s ≤ psi k t + psiDeriv k t * (s - t) := by
  rcases lt_trichotomy s t with hst | rfl | hts
  · have hsl := (concaveOn_psi hk).le_slope_of_hasDerivAt hs ht hst (hasDerivAt_psi k t)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hst)] at hsl
    linarith
  · simp
  · have hsl := (concaveOn_psi hk).slope_le_of_hasDerivAt ht hs hts (hasDerivAt_psi k t)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hts)] at hsl
    linarith

theorem psi_nonneg {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ psi k t := by
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hpow : (1 - t) ^ k ≤ (1 - t) ^ 1 :=
    pow_le_pow_of_le_one (by linarith [ht.2]) (by linarith [ht.1]) (by omega)
  rw [psi_eq]
  exact div_nonneg (by simpa using sub_nonneg.mpr hpow) hk1.le

theorem psi_le_self {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    psi k t ≤ t := by
  have h := psi_le_add_psiDeriv hk ht ⟨le_rfl, zero_le_one⟩
  simpa [psiDeriv_zero hk] using h

theorem mul_psiDeriv_le_psi {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t * psiDeriv k t ≤ psi k t := by
  have h := psi_le_add_psiDeriv hk ⟨le_rfl, zero_le_one⟩ ht
  linarith [psi_zero k]

/-- The scalar gap `t - psi k t`. -/
noncomputable def delta (k : ℕ) (t : ℝ) : ℝ :=
  t - psi k t

theorem delta_def : delta = fun (k : ℕ) (t : ℝ) ↦ t - psi k t := by rfl

theorem delta_eq (k : ℕ) (t : ℝ) : delta k t = t - psi k t := by rfl

@[simp, grind =]
theorem delta_zero (k : ℕ) : delta k 0 = 0 := by
  simp [delta]

@[simp]
theorem delta_one {k : ℕ} (hk : 1 ≤ k) : delta k 1 = 1 := by
  simp [delta, psi_one hk]

theorem hasDerivAt_delta (k : ℕ) (t : ℝ) :
    HasDerivAt (delta k) (1 - psiDeriv k t) t :=
  (hasDerivAt_id t).fun_sub (hasDerivAt_psi k t)

theorem delta_nonneg {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    0 ≤ delta k t :=
  sub_nonneg.mpr (psi_le_self hk ht)

theorem convexOn_delta {k : ℕ} (hk : 2 ≤ k) : ConvexOn ℝ (Set.Icc 0 1) (delta k) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hpsi := (concaveOn_psi hk).2 hx hy ha hb hab
  simp only [delta_eq, smul_eq_mul] at hpsi ⊢
  linarith

theorem monotoneOn_delta {k : ℕ} (hk : 2 ≤ k) : MonotoneOn (delta k) (Set.Icc 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
    (continuous_id.sub (continuous_psi k)).continuousOn
    (fun x _ ↦ (hasDerivAt_delta k x).hasDerivWithinAt) ?_
  intro x hx
  exact sub_nonneg.mpr (psiDeriv_le_one hk (interior_subset hx))

theorem delta_sub_le {k : ℕ} (hk : 2 ≤ k) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hyx : y ≤ x) :
    delta k x - delta k y ≤ ((k : ℝ) / ((k : ℝ) - 1)) * (x - y) := by
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have htan := psi_le_add_psiDeriv hk hy hx
  have hderiv : -psiDeriv k x ≤ 1 / ((k : ℝ) - 1) := by
    have hlow := neg_inv_le_psiDeriv hk hx.2
    rw [neg_div] at hlow
    linarith
  have hmul : (-psiDeriv k x) * (x - y) ≤ (1 / ((k : ℝ) - 1)) * (x - y) :=
    mul_le_mul_of_nonneg_right hderiv (sub_nonneg.mpr hyx)
  have hsum : 1 + 1 / ((k : ℝ) - 1) = (k : ℝ) / ((k : ℝ) - 1) := by
    field_simp [hk1.ne']
    ring
  calc
    delta k x - delta k y = (x - y) + (psi k y - psi k x) := by
      simp only [delta_eq]; ring
    _ ≤ (x - y) + (-psiDeriv k x) * (x - y) := by linarith
    _ ≤ (x - y) + (1 / ((k : ℝ) - 1)) * (x - y) := by linarith
    _ = (1 + 1 / ((k : ℝ) - 1)) * (x - y) := by ring
    _ = ((k : ℝ) / ((k : ℝ) - 1)) * (x - y) := by rw [hsum]

/-! ## Sharp complement, sharp boundary profile, branch endpoint, and cap root -/

/-- The complementary atom `1 - t - (k - 2) * psi k t` of the sharp boundary family. -/
noncomputable def sharpComp (k : ℕ) (t : ℝ) : ℝ :=
  1 - t - ((k : ℝ) - 2) * psi k t

theorem sharpComp_def :
    sharpComp = fun (k : ℕ) (t : ℝ) ↦ 1 - t - ((k : ℝ) - 2) * psi k t := by rfl

theorem sharpComp_eq (k : ℕ) (t : ℝ) :
    sharpComp k t = 1 - t - ((k : ℝ) - 2) * psi k t := by rfl

theorem sharpComp_eq_psi_add_pow {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    sharpComp k t = psi k t + (1 - t) ^ k := by
  have h := one_sub_sub_mul_psi hk t
  rw [sharpComp_eq]
  linarith

@[simp, grind =]
theorem sharpComp_zero (k : ℕ) : sharpComp k 0 = 1 := by
  simp [sharpComp]

@[simp]
theorem sharpComp_one {k : ℕ} (hk : 1 ≤ k) : sharpComp k 1 = 0 := by
  simp [sharpComp, psi_one hk]

theorem strictAntiOn_sharpComp {k : ℕ} (hk : 2 ≤ k) :
    StrictAntiOn (sharpComp k) (Set.Icc 0 1) := by
  have hderiv : ∀ x, HasDerivAt (sharpComp k) (-1 - ((k : ℝ) - 2) * psiDeriv k x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    exact h1.fun_sub ((hasDerivAt_psi k x).const_mul ((k : ℝ) - 2))
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc 0 1)
    (fun x _ ↦ (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hderiv x).hasDerivWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  have hk2 : 0 ≤ (k : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hk1 : 0 < (k : ℝ) - 1 := by linarith
  have hlow := mul_le_mul_of_nonneg_left (neg_inv_le_psiDeriv hk hx'.2) hk2
  have hfrac : -(((k : ℝ) - 2) / ((k : ℝ) - 1)) > -1 := by
    have : ((k : ℝ) - 2) / ((k : ℝ) - 1) < 1 := (div_lt_one hk1).mpr (by linarith)
    linarith
  have hmul_eq : ((k : ℝ) - 2) * (-1 / ((k : ℝ) - 1)) =
      -(((k : ℝ) - 2) / ((k : ℝ) - 1)) := by ring
  linarith

theorem antitoneOn_sharpComp {k : ℕ} (hk : 2 ≤ k) :
    AntitoneOn (sharpComp k) (Set.Icc 0 1) :=
  (strictAntiOn_sharpComp hk).antitoneOn

/-- The one-parameter sharp boundary profile on `Fin k`. -/
noncomputable def sharpProfile (k : ℕ) (u : ℝ) : Fin k → ℝ :=
  fun i ↦
    if i.1 = 0 then 1 - u
    else if i.1 = 1 then (u + ((k : ℝ) - 2) * u ^ k) / ((k : ℝ) - 1)
    else (u - u ^ k) / ((k : ℝ) - 1)

theorem sharpProfile_def :
    sharpProfile = fun (k : ℕ) (u : ℝ) (i : Fin k) ↦
      if i.1 = 0 then 1 - u
      else if i.1 = 1 then (u + ((k : ℝ) - 2) * u ^ k) / ((k : ℝ) - 1)
      else (u - u ^ k) / ((k : ℝ) - 1) := by rfl

@[simp]
theorem sharpProfile_mk_zero {k : ℕ} (hk : 0 < k) (u : ℝ) :
    sharpProfile k u ⟨0, hk⟩ = 1 - u := by
  simp [sharpProfile]

@[simp]
theorem sharpProfile_mk_one {k : ℕ} (hk : 1 < k) (u : ℝ) :
    sharpProfile k u ⟨1, hk⟩ = (u + ((k : ℝ) - 2) * u ^ k) / ((k : ℝ) - 1) := by
  simp [sharpProfile]

@[simp]
theorem sharpProfile_of_two_le {k : ℕ} (u : ℝ) {i : Fin k} (hi : 2 ≤ i.1) :
    sharpProfile k u i = (u - u ^ k) / ((k : ℝ) - 1) := by
  have h0 : i.1 ≠ 0 := by omega
  have h1 : i.1 ≠ 1 := by omega
  simp [sharpProfile, h0, h1]

theorem sharpProfile_mk_one_eq_sharpComp {k : ℕ} (hk : 2 ≤ k) (u : ℝ) :
    sharpProfile k u ⟨1, by omega⟩ = sharpComp k (1 - u) := by
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  rw [sharpProfile_mk_one, sharpComp_eq_psi_add_pow hk (1 - u), psi_one_sub]
  have : 1 - (1 - u) = u := by ring
  rw [this]
  field_simp [hk1]
  ring

theorem sharpProfile_eq_psi_of_two_le {k : ℕ} (u : ℝ) {i : Fin k} (hi : 2 ≤ i.1) :
    sharpProfile k u i = psi k (1 - u) := by
  rw [sharpProfile_of_two_le u hi, psi_one_sub]

/-- Endpoint `1 - k ^ (-(1 / (k - 1)))` of the increasing branch of `psi k`. -/
noncomputable def branchEnd (k : ℕ) : ℝ :=
  1 - Real.rpow (k : ℝ) (-(1 / ((k : ℝ) - 1)))

theorem branchEnd_def :
    branchEnd = fun k : ℕ ↦ 1 - Real.rpow (k : ℝ) (-(1 / ((k : ℝ) - 1))) := by rfl

theorem branchEnd_eq (k : ℕ) :
    branchEnd k = 1 - Real.rpow (k : ℝ) (-(1 / ((k : ℝ) - 1))) := by rfl

theorem one_sub_branchEnd_pow {k : ℕ} (hk : 2 ≤ k) :
    (1 - branchEnd k) ^ (k - 1) = (k : ℝ)⁻¹ := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1 : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [branchEnd_eq, sub_sub_cancel, Real.rpow_eq_pow,
    ← Real.rpow_natCast ((k : ℝ) ^ (-(1 / ((k : ℝ) - 1)))) (k - 1),
    ← Real.rpow_mul hk_pos.le, hcast]
  have hexp : -(1 / ((k : ℝ) - 1)) * ((k : ℝ) - 1) = -1 := by
    field_simp [hk1]
  rw [hexp, Real.rpow_neg_one]

theorem branchEnd_mem_Ioo {k : ℕ} (hk : 2 ≤ k) : branchEnd k ∈ Set.Ioo (0 : ℝ) 1 := by
  have hk_gt : (1 : ℝ) < k := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hexp_neg : -(1 / ((k : ℝ) - 1)) < 0 :=
    neg_neg_of_pos (one_div_pos.mpr (by linarith))
  have hr_pos : 0 < Real.rpow (k : ℝ) (-(1 / ((k : ℝ) - 1))) :=
    Real.rpow_pos_of_pos (by linarith) _
  have hr_lt : Real.rpow (k : ℝ) (-(1 / ((k : ℝ) - 1))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hk_gt hexp_neg
  rw [branchEnd_eq]
  exact ⟨by linarith, by linarith⟩

theorem branchEnd_mem_Icc {k : ℕ} (hk : 2 ≤ k) : branchEnd k ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioo_subset_Icc_self (branchEnd_mem_Ioo hk)

@[simp]
theorem psiDeriv_branchEnd {k : ℕ} (hk : 2 ≤ k) : psiDeriv k (branchEnd k) = 0 := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  rw [psiDeriv_eq, one_sub_branchEnd_pow hk, mul_inv_cancel₀ hk0, sub_self, zero_div]

theorem psiDeriv_nonneg_of_le_branchEnd {k : ℕ} (hk : 2 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ branchEnd k) :
    0 ≤ psiDeriv k t := by
  have hb := branchEnd_mem_Icc hk
  have h := antitoneOn_psiDeriv hk ⟨ht0, ht.trans hb.2⟩ hb ht
  simpa [psiDeriv_branchEnd hk] using h

theorem monotoneOn_psi_branchEnd {k : ℕ} (hk : 2 ≤ k) :
    MonotoneOn (psi k) (Set.Icc 0 (branchEnd k)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (branchEnd k))
    (continuous_psi k).continuousOn
    (fun x _ ↦ (hasDerivAt_psi k x).hasDerivWithinAt) ?_
  intro x hx
  have hx' := interior_subset hx
  exact psiDeriv_nonneg_of_le_branchEnd hk hx'.1 hx'.2

theorem delta_sub_le_of_le_branchEnd {k : ℕ} (hk : 2 ≤ k) {x y : ℝ}
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ branchEnd k) :
    delta k x - delta k y ≤ x - y := by
  have hpsi := monotoneOn_psi_branchEnd hk ⟨hy0, hyx.trans hx⟩ ⟨hy0.trans hyx, hx⟩ hyx
  simp only [delta_eq]
  linarith

/-- Strictly increasing scalar function `2 * t + (k - 2) * psi k t` defining the cap point. -/
noncomputable def capFunc (k : ℕ) (t : ℝ) : ℝ :=
  2 * t + ((k : ℝ) - 2) * psi k t

theorem capFunc_def :
    capFunc = fun (k : ℕ) (t : ℝ) ↦ 2 * t + ((k : ℝ) - 2) * psi k t := by rfl

theorem capFunc_eq (k : ℕ) (t : ℝ) :
    capFunc k t = 2 * t + ((k : ℝ) - 2) * psi k t := by rfl

@[simp, grind =]
theorem capFunc_zero (k : ℕ) : capFunc k 0 = 0 := by
  simp [capFunc]

@[simp]
theorem capFunc_one {k : ℕ} (hk : 1 ≤ k) : capFunc k 1 = 2 := by
  simp [capFunc, psi_one hk]

theorem capFunc_add_sharpComp (k : ℕ) (t : ℝ) :
    capFunc k t + sharpComp k t = 1 + t := by
  simp only [capFunc_eq, sharpComp_eq]
  ring

theorem strictMonoOn_capFunc {k : ℕ} (hk : 2 ≤ k) :
    StrictMonoOn (capFunc k) (Set.Icc 0 1) := by
  intro x hx y hy hxy
  have hanti := strictAntiOn_sharpComp hk hx hy hxy
  have hx_sum := capFunc_add_sharpComp k x
  have hy_sum := capFunc_add_sharpComp k y
  linarith

private lemma exists_capRoot {k : ℕ} (hk : 2 ≤ k) :
    ∃ t ∈ Set.Icc (0 : ℝ) (1 / 2), capFunc k t = 1 := by
  have hcont : ContinuousOn (capFunc k) (Set.Icc 0 (1 / 2)) :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (continuous_psi k))).continuousOn
  have hhalf : 1 ≤ capFunc k (1 / 2) := by
    rw [capFunc_eq]
    have hk2 : 0 ≤ (k : ℝ) - 2 := by
      have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
      linarith
    have hpsi : 0 ≤ psi k (1 / 2) := psi_nonneg hk ⟨by norm_num, by norm_num⟩
    have hmul : 0 ≤ ((k : ℝ) - 2) * psi k (1 / 2) := mul_nonneg hk2 hpsi
    linarith
  have hmem : (1 : ℝ) ∈ Set.Icc (capFunc k 0) (capFunc k (1 / 2)) := by
    rw [capFunc_zero]
    exact ⟨zero_le_one, hhalf⟩
  exact intermediate_value_Icc (by norm_num) hcont hmem

/-- Unique root in `(0, 1)` of `capFunc k t = 1` for `2 ≤ k` (zero for `k < 2`). -/
noncomputable def capRoot (k : ℕ) : ℝ :=
  if hk : 2 ≤ k then Classical.choose (exists_capRoot hk) else 0

theorem capRoot_nonneg (k : ℕ) : 0 ≤ capRoot k := by
  unfold capRoot
  split_ifs with hk
  · exact (Classical.choose_spec (exists_capRoot hk)).1.1
  · exact le_rfl

theorem capRoot_le_half (k : ℕ) : capRoot k ≤ 1 / 2 := by
  unfold capRoot
  split_ifs with hk
  · exact (Classical.choose_spec (exists_capRoot hk)).1.2
  · norm_num

theorem capRoot_le_one (k : ℕ) : capRoot k ≤ 1 :=
  (capRoot_le_half k).trans (by norm_num)

theorem capRoot_mem_Icc (k : ℕ) : capRoot k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨capRoot_nonneg k, capRoot_le_one k⟩

@[simp, grind =]
theorem capFunc_capRoot {k : ℕ} (hk : 2 ≤ k) : capFunc k (capRoot k) = 1 := by
  unfold capRoot
  split_ifs
  exact (Classical.choose_spec (exists_capRoot hk)).2

theorem capRoot_mem_Ioo {k : ℕ} (hk : 2 ≤ k) : capRoot k ∈ Set.Ioo (0 : ℝ) 1 := by
  refine ⟨lt_of_le_of_ne (capRoot_nonneg k) ?_,
    lt_of_le_of_lt (capRoot_le_half k) (by norm_num)⟩
  intro h0
  have hval := capFunc_capRoot hk
  rw [← h0, capFunc_zero] at hval
  norm_num at hval

@[simp, grind =]
theorem sharpComp_capRoot {k : ℕ} (hk : 2 ≤ k) :
    sharpComp k (capRoot k) = capRoot k := by
  have hsum := capFunc_add_sharpComp k (capRoot k)
  rw [capFunc_capRoot hk] at hsum
  linarith

theorem le_capRoot_iff {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t ≤ capRoot k ↔ capFunc k t ≤ 1 := by
  rw [← (strictMonoOn_capFunc hk).le_iff_le ht (capRoot_mem_Icc k), capFunc_capRoot hk]

theorem capRoot_le_iff {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    capRoot k ≤ t ↔ 1 ≤ capFunc k t := by
  rw [← (strictMonoOn_capFunc hk).le_iff_le (capRoot_mem_Icc k) ht, capFunc_capRoot hk]

theorem lt_capRoot_iff {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    t < capRoot k ↔ capFunc k t < 1 := by
  rw [← (strictMonoOn_capFunc hk).lt_iff_lt ht (capRoot_mem_Icc k), capFunc_capRoot hk]

theorem capRoot_lt_iff {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    capRoot k < t ↔ 1 < capFunc k t := by
  rw [← (strictMonoOn_capFunc hk).lt_iff_lt (capRoot_mem_Icc k) ht, capFunc_capRoot hk]

private lemma add_two_pow_sub_one_le_pow {k : ℕ} (hk : 4 ≤ k) :
    ((k : ℝ) + 2) ^ (k - 1) ≤ (k : ℝ) ^ k := by
  by_cases hk7 : k ≤ 7
  · interval_cases k <;> norm_num
  · push Not at hk7
    have hk_pos : (0 : ℝ) < k := by positivity
    have hstep1 : 1 + 2 / (k : ℝ) ≤ Real.exp (2 / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (2 / (k : ℝ))]
    have hstep2 : (1 + 2 / (k : ℝ)) ^ (k - 1) ≤ Real.exp 2 := by
      calc
        (1 + 2 / (k : ℝ)) ^ (k - 1) ≤ (Real.exp (2 / (k : ℝ))) ^ (k - 1) :=
          pow_le_pow_left₀ (by positivity) hstep1 (k - 1)
        _ = Real.exp (((k - 1 : ℕ) : ℝ) * (2 / (k : ℝ))) := by
          rw [← Real.exp_nat_mul]
        _ ≤ Real.exp 2 := by
          apply Real.exp_le_exp.mpr
          have hsub : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
          have h2k : 0 ≤ 2 / (k : ℝ) := by positivity
          have hmul_le : ((k - 1 : ℕ) : ℝ) * (2 / (k : ℝ)) ≤ (k : ℝ) * (2 / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hsub h2k
          rwa [mul_div_cancel₀ 2 hk_pos.ne'] at hmul_le
    have hexp2 : Real.exp 2 < (k : ℝ) := by
      have he1 := Real.exp_one_lt_d9
      have he0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have hk8 : (8 : ℝ) ≤ k := by exact_mod_cast hk7
      nlinarith
    have hbase : (k : ℝ) + 2 = (k : ℝ) * (1 + 2 / (k : ℝ)) := by
      field_simp [hk_pos.ne']
    have hpow_k : (k : ℝ) ^ (k - 1) * (k : ℝ) = (k : ℝ) ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    calc
      ((k : ℝ) + 2) ^ (k - 1) = (k : ℝ) ^ (k - 1) * (1 + 2 / (k : ℝ)) ^ (k - 1) := by
        rw [hbase, mul_pow]
      _ ≤ (k : ℝ) ^ (k - 1) * (k : ℝ) :=
        mul_le_mul_of_nonneg_left (hstep2.trans hexp2.le) (by positivity)
      _ = (k : ℝ) ^ k := hpow_k

theorem capRoot_le_branchEnd {k : ℕ} (hk : 4 ≤ k) : capRoot k ≤ branchEnd k := by
  have hk2 : 2 ≤ k := by omega
  rw [capRoot_le_iff hk2 (branchEnd_mem_Icc hk2)]
  set r := 1 - branchEnd k
  have hr_pow : r ^ (k - 1) = (k : ℝ)⁻¹ := one_sub_branchEnd_pow hk2
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_ne : ((k : ℝ) - 1) ≠ 0 := by
    have : (4 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hr_pow_k : r ^ k = r / (k : ℝ) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ, hr_pow]
    ring
  have hpsi_b : psi k (branchEnd k) = r / (k : ℝ) := by
    have hb_eq : branchEnd k = 1 - r := by dsimp [r]; ring
    rw [hb_eq, psi_one_sub, hr_pow_k]
    field_simp [hk_pos.ne', hk1_ne]
  have hcap_b : capFunc k (branchEnd k) = 2 - ((k : ℝ) + 2) * r / (k : ℝ) := by
    have hb_eq : branchEnd k = 1 - r := by dsimp [r]; ring
    rw [capFunc_eq, hpsi_b, hb_eq]
    field_simp [hk_pos.ne']
    ring
  have hbound : ((k : ℝ) + 2) * r ≤ (k : ℝ) := by
    have hpow_le : (((k : ℝ) + 2) * r) ^ (k - 1) ≤ (k : ℝ) ^ (k - 1) := by
      rw [mul_pow, hr_pow, mul_inv_le_iff₀ hk_pos, ← pow_succ, Nat.sub_add_cancel (by omega)]
      exact add_two_pow_sub_one_le_pow hk
    exact le_of_pow_le_pow_left₀ (by omega) hk_pos.le hpow_le
  rw [hcap_b]
  have hdiv : ((k : ℝ) + 2) * r / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hbound
  linarith

theorem monotoneOn_psi_capRoot {k : ℕ} (hk : 4 ≤ k) :
    MonotoneOn (psi k) (Set.Icc 0 (capRoot k)) :=
  (monotoneOn_psi_branchEnd (by omega)).mono
    (Set.Icc_subset_Icc_right (capRoot_le_branchEnd hk))

theorem psiDeriv_nonneg_of_le_capRoot {k : ℕ} (hk : 4 ≤ k) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ capRoot k) :
    0 ≤ psiDeriv k t :=
  psiDeriv_nonneg_of_le_branchEnd (by omega) ht0 (ht.trans (capRoot_le_branchEnd hk))

theorem delta_sub_le_of_le_capRoot {k : ℕ} (hk : 4 ≤ k) {x y : ℝ}
    (hy0 : 0 ≤ y) (hyx : y ≤ x) (hx : x ≤ capRoot k) :
    delta k x - delta k y ≤ x - y :=
  delta_sub_le_of_le_branchEnd (by omega) hy0 hyx (hx.trans (capRoot_le_branchEnd hk))

/-! ## Scalar volume slack, integrand, and saddle rate functions -/

/-- Uniform slack `1 / k - psi k (1 / k)` of the uniform law inside the invariant body. -/
noncomputable def uniformSlack (k : ℕ) : ℝ :=
  1 / (k : ℝ) - psi k (1 / (k : ℝ))

theorem uniformSlack_def (k : ℕ) :
    uniformSlack k = 1 / (k : ℝ) - psi k (1 / (k : ℝ)) := by rfl

theorem uniformSlack_eq_pow_div {k : ℕ} (hk : 2 ≤ k) :
    uniformSlack k = ((k : ℝ) - 1) ^ (k - 1) / (k : ℝ) ^ k := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk1_ne : ((k : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hsub : 1 - 1 / (k : ℝ) = ((k : ℝ) - 1) / (k : ℝ) := by
    field_simp [hk_pos.ne']
  have hk_pow : ((k : ℝ) - 1) ^ k = ((k : ℝ) - 1) ^ (k - 1) * ((k : ℝ) - 1) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hpow : (((k : ℝ) - 1) / (k : ℝ)) ^ k =
      ((k : ℝ) - 1) ^ (k - 1) * ((k : ℝ) - 1) / (k : ℝ) ^ k := by
    rw [div_pow, hk_pow]
  rw [uniformSlack_def, psi_eq, hsub, hpow]
  field_simp [hk_pos.ne', hk1_ne]
  ring

theorem uniformSlack_pos {k : ℕ} (hk : 2 ≤ k) : 0 < uniformSlack k := by
  rw [uniformSlack_eq_pow_div hk]
  have hk1 : 0 < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  positivity

/-- Sup-norm radius `((k - 1) ^ (k - 1)) / (2 * k ^ k)` around the uniform law certified to lie
inside the invariant body. -/
noncomputable def fractionRadius (k : ℕ) : ℝ :=
  ((k : ℝ) - 1) ^ (k - 1) / (2 * (k : ℝ) ^ k)

theorem fractionRadius_def (k : ℕ) :
    fractionRadius k = ((k : ℝ) - 1) ^ (k - 1) / (2 * (k : ℝ) ^ k) := by rfl

theorem fractionRadius_eq_half_uniformSlack {k : ℕ} (hk : 2 ≤ k) :
    fractionRadius k = uniformSlack k / 2 := by
  rw [fractionRadius_def, uniformSlack_eq_pow_div hk]
  ring

theorem fractionRadius_pos {k : ℕ} (hk : 2 ≤ k) : 0 < fractionRadius k := by
  rw [fractionRadius_eq_half_uniformSlack hk]
  exact half_pos (uniformSlack_pos hk)

/-- Scalar positive part `max x 0`. -/
def positivePart (x : ℝ) : ℝ :=
  max x 0

theorem positivePart_def : positivePart = fun x : ℝ ↦ max x 0 := by rfl

@[simp, grind =]
theorem positivePart_apply (x : ℝ) : positivePart x = max x 0 := by rfl

theorem positivePart_nonneg (x : ℝ) : 0 ≤ positivePart x :=
  le_max_right x 0

/-- Affine slice term `1 - (j + 2) * t - (m - j) * psi (m + 2) t` in the clipped-cube
inclusion-exclusion volume integrand. -/
noncomputable def volumeSliceTerm (m j : ℕ) (t : ℝ) : ℝ :=
  1 - ((j + 2 : ℕ) : ℝ) * t - ((m - j : ℕ) : ℝ) * psi (m + 2) t

theorem volumeSliceTerm_def :
    volumeSliceTerm = fun (m j : ℕ) (t : ℝ) ↦
      1 - ((j + 2 : ℕ) : ℝ) * t - ((m - j : ℕ) : ℝ) * psi (m + 2) t := by rfl

theorem volumeSliceTerm_eq (m j : ℕ) (t : ℝ) :
    volumeSliceTerm m j t =
      1 - ((j + 2 : ℕ) : ℝ) * t - ((m - j : ℕ) : ℝ) * psi (m + 2) t := by rfl

/-- Alternating binomial positive-part sum in the exact one-dimensional integral formula for
`volumeFraction m`. -/
noncomputable def exactVolumeIntegrand (m : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * positivePart (volumeSliceTerm m j t) ^ m

theorem exactVolumeIntegrand_def :
    exactVolumeIntegrand = fun (m : ℕ) (t : ℝ) ↦
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * positivePart (volumeSliceTerm m j t) ^ m := by rfl

theorem exactVolumeIntegrand_eq (m : ℕ) (t : ℝ) :
    exactVolumeIntegrand m t =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (Nat.choose m j : ℝ) * positivePart (volumeSliceTerm m j t) ^ m := by rfl

/-- Exact one-dimensional integral expression for `volumeFraction m`. -/
noncomputable def exactVolumeIntegral (m : ℕ) : ℝ :=
  ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 *
    ∫ t in (0 : ℝ)..(1 / 2 : ℝ), exactVolumeIntegrand m t

theorem exactVolumeIntegral_def (m : ℕ) :
    exactVolumeIntegral m =
      ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 *
        ∫ t in (0 : ℝ)..(1 / 2 : ℝ), exactVolumeIntegrand m t := by rfl

/-- Saddle-point equation selecting the asymptotic exponential rate of `volumeFraction`. -/
def IsVolumeSaddle (c : ℝ) : Prop :=
  0 < c ∧ (1 - Real.exp (-c)) / c = 1 - c / (Real.exp c - 1)

theorem isVolumeSaddle_def :
    IsVolumeSaddle = fun c : ℝ ↦
      0 < c ∧ (1 - Real.exp (-c)) / c = 1 - c / (Real.exp c - 1) := by rfl

@[simp, grind =]
theorem isVolumeSaddle_iff {c : ℝ} :
    IsVolumeSaddle c ↔
      0 < c ∧ (1 - Real.exp (-c)) / c = 1 - c / (Real.exp c - 1) := Iff.rfl

/-- Logarithmic exponential rate `log c - c - 1 + (1 - exp (-c)) / c` at the volume saddle. -/
noncomputable def volumeLogRate (c : ℝ) : ℝ :=
  Real.log c - c - 1 + (1 - Real.exp (-c)) / c

theorem volumeLogRate_def :
    volumeLogRate = fun c : ℝ ↦ Real.log c - c - 1 + (1 - Real.exp (-c)) / c := by rfl

theorem volumeLogRate_eq (c : ℝ) :
    volumeLogRate c = Real.log c - c - 1 + (1 - Real.exp (-c)) / c := by rfl

/-- Root-exponential rate `exp (volumeLogRate c)` at the volume saddle. -/
noncomputable def volumeRootRate (c : ℝ) : ℝ :=
  Real.exp (volumeLogRate c)

theorem volumeRootRate_def :
    volumeRootRate = fun c : ℝ ↦ Real.exp (volumeLogRate c) := by rfl

theorem volumeRootRate_eq (c : ℝ) :
    volumeRootRate c = Real.exp (volumeLogRate c) := by rfl

end Papers.arxiv_2608_00081

end
