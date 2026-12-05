module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Jablonowski, "Unity of Jones
   polynomials in the unit circle and the plane", arXiv:2603.14585,
   https://arxiv.org/abs/2603.14585. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Polynomial.BerahaKahaneWeiss
public import Papers.arxiv_2603_14585.DoubleTwist
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Order.IntermediateValue

/-!
# Density of Jones Polynomial Unity Values in the Complex Plane

This module formalizes the Beraha–Kahane–Weiss limit-point lemmas (`berahaKahaneWeiss_lemma`,
`berahaKahaneWeiss_three_term`) and constructs an explicit family of knots (`planeDensityFamily`,
built from iterated connected sums `connectedSumPow` and `torusSumKnot` of `(2, 2r + 1)` torus
knots and their mirror images) whose Jones polynomial unity values are dense in `ℂ`
(`dense_planeDensityFamily_unity`, `exists_family_knots_dense_jones_unity`,
`exists_family_links_dense_jones_unity`). All proofs use standard Lean axioms only.
-/

public section

open scoped LaurentPolynomial Topology BigOperators

namespace Papers.arxiv_2603_14585

open TauCeti TauCeti.MarkovBraid LaurentPolynomial

/-! ### Beraha–Kahane–Weiss Limit-Point Lemmas -/

/-- Limit-point formulation of the Beraha–Kahane–Weiss theorem for analytic exponential sums on a
connected open domain `D ⊆ ℂ`. -/
theorem berahaKahaneWeiss_lemma {ι : Type*} [Fintype ι]
    {D : Set ℂ} (hD_open : IsOpen D) (hD_conn : IsConnected D)
    {α lam : ι → ℂ → ℂ} (hα : ∀ k, AnalyticOnNhd ℂ (α k) D)
    (hlam : ∀ k, AnalyticOnNhd ℂ (lam k) D) {i j : ι} (hij : i ≠ j)
    (hαi : ∃ z ∈ D, α i z ≠ 0) (hαj : ∃ z ∈ D, α j z ≠ 0)
    (hnp : ∀ c : ℂ, (∃ z ∈ D, lam i z ≠ c * lam j z) ∧ (∃ z ∈ D, lam j z ≠ c * lam i z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (heq : ‖lam i z₀‖ = ‖lam j z₀‖)
    (hdom : ∀ k, k ≠ i → k ≠ j → ‖lam k z₀‖ < ‖lam i z₀‖) :
    z₀ ∈ closure {z ∈ D | ∃ n : ℕ, 1 ≤ n ∧ ∑ k : ι, α k z * (lam k z) ^ n = 0} :=
  PaperLib.Complex.mem_closure_zeros_berahaKahaneWeiss hD_open hD_conn hα hlam hij hαi hαj hnp
    hz₀ heq hdom

/-- Three-term specialization of the Beraha–Kahane–Weiss theorem for
`a t * (Λ₁ t) ^ n + b t * (Λ₂ t) ^ n - 1` at a point where `‖Λ₁ t_*‖ = ‖Λ₂ t_*‖ > 1`. -/
theorem berahaKahaneWeiss_three_term {D : Set ℂ} (hD_open : IsOpen D)
    (hD_conn : IsConnected D) {a b Λ₁ Λ₂ : ℂ → ℂ} (ha : AnalyticOnNhd ℂ a D)
    (hb : AnalyticOnNhd ℂ b D) (hΛ₁ : AnalyticOnNhd ℂ Λ₁ D) (hΛ₂ : AnalyticOnNhd ℂ Λ₂ D)
    (ha_ne : ∃ z ∈ D, a z ≠ 0) (hb_ne : ∃ z ∈ D, b z ≠ 0)
    (hnp : ∀ c : ℂ, (∃ z ∈ D, Λ₁ z ≠ c * Λ₂ z) ∧ (∃ z ∈ D, Λ₂ z ≠ c * Λ₁ z))
    {z₀ : ℂ} (hz₀ : z₀ ∈ D) (heq : ‖Λ₁ z₀‖ = ‖Λ₂ z₀‖) (hgt : 1 < ‖Λ₁ z₀‖)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ z ∈ D ∩ Metric.ball z₀ ε, a z * (Λ₁ z) ^ n + b z * (Λ₂ z) ^ n - 1 = 0 :=
  PaperLib.Complex.berahaKahaneWeiss_three_term_sub_one hD_open hD_conn ha hb hΛ₁ hΛ₂
    ha_ne hb_ne hnp hz₀ heq hgt hε

/-! ### Iterated Connected Sums and the Torus-Knot Sum Family -/

/-- The `n`-fold connected sum of a Markov braid `β`, with `0 ↦ ⟨0, 1⟩` (the unknot). -/
def connectedSumPow (β : MarkovBraid) : ℕ → MarkovBraid
  | 0 => ⟨0, 1⟩
  | n + 1 => β.connectedSum (connectedSumPow β n)

@[simp]
theorem connectedSumPow_zero (β : MarkovBraid) : connectedSumPow β 0 = ⟨0, 1⟩ := (rfl)

@[simp]
theorem connectedSumPow_succ (β : MarkovBraid) (n : ℕ) :
    connectedSumPow β (n + 1) = β.connectedSum (connectedSumPow β n) := (rfl)

/-- Any iterated connected sum of a knot is a knot. -/
theorem isKnot_connectedSumPow {β : MarkovBraid} (hβ : β.IsKnot) (n : ℕ) :
    (connectedSumPow β n).IsKnot := by
  induction n with
  | zero => exact isKnot_unknot
  | succ n ih => exact (isKnot_connectedSum_iff β (connectedSumPow β n)).mpr ⟨hβ, ih⟩

/-- The compressed Jones polynomial of an `n`-fold connected sum of a knot is the `n`-th power. -/
theorem jonesPoly_connectedSumPow {β : MarkovBraid} (hβ : β.IsKnot) (n : ℕ) :
    jonesPoly (connectedSumPow β n) = (jonesPoly β) ^ n := by
  induction n with
  | zero =>
    rw [connectedSumPow_zero, pow_zero, jonesPoly_def, jonesPolynomial_one_strand,
      TauCeti.halfExponentCompress_one]
  | succ n ih =>
    rw [connectedSumPow_succ, jonesPoly_connectedSum hβ (isKnot_connectedSumPow hβ n), ih,
      pow_succ']

/-- Complex evaluation of the Jones polynomial of an `n`-fold connected sum of a knot. -/
theorem evalJones_connectedSumPow {β : MarkovBraid} (hβ : β.IsKnot) (n : ℕ) {t : ℂ} (ht : t ≠ 0) :
    evalJones (connectedSumPow β n) t = (evalJones β t) ^ n := by
  rw [evalJones_def, evalJones_def, jonesPoly_connectedSumPow hβ n, evalLaurent_pow _ _ ht]

/-- Connected sum of `p` copies of the `(2, 2r + 1)` torus knot and `q` copies of its mirror
image `(2, -(2r + 1))`. -/
def torusSumKnot (r p q : ℕ) : MarkovBraid :=
  (connectedSumPow (twoStrand (2 * (r : ℤ) + 1)) p).connectedSum
    (connectedSumPow (twoStrand (-(2 * (r : ℤ) + 1))) q)

theorem torusSumKnot_def (r p q : ℕ) :
    torusSumKnot r p q =
      (connectedSumPow (twoStrand (2 * (r : ℤ) + 1)) p).connectedSum
        (connectedSumPow (twoStrand (-(2 * (r : ℤ) + 1))) q) := (rfl)

private lemma isKnot_twoStrand_odd (r : ℕ) : (twoStrand (2 * (r : ℤ) + 1)).IsKnot :=
  (isKnot_twoStrand_iff _).mpr ⟨(r : ℤ), rfl⟩

private lemma isKnot_twoStrand_neg_odd (r : ℕ) : (twoStrand (-(2 * (r : ℤ) + 1))).IsKnot :=
  (isKnot_twoStrand_iff _).mpr ⟨-(r : ℤ) - 1, by ring⟩

/-- Every `torusSumKnot r p q` presents a knot. -/
theorem isKnot_torusSumKnot (r p q : ℕ) : (torusSumKnot r p q).IsKnot :=
  (isKnot_connectedSum_iff _ _).mpr
    ⟨isKnot_connectedSumPow (isKnot_twoStrand_odd r) p,
      isKnot_connectedSumPow (isKnot_twoStrand_neg_odd r) q⟩

/-- Complex Jones polynomial evaluation of `torusSumKnot r p q` at `t ≠ 0`. -/
theorem evalJones_torusSumKnot (r p q : ℕ) {t : ℂ} (ht : t ≠ 0) :
    evalJones (torusSumKnot r p q) t =
      evalJones (twoStrand (2 * (r : ℤ) + 1)) t ^ p *
        evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t ^ q := by
  rw [torusSumKnot_def,
    evalJones_connectedSum (isKnot_connectedSumPow (isKnot_twoStrand_odd r) p)
      (isKnot_connectedSumPow (isKnot_twoStrand_neg_odd r) q) ht,
    evalJones_connectedSumPow (isKnot_twoStrand_odd r) p ht,
    evalJones_connectedSumPow (isKnot_twoStrand_neg_odd r) q ht]

/-- Countable family of knots enumerating all `n`-fold connected sums of `torusSumKnot r p q`
with `r, p, q, n ≥ 1` (and the unknot at index `0`). -/
def planeDensityFamily : ℕ → MarkovBraid
  | 0 => ⟨0, 1⟩
  | m + 1 =>
    let a := Nat.unpair m; let b := Nat.unpair a.1; let c := Nat.unpair a.2
    connectedSumPow (torusSumKnot (b.1 + 1) (b.2 + 1) (c.1 + 1)) (c.2 + 1)

@[simp]
theorem planeDensityFamily_zero : planeDensityFamily 0 = ⟨0, 1⟩ := (rfl)

theorem planeDensityFamily_succ (m : ℕ) :
    planeDensityFamily (m + 1) =
      let a := Nat.unpair m; let b := Nat.unpair a.1; let c := Nat.unpair a.2
      connectedSumPow (torusSumKnot (b.1 + 1) (b.2 + 1) (c.1 + 1)) (c.2 + 1) := (rfl)

/-- Every member of `planeDensityFamily` is a knot. -/
theorem isKnot_planeDensityFamily (m : ℕ) : (planeDensityFamily m).IsKnot := by
  cases m with
  | zero => exact isKnot_unknot
  | succ m =>
    rw [planeDensityFamily_succ]
    exact isKnot_connectedSumPow (isKnot_torusSumKnot _ _ _) _

/-- Every member of `planeDensityFamily` has Jones polynomial `1` at `t = 1`. -/
theorem evalJones_planeDensityFamily_one (m : ℕ) : evalJones (planeDensityFamily m) 1 = 1 :=
  evalJones_one_of_isKnot (isKnot_planeDensityFamily m)

/-- Every iterated connected sum `connectedSumPow (torusSumKnot r p q) n` with `r, p, q, n ≥ 1`
appears in `planeDensityFamily` at a positive index. -/
theorem exists_index_planeDensityFamily {r p q n : ℕ} (hr : 1 ≤ r) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hn : 1 ≤ n) :
    ∃ m : ℕ, 1 ≤ m ∧ planeDensityFamily m = connectedSumPow (torusSumKnot r p q) n := by
  refine ⟨Nat.pair (Nat.pair (r - 1) (p - 1)) (Nat.pair (q - 1) (n - 1)) + 1, by omega, ?_⟩
  rw [planeDensityFamily_succ]
  simp only [Nat.unpair_pair, Nat.sub_add_cancel hr, Nat.sub_add_cancel hp,
    Nat.sub_add_cancel hq, Nat.sub_add_cancel hn]

/-! ### Closed Form and Mirror Symmetry for `twoStrand (2r + 1)` -/

private lemma eval₂_sq_T_int (k : ℤ) :
    LaurentPolynomial.eval₂ (C : ℤ →+* ℤ[T;T⁻¹]) (genericUnit ℤ ^ 2) (T k) = T (2 * k) := by
  ext d; rcases Int.even_or_odd' d with ⟨m, rfl | rfl⟩
  · rw [TauCeti.coeff_eval₂_sq_two_mul, T_apply, T_apply]; split_ifs <;> omega
  · rw [TauCeti.coeff_eval₂_sq_two_mul_add_one, T_apply]; split_ifs <;> omega

/-- Division-free compressed Jones polynomial identity for the `(2, 2r + 1)` torus knot:
`(1 + T) * J_{T(2, 2r+1)}(T) = T^r * (T^2 + T + 1 - T^(2r+2))`. -/
theorem mul_jonesPoly_twoStrand_odd (r : ℕ) :
    (1 + T 1) * jonesPoly (twoStrand (2 * (r : ℤ) + 1)) =
      T (r : ℤ) * (T 2 + T 1 + 1 - T (2 * (r : ℤ) + 2)) := by
  apply TauCeti.eval₂_C_genericUnit_sq_injective
  have hknot := isKnot_twoStrand_odd r
  rw [jonesPoly_def, map_mul, map_add, map_one, eval₂_sq_T_int,
    hknot.eval₂_sq_halfExponentCompress, map_mul, map_sub, map_add, map_add, map_one,
    eval₂_sq_T_int, eval₂_sq_T_int, eval₂_sq_T_int, eval₂_sq_T_int]
  have hbase := mul_jonesPolynomial_twoStrand (2 * (r : ℤ) + 1)
  have hneg : (-1 : ℤ[T;T⁻¹]) ^ (2 * (r : ℤ) + 1).natAbs = -1 := by
    rw [show (2 * (r : ℤ) + 1).natAbs = 2 * r + 1 by omega]
    exact (show Odd (2 * r + 1) from ⟨r, rfl⟩).neg_one_pow
  rw [hneg] at hbase
  have hmul := congrArg ((T 1 : ℤ[T;T⁻¹]) * ·) hbase
  rw [show (T 1 : ℤ[T;T⁻¹]) * ((T 1 + T (-1)) * (twoStrand (2 * (r : ℤ) + 1)).jonesPolynomial) =
      (1 + T (2 * 1)) * (twoStrand (2 * (r : ℤ) + 1)).jonesPolynomial by
    rw [← mul_assoc, mul_add, ← T_add, ← T_add]; norm_num; ring] at hmul
  rw [hmul]
  have hT (a b : ℤ) : (T a : ℤ[T;T⁻¹]) * T b = T (a + b) := (T_add a b).symm
  simp only [neg_one_mul, mul_add, mul_sub, mul_neg, mul_one, hT]
  rw [show (1 + (3 * (2 * (r : ℤ)) + 3) : ℤ) = 2 * (r : ℤ) + (2 * (2 * (r : ℤ)) + 2 * 2) by omega,
    show (1 + (2 * (r : ℤ) + 1 + 2) : ℤ) = 2 * (r : ℤ) + 2 * 2 by omega,
    show (1 + (2 * (r : ℤ) + 1) : ℤ) = 2 * (r : ℤ) + 2 by omega,
    show (1 + (2 * (r : ℤ) + 1 - 2) : ℤ) = 2 * (r : ℤ) by omega]; ring

/-- Closed-form complex evaluation of `evalJones (twoStrand (2r + 1)) t` away from `0` and `-1`. -/
theorem evalJones_twoStrand_odd_closedForm (r : ℕ) {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ -1) :
    evalJones (twoStrand (2 * (r : ℤ) + 1)) t =
      t ^ r * (t ^ 2 + t + 1 - t ^ (2 * r + 2)) / (1 + t) := by
  have h1t : (1 : ℂ) + t ≠ 0 := fun h ↦ ht1 (by linear_combination h)
  have hev := congrArg (fun P ↦ evalLaurent P t) (mul_jonesPoly_twoStrand_odd r)
  simp only [evalLaurent_mul _ _ ht0, evalLaurent_add, evalLaurent_sub, evalLaurent_one,
    evalLaurent_T, zpow_one, ← evalJones_def] at hev
  rw [eq_div_iff h1t, mul_comm _ (1 + t), hev, show t ^ (2 : ℤ) = t ^ 2 by norm_cast,
    zpow_natCast, show (2 * (r : ℤ) + 2 : ℤ) = ((2 * r + 2 : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast]

/-- Mirror symmetry for the complex Jones polynomial of `(2, -(2r + 1))` torus knots. -/
theorem evalJones_twoStrand_neg_odd (r : ℕ) {t : ℂ} (ht : t ≠ 0) :
    evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t =
      evalJones (twoStrand (2 * (r : ℤ) + 1)) t⁻¹ := by
  rw [← mirror_twoStrand, evalJones_mirror _ ht]

/-! ### Analytic Helpers for Plane Density -/

private lemma isConnected_compl_zero : IsConnected ({(0 : ℂ)}ᶜ : Set ℂ) := by
  have hrange : Complex.exp '' Set.univ = ({(0 : ℂ)}ᶜ : Set ℂ) := by
    ext z; simp only [Set.mem_image, Set.mem_univ, true_and, Set.mem_compl_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ Complex.exp_ne_zero w, fun hz ↦ ⟨Complex.log z, Complex.exp_log hz⟩⟩
  rw [← hrange]
  exact isConnected_univ.image Complex.exp Complex.continuous_exp.continuousOn

private lemma analyticOnNhd_deriv_evalJones (β : MarkovBraid) :
    AnalyticOnNhd ℂ (deriv (fun t ↦ evalJones β t)) {(0 : ℂ)}ᶜ := by
  set P := jonesPoly β
  have heq : ∀ t ∈ ({(0 : ℂ)}ᶜ : Set ℂ), deriv (fun z ↦ evalJones β z) t =
      ∑ k ∈ P.coeff.support, (P.coeff k : ℂ) * ((k : ℂ) * t ^ (k - 1)) := fun t ht ↦ by
    rw [show (fun z : ℂ ↦ evalJones β z) =
        fun z ↦ ∑ k ∈ P.coeff.support, (P.coeff k : ℂ) * z ^ k by
      ext z; rw [evalJones_def, evalLaurent_def, Finsupp.sum]]
    exact (HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_zpow k t (Or.inl ht)).const_mul _).deriv
  have han : AnalyticOnNhd ℂ
      (fun t ↦ ∑ k ∈ P.coeff.support, (P.coeff k : ℂ) * ((k : ℂ) * t ^ (k - 1))) {(0 : ℂ)}ᶜ :=
    Finset.analyticOnNhd_fun_sum _ fun k _ ↦
      analyticOnNhd_const.mul (analyticOnNhd_const.mul (analyticOnNhd_id.zpow fun _ hz ↦ hz))
  exact fun t ht ↦ (han t ht).congr
    (Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds ht) fun z hz ↦ (heq z hz).symm)

private lemma deriv_eq_zero_of_re_eq_zero {F : ℂ → ℂ} {U : Set ℂ} {t L : ℂ}
    (hU : IsOpen U) (ht : t ∈ U) (hF : HasDerivAt F L t) (hre : ∀ z ∈ U, (F z).re = 0) :
    L = 0 := by
  have hdir : ∀ v : ℂ, v ≠ 0 → (v * L).re = 0 := fun v hv ↦ by
    have hmap : Filter.Tendsto (fun s : ℝ ↦ (s : ℂ) * v) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have h := ((Complex.continuous_ofReal.tendsto 0).mul_const v).mono_left
            (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ)))
          simpa using h)
        (Filter.eventually_of_mem self_mem_nhdsWithin fun s hs ↦
          mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) hv)
    have hlim : Filter.Tendsto
        (fun s : ℝ ↦ (v * (((s : ℂ) * v)⁻¹ • (F (t + (s : ℂ) * v) - F t))).re)
        (𝓝[≠] (0 : ℝ)) (𝓝 (v * L).re) :=
      (Complex.continuous_re.tendsto (v * L)).comp
        (((hasDerivAt_iff_tendsto_slope_zero.mp hF).comp hmap).const_mul v)
    have hev : (fun s : ℝ ↦ (v * (((s : ℂ) * v)⁻¹ • (F (t + (s : ℂ) * v) - F t))).re)
        =ᶠ[𝓝[≠] (0 : ℝ)] 0 := by
      have hmem : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), t + (s : ℂ) * v ∈ U :=
        (by fun_prop : ContinuousAt (fun s : ℝ ↦ t + (s : ℂ) * v) 0).eventually
          (by simpa using hU.mem_nhds ht)
      filter_upwards [nhdsWithin_le_nhds hmem] with s hs
      have hmul : v * ((s : ℂ) * v)⁻¹ = ((s⁻¹ : ℝ) : ℂ) := by
        rw [Complex.ofReal_inv, mul_inv]; field_simp [hv]
      simp only [smul_eq_mul, Pi.zero_apply, ← mul_assoc, hmul, Complex.re_ofReal_mul,
        Complex.sub_re, hre _ hs, hre t ht, sub_self, mul_zero]
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr' hev.symm)
  have h1 := hdir 1 one_ne_zero; have h2 := hdir Complex.I Complex.I_ne_zero
  simp only [one_mul, Complex.I_mul_re, neg_eq_zero] at h1 h2; exact Complex.ext h1 h2

private lemma exists_good_perturbation (t₀ : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t₁ : ℂ, dist t₁ t₀ < δ ∧ t₁ ≠ 0 ∧ ‖t₁‖ ≠ 1 ∧ t₁ ≠ -1 ∧ t₁ ^ 2 + t₁ + 1 ≠ 0 := by
  let s : ℝ := Real.sqrt (1 - t₀.im ^ 2)
  let bad : Set ℝ := {-t₀.re, -1 - t₀.re, -1 / 2 - t₀.re, s - t₀.re, -s - t₀.re}
  obtain ⟨x, hxI, hxbad⟩ := ((Set.Ioo_infinite hδ).sdiff (Set.toFinite bad)).nonempty
  refine ⟨t₀ + (x : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hxI.1.le]
    exact hxI.2
  · intro h; apply hxbad; have := congrArg Complex.re h; simp at this; exact Or.inl (by linarith)
  · intro h; apply hxbad
    have hsq : ‖t₀ + (x : ℂ)‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq; simp at hsq
    have hdiff : (t₀.re + x) ^ 2 = s ^ 2 := by rw [Real.sq_sqrt (by nlinarith)]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdiff with h1 | h2
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by linarith))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (show x = -s - t₀.re by linarith))))
  · intro h; apply hxbad; have := congrArg Complex.re h; simp at this
    exact Or.inr (Or.inl (by linarith))
  · intro h; apply hxbad
    have hre := congrArg Complex.re h; have him := congrArg Complex.im h
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.zero_re,
      Complex.zero_im, add_zero] at hre him
    rcases mul_eq_zero.mp (show (2 * (t₀.re + x) + 1) * t₀.im = 0 by linarith) with h1 | h2
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exfalso; nlinarith [sq_nonneg (t₀.re + x + 1 / 2)]

private lemma eventually_evalJones_twoStrand_odd_lt_one {z : ℂ} (hz0 : z ≠ 0) (hzlt : ‖z‖ < 1)
    (hz1 : z ≠ -1) (hzq : z ^ 2 + z + 1 ≠ 0) :
    ∀ᶠ r : ℕ in Filter.atTop,
      evalJones (twoStrand (2 * (r : ℤ) + 1)) z ≠ 0 ∧
        ‖evalJones (twoStrand (2 * (r : ℤ) + 1)) z‖ < 1 := by
  have hpow0 : Filter.Tendsto (fun r : ℕ ↦ z ^ r) Filter.atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hzlt
  have hpow2 : Filter.Tendsto (fun r : ℕ ↦ z ^ (2 * r + 2)) Filter.atTop (𝓝 0) :=
    hpow0.comp (Filter.tendsto_atTop_mono (fun r : ℕ ↦ show r ≤ 2 * r + 2 by omega)
      Filter.tendsto_id)
  have hnum : Filter.Tendsto (fun r : ℕ ↦ z ^ 2 + z + 1 - z ^ (2 * r + 2))
      Filter.atTop (𝓝 (z ^ 2 + z + 1)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hpow2
  have hJ0 : Filter.Tendsto (fun r : ℕ ↦ evalJones (twoStrand (2 * (r : ℤ) + 1)) z)
      Filter.atTop (𝓝 0) := by
    have hlim := (hpow0.mul hnum).div_const (1 + z); rw [zero_mul, zero_div] at hlim
    exact hlim.congr fun r ↦ (evalJones_twoStrand_odd_closedForm r hz0 hz1).symm
  have h1z : (1 : ℂ) + z ≠ 0 := fun h ↦ hz1 (by linear_combination h)
  filter_upwards [hnum.eventually_ne hzq,
    hJ0.norm.eventually (gt_mem_nhds (by simp : ‖(0 : ℂ)‖ < 1))] with r hne hlt
  exact ⟨by rw [evalJones_twoStrand_odd_closedForm r hz0 hz1]
            exact div_ne_zero (mul_ne_zero (pow_ne_zero r hz0) hne) h1z, hlt⟩

private lemma eventually_evalJones_twoStrand_odd_gt_one {w : ℂ} (hwgt : 1 < ‖w‖) (hw1 : w ≠ -1) :
    ∀ᶠ r : ℕ in Filter.atTop, 1 < ‖evalJones (twoStrand (2 * (r : ℤ) + 1)) w‖ := by
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hwgt; linarith
  have h1w_pos : 0 < ‖1 + w‖ := norm_pos_iff.mpr fun h ↦ hw1 (by linear_combination h)
  have hpow2 : Filter.Tendsto (fun r : ℕ ↦ ‖w‖ ^ (2 * r + 2)) Filter.atTop Filter.atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hwgt).comp
      (Filter.tendsto_atTop_mono (fun r : ℕ ↦ show r ≤ 2 * r + 2 by omega) Filter.tendsto_id)
  filter_upwards [hpow2.eventually_gt_atTop (‖w ^ 2 + w + 1‖ + ‖1 + w‖)] with r hr
  rw [evalJones_twoStrand_odd_closedForm r hw0 hw1, norm_div, norm_mul, norm_pow,
    lt_div_iff₀ h1w_pos, one_mul]
  have hrev : ‖w‖ ^ (2 * r + 2) - ‖w ^ 2 + w + 1‖ ≤ ‖w ^ 2 + w + 1 - w ^ (2 * r + 2)‖ := by
    rw [norm_sub_rev, ← norm_pow]; exact norm_sub_norm_le _ _
  have hwr : 1 ≤ ‖w‖ ^ r := one_le_pow₀ hwgt.le
  nlinarith

private lemma evalJones_twoStrand_at_two {r : ℕ} (hr : 1 ≤ r) :
    evalJones (twoStrand (2 * (r : ℤ) + 1)) 2 ≠ 1 ∧
      evalJones (twoStrand (2 * (r : ℤ) + 1)) 2 *
        evalJones (twoStrand (-(2 * (r : ℤ) + 1))) 2 ≠ 1 := by
  have hA : evalJones (twoStrand (2 * (r : ℤ) + 1)) 2 =
      (((2 : ℝ) ^ r * (7 - (2 : ℝ) ^ (2 * r + 2)) / 3 : ℝ) : ℂ) := by
    rw [evalJones_twoStrand_odd_closedForm r (by norm_num) (by norm_num)]; push_cast; ring
  have hB : evalJones (twoStrand (-(2 * (r : ℤ) + 1))) 2 =
      (((2⁻¹ : ℝ) ^ r * (7 / 4 - (2⁻¹ : ℝ) ^ (2 * r + 2)) / (3 / 2) : ℝ) : ℂ) := by
    rw [evalJones_twoStrand_neg_odd r (by norm_num),
      evalJones_twoStrand_odd_closedForm r (by norm_num) (by norm_num)]; push_cast; ring
  have hA_neg : (2 : ℝ) ^ r * (7 - (2 : ℝ) ^ (2 * r + 2)) / 3 < 0 := by
    have hpow : (16 : ℝ) ≤ (2 : ℝ) ^ (2 * r + 2) :=
      (by norm_num : (16 : ℝ) = (2 : ℝ) ^ 4).trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
    have h2r : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    nlinarith
  have hB_pos : 0 < (2⁻¹ : ℝ) ^ r * (7 / 4 - (2⁻¹ : ℝ) ^ (2 * r + 2)) / (3 / 2) := by
    have hpow : (2⁻¹ : ℝ) ^ (2 * r + 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2r : (0 : ℝ) < (2⁻¹ : ℝ) ^ r := by positivity
    nlinarith
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [hA] at h; have := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.one_re] at this; linarith
  · rw [hA, hB, ← Complex.ofReal_mul] at h; have := congrArg Complex.re h
    rw [Complex.ofReal_re, Complex.one_re] at this; nlinarith

private lemma log_ratio_not_const_on_ball (r : ℕ) (hr : 1 ≤ r) {t₁ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hU : ∀ t ∈ Metric.ball t₁ δ,
      t ≠ 0 ∧ evalJones (twoStrand (2 * (r : ℤ) + 1)) t ≠ 0 ∧
      evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t ≠ 0 ∧
      0 < (evalJones (twoStrand (2 * (r : ℤ) + 1)) t /
        evalJones (twoStrand (2 * (r : ℤ) + 1)) t₁).re ∧
      0 < (evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t /
        evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t₁).re ∧
      Real.log ‖evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t‖ ≠ 0 ∧
      0 < -Real.log ‖evalJones (twoStrand (2 * (r : ℤ) + 1)) t‖ /
        Real.log ‖evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t‖) :
    ∃ t_a ∈ Metric.ball t₁ δ, ∃ t_b ∈ Metric.ball t₁ δ,
      -Real.log ‖evalJones (twoStrand (2 * (r : ℤ) + 1)) t_a‖ /
          Real.log ‖evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t_a‖ ≠
        -Real.log ‖evalJones (twoStrand (2 * (r : ℤ) + 1)) t_b‖ /
          Real.log ‖evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t_b‖ := by
  let JA : ℂ → ℂ := fun t ↦ evalJones (twoStrand (2 * (r : ℤ) + 1)) t
  let JB : ℂ → ℂ := fun t ↦ evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t
  by_contra hconst; push Not at hconst
  have ht₁_mem : t₁ ∈ Metric.ball t₁ δ := Metric.mem_ball_self hδ
  have ht₁_p := hU t₁ ht₁_mem
  set c : ℝ := -Real.log ‖JA t₁‖ / Real.log ‖JB t₁‖
  have hlog_eq : ∀ t ∈ Metric.ball t₁ δ, Real.log ‖JA t‖ + c * Real.log ‖JB t‖ = 0 := fun t ht ↦ by
    have := (div_eq_iff (hU t ht).2.2.2.2.2.1).mp (hconst t ht t₁ ht₁_mem); linarith
  let F : ℂ → ℂ := fun t ↦ Complex.log (JA t / JA t₁) + (c : ℂ) * Complex.log (JB t / JB t₁)
  have hF_re : ∀ t ∈ Metric.ball t₁ δ, (F t).re = 0 := fun t ht ↦ by
    have hp := hU t ht
    simp only [F, Complex.add_re, Complex.re_ofReal_mul, Complex.log_re, norm_div]
    rw [Real.log_div (norm_ne_zero_iff.mpr hp.2.1) (norm_ne_zero_iff.mpr ht₁_p.2.1),
      Real.log_div (norm_ne_zero_iff.mpr hp.2.2.1) (norm_ne_zero_iff.mpr ht₁_p.2.2.1)]
    linarith [hlog_eq t ht, hlog_eq t₁ ht₁_mem]
  let H : ℂ → ℂ := fun t ↦ t * deriv JA t * JB t + (c : ℂ) * (t * deriv JB t) * JA t
  have hH_ball : ∀ t ∈ Metric.ball t₁ δ, H t = 0 := fun t ht ↦ by
    have hp := hU t ht
    have hlogD : ∀ {φ : ℂ → ℂ}, DifferentiableAt ℂ φ t → φ t ≠ 0 → φ t₁ ≠ 0 →
        0 < (φ t / φ t₁).re → HasDerivAt (fun z ↦ Complex.log (φ z / φ t₁)) (deriv φ t / φ t) t :=
      fun {φ} hφ h1 h2 hre ↦ by
        have hd := (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hre))).comp
          t (hφ.hasDerivAt.div_const (φ t₁))
        change HasDerivAt (fun z ↦ Complex.log (φ z / φ t₁))
          ((φ t / φ t₁)⁻¹ * (deriv φ t / φ t₁)) t at hd
        rwa [show (φ t / φ t₁)⁻¹ * (deriv φ t / φ t₁) = deriv φ t / φ t by field_simp [h1, h2]]
          at hd
    have hzero := deriv_eq_zero_of_re_eq_zero Metric.isOpen_ball ht
      ((hlogD (analyticOnNhd_evalJones _ t hp.1).differentiableAt hp.2.1 ht₁_p.2.1
        hp.2.2.2.1).add ((hlogD (analyticOnNhd_evalJones _ t hp.1).differentiableAt hp.2.2.1
        ht₁_p.2.2.1 hp.2.2.2.2.1).const_mul (c : ℂ))) hF_re
    have hmul := congrArg (fun w ↦ t * JA t * JB t * w) hzero
    simp only [mul_zero] at hmul
    have h1A : JA t ≠ 0 := hp.2.1; have h1B : JB t ≠ 0 := hp.2.2.1
    rwa [show t * JA t * JB t * (deriv JA t / JA t + (c : ℂ) * (deriv JB t / JB t)) = H t by
      simp only [H]; field_simp [h1A, h1B]] at hmul
  have hH_an : AnalyticOnNhd ℂ H {(0 : ℂ)}ᶜ :=
    ((analyticOnNhd_id.mul (analyticOnNhd_deriv_evalJones _)).mul (analyticOnNhd_evalJones _)).add
      ((analyticOnNhd_const.mul (analyticOnNhd_id.mul (analyticOnNhd_deriv_evalJones _))).mul
        (analyticOnNhd_evalJones _))
  have hH_zero : ∀ t : ℂ, t ≠ 0 → H t = 0 := fun t ht ↦
    hH_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isConnected_compl_zero.isPreconnected
      ht₁_p.1 (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds ht₁_mem) hH_ball) ht
  have hJA1 : JA 1 = 1 := evalJones_one_of_isKnot (isKnot_twoStrand_odd r)
  have hJB1 : JB 1 = 1 := evalJones_one_of_isKnot (isKnot_twoStrand_neg_odd r)
  by_cases hc1 : c = 1
  · have hdiff : DifferentiableOn ℂ (fun z ↦ JA z * JB z) {(0 : ℂ)}ᶜ :=
      ((analyticOnNhd_evalJones _).mul (analyticOnNhd_evalJones _)).differentiableOn
    have hdz : Set.EqOn (deriv fun z ↦ JA z * JB z) 0 {(0 : ℂ)}ᶜ := fun t ht ↦ by
      have hdA : HasDerivAt JA (deriv JA t) t :=
        (analyticOnNhd_evalJones (twoStrand (2 * (r : ℤ) + 1)) t ht).differentiableAt.hasDerivAt
      have hdB : HasDerivAt JB (deriv JB t) t :=
        (analyticOnNhd_evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t ht).differentiableAt.hasDerivAt
      rw [(hdA.fun_mul hdB).deriv, Pi.zero_apply]
      exact mul_left_cancel₀ ht (by
        have := hH_zero t ht; simp only [H, hc1, Complex.ofReal_one, one_mul] at this
        linear_combination this)
    have h21 := isOpen_compl_singleton.is_const_of_deriv_eq_zero
      isConnected_compl_zero.isPreconnected hdiff hdz (by norm_num : (2 : ℂ) ≠ 0) one_ne_zero
    rw [hJA1, hJB1, mul_one] at h21; exact (evalJones_twoStrand_at_two hr).2 h21
  · have hJB_deriv : ∀ t : ℂ, t ≠ 0 → t * deriv JB t = -((t⁻¹) * deriv JA t⁻¹) := fun t ht ↦ by
      have hdA : HasDerivAt JA (deriv JA t⁻¹) t⁻¹ :=
        (analyticOnNhd_evalJones (twoStrand (2 * (r : ℤ) + 1)) t⁻¹
          (inv_ne_zero ht)).differentiableAt.hasDerivAt
      have hev : JB =ᶠ[𝓝 t] (fun z ↦ JA z⁻¹) :=
        Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds ht) fun z hz ↦
          evalJones_twoStrand_neg_odd r hz
      rw [((hdA.comp t (hasDerivAt_inv ht)).congr_of_eventuallyEq hev).deriv]; field_simp [ht]
    have hX_zero : ∀ t : ℂ, t ≠ 0 → t * deriv JA t * JA t⁻¹ = 0 := fun t ht ↦ by
      have h1 := hH_zero t ht; have h2 := hH_zero t⁻¹ (inv_ne_zero ht)
      have hJBt : JB t = JA t⁻¹ := evalJones_twoStrand_neg_odd r ht
      have hJBti : JB t⁻¹ = JA t := by
        rw [show JB t⁻¹ = JA (t⁻¹)⁻¹ from evalJones_twoStrand_neg_odd r (inv_ne_zero ht), inv_inv]
      simp only [H, hJB_deriv t ht, hJB_deriv t⁻¹ (inv_ne_zero ht), hJBt, hJBti, inv_inv] at h1 h2
      have hne : (1 : ℂ) - (c : ℂ) ^ 2 ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h
        simp only [Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re,
          Complex.zero_re] at this
        have hcpos : 0 < c := ht₁_p.2.2.2.2.2.2
        rcases lt_or_gt_of_ne hc1 with hlt | hgt <;> nlinarith
      exact mul_left_cancel₀ hne (by linear_combination h1 + (c : ℂ) * h2)
    have hnear1 : ∀ᶠ t : ℂ in 𝓝 (1 : ℂ), deriv JA t = 0 := by
      have hcont : ContinuousAt JB 1 := (analyticOnNhd_evalJones _ 1 one_ne_zero).continuousAt
      filter_upwards [isOpen_compl_singleton.mem_nhds one_ne_zero,
        hcont.eventually_ne (by rw [hJB1]; exact one_ne_zero)] with t ht hJBt
      have hX := hX_zero t ht
      have hJB_eq : JB t = JA t⁻¹ := evalJones_twoStrand_neg_odd r ht
      rw [← hJB_eq] at hX
      exact mul_left_cancel₀ ht (mul_right_cancel₀ hJBt (by linear_combination hX))
    have hdz : Set.EqOn (deriv JA) 0 {(0 : ℂ)}ᶜ := fun t ht ↦
      (analyticOnNhd_deriv_evalJones
        (twoStrand (2 * (r : ℤ) + 1))).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        isConnected_compl_zero.isPreconnected one_ne_zero hnear1 ht
    have h21 := isOpen_compl_singleton.is_const_of_deriv_eq_zero
      isConnected_compl_zero.isPreconnected (analyticOnNhd_evalJones _).differentiableOn hdz
      (by norm_num : (2 : ℂ) ≠ 0) one_ne_zero
    rw [evalJones_one_of_isKnot (isKnot_twoStrand_odd r)] at h21
    exact (evalJones_twoStrand_at_two hr).1 h21

/-! ### Density of Jones Unity Values in the Complex Plane -/

/-- The set of nonzero complex numbers where at least one knot in `planeDensityFamily` (with
positive index) has Jones polynomial `1` is dense in `ℂ`. -/
theorem dense_planeDensityFamily_unity :
    Dense {t : ℂ | t ≠ 0 ∧ ∃ m : ℕ, 1 ≤ m ∧ evalJones (planeDensityFamily m) t = 1} := by
  rw [Metric.dense_iff]; intro t₀ ε hε
  set ε₁ : ℝ := ε / 2; have hε₁ : 0 < ε₁ := half_pos hε
  obtain ⟨t₁, ht₁_dist, ht₁0, ht₁_norm, ht₁_neg1, ht₁_quad⟩ := exists_good_perturbation t₀ hε₁
  have ht₁i_neg1 : t₁⁻¹ ≠ -1 := fun h ↦ ht₁_neg1 (by simpa using congrArg Inv.inv h)
  have ht₁i_quad : (t₁⁻¹) ^ 2 + t₁⁻¹ + 1 ≠ 0 := fun h ↦ ht₁_quad (by
    have := congrArg (t₁ ^ 2 * ·) h
    rw [show t₁ ^ 2 * ((t₁⁻¹) ^ 2 + t₁⁻¹ + 1) = t₁ ^ 2 + t₁ + 1 by field_simp [ht₁0]; ring,
      mul_zero] at this; exact this)
  obtain ⟨r, hr, hA1_ne, hB1_ne, hlogB1_ne, hg1_pos⟩ :
      ∃ r : ℕ, 1 ≤ r ∧ evalJones (twoStrand (2 * (r : ℤ) + 1)) t₁ ≠ 0 ∧
        evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t₁ ≠ 0 ∧
        Real.log ‖evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t₁‖ ≠ 0 ∧
        0 < -Real.log ‖evalJones (twoStrand (2 * (r : ℤ) + 1)) t₁‖ /
          Real.log ‖evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t₁‖ := by
    rcases lt_or_gt_of_ne ht₁_norm with hlt | hgt
    · have hgt_inv : 1 < ‖t₁⁻¹‖ := by
        rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr ht₁0)).mpr hlt
      obtain ⟨r, hr, ⟨hAne, hAlt⟩, hBgt⟩ := ((Filter.eventually_ge_atTop 1).and
        ((eventually_evalJones_twoStrand_odd_lt_one ht₁0 hlt ht₁_neg1 ht₁_quad).and
          (eventually_evalJones_twoStrand_odd_gt_one hgt_inv ht₁i_neg1))).exists
      rw [← evalJones_twoStrand_neg_odd r ht₁0] at hBgt
      have hBne : evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t₁ ≠ 0 :=
        norm_pos_iff.mp (by linarith)
      exact ⟨r, hr, hAne, hBne, (Real.log_pos hBgt).ne',
        div_pos (neg_pos.mpr (Real.log_neg (norm_pos_iff.mpr hAne) hAlt)) (Real.log_pos hBgt)⟩
    · have hlt_inv : ‖t₁⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hgt
      obtain ⟨r, hr, hAgt, ⟨hBne, hBlt⟩⟩ := ((Filter.eventually_ge_atTop 1).and
        ((eventually_evalJones_twoStrand_odd_gt_one hgt ht₁_neg1).and
          (eventually_evalJones_twoStrand_odd_lt_one (inv_ne_zero ht₁0) hlt_inv ht₁i_neg1
            ht₁i_quad))).exists
      rw [← evalJones_twoStrand_neg_odd r ht₁0] at hBne hBlt
      have hAne : evalJones (twoStrand (2 * (r : ℤ) + 1)) t₁ ≠ 0 := norm_pos_iff.mp (by linarith)
      exact ⟨r, hr, hAne, hBne, (Real.log_neg (norm_pos_iff.mpr hBne) hBlt).ne,
        div_pos_of_neg_of_neg (neg_lt_zero.mpr (Real.log_pos hAgt))
          (Real.log_neg (norm_pos_iff.mpr hBne) hBlt)⟩
  let JA : ℂ → ℂ := fun t ↦ evalJones (twoStrand (2 * (r : ℤ) + 1)) t
  let JB : ℂ → ℂ := fun t ↦ evalJones (twoStrand (-(2 * (r : ℤ) + 1))) t
  let g : ℂ → ℝ := fun t ↦ -Real.log ‖JA t‖ / Real.log ‖JB t‖
  have hlog_c : ∀ {β : MarkovBraid} {t : ℂ}, t ≠ 0 → evalJones β t ≠ 0 →
      ContinuousAt (fun z ↦ Real.log ‖evalJones β z‖) t := fun {β t} ht hne ↦
    ContinuousAt.comp (g := Real.log) (f := fun z ↦ ‖evalJones β z‖)
      (Real.continuousAt_log (norm_ne_zero_iff.mpr hne))
      (analyticOnNhd_evalJones β t ht).continuousAt.norm
  have hJA_c : ContinuousAt JA t₁ := (analyticOnNhd_evalJones _ t₁ ht₁0).continuousAt
  have hJB_c : ContinuousAt JB t₁ := (analyticOnNhd_evalJones _ t₁ ht₁0).continuousAt
  have hev_ball : ∀ᶠ t in 𝓝 t₁, t ≠ 0 ∧ JA t ≠ 0 ∧ JB t ≠ 0 ∧ 0 < (JA t / JA t₁).re ∧
      0 < (JB t / JB t₁).re ∧ Real.log ‖JB t‖ ≠ 0 ∧ 0 < g t := by
    filter_upwards [isOpen_compl_singleton.mem_nhds ht₁0, hJA_c.eventually_ne hA1_ne,
      hJB_c.eventually_ne hB1_ne,
      (Complex.continuous_re.continuousAt.comp (hJA_c.div_const (JA t₁))).eventually
        (lt_mem_nhds (show (0 : ℝ) < (JA t₁ / JA t₁).re by rw [div_self hA1_ne]; norm_num)),
      (Complex.continuous_re.continuousAt.comp (hJB_c.div_const (JB t₁))).eventually
        (lt_mem_nhds (show (0 : ℝ) < (JB t₁ / JB t₁).re by rw [div_self hB1_ne]; norm_num)),
      (hlog_c ht₁0 hB1_ne).eventually_ne hlogB1_ne,
      ((hlog_c ht₁0 hA1_ne).neg.div (hlog_c ht₁0 hB1_ne) hlogB1_ne).eventually
        (lt_mem_nhds hg1_pos)] with t p1 p2 p3 p4 p5 p6 p7
    exact ⟨p1, p2, p3, p4, p5, p6, p7⟩
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev_ball
  set δ : ℝ := min δ₀ (ε₁ / 2); have hδ_pos : 0 < δ := lt_min hδ₀_pos (half_pos hε₁)
  have hball_prop : ∀ t ∈ Metric.ball t₁ δ, t ≠ 0 ∧ JA t ≠ 0 ∧ JB t ≠ 0 ∧ 0 < (JA t / JA t₁).re ∧
      0 < (JB t / JB t₁).re ∧ Real.log ‖JB t‖ ≠ 0 ∧ 0 < g t := fun t ht ↦
    hδ₀ (lt_of_lt_of_le (Metric.mem_ball.mp ht) (min_le_left _ _))
  obtain ⟨t_a, hta, t_b, htb, hne_ab⟩ := log_ratio_not_const_on_ball r hr hδ_pos hball_prop
  obtain ⟨u, hu, v, hv, hguv⟩ : ∃ u ∈ Metric.ball t₁ δ, ∃ v ∈ Metric.ball t₁ δ, g u < g v :=
    (lt_or_gt_of_ne hne_ab).elim (fun h ↦ ⟨t_a, hta, t_b, htb, h⟩) (fun h ↦ ⟨t_b, htb, t_a, hta, h⟩)
  obtain ⟨q_rat, hq_lo, hq_hi⟩ := exists_rat_btwn hguv
  have hq_pos : (0 : ℚ) < q_rat := by exact_mod_cast (lt_trans (hball_prop u hu).2.2.2.2.2.2 hq_lo)
  set p : ℕ := q_rat.den; set q : ℕ := q_rat.num.toNat
  have hp : 1 ≤ p := q_rat.pos; have hq : 1 ≤ q := by have := Rat.num_pos.mpr hq_pos; omega
  have hq_rat_eq : (q_rat : ℝ) = (q : ℝ) / (p : ℝ) := by
    rw [Rat.cast_def, show (q : ℝ) = (q_rat.num : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg (Rat.num_pos.mpr hq_pos).le]
  have hg_contOn : ContinuousOn g (Metric.ball t₁ δ) := fun t ht ↦
    ((hlog_c (hball_prop t ht).1 (hball_prop t ht).2.1).neg.div
      (hlog_c (hball_prop t ht).1 (hball_prop t ht).2.2.1)
      (hball_prop t ht).2.2.2.2.2.1).continuousWithinAt
  obtain ⟨t_star, ht_star_ball, hg_star⟩ :=
    (convex_ball t₁ δ).isPreconnected.intermediate_value hu hv hg_contOn ⟨hq_lo.le, hq_hi.le⟩
  have hlog_M : ∀ w ∈ Metric.ball t₁ δ, Real.log ‖evalJones (torusSumKnot r p q) w‖ =
      (p : ℝ) * Real.log ‖JA w‖ + (q : ℝ) * Real.log ‖JB w‖ := fun w hw ↦ by
    have hw_p := hball_prop w hw
    rw [evalJones_torusSumKnot r p q hw_p.1, norm_mul, norm_pow, norm_pow,
      Real.log_mul (pow_pos (norm_pos_iff.mpr hw_p.2.1) p).ne'
        (pow_pos (norm_pos_iff.mpr hw_p.2.2.1) q).ne', Real.log_pow, Real.log_pow]
  have ht_star_prop := hball_prop t_star ht_star_ball
  have hnorm_star : ‖evalJones (torusSumKnot r p q) t_star‖ = 1 := by
    have hlog0 : Real.log ‖evalJones (torusSumKnot r p q) t_star‖ = 0 := by
      rw [hlog_M t_star ht_star_ball]
      have := (div_eq_div_iff ht_star_prop.2.2.2.2.2.1
        (Nat.cast_ne_zero.mpr (by omega : p ≠ 0))).mp (hq_rat_eq ▸ hg_star); linarith
    have hpos : 0 < ‖evalJones (torusSumKnot r p q) t_star‖ := by
      rw [evalJones_torusSumKnot r p q ht_star_prop.1, norm_mul, norm_pow, norm_pow]
      exact mul_pos (pow_pos (norm_pos_iff.mpr ht_star_prop.2.1) p)
        (pow_pos (norm_pos_iff.mpr ht_star_prop.2.2.1) q)
    exact (Real.log_eq_zero.mp hlog0).resolve_left hpos.ne' |>.resolve_right (by linarith)
  have hf1 := evalJones_one_of_isKnot (isKnot_torusSumKnot r p q)
  have hfu_ne : evalJones (torusSumKnot r p q) u ≠ 1 := fun h ↦ by
    have hlog0 : (p : ℝ) * Real.log ‖JA u‖ + (q : ℝ) * Real.log ‖JB u‖ = 0 := by
      rw [← hlog_M u hu, h, norm_one, Real.log_one]
    have hgu : g u = (q_rat : ℝ) := by
      rw [hq_rat_eq]; change -Real.log ‖JA u‖ / Real.log ‖JB u‖ = (q : ℝ) / (p : ℝ)
      rw [div_eq_div_iff (hball_prop u hu).2.2.2.2.2.1 (Nat.cast_ne_zero.mpr (by omega : p ≠ 0))]
      linarith
    linarith
  have hnp : ∀ c : ℂ,
      (∃ z ∈ ({(0 : ℂ)}ᶜ : Set ℂ), evalJones (torusSumKnot r p q) z ≠ c * 1) ∧
      (∃ z ∈ ({(0 : ℂ)}ᶜ : Set ℂ), (1 : ℂ) ≠ c * evalJones (torusSumKnot r p q) z) := fun c ↦ by
    by_cases hc : c = 1
    · exact ⟨⟨u, (hball_prop u hu).1, by simpa [hc] using hfu_ne⟩,
        ⟨u, (hball_prop u hu).1, by simpa [hc] using hfu_ne.symm⟩⟩
    · exact ⟨⟨1, one_ne_zero, by simpa [hf1] using Ne.symm hc⟩,
        ⟨1, one_ne_zero, by simpa [hf1] using Ne.symm hc⟩⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (PaperLib.Complex.berahaKahaneWeiss_two_term
    isOpen_compl_singleton isConnected_compl_zero (analyticOnNhd_const (v := (1 : ℂ)))
    (analyticOnNhd_const (v := (-1 : ℂ))) (analyticOnNhd_evalJones (torusSumKnot r p q))
    (analyticOnNhd_const (v := (1 : ℂ))) ⟨1, one_ne_zero, one_ne_zero⟩
    ⟨1, one_ne_zero, neg_ne_zero.mpr one_ne_zero⟩ hnp ht_star_prop.1
    (by simpa only [norm_one] using hnorm_star) (half_pos hε₁))
  obtain ⟨z, ⟨hz0, hz_ball⟩, hz_eq⟩ := hN (max N 1) (le_max_left N 1)
  obtain ⟨m, hm1, hm_eq⟩ := exists_index_planeDensityFamily hr hp hq (le_max_right N 1)
  refine ⟨z, ?_, hz0, m, hm1, ?_⟩
  · have h1 := Metric.mem_ball.mp hz_ball
    have h2 := lt_of_lt_of_le (Metric.mem_ball.mp ht_star_ball) (min_le_right _ _)
    rw [Metric.mem_ball]; simp only [ε₁] at h1 h2 ht₁_dist
    linarith [dist_triangle z t_star t₀, dist_triangle t_star t₁ t₀]
  · rw [hm_eq, evalJones_connectedSumPow (isKnot_torusSumKnot r p q) (max N 1) hz0]
    simp only [one_mul, one_pow, neg_mul] at hz_eq; linear_combination hz_eq

private lemma evalLaurent_sum {α : Type*} (s : Finset α) (f : α → ℤ[T;T⁻¹]) (t : ℂ) :
    evalLaurent (∑ i ∈ s, f i) t = ∑ i ∈ s, evalLaurent (f i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih => rw [Finset.sum_insert has, evalLaurent_add, ih, Finset.sum_insert has]

private lemma jonesPoly_twoStrand_odd (r : ℕ) :
    jonesPoly (twoStrand (2 * (r : ℤ) + 1)) =
      T (r : ℤ) + ∑ j ∈ Finset.range r,
        (T ((r : ℤ) + 2 * (j : ℤ) + 2) - T ((r : ℤ) + 2 * (j : ℤ) + 3)) := by
  apply TauCeti.eval₂_C_genericUnit_sq_injective
  rw [jonesPoly_def, (isKnot_twoStrand_odd r).eval₂_sq_halfExponentCompress,
    jonesPolynomial_twoStrand_odd r, map_add, eval₂_sq_T_int, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_sub, eval₂_sq_T_int, eval₂_sq_T_int]
  congr 2 <;> ring

/-- Evaluation of the compressed Jones polynomial of `T(2, 2r + 1)` at `t = -1`:
`J_{T(2, 2r+1)}(-1) = (-1)^r * (2r + 1)`. -/
theorem evalJones_twoStrand_odd_neg_one (r : ℕ) :
    evalJones (twoStrand (2 * (r : ℤ) + 1)) (-1) = (-1 : ℂ) ^ r * (2 * (r : ℂ) + 1) := by
  rw [evalJones_def, jonesPoly_twoStrand_odd r, evalLaurent_add, evalLaurent_T, evalLaurent_sum,
    zpow_natCast]
  have hterm : ∀ j ∈ Finset.range r,
      evalLaurent (T ((r : ℤ) + 2 * (j : ℤ) + 2) - T ((r : ℤ) + 2 * (j : ℤ) + 3)) (-1) =
        2 * (-1 : ℂ) ^ r := fun j _ ↦ by
    have hev : (-1 : ℂ) ^ (2 * (j + 1)) = 1 :=
      (show Even (2 * (j + 1)) from ⟨j + 1, by omega⟩).neg_one_pow
    rw [evalLaurent_sub, evalLaurent_T, evalLaurent_T,
      show (r : ℤ) + 2 * (j : ℤ) + 2 = ((r + 2 * (j + 1) : ℕ) : ℤ) by push_cast; ring,
      show (r : ℤ) + 2 * (j : ℤ) + 3 = ((r + 2 * (j + 1) + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast, pow_add, pow_add, pow_add, hev]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

/-- For every `m ≥ 1`, `planeDensityFamily m` has `‖J_{L_m}(-1)‖ > 1`. -/
theorem norm_evalJones_planeDensityFamily_neg_one_gt_one {m : ℕ} (hm : 1 ≤ m) :
    1 < ‖evalJones (planeDensityFamily m) (-1)‖ := by
  cases m with
  | zero => omega
  | succ k =>
    rw [planeDensityFamily_succ]
    set a := Nat.unpair k; set b := Nat.unpair a.1; set c := Nat.unpair a.2
    have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
    rw [evalJones_connectedSumPow (isKnot_torusSumKnot _ _ _) _ hneg1,
      evalJones_torusSumKnot _ _ _ hneg1, evalJones_twoStrand_neg_odd _ hneg1, inv_neg, inv_one,
      evalJones_twoStrand_odd_neg_one, norm_pow, norm_mul, norm_pow, norm_pow, norm_mul, norm_pow,
      norm_neg, norm_one, one_pow, one_mul,
      show (2 * ((b.1 + 1 : ℕ) : ℂ) + 1 : ℂ) = ((2 * ((b.1 + 1 : ℕ) : ℝ) + 1 : ℝ) : ℂ) by
        push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbase : (1 : ℝ) < 2 * ((b.1 + 1 : ℕ) : ℝ) + 1 := by
      have : (1 : ℝ) ≤ ((b.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos b.1
      linarith
    exact one_lt_pow₀ (one_lt_mul (one_lt_pow₀ hbase (Nat.succ_ne_zero _)).le
      (one_lt_pow₀ hbase (Nat.succ_ne_zero _))) (Nat.succ_ne_zero _)

/-- Every positive-index member of `planeDensityFamily` has non-constantly-`1` Jones polynomial. -/
theorem jonesPoly_planeDensityFamily_ne_one {m : ℕ} (hm : 1 ≤ m) :
    jonesPoly (planeDensityFamily m) ≠ 1 := fun h ↦ by
  have hgt := norm_evalJones_planeDensityFamily_neg_one_gt_one hm
  rw [evalJones_def, h, evalLaurent_one, norm_one] at hgt
  exact lt_irrefl 1 hgt

/-- Every positive-index member of `planeDensityFamily` is a nontrivial knot. -/
theorem not_markovEquiv_planeDensityFamily_unknot {m : ℕ} (hm : 1 ≤ m) :
    ¬ MarkovEquiv (planeDensityFamily m) ⟨0, 1⟩ := fun heq ↦
  jonesPoly_planeDensityFamily_ne_one hm (by
    rw [jonesPoly_def, heq.jonesPolynomial_eq, jonesPolynomial_one_strand,
      TauCeti.halfExponentCompress_one])

/-- There exists a family of nontrivial knots `{L_n}_{n ≥ 1}` with `J_{L_n} ≠ 1` whose Jones
polynomial unity values are dense in `ℂ`. -/
theorem exists_family_knots_dense_jones_unity :
    ∃ L : ℕ → MarkovBraid,
      (∀ n, (L n).IsKnot) ∧
      (∀ n, 1 ≤ n → ¬ MarkovEquiv (L n) ⟨0, 1⟩ ∧ jonesPoly (L n) ≠ 1) ∧
      Dense {t : ℂ | t ≠ 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ evalJones (L n) t = 1} :=
  ⟨planeDensityFamily, isKnot_planeDensityFamily,
    fun _ hn ↦ ⟨not_markovEquiv_planeDensityFamily_unknot hn,
      jonesPoly_planeDensityFamily_ne_one hn⟩,
    dense_planeDensityFamily_unity⟩

/-- There exists a family of nontrivial odd-component links `{L_n}_{n ≥ 1}` with `J_{L_n} ≠ 1`
whose Jones polynomial unity values are dense in `ℂ`. -/
theorem exists_family_links_dense_jones_unity :
    ∃ L : ℕ → MarkovBraid,
      (∀ n, 1 ≤ n → Odd (L n).componentCount ∧ ¬ MarkovEquiv (L n) ⟨0, 1⟩ ∧
        jonesPoly (L n) ≠ 1) ∧
      Dense {t : ℂ | t ≠ 0 ∧ ∃ n : ℕ, 1 ≤ n ∧ evalJones (L n) t = 1} :=
  ⟨planeDensityFamily,
    fun n hn ↦ ⟨by
      have hc : (planeDensityFamily n).componentCount = 1 :=
        (isKnot_iff _).mp (isKnot_planeDensityFamily n)
      rw [hc]; exact odd_one,
      not_markovEquiv_planeDensityFamily_unknot hn,
      jonesPoly_planeDensityFamily_ne_one hn⟩,
    dense_planeDensityFamily_unity⟩

end Papers.arxiv_2603_14585
