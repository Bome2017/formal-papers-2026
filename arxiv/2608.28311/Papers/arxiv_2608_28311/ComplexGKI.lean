module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng-Hong Lai, Jen-Chi Lee, Yi Yang,
   "Scattering Equations as the lowest order K-identities in the calculation of Stringy Scaling
   of Hard String Scattering Amplitudes", arXiv:2608.28311 (v2),
   https://arxiv.org/abs/2608.28311v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_28311/README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2608_28311.Defs
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Worldsheet Generating Functions and Generalized K-Identities

Formalizes Section 5 of `arXiv:2608.28311v2` (`DK_identity_fixed__1_.tex`, lines 461–626) under
standard Lean axioms: worldsheet identity for `K(z)^2` (`kFun_sq_eq`), Taylor/Laurent series and
remainder bounds for `K(z)` (`hasSum_kFun_laurent`, `kFun_laurent_five_term`, `norm_kRegRem_le`),
`gkiLHS` and Laurent series of `K(z)^2` and `G(z)` (`iteratedDeriv_bilin_kReg_eq`,
`hasSum_kFun_sq_laurent`, `hasSum_gFun_laurent`), and off-shell/on-shell generalized K-identities
(`offShell_gki`, `offShell_gki_analytic`, `onShell_gki`, `m = 0, 1, 2`, and pole extraction).
-/

public section

namespace Papers.arxiv_2608_28311

open scoped Topology NNReal

section Helpers

private lemma bilin_sum_smul_right {𝕜 V ι : Type*} [CommRing 𝕜] [AddCommGroup V] [Module 𝕜 V]
    (B : LinearMap.BilinForm 𝕜 V) (v : V) (s : Finset ι) (c : ι → 𝕜) (w : ι → V) :
    B v (∑ i ∈ s, c i • w i) = ∑ i ∈ s, c i * B v (w i) := by
  simp only [map_sum, LinearMap.map_smul, smul_eq_mul]

private lemma bilin_sum_smul_sum_smul {𝕜 V ι₁ ι₂ : Type*} [CommRing 𝕜] [AddCommGroup V]
    [Module 𝕜 V] (B : LinearMap.BilinForm 𝕜 V) (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (c₁ : ι₁ → 𝕜) (c₂ : ι₂ → 𝕜) (v₁ : ι₁ → V) (v₂ : ι₂ → V) :
    B (∑ i ∈ s₁, c₁ i • v₁ i) (∑ j ∈ s₂, c₂ j • v₂ j) =
      ∑ i ∈ s₁, ∑ j ∈ s₂, B (v₁ i) (v₂ j) * (c₁ i * c₂ j) := by
  simp_rw [map_sum, LinearMap.sum_apply, LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inv_fac_mul_bilin_dkVecIter {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {n : ℕ} (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V)
    (z : Fin n → 𝕜) (i : Fin n) (a b : ℕ) :
    (1 / ((a.factorial : 𝕜) * (b.factorial : 𝕜))) *
        B (dkVecIter a k z i) (dkVecIter b k z i) =
      ∑ p with p ≠ i, ∑ q with q ≠ i, (-1 : 𝕜) ^ (a + b) * B (k p) (k q) *
        ((z i - z p) ^ (a + 1) * (z i - z q) ^ (b + 1))⁻¹ := by
  rw [dkVecIter_def, dkVecIter_def, LinearMap.map_smul₂, LinearMap.map_smul, smul_eq_mul,
    smul_eq_mul, bilin_sum_smul_sum_smul]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [pow_add (-1 : 𝕜), mul_inv]
  field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a),
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)]

private lemma bilin_pole_add_kReg {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (k : Fin n → V) (z : Fin n → 𝕜)
    (i : Fin n) (w : 𝕜) :
    B (kFun k z w) (kFun k z w) = B (k i) (k i) / (w - z i) ^ 2 +
      2 * (w - z i)⁻¹ * B (k i) (kReg k z i w) + B (kReg k z i w) (kReg k z i w) := by
  rw [kFun_eq_pole_add_kReg k z i w]
  simp_rw [map_add, LinearMap.add_apply, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul,
    hB.eq (kReg k z i w) (k i), div_eq_mul_inv, sq, mul_inv]; ring

private lemma neg_one_pow_div_sub {𝕜 : Type*} [Field 𝕜] (a b : 𝕜) (m : ℕ) :
    (-1 : 𝕜) ^ m / (a - b) ^ (m + 1) = -((b - a) ^ (m + 1))⁻¹ := by
  rw [show (a - b) ^ (m + 1) = (-1 : 𝕜) ^ (m + 1) * (b - a) ^ (m + 1) by
    rw [← mul_pow, neg_one_mul, neg_sub], pow_succ (-1 : 𝕜) m]
  field_simp [pow_ne_zero m (by norm_num : (-1 : 𝕜) ≠ 0)]

private lemma sum_sum_sum_range_comm {α R : Type*} [AddCommMonoid R] (S : Finset α) (m : ℕ)
    (F : α → α → ℕ → R) : (∑ p ∈ S, ∑ q ∈ S, ∑ a ∈ Finset.range m, F p q a) =
      ∑ a ∈ Finset.range m, ∑ p ∈ S, ∑ q ∈ S, F p q a :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

private lemma analyticAt_finset_sum {𝕜 α E F : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (s : Finset α) {f : α → E → F} {x : E} (hf : ∀ a ∈ s, AnalyticAt 𝕜 (f a) x) :
    AnalyticAt 𝕜 (fun w ↦ ∑ a ∈ s, f a w) x := by
  rw [show (fun w ↦ ∑ a ∈ s, f a w) = ∑ a ∈ s, f a from by ext w; simp]
  exact Finset.analyticAt_sum s hf

private lemma exists_min_pole_dist {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z)
    (i : Fin n) : ∃ r : ℝ, 0 < r ∧ ∀ j ≠ i, r ≤ ‖z i - z j‖ := by
  by_cases hne : (Finset.univ.filter (· ≠ i)).Nonempty
  · exact ⟨(Finset.univ.filter (· ≠ i)).inf' hne (fun j ↦ ‖z i - z j‖),
      (Finset.lt_inf'_iff hne).mpr fun j hj ↦
        norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne (Finset.mem_filter.mp hj).2.symm)),
      fun j hj ↦ Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  · exact ⟨1, zero_lt_one, fun j hj ↦
      False.elim (hne ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)⟩

private lemma ofScalars_eq_zero_of_hasSum_nhdsNE {c : ℕ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hc : ∀ w, w ≠ z₀ → ‖w - z₀‖ < r → HasSum (fun m ↦ (w - z₀) ^ m * c m) 0) : c = 0 := by
  let r₀ : ℝ := r / 2; have hr₀ : 0 < r₀ := by positivity
  let p := FormalMultilinearSeries.ofScalars ℂ c; let rnn : ℝ≥0 := ⟨r₀, hr₀.le⟩
  have hs : Summable fun m ↦ (r₀ : ℂ) ^ m * c m := by
    simpa [add_sub_cancel_left] using (hc (z₀ + r₀) (by simp [hr₀.ne']) (by
      rw [add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg hr₀.le]
      exact half_lt_self hr)).summable
  obtain ⟨C, hC⟩ := hs.tendsto_atTop_zero.norm.bddAbove_range
  have hrad : 0 < p.radius := lt_of_lt_of_le (ENNReal.coe_pos.mpr hr₀)
    (p.le_radius_of_bound (r := rnn) C fun m ↦ by
      rw [FormalMultilinearSeries.ofScalars_norm, show ‖c m‖ * (rnn : ℝ) ^ m =
        ‖(r₀ : ℂ) ^ m * c m‖ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr₀.le, mul_comm]; rfl]
      exact hC ⟨m, rfl⟩)
  let g : ℂ → ℂ := fun w ↦ p.sum (w - z₀)
  have hg : HasFPowerSeriesAt g p z₀ := by
    simpa [zero_add] using ((p.hasFPowerSeriesOnBall hrad).comp_sub z₀).hasFPowerSeriesAt
  have h0 : ∀ w, w ≠ z₀ → ‖w - z₀‖ < r → g w = 0 := fun w hwi hw ↦ by
    simpa [g, p, FormalMultilinearSeries.sum, FormalMultilinearSeries.ofScalars_apply_eq,
      mul_comm] using (hc w hwi hw).tsum_eq
  have hnhdsNE : g =ᶠ[𝓝[≠] z₀] (0 : ℂ → ℂ) := Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨Metric.ball z₀ r \ {z₀}, sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds z₀ hr) _,
      fun w hw ↦ h0 w hw.2 (by simpa [Metric.mem_ball, dist_eq_norm] using hw.1)⟩
  have hg0 : g z₀ = 0 := tendsto_nhds_unique
    (hg.analyticAt.continuousAt.continuousWithinAt.tendsto.congr' hnhdsNE) tendsto_const_nhds
  have hnhds : g =ᶠ[𝓝 z₀] (0 : ℂ → ℂ) := Filter.eventually_of_mem (Metric.ball_mem_nhds z₀ hr)
    fun w hw ↦ if hwi : w = z₀ then hwi ▸ hg0 else
      h0 w hwi (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  ext m; simpa [p, FormalMultilinearSeries.ofScalars_apply_eq] using
    DFunLike.congr_fun (congrFun (hg.eq_zero_of_eventually hnhds) m) (fun _ ↦ 1)

private lemma analyticAt_inv_sub_pow_mul {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z)
    (i : Fin n) (m : ℕ) {j : Fin n} (hj : j ≠ i) :
    AnalyticAt ℂ (fun w : ℂ ↦ ((z i - z j) ^ m * (w - z j))⁻¹) (z i) :=
  (analyticAt_const.mul (analyticAt_id.sub analyticAt_const)).inv (mul_ne_zero
    (pow_ne_zero m (sub_ne_zero.mpr (hz.ne hj.symm))) (sub_ne_zero.mpr (hz.ne hj.symm)))

end Helpers

section WorldsheetKFunSq

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ}

/-- Worldsheet identity for `K(w) · K(w)` for symmetric `B`, injective `z`, and `w ∉ range z`. -/
theorem kFun_sq_eq {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (k : Fin n → V)
    {z : Fin n → 𝕜} (hz : Function.Injective z) {w : 𝕜} (hw : ∀ i, w ≠ z i) :
    B (kFun k z w) (kFun k z w) = (∑ i, B (k i) (k i) / (w - z i) ^ 2) + gFun B k z w := by
  let T (i j : Fin n) := if j = i then 0 else B (k i) (k j) / ((z i - z j) * (w - z i))
  have hk_expand : B (kFun k z w) (kFun k z w) =
      (∑ i, ∑ j, if j = i then B (k i) (k i) / (w - z i) ^ 2 else 0) +
        ((∑ i, ∑ j, T i j) + ∑ i, ∑ j, T j i) := by
    simp only [kFun_def]; rw [bilin_sum_smul_sum_smul]; simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; simp [T, div_eq_mul_inv, sq]
    · have := sub_ne_zero.mpr (hz.ne (Ne.symm hji)); have := sub_ne_zero.mpr (hw i)
      have := sub_ne_zero.mpr (hw j)
      simp only [T, hji, Ne.symm hji, ↓reduceIte, hB.eq (k j) (k i),
        show z j - z i = -(z i - z j) by ring]; field_simp; ring
  have hg : (∑ i, ∑ j, T i j) + ∑ i, ∑ j, T j i = gFun B k z w := by
    rw [Finset.sum_comm (f := fun i j ↦ T j i), ← Finset.sum_add_distrib, gFun_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, scatteringEq_eq_sum_sub, Finset.mul_sum, Finset.sum_div,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hji : j = i
    · simp [T, hji]
    · have := sub_ne_zero.mpr (hz.ne (Ne.symm hji)); have := sub_ne_zero.mpr (hw i)
      simp only [T, hji, ↓reduceIte, ne_eq, not_false_eq_true, mandelstam_apply]; field_simp; ring
  rw [hk_expand, hg]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp

/-- In the hard-scattering limit (`B (k i) (k i) = 0`), `K(w) · K(w)` reduces to `G(w)`. -/
theorem kFun_sq_eq_gFun_of_null {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ i, B (k i) (k i) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z) {w : 𝕜}
    (hw : ∀ i, w ≠ z i) : B (kFun k z w) (kFun k z w) = gFun B k z w := by
  rw [kFun_sq_eq hB k hz hw]; simp [hk]

end WorldsheetKFunSq

section KFunLaurent

private theorem iteratedDeriv_inv_sub {𝕜 : Type*} [NontriviallyNormedField 𝕜] (a t : 𝕜) (r : ℕ) :
    iteratedDeriv r (fun w : 𝕜 ↦ (w - a)⁻¹) t =
      (-1 : 𝕜) ^ r * (r.factorial : 𝕜) * ((t - a) ^ (r + 1))⁻¹ := by
  have h := congrFun (iter_deriv_inv_linear_sub r (1 : 𝕜) a) t
  simp only [one_mul, one_pow, mul_one] at h
  rw [iteratedDeriv_eq_iterate, h, show (-1 - (r : ℤ)) = -((r + 1 : ℕ) : ℤ) by omega,
    zpow_neg, zpow_natCast]

private lemma inv_sub_hasSum_and_summable_norm {a ω : ℂ} (hω : ‖ω‖ < ‖a‖) :
    HasSum (fun r : ℕ ↦ (-1 : ℂ) ^ r * ω ^ r / a ^ (r + 1)) (a + ω)⁻¹ ∧
      Summable (fun r : ℕ ↦ ‖(-1 : ℂ) ^ r * ω ^ r / a ^ (r + 1)‖) := by
  have ha0 : a ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg ω) hω)
  have hξ : ‖-ω / a‖ < 1 := by
    rw [norm_div, norm_neg]; exact (div_lt_one (norm_pos_iff.mpr ha0)).2 hω
  have haw : a + ω ≠ 0 := fun h ↦ by
    have : -ω / a = 1 := by field_simp [ha0]; linear_combination -h
    rw [this, norm_one] at hξ; exact lt_irrefl _ hξ
  have hgeom := (hasSum_geometric_of_norm_lt_one hξ).mul_left a⁻¹
  rw [show a⁻¹ * (1 - -ω / a)⁻¹ = (a + ω)⁻¹ by field_simp [ha0, haw]; ring] at hgeom
  refine ⟨hgeom.congr_fun fun r ↦ ?_, ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg ω)
    (norm_nonneg a)) ((div_lt_one (norm_pos_iff.mpr ha0)).2 hω)).mul_left ‖a‖⁻¹).congr fun r ↦
    by simp [norm_pow, pow_succ', inv_mul_eq_div]; ring⟩
  rw [div_pow, neg_pow, div_eq_mul_inv, pow_succ', mul_inv]; ring

private lemma pole_inv_hasSum {n : ℕ} (z : Fin n → ℂ) {i j : Fin n} {w : ℂ}
    (hw : ‖w - z i‖ < ‖z i - z j‖) :
    HasSum (fun r : ℕ ↦ (-1 : ℂ) ^ r * (w - z i) ^ r / (z i - z j) ^ (r + 1)) (w - z j)⁻¹ ∧
      Summable (fun r : ℕ ↦ ‖(-1 : ℂ) ^ r * (w - z i) ^ r / (z i - z j) ^ (r + 1)‖) := by
  simpa [sub_add_sub_cancel'] using inv_sub_hasSum_and_summable_norm hw

private lemma smul_dkVecIter_eq_sum {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup V]
    [Module 𝕜 V] {n : ℕ} (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n) (ω : 𝕜) (r : ℕ) :
    (ω ^ r / (r.factorial : 𝕜)) • dkVecIter r k z i =
      ∑ j with j ≠ i, ((-1 : 𝕜) ^ r * ω ^ r / (z i - z j) ^ (r + 1)) • k j := by
  rw [dkVecIter_def, smul_smul, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]; congr 1; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]

section KFunLaurentField

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ}

/-- Evaluating `kVec` with coordinate `i` replaced by `t` agrees with `kReg k z i t`. -/
theorem kVec_update_eq_kReg (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n) (t : 𝕜) :
    kVec k (Function.update z i t) i = kReg k z i t := by
  rw [kVec_eq_sum_sub, kReg_def]
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]

/-- Higher coordinate derivative `dkVecIter` with coordinate `i` updated to `t`. -/
theorem dkVecIter_update_eq (r : ℕ) (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n) (t : 𝕜) :
    dkVecIter r k (Function.update z i t) i =
      ((-1 : 𝕜) ^ r * (r.factorial : 𝕜)) • ∑ j with j ≠ i, ((t - z j) ^ (r + 1))⁻¹ • k j := by
  rw [dkVecIter_def]; congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]

/-- Explicit algebraic Taylor remainder for `kReg k z i` at order `m`. -/
def kRegRem (m : ℕ) (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n) (w : 𝕜) : V :=
  (-1 : 𝕜) ^ m • ∑ j with j ≠ i, ((z i - z j) ^ m * (w - z j))⁻¹ • k j

/-- Definitional equation for `kRegRem`. -/
theorem kRegRem_def (m : ℕ) (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n) (w : 𝕜) :
    kRegRem m k z i w =
      (-1 : 𝕜) ^ m • ∑ j with j ≠ i, ((z i - z j) ^ m * (w - z j))⁻¹ • k j := by rw [kRegRem]

/-- Finite Taylor expansion of `kReg k z i w` with explicit remainder `kRegRem m k z i w`. -/
theorem kReg_eq_sum_taylor_add_rem [CharZero 𝕜] (m : ℕ) (k : Fin n → V) {z : Fin n → 𝕜}
    (hz : Function.Injective z) (i : Fin n) {w : 𝕜} (hw : ∀ j ≠ i, w ≠ z j) :
    kReg k z i w =
      (∑ r ∈ Finset.range m, ((w - z i) ^ r / (r.factorial : 𝕜)) • dkVecIter r k z i) +
        (w - z i) ^ m • kRegRem m k z i w := by
  simp_rw [smul_dkVecIter_eq_sum]
  rw [Finset.sum_comm, kRegRem_def, smul_smul, Finset.smul_sum, ← Finset.sum_add_distrib,
    kReg_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hji : j ≠ i := (Finset.mem_filter.mp hj).2
  have ha := sub_ne_zero.mpr (hz.ne hji.symm); have haw := sub_ne_zero.mpr (hw j hji)
  rw [← Finset.sum_smul, smul_smul, ← add_smul]; congr 1
  by_cases hω : w - z i = 0
  · rcases m with _ | m <;> simp [sub_eq_zero.mp hω, Finset.sum_range_succ']
  · have hq : -(w - z i) / (z i - z j) ≠ 1 := fun h ↦ haw (by
      have := (div_eq_one_iff_eq ha).mp h; linear_combination -this)
    have hmul : (∑ r ∈ Finset.range m, (-1 : 𝕜) ^ r * (w - z i) ^ r / (z i - z j) ^ (r + 1)) =
        (z i - z j)⁻¹ * ∑ r ∈ Finset.range m, (-(w - z i) / (z i - z j)) ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [div_pow, neg_pow, pow_succ', div_eq_mul_inv, mul_inv,
        show (-(w - z i)) ^ r = (-1 : 𝕜) ^ r * (w - z i) ^ r by rw [← mul_pow, neg_one_mul]]; ring
    rw [hmul, geom_sum_eq hq m, show -(w - z i) / (z i - z j) - 1 = -(w - z j) / (z i - z j) by
      field_simp [ha]; ring, div_pow, neg_pow]; field_simp [ha, haw]; ring

/-- Five-term Laurent expansion of `K(w)` around `z i` with 4th-order remainder `kRegRem 4`. -/
theorem kFun_laurent_five_term [CharZero 𝕜] (k : Fin n → V) {z : Fin n → 𝕜}
    (hz : Function.Injective z) (i : Fin n) {w : 𝕜} (hw : ∀ j ≠ i, w ≠ z j) :
    kFun k z w = (w - z i)⁻¹ • k i + kVec k z i + (w - z i) • dkVec k z i +
      ((w - z i) ^ 2 / 2) • dkVecIter 2 k z i + ((w - z i) ^ 3 / 6) • dkVecIter 3 k z i +
      (w - z i) ^ 4 • kRegRem 4 k z i w := by
  rw [kFun_eq_pole_add_kReg, kReg_eq_sum_taylor_add_rem 4 k hz i hw]
  simp [Finset.sum_range_succ, dkVecIter_zero, dkVecIter_one, Nat.factorial_succ]; abel

end KFunLaurentField

section KFunLaurentNormed

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  {n : ℕ}

/-- Iterated derivative of `kReg k z i` at any point avoiding the other poles `z j` (`j ≠ i`). -/
theorem iteratedDeriv_kReg_eq (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n) {t : 𝕜}
    (ht : ∀ j ≠ i, t ≠ z j) (r : ℕ) :
    iteratedDeriv r (kReg k z i) t = dkVecIter r k (Function.update z i t) i := by
  rw [show kReg k z i = fun w ↦ ∑ j with j ≠ i, (w - z j)⁻¹ • k j from funext (kReg_def k z i),
    iteratedDeriv_fun_sum]
  · rw [dkVecIter_update_eq, Finset.smul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hcd : ContDiffAt 𝕜 r (fun w : 𝕜 ↦ (w - z j)⁻¹) t := (contDiffAt_id.sub
      contDiffAt_const).inv (sub_ne_zero.mpr (ht j (Finset.mem_filter.mp hj).2))
    rw [iteratedDeriv_smul_const hcd, iteratedDeriv_inv_sub, smul_smul]
  · exact fun j hj ↦ ((contDiffAt_id.sub contDiffAt_const).inv
      (sub_ne_zero.mpr (ht j (Finset.mem_filter.mp hj).2))).smul contDiffAt_const

/-- Iterated derivative of `kReg k z i` at `z i` equals `dkVecIter r k z i`. -/
theorem iteratedDeriv_kReg_at_pole (k : Fin n → V) {z : Fin n → 𝕜} (hz : Function.Injective z)
    (i : Fin n) (r : ℕ) : iteratedDeriv r (kReg k z i) (z i) = dkVecIter r k z i := by
  rw [iteratedDeriv_kReg_eq k z i (fun j hji ↦ hz.ne hji.symm) r, Function.update_eq_self]

/-- Iterated derivative of `t ↦ kVec k (Function.update z i t) i` at `z i`. -/
theorem iteratedDeriv_kVec_update (k : Fin n → V) {z : Fin n → 𝕜} (hz : Function.Injective z)
    (i : Fin n) (r : ℕ) :
    iteratedDeriv r (fun t ↦ kVec k (Function.update z i t) i) (z i) = dkVecIter r k z i := by
  rw [show (fun t ↦ kVec k (Function.update z i t) i) = kReg k z i from
    funext (kVec_update_eq_kReg k z i), iteratedDeriv_kReg_at_pole k hz i r]

/-- Analyticity of the regular part `kReg k z i` at `z i`. -/
theorem analyticAt_kReg (k : Fin n → V) {z : Fin n → 𝕜}
    (hz : Function.Injective z) (i : Fin n) : AnalyticAt 𝕜 (kReg k z i) (z i) := by
  rw [show kReg k z i = fun w ↦ ∑ j with j ≠ i, (w - z j)⁻¹ • k j from funext (kReg_def k z i)]
  exact analyticAt_finset_sum _ fun j hj ↦ ((analyticAt_id.sub analyticAt_const).inv
    (sub_ne_zero.mpr (hz.ne (Finset.mem_filter.mp hj).2.symm))).smul analyticAt_const

end KFunLaurentNormed

section KFunLaurentComplex

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {n : ℕ}

/-- Taylor series expansion of `kReg k z i` around `z i` inside the pole-free disk. -/
theorem hasSum_kReg_taylor (k : Fin n → V) (z : Fin n → ℂ) (i : Fin n) {w : ℂ}
    (hw : ∀ j ≠ i, ‖w - z i‖ < ‖z i - z j‖) :
    HasSum (fun r : ℕ ↦ ((w - z i) ^ r / (r.factorial : ℂ)) • dkVecIter r k z i)
      (kReg k z i w) := by
  have hsum := hasSum_sum (s := Finset.univ.filter (· ≠ i)) fun j hj ↦
    (pole_inv_hasSum z (hw j (Finset.mem_filter.mp hj).2)).1.smul_const (k j)
  rw [← kReg_def] at hsum; exact hsum.congr_fun fun r ↦ smul_dkVecIter_eq_sum k z i (w - z i) r

/-- Laurent expansion of `K(w)` around `z i` inside the punctured pole-free disk. -/
theorem hasSum_kFun_laurent (k : Fin n → V) (z : Fin n → ℂ) (i : Fin n) {w : ℂ}
    (hw : ∀ j ≠ i, ‖w - z i‖ < ‖z i - z j‖) :
    kFun k z w = (w - z i)⁻¹ • k i +
      ∑' r : ℕ, ((w - z i) ^ r / (r.factorial : ℂ)) • dkVecIter r k z i := by
  rw [kFun_eq_pole_add_kReg, (hasSum_kReg_taylor k z i hw).tsum_eq]

/-- Analyticity of the Taylor remainder `kRegRem m k z i` at `z i`. -/
theorem analyticAt_kRegRem (m : ℕ) (k : Fin n → V) {z : Fin n → ℂ} (hz : Function.Injective z)
    (i : Fin n) : AnalyticAt ℂ (kRegRem m k z i) (z i) := by
  rw [show kRegRem m k z i =
      fun w ↦ (-1 : ℂ) ^ m • ∑ j with j ≠ i, ((z i - z j) ^ m * (w - z j))⁻¹ • k j from
    funext (kRegRem_def m k z i)]
  exact (analyticAt_finset_sum _ fun j hj ↦ (analyticAt_inv_sub_pow_mul hz i m
    (Finset.mem_filter.mp hj).2).smul analyticAt_const).const_smul

/-- Uniform norm bound on `kRegRem m k z i w` on the closed half-radius disk around `z i`. -/
theorem norm_kRegRem_le (m : ℕ) (k : Fin n → V) {z : Fin n → ℂ} (hz : Function.Injective z)
    (i : Fin n) {w : ℂ} (hw : ∀ j ≠ i, ‖w - z i‖ ≤ ‖z i - z j‖ / 2) :
    ‖kRegRem m k z i w‖ ≤ ∑ j with j ≠ i, (2 / ‖z i - z j‖ ^ (m + 1)) * ‖k j‖ := by
  rw [kRegRem_def, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
  have hji : j ≠ i := (Finset.mem_filter.mp hj).2
  have hdz_pos : 0 < ‖z i - z j‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne hji.symm))
  have hhalf : ‖z i - z j‖ / 2 ≤ ‖w - z j‖ := by
    have := norm_sub_le (w - z j) (w - z i)
    rw [show (w - z j) - (w - z i) = z i - z j by ring] at this; linarith [hw j hji]
  have hwj_pos : 0 < ‖w - z j‖ := by linarith
  rw [norm_smul, norm_inv, norm_mul, norm_pow, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  calc ‖k j‖ = (2 / ‖z i - z j‖ ^ (m + 1)) * ‖k j‖ * (‖z i - z j‖ ^ (m + 1) / 2) := by
        field_simp [pow_ne_zero (m + 1) hdz_pos.ne']
    _ ≤ (2 / ‖z i - z j‖ ^ (m + 1)) * ‖k j‖ * (‖z i - z j‖ ^ m * ‖w - z j‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [pow_succ, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hhalf (pow_nonneg hdz_pos.le m)

end KFunLaurentComplex

end KFunLaurent

section GKIDefinitions

section GKIField

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ}

/-- Left-hand side of the order-`m` generalized K-identity at puncture `i`. -/
def gkiLHS (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n)
    (m : ℕ) : 𝕜 :=
  2 / ((m + 1).factorial : 𝕜) * B (k i) (dkVecIter (m + 1) k z i) +
    ∑ a ∈ Finset.range (m + 1), (1 / ((a.factorial : 𝕜) * ((m - a).factorial : 𝕜))) *
      B (dkVecIter a k z i) (dkVecIter (m - a) k z i)

/-- Definitional equation for `gkiLHS`. -/
theorem gkiLHS_def (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n)
    (m : ℕ) :
    gkiLHS B k z i m = 2 / ((m + 1).factorial : 𝕜) * B (k i) (dkVecIter (m + 1) k z i) +
      ∑ a ∈ Finset.range (m + 1), (1 / ((a.factorial : 𝕜) * ((m - a).factorial : 𝕜))) *
        B (dkVecIter a k z i) (dkVecIter (m - a) k z i) := by rw [gkiLHS]

/-- At order `m = 0`, `gkiLHS` reduces to `kIdentityLHS`. -/
theorem gkiLHS_zero (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (z : Fin n → 𝕜)
    (i : Fin n) : gkiLHS B k z i 0 = kIdentityLHS B k z i := by
  rw [gkiLHS_def, kIdentityLHS_def]; simp [dkVecIter_one, dkVecIter_zero]; ring

/-- At order `m = 1`, `gkiLHS` equals `2 * K_i · ∂_i K_i + k_i · ∂_i^2 K_i`. -/
theorem gkiLHS_one [CharZero 𝕜] {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (k : Fin n → V)
    (z : Fin n → 𝕜) (i : Fin n) :
    gkiLHS B k z i 1 = 2 * B (kVec k z i) (dkVec k z i) + B (k i) (dkVecIter 2 k z i) := by
  rw [gkiLHS_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp [dkVecIter_zero, dkVecIter_one, hB.eq (dkVec k z i) (kVec k z i)]
  field_simp [two_ne_zero (α := 𝕜)]; ring

/-- At order `m = 2`, `gkiLHS` equals `(∂_i K_i)^2 + K_i · ∂_i^2 K_i + (1/3) k_i · ∂_i^3 K_i`. -/
theorem gkiLHS_two [CharZero 𝕜] {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) (k : Fin n → V)
    (z : Fin n → 𝕜) (i : Fin n) :
    gkiLHS B k z i 2 = B (dkVec k z i) (dkVec k z i) + B (kVec k z i) (dkVecIter 2 k z i) +
      (1 / 3 : 𝕜) * B (k i) (dkVecIter 3 k z i) := by
  rw [gkiLHS_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [dkVecIter_zero, dkVecIter_one, Nat.factorial_succ, hB.eq (dkVecIter 2 k z i) (kVec k z i)]
  field_simp [two_ne_zero (α := 𝕜), show (3 : 𝕜) ≠ 0 by norm_num]; ring

end GKIField

section GKINormed

variable {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ}

/-- Iterated derivative of `w ↦ B (kReg k z i w) (kReg k z i w)` at `z i` (no norm on `V`). -/
theorem iteratedDeriv_bilin_kReg_eq [CharZero 𝕜] (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V)
    {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) (m : ℕ) :
    (m.factorial : 𝕜)⁻¹ *
        iteratedDeriv m (fun w ↦ B (kReg k z i w) (kReg k z i w)) (z i) =
      ∑ a ∈ Finset.range (m + 1), (1 / ((a.factorial : 𝕜) * ((m - a).factorial : 𝕜))) *
        B (dkVecIter a k z i) (dkVecIter (m - a) k z i) := by
  let S := Finset.univ.filter (· ≠ i)
  have hcd : ∀ p ∈ S, ContDiffAt 𝕜 m (fun w : 𝕜 ↦ (w - z p)⁻¹) (z i) := fun p hp ↦
    (contDiffAt_id.sub contDiffAt_const).inv
      (sub_ne_zero.mpr (hz.ne (Finset.mem_filter.mp hp).2.symm))
  rw [show (fun w ↦ B (kReg k z i w) (kReg k z i w)) =
      fun w ↦ ∑ p ∈ S, ∑ q ∈ S, B (k p) (k q) * ((w - z p)⁻¹ * (w - z q)⁻¹) from
    funext fun w ↦ by simp only [kReg_def]; exact bilin_sum_smul_sum_smul B S S _ _ k k,
    iteratedDeriv_fun_sum fun p hp ↦ ContDiffAt.sum fun q hq ↦
      contDiffAt_const.mul ((hcd p hp).mul (hcd q hq)), Finset.mul_sum]
  trans ∑ p ∈ S, ∑ q ∈ S, ∑ a ∈ Finset.range (m + 1), (-1 : 𝕜) ^ (a + (m - a)) *
      B (k p) (k q) * ((z i - z p) ^ (a + 1) * (z i - z q) ^ (m - a + 1))⁻¹
  · refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [iteratedDeriv_fun_sum fun q hq ↦ contDiffAt_const.mul ((hcd p hp).mul (hcd q hq)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [iteratedDeriv_const_mul_field, show (fun w : 𝕜 ↦ (w - z p)⁻¹ * (w - z q)⁻¹) =
        (fun w ↦ (w - z p)⁻¹) * (fun w ↦ (w - z q)⁻¹) from rfl,
      iteratedDeriv_mul (hcd p hp) (hcd q hq)]
    simp_rw [iteratedDeriv_inv_sub]; rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hch : (m.choose a : 𝕜) * (a.factorial : 𝕜) * ((m - a).factorial : 𝕜) =
        (m.factorial : 𝕜) := by exact_mod_cast
      Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    rw [pow_add, mul_inv]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)]
    rw [← hch]; ring
  rw [sum_sum_sum_range_comm]
  exact Finset.sum_congr rfl fun a _ ↦ (inv_fac_mul_bilin_dkVecIter B k z i a (m - a)).symm

/-- Iterated derivative of `w ↦ B (k i) (kReg k z i w)` at `z i`. -/
theorem iteratedDeriv_bilin_const_kReg_eq (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V)
    {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) (r : ℕ) :
    iteratedDeriv r (fun w ↦ B (k i) (kReg k z i w)) (z i) = B (k i) (dkVecIter r k z i) := by
  rw [show (fun w ↦ B (k i) (kReg k z i w)) = fun w ↦ ∑ j with j ≠ i, B (k i) (k j) * (w - z j)⁻¹
    from funext fun w ↦ by rw [kReg_def, bilin_sum_smul_right]; simp [mul_comm],
    iteratedDeriv_fun_sum]
  · simp_rw [iteratedDeriv_const_mul_field, iteratedDeriv_inv_sub]
    rw [dkVecIter_def, LinearMap.map_smul, smul_eq_mul, bilin_sum_smul_right, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · exact fun j hj ↦ contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).inv
      (sub_ne_zero.mpr (hz.ne (Finset.mem_filter.mp hj).2.symm)))

/-- `gkiLHS` expressed via `iteratedDeriv` of `w ↦ B (kReg k z i w) (kReg k z i w)`. -/
theorem gkiLHS_eq_iteratedDeriv_kReg [CharZero 𝕜] (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V)
    {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) (m : ℕ) :
    gkiLHS B k z i m = 2 / ((m + 1).factorial : 𝕜) * B (k i) (dkVecIter (m + 1) k z i) +
      (m.factorial : 𝕜)⁻¹ * iteratedDeriv m (fun w ↦ B (kReg k z i w) (kReg k z i w)) (z i) := by
  rw [gkiLHS_def, iteratedDeriv_bilin_kReg_eq B k hz i m]

/-- `gkiLHS` expressed via `iteratedDeriv` of `t ↦ B (K_i(t)) (K_i(t))`. -/
theorem gkiLHS_eq_iteratedDeriv_kVec_update [CharZero 𝕜] (B : LinearMap.BilinForm 𝕜 V)
    (k : Fin n → V) {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) (m : ℕ) :
    gkiLHS B k z i m = 2 / ((m + 1).factorial : 𝕜) * B (k i) (dkVecIter (m + 1) k z i) +
      (m.factorial : 𝕜)⁻¹ * iteratedDeriv m (fun t ↦ B (kVec k (Function.update z i t) i)
        (kVec k (Function.update z i t) i)) (z i) := by
  rw [gkiLHS_eq_iteratedDeriv_kReg B k hz i m]; simp_rw [kVec_update_eq_kReg]

/-- Pure `iteratedDeriv` expression for `gkiLHS` requiring no topology on `V`. -/
theorem gkiLHS_eq_iteratedDeriv_pure [CharZero 𝕜] (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V)
    {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) (m : ℕ) :
    gkiLHS B k z i m = 2 / ((m + 1).factorial : 𝕜) *
        iteratedDeriv (m + 1) (fun t ↦ B (k i) (kVec k (Function.update z i t) i)) (z i) +
      (m.factorial : 𝕜)⁻¹ * iteratedDeriv m (fun t ↦ B (kVec k (Function.update z i t) i)
        (kVec k (Function.update z i t) i)) (z i) := by
  rw [gkiLHS_eq_iteratedDeriv_kVec_update B k hz i m]
  simp_rw [kVec_update_eq_kReg, iteratedDeriv_bilin_const_kReg_eq B k hz i (m + 1)]

end GKINormed

end GKIDefinitions

section KFunSqAndGFunLaurent

section FiveTermRem

variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ}

/-- Explicit 3rd-order algebraic remainder for `B (K(w)) (K(w))` around `z i`. -/
def kFunSqRem3 (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n)
    (w : 𝕜) : 𝕜 :=
  2 * B (k i) (kRegRem 4 k z i w) + (B (dkVec k z i) (dkVecIter 2 k z i) +
      ((w - z i) / 4) * B (dkVecIter 2 k z i) (dkVecIter 2 k z i)) +
    2 * B (kVec k z i + (w - z i) • dkVec k z i + ((w - z i) ^ 2 / 2) • dkVecIter 2 k z i)
      (kRegRem 3 k z i w) + (w - z i) ^ 3 * B (kRegRem 3 k z i w) (kRegRem 3 k z i w)

/-- Definitional equation for `kFunSqRem3`. -/
theorem kFunSqRem3_def (B : LinearMap.BilinForm 𝕜 V) (k : Fin n → V) (z : Fin n → 𝕜) (i : Fin n)
    (w : 𝕜) :
    kFunSqRem3 B k z i w =
      2 * B (k i) (kRegRem 4 k z i w) + (B (dkVec k z i) (dkVecIter 2 k z i) +
          ((w - z i) / 4) * B (dkVecIter 2 k z i) (dkVecIter 2 k z i)) +
        2 * B (kVec k z i + (w - z i) • dkVec k z i + ((w - z i) ^ 2 / 2) • dkVecIter 2 k z i)
          (kRegRem 3 k z i w) + (w - z i) ^ 3 * B (kRegRem 3 k z i w) (kRegRem 3 k z i w) := by
  rw [kFunSqRem3]

/-- Laurent expansion of `B (K(w)) (K(w))` through `ω²` with remainder `ω³ * kFunSqRem3`. -/
theorem kFun_sq_laurent_five_term [CharZero 𝕜] {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    (k : Fin n → V) {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) {w : 𝕜}
    (hwi : w ≠ z i) (hw : ∀ j ≠ i, w ≠ z j) :
    B (kFun k z w) (kFun k z w) = B (k i) (k i) / (w - z i) ^ 2 +
      (2 * scatteringEq B k z i) / (w - z i) +
      (B (kVec k z i) (kVec k z i) + 2 * B (k i) (dkVec k z i)) +
      (w - z i) * (2 * B (kVec k z i) (dkVec k z i) + B (k i) (dkVecIter 2 k z i)) +
      (w - z i) ^ 2 * (B (dkVec k z i) (dkVec k z i) + B (kVec k z i) (dkVecIter 2 k z i) +
        (1 / 3 : 𝕜) * B (k i) (dkVecIter 3 k z i)) + (w - z i) ^ 3 * kFunSqRem3 B k z i w := by
  let ω := w - z i
  let P₂ : V := kVec k z i + ω • dkVec k z i + (ω ^ 2 / 2) • dkVecIter 2 k z i
  have hω : ω ≠ 0 := sub_ne_zero.mpr hwi
  have hkReg3 : kReg k z i w = P₂ + ω ^ 3 • kRegRem 3 k z i w := by
    rw [kReg_eq_sum_taylor_add_rem 3 k hz i hw]
    simp [Finset.sum_range_succ, dkVecIter_zero, dkVecIter_one, P₂, ω]
  have hkReg4 :
      kReg k z i w = P₂ + (ω ^ 3 / 6) • dkVecIter 3 k z i + ω ^ 4 • kRegRem 4 k z i w := by
    rw [kReg_eq_sum_taylor_add_rem 4 k hz i hw]
    simp [Finset.sum_range_succ, dkVecIter_zero, dkVecIter_one, Nat.factorial_succ, P₂, ω]
  have hcross : 2 * ω⁻¹ * B (k i) (kReg k z i w) = (2 * scatteringEq B k z i) / ω +
      2 * B (k i) (dkVec k z i) + ω * B (k i) (dkVecIter 2 k z i) +
      ω ^ 2 * ((1 / 3 : 𝕜) * B (k i) (dkVecIter 3 k z i)) +
      ω ^ 3 * (2 * B (k i) (kRegRem 4 k z i w)) := by
    rw [hkReg4]; simp only [P₂, map_add, LinearMap.map_smul, smul_eq_mul, scatteringEq_def]
    field_simp [hω, two_ne_zero (α := 𝕜), show (3 : 𝕜) ≠ 0 by norm_num]; ring
  have hreg : B (kReg k z i w) (kReg k z i w) = B (kVec k z i) (kVec k z i) +
      ω * (2 * B (kVec k z i) (dkVec k z i)) +
      ω ^ 2 * (B (dkVec k z i) (dkVec k z i) + B (kVec k z i) (dkVecIter 2 k z i)) +
      ω ^ 3 * (B (dkVec k z i) (dkVecIter 2 k z i) +
        (ω / 4) * B (dkVecIter 2 k z i) (dkVecIter 2 k z i) +
        2 * B P₂ (kRegRem 3 k z i w) + ω ^ 3 * B (kRegRem 3 k z i w) (kRegRem 3 k z i w)) := by
    rw [hkReg3]; simp [P₂, map_add, hB.eq (kRegRem 3 k z i w) (kVec k z i),
      hB.eq (kRegRem 3 k z i w) (dkVec k z i), hB.eq (kRegRem 3 k z i w) (dkVecIter 2 k z i),
      hB.eq (dkVec k z i) (kVec k z i), hB.eq (dkVecIter 2 k z i) (kVec k z i),
      hB.eq (dkVecIter 2 k z i) (dkVec k z i)]
    field_simp [two_ne_zero (α := 𝕜)]; ring
  rw [bilin_pole_add_kReg hB, hcross, hreg, kFunSqRem3_def]; dsimp only [ω, P₂]; ring

end FiveTermRem

section ComplexLaurent

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}

private lemma analyticAt_bilin_kRegRem (B : LinearMap.BilinForm ℂ V) (k : Fin n → V)
    {z : Fin n → ℂ} (hz : Function.Injective z) (i : Fin n) (m : ℕ) (v : V) :
    AnalyticAt ℂ (fun w ↦ B v (kRegRem m k z i w)) (z i) := by
  rw [show (fun w ↦ B v (kRegRem m k z i w)) = fun w ↦ (-1 : ℂ) ^ m *
      ∑ j with j ≠ i, B v (k j) * ((z i - z j) ^ m * (w - z j))⁻¹ from funext fun w ↦ by
    rw [kRegRem_def, LinearMap.map_smul, smul_eq_mul, bilin_sum_smul_right]; simp [mul_comm]]
  exact analyticAt_const.mul (analyticAt_finset_sum _ fun j hj ↦
    analyticAt_const.mul (analyticAt_inv_sub_pow_mul hz i m (Finset.mem_filter.mp hj).2))

private lemma analyticAt_bilin_kRegRem_sq (B : LinearMap.BilinForm ℂ V) (k : Fin n → V)
    {z : Fin n → ℂ} (hz : Function.Injective z) (i : Fin n) (m : ℕ) :
    AnalyticAt ℂ (fun w ↦ B (kRegRem m k z i w) (kRegRem m k z i w)) (z i) := by
  rw [show (fun w ↦ B (kRegRem m k z i w) (kRegRem m k z i w)) =
      fun w ↦ ∑ p with p ≠ i, ∑ q with q ≠ i, B (k p) (k q) *
        (((-1 : ℂ) ^ m * ((z i - z p) ^ m * (w - z p))⁻¹) *
          ((-1 : ℂ) ^ m * ((z i - z q) ^ m * (w - z q))⁻¹)) from funext fun w ↦ by
    simp only [kRegRem_def, Finset.smul_sum, smul_smul]
    exact bilin_sum_smul_sum_smul B _ _ _ _ k k]
  exact analyticAt_finset_sum _ fun p hp ↦ analyticAt_finset_sum _ fun q hq ↦
    analyticAt_const.mul ((analyticAt_const.mul (analyticAt_inv_sub_pow_mul hz i m
      (Finset.mem_filter.mp hp).2)).mul (analyticAt_const.mul
      (analyticAt_inv_sub_pow_mul hz i m (Finset.mem_filter.mp hq).2)))

/-- Laurent series expansion of `B (K(w)) (K(w))` around `z i` (no norm on `V` needed). -/
theorem hasSum_kFun_sq_laurent {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) (k : Fin n → V)
    (z : Fin n → ℂ) (i : Fin n) {w : ℂ} (hwi : w ≠ z i)
    (hw : ∀ j ≠ i, ‖w - z i‖ < ‖z i - z j‖) :
    HasSum (fun m : ℕ ↦ (w - z i) ^ m * gkiLHS B k z i m)
      (B (kFun k z w) (kFun k z w) - B (k i) (k i) / (w - z i) ^ 2 -
        (2 * scatteringEq B k z i) / (w - z i)) := by
  let S := Finset.univ.filter (· ≠ i)
  have hcross : HasSum (fun m : ℕ ↦ (w - z i) ^ m *
        (2 / ((m + 1).factorial : ℂ) * B (k i) (dkVecIter (m + 1) k z i)))
      (2 * (w - z i)⁻¹ * B (k i) (kReg k z i w) - (2 * scatteringEq B k z i) / (w - z i)) := by
    have hraw :
        HasSum (fun r : ℕ ↦ ((w - z i) ^ r / (r.factorial : ℂ)) * B (k i) (dkVecIter r k z i))
          (B (k i) (kReg k z i w)) := by
      have hs := hasSum_sum (s := S) fun j hj ↦
        (pole_inv_hasSum z (hw j (Finset.mem_filter.mp hj).2)).1.mul_left (B (k i) (k j))
      rw [show (∑ j ∈ S, B (k i) (k j) * (w - z j)⁻¹) = B (k i) (kReg k z i w) by
        rw [kReg_def, bilin_sum_smul_right]; simp [S, mul_comm]] at hs
      refine hs.congr_fun fun r ↦ ?_
      rw [dkVecIter_def, LinearMap.map_smul, smul_eq_mul, bilin_sum_smul_right]
      simp_rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]
    have hs := ((hasSum_nat_add_iff' 1).2 hraw).mul_left (2 * (w - z i)⁻¹)
    simp only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      one_mul, dkVecIter_zero, ← scatteringEq_def] at hs
    rw [show 2 * (w - z i)⁻¹ * (B (k i) (kReg k z i w) - scatteringEq B k z i) =
        2 * (w - z i)⁻¹ * B (k i) (kReg k z i w) -
          (2 * scatteringEq B k z i) / (w - z i) by ring] at hs
    exact hs.congr_fun fun m ↦ by rw [pow_succ']; field_simp [sub_ne_zero.mpr hwi]
  have hreg : HasSum (fun m : ℕ ↦ (w - z i) ^ m * ∑ a ∈ Finset.range (m + 1),
        (1 / ((a.factorial : ℂ) * ((m - a).factorial : ℂ))) *
          B (dkVecIter a k z i) (dkVecIter (m - a) k z i))
      (B (kReg k z i w) (kReg k z i w)) := by
    have hdouble := hasSum_sum (s := S) fun p hp ↦ hasSum_sum (s := S) fun q hq ↦ by
      have hp' := pole_inv_hasSum z (hw p (Finset.mem_filter.mp hp).2)
      have hq' := pole_inv_hasSum z (hw q (Finset.mem_filter.mp hq).2)
      have hprod := hasSum_sum_range_mul_of_summable_norm hp'.2 hq'.2
      rw [hp'.1.tsum_eq, hq'.1.tsum_eq] at hprod
      simpa only [Finset.mul_sum] using hprod.mul_left (B (k p) (k q))
    rw [show (∑ p ∈ S, ∑ q ∈ S, B (k p) (k q) * ((w - z p)⁻¹ * (w - z q)⁻¹)) =
        B (kReg k z i w) (kReg k z i w) by
      simp only [kReg_def]; exact (bilin_sum_smul_sum_smul B S S _ _ k k).symm] at hdouble
    refine hdouble.congr_fun fun m ↦ ?_
    rw [sum_sum_sum_range_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [inv_fac_mul_bilin_dkVecIter]; simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [show (w - z i) ^ m = (w - z i) ^ a * (w - z i) ^ (m - a) by
      rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))],
      pow_add, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
  have htotal := hcross.add hreg
  rw [show (2 * (w - z i)⁻¹ * B (k i) (kReg k z i w) - (2 * scatteringEq B k z i) / (w - z i)) +
      B (kReg k z i w) (kReg k z i w) = B (kFun k z w) (kFun k z w) -
      B (k i) (k i) / (w - z i) ^ 2 - (2 * scatteringEq B k z i) / (w - z i) by
    rw [bilin_pole_add_kReg hB]; ring] at htotal
  exact htotal.congr_fun fun m ↦ by rw [gkiLHS_def, mul_add]

/-- Series equality for `B (K(w)) (K(w))` around `z i`. -/
theorem kFun_sq_eq_tsum_laurent {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) (k : Fin n → V)
    (z : Fin n → ℂ) (i : Fin n) {w : ℂ} (hwi : w ≠ z i)
    (hw : ∀ j ≠ i, ‖w - z i‖ < ‖z i - z j‖) :
    B (kFun k z w) (kFun k z w) =
      B (k i) (k i) / (w - z i) ^ 2 + (2 * scatteringEq B k z i) / (w - z i) +
        ∑' m : ℕ, (w - z i) ^ m * gkiLHS B k z i m := by
  have hts := (hasSum_kFun_sq_laurent hB k z i hwi hw).tsum_eq; linear_combination -hts

/-- Analyticity of the 3rd-order remainder `kFunSqRem3 B k z i` at `z i` (no norm on `V`). -/
theorem analyticAt_kFunSqRem3 (B : LinearMap.BilinForm ℂ V) (k : Fin n → V) {z : Fin n → ℂ}
    (hz : Function.Injective z) (i : Fin n) : AnalyticAt ℂ (kFunSqRem3 B k z i) (z i) := by
  have hrem := analyticAt_bilin_kRegRem B k hz i
  have hid : AnalyticAt ℂ (fun w : ℂ ↦ w - z i) (z i) := analyticAt_id.sub analyticAt_const
  rw [show kFunSqRem3 B k z i = fun w ↦ 2 * B (k i) (kRegRem 4 k z i w) +
      (B (dkVec k z i) (dkVecIter 2 k z i) +
        ((w - z i) / 4) * B (dkVecIter 2 k z i) (dkVecIter 2 k z i)) +
      2 * (B (kVec k z i) (kRegRem 3 k z i w) + (w - z i) * B (dkVec k z i) (kRegRem 3 k z i w) +
        ((w - z i) ^ 2 / 2) * B (dkVecIter 2 k z i) (kRegRem 3 k z i w)) +
      (w - z i) ^ 3 * B (kRegRem 3 k z i w) (kRegRem 3 k z i w) from funext fun w ↦ by
    simp [kFunSqRem3_def]]
  exact (((analyticAt_const.mul (hrem 4 (k i))).add
    (analyticAt_const.add ((hid.mul analyticAt_const).mul analyticAt_const))).add
    (analyticAt_const.mul (((hrem 3 (kVec k z i)).add (hid.mul (hrem 3 (dkVec k z i)))).add
      (((hid.pow 2).mul analyticAt_const).mul (hrem 3 (dkVecIter 2 k z i)))))).add
    ((hid.pow 3).mul (analyticAt_bilin_kRegRem_sq B k hz i 3))

/-- Taylor/Laurent series expansion of `G(w)` around `z i`. -/
theorem hasSum_gFun_laurent (B : LinearMap.BilinForm ℂ V) (k : Fin n → V) (z : Fin n → ℂ)
    (i : Fin n) {w : ℂ} (hw : ∀ j ≠ i, ‖w - z i‖ < ‖z i - z j‖) :
    HasSum (fun m : ℕ ↦ (w - z i) ^ m *
        (-∑ j with j ≠ i, (2 / (z j - z i) ^ (m + 1)) * scatteringEq B k z j))
      (gFun B k z w - (2 * scatteringEq B k z i) / (w - z i)) := by
  have hterm : ∀ j ∈ Finset.univ.filter (· ≠ i),
      HasSum (fun m : ℕ ↦ (w - z i) ^ m * (-((2 / (z j - z i) ^ (m + 1)) * scatteringEq B k z j)))
        ((2 * scatteringEq B k z j) / (w - z j)) := fun j hj ↦ by
    have h := (pole_inv_hasSum z (hw j (Finset.mem_filter.mp hj).2)).1.mul_left
      (2 * scatteringEq B k z j)
    rw [← div_eq_mul_inv] at h; exact h.congr_fun fun m ↦ by
      rw [show 2 * scatteringEq B k z j * ((-1 : ℂ) ^ m * (w - z i) ^ m / (z i - z j) ^ (m + 1)) =
        2 * scatteringEq B k z j * (w - z i) ^ m * ((-1 : ℂ) ^ m / (z i - z j) ^ (m + 1)) by ring,
        neg_one_pow_div_sub, div_eq_mul_inv]; ring
  have hsum := hasSum_sum hterm
  rw [show (∑ j with j ≠ i, (2 * scatteringEq B k z j) / (w - z j)) =
      gFun B k z w - (2 * scatteringEq B k z i) / (w - z i) by
    rw [gFun_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Finset.filter_ne']
    ring] at hsum
  exact hsum.congr_fun fun m ↦ by simp [Finset.mul_sum]

/-- Series equality for `G(w)` around `z i`. -/
theorem gFun_eq_tsum_laurent (B : LinearMap.BilinForm ℂ V) (k : Fin n → V) (z : Fin n → ℂ)
    (i : Fin n) {w : ℂ} (hw : ∀ j ≠ i, ‖w - z i‖ < ‖z i - z j‖) :
    gFun B k z w = (2 * scatteringEq B k z i) / (w - z i) + ∑' m : ℕ, (w - z i) ^ m *
      (-∑ j with j ≠ i, (2 / (z j - z i) ^ (m + 1)) * scatteringEq B k z j) := by
  have hts := (hasSum_gFun_laurent B k z i hw).tsum_eq; linear_combination -hts

end ComplexLaurent

end KFunSqAndGFunLaurent

section GeneralizedKIdentities

private lemma telescoping_pair_sum {𝕜 : Type*} [Field 𝕜] {zi zp zq c : 𝕜}
    (hpi : zp ≠ zi) (hqi : zq ≠ zi) (hqp : zq ≠ zp) (m : ℕ) :
    (-1 : 𝕜) ^ m * c *
        ∑ a ∈ Finset.range (m + 1), ((zi - zp) ^ (a + 1) * (zi - zq) ^ (m - a + 1))⁻¹ =
      -(c / ((zp - zi) ^ (m + 1) * (zp - zq)) + c / ((zq - zi) ^ (m + 1) * (zq - zp))) := by
  let f : ℕ → 𝕜 := fun a ↦ ((zi - zp) ^ a * (zi - zq) ^ (m + 1 - a))⁻¹
  have hsum_tel :
      (zp - zq) * ∑ a ∈ Finset.range (m + 1), ((zi - zp) ^ (a + 1) * (zi - zq) ^ (m - a + 1))⁻¹ =
        ((zi - zp) ^ (m + 1))⁻¹ - ((zi - zq) ^ (m + 1))⁻¹ := by
    rw [Finset.mul_sum, Finset.sum_congr rfl fun a ha ↦ ?_, Finset.sum_range_sub f (m + 1)]
    · simp [f]
    · have ham := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      simp only [f, show m + 1 - (a + 1) = m - a by omega, show m + 1 - a = (m - a) + 1 by omega]
      field_simp [sub_ne_zero.mpr hpi.symm, sub_ne_zero.mpr hqi.symm]; ring
  have hgeom := (eq_inv_mul_iff_mul_eq₀ (sub_ne_zero.mpr hqp.symm)).mpr hsum_tel
  have hneg (zr : 𝕜) : (-1 : 𝕜) ^ m * ((zi - zr) ^ (m + 1))⁻¹ = -((zr - zi) ^ (m + 1))⁻¹ := by
    rw [← div_eq_mul_inv, neg_one_pow_div_sub]
  calc (-1 : 𝕜) ^ m * c *
        ∑ a ∈ Finset.range (m + 1), ((zi - zp) ^ (a + 1) * (zi - zq) ^ (m - a + 1))⁻¹
      = c * (zp - zq)⁻¹ *
          ((-1 : 𝕜) ^ m * ((zi - zp) ^ (m + 1))⁻¹ - (-1 : 𝕜) ^ m * ((zi - zq) ^ (m + 1))⁻¹) := by
        rw [hgeom]; ring
    _ = -(c / ((zp - zi) ^ (m + 1) * (zp - zq)) + c / ((zq - zi) ^ (m + 1) * (zq - zp))) := by
        rw [hneg zp, hneg zq, show zq - zp = -(zp - zq) by ring]
        field_simp [sub_ne_zero.mpr hqp.symm, pow_ne_zero (m + 1) (sub_ne_zero.mpr hpi),
          pow_ne_zero (m + 1) (sub_ne_zero.mpr hqi)]; ring

section AlgebraicGKI

variable {𝕜 V : Type*} [Field 𝕜] [CharZero 𝕜] [AddCommGroup V] [Module 𝕜 V] {n : ℕ}

/-- Infinite tower of off-shell generalized K-identities over any characteristic-zero field. -/
theorem offShell_gki {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n)
    (m : ℕ) :
    gkiLHS B k z i m = -∑ j with j ≠ i, (2 / (z j - z i) ^ (m + 1)) * scatteringEq B k z j := by
  let S : Finset (Fin n) := Finset.univ.filter (· ≠ i)
  let F (p q : Fin n) :=
    if q = p then 0 else B (k p) (k q) / ((z p - z i) ^ (m + 1) * (z p - z q))
  let G (p q : Fin n) :=
    if q = p then 0 else B (k p) (k q) / ((z q - z i) ^ (m + 1) * (z q - z p))
  have hterm1 : 2 / ((m + 1).factorial : 𝕜) * B (k i) (dkVecIter (m + 1) k z i) =
      -∑ p ∈ S, (2 * B (k p) (k i)) / (z p - z i) ^ (m + 2) := by
    rw [dkVecIter_def, LinearMap.map_smul, smul_eq_mul, bilin_sum_smul_right, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hB.eq (k i) (k p), show m + 1 + 1 = m + 2 from rfl,
      show 2 / ((m + 1).factorial : 𝕜) * ((-1 : 𝕜) ^ (m + 1) * ((m + 1).factorial : 𝕜) *
        (((z i - z p) ^ (m + 2))⁻¹ * B (k p) (k i))) =
      2 * ((m + 1).factorial : 𝕜) / ((m + 1).factorial : 𝕜) * B (k p) (k i) *
        ((-1 : 𝕜) ^ (m + 1) / (z i - z p) ^ (m + 2)) by ring, neg_one_pow_div_sub]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))]
  have h1 : (∑ a ∈ Finset.range (m + 1), (1 / ((a.factorial : 𝕜) * ((m - a).factorial : 𝕜))) *
        B (dkVecIter a k z i) (dkVecIter (m - a) k z i)) =
      -(∑ p ∈ S, ∑ q ∈ S, F p q) - ∑ p ∈ S, ∑ q ∈ S, G p q := by
    have hsum : (∑ a ∈ Finset.range (m + 1),
          (1 / ((a.factorial : 𝕜) * ((m - a).factorial : 𝕜))) *
            B (dkVecIter a k z i) (dkVecIter (m - a) k z i)) =
        ∑ a ∈ Finset.range (m + 1), ∑ p ∈ S, ∑ q ∈ S, (-1 : 𝕜) ^ m * B (k p) (k q) *
          ((z i - z p) ^ (a + 1) * (z i - z q) ^ (m - a + 1))⁻¹ := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_; rw [inv_fac_mul_bilin_dkVecIter]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
    rw [hsum, ← sum_sum_sum_range_comm, sub_eq_add_neg]
    simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    by_cases hqp : q = p
    · subst hqp; simp [F, G, hk q]
    · simp only [F, G, hqp, ↓reduceIte, ← Finset.mul_sum]
      rw [telescoping_pair_sum (hz.ne (Finset.mem_filter.mp hp).2)
        (hz.ne (Finset.mem_filter.mp hq).2) (hz.ne hqp) m]; ring
  have h2 : (∑ p ∈ S, ∑ q ∈ S, G p q) = ∑ p ∈ S, ∑ q ∈ S, F p q := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hpq : p = q <;> simp [F, G, hpq, Ne.symm, hB.eq]
  rw [gkiLHS_def, hterm1, h1, h2, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib, ← neg_add,
    ← Finset.sum_add_distrib]; congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpi : p ≠ i := (Finset.mem_filter.mp hp).2
  rw [scatteringEq_eq_sum_sub, Finset.mul_sum, Finset.filter_ne',
    ← Finset.add_sum_erase (Finset.univ.erase p) _
      (Finset.mem_erase.mpr ⟨hpi.symm, Finset.mem_univ i⟩), ← Finset.sum_add_distrib]
  congr 1
  · simp [mandelstam_apply, div_mul_div_comm, show m + 2 = (m + 1) + 1 from rfl, pow_succ]
  · rw [show (Finset.univ.erase p).erase i = S.erase p by ext q; simp [S, Finset.mem_erase,
      and_comm], ← Finset.add_sum_erase S _ hp]
    simp only [F, ite_eq_left rfl, add_zero, zero_add]
    exact Finset.sum_congr rfl fun q hq ↦ by
      simp [ite_eq_right (Finset.mem_erase.mp hq).1, mandelstam_apply, div_mul_div_comm]; ring

/-- Infinite tower of on-shell generalized K-identities at a solution of `ℰ_j = 0`. -/
theorem onShell_gki {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z)
    (hspe : ∀ j, scatteringEq B k z j = 0) (i : Fin n) (m : ℕ) : gkiLHS B k z i m = 0 := by
  rw [offShell_gki hB hk hz i m]; simp [hspe]

/-- Order `m = 0` off-shell K-identity: `I_i = -∑_{j ≠ i} 2 ℰ_j / (z_j - z_i)`. -/
theorem offShell_gki_zero {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) :
    kIdentityLHS B k z i = -∑ j with j ≠ i, (2 / (z j - z i)) * scatteringEq B k z j := by
  simpa [gkiLHS_zero, pow_one] using offShell_gki hB hk hz i 0

/-- Order `m = 0` off-shell K-identity rewritten with `(z i - z j)` denominators. -/
theorem offShell_gki_zero_sub {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) :
    kIdentityLHS B k z i = ∑ j with j ≠ i, (2 / (z i - z j)) * scatteringEq B k z j := by
  rw [offShell_gki_zero hB hk hz i, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _
    ↦ by rw [show z j - z i = -(z i - z j) by ring, div_neg]; ring

/-- Order `m = 1` off-shell generalized K-identity. -/
theorem offShell_gki_one {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) :
    2 * B (kVec k z i) (dkVec k z i) + B (k i) (dkVecIter 2 k z i) =
      -∑ j with j ≠ i, (2 / (z j - z i) ^ 2) * scatteringEq B k z j := by
  simpa [gkiLHS_one hB k z i] using offShell_gki hB hk hz i 1

/-- Order `m = 2` off-shell generalized K-identity. -/
theorem offShell_gki_two {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z) (i : Fin n) :
    B (dkVec k z i) (dkVec k z i) + B (kVec k z i) (dkVecIter 2 k z i) +
        (1 / 3 : 𝕜) * B (k i) (dkVecIter 3 k z i) =
      -∑ j with j ≠ i, (2 / (z j - z i) ^ 3) * scatteringEq B k z j := by
  simpa [gkiLHS_two hB k z i] using offShell_gki hB hk hz i 2

/-- Order `m = 0` on-shell K-identity: `K_i^2 + 2 k_i · ∂_i K_i = 0`. -/
theorem onShell_gki_zero {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z)
    (hspe : ∀ j, scatteringEq B k z j = 0) (i : Fin n) :
    B (kVec k z i) (kVec k z i) + 2 * B (k i) (dkVec k z i) = 0 := by
  rw [← kIdentityLHS_def, ← gkiLHS_zero]; exact onShell_gki hB hk hz hspe i 0

/-- Order `m = 1` on-shell generalized K-identity: `2 K_i · ∂_i K_i + k_i · ∂_i^2 K_i = 0`. -/
theorem onShell_gki_one {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z)
    (hspe : ∀ j, scatteringEq B k z j = 0) (i : Fin n) :
    2 * B (kVec k z i) (dkVec k z i) + B (k i) (dkVecIter 2 k z i) = 0 := by
  rw [← gkiLHS_one hB k z i]; exact onShell_gki hB hk hz hspe i 1

/-- Order `m = 2` on-shell generalized K-identity. -/
theorem onShell_gki_two {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z)
    (hspe : ∀ j, scatteringEq B k z j = 0) (i : Fin n) :
    B (dkVec k z i) (dkVec k z i) + B (kVec k z i) (dkVecIter 2 k z i) +
        (1 / 3 : 𝕜) * B (k i) (dkVecIter 3 k z i) = 0 := by
  rw [← gkiLHS_two hB k z i]; exact onShell_gki hB hk hz hspe i 2

end AlgebraicGKI

/-- Complex-analytic proof of `offShell_gki` over `ℂ` by matching Laurent coefficients. -/
theorem offShell_gki_analytic {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
    {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → ℂ} (hz : Function.Injective z) (i : Fin n)
    (m : ℕ) :
    gkiLHS B k z i m = -∑ j with j ≠ i, (2 / (z j - z i) ^ (m + 1)) * scatteringEq B k z j := by
  obtain ⟨r, hr_pos, hr_le⟩ := exists_min_pole_dist hz i
  let c : ℕ → ℂ := fun m ↦
    gkiLHS B k z i m - (-∑ j with j ≠ i, (2 / (z j - z i) ^ (m + 1)) * scatteringEq B k z j)
  have hzero := ofScalars_eq_zero_of_hasSum_nhdsNE (c := c) hr_pos fun w hwi hw ↦ by
    have hw_all : ∀ j ≠ i, ‖w - z i‖ < ‖z i - z j‖ := fun j hj ↦ lt_of_lt_of_le hw (hr_le j hj)
    have hw_ne : ∀ j, w ≠ z j := fun j hj ↦ by
      by_cases hji : j = i
      · exact hwi (hj.trans (congrArg z hji))
      · have hlt := hw_all j hji
        rw [hj, show z j - z i = -(z i - z j) by ring, norm_neg] at hlt; exact lt_irrefl _ hlt
    have hs1 := hasSum_kFun_sq_laurent hB k z i hwi hw_all
    rw [kFun_sq_eq_gFun_of_null hB hk hz hw_ne, hk i, zero_div, sub_zero] at hs1
    simpa [c, sub_self] using (hs1.sub (hasSum_gFun_laurent B k z i hw_all)).congr_fun
      fun m ↦ by ring
  exact sub_eq_zero.mp (congrFun hzero m)

/-- Off-shell generalized K-identity via `iteratedDeriv` of `t ↦ B (K_i(t)) (K_i(t))`. -/
theorem offShell_gki_iteratedDeriv {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    {k : Fin n → V} (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z)
    (i : Fin n) (m : ℕ) :
    2 / ((m + 1).factorial : 𝕜) * B (k i) (dkVecIter (m + 1) k z i) +
        (m.factorial : 𝕜)⁻¹ * iteratedDeriv m (fun t ↦ B (kVec k (Function.update z i t) i)
          (kVec k (Function.update z i t) i)) (z i) =
      -∑ j with j ≠ i, (2 / (z j - z i) ^ (m + 1)) * scatteringEq B k z j := by
  rw [← gkiLHS_eq_iteratedDeriv_kVec_update B k hz i m]; exact offShell_gki hB hk hz i m

/-- Off-shell generalized K-identity over normed `V` with `dkVecIter` also via `iteratedDeriv`. -/
theorem offShell_gki_iteratedDeriv_normed {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [NormedAddCommGroup V] [NormedSpace 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V}
    (hB : B.IsSymm) {k : Fin n → V} (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜}
    (hz : Function.Injective z) (i : Fin n) (m : ℕ) :
    2 / ((m + 1).factorial : 𝕜) *
          B (k i) (iteratedDeriv (m + 1) (fun t ↦ kVec k (Function.update z i t) i) (z i)) +
        (m.factorial : 𝕜)⁻¹ * iteratedDeriv m (fun t ↦ B (kVec k (Function.update z i t) i)
          (kVec k (Function.update z i t) i)) (z i) =
      -∑ j with j ≠ i, (2 / (z j - z i) ^ (m + 1)) * scatteringEq B k z j := by
  rw [iteratedDeriv_kVec_update k hz i (m + 1)]; exact offShell_gki_iteratedDeriv hB hk hz i m

/-- On-shell generalized K-identities in `iteratedDeriv` form. -/
theorem onShell_gki_iteratedDeriv {𝕜 V : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [AddCommGroup V] [Module 𝕜 V] {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm)
    {k : Fin n → V} (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z)
    (hspe : ∀ j, scatteringEq B k z j = 0) (i : Fin n) (m : ℕ) :
    2 / ((m + 1).factorial : 𝕜) * B (k i) (dkVecIter (m + 1) k z i) +
        (m.factorial : 𝕜)⁻¹ * iteratedDeriv m (fun t ↦ B (kVec k (Function.update z i t) i)
          (kVec k (Function.update z i t) i)) (z i) = 0 := by
  rw [offShell_gki_iteratedDeriv hB hk hz i m]; simp [hspe]

/-- Under the massless condition and scattering equations, `B (K(w)) (K(w))` vanishes. -/
theorem kFun_sq_eq_zero_of_null_of_onShell {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
    {n : ℕ} {B : LinearMap.BilinForm 𝕜 V} (hB : B.IsSymm) {k : Fin n → V}
    (hk : ∀ j, B (k j) (k j) = 0) {z : Fin n → 𝕜} (hz : Function.Injective z)
    (hspe : ∀ j, scatteringEq B k z j = 0) {w : 𝕜} (hw : ∀ j, w ≠ z j) :
    B (kFun k z w) (kFun k z w) = 0 := by
  rw [kFun_sq_eq_gFun_of_null hB hk hz hw, gFun_def]; simp [hspe]

/-- Extracting `k_i^2 = 0`, `ℰ_i = 0`, and `gkiLHS B k z i m = 0` from local vanishing of `K(w)^2`
near `z i`. -/
theorem pole_coeffs_and_gki_eq_zero_of_kFun_sq_eventually_zero {V : Type*} [AddCommGroup V]
    [Module ℂ V] {n : ℕ} {B : LinearMap.BilinForm ℂ V} (hB : B.IsSymm) (k : Fin n → V)
    {z : Fin n → ℂ} (hz : Function.Injective z) (i : Fin n)
    (hzero : ∀ᶠ w in 𝓝[≠] (z i), B (kFun k z w) (kFun k z w) = 0) :
    B (k i) (k i) = 0 ∧ scatteringEq B k z i = 0 ∧ ∀ m : ℕ, gkiLHS B k z i m = 0 := by
  have hk0 : kReg k z i = kRegRem 0 k z i := funext fun w ↦ by simp [kReg_def, kRegRem_def]
  have hcb : ContinuousAt (fun w ↦ B (k i) (kReg k z i w)) (z i) := by
    rw [hk0]; exact (analyticAt_bilin_kRegRem B k hz i 0 (k i)).continuousAt
  have hcr : ContinuousAt (fun w ↦ B (kReg k z i w) (kReg k z i w)) (z i) := by
    rw [hk0]; exact (analyticAt_bilin_kRegRem_sq B k hz i 0).continuousAt
  have hid : ContinuousAt (fun w : ℂ ↦ w - z i) (z i) := continuousAt_id.sub continuousAt_const
  have hlim0 (g : ℂ → ℂ) :
      Filter.Tendsto (fun w ↦ g w * B (kFun k z w) (kFun k z w)) (𝓝[≠] (z i)) (𝓝 0) :=
    Filter.Tendsto.congr' (by filter_upwards [hzero] with w hw; simp [hw]) tendsto_const_nhds
  have hki2 : B (k i) (k i) = 0 := by
    have hc : ContinuousAt (fun w ↦ B (k i) (k i) + 2 * (w - z i) * B (k i) (kReg k z i w) +
        (w - z i) ^ 2 * B (kReg k z i w) (kReg k z i w)) (z i) :=
      (continuousAt_const.add ((continuousAt_const.mul hid).mul hcb)).add ((hid.pow 2).mul hcr)
    refine tendsto_nhds_unique (((by simpa [sub_self] using hc.tendsto : Filter.Tendsto _ _
      (𝓝 (B (k i) (k i)))).mono_left nhdsWithin_le_nhds).congr' ?_) (hlim0 fun w ↦ (w - z i) ^ 2)
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [bilin_pole_add_kReg hB]; field_simp [sub_ne_zero.mpr hw]
  have hse : scatteringEq B k z i = 0 := by
    have hc : ContinuousAt (fun w ↦ 2 * B (k i) (kReg k z i w) +
        (w - z i) * B (kReg k z i w) (kReg k z i w)) (z i) :=
      (continuousAt_const.mul hcb).add (hid.mul hcr)
    refine (mul_eq_zero.mp (tendsto_nhds_unique (((by
      simpa [sub_self, kReg_at_pole, scatteringEq_def] using hc.tendsto :
        Filter.Tendsto _ _ (𝓝 (2 * scatteringEq B k z i))).mono_left
      nhdsWithin_le_nhds).congr' ?_) (hlim0 fun w ↦ w - z i))).resolve_left two_ne_zero
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [bilin_pole_add_kReg hB, hki2, zero_div, zero_add]; field_simp [sub_ne_zero.mpr hw]
  refine ⟨hki2, hse, fun m ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_le⟩ := exists_min_pole_dist hz i
  obtain ⟨s, hs, hsz⟩ := Filter.eventually_iff_exists_mem.mp hzero
  obtain ⟨t, ht, hts⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hs
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhds_iff.mp ht
  exact congrFun (ofScalars_eq_zero_of_hasSum_nhdsNE (lt_min hr_pos hδ_pos) fun w hwi hw ↦ by
    have hs := hasSum_kFun_sq_laurent hB k z i hwi fun j hj ↦
      lt_of_lt_of_le (lt_of_lt_of_le hw (min_le_left _ _)) (hr_le j hj)
    have h0 : B (kFun k z w) (kFun k z w) = 0 := hsz w (hts
      ⟨hδ_sub (by simpa [Metric.mem_ball, dist_eq_norm] using
        lt_of_lt_of_le hw (min_le_right _ _)), hwi⟩)
    rwa [h0, hki2, hse, zero_div, sub_zero, mul_zero, zero_div, sub_zero] at hs) m

end GeneralizedKIdentities

end Papers.arxiv_2608_28311
