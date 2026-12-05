module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Biagio Ricceri, "A multiplicity theorem for
   a class of nonlocal elliptic equations involving even nonlinearities", arXiv:2607.17969,
   https://arxiv.org/abs/2607.17969. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_17969.Defs
public import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nemytskii Operators and Weak-to-Norm Continuity of `DN`

This module establishes the variational calculus properties for the nonlocal Dirichlet problem
`(P)` in Biagio Ricceri, *"A multiplicity theorem for a class of nonlocal elliptic equations
involving even nonlinearities"* (`arXiv:2607.17969`), Section 1 and Section 2 (Zeidler's
Palais--Smale criterion).

## Main declarations

* `integrableOn_primitive_valLp`, `integrableOn_mul_valLp`: integrability on `\Omega` of the
  composed primitives `F(x, u(x))` and products `f(x, u(x)) v(x)` for `f \in \mathcal{A}` and
  `u, v \in H^1_0(\Omega)`.
* `nemytskiiPotential`, `nemytskiiDeriv`, `tendsto_nemytskiiDeriv_of_weaklyConvergent`,
  `hasFDerivAt_nemytskiiPotential`, `contDiff_nemytskiiPotential`,
  `tendsto_nemytskiiPotential_of_weaklyConvergent`, `bddAbove_nemytskiiPotential_closedBall`:

## Source correspondence

* `even.tex` lines 48–55: regularity (`C^1`) and sequential weak continuity of `J`, and
  identification of weak solutions of `(P)` with critical points of `\Phi`.

## Formalization Notes

* None.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_17969

open MeasureTheory TopologicalSpace Filter
open scoped InnerProductSpace ENNReal NNReal Topology BoundedContinuousFunction

section Nemytskii

variable {n : ℕ} [NeZero n] {Omega : Opens (EuclideanSpace ℝ (Fin n))}
variable [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))]

omit [NeZero n] in
/-- The restriction of Lebesgue measure to a bounded open set `\Omega` is finite. -/
theorem isFiniteMeasure_restrict_omega :
    IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) := by
  have hbdd : Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))) := Fact.out
  exact ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩

/-- The `L^2(\Omega)` representative of `0 \in H^1_0(\Omega)` vanishes a.e. -/
theorem valLp_zero_ae :
    DirichletH10.valLp (0 : DirichletH10 Omega) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega] 0 := by
  rw [map_zero]; exact Lp.coeFn_zero ℝ 2 _

/-- The `L^2(\Omega)` representative of `-u` agrees a.e. with `-valLp u`. -/
theorem valLp_neg_ae (u : DirichletH10 Omega) :
    DirichletH10.valLp (-u) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega]
      fun x ↦ -DirichletH10.valLp u x := by
  rw [map_neg]; exact Lp.coeFn_neg (DirichletH10.valLp u)

/-- The `L^2(\Omega)` representative of `u + v` agrees a.e. with `valLp u + valLp v`. -/
theorem valLp_add_ae (u v : DirichletH10 Omega) :
    DirichletH10.valLp (u + v) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega]
      fun x ↦ DirichletH10.valLp u x + DirichletH10.valLp v x := by
  rw [map_add]; exact Lp.coeFn_add (DirichletH10.valLp u) (DirichletH10.valLp v)

/-- The `L^2(\Omega)` representative of `c • u` agrees a.e. with `c * valLp u`. -/
theorem valLp_smul_ae (c : ℝ) (u : DirichletH10 Omega) :
    DirichletH10.valLp (c • u) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega]
      fun x ↦ c * DirichletH10.valLp u x := by
  rw [map_smul]; exact Lp.coeFn_smul c (DirichletH10.valLp u)

/-- The `L^2(\Omega)` representative of `u + s • v` agrees a.e. with `valLp u + s * valLp v`. -/
theorem valLp_add_smul_ae (u : DirichletH10 Omega) (s : ℝ) (v : DirichletH10 Omega) :
    DirichletH10.valLp (u + s • v) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega]
      fun x ↦ DirichletH10.valLp u x + s * DirichletH10.valLp v x := by
  filter_upwards [valLp_add_ae u (s • v), valLp_smul_ae s v] with x h1 h2; rw [h1, h2]

omit [NeZero n] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))] in
private lemma tendsto_riemannSum_intervalIntegral {φ : ℝ → ℝ} (hφ : Continuous φ) (t : ℝ) :
    Tendsto
      (fun N : ℕ ↦ (t / ((N : ℝ) + 1)) *
        ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1) * t))
      atTop (𝓝 (∫ s in (0 : ℝ)..t, φ s)) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  by_cases ht : t = 0
  · subst ht; exact ⟨0, fun N _ ↦ by simp [hε]⟩
  · have ht_pos : 0 < |t| := abs_pos.mpr ht
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_uIcc.uniformContinuousOn_of_continuous hφ.continuousOn)
      (ε / (2 * |t|)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|t| / δ)
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    let step : ℝ := t / ((N : ℝ) + 1); let pts : ℕ → ℝ := fun k ↦ (k : ℝ) * step
    have hpts0 : pts 0 = 0 := by simp [pts]
    have hptsN : pts (N + 1) = t := by dsimp [pts, step]; push_cast; field_simp [hN1_pos.ne']
    have hint_sum : (∫ s in (0 : ℝ)..t, φ s) =
        ∑ k ∈ Finset.range (N + 1), ∫ s in (pts k)..(pts (k + 1)), φ s := by
      rw [← hpts0, ← hptsN]; symm
      exact intervalIntegral.sum_integral_adjacent_intervals (fun k _ ↦ hφ.intervalIntegrable _ _)
    have hriem_sum : (t / ((N : ℝ) + 1)) *
        ∑ k ∈ Finset.range (N + 1), φ ((k : ℝ) / ((N : ℝ) + 1) * t) =
        ∑ k ∈ Finset.range (N + 1), ∫ _ in (pts k)..(pts (k + 1)), φ (pts k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]
      have hdiff : pts (k + 1) - pts k = step := by dsimp [pts]; push_cast; ring
      have harg : (k : ℝ) / ((N : ℝ) + 1) * t = pts k := by dsimp [pts, step]; ring
      rw [hdiff, harg]
    rw [dist_comm, Real.dist_eq, hint_sum, hriem_sum, ← Finset.sum_sub_distrib, ← Real.norm_eq_abs]
    have hstep_lt : |step| < δ := by
      dsimp [step]; rw [abs_div, abs_of_pos hN1_pos, div_lt_iff₀ hN1_pos]
      have h1 : |t| < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN₀
      have h2 : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
      nlinarith
    have hpts_mem : ∀ k ≤ N + 1, pts k ∈ Set.uIcc (0 : ℝ) t := by
      intro k hk
      have hk0 : (0 : ℝ) ≤ (k : ℝ) / ((N : ℝ) + 1) := by positivity
      have hk1 : (k : ℝ) / ((N : ℝ) + 1) ≤ 1 := by rw [div_le_one hN1_pos]; exact_mod_cast hk
      rw [(by dsimp [pts, step]; ring : pts k = ((k : ℝ) / ((N : ℝ) + 1)) * t)]
      rcases le_total 0 t with ht0 | ht0
      · rw [Set.uIcc_of_le ht0, Set.mem_Icc]
        exact ⟨mul_nonneg hk0 ht0, mul_le_of_le_one_left ht0 hk1⟩
      · rw [Set.uIcc_of_ge ht0, Set.mem_Icc]
        exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hk0 ht0⟩
    have hterm_le : ∀ k ∈ Finset.range (N + 1),
        ‖(∫ s in (pts k)..(pts (k + 1)), φ s) -
          (∫ _ in (pts k)..(pts (k + 1)), φ (pts k))‖ ≤ (ε / (2 * |t|)) * |step| := by
      intro k hk
      have hk_lt : k < N + 1 := Finset.mem_range.mp hk
      rw [← intervalIntegral.integral_sub (hφ.intervalIntegrable _ _) intervalIntegrable_const]
      have hdiff_eq : pts (k + 1) - pts k = step := by dsimp [pts]; push_cast; ring
      have hbound : ‖∫ s in (pts k)..(pts (k + 1)), (φ s - φ (pts k))‖ ≤
          (ε / (2 * |t|)) * |pts (k + 1) - pts k| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s hs ↦ ?_
      · rwa [hdiff_eq] at hbound
      · rw [Real.norm_eq_abs, ← Real.dist_eq]
        refine (hδ s (Set.uIcc_subset_uIcc (hpts_mem k hk_lt.le) (hpts_mem (k + 1) hk_lt)
          (Set.Ioc_subset_Icc_self hs)) (pts k) (hpts_mem k hk_lt.le) ?_).le
        rw [Real.dist_eq]
        have hs_sub : |s - pts k| ≤ |pts (k + 1) - pts k| := by
          rw [Set.mem_uIoc] at hs
          rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg (sub_nonneg.mpr h1.le),
              abs_of_nonneg (sub_nonneg.mpr (h1.le.trans h2))]; linarith
          · rw [abs_of_nonpos (sub_nonpos.mpr h2),
              abs_of_nonpos (sub_nonpos.mpr (h1.le.trans h2))]; linarith
        rw [hdiff_eq] at hs_sub; exact hs_sub.trans_lt hstep_lt
    calc
      ‖∑ k ∈ Finset.range (N + 1),
          ((∫ s in (pts k)..(pts (k + 1)), φ s) -
            (∫ _ in (pts k)..(pts (k + 1)), φ (pts k)))‖
        ≤ ∑ k ∈ Finset.range (N + 1),
            ‖(∫ s in (pts k)..(pts (k + 1)), φ s) -
              (∫ _ in (pts k)..(pts (k + 1)), φ (pts k))‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range (N + 1), (ε / (2 * |t|)) * |step| := Finset.sum_le_sum hterm_le
      _ = ε / 2 := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          dsimp [step]; rw [abs_div, abs_of_pos hN1_pos]; field_simp [hN1_pos.ne', ht_pos.ne']
      _ < ε := half_lt_self hε

omit [NeZero n] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))] in
private lemma aestronglyMeasurable_caratheodory_comp
    {α : Type*} {m : MeasurableSpace α} {μ : Measure α}
    {φ : α → ℝ → ℝ} (hmeas_c : ∀ c : ℝ, AEStronglyMeasurable (fun x ↦ φ x c) μ)
    (hcont_ae : ∀ᵐ x ∂μ, Continuous (φ x))
    {w : α → ℝ} (hw : AEStronglyMeasurable w μ) :
    AEStronglyMeasurable (fun x ↦ φ x (w x)) μ := by
  classical
  let w₀ := hw.mk w; have hw₀_meas : Measurable w₀ := hw.measurable_mk
  refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ))
    (f := fun k x ↦ φ x (SimpleFunc.approxOn w₀ hw₀_meas Set.univ 0 trivial k x))
    (fun k ↦ ?_) ?_
  · let s := SimpleFunc.approxOn w₀ hw₀_meas Set.univ 0 trivial k
    have heq : (fun x ↦ φ x (s x)) =
        fun x ↦ ∑ c ∈ s.range, (s ⁻¹' {c}).indicator (fun z ↦ φ z c) x := by
      ext x; rw [Finset.sum_indicator_eq_sum_filter]
      have h1 : (Finset.filter (fun c ↦ x ∈ s ⁻¹' {c}) s.range) = {s x} := by
        ext c; simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ SimpleFunc.mem_range_self s x, h.symm⟩⟩
      rw [h1, Finset.sum_singleton]
    rw [heq]
    exact (Finset.aestronglyMeasurable_sum s.range fun c _ ↦
      (hmeas_c c).indicator (s.measurableSet_preimage {c})).congr
      (Filter.Eventually.of_forall fun x ↦ Finset.sum_apply x s.range _)
  · filter_upwards [hcont_ae, hw.ae_eq_mk] with x hcont hxw
    rw [hxw]
    exact (hcont.tendsto (w₀ x)).comp (SimpleFunc.tendsto_approxOn hw₀_meas trivial (by simp))

omit [NeZero n] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))] in
/-- Carathéodory composition measurability for the primitive `F(x, u(x))`. -/
theorem aestronglyMeasurable_primitive_comp
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : IsCaratheodoryOn Omega f)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)) :
    AEStronglyMeasurable (fun x ↦ primitive f x (u x))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) := by
  refine aestronglyMeasurable_caratheodory_comp (fun c ↦ ?_) ?_ hu
  · let R : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun N x ↦
      (c / ((N : ℝ) + 1)) * ∑ k ∈ Finset.range (N + 1), f x ((k : ℝ) / ((N : ℝ) + 1) * c)
    refine aestronglyMeasurable_of_tendsto_ae (u := (atTop : Filter ℕ)) (f := R) (fun N ↦ ?_) ?_
    · exact ((Finset.aestronglyMeasurable_sum (Finset.range (N + 1)) fun k _ ↦
        hf.aestronglyMeasurable ((k : ℝ) / ((N : ℝ) + 1) * c)).const_mul
        (c / ((N : ℝ) + 1))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp [R, Finset.sum_apply])
    · filter_upwards [((isCaratheodoryOn_def Omega f).mp hf).2] with x hcont
      rw [primitive_def]; exact tendsto_riemannSum_intervalIntegral hcont c
  · filter_upwards [((isCaratheodoryOn_def Omega f).mp hf).2] with x hcont
    exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_primitive hcont t).continuousAt

omit [NeZero n] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))] in
/-- Carathéodory composition measurability on product spaces `\Omega \times \mathbb{R}`. -/
theorem aestronglyMeasurable_prod_comp
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : IsCaratheodoryOn Omega f)
    {ν : Measure ℝ}
    {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hw : AEStronglyMeasurable w
      (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega).prod ν)) :
    AEStronglyMeasurable (fun p ↦ f p.1 (w p))
      (((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega).prod ν) :=
  aestronglyMeasurable_caratheodory_comp
    (fun c ↦ (hf.aestronglyMeasurable c).comp_fst)
    (Measure.quasiMeasurePreserving_fst.ae ((isCaratheodoryOn_def Omega f).mp hf).2) hw

omit [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))] in
/-- Subcriticality of the conjugate Sobolev exponent `q + 1` when `0 < q < (n+2)/(n-2)`. -/
theorem subcritical_q_add_one {q : ℝ} (hq0 : 0 < q) (hn2 : 2 ≤ n)
    (hqn : 2 < n → q < ((n : ℝ) + 2) / ((n : ℝ) - 2)) :
    let p : ℝ≥0∞ := ENNReal.ofReal (q + 1)
    Fact (1 ≤ p) ∧ p ≠ ∞ ∧ (2 : ℝ≥0∞)⁻¹ < p⁻¹ + (n : ℝ≥0∞)⁻¹ := by
  intro p
  have hp_pos : (0 : ℝ) < q + 1 := by linarith
  refine ⟨⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)⟩,
    ENNReal.ofReal_ne_top, ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hinv_eq : p⁻¹ + (n : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((q + 1)⁻¹ + (n : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_inv_of_pos hp_pos, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_inv_of_pos hn_pos,
      ← ENNReal.ofReal_add (inv_nonneg.mpr hp_pos.le) (inv_nonneg.mpr hn_pos.le)]
  have htwo_inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
    rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num)]
  rw [htwo_inv, hinv_eq, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
  rcases eq_or_lt_of_le hn2 with rfl | hgt2
  · norm_num; exact hp_pos
  · have hq_lt : q < ((n : ℝ) + 2) / ((n : ℝ) - 2) := hqn hgt2
    have hn_sub_pos : (0 : ℝ) < (n : ℝ) - 2 := by
      have : (2 : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hgt2; linarith
    have hq1_lt : q + 1 < (2 * (n : ℝ)) / ((n : ℝ) - 2) := by
      rw [lt_div_iff₀ hn_sub_pos] at hq_lt ⊢; linarith
    have hmul : (q + 1) * ((n : ℝ) - 2) < 2 * (n : ℝ) := (lt_div_iff₀ hn_sub_pos).mp hq1_lt
    rw [inv_add_inv hp_pos.ne' hn_pos.ne', lt_div_iff₀ (mul_pos hp_pos hn_pos)]; linarith

omit [NeZero n] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))] in
/-- Polynomial growth bound `|F(x, t)| \le 2 C (1 + |t|^{q+1})` from
`|f(x, s)| \le C (1 + |s|^q)`. -/
theorem abs_primitive_le_of_rpow_bound
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {q C : ℝ}
    (hq : 0 < q) (hC : 0 ≤ C)
    (hbound : ∀ s : ℝ, |f x s| ≤ C * (1 + |s| ^ q)) (t : ℝ) :
    |primitive f x t| ≤ 2 * C * (1 + |t| ^ (q + 1)) := by
  have hq1_pos : 0 < q + 1 := by linarith
  have hq1_ge1 : (1 : ℝ) ≤ q + 1 := by linarith
  have haux : ∀ r : ℝ, 0 ≤ r →
      (∫ s in (0 : ℝ)..r, C * (1 + s ^ q)) = C * (r + r ^ (q + 1) / (q + 1)) := by
    intro r hr
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) r,
        HasDerivAt (fun y : ℝ ↦ C * (y + y ^ (q + 1) / (q + 1))) (C * (1 + s ^ q)) s := by
      intro s hs; rw [Set.uIcc_of_le hr] at hs
      have h1 : HasDerivAt (fun y : ℝ ↦ y ^ (q + 1)) ((q + 1) * s ^ ((q + 1) - 1)) s :=
        Real.hasDerivAt_rpow_const (Or.inr hq1_ge1)
      have h2 : HasDerivAt (fun y : ℝ ↦ y ^ (q + 1) / (q + 1)) (s ^ q) s := by
        convert h1.div_const (q + 1) using 1
        rw [(by ring : (q + 1) - 1 = q), mul_div_cancel_left₀ _ hq1_pos.ne']
      exact ((hasDerivAt_id s).add h2).const_mul C
    have hint : IntervalIntegrable (fun s : ℝ ↦ C * (1 + s ^ q)) volume 0 r := by
      refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le hr]
      exact continuousOn_const.mul
        (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [Real.zero_rpow hq1_pos.ne']
  have hstep : |primitive f x t| ≤ C * (|t| + |t| ^ (q + 1) / (q + 1)) := by
    rcases le_total 0 t with ht | ht
    · rw [primitive_def, abs_of_nonneg ht, ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_ ?_).trans_eq (haux t ht)
      · filter_upwards with s hs
        rw [Real.norm_eq_abs]
        exact (hbound s).trans_eq (by rw [abs_of_nonneg hs.1.le])
      · refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ht]
        exact continuousOn_const.mul
          (continuousOn_const.add (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hq.le))
    · rw [primitive_def, intervalIntegral.integral_symm, abs_neg, abs_of_nonpos ht,
        ← Real.norm_eq_abs]
      have hcomp := intervalIntegral.integral_comp_neg
        (fun s : ℝ ↦ C * (1 + (-s) ^ q)) (a := 0) (b := -t)
      simp only [neg_neg, neg_zero] at hcomp
      refine (intervalIntegral.norm_integral_le_of_norm_le ht ?_ ?_).trans_eq
        (hcomp.symm.trans (haux (-t) (neg_nonneg.mpr ht)))
      · filter_upwards with s hs
        rw [Real.norm_eq_abs, (abs_of_nonpos hs.2).symm]; exact hbound s
      · refine ContinuousOn.intervalIntegrable ?_; rw [Set.uIcc_of_le ht]
        exact continuousOn_const.mul (continuousOn_const.add
          (continuousOn_neg.rpow_const fun _ hs ↦ Or.inr (by linarith [hs.2])))
  have hdiv := div_le_self (Real.rpow_nonneg (abs_nonneg t) (q + 1)) hq1_ge1
  have hlin : |t| ≤ 1 + |t| ^ (q + 1) := by
    rcases le_total |t| 1 with ht1 | ht1
    · linarith [Real.rpow_nonneg (abs_nonneg t) (q + 1)]
    · have hpow : |t| ≤ |t| ^ (q + 1) := by
        simpa using Real.rpow_le_rpow_of_exponent_le ht1 hq1_ge1
      linarith
  exact hstep.trans (by nlinarith)

omit [NeZero n] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))] in
/-- Local bound `|F(x, t)| \le r M` for `|t| \le r` when `|f(x, s)| \le M` on `[-r, r]`. -/
theorem abs_primitive_le_of_local_bound
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} {r M : ℝ}
    (hr : 0 < r) (hbound : ∀ s : ℝ, |s| ≤ r → |f x s| ≤ M) {t : ℝ} (ht : |t| ≤ r) :
    |primitive f x t| ≤ r * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hbound 0 (by rw [abs_zero]; exact hr.le))
  rw [primitive_def]
  rcases le_total 0 t with hpos | hneg
  · rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun _ ↦ M) hpos ?_ intervalIntegrable_const).trans ?_
    · filter_upwards with s hs; rw [Real.norm_eq_abs]
      refine hbound s ?_; rw [abs_of_nonneg hs.1.le]
      exact hs.2.trans ((abs_of_nonneg hpos).symm ▸ ht)
    · simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      exact mul_le_mul_of_nonneg_right (by rwa [abs_of_nonneg hpos] at ht) hM_nn
  · rw [intervalIntegral.integral_symm, abs_neg, ← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun _ ↦ M) hneg ?_ intervalIntegrable_const).trans ?_
    · filter_upwards with s hs; rw [Real.norm_eq_abs]
      refine hbound s ?_; rw [abs_of_nonpos hs.2]
      have hle : -t ≤ r := by rwa [abs_of_nonpos hneg] at ht
      linarith [hs.1]
    · simp only [intervalIntegral.integral_const, smul_eq_mul, zero_sub]
      exact mul_le_mul_of_nonneg_right (by rwa [abs_of_nonpos hneg] at ht) hM_nn

omit [NeZero n] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))] in
/-- Elementary Young-type inequality `a^q b \le a^{q+1} + b^{q+1}` for `q > 0`, `a, b \ge 0`. -/
theorem rpow_mul_le_young {q a b : ℝ} (hq : 0 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ q * b ≤ a ^ (q + 1) + b ^ (q + 1) := by
  have hq1_pos : 0 < q + 1 := by linarith
  let w₁ : ℝ := q / (q + 1); let w₂ : ℝ := 1 / (q + 1)
  have hw : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [hq1_pos.ne']
  have hy := Real.geom_mean_le_arith_mean2_weighted (by positivity : 0 ≤ w₁)
    (by positivity : 0 ≤ w₂) (Real.rpow_nonneg ha (q + 1)) (Real.rpow_nonneg hb (q + 1)) hw
  have h1 : (a ^ (q + 1)) ^ w₁ = a ^ q := by
    rw [← Real.rpow_mul ha]; congr 1; dsimp [w₁]; field_simp [hq1_pos.ne']
  have h2 : (b ^ (q + 1)) ^ w₂ = b := by
    rw [← Real.rpow_mul hb, (by dsimp [w₂]; field_simp [hq1_pos.ne'] : (q + 1) * w₂ = 1),
      Real.rpow_one]
  rw [h1, h2] at hy
  have hw₁_le : w₁ ≤ 1 := by dsimp [w₁]; rw [div_le_one hq1_pos]; linarith
  have hw₂_le : w₂ ≤ 1 := by dsimp [w₂]; rw [div_le_one hq1_pos]; linarith
  exact hy.trans (by nlinarith [Real.rpow_nonneg ha (q + 1), Real.rpow_nonneg hb (q + 1)])

omit [NeZero n] [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin n))))] in
private lemma integral_rpow_eq_norm_rpow {p : ℝ≥0∞}
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞)
    (g : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)) :
    (∫ x in Omega, |g x| ^ p.toReal) = ‖g‖ ^ p.toReal := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have heq : (∫ x in Omega, |g x| ^ p.toReal) = ∫ x in Omega, ‖g x‖ ^ p.toReal := by
    simp only [Real.norm_eq_abs]
  rw [heq, Lp.norm_def, (Lp.memLp g).eLpNorm_eq_integral_rpow_norm hp0 hp_top,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg
      (norm_nonneg _) _) _),
    ← Real.rpow_mul (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
    inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]

/-- Integrability of `|u(x)|^{q+1}` on `\Omega` for `u \in H^1_0(\Omega)` and subcritical `q`. -/
theorem integrable_valLp_rpow_q1 {q : ℝ} (hq0 : 0 < q) (hn2 : 2 ≤ n)
    (hqn : 2 < n → q < ((n : ℝ) + 2) / ((n : ℝ) - 2)) (u : DirichletH10 Omega) :
    Integrable (fun x ↦ |DirichletH10.valLp u x| ^ (q + 1))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) := by
  obtain ⟨_, hp_ne_top, hpq⟩ := subcritical_q_add_one hq0 hn2 hqn
  let p : ℝ≥0∞ := ENNReal.ofReal (q + 1)
  have hmem := DirichletH10.memLp_valLp_of_subcritical hp_ne_top hpq u
  have hp_ne_zero : p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hp_toReal : p.toReal = q + 1 := ENNReal.toReal_ofReal (by linarith)
  have h0 : Integrable (fun x ↦ |DirichletH10.valLp u x| ^ p.toReal)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) := by
    simpa only [Real.norm_eq_abs] using hmem.integrable_norm_rpow hp_ne_zero hp_ne_top
  rwa [hp_toReal] at h0

/-- Sobolev norm bound for `\int_\Omega |u(x)|^{q+1}\,dx`. -/
theorem integral_valLp_rpow_q1_le {q : ℝ} (hq0 : 0 < q)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_toReal : p.toReal = q + 1)
    (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (hpq : (2 : ℝ≥0∞)⁻¹ < p⁻¹ + (n : ℝ≥0∞)⁻¹) (u : DirichletH10 Omega) :
    (∫ x in Omega, |DirichletH10.valLp u x| ^ (q + 1)) ≤
      (‖DirichletH10.subcriticalLp (Omega := Omega) hp_ne_top hpq‖ * ‖u‖) ^ (q + 1) := by
  let T := DirichletH10.subcriticalLp (Omega := Omega) hp_ne_top hpq
  have hae : (fun x ↦ |DirichletH10.valLp u x| ^ (q + 1)) =ᵐ[
      (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega]
      fun x ↦ |T u x| ^ p.toReal := by
    filter_upwards [DirichletH10.subcriticalLp_ae_eq_valLp hp_ne_top hpq u] with x hx
    rw [hx, hp_toReal]
  rw [integral_congr_ae hae, integral_rpow_eq_norm_rpow hp_ne_zero hp_ne_top, hp_toReal]
  exact Real.rpow_le_rpow (norm_nonneg _) (T.le_opNorm u) (by linarith)

private lemma integral_abs_valLp_le (u : DirichletH10 Omega) :
    (∫ x in Omega, |DirichletH10.valLp u x|) ≤
      (volume (Omega : Set (EuclideanSpace ℝ (Fin n)))).toReal ^ (1 / (2 : ℝ)) *
        (‖DirichletH10.valLp (Omega := Omega)‖ * ‖u‖) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  let oneLp : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ))
  let absVLp : Lp ℝ 2 μ := |DirichletH10.valLp u|
  have h1_norm : ‖oneLp‖ =
      (volume (Omega : Set (EuclideanSpace ℝ (Fin n)))).toReal ^ (1 / (2 : ℝ)) := by
    rw [Lp.norm_def, (Lp.memLp oneLp).eLpNorm_eq_integral_rpow_norm two_ne_zero (by norm_num)]
    have hint1 : (∫ x, ‖oneLp x‖ ^ (2 : ℝ≥0∞).toReal ∂μ) =
        (volume (Omega : Set (EuclideanSpace ℝ (Fin n)))).toReal := by
      have hae : (fun x ↦ ‖oneLp x‖ ^ (2 : ℝ≥0∞).toReal) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x hx; rw [hx]; simp
      rw [integral_congr_ae hae, MeasureTheory.integral_const]; simp [μ, Measure.real]
    rw [hint1]; norm_num [ENNReal.toReal_ofReal (by positivity :
      (0 : ℝ) ≤ (volume (Omega : Set (EuclideanSpace ℝ (Fin n)))).toReal ^ (1 / (2 : ℝ)))]
  have habs_norm : ‖absVLp‖ = ‖DirichletH10.valLp u‖ := by
    rw [Lp.norm_def, Lp.norm_def]; congr 1
    exact (eLpNorm_congr_ae (Lp.coeFn_abs (DirichletH10.valLp u))).trans
      (MeasureTheory.eLpNorm_norm (DirichletH10.valLp u) (Lp.aestronglyMeasurable _))
  have hinner_eq : ⟪oneLp, absVLp⟫_ℝ = ∫ x in Omega, |DirichletH10.valLp u x| := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp,
      Lp.coeFn_abs (DirichletH10.valLp u)] with x hx1 hx2
    rw [hx1, hx2, RCLike.inner_apply, conj_trivial, mul_one]
  rw [← hinner_eq, ← h1_norm]
  exact (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (habs_norm.trans_le (DirichletH10.valLp.le_opNorm u))
      (norm_nonneg _))

/-- For `f \in \mathcal{A}` and `u \in H^1_0(\Omega)`, the composed primitive
`x \mapsto F(x, u(x))` is integrable on `\Omega`. -/
theorem integrableOn_primitive_valLp
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (u : DirichletH10 Omega) :
    IntegrableOn (fun x ↦ primitive f x (DirichletH10.valLp u x)) Omega volume := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  have hmeas : AEStronglyMeasurable (fun x ↦ primitive f x (DirichletH10.valLp u x)) μ :=
    aestronglyMeasurable_primitive_comp hf.isCaratheodoryOn (Lp.aestronglyMeasurable _)
  by_cases hn2 : 2 ≤ n
  · obtain ⟨_, q, C, hq0, hqn, hC, hbound⟩ := (inClassA_iff_of_two_le hn2 Omega f).mp hf
    refine (((integrable_const (1 : ℝ)).add
      (integrable_valLp_rpow_q1 hq0 hn2 hqn u)).const_mul (2 * C)).mono' hmeas ?_
    filter_upwards [hbound] with x hbx
    rw [Real.norm_eq_abs]; exact abs_primitive_le_of_rpow_bound hq0 hC hbx _
  · have hn_ne : n ≠ 0 := NeZero.ne n
    have hn1 : n = 1 := by omega
    subst hn1
    obtain ⟨_, hprof⟩ := (inClassA_iff_of_lt_two (by decide) Omega f).mp hf
    obtain ⟨C_inf, _, hmorrey⟩ := DirichletH10.morreySupBound (Omega := Omega)
    let r : ℝ := C_inf * ‖u‖ + 1
    obtain ⟨h, hh_int, hh_bound⟩ := hprof r (by positivity)
    refine (hh_int.const_mul r).mono' hmeas ?_
    filter_upwards [hmorrey u, hh_bound] with x hux hbx
    rw [Real.norm_eq_abs]
    exact abs_primitive_le_of_local_bound (by positivity) hbx (by dsimp [r]; linarith)

/-- For `f \in \mathcal{A}` and `u, v \in H^1_0(\Omega)`, the product
`x \mapsto f(x, u(x)) v(x)` is integrable on `\Omega`. -/
theorem integrableOn_mul_valLp
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (u v : DirichletH10 Omega) :
    IntegrableOn (fun x ↦ f x (DirichletH10.valLp u x) * DirichletH10.valLp v x) Omega volume := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  have hmeas : AEStronglyMeasurable
      (fun x ↦ f x (DirichletH10.valLp u x) * DirichletH10.valLp v x) μ :=
    (hf.isCaratheodoryOn.aestronglyMeasurable_comp (Lp.aestronglyMeasurable _)).mul
      (Lp.aestronglyMeasurable _)
  by_cases hn2 : 2 ≤ n
  · obtain ⟨_, q, C, hq0, hqn, hC, hbound⟩ := (inClassA_iff_of_two_le hn2 Omega f).mp hf
    have hint_v1 : Integrable (fun x ↦ |DirichletH10.valLp v x|) μ :=
      ((Lp.memLp (DirichletH10.valLp v)).integrable one_le_two).norm
    refine ((hint_v1.add ((integrable_valLp_rpow_q1 hq0 hn2 hqn u).add
      (integrable_valLp_rpow_q1 hq0 hn2 hqn v))).const_mul C).mono' hmeas ?_
    filter_upwards [hbound] with x hbx
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |f x (DirichletH10.valLp u x)| * |DirichletH10.valLp v x|
        ≤ (C * (1 + |DirichletH10.valLp u x| ^ q)) * |DirichletH10.valLp v x| :=
          mul_le_mul_of_nonneg_right (hbx _) (abs_nonneg _)
      _ = C * (|DirichletH10.valLp v x| +
            |DirichletH10.valLp u x| ^ q * |DirichletH10.valLp v x|) := by ring
      _ ≤ C * (|DirichletH10.valLp v x| +
            (|DirichletH10.valLp u x| ^ (q + 1) + |DirichletH10.valLp v x| ^ (q + 1))) := by
          gcongr; exact rpow_mul_le_young hq0 (abs_nonneg _) (abs_nonneg _)
  · have hn_ne : n ≠ 0 := NeZero.ne n
    have hn1 : n = 1 := by omega
    subst hn1
    obtain ⟨_, hprof⟩ := (inClassA_iff_of_lt_two (by decide) Omega f).mp hf
    obtain ⟨C_inf, _, hmorrey⟩ := DirichletH10.morreySupBound (Omega := Omega)
    let r : ℝ := C_inf * ‖u‖ + 1
    have hr : 0 < r := by positivity
    obtain ⟨h, hh_int, hh_bound⟩ := hprof r hr
    refine (hh_int.const_mul (C_inf * ‖v‖)).mono' hmeas ?_
    filter_upwards [hmorrey u, hmorrey v, hh_bound] with x hux hvx hbx
    have hh_nn : 0 ≤ h x := (abs_nonneg _).trans (hbx 0 (by rw [abs_zero]; exact hr.le))
    have hf_le : |f x (DirichletH10.valLp u x)| ≤ h x := hbx _ (by dsimp [r]; linarith)
    have hv_le : |DirichletH10.valLp v x| ≤ C_inf * ‖v‖ := hvx
    rw [Real.norm_eq_abs, abs_mul, mul_comm (C_inf * ‖v‖)]
    exact mul_le_mul hf_le hv_le (abs_nonneg _) hh_nn

/-! ### Nemytskii potential functional and its Fréchet derivative -/

/-- The Nemytskii potential functional
`u \mapsto \int_\Omega F(x, u(x))\,dx` on `H^1_0(\Omega)`. -/
def nemytskiiPotential (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : DirichletH10 Omega) : ℝ :=
  ∫ x in Omega, primitive f x (DirichletH10.valLp u x)

/-- Unfolding formula for `nemytskiiPotential`. -/
theorem nemytskiiPotential_def (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (u : DirichletH10 Omega) :
    nemytskiiPotential f u = ∫ x in Omega, primitive f x (DirichletH10.valLp u x) := by
  simp [nemytskiiPotential]

/-- The Nemytskii potential vanishes at `u = 0`. -/
@[simp]
theorem nemytskiiPotential_zero (f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) :
    nemytskiiPotential (Omega := Omega) f 0 = 0 := by
  rw [nemytskiiPotential_def]
  refine integral_eq_zero_of_ae (valLp_zero_ae.mono fun x hx ↦ ?_)
  dsimp only [Pi.zero_apply] at hx ⊢; rw [hx, primitive_zero]

/-- If `s \mapsto f(x, s)` is even for almost every `x \in \Omega`, then `nemytskiiPotential f` is
odd: `\int_\Omega F(x, (-u)(x))\,dx = -\int_\Omega F(x, u(x))\,dx`. -/
theorem nemytskiiPotential_neg_of_even {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (heven : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
      ∀ s : ℝ, f x (-s) = f x s)
    (u : DirichletH10 Omega) :
    nemytskiiPotential f (-u) = -nemytskiiPotential f u := by
  rw [nemytskiiPotential_def, nemytskiiPotential_def, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [heven, valLp_neg_ae u] with x hfx hux; rw [hux, primitive_neg_of_even hfx]

private def nemytskiiDerivLinear
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (u : DirichletH10 Omega) : DirichletH10 Omega →ₗ[ℝ] ℝ where
  toFun v := ∫ x in Omega, f x (DirichletH10.valLp u x) * DirichletH10.valLp v x
  map_add' v₁ v₂ := by
    have hae : (fun x ↦ f x (DirichletH10.valLp u x) * DirichletH10.valLp (v₁ + v₂) x) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega]
        fun x ↦ f x (DirichletH10.valLp u x) * DirichletH10.valLp v₁ x +
          f x (DirichletH10.valLp u x) * DirichletH10.valLp v₂ x := by
      filter_upwards [valLp_add_ae v₁ v₂] with x hx; rw [hx, mul_add]
    rw [integral_congr_ae hae,
      integral_add (integrableOn_mul_valLp hf u v₁) (integrableOn_mul_valLp hf u v₂)]
  map_smul' c v := by
    have hae : (fun x ↦ f x (DirichletH10.valLp u x) * DirichletH10.valLp (c • v) x) =ᵐ[
        (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega]
        fun x ↦ c * (f x (DirichletH10.valLp u x) * DirichletH10.valLp v x) := by
      filter_upwards [valLp_smul_ae c v] with x hx; rw [hx]; ring
    rw [integral_congr_ae hae, integral_const_mul, RingHom.id_apply, smul_eq_mul]

private lemma exists_bound_of_unit_ball_linear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →ₗ[ℝ] ℝ) (B : ℝ) (hunit : ∀ w : E, ‖w‖ ≤ 1 → ‖L w‖ ≤ B) :
    ∃ M : ℝ, ∀ v : E, ‖L v‖ ≤ M * ‖v‖ := by
  refine ⟨B, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hw_norm : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • (‖v‖⁻¹ • v) := by
      rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    conv_lhs => rw [hv_eq]
    rw [map_smul, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hv_pos, mul_comm B]
    exact mul_le_mul_of_nonneg_left (hunit _ hw_norm) hv_pos.le

private lemma exists_nemytskiiDeriv_bound
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (u : DirichletH10 Omega) :
    ∃ M : ℝ, ∀ v : DirichletH10 Omega, ‖nemytskiiDerivLinear hf u v‖ ≤ M * ‖v‖ := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  by_cases hn2 : 2 ≤ n
  · obtain ⟨_, q, C, hq0, hqn, hC, hbound⟩ := (inClassA_iff_of_two_le hn2 Omega f).mp hf
    obtain ⟨_, hp_ne_top, hpq⟩ := subcritical_q_add_one hq0 hn2 hqn
    let p : ℝ≥0∞ := ENNReal.ofReal (q + 1)
    let T := DirichletH10.subcriticalLp (Omega := Omega) hp_ne_top hpq
    have hp_ne_zero : p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hp_toReal : p.toReal = q + 1 := ENNReal.toReal_ofReal (by linarith)
    have hint_u := integrable_valLp_rpow_q1 hq0 hn2 hqn u
    let I_u : ℝ := ∫ x in Omega, |DirichletH10.valLp u x| ^ (q + 1)
    let B : ℝ := C * ((volume (Omega : Set (EuclideanSpace ℝ (Fin n)))).toReal ^ (1 / (2 : ℝ)) *
      ‖DirichletH10.valLp (Omega := Omega)‖ + I_u + ‖T‖ ^ (q + 1))
    refine exists_bound_of_unit_ball_linear (nemytskiiDerivLinear hf u) B fun v hv ↦ ?_
    have hint_v := integrable_valLp_rpow_q1 hq0 hn2 hqn v
    have hint_v_le : (∫ x in Omega, |DirichletH10.valLp v x| ^ (q + 1)) ≤ ‖T‖ ^ (q + 1) :=
      (integral_valLp_rpow_q1_le hq0 hp_toReal hp_ne_zero hp_ne_top hpq v).trans
        (by simpa using (by gcongr : (‖T‖ * ‖v‖) ^ (q + 1) ≤ (‖T‖ * 1) ^ (q + 1)))
    have hint_v1 : Integrable (fun x ↦ |DirichletH10.valLp v x|) μ :=
      ((Lp.memLp (DirichletH10.valLp v)).integrable one_le_two).norm
    have hL1_le : (∫ x in Omega, |DirichletH10.valLp v x|) ≤
        (volume (Omega : Set (EuclideanSpace ℝ (Fin n)))).toReal ^ (1 / (2 : ℝ)) *
          ‖DirichletH10.valLp (Omega := Omega)‖ :=
      (integral_abs_valLp_le v).trans
        (by gcongr; nlinarith [norm_nonneg (DirichletH10.valLp (Omega := Omega))])
    have hdom : Integrable
        (fun x ↦ C * (|DirichletH10.valLp v x| +
          (|DirichletH10.valLp u x| ^ (q + 1) + |DirichletH10.valLp v x| ^ (q + 1)))) μ :=
      (hint_v1.add (hint_u.add hint_v)).const_mul C
    have hpw : ∀ᵐ x ∂μ, |f x (DirichletH10.valLp u x) * DirichletH10.valLp v x| ≤
        C * (|DirichletH10.valLp v x| +
          (|DirichletH10.valLp u x| ^ (q + 1) + |DirichletH10.valLp v x| ^ (q + 1))) := by
      filter_upwards [hbound] with x hbx
      rw [abs_mul]
      have h1 := mul_le_mul_of_nonneg_right
        (hbx (DirichletH10.valLp u x)) (abs_nonneg (DirichletH10.valLp v x))
      have h2 := rpow_mul_le_young hq0
        (abs_nonneg (DirichletH10.valLp u x)) (abs_nonneg (DirichletH10.valLp v x))
      nlinarith
    calc
      ‖nemytskiiDerivLinear hf u v‖
        ≤ ∫ x in Omega, |f x (DirichletH10.valLp u x) * DirichletH10.valLp v x| := by
          simpa only [nemytskiiDerivLinear, LinearMap.coe_mk, AddHom.coe_mk,
            Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x ↦ f x (DirichletH10.valLp u x) * DirichletH10.valLp v x)
      _ ≤ ∫ x in Omega, C * (|DirichletH10.valLp v x| +
            (|DirichletH10.valLp u x| ^ (q + 1) + |DirichletH10.valLp v x| ^ (q + 1))) :=
          integral_mono_ae (integrableOn_mul_valLp hf u v).abs hdom hpw
      _ = C * ((∫ x in Omega, |DirichletH10.valLp v x|) +
            ((∫ x in Omega, |DirichletH10.valLp u x| ^ (q + 1)) +
              ∫ x in Omega, |DirichletH10.valLp v x| ^ (q + 1))) := by
          rw [integral_const_mul]
          exact congr_arg (C * ·) ((integral_add hint_v1 (hint_u.add hint_v)).trans
            (congr_arg _ (integral_add hint_u hint_v)))
      _ ≤ B := by
          dsimp [B, I_u]; refine mul_le_mul_of_nonneg_left ?_ hC; linarith [hL1_le, hint_v_le]
  · have hn_ne : n ≠ 0 := NeZero.ne n
    have hn1 : n = 1 := by omega
    subst hn1
    obtain ⟨_, hprof⟩ := (inClassA_iff_of_lt_two (by decide) Omega f).mp hf
    obtain ⟨C_inf, hC_inf_nn, hmorrey⟩ := DirichletH10.morreySupBound (Omega := Omega)
    let r : ℝ := C_inf * ‖u‖ + 1
    obtain ⟨h, hh_int, hh_bound⟩ := hprof r (by positivity)
    have hh_nn_ae : ∀ᵐ x ∂μ, 0 ≤ h x :=
      hh_bound.mono fun x hbx ↦ (abs_nonneg _).trans (hbx 0 (by rw [abs_zero]; positivity))
    refine exists_bound_of_unit_ball_linear (nemytskiiDerivLinear hf u)
      (C_inf * ∫ x in Omega, h x) fun v hv ↦ ?_
    calc
      ‖nemytskiiDerivLinear hf u v‖
        ≤ ∫ x in Omega, |f x (DirichletH10.valLp u x) * DirichletH10.valLp v x| := by
          simpa only [nemytskiiDerivLinear, LinearMap.coe_mk, AddHom.coe_mk,
            Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun x ↦ f x (DirichletH10.valLp u x) * DirichletH10.valLp v x)
      _ ≤ ∫ x in Omega, C_inf * h x := by
          refine integral_mono_ae (integrableOn_mul_valLp hf u v).abs
            (hh_int.const_mul C_inf) ?_
          filter_upwards [hmorrey u, hmorrey v, hh_bound, hh_nn_ae] with x hux hvx hbx hh_nn
          rw [abs_mul, mul_comm C_inf (h x)]
          exact mul_le_mul (hbx (DirichletH10.valLp u x) (by dsimp [r]; linarith))
            (hvx.trans (mul_le_of_le_one_right hC_inf_nn hv)) (abs_nonneg _) hh_nn
      _ = C_inf * ∫ x in Omega, h x := integral_const_mul C_inf _

/-- The Fréchet derivative of the Nemytskii potential `u \mapsto \int_\Omega F(x, u(x))\,dx`
at `u \in H^1_0(\Omega)`, acting on `v \in H^1_0(\Omega)` by
`v \mapsto \int_\Omega f(x, u(x)) v(x)\,dx`. -/
def nemytskiiDeriv {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (u : DirichletH10 Omega) : DirichletH10 Omega →L[ℝ] ℝ :=
  LinearMap.mkContinuousOfExistsBound (nemytskiiDerivLinear hf u)
    (exists_nemytskiiDeriv_bound hf u)

/-- Evaluation formula for `nemytskiiDeriv`. -/
@[simp]
theorem nemytskiiDeriv_apply {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    (u v : DirichletH10 Omega) :
    nemytskiiDeriv hf u v =
      ∫ x in Omega, f x (DirichletH10.valLp u x) * DirichletH10.valLp v x :=
  LinearMap.mkContinuousOfExistsBound_apply _ _ v

private lemma tendsto_eval_of_tendsto_toWeakSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {uSeq : ℕ → E} {u : E}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ E (uSeq k)) atTop (𝓝 (toWeakSpace ℝ E u)))
    (φ : StrongDual ℝ E) :
    Tendsto (fun k ↦ φ (uSeq k)) atTop (𝓝 (φ u)) :=
  (((WeakBilin.eval (topDualPairing ℝ E).flip) φ).continuous.tendsto (toWeakSpace ℝ E u)).comp hw

private lemma tendsto_of_isCompactOperator_of_weaklyConvergent
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : E →L[ℝ] F} (hT : IsCompactOperator (T : E → F))
    {uSeq : ℕ → E} {u : E}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ E (uSeq k)) atTop (𝓝 (toWeakSpace ℝ E u))) :
    Tendsto (fun k ↦ T (uSeq k)) atTop (𝓝 (T u)) := by
  obtain ⟨R, hR⟩ := hw.isBounded_range_of_toWeakSpace.subset_closedBall 0
  have hcomp : IsCompact (closure ((T : E → F) '' Metric.closedBall 0 R)) :=
    hT.isCompact_closure_image_closedBall R
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨y, _, ms, hms, hconv⟩ := hcomp.tendsto_subseq fun k ↦
    subset_closure (Set.mem_image_of_mem _ (hR (Set.mem_range_self (ns k))))
  refine ⟨ms, ?_⟩
  have hy_eq : y = T u := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun ψ ↦ ?_
    have h1 := (ψ.continuous.tendsto y).comp hconv
    have h2 := (tendsto_eval_of_tendsto_toWeakSpace hw (ψ.comp T)).comp (hns.comp hms.tendsto_atTop)
    exact tendsto_nhds_unique h1 h2
  rwa [hy_eq] at hconv

private lemma exists_subseq_tendsto_ae_dominated_Lp
    {α : Type*} {m : MeasurableSpace α} {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : ℕ → Lp ℝ p μ} {F_lim : Lp ℝ p μ}
    (hF : Tendsto F atTop (𝓝 F_lim)) (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    ∃ (ms : ℕ → ℕ) (G : Lp ℝ p μ),
      StrictMono ms ∧
      (∀ᵐ x ∂μ, Tendsto (fun k ↦ F (ns (ms k)) x) atTop (𝓝 (F_lim x))) ∧
      (∀ k : ℕ, ∀ᵐ x ∂μ, |F (ns (ms k)) x| ≤ G x) := by
  have hnorm_lim : Tendsto (fun m ↦ ‖F (ns m) - F_lim‖) atTop (𝓝 0) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hF).comp hns
  have hex : ∀ k : ℕ, ∃ N : ℕ, ∀ m ≥ N, ‖F (ns m) - F_lim‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hnorm_lim ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨N, fun m hm ↦ ?_⟩
    have h1 := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1; exact h1.le
  let ms : ℕ → ℕ := Nat.rec (hex 0).choose fun k prev ↦ max (prev + 1) (hex (k + 1)).choose
  have hms_strict : StrictMono ms := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hms_bound : ∀ k : ℕ, ‖F (ns (ms k)) - F_lim‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k; cases k with
    | zero => exact (hex 0).choose_spec _ le_rfl
    | succ k => exact (hex (k + 1)).choose_spec _ (le_max_right _ _)
  let h : ℕ → Lp ℝ p μ := fun k ↦
    ((Lp.memLp (F (ns (ms k)) - F_lim)).norm).toLp (fun x ↦ ‖(F (ns (ms k)) - F_lim) x‖)
  have hh_norm : ∀ k : ℕ, ‖h k‖ ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    have heq : ‖h k‖ = ‖F (ns (ms k)) - F_lim‖ := by
      simp only [h, Lp.norm_def]; congr 1
      exact (eLpNorm_congr_ae ((Lp.memLp (F (ns (ms k)) - F_lim)).norm.coeFn_toLp)).trans
        (MeasureTheory.eLpNorm_norm (F (ns (ms k)) - F_lim) (Lp.aestronglyMeasurable _))
    rw [heq]; exact hms_bound k
  let S_abs : Lp ℝ p μ := ∑' k, h k
  let P : ℕ → Lp ℝ p μ := fun N ↦ ∑ k ∈ Finset.range N, h k
  have hsum_P := (Summable.of_norm_bounded summable_geometric_two hh_norm).hasSum.tendsto_sum_nat
  obtain ⟨r, hr_strict, hr_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hsum_P).exists_seq_tendsto_ae
  have hP_ae : ∀ N : ℕ, P N =ᵐ[μ] fun x ↦ ∑ k ∈ Finset.range N, |F (ns (ms k)) x - F_lim x| := by
    intro N; induction N with
    | zero => simp only [P, Finset.range_zero, Finset.sum_empty]; exact Lp.coeFn_zero ℝ p μ
    | succ N ih =>
      rw [(by simp only [P, Finset.sum_range_succ] : P (N + 1) = P N + h N)]
      filter_upwards [ih, Lp.coeFn_add (P N) (h N),
        ((Lp.memLp (F (ns (ms N)) - F_lim)).norm).coeFn_toLp,
        Lp.coeFn_sub (F (ns (ms N))) F_lim] with x hx_ih hx_add hx_h hx_sub
      rw [hx_add, Pi.add_apply, hx_ih, hx_h, hx_sub, Pi.sub_apply, Real.norm_eq_abs,
        Finset.sum_range_succ]
  have hP_all_ae := ae_all_iff.mpr hP_ae
  let G : Lp ℝ p μ := ((Lp.memLp F_lim).abs.add (Lp.memLp S_abs)).toLp
    (fun x ↦ |F_lim x| + S_abs x)
  have hG_ae : G =ᵐ[μ] fun x ↦ |F_lim x| + S_abs x :=
    ((Lp.memLp F_lim).abs.add (Lp.memLp S_abs)).coeFn_toLp
  have hsum_le_ae : ∀ᵐ x ∂μ, ∀ K : ℕ,
      (∑ j ∈ Finset.range K, |F (ns (ms j)) x - F_lim x|) ≤ S_abs x := by
    filter_upwards [hr_ae, hP_all_ae] with x hx_lim hx_P K
    simp only [P] at hx_P
    have hmono_sum : Monotone (fun N : ℕ ↦ ∑ j ∈ Finset.range N, |F (ns (ms j)) x - F_lim x|) :=
      fun _ _ hab ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun _ _ _ ↦
        abs_nonneg _
    obtain ⟨m, hm⟩ := (hr_strict.tendsto_atTop.eventually_ge_atTop K).exists
    exact (hmono_sum hm).trans (ge_of_tendsto (hx_lim.congr fun i ↦ hx_P (r i))
      (eventually_atTop.mpr ⟨m, fun i hi ↦ hmono_sum (hr_strict.monotone hi)⟩))
  refine ⟨ms, G, hms_strict, ?_, ?_⟩
  · filter_upwards [hsum_le_ae] with x hx_sum
    have hsummable_x : Summable (fun k : ℕ ↦ |F (ns (ms k)) x - F_lim x|) :=
      summable_of_sum_range_le (fun _ ↦ abs_nonneg _) hx_sum
    have hdiff_zero : Tendsto (fun k : ℕ ↦ F (ns (ms k)) x - F_lim x) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        simpa only [Real.norm_eq_abs] using hsummable_x.tendsto_atTop_zero)
    simpa only [sub_add_cancel, zero_add] using hdiff_zero.add_const (F_lim x)
  · intro k
    filter_upwards [hsum_le_ae, hG_ae] with x hx_sum hx_G
    have hterm_le : |F (ns (ms k)) x - F_lim x| ≤
        ∑ j ∈ Finset.range (k + 1), |F (ns (ms j)) x - F_lim x| :=
      Finset.single_le_sum (f := fun j ↦ |F (ns (ms j)) x - F_lim x|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_self k))
    rw [hx_G]
    have habs := abs_add_le (F_lim x) (F (ns (ms k)) x - F_lim x)
    rw [add_sub_cancel] at habs; linarith [hterm_le.trans (hx_sum (k + 1))]

/-- Subcritical Rellich--Kondrachov a.e.-convergent and `L^{q+1}`-dominated subsequence. -/
theorem subseq_valLp_tendsto_ae_dominated
    {q : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_toReal : p.toReal = q + 1) (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (hpq : (2 : ℝ≥0∞)⁻¹ < p⁻¹ + (n : ℝ≥0∞)⁻¹)
    {uSeq : ℕ → DirichletH10 Omega} {u : DirichletH10 Omega}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u)))
    (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
    ∃ (ms : ℕ → ℕ) (G : Lp ℝ p ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega)),
      Integrable (fun x ↦ |G x| ^ (q + 1))
        ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
        Tendsto (fun m ↦ DirichletH10.valLp (uSeq (ns (ms m))) x) atTop
          (𝓝 (DirichletH10.valLp u x))) ∧
      (∀ m : ℕ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega,
        |DirichletH10.valLp (uSeq (ns (ms m))) x| ≤ G x) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  let T := DirichletH10.subcriticalLp (Omega := Omega) hp_ne_top hpq
  have hT_conv : Tendsto (fun k ↦ T (uSeq k)) atTop (𝓝 (T u)) :=
    tendsto_of_isCompactOperator_of_weaklyConvergent
      (DirichletH10.isCompactOperator_subcriticalLp hp_ne_top hpq) hw
  obtain ⟨ms, G, _, hG_lim, hG_dom⟩ := exists_subseq_tendsto_ae_dominated_Lp hT_conv ns hns
  refine ⟨ms, G, ?_, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs, hp_toReal] using
      (Lp.memLp G).integrable_norm_rpow hp_ne_zero hp_ne_top
  · have hae_m : ∀ᵐ x ∂μ, ∀ m : ℕ,
        T (uSeq (ns (ms m))) x = DirichletH10.valLp (uSeq (ns (ms m))) x :=
      ae_all_iff.mpr fun m ↦ DirichletH10.subcriticalLp_ae_eq_valLp hp_ne_top hpq _
    filter_upwards [hG_lim, hae_m, DirichletH10.subcriticalLp_ae_eq_valLp hp_ne_top hpq u]
      with x hlim hxm hxu
    rw [← hxu]; exact hlim.congr fun m ↦ hxm m
  · intro m
    filter_upwards [hG_dom m,
      DirichletH10.subcriticalLp_ae_eq_valLp hp_ne_top hpq (uSeq (ns (ms m)))] with x hGx hxm
    rw [← hxm]; exact hGx

/-- Uniform `L^\infty` bound and a.e. convergence for weakly convergent sequences in `1`D. -/
theorem morrey1D_weaklyConvergent_bound_and_ae_tendsto
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))))]
    {uSeq : ℕ → DirichletH10 Omega} {u : DirichletH10 Omega}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u))) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ k : ℕ, ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega,
        |DirichletH10.valLp (uSeq k) x| ≤ M) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega,
        |DirichletH10.valLp u x| ≤ M) ∧
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega,
        Tendsto (fun k ↦ DirichletH10.valLp (uSeq k) x) atTop (𝓝 (DirichletH10.valLp u x))) := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega
  have hmorrey_conv : Tendsto
      (fun k ↦ (DirichletH10.morreyHolder1D (uSeq k)).toBoundedContinuousFunction) atTop
      (𝓝 (DirichletH10.morreyHolder1D u).toBoundedContinuousFunction) :=
    DirichletH10.morrey_tendsto_of_weaklyConvergent
      (tendsto_eval_of_tendsto_toWeakSpace hw)
  obtain ⟨M₀, hM₀_bdd⟩ :=
    (Metric.isBounded_range_of_tendsto _ hmorrey_conv).subset_closedBall 0
  let M : ℝ := max (max M₀ 0) ‖(DirichletH10.morreyHolder1D u).toBoundedContinuousFunction‖
  refine ⟨M, le_trans (le_max_right _ _) (le_max_left _ _), ?_, ?_, ?_⟩
  · intro k
    filter_upwards [DirichletH10.valLp_ae_eq_morreyHolder1D (uSeq k)] with x hxk
    rw [hxk, ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    have hb := hM₀_bdd (Set.mem_range_self k); rw [Metric.mem_closedBall, dist_zero_right] at hb
    exact (BoundedContinuousFunction.norm_coe_le_norm _ x).trans
      (hb.trans ((le_max_left _ _).trans (le_max_left _ _)))
  · filter_upwards [DirichletH10.valLp_ae_eq_morreyHolder1D u] with x hxu
    rw [hxu, ← TauCeti.HolderSpace.toBoundedContinuousFunction_apply]
    exact (BoundedContinuousFunction.norm_coe_le_norm
      (DirichletH10.morreyHolder1D u).toBoundedContinuousFunction x).trans (le_max_right _ _)
  · have hae_k : ∀ᵐ x ∂μ, ∀ k : ℕ,
        DirichletH10.valLp (uSeq k) x = DirichletH10.morreyHolder1D (uSeq k) x :=
      ae_all_iff.mpr fun k ↦ DirichletH10.valLp_ae_eq_morreyHolder1D (uSeq k)
    filter_upwards [hae_k, DirichletH10.valLp_ae_eq_morreyHolder1D u] with x hxk hxu
    have heval := ((BoundedContinuousFunction.evalCLM ℝ x).continuous.tendsto _).comp hmorrey_conv
    simp only [BoundedContinuousFunction.evalCLM_apply,
      TauCeti.HolderSpace.toBoundedContinuousFunction_apply] at heval
    rw [hxu]
    refine heval.congr' ?_
    filter_upwards with k
    rw [Function.comp_apply, BoundedContinuousFunction.evalCLM_apply,
      TauCeti.HolderSpace.toBoundedContinuousFunction_apply, hxk k]

private lemma opNorm_nemytskiiDeriv_sub_le_two_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    {q ε : ℝ} (hq0 : 0 < q) (hn2 : 2 ≤ n)
    (hqn : 2 < n → q < ((n : ℝ) + 2) / ((n : ℝ) - 2)) (hε : 0 < ε)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_toReal : p.toReal = q + 1)
    (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞)
    (hpq : (2 : ℝ≥0∞)⁻¹ < p⁻¹ + (n : ℝ≥0∞)⁻¹)
    {w u : DirichletH10 Omega}
    (hint_diff : Integrable
      (fun x ↦ |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| ^ ((q + 1) / q))
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega))
    (hInt_lt : (∫ x in Omega,
        |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| ^ ((q + 1) / q)) <
      (1 / 2 : ℝ) *
        ((ε / 2) / (‖DirichletH10.subcriticalLp (Omega := Omega) hp_ne_top hpq‖ + 1)) ^
          ((q + 1) / q)) :
    ‖nemytskiiDeriv hf w - nemytskiiDeriv hf u‖ ≤ (3 / 4 : ℝ) * ε := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  let T := DirichletH10.subcriticalLp (Omega := Omega) hp_ne_top hpq
  let p' : ℝ := (q + 1) / q
  have hp'_pos : 0 < p' := by positivity
  let δ : ℝ := (ε / 2) / (‖T‖ + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδp'_pos : 0 < δ ^ p' := Real.rpow_pos_of_pos hδ_pos _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  by_cases hv : v = 0
  · subst hv; simp [map_zero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let N_v : ℝ := (‖T‖ + 1) * ‖v‖
    have hNv_pos : 0 < N_v := by positivity
    have hint_v := integrable_valLp_rpow_q1 hq0 hn2 hqn v
    have hInt_v_le : (∫ x in Omega, |DirichletH10.valLp v x| ^ (q + 1)) ≤ N_v ^ (q + 1) :=
      (integral_valLp_rpow_q1_le hq0 hp_toReal hp_ne_zero hp_ne_top hpq v).trans
        (by dsimp [N_v]; gcongr; linarith)
    have hscaled_eq : (fun x ↦ (|DirichletH10.valLp v x| / N_v) ^ (q + 1)) =
        fun x ↦ (N_v ^ (q + 1))⁻¹ * |DirichletH10.valLp v x| ^ (q + 1) := by
      ext x; rw [Real.div_rpow (abs_nonneg _) hNv_pos.le, div_eq_inv_mul]
    have hint_v_scaled : Integrable (fun x ↦ (|DirichletH10.valLp v x| / N_v) ^ (q + 1)) μ := by
      rw [hscaled_eq]; exact hint_v.const_mul _
    have hint_v_scaled_le :
        (∫ x in Omega, (|DirichletH10.valLp v x| / N_v) ^ (q + 1)) ≤ 1 := by
      rw [hscaled_eq, integral_const_mul]
      have hNvpow_pos : 0 < N_v ^ (q + 1) := Real.rpow_pos_of_pos hNv_pos _
      exact (mul_le_mul_of_nonneg_left hInt_v_le (inv_nonneg.mpr hNvpow_pos.le)).trans_eq
        (inv_mul_cancel₀ hNvpow_pos.ne')
    let s : ℝ := (ε / 2) * ‖v‖
    have hs_pos : 0 < s := by positivity
    let diffRpow : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
      |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| ^ p'
    have hpw_young : ∀ x : EuclideanSpace ℝ (Fin n),
        |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| * |DirichletH10.valLp v x| ≤
          s * ((δ ^ p')⁻¹ * diffRpow x + (|DirichletH10.valLp v x| / N_v) ^ (q + 1)) := by
      intro x
      let d : ℝ := |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)|
      let a : ℝ := (d / δ) ^ (1 / q)
      have ha_q : a ^ q = d / δ := by
        dsimp [a]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one]
      have ha_q1 : a ^ (q + 1) = (δ ^ p')⁻¹ * diffRpow x := by
        dsimp [a, diffRpow, d]; rw [← Real.rpow_mul (by positivity)]
        rw [(by dsimp [p']; ring : (1 / q) * (q + 1) = p'),
          Real.div_rpow (abs_nonneg _) hδ_pos.le, div_eq_inv_mul]
      rw [(by rw [ha_q]; dsimp [s, N_v, δ]; field_simp [hδ_pos.ne', hNv_pos.ne'] :
        d * |DirichletH10.valLp v x| = s * (a ^ q * (|DirichletH10.valLp v x| / N_v)))]
      refine mul_le_mul_of_nonneg_left ?_ hs_pos.le
      rw [← ha_q1]
      exact rpow_mul_le_young hq0 (Real.rpow_nonneg (by positivity) _)
        (div_nonneg (abs_nonneg _) hNv_pos.le)
    have hint_sub : Integrable
        (fun x ↦ (f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)) *
          DirichletH10.valLp v x) μ := by
      have heq : (fun x ↦ (f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)) *
          DirichletH10.valLp v x) =
          fun x ↦ f x (DirichletH10.valLp w x) * DirichletH10.valLp v x -
            f x (DirichletH10.valLp u x) * DirichletH10.valLp v x := by ext x; ring
      rw [heq]; exact (integrableOn_mul_valLp hf w v).sub (integrableOn_mul_valLp hf u v)
    have habs_eq : (fun x ↦
        |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| *
          |DirichletH10.valLp v x|) =
        fun x ↦ |(f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)) *
          DirichletH10.valLp v x| := by ext x; rw [abs_mul]
    have habs_int : Integrable
        (fun x ↦ |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| *
          |DirichletH10.valLp v x|) μ := by rw [habs_eq]; exact hint_sub.abs
    have hdom_m : Integrable
        (fun x ↦ s * ((δ ^ p')⁻¹ * diffRpow x +
          (|DirichletH10.valLp v x| / N_v) ^ (q + 1))) μ :=
      ((hint_diff.const_mul (δ ^ p')⁻¹).add hint_v_scaled).const_mul s
    have hterm1 : (δ ^ p')⁻¹ * ∫ x in Omega, diffRpow x ≤ 1 / 2 := by
      rw [inv_mul_le_iff₀ hδp'_pos, mul_comm]; exact hInt_lt.le
    change Integrable (fun x ↦ |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| ^ p')
      μ at hint_diff
    dsimp only [diffRpow, μ] at hterm1 hint_diff hint_v_scaled ⊢
    have h_lin :
        (∫ x in Omega, s * ((δ ^ p')⁻¹ *
          |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| ^ p' +
          (|DirichletH10.valLp v x| / N_v) ^ (q + 1))) =
        s * (((δ ^ p')⁻¹ *
          ∫ x in Omega, |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| ^ p') +
          ∫ x in Omega, (|DirichletH10.valLp v x| / N_v) ^ (q + 1)) := by
      rw [MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (hint_diff.const_mul (δ ^ p')⁻¹) hint_v_scaled,
        MeasureTheory.integral_const_mul]
    calc
      ‖(nemytskiiDeriv hf w - nemytskiiDeriv hf u) v‖
        = |∫ x in Omega,
            (f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)) *
              DirichletH10.valLp v x| := by
            rw [sub_apply, nemytskiiDeriv_apply, nemytskiiDeriv_apply,
              ← integral_sub (integrableOn_mul_valLp hf w v)
                (integrableOn_mul_valLp hf u v), Real.norm_eq_abs]
            congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
      _ ≤ ∫ x in Omega,
            |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| *
              |DirichletH10.valLp v x| := by
            rw [habs_eq]; simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm
                (fun x ↦ (f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)) *
                  DirichletH10.valLp v x)
      _ ≤ ∫ x in Omega, s * ((δ ^ p')⁻¹ *
            |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| ^ p' +
            (|DirichletH10.valLp v x| / N_v) ^ (q + 1)) :=
          integral_mono habs_int hdom_m hpw_young
      _ = s * (((δ ^ p')⁻¹ *
            ∫ x in Omega, |f x (DirichletH10.valLp w x) - f x (DirichletH10.valLp u x)| ^ p') +
            ∫ x in Omega, (|DirichletH10.valLp v x| / N_v) ^ (q + 1)) := h_lin
      _ ≤ s * (1 / 2 + 1) :=
          mul_le_mul_of_nonneg_left (add_le_add hterm1 hint_v_scaled_le) hs_pos.le
      _ = (3 / 4 : ℝ) * ε * ‖v‖ := by dsimp [s]; ring

private lemma tendsto_nemytskiiDeriv_of_weaklyConvergent_two_le
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f) (hn2 : 2 ≤ n)
    {uSeq : ℕ → DirichletH10 Omega} {u : DirichletH10 Omega}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u))) :
    Tendsto (fun k ↦ nemytskiiDeriv hf (uSeq k)) atTop (𝓝 (nemytskiiDeriv hf u)) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Omega
  obtain ⟨_, q, C, hq0, hqn, hC, hbound⟩ := (inClassA_iff_of_two_le hn2 Omega f).mp hf
  obtain ⟨_, hp_ne_top, hpq⟩ := subcritical_q_add_one hq0 hn2 hqn
  let p : ℝ≥0∞ := ENNReal.ofReal (q + 1)
  let T := DirichletH10.subcriticalLp (Omega := Omega) hp_ne_top hpq
  have hp_ne_zero : p ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hp_toReal : p.toReal = q + 1 := ENNReal.toReal_ofReal (by linarith)
  refine Filter.tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨ms, G, hG_int, hval_lim, hval_dom⟩ :=
    subseq_valLp_tendsto_ae_dominated hp_toReal hp_ne_zero hp_ne_top hpq hw ns hns
  refine ⟨ms, ?_⟩
  rw [Metric.tendsto_atTop]; intro ε hε
  let p' : ℝ := (q + 1) / q
  have hp'_pos : 0 < p' := by positivity
  have hq_mul_p' : q * p' = q + 1 := by dsimp [p']; field_simp [hq0.ne']
  have hTu_int : Integrable (fun x ↦ |T u x| ^ (q + 1)) μ := by
    have h0 : Integrable (fun x ↦ |T u x| ^ p.toReal) μ := by
      simpa only [Real.norm_eq_abs] using
        (Lp.memLp (T u)).integrable_norm_rpow hp_ne_zero hp_ne_top
    rwa [hp_toReal] at h0
  let domFn : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    (2 * C * (2 + |G x| ^ q + |T u x| ^ q)) ^ p'
  have hdom_meas : AEStronglyMeasurable domFn μ :=
    (Real.continuous_rpow_const hp'_pos.le).comp_aestronglyMeasurable
      ((((aestronglyMeasurable_const.add
        (((Real.continuous_rpow_const hq0.le).comp continuous_abs).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable G))).add
        (((Real.continuous_rpow_const hq0.le).comp continuous_abs).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable (T u)))).const_mul (2 * C)))
  have hdom_int : Integrable domFn μ := by
    let B : ℝ := (8 * C) ^ p'
    refine (((integrable_const (1 : ℝ)).add (hG_int.add hTu_int)).const_mul B).mono' hdom_meas ?_
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have hbase_nn : 0 ≤ 2 * C * (2 + |G x| ^ q + |T u x| ^ q) := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hbase_nn _)]
    let M_x : ℝ := max 1 (max |G x| |T u x|)
    have hMx_ge1 : 1 ≤ M_x := le_max_left _ _
    have hMx_nn : 0 ≤ M_x := zero_le_one.trans hMx_ge1
    have h1_le : (1 : ℝ) ≤ M_x ^ q := Real.one_le_rpow hMx_ge1 hq0.le
    have hG_le : |G x| ^ q ≤ M_x ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) hq0.le
    have hTu_le : |T u x| ^ q ≤ M_x ^ q :=
      Real.rpow_le_rpow (abs_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) hq0.le
    have hsum_le : 2 * C * (2 + |G x| ^ q + |T u x| ^ q) ≤ (8 * C) * M_x ^ q := by nlinarith
    have hMx_cases : M_x ^ (q + 1) ≤ 1 + |G x| ^ (q + 1) + |T u x| ^ (q + 1) := by
      have h1' : (1 : ℝ) ^ (q + 1) = 1 := Real.one_rpow _
      dsimp only [M_x]
      rcases le_total 1 (max |G x| |T u x|) with hm | hm
      · rw [max_eq_right hm]
        rcases le_total |G x| |T u x| with hGT | hGT
        · rw [max_eq_right hGT]; linarith [Real.rpow_nonneg (abs_nonneg (G x)) (q + 1)]
        · rw [max_eq_left hGT]; linarith [Real.rpow_nonneg (abs_nonneg (T u x)) (q + 1)]
      · rw [max_eq_left hm, h1']
        linarith [Real.rpow_nonneg (abs_nonneg (G x)) (q + 1),
          Real.rpow_nonneg (abs_nonneg (T u x)) (q + 1)]
    calc
      domFn x ≤ ((8 * C) * M_x ^ q) ^ p' := Real.rpow_le_rpow hbase_nn hsum_le hp'_pos.le
      _ = B * M_x ^ (q + 1) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hMx_nn _), ← Real.rpow_mul hMx_nn,
            hq_mul_p']
      _ ≤ B * (1 + (|G x| ^ (q + 1) + |T u x| ^ (q + 1))) :=
          (mul_le_mul_of_nonneg_left hMx_cases (Real.rpow_nonneg (by positivity) _)).trans_eq
            (by ring)
  let diffRpow : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun m x ↦
    |f x (DirichletH10.valLp (uSeq (ns (ms m))) x) - f x (DirichletH10.valLp u x)| ^ p'
  have hdiff_meas : ∀ m : ℕ, AEStronglyMeasurable (diffRpow m) μ := fun m ↦
    ((Real.continuous_rpow_const hp'_pos.le).comp continuous_abs).comp_aestronglyMeasurable
      ((hf.isCaratheodoryOn.aestronglyMeasurable_comp
        (Lp.aestronglyMeasurable (DirichletH10.valLp (uSeq (ns (ms m)))))).sub
        (hf.isCaratheodoryOn.aestronglyMeasurable_comp
          (Lp.aestronglyMeasurable (DirichletH10.valLp u))))
  have hdiff_dom : ∀ m : ℕ, ∀ᵐ x ∂μ, ‖diffRpow m x‖ ≤ domFn x := fun m ↦ by
    filter_upwards [hbound, hval_dom m,
      DirichletH10.subcriticalLp_ae_eq_valLp hp_ne_top hpq u] with x hbx hGx hxu
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ hp'_pos.le
    have h1 : |f x (DirichletH10.valLp (uSeq (ns (ms m))) x)| ≤ C * (1 + |G x| ^ q) :=
      (hbx _).trans (mul_le_mul_of_nonneg_left
        (add_le_add_right (Real.rpow_le_rpow (abs_nonneg _)
          (hGx.trans (le_abs_self _)) hq0.le) 1) hC)
    have h2 : |f x (DirichletH10.valLp u x)| ≤ C * (1 + |T u x| ^ q) := by
      rw [← hxu]; exact hbx _
    have hG_nn : 0 ≤ |G x| ^ q := Real.rpow_nonneg (abs_nonneg _) _
    have hTu_nn : 0 ≤ |T u x| ^ q := Real.rpow_nonneg (abs_nonneg _) _
    exact (abs_sub _ _).trans (by nlinarith)
  have hdiff_pt : ∀ᵐ x ∂μ, Tendsto (fun m ↦ diffRpow m x) atTop (𝓝 0) := by
    filter_upwards [((isCaratheodoryOn_def Omega f).mp hf.isCaratheodoryOn).2, hval_lim]
      with x hcont hlim
    have hsub := ((hcont.tendsto (DirichletH10.valLp u x)).comp hlim).sub_const
      (f x (DirichletH10.valLp u x))
    rw [sub_self] at hsub
    have hpow_lim :=
      ((Real.continuous_rpow_const hp'_pos.le).continuousAt (x := (0 : ℝ))).tendsto.comp
        (tendsto_zero_iff_norm_tendsto_zero.mp hsub)
    rwa [Real.zero_rpow hp'_pos.ne'] at hpow_lim
  have hint_zero : Tendsto (fun m ↦ ∫ x in Omega, diffRpow m x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence
      domFn hdiff_meas hdom_int hdiff_dom hdiff_pt
  let δ : ℝ := (ε / 2) / (‖T‖ + 1)
  have hδp'_pos : 0 < δ ^ p' := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hint_zero ((1 / 2 : ℝ) * δ ^ p') (by positivity)
  refine ⟨M₀, fun m hm ↦ ?_⟩
  rw [dist_eq_norm]
  have hInt_m_lt : (∫ x in Omega, diffRpow m x) < (1 / 2 : ℝ) * δ ^ p' := by
    have h1 := hM₀ m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)] at h1
    exact h1
  have hbound_m := opNorm_nemytskiiDeriv_sub_le_two_le hf hq0 hn2 hqn hε hp_toReal hp_ne_zero
    hp_ne_top hpq (hdom_int.mono' (hdiff_meas m) (hdiff_dom m)) hInt_m_lt
  linarith

private lemma tendsto_nemytskiiDeriv_of_weaklyConvergent_one
    {Omega : Opens (EuclideanSpace ℝ (Fin 1))}
    [Fact (Bornology.IsBounded (Omega : Set (EuclideanSpace ℝ (Fin 1))))]
    {f : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ} (hf : InClassA 1 Omega f)
    {uSeq : ℕ → DirichletH10 Omega} {u : DirichletH10 Omega}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u))) :
    Tendsto (fun k ↦ nemytskiiDeriv hf (uSeq k)) atTop (𝓝 (nemytskiiDeriv hf u)) := by
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega) :=
    isFiniteMeasure_restrict_omega
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict Omega
  obtain ⟨_, hprof⟩ := (inClassA_iff_of_lt_two (by decide) Omega f).mp hf
  obtain ⟨C_inf, _, hmorrey⟩ := DirichletH10.morreySupBound (Omega := Omega)
  obtain ⟨M, _, hseq_bdd, hu_bdd, hval_lim⟩ := morrey1D_weaklyConvergent_bound_and_ae_tendsto hw
  let r : ℝ := M + 1
  obtain ⟨h, hh_int, hh_bound⟩ := hprof r (by positivity)
  let diffL1 : ℕ → EuclideanSpace ℝ (Fin 1) → ℝ := fun k x ↦
    |f x (DirichletH10.valLp (uSeq k) x) - f x (DirichletH10.valLp u x)|
  have hdiff_meas : ∀ k : ℕ, AEStronglyMeasurable (diffL1 k) μ := fun k ↦
    ((hf.isCaratheodoryOn.aestronglyMeasurable_comp
      (Lp.aestronglyMeasurable (DirichletH10.valLp (uSeq k)))).sub
      (hf.isCaratheodoryOn.aestronglyMeasurable_comp
        (Lp.aestronglyMeasurable (DirichletH10.valLp u)))).norm
  have hdiff_dom : ∀ k : ℕ, ∀ᵐ x ∂μ, ‖diffL1 k x‖ ≤ 2 * h x := fun k ↦ by
    filter_upwards [hseq_bdd k, hu_bdd, hh_bound] with x hxk hxu hbx
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _)]
    have h1 := hbx _ (hxk.trans (by dsimp [r]; linarith))
    have h2 := hbx _ (hxu.trans (by dsimp [r]; linarith))
    exact (abs_sub _ _).trans (by linarith)
  have hdiff_pt : ∀ᵐ x ∂μ, Tendsto (fun k ↦ diffL1 k x) atTop (𝓝 0) := by
    filter_upwards [((isCaratheodoryOn_def Omega f).mp hf.isCaratheodoryOn).2, hval_lim]
      with x hcont hlim
    have hsub := ((hcont.tendsto (DirichletH10.valLp u x)).comp hlim).sub_const
      (f x (DirichletH10.valLp u x))
    rw [sub_self] at hsub
    exact tendsto_zero_iff_norm_tendsto_zero.mp hsub
  have hint_zero : Tendsto (fun k ↦ ∫ x in Omega, diffL1 k x) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun x ↦ 2 * h x)
      hdiff_meas (hh_int.const_mul 2) hdiff_dom hdiff_pt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    (by simpa using hint_zero.const_mul C_inf)
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have hInt_diff_k : Integrable (diffL1 k) μ :=
    (hh_int.const_mul 2).mono' (hdiff_meas k) (hdiff_dom k)
  have hint_sub : Integrable
      (fun x ↦ (f x (DirichletH10.valLp (uSeq k) x) - f x (DirichletH10.valLp u x)) *
        DirichletH10.valLp v x) μ := by
    have heq : (fun x ↦ (f x (DirichletH10.valLp (uSeq k) x) - f x (DirichletH10.valLp u x)) *
        DirichletH10.valLp v x) =
        fun x ↦ f x (DirichletH10.valLp (uSeq k) x) * DirichletH10.valLp v x -
          f x (DirichletH10.valLp u x) * DirichletH10.valLp v x := by ext x; ring
    rw [heq]; exact (integrableOn_mul_valLp hf (uSeq k) v).sub (integrableOn_mul_valLp hf u v)
  calc
    ‖(nemytskiiDeriv hf (uSeq k) - nemytskiiDeriv hf u) v‖
      ≤ ∫ x in Omega,
          |(f x (DirichletH10.valLp (uSeq k) x) - f x (DirichletH10.valLp u x)) *
            DirichletH10.valLp v x| := by
          rw [sub_apply, nemytskiiDeriv_apply, nemytskiiDeriv_apply,
            ← integral_sub (integrableOn_mul_valLp hf (uSeq k) v)
              (integrableOn_mul_valLp hf u v), Real.norm_eq_abs]
          have hsub_eq : (∫ x in Omega, f x (DirichletH10.valLp (uSeq k) x) *
              DirichletH10.valLp v x -
              f x (DirichletH10.valLp u x) * DirichletH10.valLp v x) =
              ∫ x in Omega, (f x (DirichletH10.valLp (uSeq k) x) -
                f x (DirichletH10.valLp u x)) * DirichletH10.valLp v x :=
            integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
          rw [hsub_eq]; simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm
              (fun x ↦ (f x (DirichletH10.valLp (uSeq k) x) - f x (DirichletH10.valLp u x)) *
                DirichletH10.valLp v x)
    _ ≤ ∫ x in Omega, (C_inf * ‖v‖) * diffL1 k x := by
          refine integral_mono_ae hint_sub.abs (hInt_diff_k.const_mul (C_inf * ‖v‖)) ?_
          filter_upwards [hmorrey v] with x hvx
          rw [abs_mul, mul_comm (C_inf * ‖v‖)]
          exact mul_le_mul_of_nonneg_left hvx (abs_nonneg _)
    _ = (C_inf * ∫ x in Omega, diffL1 k x) * ‖v‖ := by rw [integral_const_mul]; ring

/-- Sequential weak-to-norm continuity of the Nemytskii derivative `u \mapsto D\Phi_f(u)` for
`f \in \mathcal{A}` (`even.tex` line 53). -/
theorem tendsto_nemytskiiDeriv_of_weaklyConvergent
    {f : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hf : InClassA n Omega f)
    {uSeq : ℕ → DirichletH10 Omega} {u : DirichletH10 Omega}
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ (DirichletH10 Omega) (uSeq k)) atTop
      (𝓝 (toWeakSpace ℝ (DirichletH10 Omega) u))) :
    Tendsto (fun k ↦ nemytskiiDeriv hf (uSeq k)) atTop (𝓝 (nemytskiiDeriv hf u)) := by
  by_cases hn2 : 2 ≤ n
  · exact tendsto_nemytskiiDeriv_of_weaklyConvergent_two_le hf hn2 hw
  · have hn_ne : n ≠ 0 := NeZero.ne n
    have hn1 : n = 1 := by omega
    subst hn1
    exact tendsto_nemytskiiDeriv_of_weaklyConvergent_one hf hw

end Nemytskii

end Papers.arxiv_2607_17969
