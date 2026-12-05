module
/- Source paper attribution (adapted work):
   Adapted from Sachin Bhalekar (https://arxiv.org/abs/2605.22019); copyright (c) 2026 the
   author(s), CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties. Modifications: formalized in Lean 4; no endorsement implied. See
   Papers/arxiv_2605_22019/README.md. -/
public import Papers.arxiv_2605_22019.PantographEquation
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
/-!
# Lyapunov--Chetaev Instability and Complex Laplace-Transform Instability Analysis

Formalization of Section 2.4 of `arXiv:2605.22019`, complete instability across
all sign cases with $a + b > 0$, validation witnesses for Figures 3--5, complete Region 2
instability via complex Laplace transforms and analytic continuation ($a < 0, b < a$ and
$0 < a, b < -a$), and explicit counterexamples to the Region 2 stability claims in Table
`\label{tab1}` and Figure `\label{f09}`.

## Main declarations

- `Pantograph.lyapunovChetaev`, `Pantograph.lyapunovChetaev_def`,
  `Pantograph.lyapunovChetaev_apply`, `Pantograph.hasDerivWithinAt_lyapunovChetaev_zero`,
  `Pantograph.pantograph_unstable_of_add_pos`: Lyapunov--Chetaev candidate and instability for
  $a + b > 0$.
- `Pantograph.pantographSeries_negFour_five_fourFifths`, `Pantograph.unstable_fig03_witness`,
  `Pantograph.unstable_fig04_witness`, `Pantograph.unstable_fig05_witness`: Figs. 3--5 witnesses.
- `Pantograph.pantograph_unstable_of_lt_neg`, `Pantograph.pantograph_unstable_of_pos_of_lt_neg`:
  Region 2 complex Laplace instability ($a < 0, b < a$ and $0 < a, b < -a$).
- `Pantograph.not_isLyapunovStable_negThree_negSevenHalves_nineTenths`,
  `Pantograph.not_isLyapunovStable_negOne_negSevenFifths_nineteenTwentieths`,
  `Pantograph.unstable_fig12_witness`: Region 2 counterexamples and Fig. 12 witness.

## Source correspondence

- `main.tex`: Section 2.4 `\label{CheTh}` (lines 225–245),
  Section 2.5.1 `\label{f03}`–`\label{f05}` (lines 258–293), and Section 2.5.2 `\label{f09}`,
  `\label{tab1}` (lines 308–377).

## Formalization Notes

- Section 2.5.2, Table `\label{tab1}`, and Figure `\label{f09}` claim that for $a < 0$ there is a
  threshold $b_* < a$ with stability for $b \in (b_*, a)$ at larger $q \in (0, 1)$; in fact every
  pair with $a < 0, b < a$ is unstable for all $q \in (0, 1)$
  (`Pantograph.pantograph_unstable_of_lt_neg`), refuted at $(-3, -7/2, 9/10)$ and
  $(-1, -7/5, 19/20)$. In `\label{CheTh}`, $\dot V(0) > 0$ alone does not imply unboundedness of
  $V(x(t))$, though instability holds across all sign regimes (`pantograph_unstable_of_add_pos`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace Pantograph

/-! ### 1. Section 2.4 Lyapunov--Chetaev Instability (`a + b > 0`) -/

section LyapunovChetaev

/-- The quadratic Lyapunov--Chetaev candidate function $V(x) = x^2$. -/
def lyapunovChetaev (x : ℝ) : ℝ := x ^ 2

/-- Function-level unfolding of `lyapunovChetaev`. -/
lemma lyapunovChetaev_def : lyapunovChetaev = fun x : ℝ ↦ x ^ 2 := rfl

/-- Pointwise evaluation of `lyapunovChetaev`. -/
@[simp, grind =]
lemma lyapunovChetaev_apply (x : ℝ) : lyapunovChetaev x = x ^ 2 := rfl

/-- Along any solution $x$ of the scalar pantograph equation on $[0, \infty)$, the
Lyapunov--Chetaev function $t \mapsto V(x(t))$ has right derivative $2(a + b) x(0)^2$ at $t = 0$. -/
theorem hasDerivWithinAt_lyapunovChetaev_zero {a b q : ℝ} {x : ℝ → ℝ}
    (hx : IsPantographSol a b q x) :
    HasDerivWithinAt (fun t ↦ lyapunovChetaev (x t)) (2 * (a + b) * x 0 ^ 2) (Set.Ici 0) 0 := by
  have hd := (hx.hasDerivWithinAt le_rfl).fun_mul (hx.hasDerivWithinAt le_rfl)
  have hsq : (fun t ↦ lyapunovChetaev (x t)) = fun t ↦ x t * x t := by ext t; simp [pow_two]
  rw [hsq]; refine hd.congr_deriv ?_; simp only [mul_zero]; ring

private lemma pantographProd_nonneg_of_add_pos {a b q : ℝ} (ha : 0 ≤ a) (hab : 0 < a + b)
    (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : 0 ≤ pantographProd a b q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pantographProd_succ]; refine mul_nonneg ih ?_
    rcases le_or_gt b 0 with hb | hb
    · linarith [mul_le_of_le_one_right (neg_nonneg.mpr hb) (pow_le_one₀ hq0.le hq1.le (n := n))]
    · exact add_nonneg ha (mul_nonneg hb.le (pow_nonneg hq0.le n))

private lemma pow_add_le_pantographProd {a b q : ℝ} (ha : 0 < a) (hb : b ≤ 0) (hab : 0 < a + b)
    (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) : (a + b) ^ n ≤ pantographProd a b q n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pantographProd_succ]
    have hqle : q ^ n ≤ 1 := pow_le_one₀ hq0.le hq1.le
    exact mul_le_mul ih (by nlinarith) hab.le (pantographProd_nonneg_of_add_pos ha.le hab hq0 hq1 n)

private lemma tendsto_atTop_pantographSeries_of_nonneg {a b q : ℝ} (ha : 0 ≤ a)
    (hab : 0 < a + b) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (pantographSeries a b q) atTop atTop := by
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1.le⟩
  have hlin : ∀ t ≥ 0, 1 + (a + b) * t ≤ pantographSeries a b q t := fun t ht ↦ by
    have hnonneg : ∀ n : ℕ, 0 ≤ pantographCoeff a b q n * t ^ n := fun n ↦ by
      rw [pantographCoeff_def]
      have hprod_nonneg : 0 ≤ pantographProd a b q n := by
        rcases eq_or_lt_of_le ha with rfl | ha_pos
        · exact pantographProd_nonneg_of_add_pos le_rfl hab hq0 hq1 n
        · rcases le_or_gt b 0 with hb | hb
          · exact (pow_nonneg hab.le n).trans (pow_add_le_pantographProd ha_pos hb hab hq0 hq1 n)
          · exact pantographProd_nonneg_of_add_pos ha hab hq0 hq1 n
      exact mul_nonneg (div_nonneg hprod_nonneg (Nat.cast_nonneg _)) (pow_nonneg ht n)
    have hle := (summable_pantographSeries (a := a) (b := b) hq_abs t).sum_le_tsum
      (Finset.range 2) (fun n _ ↦ hnonneg n)
    rw [← pantographSeries_apply] at hle
    exact le_trans (by simp [Finset.sum_range_succ, pantographCoeff_def, pantographProd_def]) hle
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).add_atTop (tendsto_id.const_mul_atTop hab))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hlin t ht

private lemma one_le_pantographSeries_of_neg_of_add_pos {a b q : ℝ} (ha : a < 0)
    (hab : 0 < a + b) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ t ≥ 0, 1 ≤ pantographSeries a b q t := by
  let x := pantographSeries a b q
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1.le⟩
  have hx0 : x 0 = 1 := pantographSeries_zero a b q
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (a * x t + b * x (q * t)) t :=
    hasDerivAt_pantographSeries hq_abs
  have hx_cont : Continuous x := continuous_pantographSeries hq_abs
  have hd0 : HasDerivWithinAt x (a + b) (Set.Ioi 0) 0 := by
    simpa only [hx0, mul_zero, mul_one] using (hx_deriv 0).hasDerivWithinAt (s := Set.Ioi 0)
  obtain ⟨δ, hδ, hδ_slope⟩ := Metric.mem_nhdsWithin_iff.mp
    (((hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl 0)).mp hd0).eventually (lt_mem_nhds hab))
  have hδ_gt : ∀ s ∈ Set.Ioc (0 : ℝ) (δ / 2), 1 < x s := fun s hs ↦ by
    have hsl : 0 < slope x 0 s := hδ_slope ⟨by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hs.1]; linarith [hs.2],
      hs.1⟩
    rw [slope_def_field, sub_zero, hx0, div_pos_iff_of_pos_right hs.1] at hsl; linarith
  by_contra hnot; push Not at hnot; obtain ⟨t₀, ht₀_ge, ht₀_lt⟩ := hnot
  have ht₀_gt : δ / 2 < t₀ := by
    by_contra hle; rcases eq_or_lt_of_le ht₀_ge with rfl | ht₀_pos
    · linarith [hx0]
    · linarith [hδ_gt t₀ ⟨ht₀_pos, le_of_not_gt hle⟩]
  let S : Set ℝ := Set.Ici (δ / 2) ∩ x ⁻¹' Set.Iic 1
  have hS_bdd : BddBelow S := ⟨δ / 2, fun _ hs ↦ hs.1⟩
  let T : ℝ := sInf S
  have hT_mem : T ∈ S := (isClosed_Ici.inter (isClosed_Iic.preimage hx_cont)).csInf_mem
    ⟨t₀, ht₀_gt.le, ht₀_lt.le⟩ hS_bdd
  have hT_pos : 0 < T := (half_pos hδ).trans_le hT_mem.1
  have hge1 : ∀ s ∈ Set.Ico (0 : ℝ) T, 1 ≤ x s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · exact hx0.ge
    · by_cases hsδ : s ≤ δ / 2
      · exact (hδ_gt s ⟨hs_pos, hsδ⟩).le
      · by_contra hslt
        linarith [hs.2, csInf_le hS_bdd ⟨(lt_of_not_ge hsδ).le, (lt_of_not_ge hslt).le⟩]
  have hT_ge1 : 1 ≤ x T := by
    have htend : ContinuousWithinAt x (Set.Iio T) T := hx_cont.continuousAt.continuousWithinAt
    exact ge_of_tendsto htend (by filter_upwards [Ico_mem_nhdsLT hT_pos] with s hs; exact hge1 s hs)
  have hxT : x T = 1 := le_antisymm hT_mem.2 hT_ge1
  have hderiv_le : a * x T + b * x (q * T) ≤ 0 := by
    have hslopeT : Tendsto (slope x T) (𝓝[<] T) (𝓝 (a * x T + b * x (q * T))) :=
      (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl T)).mp (hx_deriv T).hasDerivWithinAt
    refine le_of_tendsto hslopeT ?_
    filter_upwards [Ico_mem_nhdsLT hT_pos] with s hs; rw [slope_def_field, hxT]
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hge1 s hs)) (sub_neg.mpr hs.2).le
  have hqT_ge1 := hge1 (q * T) ⟨mul_nonneg hq0.le hT_pos.le, mul_lt_of_lt_one_left hT_pos hq1⟩
  have hb_pos : 0 < b := by linarith
  linarith [show 0 < a * x T + b * x (q * T) by rw [hxT, mul_one]; nlinarith]

private lemma ratchet_step_of_neg_of_add_pos {a b q Δ c T : ℝ} (ha : a < 0) (hab : 0 < a + b)
    (hq0 : 0 < q) (hq1 : q < 1) (hΔ_exp : Real.exp (a * Δ) ≤ (a + b) / (2 * b))
    (hge1 : ∀ t ≥ 0, 1 ≤ pantographSeries a b q t) (hT : 0 ≤ T) (hc0 : 0 ≤ c)
    (hc : ∀ t ≥ T, c ≤ pantographSeries a b q t) :
    ∀ t ≥ T / q + Δ, ((1 + b / (-a)) / 2) * c ≤ pantographSeries a b q t := by
  let x := pantographSeries a b q
  have hx_deriv := hasDerivAt_pantographSeries (a := a) (b := b) (abs_le.mpr ⟨by linarith, hq1.le⟩)
  have hb_pos : 0 < b := by linarith
  have hna_pos : 0 < -a := by linarith
  let T₁ : ℝ := T / q; let f : ℝ → ℝ := fun s ↦ Real.exp (-a * s) * (x s - b * c / (-a))
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (Real.exp (-a * s) * b * (x (q * s) - c)) s := fun s ↦ by
    have h1 : HasDerivAt (fun u ↦ Real.exp (-a * u)) (-a * Real.exp (-a * s)) s := by
      simpa only [id_eq, mul_one, mul_comm (Real.exp (-a * s)) (-a)] using
        ((hasDerivAt_id s).const_mul (-a)).exp
    refine (h1.mul ((hx_deriv s).sub_const _)).congr_deriv ?_; field_simp [ha.ne]; ring
  have hf_mono : MonotoneOn f (Set.Ici T₁) := monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun s ↦ Real.exp (-a * s) * b * (x (q * s) - c)) (convex_Ici T₁)
    (fun s _ ↦ (hf_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hf_deriv s).hasDerivWithinAt) fun s hs ↦ mul_nonneg
      (mul_nonneg (Real.exp_pos _).le hb_pos.le) (sub_nonneg.mpr (hc (q * s) (by
        calc T = q * T₁ := by dsimp only [T₁]; field_simp [hq0.ne']
          _ ≤ q * s := mul_le_mul_of_nonneg_left (interior_Ici.subset hs).le hq0.le)))
  intro t ht
  have hΔ_nonneg : 0 ≤ Δ := by
    by_contra hlt
    linarith [Real.one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg ha (lt_of_not_ge hlt)),
      (div_lt_one (by positivity)).mpr (by linarith : a + b < 2 * b)]
  have ht_ge_T₁ : T₁ ≤ t := by dsimp only [T₁]; linarith
  have hmul := mul_le_mul_of_nonneg_left (hf_mono self_mem_Ici ht_ge_T₁ ht_ge_T₁)
    (Real.exp_pos (a * t)).le
  have hleft : Real.exp (a * t) * f T₁ = Real.exp (a * (t - T₁)) * (x T₁ - b * c / (-a)) := by
    dsimp only [f]; rw [← mul_assoc, ← Real.exp_add]; congr 1; ring_nf
  have hright : Real.exp (a * t) * f t = x t - b * c / (-a) := by
    dsimp only [f]; rw [← mul_assoc, ← Real.exp_add, show a * t + -a * t = 0 by ring,
      Real.exp_zero, one_mul]
  rw [hleft, hright] at hmul
  have hxT₁ : 0 ≤ x T₁ := zero_le_one.trans (hge1 T₁ (div_nonneg hT hq0.le))
  have hstep1 : -(b * c / (-a)) * Real.exp (a * (t - T₁)) ≤ x t - b * c / (-a) := by
    linarith [mul_le_mul_of_nonneg_left (by linarith : -(b * c / (-a)) ≤ x T₁ - b * c / (-a))
      (Real.exp_pos (a * (t - T₁))).le]
  have hexp_le := (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (by linarith : Δ ≤ t - T₁) ha.le)).trans hΔ_exp
  have hstep2 : (b * c / (-a)) * (1 - (a + b) / (2 * b)) ≤ x t := by
    linarith [mul_le_mul_of_nonneg_left hexp_le (div_nonneg (mul_nonneg hb_pos.le hc0) hna_pos.le)]
  have hid : (b * c / (-a)) * (1 - (a + b) / (2 * b)) = ((1 + b / (-a)) / 2) * c := by
    field_simp [ha.ne, hb_pos.ne']; ring
  exact hid ▸ hstep2

private lemma tendsto_atTop_pantographSeries_of_neg_of_add_pos {a b q : ℝ} (ha : a < 0)
    (hab : 0 < a + b) (hq0 : 0 < q) (hq1 : q < 1) :
    Tendsto (pantographSeries a b q) atTop atTop := by
  have hge1 := one_le_pantographSeries_of_neg_of_add_pos ha hab hq0 hq1
  have hb_pos : 0 < b := by linarith
  have hna_pos : 0 < -a := by linarith
  have htend_exp : Tendsto (fun t : ℝ ↦ Real.exp (a * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg ha)
  obtain ⟨TΔ, hTΔ⟩ := eventually_atTop.mp
    (htend_exp.eventually (Iic_mem_nhds (by positivity : 0 < (a + b) / (2 * b))))
  let Δ : ℝ := max TΔ 1
  have hΔ_pos : 0 < Δ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r : ℝ := (1 + b / (-a)) / 2
  have hr_gt : 1 < r := by
    have hba : 1 < b / (-a) := (one_lt_div hna_pos).mpr (by linarith); dsimp only [r]; linarith
  let Tseq : ℕ → ℝ := Nat.rec 0 (fun _ T ↦ T / q + Δ)
  have hTseq_nonneg : ∀ k : ℕ, 0 ≤ Tseq k := fun k ↦ by
    induction k with | zero => exact le_rfl | succ k ih => positivity
  have hratchet : ∀ k : ℕ, ∀ t ≥ Tseq k, r ^ k ≤ pantographSeries a b q t := fun k ↦ by
    induction k with
    | zero => intro t ht; simpa only [pow_zero] using hge1 t ht
    | succ k ih =>
      intro t ht; simpa only [pow_succ'] using ratchet_step_of_neg_of_add_pos ha hab hq0 hq1
        (hTΔ Δ (le_max_left _ _)) hge1 (hTseq_nonneg k) (pow_nonneg (by positivity) k) ih t ht
  rw [tendsto_atTop_atTop]; intro M
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((tendsto_pow_atTop_atTop_of_one_lt hr_gt).eventually (eventually_ge_atTop M))
  refine ⟨Tseq k, fun t ht ↦ (hk k le_rfl).trans (hratchet k t ht)⟩

/-- **Lyapunov--Chetaev instability theorem**: for all $q \in (0, 1)$, the scalar
pantograph equation is unstable whenever $a + b > 0$, covering every sign regime of $a$ and $b$. -/
theorem pantograph_unstable_of_add_pos {a b q : ℝ} (hab : 0 < a + b) (hq0 : 0 < q)
    (hq1 : q < 1) : IsUnstable a b q := by
  refine isUnstable_of_tendsto_atTop hq0.le hq1.le ?_
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · exact tendsto_atTop_pantographSeries_of_neg_of_add_pos ha hab hq0 hq1
  · exact tendsto_atTop_pantographSeries_of_nonneg le_rfl hab hq0 hq1
  · exact tendsto_atTop_pantographSeries_of_nonneg ha.le hab hq0 hq1

/-- Exact linear trajectory $x(t) = 1 + t$ for the Figure 3 parameters $a = -4$, $b = 5$,
$q = 4/5 = -a/b$. -/
theorem pantographSeries_negFour_five_fourFifths (t : ℝ) :
    pantographSeries (-4) 5 (4 / 5 : ℝ) t = 1 + t := by
  have hcoeff_ge2 : ∀ n ≥ 2, pantographCoeff (-4) 5 (4 / 5 : ℝ) n = 0 := fun n hn ↦ by
    rw [pantographCoeff_def, pantographProd_def,
      Finset.prod_eq_zero (i := 1) (Finset.mem_range.mpr (by omega)) (by norm_num), zero_div]
  rw [pantographSeries_apply, tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, pantographCoeff_zero]; ring
  · intro n hn; simp [hcoeff_ge2 n (not_lt.mp (by simpa [Finset.mem_range] using hn))]

/-- Figure 3 validation witness: instability at $a = -4$, $b = 5$, $q = 4/5 = -a/b$. -/
theorem unstable_fig03_witness : IsUnstable (-4) 5 (4 / 5 : ℝ) :=
  pantograph_unstable_of_add_pos (by norm_num) (by norm_num) (by norm_num)

/-- Figure 4 validation witness: instability at $a = -4$, $b = 5$, $q = 3/10 < -a/b$. -/
theorem unstable_fig04_witness : IsUnstable (-4) 5 (3 / 10 : ℝ) :=
  pantograph_unstable_of_add_pos (by norm_num) (by norm_num) (by norm_num)

/-- Figure 5 validation witness: instability at $a = -4$, $b = 5$, $q = 9/10 > -a/b$. -/
theorem unstable_fig05_witness : IsUnstable (-4) 5 (9 / 10 : ℝ) :=
  pantograph_unstable_of_add_pos (by norm_num) (by norm_num) (by norm_num)

end LyapunovChetaev

/-! ### 2. Complex Laplace Transform and Series Representation -/

section ComplexLaplace

private noncomputable def laplaceTransform (a b q : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (0 : ℝ), Complex.exp (-s * (t : ℂ)) * (pantographSeries a b q t : ℂ)
private noncomputable def laplaceTerm (a b q : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (b : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) /
    ∏ j ∈ Finset.range (n + 1), (s - (a : ℂ) * (q : ℂ) ^ j)
private noncomputable def laplaceSeries (a b q : ℝ) (s : ℂ) : ℂ := ∑' n : ℕ, laplaceTerm a b q s n
private noncomputable def shiftedLaplaceTerm (a b q : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (b : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2) /
    ∏ j ∈ Finset.range n, (s - (a : ℂ) * (q : ℂ) ^ (j + 1))

private lemma tri_add_pred (k : ℕ) : k * (k - 1) / 2 + k = (k + 1) * k / 2 := by
  cases k with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel m 1, ← show (m + 1) * m + 2 * (m + 1) = (m + 2) * (m + 1) by ring,
      Nat.add_mul_div_left _ _ zero_lt_two]

private lemma summable_linear_pow_mul_tri {C q : ℝ} (hC : 0 ≤ C) (hq0 : 0 < q) (hq1 : q < 1) :
    Summable fun n : ℕ ↦ ((n : ℝ) + 1) * C ^ n * q ^ (n * (n - 1) / 2) := by
  let C' : ℝ := 2 * max C 1
  have hC'_pos : 0 < C' := by positivity
  have htend_q : Tendsto (fun j : ℕ ↦ C' * q ^ j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).const_mul C'
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (htend_q.eventually (Iic_mem_nhds (by positivity : (0 : ℝ) < 1 / 2)))
  have hpow_le : ∀ n : ℕ, (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ']; push_cast
      linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ n from one_le_pow₀ (by norm_num)]
  have htail : ∀ n ≥ 2 * k + 1,
      ((n : ℝ) + 1) * C ^ n * q ^ (n * (n - 1) / 2) ≤ (1 / 2 : ℝ) ^ n := fun n hn ↦ by
    have h2 : n * (2 * k) ≤ n * (n - 1) := Nat.mul_le_mul_left n (by omega)
    have hq_tri : q ^ (n * (n - 1) / 2) ≤ (q ^ k) ^ n := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one hq0.le hq1.le
        ((Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith))
    have hC_le : ((n : ℝ) + 1) * C ^ n ≤ C' ^ n := by
      calc ((n : ℝ) + 1) * C ^ n
          ≤ (2 : ℝ) ^ n * (max C 1) ^ n := mul_le_mul (hpow_le n)
            (pow_le_pow_left₀ hC (le_max_left C 1) n) (pow_nonneg hC n) (pow_nonneg zero_le_two n)
        _ = C' ^ n := by rw [← mul_pow]
    calc ((n : ℝ) + 1) * C ^ n * q ^ (n * (n - 1) / 2)
        ≤ C' ^ n * (q ^ k) ^ n :=
          mul_le_mul hC_le hq_tri (pow_nonneg hq0.le _) (pow_nonneg hC'_pos.le n)
      _ = (C' * q ^ k) ^ n := by rw [← mul_pow]
      _ ≤ (1 / 2 : ℝ) ^ n := pow_le_pow_left₀ (by positivity) (hk k le_rfl) n
  rw [← summable_nat_add_iff (2 * k + 1)]
  exact .of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ htail (n + (2 * k + 1)) (by omega))
    ((summable_nat_add_iff (2 * k + 1)).mpr
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)))

private lemma div_pow_le_linear_pow_tri {b c₀ q : ℝ} (hc₀ : 0 < c₀) (hq0 : 0 < q)
    (n : ℕ) : |b| ^ n * q ^ (n * (n - 1) / 2) / c₀ ^ n ≤
      ((n : ℝ) + 1) * (|b| / c₀) ^ n * q ^ (n * (n - 1) / 2) := by
  rw [show |b| ^ n * q ^ (n * (n - 1) / 2) / c₀ ^ n =
      1 * (|b| / c₀) ^ n * q ^ (n * (n - 1) / 2) by rw [div_pow]; ring]
  gcongr; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

private lemma norm_shiftedLaplaceTerm_le {a b q c₀ : ℝ} (hc₀ : 0 < c₀) (hq0 : 0 < q) {s : ℂ}
    (hs : ∀ j : ℕ, c₀ ≤ ‖s - (a : ℂ) * (q : ℂ) ^ (j + 1)‖) (n : ℕ) :
    ‖shiftedLaplaceTerm a b q s n‖ ≤ ((n : ℝ) + 1) * (|b| / c₀) ^ n * q ^ (n * (n - 1) / 2) := by
  have hprod_ge : c₀ ^ n ≤ ∏ j ∈ Finset.range n, ‖s - (a : ℂ) * (q : ℂ) ^ (j + 1)‖ := by
    rw [show c₀ ^ n = ∏ _j ∈ Finset.range n, c₀ by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hc₀.le) (fun j _ ↦ hs j)
  dsimp only [shiftedLaplaceTerm]
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, norm_prod]
  exact (div_le_div_of_nonneg_left (by positivity) (pow_pos hc₀ n) hprod_ge).trans
    (div_pow_le_linear_pow_tri hc₀ hq0 n)

private lemma norm_laplaceTerm_le_of_lb {a b q c₀ : ℝ} (hc₀ : 0 < c₀) (hq0 : 0 < q) {s : ℂ}
    (hs : ∀ j : ℕ, c₀ ≤ ‖s - (a : ℂ) * (q : ℂ) ^ j‖) (n : ℕ) :
    ‖laplaceTerm a b q s n‖ ≤ |b| ^ n * q ^ (n * (n - 1) / 2) / c₀ ^ (n + 1) := by
  have hprod_ge : c₀ ^ (n + 1) ≤ ∏ j ∈ Finset.range (n + 1), ‖s - (a : ℂ) * (q : ℂ) ^ j‖ := by
    rw [show c₀ ^ (n + 1) = ∏ _j ∈ Finset.range (n + 1), c₀ by simp]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ hc₀.le) (fun j _ ↦ hs j)
  dsimp only [laplaceTerm]
  rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0, norm_prod]
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hc₀ (n + 1)) hprod_ge

private lemma summable_laplaceSeries_of_pole_lb {a b q c₀ : ℝ} (hc₀ : 0 < c₀) (hq0 : 0 < q)
    (hq1 : q < 1) {s : ℂ} (hs : ∀ j : ℕ, c₀ ≤ ‖s - (a : ℂ) * (q : ℂ) ^ j‖) :
    Summable (laplaceTerm a b q s) := by
  refine .of_norm_bounded ((summable_linear_pow_mul_tri (div_nonneg (abs_nonneg b) hc₀.le)
    hq0 hq1).mul_left c₀⁻¹) fun n ↦ ?_
  calc ‖laplaceTerm a b q s n‖
      ≤ |b| ^ n * q ^ (n * (n - 1) / 2) / c₀ ^ (n + 1) := norm_laplaceTerm_le_of_lb hc₀ hq0 hs n
    _ = c₀⁻¹ * (|b| ^ n * q ^ (n * (n - 1) / 2) / c₀ ^ n) := by rw [pow_succ']; ring
    _ ≤ c₀⁻¹ * (((n : ℝ) + 1) * (|b| / c₀) ^ n * q ^ (n * (n - 1) / 2)) :=
        mul_le_mul_of_nonneg_left (div_pow_le_linear_pow_tri hc₀ hq0 n) (by positivity)

private lemma sub_mul_laplaceSeries_eq_tsum_shifted {a b q : ℝ} {s : ℂ} (hsa : s ≠ (a : ℂ)) :
    (s - (a : ℂ)) * laplaceSeries a b q s = ∑' n : ℕ, shiftedLaplaceTerm a b q s n := by
  rw [laplaceSeries, ← tsum_mul_left]; congr 1; ext n
  dsimp only [laplaceTerm, shiftedLaplaceTerm]; rw [Finset.prod_range_succ', pow_zero, mul_one]
  field_simp [sub_ne_zero.mpr hsa]

private lemma continuousOn_shiftedLaplaceSeries {a b q c₀ : ℝ} (hc₀ : 0 < c₀) (hq0 : 0 < q)
    (hq1 : q < 1) {U : Set ℂ}
    (hpole : ∀ s ∈ U, ∀ j : ℕ, c₀ ≤ ‖s - (a : ℂ) * (q : ℂ) ^ (j + 1)‖) :
    ContinuousOn (fun s : ℂ ↦ ∑' n : ℕ, shiftedLaplaceTerm a b q s n) U := by
  refine continuousOn_tsum (fun n ↦ ?_)
    (summable_linear_pow_mul_tri (div_nonneg (abs_nonneg b) hc₀.le) hq0 hq1)
    fun n s hs ↦ norm_shiftedLaplaceTerm_le hc₀ hq0 (hpole s hs) n
  dsimp only [shiftedLaplaceTerm]
  refine continuousOn_const.div (continuousOn_finsetProd (Finset.range n) fun j _ ↦ by fun_prop)
    fun s hs ↦ Finset.prod_ne_zero_iff.mpr fun j _ ↦ norm_pos_iff.mp (hc₀.trans_le (hpole s hs j))

private lemma summable_limitFun_series {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) :
    Summable fun n : ℕ ↦
      z ^ n * q ^ (n * (n - 1) / 2) / ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  refine .of_norm_bounded (summable_linear_pow_mul_tri (div_nonneg (abs_nonneg z) h1q.le) hq0 hq1)
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos hq0]
  have hprod_ge : (1 - q) ^ n ≤ |∏ j ∈ Finset.range n, (1 - q ^ (j + 1))| := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)),
      show (1 - q) ^ n = ∏ _j ∈ Finset.range n, (1 - q) by simp]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ h1q.le) fun j _ ↦ ?_
    have hq_le : q ^ (j + 1) ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_left 1 j)
    linarith
  refine (div_le_div_of_nonneg_left (by positivity) (pow_pos h1q n) hprod_ge).trans ?_
  simpa only [abs_abs] using div_pow_le_linear_pow_tri (b := z) h1q hq0 n

private lemma tsum_shiftedLaplaceTerm_ofReal {a b q : ℝ} (ha : a ≠ 0) (hq0 : 0 < q) (hq1 : q < 1) :
    (∑' n : ℕ, shiftedLaplaceTerm a b q (a : ℂ) n) =
      ((∑' n : ℕ, (b / a) ^ n * q ^ (n * (n - 1) / 2) /
        ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) : ℝ) : ℂ) := by
  have hterm_eq : ∀ n : ℕ, shiftedLaplaceTerm a b q (a : ℂ) n =
      (((b / a) ^ n * q ^ (n * (n - 1) / 2) / ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) : ℝ) :
        ℂ) := fun n ↦ by
    dsimp only [shiftedLaplaceTerm]
    have hprod_eq : ∏ j ∈ Finset.range n, ((a : ℂ) - (a : ℂ) * (q : ℂ) ^ (j + 1)) =
        (a : ℂ) ^ n * ∏ j ∈ Finset.range n, (1 - (q : ℂ) ^ (j + 1)) := by
      rw [show (a : ℂ) ^ n = ∏ _j ∈ Finset.range n, (a : ℂ) by simp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by ring
    rw [hprod_eq]; push_cast; rw [div_pow]
    field_simp [pow_ne_zero n (Complex.ofReal_ne_zero.mpr ha)]
  simp_rw [hterm_eq]
  exact (Complex.ofRealCLM.map_tsum (summable_limitFun_series hq0 hq1 (b / a))).symm

private lemma hasDerivAt_neg_exp_div {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    HasDerivAt (fun u ↦ -Real.exp (-σ * u) / σ) (Real.exp (-σ * t)) t := by
  refine (((hasDerivAt_id t).const_mul (-σ)).exp.neg.div_const σ).congr_deriv ?_
  simp only [id_eq, mul_one]; field_simp [hσ.ne']

private lemma tendsto_neg_exp_div {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun t : ℝ ↦ -Real.exp (-σ * t) / σ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-σ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ))
  simpa only [neg_zero, zero_div] using h1.neg.div_const σ

private lemma integrableOn_exp_neg_mul_Ioi {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-σ * t)) (Set.Ioi 0) :=
  integrableOn_Ioi_deriv_of_nonneg' (fun t _ ↦ hasDerivAt_neg_exp_div hσ t)
    (fun _ _ ↦ (Real.exp_pos _).le) (tendsto_neg_exp_div hσ)

private lemma norm_exp_neg_mul_ofReal (s : ℂ) (t : ℝ) :
    ‖Complex.exp (-s * (t : ℂ))‖ = Real.exp (-s.re * t) := by
  rw [Complex.norm_exp]; congr 1; simp [Complex.mul_re]

private lemma integrableOn_laplace_integrand {a b q M : ℝ} (hq : |q| ≤ 1)
    (hM : ∀ t ≥ 0, |pantographSeries a b q t| ≤ M) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (pantographSeries a b q t : ℂ))
      (Set.Ioi 0) := by
  have hcont : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (pantographSeries a b q t : ℂ) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_pantographSeries hq))
  refine ((integrableOn_exp_neg_mul_Ioi hs).const_mul M).mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, norm_exp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, mul_comm M]
  exact mul_le_mul_of_nonneg_left (hM t ht.le) (Real.exp_pos _).le

private lemma norm_laplaceTransform_le {a b q M : ℝ} (hq : |q| ≤ 1)
    (hM : ∀ t ≥ 0, |pantographSeries a b q t| ≤ M) {s : ℂ} (hs : 0 < s.re) :
    ‖laplaceTransform a b q s‖ ≤ M / s.re := by
  have hint := integrableOn_laplace_integrand hq hM hs
  have hmono : (∫ t in Set.Ioi (0 : ℝ),
        ‖Complex.exp (-s * (t : ℂ)) * (pantographSeries a b q t : ℂ)‖) ≤
      ∫ t in Set.Ioi (0 : ℝ), M * Real.exp (-s.re * t) := by
    refine setIntegral_mono_on hint.norm ((integrableOn_exp_neg_mul_Ioi hs).const_mul M)
      measurableSet_Ioi fun t ht ↦ ?_
    rw [norm_mul, norm_exp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM t ht.le) (Real.exp_pos _).le
  have hint_exp : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-s.re * t) = s.re⁻¹ := by
    simpa only [mul_zero, Real.exp_zero, zero_sub, neg_div, neg_neg, one_div] using
      integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hasDerivAt_neg_exp_div hs t)
        (integrableOn_exp_neg_mul_Ioi hs) (tendsto_neg_exp_div hs)
  calc ‖laplaceTransform a b q s‖ ≤ _ := norm_integral_le_integral_norm _
    _ ≤ _ := hmono
    _ = M / s.re := by rw [integral_const_mul, hint_exp, div_eq_mul_inv]

private lemma laplaceTransform_functional_eq {a b q M : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hM : ∀ t ≥ 0, |pantographSeries a b q t| ≤ M) {s : ℂ} (hs : 0 < s.re) :
    (s - (a : ℂ)) * laplaceTransform a b q s =
      1 + ((b : ℂ) / (q : ℂ)) * laplaceTransform a b q (s / (q : ℂ)) := by
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1⟩
  let x := pantographSeries a b q
  let F : ℝ → ℂ := fun t ↦ Complex.exp (-s * (t : ℂ)) * (x t : ℂ)
  let F' : ℝ → ℂ := fun t ↦ ((a : ℂ) - s) * F t +
    (b : ℂ) * (Complex.exp (-s * (t : ℂ)) * (x (q * t) : ℂ))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ -s * (u : ℂ)) (-s) t := by
      simpa only [Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] using
        (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-s)
    have hexp := (Complex.hasDerivAt_exp (-s * (t : ℂ))).scomp t hlin
    have hx_c := (hasDerivAt_pantographSeries (a := a) (b := b) hq_abs t).ofReal_comp
    refine (hexp.mul hx_c).congr_deriv ?_
    dsimp only [F', F, Function.comp_apply, x]; rw [smul_eq_mul]; push_cast; ring
  have hcont_F : Continuous F :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp (continuous_pantographSeries hq_abs))
  have hcont_G : Continuous fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (x (q * t) : ℂ) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp
        ((continuous_pantographSeries hq_abs).comp (continuous_const.mul continuous_id)))
  have hcont_F' : Continuous F' := ((continuous_const (y := (a : ℂ) - s)).mul hcont_F).add
    ((continuous_const (y := (b : ℂ))).mul hcont_G)
  have h_eq : ∀ T : ℝ, 0 ≤ T → (s - (a : ℂ)) * (∫ t in (0 : ℝ)..T, F t) = 1 - F T +
      ((b : ℂ) / (q : ℂ)) * (∫ u in (0 : ℝ)..(q * T),
        Complex.exp (-(s / (q : ℂ)) * (u : ℂ)) * (x u : ℂ)) := fun T hT ↦ by
    have hftc : (∫ t in (0 : ℝ)..T, F' t) = F T - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT hcont_F.continuousOn
        (fun t _ ↦ hF_deriv t) (hcont_F'.intervalIntegrable (μ := volume) 0 T)
    have hi1 : IntervalIntegrable (fun t ↦ ((a : ℂ) - s) * F t) volume 0 T :=
      ((continuous_const (y := (a : ℂ) - s)).mul hcont_F).intervalIntegrable 0 T
    have hi2 : IntervalIntegrable (fun t ↦ (b : ℂ) * (Complex.exp (-s * (t : ℂ)) * (x (q * t) : ℂ)))
        volume 0 T := ((continuous_const (y := (b : ℂ))).mul hcont_G).intervalIntegrable 0 T
    have hsplit : (∫ t in (0 : ℝ)..T, F' t) = ((a : ℂ) - s) * (∫ t in (0 : ℝ)..T, F t) +
        (b : ℂ) * (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (x (q * t) : ℂ)) := by
      change (∫ t in (0 : ℝ)..T, (((a : ℂ) - s) * F t +
        (b : ℂ) * (Complex.exp (-s * (t : ℂ)) * (x (q * t) : ℂ)))) = _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hcomp_eq : (fun t : ℝ ↦ Complex.exp (-s * (t : ℂ)) * (x (q * t) : ℂ)) =
        fun t : ℝ ↦ Complex.exp (-(s / (q : ℂ)) * ((q * t : ℝ) : ℂ)) * (x (q * t) : ℂ) := by
      ext t; congr 2; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hq0.ne']
    have hsub : (∫ t in (0 : ℝ)..T, Complex.exp (-s * (t : ℂ)) * (x (q * t) : ℂ)) =
        (q : ℂ)⁻¹ * ∫ u in (0 : ℝ)..(q * T),
          Complex.exp (-(s / (q : ℂ)) * (u : ℂ)) * (x u : ℂ) := by
      rw [hcomp_eq, intervalIntegral.integral_comp_mul_left
        (f := fun u : ℝ ↦ Complex.exp (-(s / (q : ℂ)) * (u : ℂ)) * (x u : ℂ))
        (a := 0) (b := T) hq0.ne', mul_zero, Complex.real_smul, Complex.ofReal_inv]
    have hF0 : F 0 = 1 := by simp [F, x, pantographSeries_zero]
    have h1 : ((a : ℂ) - s) * (∫ t in (0 : ℝ)..T, F t) + (b : ℂ) * ((q : ℂ)⁻¹ *
        ∫ u in (0 : ℝ)..(q * T), Complex.exp (-(s / (q : ℂ)) * (u : ℂ)) * (x u : ℂ)) = F T - 1 := by
      rw [← hsub, ← hsplit, hftc, hF0]
    linear_combination -h1
  have hsq_re : 0 < (s / (q : ℂ)).re := by rw [Complex.div_ofReal_re]; exact div_pos hs hq0
  have htend_F : Tendsto F atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hexp_t : Tendsto (fun t : ℝ ↦ M * Real.exp (-s.re * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-s.re * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hs))
      simpa only [mul_zero] using h1.const_mul M
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_t
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; dsimp only [F]
    rw [norm_mul, norm_exp_neg_mul_ofReal, Complex.norm_real, Real.norm_eq_abs, mul_comm M]
    exact mul_le_mul_of_nonneg_left (hM t ht) (Real.exp_pos _).le
  have htend_lhs := (intervalIntegral_tendsto_integral_Ioi 0
    (integrableOn_laplace_integrand hq_abs hM hs) tendsto_id).const_mul (s - (a : ℂ))
  have htend_rhs : Tendsto (fun T : ℝ ↦ 1 - F T + ((b : ℂ) / (q : ℂ)) * (∫ u in (0 : ℝ)..(q * T),
        Complex.exp (-(s / (q : ℂ)) * (u : ℂ)) * (x u : ℂ)))
      atTop (𝓝 (1 + ((b : ℂ) / (q : ℂ)) * laplaceTransform a b q (s / (q : ℂ)))) := by
    have h2 : Tendsto (fun T : ℝ ↦ ∫ u in (0 : ℝ)..(q * T),
          Complex.exp (-(s / (q : ℂ)) * (u : ℂ)) * (x u : ℂ))
        atTop (𝓝 (laplaceTransform a b q (s / (q : ℂ)))) :=
      (intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_laplace_integrand hq_abs hM hsq_re)
        (tendsto_id.const_mul_atTop hq0)).congr fun _ ↦ rfl
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := (1 : ℂ))).sub htend_F).add (h2.const_mul _)
  refine tendsto_nhds_unique (htend_lhs.congr' ?_) htend_rhs
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT; exact h_eq T hT

private lemma laplaceTransform_iterated {a b q M : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hM : ∀ t ≥ 0, |pantographSeries a b q t| ≤ M) {s : ℂ} (hs : max 0 a < s.re) (N : ℕ)
    (hN : 1 ≤ N) :
    laplaceTransform a b q s =
      (∑ n ∈ Finset.range N, laplaceTerm a b q s n) +
        ((b : ℂ) ^ N * (q : ℂ) ^ ((N - 1) * (N - 2) / 2) / (q : ℂ) /
          ∏ j ∈ Finset.range N, (s - (a : ℂ) * (q : ℂ) ^ j)) *
          laplaceTransform a b q (s / (q : ℂ) ^ N) := by
  have hs0 : 0 < s.re := lt_of_le_of_lt (le_max_left 0 a) hs
  have hden_ne : ∀ j : ℕ, s - (a : ℂ) * (q : ℂ) ^ j ≠ 0 := fun j hzero ↦ by
    have hre := congrArg Complex.re hzero
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re,
      Complex.zero_re, sub_eq_zero] at hre
    rcases le_or_gt a 0 with ha | ha
    · linarith [mul_nonpos_of_nonpos_of_nonneg ha (pow_nonneg hq0.le j), le_max_left (0 : ℝ) a]
    · linarith [mul_le_of_le_one_right ha.le (pow_le_one₀ hq0.le hq1 (n := j)),
        le_max_right (0 : ℝ) a]
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  induction N, hN using Nat.le_induction with
  | base =>
    have hfe := laplaceTransform_functional_eq hq0 hq1 hM hs0
    have h1 : laplaceTransform a b q s =
        (1 + ((b : ℂ) / (q : ℂ)) * laplaceTransform a b q (s / (q : ℂ))) / (s - (a : ℂ)) :=
      (eq_div_iff (by simpa using hden_ne 0)).mpr (by rw [mul_comm]; exact hfe)
    simpa [laplaceTerm, add_div] using h1.trans (by rw [add_div]; ring)
  | succ N hN ih =>
    have hsN_re : 0 < (s / (q : ℂ) ^ N).re := by
      rw [← Complex.ofReal_pow, Complex.div_ofReal_re]; exact div_pos hs0 (pow_pos hq0 N)
    have hfe := laplaceTransform_functional_eq hq0 hq1 hM hsN_re
    have hN_ne : s - (a : ℂ) * (q : ℂ) ^ N ≠ 0 := hden_ne N
    have hqN_ne : (q : ℂ) ^ N ≠ 0 := pow_ne_zero N hq_ne
    have hsub_ne : s / (q : ℂ) ^ N - (a : ℂ) ≠ 0 := fun h0 ↦ hN_ne <| by
      rw [show s - (a : ℂ) * (q : ℂ) ^ N = (s / (q : ℂ) ^ N - (a : ℂ)) * (q : ℂ) ^ N by
        field_simp [hqN_ne], h0, zero_mul]
    have hqN : (q : ℂ) ^ N = (q : ℂ) ^ (N - 1) * (q : ℂ) := by
      cases N with | zero => omega | succ m => simp [pow_succ]
    have hLN : laplaceTransform a b q (s / (q : ℂ) ^ N) =
        (q : ℂ) ^ N / (s - (a : ℂ) * (q : ℂ) ^ N) + ((b : ℂ) * (q : ℂ) ^ (N - 1) /
          (s - (a : ℂ) * (q : ℂ) ^ N)) * laplaceTransform a b q (s / (q : ℂ) ^ (N + 1)) := by
      rw [show s / (q : ℂ) ^ N / (q : ℂ) = s / (q : ℂ) ^ (N + 1) by rw [pow_succ, div_div]] at hfe
      have h1 : laplaceTransform a b q (s / (q : ℂ) ^ N) =
          (1 + ((b : ℂ) / (q : ℂ)) * laplaceTransform a b q (s / (q : ℂ) ^ (N + 1))) /
            (s / (q : ℂ) ^ N - (a : ℂ)) := (eq_div_iff hsub_ne).mpr (by rw [mul_comm]; exact hfe)
      rw [h1, show s / (q : ℂ) ^ N - (a : ℂ) = (s - (a : ℂ) * (q : ℂ) ^ N) / (q : ℂ) ^ N by
        field_simp [hqN_ne], hqN]
      field_simp [hq_ne, hN_ne, pow_ne_zero (N - 1) hq_ne]
    rw [ih, hLN, Finset.sum_range_succ, add_assoc]; congr 1
    have htri1 : (N - 1) * (N - 2) / 2 + (N - 1) = N * (N - 1) / 2 := by
      cases N with | zero => omega | succ m => simpa [Nat.add_sub_cancel] using tri_add_pred m
    have hq_exp : (q : ℂ) ^ ((N - 1) * (N - 2) / 2) * (q : ℂ) ^ (N - 1) =
        (q : ℂ) ^ (N * (N - 1) / 2) := by rw [← pow_add, htri1]
    let P := ∏ j ∈ Finset.range N, (s - (a : ℂ) * (q : ℂ) ^ j)
    let D := s - (a : ℂ) * (q : ℂ) ^ N
    have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hden_ne j
    rw [mul_add]; congr 1
    · dsimp only [laplaceTerm]; rw [Finset.prod_range_succ]
      change ((b : ℂ) ^ N * (q : ℂ) ^ ((N - 1) * (N - 2) / 2) / (q : ℂ) / P) * ((q : ℂ) ^ N / D) =
        (b : ℂ) ^ N * (q : ℂ) ^ (N * (N - 1) / 2) / (P * D)
      rw [hqN, ← hq_exp]; field_simp [hq_ne, hP_ne, hN_ne]
    · rw [Finset.prod_range_succ, Nat.add_sub_cancel, show N + 1 - 2 = N - 1 by omega]
      let L := laplaceTransform a b q (s / (q : ℂ) ^ (N + 1))
      change ((b : ℂ) ^ N * (q : ℂ) ^ ((N - 1) * (N - 2) / 2) / (q : ℂ) / P) *
          ((b : ℂ) * (q : ℂ) ^ (N - 1) / D * L) =
        (b : ℂ) ^ (N + 1) * (q : ℂ) ^ (N * (N - 1) / 2) / (q : ℂ) / (P * D) * L
      rw [pow_succ, ← hq_exp]; field_simp [hq_ne, hP_ne, hN_ne]

private lemma laplaceTransform_eq_laplaceSeries {a b q M : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : ∀ t ≥ 0, |pantographSeries a b q t| ≤ M) {s : ℂ} (hs : max 0 a < s.re) :
    laplaceTransform a b q s = laplaceSeries a b q s := by
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1.le⟩
  have hs0 : 0 < s.re := lt_of_le_of_lt (le_max_left 0 a) hs
  let c : ℝ := s.re - max 0 a; have hc_pos : 0 < c := sub_pos.mpr hs
  have hden_ge : ∀ j : ℕ, c ≤ ‖s - (a : ℂ) * (q : ℂ) ^ j‖ := fun j ↦ by
    have hre_ge : c ≤ (s - (a : ℂ) * (q : ℂ) ^ j).re := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
      dsimp only [c]; rcases le_or_gt a 0 with ha | ha
      · linarith [mul_nonpos_of_nonpos_of_nonneg ha (pow_nonneg hq0.le j), le_max_left (0 : ℝ) a]
      · linarith [mul_le_of_le_one_right ha.le (pow_le_one₀ hq0.le hq1.le (n := j)),
          le_max_right (0 : ℝ) a]
    exact hre_ge.trans (Complex.re_le_norm _)
  have hsum_tri := summable_linear_pow_mul_tri (div_nonneg (abs_nonneg b) hc_pos.le) hq0 hq1
  have hsum_S := summable_laplaceSeries_of_pole_lb (b := b) hc_pos hq0 hq1 hden_ge
  have hrem_tend : Tendsto (fun N : ℕ ↦ ((b : ℂ) ^ N * (q : ℂ) ^ ((N - 1) * (N - 2) / 2) / (q : ℂ) /
        ∏ j ∈ Finset.range N, (s - (a : ℂ) * (q : ℂ) ^ j)) *
        laplaceTransform a b q (s / (q : ℂ) ^ N)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have htend0 : Tendsto (fun N : ℕ ↦
        (M / s.re) * (((N : ℝ) + 1) * (|b| / c) ^ N * q ^ (N * (N - 1) / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hsum_tri.tendsto_atTop_zero.const_mul (M / s.re)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hsN_re' : (s / (q : ℂ) ^ N).re = s.re / q ^ N := by
      rw [← Complex.ofReal_pow, Complex.div_ofReal_re]
    have hLN_le : ‖laplaceTransform a b q (s / (q : ℂ) ^ N)‖ ≤ M * q ^ N / s.re := by
      have h1 := norm_laplaceTransform_le hq_abs hM (hsN_re'.symm ▸ div_pos hs0 (pow_pos hq0 N))
      rw [hsN_re', div_div_eq_mul_div] at h1; exact h1
    have hprod_ge : c ^ N ≤ ∏ j ∈ Finset.range N, ‖s - (a : ℂ) * (q : ℂ) ^ j‖ := by
      rw [show c ^ N = ∏ _j ∈ Finset.range N, c by simp]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ hc_pos.le) (fun j _ ↦ hden_ge j)
    have hM_nonneg : 0 ≤ M := (abs_nonneg (pantographSeries a b q 0)).trans (hM 0 le_rfl)
    have htri1 : (N - 1) * (N - 2) / 2 + (N - 1) = N * (N - 1) / 2 := by
      cases N with | zero => omega | succ m => simpa [Nat.add_sub_cancel] using tri_add_pred m
    have hq_exp : q ^ ((N - 1) * (N - 2) / 2) / q * q ^ N = q ^ (N * (N - 1) / 2) := by
      rw [show q ^ N = q ^ (N - 1) * q by cases N with | zero => omega | succ m => simp [pow_succ]]
      field_simp [hq0.ne']; rw [← pow_add, htri1]
    simp only [norm_mul, norm_div, norm_pow, norm_prod, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hq0]
    calc (|b| ^ N * q ^ ((N - 1) * (N - 2) / 2) / q /
          ∏ j ∈ Finset.range N, ‖s - (a : ℂ) * (q : ℂ) ^ j‖) *
          ‖laplaceTransform a b q (s / (q : ℂ) ^ N)‖
        ≤ (|b| ^ N * q ^ ((N - 1) * (N - 2) / 2) / q / c ^ N) * (M * q ^ N / s.re) :=
          mul_le_mul (div_le_div_of_nonneg_left (by positivity) (pow_pos hc_pos N) hprod_ge)
            hLN_le (norm_nonneg _) (by positivity)
      _ = (M / s.re) * (|b| ^ N * q ^ (N * (N - 1) / 2) / c ^ N) := by rw [← hq_exp]; ring
      _ ≤ (M / s.re) * (((N : ℝ) + 1) * (|b| / c) ^ N * q ^ (N * (N - 1) / 2)) :=
          mul_le_mul_of_nonneg_left (div_pow_le_linear_pow_tri hc_pos hq0 N) (by positivity)
  have htend_rhs : Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, laplaceTerm a b q s n) +
      ((b : ℂ) ^ N * (q : ℂ) ^ ((N - 1) * (N - 2) / 2) / (q : ℂ) /
        ∏ j ∈ Finset.range N, (s - (a : ℂ) * (q : ℂ) ^ j)) *
        laplaceTransform a b q (s / (q : ℂ) ^ N)) atTop (𝓝 (laplaceSeries a b q s)) := by
    rw [laplaceSeries]; simpa only [add_zero] using hsum_S.hasSum.tendsto_sum_nat.add hrem_tend
  refine tendsto_nhds_unique tendsto_const_nhds (htend_rhs.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact (laplaceTransform_iterated hq0 hq1.le hM hs N hN).symm

end ComplexLaplace

/-! ### 3. Region 2 Instability: Case `a < 0, b < a` -/

section RegionTwoNeg

private noncomputable def antiSeriesTerm (a b q : ℝ) (s : ℂ) (m : ℕ) : ℂ :=
  ((q : ℂ) ^ (m + 1) / (b : ℂ) ^ (m + 1)) * ∏ j ∈ Finset.range m, ((q : ℂ) ^ (j + 1) * s - (a : ℂ))
private noncomputable def antiSeriesQ (a b q : ℝ) (s : ℂ) : ℂ := ∑' m : ℕ, antiSeriesTerm a b q s m
private noncomputable def laplaceCont (a b q : ℝ) (s : ℂ) : ℂ :=
  laplaceSeries a b q s + antiSeriesQ a b q s

private lemma exists_antiSeries_weight {a b q R : ℝ} (ha : a < 0) (hb : b < a) (hq0 : 0 < q)
    (hq1 : q < 1) (hR : 0 ≤ R) :
    ∃ (K : ℝ) (w : ℕ → ℝ), 0 ≤ K ∧ (∀ j, |b| ≤ w j) ∧
      (∀ j, ∀ s ∈ Metric.ball (0 : ℂ) R, ‖(q : ℂ) ^ (j + 1) * s - (a : ℂ)‖ ≤ w j) ∧
      (∀ m : ℕ, ∏ j ∈ Finset.range m, w j ≤ K * |b| ^ m) := by
  have hba_lt : |a| < |b| := by rw [abs_of_neg ha, abs_of_neg (hb.trans ha)]; linarith
  have hb_ne : b ≠ 0 := (hb.trans ha).ne
  have hqR : Tendsto (fun j : ℕ ↦ q ^ (j + 1) * R) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp
        (tendsto_add_atTop_nat 1)).mul_const R
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hqR.eventually (Iic_mem_nhds (sub_pos.mpr hba_lt)))
  let W : ℝ := max |b| (R + |a|); let w : ℕ → ℝ := fun j ↦ if j < J then W else |b|
  have hw_ge : ∀ j, |b| ≤ w j := fun j ↦ by
    dsimp only [w]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
  let K : ℝ := (W / |b|) ^ J
  have hW_div : 1 ≤ W / |b| := (one_le_div (abs_pos.mpr hb_ne)).mpr (le_max_left _ _)
  refine ⟨K, w, by positivity, hw_ge, fun j s hs ↦ ?_, fun m ↦ ?_⟩
  · have hs_lt : ‖s‖ < R := by simpa [Metric.mem_ball] using hs
    have h1 : ‖(q : ℂ) ^ (j + 1) * s - (a : ℂ)‖ ≤ q ^ (j + 1) * R + |a| := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0,
        Complex.norm_real, Real.norm_eq_abs]
      gcongr
    dsimp only [w]; split_ifs with hj
    · calc ‖(q : ℂ) ^ (j + 1) * s - (a : ℂ)‖ ≤ q ^ (j + 1) * R + |a| := h1
        _ ≤ 1 * R + |a| := by gcongr; exact pow_le_one₀ hq0.le hq1.le
        _ ≤ W := by rw [one_mul]; exact le_max_right _ _
    · linarith [hJ j (not_lt.mp hj)]
  · have hw_bound : ∀ j, w j ≤ (if j < J then W / |b| else 1) * |b| := fun j ↦ by
      dsimp only [w]; by_cases hj : j < J
      · simp only [hj, ↓reduceIte]; field_simp [abs_pos.mpr hb_ne]; exact le_rfl
      · simp [hj]
    have hite_prod : ∏ j ∈ Finset.range m, (if j < J then W / |b| else 1) ≤ K := by
      by_cases hmJ : m ≤ J
      · refine le_trans (le_of_eq ?_) (pow_le_pow_right₀ hW_div hmJ)
        exact (Finset.prod_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦
          absurd ((Finset.mem_range.mp hj).trans_le hmJ) h).trans
          (by simp only [Finset.prod_const, Finset.card_range])
      · rw [← Finset.prod_sdiff (Finset.range_mono (not_le.mp hmJ).le)]
        have h1 : ∏ j ∈ Finset.range J, (if j < J then W / |b| else 1) = K :=
          (Finset.prod_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦
            absurd (Finset.mem_range.mp hj) h).trans
            (by simp only [Finset.prod_const, Finset.card_range, K])
        have h2 : ∏ j ∈ Finset.range m \ Finset.range J, (if j < J then W / |b| else 1) = 1 :=
          Finset.prod_eq_one fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
            absurd (Finset.mem_range.mpr h) (Finset.mem_sdiff.mp hj).2
        rw [h1, h2, one_mul]
    calc ∏ j ∈ Finset.range m, w j
        ≤ ∏ j ∈ Finset.range m, ((if j < J then W / |b| else 1) * |b|) :=
          Finset.prod_le_prod₀ (fun j _ ↦ (abs_nonneg b).trans (hw_ge j)) (fun j _ ↦ hw_bound j)
      _ = (∏ j ∈ Finset.range m, (if j < J then W / |b| else 1)) * |b| ^ m := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      _ ≤ K * |b| ^ m := mul_le_mul_of_nonneg_right hite_prod (pow_nonneg (abs_nonneg b) m)

private lemma summable_antiSeriesTerm {a b q : ℝ} (ha : a < 0) (hb : b < a) (hq0 : 0 < q)
    (hq1 : q < 1) (s : ℂ) : Summable (antiSeriesTerm a b q s) := by
  have hb_ne : b ≠ 0 := (hb.trans ha).ne; let R : ℝ := ‖s‖ + 1
  obtain ⟨K, w, _, _, hfac_le, hprod_le⟩ :=
    exists_antiSeries_weight (R := R) ha hb hq0 hq1 (by positivity)
  refine .of_norm_bounded ((summable_geometric_of_lt_one hq0.le hq1).mul_left (q / |b| * K))
    fun m ↦ ?_
  have hprod : ‖∏ j ∈ Finset.range m, ((q : ℂ) ^ (j + 1) * s - (a : ℂ))‖ ≤ K * |b| ^ m := by
    rw [norm_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
      (fun j _ ↦ hfac_le j s (by simp [R]))).trans (hprod_le m)
  dsimp only [antiSeriesTerm]
  rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq0]
  calc (q ^ (m + 1) / |b| ^ (m + 1)) * ‖∏ j ∈ Finset.range m, _‖
      ≤ (q ^ (m + 1) / |b| ^ (m + 1)) * (K * |b| ^ m) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = q / |b| * K * q ^ m := by rw [pow_succ, pow_succ]; field_simp [abs_pos.mpr hb_ne]

private lemma sum_geom_succ_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, q ^ (i + 1) ≤ q / (1 - q) := by
  have hgeom := (summable_geometric_of_lt_one hq0.le hq1).sum_le_tsum (Finset.range m)
    (fun i _ ↦ pow_nonneg hq0.le i)
  rw [tsum_geometric_of_lt_one hq0.le hq1] at hgeom
  calc ∑ i ∈ Finset.range m, q ^ (i + 1) = q * ∑ i ∈ Finset.range m, q ^ i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ ≤ q * (1 - q)⁻¹ := mul_le_mul_of_nonneg_left hgeom hq0.le
    _ = q / (1 - q) := div_eq_mul_inv _ _

private lemma differentiable_antiSeriesQ {a b q : ℝ} (ha : a < 0) (hb : b < a) (hq0 : 0 < q)
    (hq1 : q < 1) : Differentiable ℂ (antiSeriesQ a b q) := by
  have hb_ne : b ≠ 0 := (hb.trans ha).ne; intro s₀; let R : ℝ := ‖s₀‖ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨K, w, _, hw_ge, hfac_le, hprod_le⟩ :=
    exists_antiSeries_weight (R := R) ha hb hq0 hq1 hR_pos.le
  let g' : ℕ → ℂ → ℂ := fun m s ↦ ((q : ℂ) ^ (m + 1) / (b : ℂ) ^ (m + 1)) *
    ∑ i ∈ Finset.range m, (q : ℂ) ^ (i + 1) *
      ∏ j ∈ (Finset.range m).erase i, ((q : ℂ) ^ (j + 1) * s - (a : ℂ))
  have hderiv : ∀ m : ℕ, ∀ s ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt (fun z : ℂ ↦ antiSeriesTerm a b q z m) (g' m s) s := fun m s _ ↦ by
    have hprod := HasDerivAt.fun_finsetProd (u := Finset.range m)
      (f := fun j (z : ℂ) ↦ (q : ℂ) ^ (j + 1) * z - (a : ℂ))
      (f' := fun j ↦ (q : ℂ) ^ (j + 1)) (x := s) fun j _ ↦ by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul ((q : ℂ) ^ (j + 1))).sub_const _
    exact (hprod.congr_deriv (Finset.sum_congr rfl fun i _ ↦ by
      rw [smul_eq_mul, mul_comm])).const_mul _
  let u : ℕ → ℝ := fun m ↦ (q / (1 - q)) * (K / |b| ^ 2) * q ^ (m + 1)
  have hu : Summable u :=
    ((summable_geometric_of_lt_one hq0.le hq1).comp_injective (add_left_injective 1)).mul_left _
  have hbound : ∀ m : ℕ, ∀ s ∈ Metric.ball (0 : ℂ) R, ‖g' m s‖ ≤ u m := fun m s hs ↦ by
    have herase : ∀ i ∈ Finset.range m,
        ‖∏ j ∈ (Finset.range m).erase i, ((q : ℂ) ^ (j + 1) * s - (a : ℂ))‖ ≤
          K * |b| ^ m / |b| := fun i hi ↦ by
      rw [norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        (fun j _ ↦ hfac_le j s hs)).trans ((le_div_iff₀ (abs_pos.mpr hb_ne)).mpr ?_)
      calc (∏ j ∈ (Finset.range m).erase i, w j) * |b|
          ≤ (∏ j ∈ (Finset.range m).erase i, w j) * w i := mul_le_mul_of_nonneg_left
            (hw_ge i) (Finset.prod_nonneg fun j _ ↦ (abs_nonneg b).trans (hw_ge j))
        _ ≤ K * |b| ^ m := (Finset.prod_erase_mul (Finset.range m) w hi).trans_le (hprod_le m)
    have hsum1 : ∑ i ∈ Finset.range m,
          ‖(q : ℂ) ^ (i + 1) * ∏ j ∈ (Finset.range m).erase i, ((q : ℂ) ^ (j + 1) * s - (a : ℂ))‖ ≤
        (∑ i ∈ Finset.range m, q ^ (i + 1)) * (K * |b| ^ m / |b|) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
      exact mul_le_mul_of_nonneg_left (herase i hi) (pow_nonneg hq0.le _)
    have hnorm_sum := (norm_sum_le _ _).trans
      (hsum1.trans (mul_le_mul_of_nonneg_right (sum_geom_succ_le hq0 hq1 m) (by positivity)))
    dsimp only [g']
    rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hq0]
    exact (mul_le_mul_of_nonneg_left hnorm_sum (by positivity)).trans_eq
      (by dsimp only [u]; rw [pow_succ, pow_two]; field_simp [abs_pos.mpr hb_ne]; ring)
  exact (hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected hderiv hbound (Metric.mem_ball_self hR_pos)
    (summable_antiSeriesTerm ha hb hq0 hq1 0) (by simp [R])).differentiableAt

private lemma hasDerivAt_inv_finset_prod_sub {ι : Type*} (t : Finset ι) (α : ι → ℂ) (s : ℂ)
    (hne : ∀ j ∈ t, s - α j ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ (∏ j ∈ t, (z - α j))⁻¹)
      (-(∏ j ∈ t, (s - α j))⁻¹ * ∑ i ∈ t, (s - α i)⁻¹) s := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, inv_one, Finset.sum_empty, mul_zero] using
      hasDerivAt_const s (1 : ℂ)
  | insert a t ha ih =>
    have ha_ne : s - α a ≠ 0 := hne a (Finset.mem_insert_self a t)
    have hinv_a : HasDerivAt (fun z : ℂ ↦ (z - α a)⁻¹) (-((s - α a)⁻¹ * (s - α a)⁻¹)) s := by
      refine (((hasDerivAt_id' s).sub_const (α a)).inv ha_ne).congr_deriv ?_; field_simp [ha_ne]
    rw [show (fun z : ℂ ↦ (∏ j ∈ insert a t, (z - α j))⁻¹) =
        fun z : ℂ ↦ (z - α a)⁻¹ * (∏ j ∈ t, (z - α j))⁻¹ by
      ext z; rw [Finset.prod_insert ha, mul_inv]]
    refine (hinv_a.mul (ih fun j hj ↦ hne j (Finset.mem_insert_of_mem hj))).congr_deriv ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha, mul_inv]; ring

private lemma isOpen_continuationDomain (a r₀ : ℝ) :
    IsOpen ({z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 0)} ∪ (Metric.ball (a : ℂ) r₀ \ {(a : ℂ)})) := by
  have hU1 : IsOpen {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 0)} := by
    rw [← isClosed_compl_iff, show ({z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 0)})ᶜ =
        (Complex.im ⁻¹' {0}) ∩ (Complex.re ⁻¹' Set.Iic 0) by ext z; simp]
    exact (isClosed_singleton.preimage Complex.continuous_im).inter
      (isClosed_Iic.preimage Complex.continuous_re)
  exact hU1.union (Metric.isOpen_ball.sdiff isClosed_singleton)

private lemma isPreconnected_continuationDomain {a r₀ : ℝ} (hr₀ : 0 < r₀) :
    IsPreconnected
      ({z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 0)} ∪ (Metric.ball (a : ℂ) r₀ \ {(a : ℂ)})) := by
  let U₁ : Set ℂ := {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 0)}
  let U₂ : Set ℂ := Metric.ball (a : ℂ) r₀ \ {(a : ℂ)}; let U : Set ℂ := U₁ ∪ U₂
  let seg : ∀ x y : ℂ, Path x y := fun x y ↦
    ⟨⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y, by fun_prop⟩, by simp, by simp⟩
  have hU1_join : ∀ z ∈ U₁, JoinedIn U 1 z := fun z hz ↦ ⟨seg 1 z, fun t ↦ Or.inl <| by
    dsimp only [U₁, seg, Path.coe_mk_mk, ContinuousMap.coe_mk]; rintro ⟨him, hre⟩
    simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_im,
      zero_mul, zero_add, add_zero, Complex.ofReal_re, Complex.add_re, Complex.mul_re,
      mul_one, sub_zero] at him hre
    by_cases hzim : z.im = 0
    · have hzre : 0 < z.re := by by_contra hle; exact hz ⟨hzim, not_lt.mp hle⟩
      rcases eq_or_lt_of_le t.2.1 with ht_zero | ht_pos
      · simp [← ht_zero] at hre; linarith
      · linarith [add_pos_of_nonneg_of_pos (sub_nonneg.mpr t.2.2) (mul_pos ht_pos hzre)]
    · simp [(mul_eq_zero.mp him).resolve_right hzim] at hre; linarith⟩
  let wPlus : ℂ := (a : ℂ) + (r₀ / 2 : ℝ) * Complex.I
  have hw_im : wPlus.im = r₀ / 2 := by simp [wPlus]
  have hw_U1 : wPlus ∈ U₁ := fun ⟨him, _⟩ ↦ by linarith [hw_im, hr₀]
  have hw_sub : wPlus - (a : ℂ) = ((r₀ / 2 : ℝ) : ℂ) * Complex.I := by simp [wPlus]
  have hw_ball : wPlus ∈ Metric.ball (a : ℂ) r₀ := by
    rw [Metric.mem_ball, dist_eq_norm, hw_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (half_pos hr₀), Complex.norm_I, mul_one]; linarith
  have hU_path : IsPathConnected U := ⟨1, Or.inl (by simp [U₁]), fun z hz ↦ by
    rcases hz with hz1 | hz2
    · exact hU1_join z hz1
    · by_cases hz1 : z ∈ U₁
      · exact hU1_join z hz1
      · have hzim : z.im = 0 := by by_contra hne; exact hz1 (fun ⟨him, _⟩ ↦ hne him)
        refine (hU1_join wPlus hw_U1).trans ⟨seg wPlus z, fun t ↦ Or.inr ?_⟩
        dsimp only [U₂, seg, Path.coe_mk_mk, ContinuousMap.coe_mk]
        refine ⟨(convex_ball (a : ℂ) r₀) hw_ball hz2.1 (sub_nonneg.mpr t.2.2) t.2.1
          (sub_add_cancel 1 (t : ℝ)), fun heq ↦ ?_⟩
        rcases eq_or_lt_of_le t.2.2 with ht_one | ht_lt
        · exact hz2.2 (by simpa [ht_one] using heq)
        · have him := congrArg Complex.im heq
          simp only [Complex.real_smul, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, zero_mul, add_zero, hw_im, hzim, mul_zero] at him
          linarith [mul_pos (sub_pos.mpr ht_lt) (half_pos hr₀)]⟩
  exact hU_path.isConnected.isPreconnected

private lemma pole_ball_succ_ge {a q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {s : ℂ}
    (hs : s ∈ Metric.ball (a : ℂ) (|a| * (1 - q) / 2)) (j : ℕ) :
    |a| * (1 - q) / 2 ≤ ‖s - (a : ℂ) * (q : ℂ) ^ (j + 1)‖ := by
  let r₀ : ℝ := |a| * (1 - q) / 2
  have hsa : ‖s - (a : ℂ)‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
  have hpol : a - a * q ^ (j + 1) = a * (1 - q ^ (j + 1)) := by ring
  have hpoles : 2 * r₀ ≤ ‖(a : ℂ) - (a : ℂ) * (q : ℂ) ^ (j + 1)‖ := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, hpol, abs_mul,
      abs_of_pos (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j)))]
    have hqle : q ^ (j + 1) ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_left 1 j)
    calc 2 * r₀ = |a| * (1 - q) := by dsimp only [r₀]; ring
      _ ≤ |a| * (1 - q ^ (j + 1)) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg a)
  have htri : ‖(a : ℂ) - (a : ℂ) * (q : ℂ) ^ (j + 1)‖ ≤
      ‖s - (a : ℂ) * (q : ℂ) ^ (j + 1)‖ + ‖s - (a : ℂ)‖ := by
    calc ‖(a : ℂ) - (a : ℂ) * (q : ℂ) ^ (j + 1)‖
        = ‖(s - (a : ℂ) * (q : ℂ) ^ (j + 1)) - (s - (a : ℂ))‖ := by ring_nf
      _ ≤ ‖s - (a : ℂ) * (q : ℂ) ^ (j + 1)‖ + ‖s - (a : ℂ)‖ := norm_sub_le _ _
  dsimp only [r₀] at hsa hpoles; linarith

private lemma exists_uniform_pole_lower_bound {a q : ℝ} (ha : a < 0) (hq0 : 0 < q) (hq1 : q < 1)
    {z₀ : ℂ} (hz₀ : z₀ ∈ {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 0)} ∪
      (Metric.ball (a : ℂ) (|a| * (1 - q) / 2) \ {(a : ℂ)})) :
    ∃ δ > 0, ∃ c₀ > 0, ∀ s ∈ Metric.ball z₀ δ, ∀ j : ℕ,
      c₀ ≤ ‖s - (a : ℂ) * (q : ℂ) ^ j‖ := by
  let r₀ : ℝ := |a| * (1 - q) / 2
  have hr₀ : 0 < r₀ := div_pos (mul_pos (abs_pos.mpr ha.ne) (sub_pos.mpr hq1)) zero_lt_two
  rcases hz₀ with hz1 | hz2
  · by_cases him : z₀.im = 0
    · have hre : 0 < z₀.re := by by_contra hle; exact hz1 ⟨him, not_lt.mp hle⟩
      refine ⟨z₀.re / 2, half_pos hre, z₀.re / 2, half_pos hre, fun s hs j ↦ ?_⟩
      have hre_le : |s.re - z₀.re| ≤ ‖s - z₀‖ := by
        simpa only [Complex.sub_re, Real.norm_eq_abs] using Complex.abs_re_le_norm (s - z₀)
      have hs_dist := hre_le.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
      refine (show z₀.re / 2 ≤ (s - (a : ℂ) * (q : ℂ) ^ j).re by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
        linarith [(abs_lt.mp hs_dist).1, mul_nonpos_of_nonpos_of_nonneg ha.le
          (pow_nonneg hq0.le j)]).trans (Complex.re_le_norm _)
    · have him_pos : 0 < |z₀.im| := abs_pos.mpr him
      refine ⟨|z₀.im| / 2, half_pos him_pos, |z₀.im| / 2, half_pos him_pos, fun s hs j ↦ ?_⟩
      have him_le : |s.im - z₀.im| ≤ ‖s - z₀‖ := by
        simpa only [Complex.sub_im, Real.norm_eq_abs] using Complex.abs_im_le_norm (s - z₀)
      have hs_dist := him_le.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
      have htri : |z₀.im| ≤ |s.im| + |s.im - z₀.im| :=
        (congrArg abs (show z₀.im = s.im - (s.im - z₀.im) by ring)).trans_le (abs_sub _ _)
      have him_eq : |(s - (a : ℂ) * (q : ℂ) ^ j).im| = |s.im| := by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_im, Complex.ofReal_im, sub_zero]
      exact (by linarith : |z₀.im| / 2 ≤ |s.im|).trans (him_eq ▸ Complex.abs_im_le_norm _)
  · have hza_pos : 0 < ‖z₀ - (a : ℂ)‖ := norm_sub_pos_iff.mpr hz2.2
    have hza_lt : ‖z₀ - (a : ℂ)‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz2.1
    let δ : ℝ := min (‖z₀ - (a : ℂ)‖ / 2) (r₀ - ‖z₀ - (a : ℂ)‖)
    refine ⟨δ, lt_min (half_pos hza_pos) (sub_pos.mpr hza_lt),
      min (‖z₀ - (a : ℂ)‖ / 2) r₀, lt_min (half_pos hza_pos) hr₀, fun s hs j ↦ ?_⟩
    have hsz₀ : ‖s - z₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
    have hsa_ball : s ∈ Metric.ball (a : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖s - (a : ℂ)‖ ≤ ‖s - z₀‖ + ‖z₀ - (a : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub s z₀ a
        _ < δ + ‖z₀ - (a : ℂ)‖ := by gcongr
        _ ≤ (r₀ - ‖z₀ - (a : ℂ)‖) + ‖z₀ - (a : ℂ)‖ := by gcongr; exact min_le_right _ _
        _ = r₀ := sub_add_cancel _ _
    cases j with
    | zero =>
      rw [pow_zero, mul_one]
      have htri : ‖z₀ - (a : ℂ)‖ ≤ ‖s - (a : ℂ)‖ + ‖s - z₀‖ :=
        (congrArg norm (show z₀ - (a : ℂ) = (s - (a : ℂ)) - (s - z₀) by ring)).trans_le
          (norm_sub_le _ _)
      exact (min_le_left _ _).trans (by linarith [hsz₀.trans_le (min_le_left _ _)])
    | succ k => exact (min_le_right _ _).trans (pole_ball_succ_ge hq0 hq1 hsa_ball k)

private lemma differentiableOn_laplaceSeries {a b q : ℝ} (ha : a < 0) (hq0 : 0 < q) (hq1 : q < 1) :
    DifferentiableOn ℂ (laplaceSeries a b q)
      ({z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 0)} ∪
        (Metric.ball (a : ℂ) (|a| * (1 - q) / 2) \ {(a : ℂ)})) := by
  intro z₀ hz₀
  obtain ⟨δ, hδ, c₀, hc₀, hbound_pole⟩ := exists_uniform_pole_lower_bound ha hq0 hq1 hz₀
  let C_n : ℕ → ℂ := fun n ↦ (b : ℂ) ^ n * (q : ℂ) ^ (n * (n - 1) / 2)
  let g' : ℕ → ℂ → ℂ := fun n s ↦
    -laplaceTerm a b q s n * ∑ i ∈ Finset.range (n + 1), (s - (a : ℂ) * (q : ℂ) ^ i)⁻¹
  have hg_deriv : ∀ n : ℕ, ∀ s ∈ Metric.ball z₀ δ,
      HasDerivAt (fun z : ℂ ↦ laplaceTerm a b q z n) (g' n s) s := fun n s hs ↦ by
    have hd := (hasDerivAt_inv_finset_prod_sub (Finset.range (n + 1))
      (fun j ↦ (a : ℂ) * (q : ℂ) ^ j) s fun j _ ↦
        norm_pos_iff.mp (hc₀.trans_le (hbound_pole s hs j))).const_mul (C_n n)
    rw [show (fun z : ℂ ↦ laplaceTerm a b q z n) =
        fun z : ℂ ↦ C_n n * (∏ j ∈ Finset.range (n + 1), (z - (a : ℂ) * (q : ℂ) ^ j))⁻¹ by
      ext z; simp [laplaceTerm, C_n, div_eq_mul_inv]]
    refine hd.congr_deriv ?_; dsimp only [g', laplaceTerm, C_n]; rw [div_eq_mul_inv]; ring
  let u : ℕ → ℝ := fun n ↦ c₀⁻¹ ^ 2 * (((n : ℝ) + 1) * (|b| / c₀) ^ n * q ^ (n * (n - 1) / 2))
  have hbound : ∀ n : ℕ, ∀ s ∈ Metric.ball z₀ δ, ‖g' n s‖ ≤ u n := fun n s hs ↦ by
    have hs_pole := hbound_pole s hs
    have hsum_inv : ‖∑ i ∈ Finset.range (n + 1), (s - (a : ℂ) * (q : ℂ) ^ i)⁻¹‖ ≤
        ((n : ℝ) + 1) * c₀⁻¹ := (norm_sum_le _ _).trans <| by
      calc ∑ i ∈ Finset.range (n + 1), ‖(s - (a : ℂ) * (q : ℂ) ^ i)⁻¹‖
          ≤ ∑ _i ∈ Finset.range (n + 1), c₀⁻¹ := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_inv]; exact inv_anti₀ hc₀ (hs_pole i)
        _ = ((n : ℝ) + 1) * c₀⁻¹ := by simp
    dsimp only [g']; rw [norm_mul, norm_neg]
    calc ‖laplaceTerm a b q s n‖ * ‖∑ i ∈ Finset.range (n + 1), (s - (a : ℂ) * (q : ℂ) ^ i)⁻¹‖
        ≤ (|b| ^ n * q ^ (n * (n - 1) / 2) / c₀ ^ (n + 1)) * (((n : ℝ) + 1) * c₀⁻¹) :=
          mul_le_mul (norm_laplaceTerm_le_of_lb hc₀ hq0 hs_pole n) hsum_inv (norm_nonneg _)
            (by positivity)
      _ = u n := by dsimp only [u]; rw [pow_succ', div_pow]; field_simp [hc₀.ne']
  have hz₀_ball : z₀ ∈ Metric.ball z₀ δ := Metric.mem_ball_self hδ
  exact (hasDerivAt_tsum_of_isPreconnected
    ((summable_linear_pow_mul_tri (div_nonneg (abs_nonneg b) hc₀.le) hq0 hq1).mul_left _)
    Metric.isOpen_ball (convex_ball z₀ δ).isPreconnected hg_deriv hbound hz₀_ball
    (summable_laplaceSeries_of_pole_lb hc₀ hq0 hq1 (hbound_pole z₀ hz₀_ball))
    hz₀_ball).differentiableAt.differentiableWithinAt

private lemma tendsto_ofReal_one_div_add_one :
    Tendsto (fun k : ℕ ↦ Complex.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) :=
  ((Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat).congr
    fun _ ↦ by simp

private lemma one_div_mul_laplaceSeries_eq (a b q : ℝ) (k : ℕ) :
    Complex.ofReal (1 / ((k : ℝ) + 1)) *
        laplaceSeries a b q ((a : ℂ) + Complex.ofReal (1 / ((k : ℝ) + 1))) =
      ∑' n : ℕ, shiftedLaplaceTerm a b q ((a : ℂ) + Complex.ofReal (1 / ((k : ℝ) + 1))) n := by
  let s : ℂ := (a : ℂ) + Complex.ofReal (1 / ((k : ℝ) + 1))
  have hne : s ≠ (a : ℂ) := fun heq ↦
    (Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne')
      (by simpa [s] using heq)
  have hsub : Complex.ofReal (1 / ((k : ℝ) + 1)) = s - (a : ℂ) := by dsimp only [s]; ring
  change Complex.ofReal (1 / ((k : ℝ) + 1)) * laplaceSeries a b q s =
    ∑' n : ℕ, shiftedLaplaceTerm a b q s n
  rw [hsub]
  exact sub_mul_laplaceSeries_eq_tsum_shifted hne

private lemma tendsto_sub_mul_laplaceCont {a b q : ℝ} (ha : a < 0) (hb : b < a) (hq0 : 0 < q)
    (hq1 : q < 1) :
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧
      Tendsto (fun k : ℕ ↦ Complex.ofReal (1 / ((k : ℝ) + 1)) *
        laplaceCont a b q ((a : ℂ) + Complex.ofReal (1 / ((k : ℝ) + 1)))) atTop (𝓝 (L₀ : ℂ)) := by
  let r₀ : ℝ := |a| * (1 - q) / 2
  have hr₀ : 0 < r₀ := div_pos (mul_pos (abs_pos.mpr ha.ne) (sub_pos.mpr hq1)) zero_lt_two
  let L₀ : ℝ := ∑' n : ℕ,
    (b / a) ^ n * q ^ (n * (n - 1) / 2) / ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))
  have hba_pos : 0 < b / a := div_pos_of_neg_of_neg (hb.trans ha) ha
  have hL₀_ge1 : 1 ≤ L₀ := by
    have hle := (summable_limitFun_series hq0 hq1 (b / a)).sum_le_tsum (Finset.range 1) fun n _ ↦
      div_nonneg (mul_nonneg (pow_nonneg hba_pos.le n) (pow_nonneg hq0.le _))
        (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))
    simpa [L₀] using hle
  refine ⟨L₀, hL₀_ge1, ?_⟩
  let s_seq : ℕ → ℂ := fun k ↦ (a : ℂ) + Complex.ofReal (1 / ((k : ℝ) + 1))
  have hs_tend : Tendsto s_seq atTop (𝓝 (a : ℂ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_ofReal_one_div_add_one
  have hcont_sum := continuousOn_shiftedLaplaceSeries (a := a) (b := b) hr₀ hq0 hq1
    fun s hs j ↦ pole_ball_succ_ge hq0 hq1 hs j
  have htend_S : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, shiftedLaplaceTerm a b q (s_seq k) n) atTop
      (𝓝 (∑' n : ℕ, shiftedLaplaceTerm a b q (a : ℂ) n)) :=
    (hcont_sum.continuousAt (Metric.ball_mem_nhds (a : ℂ) hr₀)).tendsto.comp hs_tend
  have hQ0 : Tendsto (fun k : ℕ ↦ antiSeriesQ a b q (s_seq k)) atTop
      (𝓝 (antiSeriesQ a b q (a : ℂ))) :=
    ((differentiable_antiSeriesQ ha hb hq0 hq1).continuous.continuousAt.tendsto.comp hs_tend).congr
      fun _ ↦ rfl
  have htend_Q : Tendsto (fun k : ℕ ↦ Complex.ofReal (1 / ((k : ℝ) + 1)) *
      antiSeriesQ a b q (s_seq k)) atTop (𝓝 0) := by
    simpa only [zero_mul] using tendsto_ofReal_one_div_add_one.mul hQ0
  have h1 : Tendsto (fun k : ℕ ↦ Complex.ofReal (1 / ((k : ℝ) + 1)) * laplaceSeries a b q (s_seq k))
      atTop (𝓝 (L₀ : ℂ)) :=
    ((tsum_shiftedLaplaceTerm_ofReal (b := b) ha.ne hq0 hq1) ▸ htend_S).congr
      fun k ↦ (one_div_mul_laplaceSeries_eq a b q k).symm
  simpa only [add_zero] using (h1.add htend_Q).congr fun k ↦ by dsimp only [laplaceCont]; ring

private lemma exists_pos_re_laplaceCont_ne_zero {a b q : ℝ} (ha : a < 0) (hb : b < a)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∃ s₀ : ℂ, 0 < s₀.re ∧ laplaceCont a b q s₀ ≠ 0 := by
  by_contra hzero; push Not at hzero
  let r₀ : ℝ := |a| * (1 - q) / 2
  have hr₀ : 0 < r₀ := div_pos (mul_pos (abs_pos.mpr ha.ne) (sub_pos.mpr hq1)) zero_lt_two
  let U : Set ℂ := {z : ℂ | ¬ (z.im = 0 ∧ z.re ≤ 0)} ∪ (Metric.ball (a : ℂ) r₀ \ {(a : ℂ)})
  have hP_ana : AnalyticOnNhd ℂ (laplaceCont a b q) U :=
    ((differentiableOn_laplaceSeries ha hq0 hq1).add
      (differentiable_antiSeriesQ ha hb hq0 hq1).differentiableOn).analyticOnNhd
      (isOpen_continuationDomain a r₀)
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 : ℂ), laplaceCont a b q z = 0 :=
    (((Complex.continuous_re.continuousAt.eventually
      (lt_mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re))).mono fun z hz ↦ hzero z hz).filter_mono
      nhdsWithin_le_nhds).frequently
  have hP_zero : EqOn (laplaceCont a b q) 0 U :=
    hP_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (isPreconnected_continuationDomain hr₀) (Or.inl (by simp)) hfreq
  obtain ⟨L₀, hL₀, htend⟩ := tendsto_sub_mul_laplaceCont ha hb hq0 hq1
  have hs_tend : Tendsto (fun k : ℕ ↦ (a : ℂ) + Complex.ofReal (1 / ((k : ℝ) + 1))) atTop
      (𝓝 (a : ℂ)) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_ofReal_one_div_add_one
  have hev_zero : ∀ᶠ k : ℕ in atTop, Complex.ofReal (1 / ((k : ℝ) + 1)) *
      laplaceCont a b q ((a : ℂ) + Complex.ofReal (1 / ((k : ℝ) + 1))) = 0 := by
    filter_upwards [hs_tend.eventually (Metric.ball_mem_nhds (a : ℂ) hr₀)] with k hk
    have hne : (a : ℂ) + Complex.ofReal (1 / ((k : ℝ) + 1)) ≠ (a : ℂ) := fun heq ↦
      (Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1)).ne')
        (by simpa using heq)
    rw [hP_zero (Or.inr ⟨hk, hne⟩), Pi.zero_apply, mul_zero]
  linarith [Complex.ofReal_eq_zero.mp (tendsto_nhds_unique htend
    (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm)))]

private lemma laplaceCont_mul_q {a b q : ℝ} (ha : a < 0) (hb : b < a) (hq0 : 0 < q) (hq1 : q < 1)
    {s : ℂ} (hs : 0 < s.re) :
    laplaceCont a b q ((q : ℂ) * s) =
      ((b : ℂ) / ((q : ℂ) * ((q : ℂ) * s - (a : ℂ)))) * laplaceCont a b q s := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hb.trans ha).ne
  have hqs_re : 0 < ((q : ℂ) * s).re := by rw [Complex.re_ofReal_mul]; exact mul_pos hq0 hs
  have hqs_a_ne : (q : ℂ) * s - (a : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at hre; linarith
  have hden_s : ∀ j : ℕ, s.re ≤ ‖s - (a : ℂ) * (q : ℂ) ^ j‖ := fun j ↦
    (show s.re ≤ (s - (a : ℂ) * (q : ℂ) ^ j).re by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
      nlinarith [pow_nonneg hq0.le j]).trans (Complex.re_le_norm _)
  have hden_qs : ∀ j : ℕ, ((q : ℂ) * s).re ≤ ‖(q : ℂ) * s - (a : ℂ) * (q : ℂ) ^ j‖ :=
    fun j ↦ (show ((q : ℂ) * s).re ≤ ((q : ℂ) * s - (a : ℂ) * (q : ℂ) ^ j).re by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re]
      nlinarith [pow_nonneg hq0.le j]).trans (Complex.re_le_norm _)
  have hS_eq : laplaceSeries a b q ((q : ℂ) * s) = 1 / ((q : ℂ) * s - (a : ℂ)) +
      ((b : ℂ) / ((q : ℂ) * ((q : ℂ) * s - (a : ℂ)))) * laplaceSeries a b q s := by
    rw [laplaceSeries,
      (summable_laplaceSeries_of_pole_lb (b := b) hqs_re hq0 hq1 hden_qs).tsum_eq_zero_add]
    have h0 : laplaceTerm a b q ((q : ℂ) * s) 0 = 1 / ((q : ℂ) * s - (a : ℂ)) := by
      simp [laplaceTerm]
    have hshift : (fun k : ℕ ↦ laplaceTerm a b q ((q : ℂ) * s) (k + 1)) =
        fun k : ℕ ↦ ((b : ℂ) / ((q : ℂ) * ((q : ℂ) * s - (a : ℂ)))) * laplaceTerm a b q s k := by
      ext k; dsimp only [laplaceTerm]; rw [Finset.prod_range_succ', pow_zero, mul_one]
      have hprod_eq : ∏ j ∈ Finset.range (k + 1), ((q : ℂ) * s - (a : ℂ) * (q : ℂ) ^ (j + 1)) =
          (q : ℂ) ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), (s - (a : ℂ) * (q : ℂ) ^ j) := by
        calc ∏ j ∈ Finset.range (k + 1), ((q : ℂ) * s - (a : ℂ) * (q : ℂ) ^ (j + 1))
            = ∏ j ∈ Finset.range (k + 1), (q : ℂ) * (s - (a : ℂ) * (q : ℂ) ^ j) :=
              Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ]; ring
          _ = (q : ℂ) ^ (k + 1) * ∏ j ∈ Finset.range (k + 1), (s - (a : ℂ) * (q : ℂ) ^ j) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
      simp only [Nat.add_sub_cancel]; rw [hprod_eq, ← tri_add_pred k, pow_add, pow_succ, pow_succ]
      have hprod_ne : (∏ j ∈ Finset.range (k + 1), (s - (a : ℂ) * (q : ℂ) ^ j)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ norm_pos_iff.mp (hs.trans_le (hden_s j))
      field_simp [hq_ne, hqs_a_ne, hprod_ne]; ring
    rw [h0, hshift, laplaceSeries, ← tsum_mul_left]
  have hQ_eq : ((b : ℂ) / ((q : ℂ) * ((q : ℂ) * s - (a : ℂ)))) * antiSeriesQ a b q s =
      1 / ((q : ℂ) * s - (a : ℂ)) + antiSeriesQ a b q ((q : ℂ) * s) := by
    rw [antiSeriesQ, (summable_antiSeriesTerm ha hb hq0 hq1 s).tsum_eq_zero_add, mul_add]
    have h0 : ((b : ℂ) / ((q : ℂ) * ((q : ℂ) * s - (a : ℂ)))) * antiSeriesTerm a b q s 0 =
        1 / ((q : ℂ) * s - (a : ℂ)) := by
      simp only [antiSeriesTerm, zero_add, pow_one, Finset.range_zero, Finset.prod_empty, mul_one]
      field_simp [hq_ne, hb_ne, hqs_a_ne]
    have hshift : (fun k : ℕ ↦ ((b : ℂ) / ((q : ℂ) * ((q : ℂ) * s - (a : ℂ)))) *
          antiSeriesTerm a b q s (k + 1)) = fun k : ℕ ↦ antiSeriesTerm a b q ((q : ℂ) * s) k := by
      ext k; dsimp only [antiSeriesTerm]; rw [Finset.prod_range_succ', zero_add, pow_one]
      have hprod_eq : ∏ j ∈ Finset.range k, ((q : ℂ) ^ (j + 1 + 1) * s - (a : ℂ)) =
          ∏ j ∈ Finset.range k, ((q : ℂ) ^ (j + 1) * ((q : ℂ) * s) - (a : ℂ)) :=
        Finset.prod_congr rfl fun j _ ↦ by rw [pow_succ]; ring
      rw [hprod_eq, pow_succ, pow_succ]; field_simp [hq_ne, hb_ne, hqs_a_ne]; ring
    rw [h0, ← tsum_mul_left, hshift, antiSeriesQ]
  dsimp only [laplaceCont]; linear_combination hS_eq - hQ_eq

/-- **Region 2 instability (`a < 0, b < a`)**: for every $q \in (0, 1)$, the scalar pantograph
equation is unstable whenever $a < 0$ and $b < a$. -/
theorem pantograph_unstable_of_lt_neg {a b q : ℝ} (ha : a < 0) (hb : b < a) (hq0 : 0 < q)
    (hq1 : q < 1) : IsUnstable a b q := by
  intro hstab
  have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1.le⟩
  obtain ⟨M, hM_bdd⟩ := (isLyapunovStable_iff_bddAbove hq0.le hq1.le).mp hstab
  have hM : ∀ t ≥ 0, |pantographSeries a b q t| ≤ M := fun t ht ↦ hM_bdd ⟨t, ht, rfl⟩
  obtain ⟨s₀, hs₀_re, hP_ne⟩ := exists_pos_re_laplaceCont_ne_zero ha hb hq0 hq1
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne
  have hfac_ne : ∀ j : ℕ, 1 - (q : ℂ) ^ (j + 1) * s₀ / (a : ℂ) ≠ 0 := fun j h0 ↦ by
    have hre := congrArg Complex.re h0
    have hq_re : ((q : ℂ) ^ (j + 1) * s₀ / (a : ℂ)).re = q ^ (j + 1) * s₀.re / a := by
      rw [← Complex.ofReal_pow, Complex.div_ofReal_re, Complex.re_ofReal_mul]
    rw [Complex.sub_re, Complex.one_re, hq_re, Complex.zero_re] at hre
    linarith [div_neg_of_pos_of_neg (mul_pos (pow_pos hq0 (j + 1)) hs₀_re) ha]
  have hP_pow : ∀ k : ℕ, laplaceCont a b q ((q : ℂ) ^ k * s₀) =
      ((b : ℂ) / (-(a : ℂ) * (q : ℂ))) ^ k * laplaceCont a b q s₀ /
        ∏ j ∈ Finset.range k, (1 - (q : ℂ) ^ (j + 1) * s₀ / (a : ℂ)) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hqk_re : 0 < ((q : ℂ) ^ k * s₀).re := by
        rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]; exact mul_pos (pow_pos hq0 k) hs₀_re
      rw [show (q : ℂ) ^ (k + 1) * s₀ = (q : ℂ) * ((q : ℂ) ^ k * s₀) by rw [pow_succ']; ring,
        laplaceCont_mul_q ha hb hq0 hq1 hqk_re, ih, Finset.prod_range_succ, pow_succ]
      rw [show (q : ℂ) * ((q : ℂ) ^ k * s₀) - (a : ℂ) =
          -(a : ℂ) * (1 - (q : ℂ) ^ (k + 1) * s₀ / (a : ℂ)) by
        rw [pow_succ']; field_simp [ha_ne]; ring]
      field_simp [hq_ne, ha_ne, hfac_ne k]
  let C_prod : ℝ := Real.exp (‖s₀ / (a : ℂ)‖ * (q / (1 - q)))
  have hprod_le : ∀ k : ℕ,
      ‖∏ j ∈ Finset.range k, (1 - (q : ℂ) ^ (j + 1) * s₀ / (a : ℂ))‖ ≤ C_prod := fun k ↦ by
    rw [norm_prod]
    have hfac_le : ∀ j : ℕ, ‖1 - (q : ℂ) ^ (j + 1) * s₀ / (a : ℂ)‖ ≤
        Real.exp (q ^ (j + 1) * ‖s₀ / (a : ℂ)‖) := fun j ↦ by
      have hsub : ‖1 - (q : ℂ) ^ (j + 1) * s₀ / (a : ℂ)‖ ≤
          ‖(1 : ℂ)‖ + ‖(q : ℂ) ^ (j + 1) * (s₀ / (a : ℂ))‖ := by
        rw [mul_div_assoc]; exact norm_sub_le _ _
      have h1 : ‖1 - (q : ℂ) ^ (j + 1) * s₀ / (a : ℂ)‖ ≤ 1 + q ^ (j + 1) * ‖s₀ / (a : ℂ)‖ := by
        simpa [norm_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hq0] using hsub
      exact h1.trans (by simpa only [add_comm] using
        Real.add_one_le_exp (q ^ (j + 1) * ‖s₀ / (a : ℂ)‖))
    calc ∏ j ∈ Finset.range k, ‖1 - (q : ℂ) ^ (j + 1) * s₀ / (a : ℂ)‖
        ≤ ∏ j ∈ Finset.range k, Real.exp (q ^ (j + 1) * ‖s₀ / (a : ℂ)‖) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hfac_le j)
      _ = Real.exp (‖s₀ / (a : ℂ)‖ * ∑ j ∈ Finset.range k, q ^ (j + 1)) := by
          rw [← Real.exp_sum, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ C_prod := Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (sum_geom_succ_le hq0 hq1 k) (norm_nonneg _))
  have hlower : ∀ k : ℕ, (b / a) ^ k * (‖laplaceCont a b q s₀‖ / C_prod) ≤
      q ^ k * ‖laplaceCont a b q ((q : ℂ) ^ k * s₀)‖ := fun k ↦ by
    rw [hP_pow k, norm_div, norm_mul, norm_pow, norm_div, norm_mul, norm_neg, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_neg (hb.trans ha), abs_of_neg ha, abs_of_pos hq0]
    have hprod_pos : 0 < ‖∏ j ∈ Finset.range k, (1 - (q : ℂ) ^ (j + 1) * s₀ / (a : ℂ))‖ :=
      norm_pos_iff.mpr (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hfac_ne j)
    have hdiv_ge := div_le_div_of_nonneg_left (norm_nonneg (laplaceCont a b q s₀)) hprod_pos
      (hprod_le k)
    have hba_eq : (b / a) ^ k * (‖laplaceCont a b q s₀‖ / C_prod) =
        q ^ k * ((-b / (-a * q)) ^ k * (‖laplaceCont a b q s₀‖ / C_prod)) := by
      rw [← mul_assoc, mul_comm (q ^ k), ← mul_pow]; congr 2; field_simp [ha.ne, hq0.ne']
    have hpos_base : 0 ≤ -b / (-a * q) :=
      div_nonneg (by linarith) (mul_nonneg (neg_nonneg.mpr ha.le) hq0.le)
    rw [hba_eq]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_ge (pow_nonneg hpos_base k))
      (pow_nonneg hq0.le k)).trans_eq ?_
    rw [mul_div_assoc]
  have hP_atTop := tendsto_atTop_mono hlower ((tendsto_pow_atTop_atTop_of_one_lt
    ((one_lt_div_of_neg ha).mpr hb)).atTop_mul_const
    (div_pos (norm_pos_iff.mpr hP_ne) (Real.exp_pos _)))
  have hQ_tend : Tendsto (fun k : ℕ ↦ q ^ k * ‖antiSeriesQ a b q ((q : ℂ) ^ k * s₀)‖)
      atTop (𝓝 0) := by
    have hq_real := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have h1 : Tendsto (fun k : ℕ ↦ ((q ^ k : ℝ) : ℂ)) atTop (𝓝 0) :=
      (Complex.continuous_ofReal.tendsto 0).comp hq_real
    have hqk0 : Tendsto (fun k : ℕ ↦ (q : ℂ) ^ k * s₀) atTop (𝓝 0) := by
      simpa only [Complex.ofReal_pow, zero_mul] using h1.mul_const s₀
    have hQ0 : Tendsto (fun k : ℕ ↦ antiSeriesQ a b q ((q : ℂ) ^ k * s₀)) atTop
        (𝓝 (antiSeriesQ a b q 0)) :=
      ((differentiable_antiSeriesQ ha hb hq0 hq1).continuous.continuousAt.tendsto.comp
        hqk0).congr fun _ ↦ rfl
    simpa only [zero_mul] using hq_real.mul hQ0.norm
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hQ_tend.eventually (Iic_mem_nhds zero_lt_one))
  have hupper : ∀ k ≥ K₀, q ^ k * ‖laplaceCont a b q ((q : ℂ) ^ k * s₀)‖ ≤ M / s₀.re + 1 :=
    fun k hk ↦ by
    have hqk_re : 0 < ((q : ℂ) ^ k * s₀).re := by
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]; exact mul_pos (pow_pos hq0 k) hs₀_re
    have hLS := laplaceTransform_eq_laplaceSeries hq0 hq1 hM
      (by rw [max_eq_left ha.le]; exact hqk_re)
    have hL_le : q ^ k * ‖laplaceTransform a b q ((q : ℂ) ^ k * s₀)‖ ≤ M / s₀.re := by
      have h1 := norm_laplaceTransform_le hq_abs hM hqk_re
      rw [← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.ofReal_pow] at h1
      exact (mul_le_mul_of_nonneg_left h1 (pow_nonneg hq0.le k)).trans_eq
        (by field_simp [pow_ne_zero k hq0.ne', hs₀_re.ne'])
    have hP_le : ‖laplaceCont a b q ((q : ℂ) ^ k * s₀)‖ ≤
        ‖laplaceTransform a b q ((q : ℂ) ^ k * s₀)‖ +
          ‖antiSeriesQ a b q ((q : ℂ) ^ k * s₀)‖ := by
      dsimp only [laplaceCont]; rw [← hLS]; exact norm_add_le _ _
    have hmul_le := mul_le_mul_of_nonneg_left hP_le (pow_nonneg hq0.le k)
    rw [mul_add] at hmul_le
    exact hmul_le.trans (add_le_add hL_le (hK₀ k hk))
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (hP_atTop.eventually (eventually_gt_atTop (M / s₀.re + 1)))
  linarith [hupper (max K₀ K₁) (le_max_left K₀ K₁), hK₁ (max K₀ K₁) (le_max_right K₀ K₁)]

end RegionTwoNeg

/-! ### 4. Region 2 Instability: Case `0 < a, b < -a` -/

section RegionTwoPos

private lemma isUnstable_of_resonant_poly {a b q : ℝ} {m : ℕ} (ha : 0 < a) (hm : 1 ≤ m)
    (hb : b = -a * (q ^ m)⁻¹) (hq0 : 0 < q) (hq1 : q < 1) : IsUnstable a b q := by
  have hprod_ne : pantographProd a b q m ≠ 0 := by
    rw [pantographProd_def]; refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ ?_
    have hqj_gt := pow_lt_pow_right_of_lt_one₀ hq0 hq1 (Finset.mem_range.mp hj)
    rw [hb]; intro h0
    rcases mul_eq_zero.mp (by linarith : a * (1 - q ^ j * (q ^ m)⁻¹) = 0) with _ | hqeq
    · linarith
    · have heq : q ^ j = q ^ m := by
        calc q ^ j = q ^ j * (q ^ m)⁻¹ * q ^ m := by field_simp [(pow_pos hq0 m).ne']
          _ = q ^ m := by rw [show q ^ j * (q ^ m)⁻¹ = 1 by linarith, one_mul]
      linarith
  have hcoeff_m : pantographCoeff a b q m ≠ 0 := by
    rw [pantographCoeff_def]
    exact div_ne_zero hprod_ne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  have hcoeff_gt : ∀ n ≥ m + 1, pantographCoeff a b q n = 0 := fun n hn ↦ by
    rw [pantographCoeff_def, pantographProd_def]
    rw [Finset.prod_eq_zero (i := m) (Finset.mem_range.mpr (by omega))
      (by rw [hb]; field_simp [(pow_pos hq0 m).ne']; ring), zero_div]
  refine isUnstable_of_unbounded_series hq0.le hq1.le fun M ↦ ?_
  let S_rest : ℝ := ∑ n ∈ Finset.range m, |pantographCoeff a b q n|
  let t : ℝ := max 1 ((|M| + 1 + S_rest) / |pantographCoeff a b q m|)
  have ht_ge1 : 1 ≤ t := le_max_left _ _; have ht_ge0 : 0 ≤ t := zero_le_one.trans ht_ge1
  have hser : pantographSeries a b q t =
      (∑ n ∈ Finset.range m, pantographCoeff a b q n * t ^ n) +
        pantographCoeff a b q m * t ^ m := by
    rw [pantographSeries_apply, tsum_eq_sum (s := Finset.range (m + 1)), Finset.sum_range_succ]
    intro n hn; simp [hcoeff_gt n (not_lt.mp (by simpa [Finset.mem_range] using hn))]
  have hsum_le : |∑ n ∈ Finset.range m, pantographCoeff a b q n * t ^ n| ≤
      S_rest * t ^ (m - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ n ∈ Finset.range m, |pantographCoeff a b q n * t ^ n|
        = ∑ n ∈ Finset.range m, |pantographCoeff a b q n| * t ^ n :=
          Finset.sum_congr rfl fun n _ ↦ by rw [abs_mul, abs_pow, abs_of_nonneg ht_ge0]
      _ ≤ ∑ n ∈ Finset.range m, |pantographCoeff a b q n| * t ^ (m - 1) :=
          Finset.sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ ht_ge1 (Nat.le_pred_of_lt (Finset.mem_range.mp hn))) (abs_nonneg _)
      _ = S_rest * t ^ (m - 1) := by rw [← Finset.sum_mul]
  have hlead_ge : (|M| + 1 + S_rest) * t ^ (m - 1) ≤ |pantographCoeff a b q m * t ^ m| := by
    rw [abs_mul, abs_pow, abs_of_nonneg ht_ge0, show t ^ m = t * t ^ (m - 1) by
      cases m with | zero => omega | succ k => simp [pow_succ'], ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' (abs_pos.mpr hcoeff_m)).mp (le_max_right _ _))
      (pow_nonneg ht_ge0 _)
  have htm1_ge : 1 ≤ t ^ (m - 1) := one_le_pow₀ ht_ge1
  have htri : |pantographCoeff a b q m * t ^ m| -
      |∑ n ∈ Finset.range m, pantographCoeff a b q n * t ^ n| ≤ |pantographSeries a b q t| := by
    rw [hser, add_comm]; exact abs_sub_abs_le_abs_add _ _
  refine ⟨t, ht_ge0, ?_⟩
  have hbig : (|M| + 1) * t ^ (m - 1) ≤ |pantographSeries a b q t| := by linarith
  have hM1 : M + 1 ≤ (|M| + 1) * t ^ (m - 1) := by nlinarith [abs_nonneg M, le_abs_self M]
  linarith

private noncomputable def limitFun (q z : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ n * q ^ (n * (n - 1) / 2) / ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))

private lemma limitFun_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (z : ℝ) :
    limitFun q z = (1 + z) * limitFun q (q * z) := by
  let c : ℕ → ℝ := fun n ↦ q ^ (n * (n - 1) / 2) / ∏ j ∈ Finset.range n, (1 - q ^ (j + 1))
  have hc_rec : ∀ k : ℕ, c (k + 1) = c (k + 1) * q ^ (k + 1) + c k * q ^ k := fun k ↦ by
    have hne : 1 - q ^ (k + 1) ≠ 0 :=
      (sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero k))).ne'
    have hsplit : (1 - q ^ (k + 1)) * c (k + 1) = q ^ k * c k := by
      dsimp only [c]
      rw [Finset.prod_range_succ, Nat.add_sub_cancel, ← tri_add_pred k,
        pow_add q (k * (k - 1) / 2) k]; field_simp [hne]
    linarith
  have hsum_z := summable_limitFun_series hq0 hq1 z
  have hsum_qz := summable_limitFun_series hq0 hq1 (q * z)
  have h0_eq : ∀ w : ℝ, w ^ 0 * q ^ (0 * (0 - 1) / 2) / ∏ j ∈ Finset.range 0, (1 - q ^ (j + 1)) =
      (1 : ℝ) := fun w ↦ by simp
  have hF_z : limitFun q z = 1 + ∑' k : ℕ, c (k + 1) * z ^ (k + 1) := by
    rw [limitFun, hsum_z.tsum_eq_zero_add, h0_eq z]
    congr 1; exact tsum_congr fun k ↦ by dsimp only [c]; ring
  have hsplit_term : (fun k : ℕ ↦ c (k + 1) * z ^ (k + 1)) =
      fun k : ℕ ↦ c (k + 1) * (q * z) ^ (k + 1) + z * (c k * (q * z) ^ k) := by
    ext k; nth_rw 1 [hc_rec k]; rw [add_mul, mul_pow, mul_pow, pow_succ']; ring
  have hF_qz : limitFun q (q * z) = 1 + ∑' k : ℕ, c (k + 1) * (q * z) ^ (k + 1) := by
    rw [limitFun, hsum_qz.tsum_eq_zero_add, h0_eq (q * z)]
    congr 1; exact tsum_congr fun k ↦ by dsimp only [c]; ring
  have hF_qz2 : limitFun q (q * z) = ∑' k : ℕ, c k * (q * z) ^ k := by
    rw [limitFun]; exact tsum_congr fun k ↦ by dsimp only [c]; ring
  rw [hF_z, hsplit_term, ((summable_nat_add_iff 1).mpr hsum_qz |>.congr fun k ↦ by
    dsimp only [c]; ring).tsum_add ((hsum_qz.mul_left z).congr fun k ↦ by dsimp only [c]; ring),
    tsum_mul_left, ← hF_qz2, ← add_assoc, ← hF_qz]; ring

private lemma limitFun_ne_zero_of_nonres {q z : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hne : ∀ j : ℕ, 1 + z * q ^ j ≠ 0) : limitFun q z ≠ 0 := by
  have hiter : ∀ k : ℕ, limitFun q z = (∏ j ∈ Finset.range k, (1 + z * q ^ j)) *
      limitFun q (q ^ k * z) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ih, limitFun_eq hq0 hq1 (q ^ k * z), Finset.prod_range_succ,
        show q * (q ^ k * z) = q ^ (k + 1) * z by rw [pow_succ']; ring]; ring
  have hcont_ball : ContinuousOn (limitFun q) (Metric.ball (0 : ℝ) 1) := by
    refine continuousOn_tsum
      (fun n ↦ (((continuous_pow n).mul continuous_const).div_const _).continuousOn)
      (summable_limitFun_series hq0 hq1 1).norm fun n x hx ↦ ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_pow, abs_of_pos hq0,
      abs_of_nonneg (Finset.prod_nonneg fun j _ ↦ sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le))]
    have hprod_pos : 0 < ∏ j ∈ Finset.range n, (1 - q ^ (j + 1)) :=
      Finset.prod_pos fun j _ ↦ sub_pos.mpr (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero j))
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg _) hx.le n) (pow_nonneg hq0.le _))
      hprod_pos.le).trans (le_abs_self _)
  have h0 : limitFun q 0 = 1 := by
    rw [limitFun, tsum_eq_single 0]
    · simp
    · intro n hn; simp [hn]
  have htend_F : Tendsto (fun k : ℕ ↦ limitFun q (q ^ k * z)) atTop (𝓝 1) := by
    rw [← h0]
    refine (hcont_ball.continuousAt (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)).tendsto.comp ?_
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).mul_const z
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (htend_F.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  rw [hiter k]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j) (by linarith [hk k le_rfl])

/-- **Region 2 instability (`0 < a, b < -a`)**: for every $q \in (0, 1)$, the scalar pantograph
equation is unstable whenever $a > 0$ and $b < -a$. -/
theorem pantograph_unstable_of_pos_of_lt_neg {a b q : ℝ} (ha : 0 < a) (hb : b < -a)
    (hq0 : 0 < q) (hq1 : q < 1) : IsUnstable a b q := by
  by_cases hres : ∃ m : ℕ, 1 ≤ m ∧ b = -a * (q ^ m)⁻¹
  · obtain ⟨m, hm, hbm⟩ := hres; exact isUnstable_of_resonant_poly ha hm hbm hq0 hq1
  · have hnonres : ∀ j : ℕ, 1 + (b / a) * q ^ j ≠ 0 := fun j h0 ↦ by
      cases j with
      | zero =>
        rw [pow_zero, mul_one] at h0
        linarith [show 1 + b / a < 0 by
          rw [add_div' _ _ _ ha.ne', div_neg_iff]; exact Or.inr ⟨by linarith, ha⟩]
      | succ k =>
        apply hres; refine ⟨k + 1, Nat.le_add_left 1 k, ?_⟩
        have h1 : (b / a) * q ^ (k + 1) = -1 := by linarith
        calc b = a * ((b / a) * q ^ (k + 1)) * (q ^ (k + 1))⁻¹ := by
              field_simp [ha.ne', (pow_pos hq0 (k + 1)).ne']
          _ = -a * (q ^ (k + 1))⁻¹ := by rw [h1]; ring
    have hF_ne := limitFun_ne_zero_of_nonres hq0 hq1 hnonres
    intro hstab; have hq_abs : |q| ≤ 1 := abs_le.mpr ⟨by linarith, hq1.le⟩
    obtain ⟨M, hM_bdd⟩ := (isLyapunovStable_iff_bddAbove hq0.le hq1.le).mp hstab
    have hM : ∀ t ≥ 0, |pantographSeries a b q t| ≤ M := fun t ht ↦ hM_bdd ⟨t, ht, rfl⟩
    let s_seq : ℕ → ℝ := fun k ↦ a + 1 / ((k : ℝ) + 1)
    have hs_gt : ∀ k : ℕ, max 0 a < ((s_seq k : ℂ)).re := fun k ↦ by
      rw [Complex.ofReal_re, max_eq_right ha.le]; dsimp only [s_seq]
      linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    have htend_zero : Tendsto (fun k : ℕ ↦
        Complex.ofReal (1 / ((k : ℝ) + 1)) * laplaceTransform a b q (s_seq k)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have ht0 : Tendsto (fun k : ℕ ↦ (M / a) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (M / a)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
        (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall fun k ↦ ?_)
      have hL_le := norm_laplaceTransform_le hq_abs hM ((le_max_left 0 a).trans_lt (hs_gt k))
      rw [Complex.ofReal_re] at hL_le
      have hsk_ge : a ≤ s_seq k := by
        dsimp only [s_seq]; linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity]
      have hM_nonneg : 0 ≤ M := (abs_nonneg (pantographSeries a b q 0)).trans (hM 0 le_rfl)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))]
      calc (1 / ((k : ℝ) + 1)) * ‖laplaceTransform a b q (s_seq k)‖
          ≤ (1 / ((k : ℝ) + 1)) * (M / s_seq k) := mul_le_mul_of_nonneg_left hL_le (by positivity)
        _ ≤ (1 / ((k : ℝ) + 1)) * (M / a) := by gcongr
        _ = (M / a) * (1 / ((k : ℝ) + 1)) := by ring
    let c₀ : ℝ := a * (1 - q); have hc₀_pos : 0 < c₀ := mul_pos ha (sub_pos.mpr hq1)
    have hpole_img : ∀ s ∈ Complex.ofReal '' Set.Ici a, ∀ j : ℕ,
        c₀ ≤ ‖s - (a : ℂ) * (q : ℂ) ^ (j + 1)‖ := by
      rintro _ ⟨r, hr, rfl⟩ j
      refine (show c₀ ≤ ((r : ℂ) - (a : ℂ) * (q : ℂ) ^ (j + 1)).re by
        rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_re]
        have hq_le : q ^ (j + 1) ≤ q := by
          simpa only [pow_one] using pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_add_left 1 j)
        dsimp only [c₀]; nlinarith [show a ≤ r from hr]).trans (Complex.re_le_norm _)
    have hs_tend_r : Tendsto s_seq atTop (𝓝 a) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := a)).add
        tendsto_one_div_add_atTop_nhds_zero_nat
    have hs_tend_c0 : Tendsto (fun k : ℕ ↦ (s_seq k : ℂ)) atTop (𝓝 (a : ℂ)) :=
      (Complex.continuous_ofReal.tendsto a).comp hs_tend_r
    have hs_tend_c : Tendsto (fun k : ℕ ↦ (s_seq k : ℂ)) atTop
        (𝓝[Complex.ofReal '' Set.Ici a] (a : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs_tend_c0
        (Eventually.of_forall fun k ↦ ⟨s_seq k, by
          change a ≤ a + 1 / ((k : ℝ) + 1)
          linarith [show (0 : ℝ) ≤ 1 / ((k : ℝ) + 1) by positivity], rfl⟩)
    have htend_S : Tendsto (fun k : ℕ ↦ ∑' n : ℕ, shiftedLaplaceTerm a b q (s_seq k : ℂ) n) atTop
        (𝓝 (∑' n : ℕ, shiftedLaplaceTerm a b q (a : ℂ) n)) :=
      ((continuousOn_shiftedLaplaceSeries (b := b) hc₀_pos hq0 hq1 hpole_img) (a : ℂ)
        ⟨a, self_mem_Ici, rfl⟩).tendsto.comp hs_tend_c
    have hsum_L_eq : ∀ k : ℕ,
        Complex.ofReal (1 / ((k : ℝ) + 1)) * laplaceTransform a b q (s_seq k) =
          ∑' n : ℕ, shiftedLaplaceTerm a b q (s_seq k) n := fun k ↦ by
      rw [laplaceTransform_eq_laplaceSeries hq0 hq1 hM (hs_gt k),
        show (s_seq k : ℂ) = (a : ℂ) + Complex.ofReal (1 / ((k : ℝ) + 1)) by
          dsimp only [s_seq]; push_cast; rfl]
      exact one_div_mul_laplaceSeries_eq a b q k
    exact hF_ne (Complex.ofReal_eq_zero.mp (tendsto_nhds_unique htend_zero
      ((tsum_shiftedLaplaceTerm_ofReal ha.ne' hq0 hq1) ▸
        htend_S.congr fun k ↦ (hsum_L_eq k).symm)).symm)

end RegionTwoPos

/-! ### 5. Counterexamples to Table `\label{tab1}` / Fig. `\label{f09}` & Fig. 12 Witness -/

/-- Counterexample to Figure `\label{f09}` and Section 2.5.2 of `arXiv:2605.22019`:
at $a = -3$, $b = -7/2 \in (b_*, a)$, $q = 9/10$, the system is actually unstable. -/
theorem not_isLyapunovStable_negThree_negSevenHalves_nineTenths :
    IsUnstable (-3) (-7 / 2) (9 / 10) :=
  pantograph_unstable_of_lt_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Counterexample to Table `\label{tab1}` and Section 3.1 of `arXiv:2605.22019`:
at $a = -1$ and $b = -7/5 = -1.4$, the system is unstable at $q = 19/20 = 0.95$. -/
theorem not_isLyapunovStable_negOne_negSevenFifths_nineteenTwentieths :
    IsUnstable (-1) (-7 / 5) (19 / 20) :=
  pantograph_unstable_of_lt_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Figure 12 witness from Section 2.5.2 of `arXiv:2605.22019`:
instability at $a = 28/5 = 5.6 > 0$, $b = -7 < -a$, $q = 1/2$. -/
theorem unstable_fig12_witness : IsUnstable (28 / 5) (-7) (1 / 2) :=
  pantograph_unstable_of_pos_of_lt_neg (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Pantograph
