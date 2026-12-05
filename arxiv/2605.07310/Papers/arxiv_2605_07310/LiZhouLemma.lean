module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning-An Lai, Cui Ren, Takiko Sasaki,
   Hiroyuki Takamura, "Lifespan estimate for one dimensional wave equation with semilinear terms
   of spatial derivative", arXiv:2605.07310, https://arxiv.org/abs/2605.07310. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Extended Li--Zhou Lemma and ODI-to-Integral Bridge

Subcritical ($a < 1$) and critical ($a = 1$) blow-up lemmas for the exponentially weighted
double integral inequality (Lemma 4.1), together with the Remark 4.1 bridge converting the
differential inequality $G''(t) + 2 G'(t) \ge M_6 |G(t)|^p (1 + t)^{-a}$ into the double
integral inequality.

## Main declarations

- `liZhouSubLimit`: infinite product $\prod_{i=1}^\infty (1 + (2p)^{-i})$.
- `liZhouConst`: piecewise blow-up constant $M(M_2, p, a, n_0)$ for $a \le 0$, $0 < a < 1$,
  and $a = 1$.
- `liZhou_subcritical_blowup`: upper bound on $T$ when $a < 1$ (handling both $a \le 0$ and
  $0 < a < 1$ via a uniform geometric-factor lower bound $b_n \ge 1/2 \ge (1/2)^{p^{n_0}}$).
- `liZhou_critical_blowup`: exponential upper bound on $T$ when $a = 1$.
- `liZhou_integral_of_odi`: Remark 4.1 integral inequality derived from $G'' + 2G' \ge \cdots$.

## Source correspondence

- `arXiv:2605.07310`, Section 4, Lemma 4.1 (`\label{2lem1}`, `LRST_arXiv.tex:966-1318`):
  `liZhouSubLimit`, `liZhouConst`, `liZhou_subcritical_blowup`, `liZhou_critical_blowup`.
- `arXiv:2605.07310`, Section 4, Remark 4.1 (`\label{rem:Li-Zhou}`, `\label{Gt}` ->
  `\label{2lem12}`, `LRST_arXiv.tex:998-1003, 1387-1416`): `liZhou_integral_of_odi`.

## Formalization Notes

In Lemma 4.1 (`\label{2lem1}`, `LRST_arXiv.tex:966-996`):
1. The upper-bound statement omits the domain-shift lower thresholds $2 l_\infty E'$ (for
   $a < 1$) and $(2 E')^2$ (for $a = 1$), where $E' = \max(E, 1)$ is used in the proof
   steps `(26-2)` and `(Gt1)`.
2. In the subcritical constant `M` (lines 988-989), the index `n₀ : ℕ` is left unquantified.
-/

public section

namespace Papers.arxiv_2605_07310

open Filter MeasureTheory Set intervalIntegral
open scoped Interval

/-! ### Shared recurrence and exponential-integral helpers -/

private lemma lz_log_seq_lower {u : ℕ → ℝ} {p α β : ℝ} (hp : 1 < p)
    (hrec : ∀ n, u (n + 1) ≥ p * u n - (n + 1 : ℝ) * α + β) (n : ℕ) :
    u n ≥ p ^ n * (u 0 - (p * α / (p - 1) ^ 2 - β / (p - 1))) +
      n * (α / (p - 1)) + (p * α / (p - 1) ^ 2 - β / (p - 1)) := by
  have hp1 : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
  set c₁ := α / (p - 1)
  set c₀ := p * α / (p - 1) ^ 2 - β / (p - 1)
  have hshift : ∀ k, u k - (k * c₁ + c₀) ≥ p ^ k * (u 0 - c₀) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hk := hrec k
      have hmul : p * (u k - (k * c₁ + c₀)) ≥ p * (p ^ k * (u 0 - c₀)) :=
        mul_le_mul_of_nonneg_left ih (by linarith)
      have hid : ((k + 1 : ℕ) : ℝ) * c₁ + c₀ =
          p * (k * c₁ + c₀) - (k + 1 : ℝ) * α + β := by
        simp only [Nat.cast_add, Nat.cast_one, c₁, c₀]
        field_simp [hp1]
        ring
      rw [pow_succ']
      linarith
  linarith [hshift n]

private lemma lz_blowup_contradiction {p γ c₁ c₀ Gval : ℝ} (hp : 1 < p)
    (hγ : 0 < γ) (hc₁ : 0 ≤ c₁)
    (hbd : ∀ n : ℕ, 1 ≤ n → Real.exp (p ^ n * γ + n * c₁ + c₀) ≤ Gval) : False := by
  have htend : Tendsto (fun n : ℕ ↦ p ^ n * γ + c₀) atTop atTop :=
    ((tendsto_pow_atTop_atTop_of_one_lt hp).atTop_mul_const hγ).atTop_add tendsto_const_nhds
  obtain ⟨N, hN⟩ := (Real.tendsto_exp_atTop.comp htend).eventually_gt_atTop Gval
    |>.exists_forall_of_atTop
  have hle := hbd (max N 1) (le_max_right N 1)
  have hlt := hN (max N 1) (le_max_left N 1)
  have hpow_ge : p ^ (max N 1) * γ + c₀ ≤ p ^ (max N 1) * γ + (max N 1 : ℕ) * c₁ + c₀ := by
    have hnn : 0 ≤ ((max N 1 : ℕ) : ℝ) * c₁ := mul_nonneg (Nat.cast_nonneg _) hc₁
    linarith
  exact (hlt.trans_le ((Real.exp_le_exp.mpr hpow_ge).trans hle)).false

private lemma integral_exp_two_sub {a b : ℝ} :
    ∫ r in a..b, Real.exp (2 * r) = (Real.exp (2 * b) - Real.exp (2 * a)) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ Real.exp (2 * r) / 2) (f' := fun r ↦ Real.exp (2 * r)) (a := a) (b := b)
    (fun r _ ↦ ((Real.hasDerivAt_exp (2 * r)).comp r
      ((hasDerivAt_id r).const_mul 2) |>.div_const 2).congr_deriv (by ring))
    (continuous_const.mul continuous_id |>.rexp |>.intervalIntegrable (μ := volume) a b)
  simpa [sub_div] using h

private lemma integral_exp_neg_two_sub {a b : ℝ} :
    ∫ r in a..b, Real.exp (-2 * r) = (Real.exp (-2 * a) - Real.exp (-2 * b)) / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r ↦ -Real.exp (-2 * r) / 2) (f' := fun r ↦ Real.exp (-2 * r)) (a := a) (b := b)
    (fun r _ ↦ ((((Real.hasDerivAt_exp (-2 * r)).comp r
      ((hasDerivAt_id r).const_mul (-2))).neg).div_const 2).congr_deriv (by ring))
    (continuous_const.mul continuous_id |>.rexp |>.intervalIntegrable (μ := volume) a b)
  rw [h]; ring

private lemma finset_prod_mono_of_one_le {f : ℕ → ℝ} {s t : Finset ℕ} (hst : s ⊆ t)
    (hf : ∀ i ∈ t, 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : ∀ v : Finset ℕ, (∀ i ∈ v, 1 ≤ f i) → 1 ≤ ∏ i ∈ v, f i := fun v ↦ by
    induction v using Finset.induction_on with
    | empty => intro _; simp
    | insert a u hau ih =>
      intro hsub
      rw [Finset.prod_insert hau]
      have ha : 1 ≤ f a := hsub a (Finset.mem_insert_self a u)
      have hu : 1 ≤ ∏ i ∈ u, f i := ih fun i hi ↦ hsub i (Finset.mem_insert_of_mem hi)
      nlinarith
  have h2 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg fun i hi ↦ le_trans zero_le_one (hf i (hst hi))
  exact le_mul_of_one_le_left h2 (h1 (t \ s) fun i hi ↦ hf i (Finset.sdiff_subset hi))

private lemma hG2_mono_lower {a p E E' M₂ T : ℝ} {G : ℝ → ℝ}
    (hp : 0 < p) (hM₂ : 0 ≤ M₂) (hE : 0 < E) (hEE' : E ≤ E')
    (hG_cont : ContinuousOn G (Ico E T))
    (hG2 : ∀ t ∈ Ico E T, M₂ * ∫ s in E..t, Real.exp (-2 * s) *
      ∫ r in E..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a ≤ G t) :
    ∀ t ∈ Ico E' T, M₂ * ∫ s in E'..t, Real.exp (-2 * s) *
      ∫ r in E'..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a ≤ G t := by
  intro t ht
  have hEt : E ≤ t := hEE'.trans ht.1
  let f : ℝ → ℝ := fun r ↦ Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a
  have hf_cont : ContinuousOn f (Icc E t) := by
    refine ((continuous_const.mul continuous_id).rexp.continuousOn.mul ?_).div ?_ ?_
    · exact (hG_cont.mono (Icc_subset_Ico_right ht.2)).abs.rpow_const fun _ _ ↦ Or.inr hp.le
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
        Or.inl (show (1 : ℝ) + r ≠ 0 by linarith [hr.1])
    · intro r hr; exact (Real.rpow_pos_of_pos (by linarith [hr.1]) _).ne'
  have hf_nn : ∀ r ∈ Icc E t, 0 ≤ f r := fun r hr ↦
    div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_pos_of_pos (by linarith [hr.1]) _).le
  have hf_int : ∀ u v, u ∈ Icc E t → v ∈ Icc E t → IntervalIntegrable f volume u v :=
    fun _ _ hu hv ↦ (hf_cont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hprim_E : ContinuousOn (fun s ↦ Real.exp (-2 * s) * ∫ r in E..s, f r) (Icc E t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := E) (b := t)
      (by rw [uIcc_of_le hEt]; exact hf_cont.integrableOn_Icc (μ := volume))
    rw [uIcc_of_le hEt] at h1
    exact (continuous_const.mul continuous_id).rexp.continuousOn.mul h1
  have hprim_E' : ContinuousOn (fun s ↦ Real.exp (-2 * s) * ∫ r in E'..s, f r) (Icc E' t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := E') (b := t)
      (by
        rw [uIcc_of_le ht.1]
        exact (hf_cont.mono (Icc_subset_Icc_left hEE')).integrableOn_Icc (μ := volume))
    rw [uIcc_of_le ht.1] at h1
    exact (continuous_const.mul continuous_id).rexp.continuousOn.mul h1
  have hinner_le : ∀ s ∈ Icc E' t, ∫ r in E'..s, f r ≤ ∫ r in E..s, f r := fun s hs ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_int E E' ⟨le_rfl, hEt⟩ ⟨hEE', ht.1⟩)
      (hf_int E' s ⟨hEE', ht.1⟩ ⟨hEE'.trans hs.1, hs.2⟩)
    have hnn : 0 ≤ ∫ r in E..E', f r :=
      intervalIntegral.integral_nonneg hEE' fun r hr ↦ hf_nn r ⟨hr.1, hr.2.trans ht.1⟩
    linarith
  have houter1 : ∫ s in E'..t, Real.exp (-2 * s) * ∫ r in E'..s, f r ≤
      ∫ s in E'..t, Real.exp (-2 * s) * ∫ r in E..s, f r :=
    intervalIntegral.integral_mono_on ht.1
      ((hprim_E'.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable)
      ((hprim_E.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_left hEE')).intervalIntegrable)
      fun s hs ↦ mul_le_mul_of_nonneg_left (hinner_le s hs) (Real.exp_pos _).le
  have houter2 : ∫ s in E'..t, Real.exp (-2 * s) * ∫ r in E..s, f r ≤
      ∫ s in E..t, Real.exp (-2 * s) * ∫ r in E..s, f r := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hprim_E.mono (by rw [uIcc_of_le hEE']; exact Icc_subset_Icc_right ht.1)).intervalIntegrable
        (μ := volume))
      ((hprim_E.mono (by rw [uIcc_of_le ht.1]; exact Icc_subset_Icc_left hEE')).intervalIntegrable
        (μ := volume))
    have hnn : 0 ≤ ∫ s in E..E', Real.exp (-2 * s) * ∫ r in E..s, f r :=
      intervalIntegral.integral_nonneg hEE' fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hs.1 fun r hr ↦
          hf_nn r ⟨hr.1, hr.2.trans (hs.2.trans ht.1)⟩)
    linarith
  exact (mul_le_mul_of_nonneg_left (houter1.trans houter2) hM₂).trans (hG2 t ⟨hEt, ht.2⟩)

/-! ### Constants for Lemma 4.1 -/

/-- Infinite product constant $l_\infty(p) = \prod_{i=1}^\infty (1 + (2p)^{-i})$ from Lemma 4.1. -/
noncomputable def liZhouSubLimit (p : ℝ) : ℝ :=
  ∏' i : ℕ, (1 + ((2 * p) ^ (i + 1))⁻¹)

lemma liZhouSubLimit_def (p : ℝ) :
    liZhouSubLimit p = ∏' i : ℕ, (1 + ((2 * p) ^ (i + 1))⁻¹) := by
  rfl

lemma multipliable_liZhouSubFactors {p : ℝ} (hp : 1 < p) :
    Multipliable (fun i : ℕ ↦ (1 : ℝ) + ((2 * p) ^ (i + 1))⁻¹) := by
  refine Real.multipliable_one_add_of_summable ?_
  have hlt : (2 * p)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hgeom := (summable_geometric_of_lt_one (by positivity : 0 ≤ (2 * p)⁻¹) hlt).mul_left
    (2 * p)⁻¹
  refine hgeom.congr fun i ↦ ?_
  rw [← pow_succ', inv_pow]

lemma one_lt_liZhouSubLimit {p : ℝ} (hp : 1 < p) : 1 < liZhouSubLimit p := by
  rw [liZhouSubLimit_def]
  have hhas := (multipliable_liZhouSubFactors hp).hasProd
  have hev : ∀ᶠ s : Finset ℕ in atTop,
      (1 : ℝ) + ((2 * p) ^ (0 + 1))⁻¹ ≤ ∏ i ∈ s, (1 + ((2 * p) ^ (i + 1))⁻¹) := by
    refine Filter.eventually_atTop.mpr ⟨{0}, fun s hs ↦ ?_⟩
    simpa only [Finset.prod_singleton] using
      finset_prod_mono_of_one_le (f := fun i ↦ (1 : ℝ) + ((2 * p) ^ (i + 1))⁻¹) hs
        fun i _ ↦ le_add_of_nonneg_right (by positivity)
  have hge := ge_of_tendsto hhas hev
  have hpos : (0 : ℝ) < ((2 * p) ^ (0 + 1))⁻¹ := by positivity
  linarith

lemma liZhouSubLimit_pos {p : ℝ} (hp : 1 < p) : 0 < liZhouSubLimit p :=
  lt_trans zero_lt_one (one_lt_liZhouSubLimit hp)

/-- Piecewise blow-up constant $M(M_2, p, a, n_0)$ from Lemma 4.1. -/
noncomputable def liZhouConst (M₂ p a : ℝ) (n₀ : ℕ) : ℝ :=
  if a ≤ 0 then
    (2 * p) ^ ((4 * p - 2) / (p - 1) ^ 2) *
      2 ^ ((1 - a) * (p - 1 + p ^ n₀) / (p - 1) ^ 2) *
      (1 - a) ^ (1 / (p - 1)) * (M₂ * (p - 1)) ^ (-(1 / (p - 1)))
  else if a < 1 then
    (2 * p) ^ ((4 * p - 2) / (p - 1) ^ 2) *
      2 ^ (((1 + a) * (p - 1) + p ^ n₀) / (p - 1) ^ 2) *
      (M₂ * (p - 1)) ^ (-(1 / (p - 1)))
  else
    2 ^ ((2 * p - 1) / (p - 1) ^ 2) * p ^ (p / (p - 1) ^ 2) *
      (4 / (M₂ * (p - 1))) ^ (1 / (p - 1))

lemma liZhouConst_def (M₂ p a : ℝ) (n₀ : ℕ) :
    liZhouConst M₂ p a n₀ =
      if a ≤ 0 then
        (2 * p) ^ ((4 * p - 2) / (p - 1) ^ 2) *
          2 ^ ((1 - a) * (p - 1 + p ^ n₀) / (p - 1) ^ 2) *
          (1 - a) ^ (1 / (p - 1)) * (M₂ * (p - 1)) ^ (-(1 / (p - 1)))
      else if a < 1 then
        (2 * p) ^ ((4 * p - 2) / (p - 1) ^ 2) *
          2 ^ (((1 + a) * (p - 1) + p ^ n₀) / (p - 1) ^ 2) *
          (M₂ * (p - 1)) ^ (-(1 / (p - 1)))
      else
        2 ^ ((2 * p - 1) / (p - 1) ^ 2) * p ^ (p / (p - 1) ^ 2) *
          (4 / (M₂ * (p - 1))) ^ (1 / (p - 1)) := by
  rfl

lemma liZhouConst_of_le_zero {M₂ p a : ℝ} (ha : a ≤ 0) (n₀ : ℕ) :
    liZhouConst M₂ p a n₀ =
      (2 * p) ^ ((4 * p - 2) / (p - 1) ^ 2) *
        2 ^ ((1 - a) * (p - 1 + p ^ n₀) / (p - 1) ^ 2) *
        (1 - a) ^ (1 / (p - 1)) * (M₂ * (p - 1)) ^ (-(1 / (p - 1))) := by
  rw [liZhouConst_def]; simp [ha]

lemma liZhouConst_of_pos_lt_one {M₂ p a : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1) (n₀ : ℕ) :
    liZhouConst M₂ p a n₀ =
      (2 * p) ^ ((4 * p - 2) / (p - 1) ^ 2) *
        2 ^ (((1 + a) * (p - 1) + p ^ n₀) / (p - 1) ^ 2) *
        (M₂ * (p - 1)) ^ (-(1 / (p - 1))) := by
  rw [liZhouConst_def]; simp [not_le.mpr ha₀, ha₁]

lemma liZhouConst_of_eq_one (M₂ p : ℝ) (n₀ : ℕ) :
    liZhouConst M₂ p 1 n₀ =
      2 ^ ((2 * p - 1) / (p - 1) ^ 2) * p ^ (p / (p - 1) ^ 2) *
        (4 / (M₂ * (p - 1))) ^ (1 / (p - 1)) := by
  rw [liZhouConst_def]; simp

lemma liZhouConst_pos {M₂ p a : ℝ} {n₀ : ℕ} (hp : 1 < p) (hM₂ : 0 < M₂) :
    0 < liZhouConst M₂ p a n₀ := by
  rw [liZhouConst_def]
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  split_ifs with ha0 ha1
  · have h1a : 0 < 1 - a := by linarith
    positivity
  · positivity
  · positivity

/-! ### Slicing, elementary integrals, and subcritical blow-up -/

private lemma one_sub_exp_neg_ge {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) := by
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have h2 : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1
  have h3 : x / (1 + x) = 1 - (1 + x)⁻¹ := by
    field_simp [(by linarith : (1 + x) ≠ 0)]; ring
  linarith

private lemma div_one_add_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    x / (1 + x) ≤ y / (1 + y) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

private lemma integral_sub_rpow {c t α : ℝ} (hct : c ≤ t) (hα : 0 ≤ α) :
    ∫ s in c..t, (s - c) ^ α = (t - c) ^ (α + 1) / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hcontF : ContinuousOn (fun s ↦ (s - c) ^ (α + 1) / (α + 1)) (Icc c t) :=
    ((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα1.le).div_const _
  have hderiv : ∀ s ∈ Ioo c t,
      HasDerivAt (fun r ↦ (r - c) ^ (α + 1) / (α + 1)) ((s - c) ^ α) s := fun s hs ↦ by
    have h1 := ((hasDerivAt_id s).sub_const c).rpow_const (p := α + 1)
      (Or.inl (show s - c ≠ 0 by linarith [hs.1]))
    refine (h1.div_const (α + 1)).congr_deriv ?_
    dsimp only [id]; rw [one_mul, add_sub_cancel_right, mul_div_cancel_left₀ _ hα1.ne']
  have hint : IntervalIntegrable (fun s ↦ (s - c) ^ α) volume c t := by
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · simp only [Real.rpow_zero]; exact intervalIntegrable_const
    · exact ((continuousOn_id.sub continuousOn_const).rpow_const
        fun _ _ ↦ Or.inr hα_pos.le).mono (by rw [uIcc_of_le hct]) |>.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hct hcontF hderiv hint
  rw [sub_self, Real.zero_rpow hα1.ne', zero_div, sub_zero] at hftc
  exact hftc

private lemma integral_log_div_rpow_div {c t α : ℝ} (hc : 0 < c) (hct : c ≤ t) (hα : 0 ≤ α) :
    ∫ s in c..t, (Real.log (s / c)) ^ α / s = (Real.log (t / c)) ^ (α + 1) / (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hlog_cont : ContinuousOn (fun s ↦ Real.log (s / c)) (Icc c t) :=
    (continuousOn_id.div_const c).log fun s hs ↦ (div_pos (lt_of_lt_of_le hc hs.1) hc).ne'
  have hcontF : ContinuousOn (fun s ↦ (Real.log (s / c)) ^ (α + 1) / (α + 1)) (Icc c t) :=
    (hlog_cont.rpow_const fun _ _ ↦ Or.inr hα1.le).div_const _
  have hderiv : ∀ s ∈ Ioo c t,
      HasDerivAt (fun r ↦ (Real.log (r / c)) ^ (α + 1) / (α + 1))
        ((Real.log (s / c)) ^ α / s) s := fun s hs ↦ by
    have hs_pos : 0 < s := lt_trans hc hs.1
    have hlog_pos : 0 < Real.log (s / c) := Real.log_pos ((one_lt_div hc).mpr hs.1)
    have hd_log : HasDerivAt (fun r ↦ Real.log (r / c)) (s⁻¹) s := by
      have h1 := ((hasDerivAt_id s).div_const c).log (div_pos hs_pos hc).ne'
      refine h1.congr_deriv ?_
      dsimp only [id]; field_simp [hc.ne', hs_pos.ne']
    have hd_pow := hd_log.rpow_const (p := α + 1) (Or.inl hlog_pos.ne')
    refine (hd_pow.div_const (α + 1)).congr_deriv ?_
    rw [add_sub_cancel_right]; field_simp [hα1.ne', hs_pos.ne']
  have hint : IntervalIntegrable (fun s ↦ (Real.log (s / c)) ^ α / s) volume c t := by
    have hcont : ContinuousOn (fun s ↦ (Real.log (s / c)) ^ α / s) (Icc c t) := by
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · simp only [Real.rpow_zero]
        exact continuousOn_const.div continuousOn_id fun s hs ↦ (lt_of_lt_of_le hc hs.1).ne'
      · exact (hlog_cont.rpow_const fun _ _ ↦ Or.inr hα_pos.le).div continuousOn_id
          fun s hs ↦ (lt_of_lt_of_le hc hs.1).ne'
    exact (hcont.mono (by rw [uIcc_of_le hct])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hct hcontF hderiv hint
  rw [div_self hc.ne', Real.log_one, Real.zero_rpow hα1.ne', zero_div, sub_zero] at hftc
  exact hftc

private lemma lz_double_integral_slice {a p E' M₂ T B t : ℝ} {G q φ : ℝ → ℝ}
    (hp : 0 < p) (hM₂ : 0 ≤ M₂) (hE' : 0 < E') (hE'B : E' ≤ B) (hBt : B ≤ t) (htT : t < T)
    (hG_cont : ContinuousOn G (Ico E' T))
    (hG2 : ∀ τ ∈ Ico E' T, M₂ * ∫ s in E'..τ, Real.exp (-2 * s) *
      ∫ r in E'..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a ≤ G τ)
    (hq_lo : ∀ s ∈ Icc B t, E' ≤ q s) (hq_hi : ∀ s ∈ Icc B t, q s ≤ s)
    (hφ_cont : ContinuousOn φ (Icc B t)) (hq_cont : ContinuousOn q (Icc B t))
    (hpt : ∀ s ∈ Icc B t, ∀ r ∈ Icc (q s) s, φ s ≤ |G r| ^ p / (1 + r) ^ a) :
    (M₂ / 2) * ∫ s in B..t, φ s * (1 - Real.exp (2 * (q s - s))) ≤ G t := by
  have hE't : E' ≤ t := hE'B.trans hBt
  let f : ℝ → ℝ := fun r ↦ Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a
  have hf_cont : ContinuousOn f (Icc E' t) := by
    refine ((continuous_const.mul continuous_id).rexp.continuousOn.mul ?_).div ?_ ?_
    · exact (hG_cont.mono (Icc_subset_Ico_right htT)).abs.rpow_const fun _ _ ↦ Or.inr hp.le
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
        Or.inl (show (1 : ℝ) + r ≠ 0 by linarith [hr.1])
    · intro r hr; exact (Real.rpow_pos_of_pos (by linarith [hr.1]) _).ne'
  have hf_nn : ∀ r ∈ Icc E' t, 0 ≤ f r := fun r hr ↦
    div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _))
      (Real.rpow_pos_of_pos (by linarith [hr.1]) _).le
  have hf_int : ∀ u v, u ∈ Icc E' t → v ∈ Icc E' t → IntervalIntegrable f volume u v :=
    fun _ _ hu hv ↦ (hf_cont.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
  have hprim : ContinuousOn (fun s ↦ Real.exp (-2 * s) * ∫ r in E'..s, f r) (Icc E' t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := E') (b := t)
      (by rw [uIcc_of_le hE't]; exact hf_cont.integrableOn_Icc (μ := volume))
    rw [uIcc_of_le hE't] at h1
    exact (continuous_const.mul continuous_id).rexp.continuousOn.mul h1
  have hstep : ∀ s ∈ Icc B t,
      (1 / 2 : ℝ) * (φ s * (1 - Real.exp (2 * (q s - s)))) ≤
        Real.exp (-2 * s) * ∫ r in E'..s, f r := fun s hs ↦ by
    have hq_mem : q s ∈ Icc E' t := ⟨hq_lo s hs, (hq_hi s hs).trans hs.2⟩
    have hs_mem : s ∈ Icc E' t := ⟨hE'B.trans hs.1, hs.2⟩
    have hint_qs : ∫ r in (q s)..s, Real.exp (2 * r) * φ s ≤ ∫ r in (q s)..s, f r := by
      refine intervalIntegral.integral_mono_on (hq_hi s hs)
        (((continuous_const.mul continuous_id).rexp.mul continuous_const).intervalIntegrable _ _)
        (hf_int (q s) s hq_mem hs_mem) fun r hr ↦ ?_
      dsimp only [f]; rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hpt s hs r hr) (Real.exp_pos _).le
    have hint_le : ∫ r in (q s)..s, f r ≤ ∫ r in E'..s, f r := by
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hf_int E' (q s) ⟨le_rfl, hE't⟩ hq_mem) (hf_int (q s) s hq_mem hs_mem)
      have hnn : 0 ≤ ∫ r in E'..(q s), f r :=
        intervalIntegral.integral_nonneg (hq_lo s hs) fun r hr ↦
          hf_nn r ⟨hr.1, hr.2.trans hq_mem.2⟩
      linarith
    have heval : Real.exp (-2 * s) * ∫ r in (q s)..s, Real.exp (2 * r) * φ s =
        (1 / 2 : ℝ) * (φ s * (1 - Real.exp (2 * (q s - s)))) := by
      rw [intervalIntegral.integral_mul_const, integral_exp_two_sub]
      have h1 : Real.exp (-2 * s) * Real.exp (2 * s) = 1 := by
        rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
      have h2 : Real.exp (-2 * s) * Real.exp (2 * q s) = Real.exp (2 * (q s - s)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (-2 * s) * ((Real.exp (2 * s) - Real.exp (2 * q s)) / 2 * φ s)
          = (1 / 2 : ℝ) * (φ s * (Real.exp (-2 * s) * Real.exp (2 * s) -
              Real.exp (-2 * s) * Real.exp (2 * q s))) := by ring
        _ = (1 / 2 : ℝ) * (φ s * (1 - Real.exp (2 * (q s - s)))) := by rw [h1, h2]
    rw [← heval]
    exact mul_le_mul_of_nonneg_left (hint_qs.trans hint_le) (Real.exp_pos _).le
  have hlhs_cont : ContinuousOn (fun s ↦ (1 / 2 : ℝ) * (φ s * (1 - Real.exp (2 * (q s - s)))))
      (Icc B t) :=
    continuousOn_const.mul (hφ_cont.mul (continuousOn_const.sub
      ((continuousOn_const.mul (hq_cont.sub continuousOn_id)).rexp)))
  have houter1 : ∫ s in B..t, (1 / 2 : ℝ) * (φ s * (1 - Real.exp (2 * (q s - s)))) ≤
      ∫ s in B..t, Real.exp (-2 * s) * ∫ r in E'..s, f r :=
    intervalIntegral.integral_mono_on hBt
      ((hlhs_cont.mono (by rw [uIcc_of_le hBt])).intervalIntegrable)
      ((hprim.mono (by rw [uIcc_of_le hBt]; exact Icc_subset_Icc_left hE'B)).intervalIntegrable)
      hstep
  have houter2 : ∫ s in B..t, Real.exp (-2 * s) * ∫ r in E'..s, f r ≤
      ∫ s in E'..t, Real.exp (-2 * s) * ∫ r in E'..s, f r := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hprim.mono (by rw [uIcc_of_le hE'B]; exact Icc_subset_Icc_right hBt)).intervalIntegrable
        (μ := volume))
      ((hprim.mono (by rw [uIcc_of_le hBt]; exact Icc_subset_Icc_left hE'B)).intervalIntegrable
        (μ := volume))
    have hnn : 0 ≤ ∫ s in E'..B, Real.exp (-2 * s) * ∫ r in E'..s, f r :=
      intervalIntegral.integral_nonneg hE'B fun s hs ↦
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg hs.1 fun r hr ↦
          hf_nn r ⟨hr.1, hr.2.trans (hs.2.trans hBt)⟩)
    linarith
  rw [intervalIntegral.integral_const_mul] at houter1
  have hmul := mul_le_mul_of_nonneg_left (houter1.trans houter2) hM₂
  have hfin := hmul.trans (hG2 t ⟨hE't, htT⟩)
  linarith

private noncomputable def lzSubSeq (p : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range (n + 1), (1 + ((2 * p) ^ (i + 1))⁻¹)

private lemma lzSubSeq_succ (p : ℝ) (n : ℕ) :
    lzSubSeq p (n + 1) = lzSubSeq p n * (1 + ((2 * p) ^ (n + 2))⁻¹) := by
  simp only [lzSubSeq, Finset.prod_range_succ]

private lemma one_lt_lzSubSeq {p : ℝ} (hp : 1 < p) (n : ℕ) : 1 < lzSubSeq p n := by
  induction n with
  | zero =>
    simp only [lzSubSeq, Finset.range_one, Finset.prod_singleton, zero_add, pow_one]
    have : 0 < (2 * p)⁻¹ := by positivity
    linarith
  | succ n ih =>
    rw [lzSubSeq_succ]
    have hfac : 1 < 1 + ((2 * p) ^ (n + 2))⁻¹ := by
      have : 0 < ((2 * p) ^ (n + 2))⁻¹ := by positivity
      linarith
    nlinarith

private lemma lzSubSeq_lt_succ {p : ℝ} (hp : 1 < p) (n : ℕ) :
    lzSubSeq p n < lzSubSeq p (n + 1) := by
  rw [lzSubSeq_succ]
  have hpos : 0 < lzSubSeq p n := lt_trans zero_lt_one (one_lt_lzSubSeq hp n)
  have hfac : 1 < 1 + ((2 * p) ^ (n + 2))⁻¹ := by
    have : 0 < ((2 * p) ^ (n + 2))⁻¹ := by positivity
    linarith
  nlinarith

private lemma lzSubSeq_le_limit {p : ℝ} (hp : 1 < p) (n : ℕ) :
    lzSubSeq p n ≤ liZhouSubLimit p := by
  rw [liZhouSubLimit_def, lzSubSeq]
  have hhas := (multipliable_liZhouSubFactors hp).hasProd
  have hev : ∀ᶠ s : Finset ℕ in atTop,
      ∏ i ∈ Finset.range (n + 1), (1 + ((2 * p) ^ (i + 1))⁻¹) ≤
        ∏ i ∈ s, (1 + ((2 * p) ^ (i + 1))⁻¹) :=
    Filter.eventually_atTop.mpr ⟨Finset.range (n + 1), fun s hs ↦
      finset_prod_mono_of_one_le hs fun i _ ↦ le_add_of_nonneg_right (by positivity)⟩
  exact ge_of_tendsto hhas hev

private lemma lzSubRatio_exp_ge {p E' s : ℝ} (hp : 1 < p) (hE' : 1 ≤ E') (n : ℕ)
    (hs : lzSubSeq p (n + 1) * E' ≤ s) :
    2 / (2 * p) ^ (n + 3) ≤
      1 - Real.exp (2 * (lzSubSeq p n / lzSubSeq p (n + 1) - 1) * s) := by
  have hln_gt : 1 < lzSubSeq p n := one_lt_lzSubSeq hp n
  have hln1_pos : 0 < lzSubSeq p (n + 1) := lt_trans zero_lt_one (one_lt_lzSubSeq hp (n + 1))
  have hdiff : lzSubSeq p (n + 1) - lzSubSeq p n = lzSubSeq p n * ((2 * p) ^ (n + 2))⁻¹ := by
    rw [lzSubSeq_succ]; ring
  set x : ℝ := 2 * (1 - lzSubSeq p n / lzSubSeq p (n + 1)) * s
  have hx_eq : 2 * (lzSubSeq p n / lzSubSeq p (n + 1) - 1) * s = -x := by dsimp [x]; ring
  set y : ℝ := 2 * ((2 * p) ^ (n + 2))⁻¹
  have hy_pos : 0 < y := by positivity
  have hy_le_x : y ≤ x := by
    have h1 : 1 - lzSubSeq p n / lzSubSeq p (n + 1) =
        (lzSubSeq p (n + 1) - lzSubSeq p n) / lzSubSeq p (n + 1) := by field_simp [hln1_pos.ne']
    have h2 : lzSubSeq p (n + 1) - lzSubSeq p n ≤
        (1 - lzSubSeq p n / lzSubSeq p (n + 1)) * s := by
      rw [h1, div_mul_eq_mul_div, le_div_iff₀ hln1_pos]
      have hdiff_nn : 0 ≤ lzSubSeq p (n + 1) - lzSubSeq p n := by linarith [lzSubSeq_lt_succ hp n]
      exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right hln1_pos.le hE').trans hs) hdiff_nn
    have h3 : ((2 * p) ^ (n + 2))⁻¹ ≤ lzSubSeq p (n + 1) - lzSubSeq p n := by
      rw [hdiff]; exact le_mul_of_one_le_left (by positivity) hln_gt.le
    dsimp [x, y]; linarith
  have hstep1 : y / (1 + y) ≤ 1 - Real.exp (-x) :=
    (div_one_add_mono hy_pos.le hy_le_x).trans (one_sub_exp_neg_ge (hy_pos.le.trans hy_le_x))
  have hstep2 : 2 / (2 * p) ^ (n + 3) ≤ y / (1 + y) := by
    have h2p_pos : 0 < (2 * p) ^ (n + 2) := by positivity
    have hy_simp : y / (1 + y) = 2 / ((2 * p) ^ (n + 2) + 2) := by
      dsimp [y]; field_simp [h2p_pos.ne']
    rw [hy_simp]
    refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
    have hpow_ge : (4 : ℝ) ≤ (2 * p) ^ (n + 2) := by
      have h2p : (2 : ℝ) ≤ 2 * p := by linarith
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ (2 * p) ^ 2 := by nlinarith
        _ ≤ (2 * p) ^ (n + 2) := pow_le_pow_right₀ (by linarith) (Nat.le_add_left 2 n)
    rw [pow_succ (2 * p) (n + 2)]; nlinarith
  rw [hx_eq]; exact hstep2.trans hstep1

private lemma lzSubRatio_pow_ge_half {p : ℝ} (hp : 1 < p) (n : ℕ) :
    (1 / 2 : ℝ) ≤ (lzSubSeq p n / lzSubSeq p (n + 1)) ^ (p ^ (n + 1)) := by
  have hln_pos : 0 < lzSubSeq p n := lt_trans zero_lt_one (one_lt_lzSubSeq hp n)
  set x : ℝ := ((2 * p) ^ (n + 2))⁻¹
  have hx_pos : 0 < x := by positivity
  have hratio : lzSubSeq p n / lzSubSeq p (n + 1) = (1 + x)⁻¹ := by
    rw [lzSubSeq_succ, div_mul_eq_div_div, div_self hln_pos.ne', one_div]
  rw [hratio, Real.inv_rpow (by positivity), one_div]
  refine inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _) ?_
  rw [← Real.exp_log (Real.rpow_pos_of_pos (by positivity) _), ← Real.exp_log two_pos]
  refine Real.exp_le_exp.mpr ?_
  rw [Real.log_rpow (by positivity)]
  have hlog_le : Real.log (1 + x) ≤ x := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x); linarith
  have hprod : p ^ (n + 1) * x ≤ 1 / 4 := by
    dsimp [x]; rw [mul_inv_le_iff₀ (by positivity)]
    have hpow : (2 * p) ^ (n + 2) = 2 * p * (2 ^ (n + 1) * p ^ (n + 1)) := by
      rw [pow_succ', mul_pow]
    have h2n : (2 : ℝ) ≤ 2 ^ (n + 1) := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n + 1) := pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ (Nat.zero_le n))
    have h4 : (4 : ℝ) ≤ 2 * p * 2 ^ (n + 1) := by nlinarith
    have hpn_pos : 0 < p ^ (n + 1) := pow_pos (by linarith) _
    rw [hpow]; nlinarith
  have hmul : p ^ (n + 1) * Real.log (1 + x) ≤ p ^ (n + 1) * x :=
    mul_le_mul_of_nonneg_left hlog_le (pow_nonneg (by linarith) _)
  linarith [Real.log_two_gt_d9]

private lemma lzSub_slice_step {a p E' M₂ T C α τ : ℝ} {G : ℝ → ℝ} (n : ℕ)
    (hp : 1 < p) (hM₂ : 0 ≤ M₂) (hE'_ge1 : 1 ≤ E') (hC : 0 ≤ C) (hα : 0 ≤ α)
    (hτ : τ ∈ Ico (lzSubSeq p (n + 1) * E') T)
    (hG_cont : ContinuousOn G (Ico E' T))
    (hG2 : ∀ s ∈ Ico E' T, M₂ * ∫ r in E'..s, Real.exp (-2 * r) *
      ∫ u in E'..r, Real.exp (2 * u) * |G u| ^ p / (1 + u) ^ a ≤ G s)
    (hpt : ∀ s ∈ Icc (lzSubSeq p (n + 1) * E') τ,
      ∀ r ∈ Icc ((lzSubSeq p n / lzSubSeq p (n + 1)) * s) s,
        C * ((lzSubSeq p n / lzSubSeq p (n + 1)) * s - lzSubSeq p n * E') ^ α ≤
          |G r| ^ p / (1 + r) ^ a) :
    M₂ * C / ((2 * p) ^ (n + 3) * (α + 1)) * (lzSubSeq p n / lzSubSeq p (n + 1)) ^ α *
      (τ - lzSubSeq p (n + 1) * E') ^ (α + 1) ≤ G τ := by
  set B : ℝ := lzSubSeq p (n + 1) * E'
  set ρ : ℝ := lzSubSeq p n / lzSubSeq p (n + 1)
  have hE'_pos : 0 < E' := lt_of_lt_of_le zero_lt_one hE'_ge1
  have hln_pos : 0 < lzSubSeq p n := lt_trans zero_lt_one (one_lt_lzSubSeq hp n)
  have hln1_pos : 0 < lzSubSeq p (n + 1) := lt_trans zero_lt_one (one_lt_lzSubSeq hp (n + 1))
  have hρ_pos : 0 < ρ := div_pos hln_pos hln1_pos
  have hρ_lt1 : ρ < 1 := (div_lt_one hln1_pos).mpr (lzSubSeq_lt_succ hp n)
  have hE'B : E' ≤ B := by dsimp [B]; have := one_lt_lzSubSeq hp (n + 1); nlinarith
  have hslice := lz_double_integral_slice (by linarith : 0 < p) hM₂ hE'_pos hE'B hτ.1 hτ.2
    hG_cont hG2 (q := fun s ↦ ρ * s) (φ := fun s ↦ C * (ρ * s - lzSubSeq p n * E') ^ α)
    (fun s hs ↦ by
      have h1 : lzSubSeq p n * E' ≤ ρ * s := by
        dsimp [ρ, B] at hs ⊢
        rw [div_mul_eq_mul_div, le_div_iff₀ hln1_pos]
        nlinarith [hs.1]
      have := one_lt_lzSubSeq hp n
      nlinarith)
    (fun s hs ↦ by nlinarith [hE'B.trans hs.1])
    (continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).sub
      continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα))
    (continuousOn_const.mul continuousOn_id) hpt
  have hstep_int :
      (2 / (2 * p) ^ (n + 3)) * (C * ρ ^ α) * ∫ s in B..τ, (s - B) ^ α ≤
      ∫ s in B..τ, C * (ρ * s - lzSubSeq p n * E') ^ α * (1 - Real.exp (2 * (ρ * s - s))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on hτ.1
      ((continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).rpow_const
        fun _ _ ↦ Or.inr hα)).mono (by rw [uIcc_of_le hτ.1]) |>.intervalIntegrable)
      (((continuousOn_const.mul (((continuousOn_const.mul continuousOn_id).sub
        continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα)).mul
        (continuousOn_const.sub ((continuousOn_const.mul
          ((continuousOn_const.mul continuousOn_id).sub continuousOn_id)).rexp))).mono
        (by rw [uIcc_of_le hτ.1]) |>.intervalIntegrable) fun s hs ↦ ?_
    have hfact : ρ * s - lzSubSeq p n * E' = ρ * (s - B) := by
      dsimp [ρ, B]; field_simp [hln1_pos.ne']
    rw [hfact, Real.mul_rpow hρ_pos.le (sub_nonneg.mpr hs.1)]
    have hexp := lzSubRatio_exp_ge hp hE'_ge1 n hs.1
    have harg : 2 * (ρ * s - s) = 2 * (lzSubSeq p n / lzSubSeq p (n + 1) - 1) * s := by
      dsimp [ρ]; ring
    rw [harg]
    have hnn : 0 ≤ C * (ρ ^ α * (s - B) ^ α) :=
      mul_nonneg hC (mul_nonneg (Real.rpow_nonneg hρ_pos.le _)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.1) _))
    calc 2 / (2 * p) ^ (n + 3) * (C * ρ ^ α) * (s - B) ^ α
        = C * (ρ ^ α * (s - B) ^ α) * (2 / (2 * p) ^ (n + 3)) := by ring
      _ ≤ C * (ρ ^ α * (s - B) ^ α) *
            (1 - Real.exp (2 * (lzSubSeq p n / lzSubSeq p (n + 1) - 1) * s)) :=
          mul_le_mul_of_nonneg_left hexp hnn
  rw [integral_sub_rpow hτ.1 hα] at hstep_int
  have hcomb := (mul_le_mul_of_nonneg_left hstep_int (by positivity : 0 ≤ M₂ / 2)).trans hslice
  have hident : M₂ / 2 * (2 / (2 * p) ^ (n + 3) * (C * ρ ^ α) *
      ((τ - B) ^ (α + 1) / (α + 1))) =
      M₂ * C / ((2 * p) ^ (n + 3) * (α + 1)) * ρ ^ α * (τ - B) ^ (α + 1) := by
    have h2p : (2 * p) ^ (n + 3) ≠ 0 := by positivity
    have hα1 : α + 1 ≠ 0 := by linarith
    field_simp [h2p, hα1]
  linarith

private lemma liZhou_subcritical_le_zero {a p E' M₁ M₂ T t : ℝ} {G : ℝ → ℝ}
    (ha0 : a ≤ 0) (hp : 1 < p) (hE'_ge1 : 1 ≤ E') (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (h2lE_lt : 2 * liZhouSubLimit p * E' < t) (ht_T : t < T)
    (hlog_gt : Real.log (liZhouConst M₂ p a 0) - Real.log M₁ < (1 - a) / (p - 1) * Real.log t)
    (hG_cont : ContinuousOn G (Ico E' T))
    (hG1 : ∀ τ ∈ Ico E' T, M₁ ≤ G τ)
    (hG2 : ∀ τ ∈ Ico E' T, M₂ * ∫ s in E'..τ, Real.exp (-2 * s) *
      ∫ r in E'..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a ≤ G τ) : False := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h1a_pos : 0 < 1 - a := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  have hE'_pos : 0 < E' := lt_of_lt_of_le zero_lt_one hE'_ge1
  have ht_pos : 0 < t := lt_trans (by have := liZhouSubLimit_pos hp; positivity) h2lE_lt
  have hlE_le_half : ∀ n, lzSubSeq p n * E' ≤ t / 2 := fun n ↦ by
    have := lzSubSeq_le_limit hp n; nlinarith
  let m : ℕ → ℝ := fun n ↦ (p ^ n - 1) * (1 - a) / (p - 1)
  have hm_zero : m 0 = 0 := by simp [m]
  have hm_succ : ∀ n, m (n + 1) = m n * p + 1 - a := fun n ↦ by
    dsimp only [m]; rw [pow_succ]; field_simp [hp1_pos.ne']; ring
  have hm_nonneg : ∀ n, 0 ≤ m n := fun n ↦ by
    dsimp only [m]; have : (1 : ℝ) ≤ p ^ n := one_le_pow₀ hp.le
    exact div_nonneg (mul_nonneg (by linarith) h1a_pos.le) hp1_pos.le
  have hm_succ_pos : ∀ n, 0 < m (n + 1) := fun n ↦ by
    rw [hm_succ]; have := hm_nonneg n; nlinarith
  let K : ℕ → ℝ := Nat.rec M₁ (fun n kn ↦
    M₂ * kn ^ p / ((2 * p) ^ (n + 3) * m (n + 1)) *
      (lzSubSeq p n / lzSubSeq p (n + 1)) ^ (m n * p - a))
  have hK_zero : K 0 = M₁ := rfl
  have hK_succ : ∀ n, K (n + 1) = M₂ * (K n) ^ p / ((2 * p) ^ (n + 3) * m (n + 1)) *
      (lzSubSeq p n / lzSubSeq p (n + 1)) ^ (m n * p - a) := fun _ ↦ rfl
  have hK_pos : ∀ n, 0 < K n := fun n ↦ by
    induction n with
    | zero => exact hM₁
    | succ n ih =>
      rw [hK_succ]
      have hr_pos : 0 < lzSubSeq p n / lzSubSeq p (n + 1) :=
        div_pos (lt_trans zero_lt_one (one_lt_lzSubSeq hp n))
          (lt_trans zero_lt_one (one_lt_lzSubSeq hp (n + 1)))
      exact mul_pos (div_pos (mul_pos hM₂ (Real.rpow_pos_of_pos ih _))
        (mul_pos (pow_pos h2p_pos _) (hm_succ_pos n))) (Real.rpow_pos_of_pos hr_pos _)
  have hiter : ∀ n, ∀ τ ∈ Ico (lzSubSeq p n * E') T,
      K n * (τ - lzSubSeq p n * E') ^ (m n) ≤ G τ := fun n ↦ by
    induction n with
    | zero =>
      intro τ hτ
      rw [hK_zero, hm_zero, Real.rpow_zero, mul_one]
      exact hG1 τ ⟨by have := one_lt_lzSubSeq hp 0; nlinarith [hτ.1], hτ.2⟩
    | succ n ih =>
      intro τ hτ
      have hln_pos : 0 < lzSubSeq p n := lt_trans zero_lt_one (one_lt_lzSubSeq hp n)
      have hln1_pos : 0 < lzSubSeq p (n + 1) := lt_trans zero_lt_one (one_lt_lzSubSeq hp (n + 1))
      have hα_nn : 0 ≤ m n * p - a := by have := hm_nonneg n; nlinarith
      have hstep := lzSub_slice_step n hp hM₂.le hE'_ge1 (Real.rpow_nonneg (hK_pos n).le _)
        hα_nn hτ hG_cont hG2 fun s hs r hr ↦ by
        have h1 : lzSubSeq p n * E' ≤ (lzSubSeq p n / lzSubSeq p (n + 1)) * s := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hln1_pos]; nlinarith [hs.1]
        have hr_ge : lzSubSeq p n * E' ≤ r := h1.trans hr.1
        have hGr := ih r ⟨hr_ge, lt_of_le_of_lt (hr.2.trans hs.2) hτ.2⟩
        have hGr_pow : (K n) ^ p * (r - lzSubSeq p n * E') ^ (m n * p) ≤ |G r| ^ p := by
          have hpow := Real.rpow_le_rpow
            (mul_nonneg (hK_pos n).le (Real.rpow_nonneg (sub_nonneg.mpr hr_ge) _))
            (hGr.trans (le_abs_self _)) hp_pos.le
          rwa [Real.mul_rpow (hK_pos n).le (Real.rpow_nonneg (sub_nonneg.mpr hr_ge) _),
            ← Real.rpow_mul (sub_nonneg.mpr hr_ge)] at hpow
        have hr_pos : 0 < 1 + r := by nlinarith
        have hwt : (r - lzSubSeq p n * E') ^ (-a) ≤ ((1 + r) ^ a)⁻¹ := by
          rw [← Real.rpow_neg hr_pos.le]
          exact Real.rpow_le_rpow (sub_nonneg.mpr hr_ge) (by nlinarith) (by linarith)
        have hcomb : (r - lzSubSeq p n * E') ^ (m n * p - a) =
            (r - lzSubSeq p n * E') ^ (m n * p) * (r - lzSubSeq p n * E') ^ (-a) := by
          set d : ℝ := r - lzSubSeq p n * E'
          rcases eq_or_lt_of_le (sub_nonneg.mpr hr_ge) with h0 | hpos
          · rw [show d = 0 from h0.symm]
            rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
            · have hmp : m n * p = 0 := by have := hm_nonneg n; nlinarith
              have ha0' : -a = 0 := by linarith
              rw [show m n * p - a = 0 by linarith, hmp, ha0']; simp
            · rw [Real.zero_rpow hαpos.ne']
              by_cases hmp : m n * p = 0
              · rw [hmp, Real.rpow_zero, one_mul, Real.zero_rpow (by linarith)]
              · rw [Real.zero_rpow hmp, zero_mul]
          · rw [sub_eq_add_neg, Real.rpow_add hpos]
        have hmono : ((lzSubSeq p n / lzSubSeq p (n + 1)) * s - lzSubSeq p n * E') ^ (m n * p - a) ≤
            (r - lzSubSeq p n * E') ^ (m n * p - a) :=
          Real.rpow_le_rpow (sub_nonneg.mpr h1) (by linarith [hr.1]) hα_nn
        rw [div_eq_mul_inv]
        calc (K n) ^ p * ((lzSubSeq p n / lzSubSeq p (n + 1)) * s - lzSubSeq p n * E') ^
              (m n * p - a)
            ≤ (K n) ^ p * (r - lzSubSeq p n * E') ^ (m n * p - a) :=
              mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg (hK_pos n).le _)
          _ = ((K n) ^ p * (r - lzSubSeq p n * E') ^ (m n * p)) *
                (r - lzSubSeq p n * E') ^ (-a) := by rw [hcomb]; ring
          _ ≤ |G r| ^ p * ((1 + r) ^ a)⁻¹ :=
              mul_le_mul hGr_pow hwt (Real.rpow_nonneg (sub_nonneg.mpr hr_ge) _)
                (Real.rpow_nonneg (abs_nonneg _) _)
      have hm_eq : m n * p - a + 1 = m (n + 1) := by rw [hm_succ]; ring
      rw [hm_eq, ← hK_succ] at hstep
      exact hstep
  set M₃ : ℝ := M₂ * (p - 1) / (2 ^ ((1 - a) / (p - 1)) * (2 * p) ^ 2 * (1 - a))
  have hM₃_pos : 0 < M₃ := by positivity
  have hlogK : ∀ n, Real.log (K (n + 1)) ≥
      p * Real.log (K n) - (n + 1 : ℝ) * (2 * Real.log (2 * p)) + Real.log M₃ := fun n ↦ by
    set ρ : ℝ := lzSubSeq p n / lzSubSeq p (n + 1)
    have hln_pos : 0 < lzSubSeq p n := lt_trans zero_lt_one (one_lt_lzSubSeq hp n)
    have hln1_pos : 0 < lzSubSeq p (n + 1) := lt_trans zero_lt_one (one_lt_lzSubSeq hp (n + 1))
    have hρ_pos : 0 < ρ := div_pos hln_pos hln1_pos
    have hρ_lt1 : ρ < 1 := (div_lt_one hln1_pos).mpr (lzSubSeq_lt_succ hp n)
    have hm_le : m (n + 1) ≤ p ^ (n + 1) * ((1 - a) / (p - 1)) := by
      dsimp only [m]; rw [mul_div_assoc', sub_mul, one_mul, sub_div]
      linarith [div_pos h1a_pos hp1_pos]
    have hρ_pow : 2 ^ (-((1 - a) / (p - 1))) ≤ ρ ^ (m n * p - a) := by
      have h1 : ρ ^ (p ^ (n + 1) * ((1 - a) / (p - 1)) - 1) ≤ ρ ^ (m n * p - a) :=
        Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt1.le (by have := hm_succ n; linarith)
      have h2 : ρ ^ (p ^ (n + 1) * ((1 - a) / (p - 1))) ≤
          ρ ^ (p ^ (n + 1) * ((1 - a) / (p - 1)) - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt1.le (by linarith)
      have h3 : (1 / 2 : ℝ) ^ ((1 - a) / (p - 1)) ≤ ρ ^ (p ^ (n + 1) * ((1 - a) / (p - 1))) := by
        rw [Real.rpow_mul hρ_pos.le]
        exact Real.rpow_le_rpow (by norm_num) (lzSubRatio_pow_ge_half hp n) (by positivity)
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two] at h3
      exact h3.trans (h2.trans h1)
    have hden_le : (2 * p) ^ (n + 3) * m (n + 1) ≤
        (2 * p) ^ 2 * (2 * p) ^ (2 * (n + 1)) * ((1 - a) / (p - 1)) := by
      have hp_le : p ^ (n + 1) ≤ (2 * p) ^ (n + 1) := pow_le_pow_left₀ hp_pos.le (by linarith) _
      have hpow_eq : (2 * p) ^ (n + 3) * (2 * p) ^ (n + 1) =
          (2 * p) ^ 2 * (2 * p) ^ (2 * (n + 1)) := by rw [← pow_add, ← pow_add]; congr 1; omega
      calc (2 * p) ^ (n + 3) * m (n + 1)
          ≤ (2 * p) ^ (n + 3) * (p ^ (n + 1) * ((1 - a) / (p - 1))) :=
            mul_le_mul_of_nonneg_left hm_le (pow_nonneg h2p_pos.le _)
        _ ≤ (2 * p) ^ (n + 3) * ((2 * p) ^ (n + 1) * ((1 - a) / (p - 1))) := by gcongr
        _ = (2 * p) ^ 2 * (2 * p) ^ (2 * (n + 1)) * ((1 - a) / (p - 1)) := by
            rw [← mul_assoc, hpow_eq]
    have hK_ge : M₃ * (K n) ^ p / (2 * p) ^ (2 * (n + 1)) ≤ K (n + 1) := by
      rw [hK_succ]
      have hsub : M₃ * (K n) ^ p / (2 * p) ^ (2 * (n + 1)) =
          M₂ * (K n) ^ p / ((2 * p) ^ 2 * (2 * p) ^ (2 * (n + 1)) * ((1 - a) / (p - 1))) *
            2 ^ (-((1 - a) / (p - 1))) := by
        rw [Real.rpow_neg zero_le_two]; dsimp [M₃]
        field_simp [hp1_pos.ne', h1a_pos.ne', (Real.rpow_pos_of_pos two_pos _).ne',
          (pow_pos h2p_pos _).ne']
      rw [hsub]
      refine mul_le_mul ?_ hρ_pow (Real.rpow_nonneg zero_le_two _)
        (div_nonneg (mul_nonneg hM₂.le (Real.rpow_nonneg (hK_pos n).le _))
          (mul_nonneg (pow_nonneg h2p_pos.le _) (hm_succ_pos n).le))
      exact div_le_div_of_nonneg_left (mul_nonneg hM₂.le (Real.rpow_nonneg (hK_pos n).le _))
        (mul_pos (pow_pos h2p_pos _) (hm_succ_pos n)) hden_le
    have hlog := Real.log_le_log (div_pos (mul_pos hM₃_pos (Real.rpow_pos_of_pos (hK_pos n) _))
      (pow_pos h2p_pos _)) hK_ge
    rw [Real.log_div (mul_pos hM₃_pos (Real.rpow_pos_of_pos (hK_pos n) _)).ne'
      (pow_pos h2p_pos _).ne', Real.log_mul hM₃_pos.ne' (Real.rpow_pos_of_pos (hK_pos n) _).ne',
      Real.log_rpow (hK_pos n), Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one] at hlog
    linarith
  have hlog_bd := lz_log_seq_lower hp hlogK
  set α := 2 * Real.log (2 * p); set β := Real.log M₃
  set c₁ := α / (p - 1); set c₀ := p * α / (p - 1) ^ 2 - β / (p - 1)
  have hc₁_nn : 0 ≤ c₁ := div_nonneg (mul_nonneg zero_le_two (Real.log_pos (by linarith)).le)
    hp1_pos.le
  set γ := (Real.log M₁ - c₀) + (1 - a) / (p - 1) * (Real.log t - Real.log 2)
  have hγ_pos : 0 < γ := by
    have hlog_M : Real.log (liZhouConst M₂ p a 0) = c₀ + (1 - a) / (p - 1) * Real.log 2 := by
      rw [liZhouConst_of_le_zero ha0, pow_zero,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow h2p_pos, Real.log_rpow two_pos, Real.log_rpow h1a_pos,
        Real.log_rpow (mul_pos hM₂ hp1_pos)]
      have hlogM₃ : β = Real.log (M₂ * (p - 1)) -
          ((1 - a) / (p - 1) * Real.log 2 + 2 * Real.log (2 * p) + Real.log (1 - a)) := by
        dsimp only [β, M₃]
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) h1a_pos.ne',
          Real.log_mul (by positivity) (pow_pos h2p_pos 2).ne',
          Real.log_rpow two_pos, Real.log_pow, Nat.cast_ofNat]
      simp only [c₀, α, hlogM₃]; field_simp [hp1_pos.ne']; ring
    linarith
  refine lz_blowup_contradiction hp hγ_pos hc₁_nn
    (c₀ := c₀ - (1 - a) / (p - 1) * (Real.log t - Real.log 2)) (Gval := G t) fun n _ ↦ ?_
  have h1 : K n * (t / 2) ^ (m n) ≤ G t :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith [hlE_le_half n])
      (hm_nonneg n)) (hK_pos n).le).trans (hiter n t ⟨by linarith [hlE_le_half n], ht_T⟩)
  have hlog_comb : p ^ n * γ + n * c₁ + (c₀ - (1 - a) / (p - 1) * (Real.log t - Real.log 2)) ≤
      Real.log (K n) + m n * Real.log (t / 2) := by
    have hKn := hlog_bd n
    rw [hK_zero] at hKn
    rw [Real.log_div ht_pos.ne' two_ne_zero]
    have hlin : p ^ n * γ + n * c₁ + (c₀ - (1 - a) / (p - 1) * (Real.log t - Real.log 2)) =
        (p ^ n * (Real.log M₁ - c₀) + n * c₁ + c₀) + m n * (Real.log t - Real.log 2) := by
      dsimp only [γ, m]; field_simp [hp1_pos.ne']; ring
    linarith
  have hexp_eq : Real.exp (Real.log (K n) + m n * Real.log (t / 2)) = K n * (t / 2) ^ (m n) := by
    rw [Real.exp_add, Real.exp_log (hK_pos n), Real.rpow_def_of_pos (by positivity), mul_comm (m n)]
  exact (Real.exp_le_exp.mpr hlog_comb).trans (hexp_eq ▸ h1)

private lemma liZhou_subcritical_pos_lt_one {a p E' M₁ M₂ T t : ℝ} {G : ℝ → ℝ}
    (ha0 : 0 < a) (ha : a < 1) (hp : 1 < p) (hE'_ge1 : 1 ≤ E') (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (h2lE_lt : 2 * liZhouSubLimit p * E' < t) (ht_T : t < T)
    (hlog_gt : Real.log (liZhouConst M₂ p a 0) - Real.log M₁ < (1 - a) / (p - 1) * Real.log t)
    (hG_cont : ContinuousOn G (Ico E' T))
    (hG1 : ∀ τ ∈ Ico E' T, M₁ ≤ G τ)
    (hG2 : ∀ τ ∈ Ico E' T, M₂ * ∫ s in E'..τ, Real.exp (-2 * s) *
      ∫ r in E'..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a ≤ G τ) : False := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  have hE'_pos : 0 < E' := lt_of_lt_of_le zero_lt_one hE'_ge1
  have ht_pos : 0 < t := lt_trans (by have := liZhouSubLimit_pos hp; positivity) h2lE_lt
  have ht_ge1 : 1 ≤ t := by have := one_lt_liZhouSubLimit hp; nlinarith
  have hlE_le_half : ∀ n, lzSubSeq p n * E' ≤ t / 2 := fun n ↦ by
    have := lzSubSeq_le_limit hp n; nlinarith
  let h : ℕ → ℝ := fun n ↦ (p ^ n - 1) / (p - 1)
  let j : ℕ → ℝ := fun n ↦ a * (p ^ n - 1) / (p - 1)
  have hh_zero : h 0 = 0 := by simp [h]
  have hj_zero : j 0 = 0 := by simp [j]
  have hh_succ : ∀ n, h (n + 1) = h n * p + 1 := fun n ↦ by
    dsimp only [h]; rw [pow_succ]; field_simp [hp1_pos.ne']; ring
  have hj_succ : ∀ n, j (n + 1) = j n * p + a := fun n ↦ by
    dsimp only [j]; rw [pow_succ]; field_simp [hp1_pos.ne']; ring
  have hh_nonneg : ∀ n, 0 ≤ h n := fun n ↦ by
    dsimp only [h]; have : (1 : ℝ) ≤ p ^ n := one_le_pow₀ hp.le
    exact div_nonneg (by linarith) hp1_pos.le
  have hj_nonneg : ∀ n, 0 ≤ j n := fun n ↦ by
    dsimp only [j]; have : (1 : ℝ) ≤ p ^ n := one_le_pow₀ hp.le
    exact div_nonneg (mul_nonneg ha0.le (by linarith)) hp1_pos.le
  have hh_succ_pos : ∀ n, 0 < h (n + 1) := fun n ↦ by
    rw [hh_succ]; have := hh_nonneg n; nlinarith
  let Tn : ℕ → ℝ := Nat.rec M₁ (fun n tn ↦
    M₂ * tn ^ p / ((2 * p) ^ (n + 3) * h (n + 1)) *
      (lzSubSeq p n / lzSubSeq p (n + 1)) ^ (h n * p))
  have hT_zero : Tn 0 = M₁ := rfl
  have hT_succ : ∀ n, Tn (n + 1) = M₂ * (Tn n) ^ p / ((2 * p) ^ (n + 3) * h (n + 1)) *
      (lzSubSeq p n / lzSubSeq p (n + 1)) ^ (h n * p) := fun _ ↦ rfl
  have hT_pos : ∀ n, 0 < Tn n := fun n ↦ by
    induction n with
    | zero => exact hM₁
    | succ n ih =>
      rw [hT_succ]
      have hr_pos : 0 < lzSubSeq p n / lzSubSeq p (n + 1) :=
        div_pos (lt_trans zero_lt_one (one_lt_lzSubSeq hp n))
          (lt_trans zero_lt_one (one_lt_lzSubSeq hp (n + 1)))
      exact mul_pos (div_pos (mul_pos hM₂ (Real.rpow_pos_of_pos ih _))
        (mul_pos (pow_pos h2p_pos _) (hh_succ_pos n))) (Real.rpow_pos_of_pos hr_pos _)
  have hiter : ∀ n, ∀ τ ∈ Ico (lzSubSeq p n * E') T,
      Tn n * (τ - lzSubSeq p n * E') ^ (h n) / (1 + τ) ^ (j n) ≤ G τ := fun n ↦ by
    induction n with
    | zero =>
      intro τ hτ
      rw [hT_zero, hh_zero, hj_zero, Real.rpow_zero, Real.rpow_zero, mul_one, div_one]
      exact hG1 τ ⟨by have := one_lt_lzSubSeq hp 0; nlinarith [hτ.1], hτ.2⟩
    | succ n ih =>
      intro τ hτ
      have hln_pos : 0 < lzSubSeq p n := lt_trans zero_lt_one (one_lt_lzSubSeq hp n)
      have hln1_pos : 0 < lzSubSeq p (n + 1) := lt_trans zero_lt_one (one_lt_lzSubSeq hp (n + 1))
      have hτ1_pos : 0 < 1 + τ := by nlinarith [hτ.1]
      have hC_nn : 0 ≤ (Tn n) ^ p / (1 + τ) ^ (j (n + 1)) :=
        div_nonneg (Real.rpow_nonneg (hT_pos n).le _) (Real.rpow_pos_of_pos hτ1_pos _).le
      have hstep := lzSub_slice_step n hp hM₂.le hE'_ge1 hC_nn
        (mul_nonneg (hh_nonneg n) hp_pos.le) hτ hG_cont hG2 fun s hs r hr ↦ by
        have h1 : lzSubSeq p n * E' ≤ (lzSubSeq p n / lzSubSeq p (n + 1)) * s := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hln1_pos]; nlinarith [hs.1]
        have hr_ge : lzSubSeq p n * E' ≤ r := h1.trans hr.1
        have hr_le : r ≤ τ := hr.2.trans hs.2
        have h1r_pos : 0 < 1 + r := by nlinarith
        have hGr := ih r ⟨hr_ge, lt_of_le_of_lt hr_le hτ.2⟩
        have hGr_pow : (Tn n) ^ p * (r - lzSubSeq p n * E') ^ (h n * p) / (1 + r) ^ (j n * p) ≤
            |G r| ^ p := by
          have hpow := Real.rpow_le_rpow
            (div_nonneg (mul_nonneg (hT_pos n).le (Real.rpow_nonneg (sub_nonneg.mpr hr_ge) _))
              (Real.rpow_pos_of_pos h1r_pos _).le)
            (hGr.trans (le_abs_self _)) hp_pos.le
          rwa [Real.div_rpow (mul_nonneg (hT_pos n).le (Real.rpow_nonneg (sub_nonneg.mpr hr_ge) _))
              (Real.rpow_pos_of_pos h1r_pos _).le,
            Real.mul_rpow (hT_pos n).le (Real.rpow_nonneg (sub_nonneg.mpr hr_ge) _),
            ← Real.rpow_mul (sub_nonneg.mpr hr_ge), ← Real.rpow_mul h1r_pos.le] at hpow
        have hden_le : (1 + r) ^ (j (n + 1)) ≤ (1 + τ) ^ (j (n + 1)) :=
          Real.rpow_le_rpow h1r_pos.le (by linarith) (hj_nonneg (n + 1))
        have hmono : ((lzSubSeq p n / lzSubSeq p (n + 1)) * s - lzSubSeq p n * E') ^ (h n * p) ≤
            (r - lzSubSeq p n * E') ^ (h n * p) :=
          Real.rpow_le_rpow (sub_nonneg.mpr h1) (by linarith [hr.1])
            (mul_nonneg (hh_nonneg n) hp_pos.le)
        calc (Tn n) ^ p / (1 + τ) ^ (j (n + 1)) *
              ((lzSubSeq p n / lzSubSeq p (n + 1)) * s - lzSubSeq p n * E') ^ (h n * p)
            ≤ (Tn n) ^ p / (1 + τ) ^ (j (n + 1)) * (r - lzSubSeq p n * E') ^ (h n * p) :=
              mul_le_mul_of_nonneg_left hmono hC_nn
          _ = (Tn n) ^ p * (r - lzSubSeq p n * E') ^ (h n * p) / (1 + τ) ^ (j (n + 1)) := by ring
          _ ≤ (Tn n) ^ p * (r - lzSubSeq p n * E') ^ (h n * p) / (1 + r) ^ (j (n + 1)) :=
              div_le_div_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (hT_pos n).le _)
                (Real.rpow_nonneg (sub_nonneg.mpr hr_ge) _))
                (Real.rpow_pos_of_pos h1r_pos _) hden_le
          _ = ((Tn n) ^ p * (r - lzSubSeq p n * E') ^ (h n * p) / (1 + r) ^ (j n * p)) /
                (1 + r) ^ a := by rw [hj_succ, Real.rpow_add h1r_pos, div_mul_eq_div_div]
          _ ≤ |G r| ^ p / (1 + r) ^ a :=
              div_le_div_of_nonneg_right hGr_pow (Real.rpow_pos_of_pos h1r_pos _).le
      rw [← hh_succ] at hstep
      have hident : M₂ * ((Tn n) ^ p / (1 + τ) ^ (j (n + 1))) /
            ((2 * p) ^ (n + 3) * h (n + 1)) * (lzSubSeq p n / lzSubSeq p (n + 1)) ^ (h n * p) *
            (τ - lzSubSeq p (n + 1) * E') ^ h (n + 1) =
          Tn (n + 1) * (τ - lzSubSeq p (n + 1) * E') ^ h (n + 1) / (1 + τ) ^ (j (n + 1)) := by
        rw [hT_succ]; ring
      linarith
  set M₄ : ℝ := M₂ * (p - 1) / (2 ^ (1 / (p - 1)) * (2 * p) ^ 2)
  have hM₄_pos : 0 < M₄ := by positivity
  have hlogT : ∀ n, Real.log (Tn (n + 1)) ≥
      p * Real.log (Tn n) - (n + 1 : ℝ) * (2 * Real.log (2 * p)) + Real.log M₄ := fun n ↦ by
    set ρ : ℝ := lzSubSeq p n / lzSubSeq p (n + 1)
    have hln_pos : 0 < lzSubSeq p n := lt_trans zero_lt_one (one_lt_lzSubSeq hp n)
    have hln1_pos : 0 < lzSubSeq p (n + 1) := lt_trans zero_lt_one (one_lt_lzSubSeq hp (n + 1))
    have hρ_pos : 0 < ρ := div_pos hln_pos hln1_pos
    have hρ_lt1 : ρ < 1 := (div_lt_one hln1_pos).mpr (lzSubSeq_lt_succ hp n)
    have hh_le : h (n + 1) ≤ p ^ (n + 1) / (p - 1) := by
      dsimp only [h]; rw [sub_div]; linarith [div_pos zero_lt_one hp1_pos]
    have hρ_pow : 2 ^ (-(1 / (p - 1))) ≤ ρ ^ (h n * p) := by
      have hexp_le : h n * p ≤ p ^ (n + 1) * (1 / (p - 1)) := by
        dsimp only [h]; rw [pow_succ]; field_simp [hp1_pos.ne']; linarith
      have h1 : ρ ^ (p ^ (n + 1) * (1 / (p - 1))) ≤ ρ ^ (h n * p) :=
        Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_lt1.le hexp_le
      have h2 : (1 / 2 : ℝ) ^ (1 / (p - 1)) ≤ ρ ^ (p ^ (n + 1) * (1 / (p - 1))) := by
        rw [Real.rpow_mul hρ_pos.le]
        exact Real.rpow_le_rpow (by norm_num) (lzSubRatio_pow_ge_half hp n) (by positivity)
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two] at h2
      exact h2.trans h1
    have hden_le : (2 * p) ^ (n + 3) * h (n + 1) ≤
        (2 * p) ^ 2 * (2 * p) ^ (2 * (n + 1)) / (p - 1) := by
      have hp_le : p ^ (n + 1) ≤ (2 * p) ^ (n + 1) := pow_le_pow_left₀ hp_pos.le (by linarith) _
      have hpow_eq : (2 * p) ^ (n + 3) * (2 * p) ^ (n + 1) =
          (2 * p) ^ 2 * (2 * p) ^ (2 * (n + 1)) := by rw [← pow_add, ← pow_add]; congr 1; omega
      calc (2 * p) ^ (n + 3) * h (n + 1)
          ≤ (2 * p) ^ (n + 3) * (p ^ (n + 1) / (p - 1)) :=
            mul_le_mul_of_nonneg_left hh_le (pow_nonneg h2p_pos.le _)
        _ ≤ (2 * p) ^ (n + 3) * ((2 * p) ^ (n + 1) / (p - 1)) := by gcongr
        _ = (2 * p) ^ 2 * (2 * p) ^ (2 * (n + 1)) / (p - 1) := by rw [← mul_div_assoc, hpow_eq]
    have hT_ge : M₄ * (Tn n) ^ p / (2 * p) ^ (2 * (n + 1)) ≤ Tn (n + 1) := by
      rw [hT_succ]
      have hsub : M₄ * (Tn n) ^ p / (2 * p) ^ (2 * (n + 1)) =
          M₂ * (Tn n) ^ p / ((2 * p) ^ 2 * (2 * p) ^ (2 * (n + 1)) / (p - 1)) *
            2 ^ (-(1 / (p - 1))) := by
        rw [Real.rpow_neg zero_le_two]; dsimp [M₄]
        field_simp [hp1_pos.ne', (Real.rpow_pos_of_pos two_pos _).ne', (pow_pos h2p_pos _).ne']
      rw [hsub]
      refine mul_le_mul ?_ hρ_pow (Real.rpow_nonneg zero_le_two _)
        (div_nonneg (mul_nonneg hM₂.le (Real.rpow_nonneg (hT_pos n).le _))
          (mul_nonneg (pow_nonneg h2p_pos.le _) (hh_succ_pos n).le))
      exact div_le_div_of_nonneg_left (mul_nonneg hM₂.le (Real.rpow_nonneg (hT_pos n).le _))
        (mul_pos (pow_pos h2p_pos _) (hh_succ_pos n)) hden_le
    have hlog := Real.log_le_log (div_pos (mul_pos hM₄_pos (Real.rpow_pos_of_pos (hT_pos n) _))
      (pow_pos h2p_pos _)) hT_ge
    rw [Real.log_div (mul_pos hM₄_pos (Real.rpow_pos_of_pos (hT_pos n) _)).ne'
      (pow_pos h2p_pos _).ne', Real.log_mul hM₄_pos.ne' (Real.rpow_pos_of_pos (hT_pos n) _).ne',
      Real.log_rpow (hT_pos n), Real.log_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_add, Nat.cast_one] at hlog
    linarith
  have hlog_bd := lz_log_seq_lower hp hlogT
  set α := 2 * Real.log (2 * p); set β := Real.log M₄
  set c₁ := α / (p - 1); set c₀ := p * α / (p - 1) ^ 2 - β / (p - 1)
  have hc₁_nn : 0 ≤ c₁ := div_nonneg (mul_nonneg zero_le_two (Real.log_pos (by linarith)).le)
    hp1_pos.le
  set γ := (Real.log M₁ - c₀) + (1 - a) / (p - 1) * Real.log t - (1 + a) / (p - 1) * Real.log 2
  have hγ_pos : 0 < γ := by
    have hlog_M : Real.log (liZhouConst M₂ p a 0) = c₀ + (1 + a) / (p - 1) * Real.log 2 := by
      rw [liZhouConst_of_pos_lt_one ha0 ha, pow_zero,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow h2p_pos, Real.log_rpow two_pos, Real.log_rpow (mul_pos hM₂ hp1_pos)]
      have hlogM₄ : β = Real.log (M₂ * (p - 1)) -
          (1 / (p - 1) * Real.log 2 + 2 * Real.log (2 * p)) := by
        dsimp only [β, M₄]
        rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul (by positivity) (pow_pos h2p_pos 2).ne',
          Real.log_rpow two_pos, Real.log_pow, Nat.cast_ofNat]
      simp only [c₀, α, hlogM₄]; field_simp [hp1_pos.ne']; ring
    linarith
  refine lz_blowup_contradiction hp hγ_pos hc₁_nn
    (c₀ := c₀ - (1 - a) / (p - 1) * Real.log t + (1 + a) / (p - 1) * Real.log 2)
    (Gval := G t) fun n _ ↦ ?_
  have h1 : Tn n * (t / 2) ^ (h n) / (2 * t) ^ (j n) ≤ G t := by
    have hnum : (t / 2) ^ (h n) ≤ (t - lzSubSeq p n * E') ^ (h n) :=
      Real.rpow_le_rpow (by positivity) (by linarith [hlE_le_half n]) (hh_nonneg n)
    have hden : (1 + t) ^ (j n) ≤ (2 * t) ^ (j n) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (hj_nonneg n)
    calc Tn n * (t / 2) ^ (h n) / (2 * t) ^ (j n)
        ≤ Tn n * (t - lzSubSeq p n * E') ^ (h n) / (2 * t) ^ (j n) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum (hT_pos n).le)
            (Real.rpow_pos_of_pos (by positivity) _).le
      _ ≤ Tn n * (t - lzSubSeq p n * E') ^ (h n) / (1 + t) ^ (j n) :=
          div_le_div_of_nonneg_left (mul_nonneg (hT_pos n).le (Real.rpow_nonneg
            (by linarith [hlE_le_half n]) _)) (Real.rpow_pos_of_pos (by positivity) _) hden
      _ ≤ G t := hiter n t ⟨by linarith [hlE_le_half n], ht_T⟩
  have hlog_comb : p ^ n * γ + n * c₁ +
      (c₀ - (1 - a) / (p - 1) * Real.log t + (1 + a) / (p - 1) * Real.log 2) ≤
      Real.log (Tn n) + h n * Real.log (t / 2) - j n * Real.log (2 * t) := by
    have hTn := hlog_bd n
    rw [hT_zero] at hTn
    rw [Real.log_div ht_pos.ne' two_ne_zero, Real.log_mul two_ne_zero ht_pos.ne']
    have hlin : p ^ n * γ + n * c₁ +
        (c₀ - (1 - a) / (p - 1) * Real.log t + (1 + a) / (p - 1) * Real.log 2) =
        (p ^ n * (Real.log M₁ - c₀) + n * c₁ + c₀) +
          h n * (Real.log t - Real.log 2) - j n * (Real.log 2 + Real.log t) := by
      dsimp only [γ, h, j]; field_simp [hp1_pos.ne']; ring
    linarith
  have hexp_eq : Real.exp (Real.log (Tn n) + h n * Real.log (t / 2) - j n * Real.log (2 * t)) =
      Tn n * (t / 2) ^ (h n) / (2 * t) ^ (j n) := by
    rw [Real.exp_sub, Real.exp_add, Real.exp_log (hT_pos n),
      Real.rpow_def_of_pos (by positivity), Real.rpow_def_of_pos (by positivity)]
    ring_nf
  exact (Real.exp_le_exp.mpr hlog_comb).trans (hexp_eq ▸ h1)

/-- **Lemma 4.1** (`\label{2lem1}`, subcritical case $a < 1$, explicit index $n_0 = 0$):
upper bound on $[E, T)$ for a continuous $G$ satisfying (`\eqref{2lem11}`)–(`\eqref{2lem12}`). -/
theorem liZhou_subcritical_blowup_zero {a p E M₁ M₂ T : ℝ} {G : ℝ → ℝ}
    (ha : a < 1) (hp : 1 < p) (hE : 0 < E) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hG_cont : ContinuousOn G (Ico E T))
    (hG1 : ∀ t ∈ Ico E T, M₁ ≤ G t)
    (hG2 : ∀ t ∈ Ico E T, M₂ * ∫ s in E..t, Real.exp (-2 * s) *
      ∫ r in E..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a ≤ G t) :
    T ≤ max (2 * liZhouSubLimit p * max E 1)
      ((liZhouConst M₂ p a 0 * M₁⁻¹) ^ ((p - 1) / (1 - a))) := by
  set E' : ℝ := max E 1
  have hE'_ge1 : 1 ≤ E' := le_max_right E 1
  have hEE' : E ≤ E' := le_max_left E 1
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h1a_pos : 0 < 1 - a := by linarith
  by_contra hlt; push Not at hlt
  obtain ⟨t, ht_max, ht_T⟩ := exists_between hlt
  have h2lE_lt : 2 * liZhouSubLimit p * E' < t := (le_max_left _ _).trans_lt ht_max
  have hbd_lt : (liZhouConst M₂ p a 0 * M₁⁻¹) ^ ((p - 1) / (1 - a)) < t :=
    (le_max_right _ _).trans_lt ht_max
  have ht_pos : 0 < t := lt_trans (by have := liZhouSubLimit_pos hp; positivity) h2lE_lt
  have hconst_pos : 0 < liZhouConst M₂ p a 0 * M₁⁻¹ :=
    mul_pos (liZhouConst_pos hp hM₂) (inv_pos.mpr hM₁)
  have ht_rpow : liZhouConst M₂ p a 0 * M₁⁻¹ < t ^ ((1 - a) / (p - 1)) := by
    have h1 : ((liZhouConst M₂ p a 0 * M₁⁻¹) ^ ((p - 1) / (1 - a))) ^ ((1 - a) / (p - 1)) <
        t ^ ((1 - a) / (p - 1)) :=
      Real.rpow_lt_rpow (Real.rpow_nonneg hconst_pos.le _) hbd_lt (div_pos h1a_pos hp1_pos)
    rwa [← Real.rpow_mul hconst_pos.le,
      show (p - 1) / (1 - a) * ((1 - a) / (p - 1)) = 1 by field_simp [hp1_pos.ne', h1a_pos.ne'],
      Real.rpow_one] at h1
  have hlog_gt : Real.log (liZhouConst M₂ p a 0) - Real.log M₁ <
      (1 - a) / (p - 1) * Real.log t := by
    have h := Real.log_lt_log hconst_pos ht_rpow
    rw [Real.log_mul (liZhouConst_pos hp hM₂).ne' (inv_ne_zero hM₁.ne'), Real.log_inv,
      Real.log_rpow ht_pos] at h
    linarith
  have hG2' := hG2_mono_lower hp_pos hM₂.le hE hEE' hG_cont hG2
  have hG_cont' : ContinuousOn G (Ico E' T) := hG_cont.mono (Ico_subset_Ico_left hEE')
  have hG1' : ∀ τ ∈ Ico E' T, M₁ ≤ G τ := fun τ hτ ↦ hG1 τ ⟨hEE'.trans hτ.1, hτ.2⟩
  by_cases ha0 : a ≤ 0
  · exact liZhou_subcritical_le_zero ha0 hp hE'_ge1 hM₁ hM₂ h2lE_lt ht_T hlog_gt hG_cont' hG1' hG2'
  · exact liZhou_subcritical_pos_lt_one (not_le.mp ha0) ha hp hE'_ge1 hM₁ hM₂ h2lE_lt ht_T
      hlog_gt hG_cont' hG1' hG2'

/-- **Lemma 4.1** (`\label{2lem1}`, subcritical case $a < 1$): upper bound on the existence
interval $[E, T)$ for a continuous function $G$ satisfying (`\eqref{2lem11}`)–(`\eqref{2lem12}`). -/
theorem liZhou_subcritical_blowup {a p E M₁ M₂ T : ℝ} {G : ℝ → ℝ}
    (ha : a < 1) (hp : 1 < p) (hE : 0 < E) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hG_cont : ContinuousOn G (Ico E T))
    (hG1 : ∀ t ∈ Ico E T, M₁ ≤ G t)
    (hG2 : ∀ t ∈ Ico E T, M₂ * ∫ s in E..t, Real.exp (-2 * s) *
      ∫ r in E..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a ≤ G t) :
    ∃ n₀ : ℕ, T ≤ max (2 * liZhouSubLimit p * max E 1)
      ((liZhouConst M₂ p a n₀ * M₁⁻¹) ^ ((p - 1) / (1 - a))) :=
  ⟨0, liZhou_subcritical_blowup_zero ha hp hE hM₁ hM₂ hG_cont hG1 hG2⟩

/-! ### Critical blow-up (`a = 1`) and ODI-to-integral bridge -/

private noncomputable def lzCritSeq (n : ℕ) : ℝ := 2 - (2 : ℝ)⁻¹ ^ n

private lemma lzCritSeq_zero : lzCritSeq 0 = 1 := by simp [lzCritSeq]; norm_num

private lemma one_le_lzCritSeq (n : ℕ) : 1 ≤ lzCritSeq n := by
  dsimp only [lzCritSeq]; have h1 : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  linarith

private lemma lzCritSeq_lt_two (n : ℕ) : lzCritSeq n < 2 := by
  dsimp only [lzCritSeq]; have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ n := (by positivity); linarith

private lemma lzCritSeq_sub (n : ℕ) : lzCritSeq (n + 1) - lzCritSeq n = (2 : ℝ)⁻¹ ^ (n + 1) := by
  dsimp only [lzCritSeq]; rw [pow_succ]; ring

private lemma lzCritRatio_exp_ge {E' s : ℝ} (hE' : 1 ≤ E') (n : ℕ)
    (hs : lzCritSeq (n + 1) * E' ≤ s) :
    1 / ((2 : ℝ) ^ n + 1) ≤
      1 - Real.exp (2 * (lzCritSeq n / lzCritSeq (n + 1) - 1) * s) := by
  have hk1_pos : 0 < lzCritSeq (n + 1) := lt_of_lt_of_le zero_lt_one (one_le_lzCritSeq _)
  set x : ℝ := 2 * (1 - lzCritSeq n / lzCritSeq (n + 1)) * s
  have hx_eq : 2 * (lzCritSeq n / lzCritSeq (n + 1) - 1) * s = -x := by dsimp [x]; ring
  set y : ℝ := (2 : ℝ)⁻¹ ^ n
  have hy_pos : 0 < y := by positivity
  have hy_le_x : y ≤ x := by
    have hdiff : lzCritSeq (n + 1) - lzCritSeq n = (2 : ℝ)⁻¹ ^ (n + 1) := lzCritSeq_sub n
    have hdiff_nn : 0 ≤ lzCritSeq (n + 1) - lzCritSeq n := by rw [hdiff]; positivity
    have h1 : 1 - lzCritSeq n / lzCritSeq (n + 1) =
        (lzCritSeq (n + 1) - lzCritSeq n) / lzCritSeq (n + 1) := by field_simp [hk1_pos.ne']
    have h2 : lzCritSeq (n + 1) - lzCritSeq n ≤ (1 - lzCritSeq n / lzCritSeq (n + 1)) * s := by
      rw [h1, div_mul_eq_mul_div, le_div_iff₀ hk1_pos]
      exact mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right hk1_pos.le hE').trans hs) hdiff_nn
    have h3 : 2 * (lzCritSeq (n + 1) - lzCritSeq n) = y := by
      rw [hdiff, pow_succ']; dsimp [y]; ring
    dsimp [x]; linarith
  have hstep1 : y / (1 + y) ≤ 1 - Real.exp (-x) :=
    (div_one_add_mono hy_pos.le hy_le_x).trans (one_sub_exp_neg_ge (hy_pos.le.trans hy_le_x))
  have hy_eq : y / (1 + y) = 1 / ((2 : ℝ) ^ n + 1) := by
    dsimp [y]; rw [inv_pow]
    have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2n]
  rw [hx_eq, ← hy_eq]; exact hstep1

/-- **Lemma 4.1** (`\label{2lem1}`, critical case $a = 1$): exponential upper bound on the
existence interval $[E, T)$ for a continuous function $G$ satisfying the exponentially weighted
double integral inequality (`\eqref{2lem11}`–`\eqref{2lem12}`). -/
theorem liZhou_critical_blowup {p E M₁ M₂ T : ℝ} {G : ℝ → ℝ}
    (hp : 1 < p) (hE : 0 < E) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂)
    (hG_cont : ContinuousOn G (Ico E T))
    (hG1 : ∀ t ∈ Ico E T, M₁ ≤ G t)
    (hG2 : ∀ t ∈ Ico E T, M₂ * ∫ s in E..t, Real.exp (-2 * s) *
      ∫ r in E..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ≤ G t) :
    T ≤ max ((2 * max E 1) ^ 2) (Real.exp ((M₁⁻¹ * liZhouConst M₂ p 1 0) ^ (p - 1))) := by
  set E' : ℝ := max E 1
  have hE'_ge1 : 1 ≤ E' := le_max_right E 1
  have hE'_pos : 0 < E' := lt_of_lt_of_le zero_lt_one hE'_ge1
  have hEE' : E ≤ E' := le_max_left E 1
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  have h2p_pos : 0 < 2 * p := by linarith
  have hG2_rpow : ∀ τ ∈ Ico E T, M₂ * ∫ s in E..τ, Real.exp (-2 * s) *
      ∫ r in E..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ (1 : ℝ) ≤ G τ := by
    simpa only [Real.rpow_one] using hG2
  have hG2' := hG2_mono_lower hp_pos hM₂.le hE hEE' hG_cont hG2_rpow
  have hG_cont' : ContinuousOn G (Ico E' T) := hG_cont.mono (Ico_subset_Ico_left hEE')
  have hG1' : ∀ τ ∈ Ico E' T, M₁ ≤ G τ := fun τ hτ ↦ hG1 τ ⟨hEE'.trans hτ.1, hτ.2⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨t, ht_max, ht_T⟩ := exists_between hlt
  have ht_sq : (2 * E') ^ 2 < t := (le_max_left _ _).trans_lt ht_max
  have ht_exp : Real.exp ((M₁⁻¹ * liZhouConst M₂ p 1 0) ^ (p - 1)) < t :=
    (le_max_right _ _).trans_lt ht_max
  have ht_gt1 : 1 < t := by nlinarith
  have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt1
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht_gt1
  let q : ℕ → ℝ := fun n ↦ (p ^ n - 1) / (p - 1)
  have hq_zero : q 0 = 0 := by simp [q]
  have hq_succ : ∀ n, q (n + 1) = q n * p + 1 := fun n ↦ by
    dsimp only [q]; rw [pow_succ]; field_simp [hp1_pos.ne']; ring
  have hq_nonneg : ∀ n, 0 ≤ q n := fun n ↦ by
    dsimp only [q]; have : (1 : ℝ) ≤ p ^ n := one_le_pow₀ hp.le
    exact div_nonneg (by linarith) hp1_pos.le
  have hq_succ_pos : ∀ n, 0 < q (n + 1) := fun n ↦ by
    rw [hq_succ]; have := hq_nonneg n; nlinarith
  let L : ℕ → ℝ := Nat.rec M₁ (fun n ln ↦
    M₂ * ln ^ p / (4 * ((2 : ℝ) ^ n + 1) * q (n + 1)))
  have hL_zero : L 0 = M₁ := rfl
  have hL_succ : ∀ n, L (n + 1) = M₂ * (L n) ^ p / (4 * ((2 : ℝ) ^ n + 1) * q (n + 1)) :=
    fun _ ↦ rfl
  have hL_pos : ∀ n, 0 < L n := fun n ↦ by
    induction n with
    | zero => exact hM₁
    | succ n ih =>
      rw [hL_succ]
      exact div_pos (mul_pos hM₂ (Real.rpow_pos_of_pos ih _))
        (mul_pos (by positivity) (hq_succ_pos n))
  have hiter : ∀ n, ∀ τ ∈ Ico (lzCritSeq n * E') T,
      L n * (Real.log (τ / (lzCritSeq n * E'))) ^ (q n) ≤ G τ := fun n ↦ by
    induction n with
    | zero =>
      intro τ hτ
      rw [hL_zero, hq_zero, Real.rpow_zero, mul_one]
      exact hG1' τ ⟨by rw [lzCritSeq_zero, one_mul] at hτ; exact hτ.1, hτ.2⟩
    | succ n ih =>
      intro τ hτ
      set B : ℝ := lzCritSeq (n + 1) * E'
      set A : ℝ := lzCritSeq n * E'
      set ρ : ℝ := lzCritSeq n / lzCritSeq (n + 1)
      have hk_pos : 0 < lzCritSeq n := lt_of_lt_of_le zero_lt_one (one_le_lzCritSeq n)
      have hk1_pos : 0 < lzCritSeq (n + 1) := lt_of_lt_of_le zero_lt_one (one_le_lzCritSeq _)
      have hA_pos : 0 < A := mul_pos hk_pos hE'_pos
      have hB_pos : 0 < B := mul_pos hk1_pos hE'_pos
      have hE'B : E' ≤ B := by dsimp [B]; have := one_le_lzCritSeq (n + 1); nlinarith
      have hρ_le1 : ρ ≤ 1 := by
        dsimp [ρ]; rw [div_le_one hk1_pos]; linarith [lzCritSeq_sub n,
          show (0 : ℝ) < (2 : ℝ)⁻¹ ^ (n + 1) by positivity]
      have hα_nn : 0 ≤ q n * p := mul_nonneg (hq_nonneg n) hp_pos.le
      have hlog_cont : ContinuousOn (fun s ↦ Real.log (s / B)) (Icc B τ) :=
        (continuousOn_id.div_const B).log fun s hs ↦
          (div_pos (lt_of_lt_of_le hB_pos hs.1) hB_pos).ne'
      have hφ_cont : ContinuousOn
          (fun s ↦ (L n) ^ p / 2 * ((Real.log (s / B)) ^ (q n * p) / s)) (Icc B τ) := by
        refine continuousOn_const.mul ?_
        rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
        · simp only [← hα0, Real.rpow_zero]
          exact continuousOn_const.div continuousOn_id fun s hs ↦ (lt_of_lt_of_le hB_pos hs.1).ne'
        · exact (hlog_cont.rpow_const fun _ _ ↦ Or.inr hα_pos.le).div continuousOn_id
            fun s hs ↦ (lt_of_lt_of_le hB_pos hs.1).ne'
      have hslice := lz_double_integral_slice hp_pos hM₂.le hE'_pos hE'B hτ.1 hτ.2 hG_cont' hG2'
        (q := fun s ↦ ρ * s)
        (φ := fun s ↦ (L n) ^ p / 2 * ((Real.log (s / B)) ^ (q n * p) / s))
        (fun s hs ↦ by
          have h1 : A ≤ ρ * s := by
            dsimp [A, ρ, B] at hs ⊢
            rw [div_mul_eq_mul_div, le_div_iff₀ hk1_pos]
            nlinarith [hs.1]
          have := one_le_lzCritSeq n
          dsimp [A] at h1; nlinarith)
        (fun s hs ↦ by nlinarith [hE'B.trans hs.1])
        hφ_cont (continuousOn_const.mul continuousOn_id)
        (fun s hs r hr ↦ by
          have hs_pos : 0 < s := lt_of_lt_of_le hB_pos hs.1
          have h1s : 1 ≤ s := hE'_ge1.trans (hE'B.trans hs.1)
          have hρs_eq : ρ * s / A = s / B := by
            dsimp [ρ, A, B]; field_simp [hk_pos.ne', hk1_pos.ne', hE'_pos.ne']
          have hr_ge : A ≤ r := by
            have h1 : 1 ≤ ρ * s / A := by rw [hρs_eq, one_le_div hB_pos]; exact hs.1
            exact ((one_le_div hA_pos).mp h1).trans hr.1
          have hr_mem : r ∈ Ico A T := ⟨hr_ge, lt_of_le_of_lt (hr.2.trans hs.2) hτ.2⟩
          have hlog_le : Real.log (s / B) ≤ Real.log (r / A) := by
            refine Real.log_le_log (div_pos hs_pos hB_pos) ?_
            rw [← hρs_eq]
            exact div_le_div_of_nonneg_right hr.1 hA_pos.le
          have hlog_nn : 0 ≤ Real.log (s / B) :=
            Real.log_nonneg ((one_le_div hB_pos).mpr hs.1)
          have hGr := ih r hr_mem
          have hGr_nn : 0 ≤ L n * (Real.log (r / A)) ^ (q n) :=
            mul_nonneg (hL_pos n).le (Real.rpow_nonneg (hlog_nn.trans hlog_le) _)
          have hGr_pow : (L n) ^ p * (Real.log (s / B)) ^ (q n * p) ≤ |G r| ^ p := by
            have h1 : (L n * (Real.log (r / A)) ^ (q n)) ^ p ≤ |G r| ^ p :=
              Real.rpow_le_rpow hGr_nn (hGr.trans (le_abs_self _)) hp_pos.le
            rw [Real.mul_rpow (hL_pos n).le (Real.rpow_nonneg (hlog_nn.trans hlog_le) _),
              ← Real.rpow_mul (hlog_nn.trans hlog_le)] at h1
            have h2 : (Real.log (s / B)) ^ (q n * p) ≤ (Real.log (r / A)) ^ (q n * p) :=
              Real.rpow_le_rpow hlog_nn hlog_le hα_nn
            exact (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg (hL_pos n).le _)).trans h1
          have hden : 1 + r ≤ 2 * s := by linarith [hr.2]
          rw [Real.rpow_one]
          calc (L n) ^ p / 2 * ((Real.log (s / B)) ^ (q n * p) / s)
              = (L n) ^ p * (Real.log (s / B)) ^ (q n * p) / (2 * s) := by ring
            _ ≤ |G r| ^ p / (2 * s) :=
                div_le_div_of_nonneg_right hGr_pow (by positivity)
            _ ≤ |G r| ^ p / (1 + r) :=
                div_le_div_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
                  (by linarith [hA_pos, hr_ge]) hden)
      have hstep_int :
          ((L n) ^ p / (2 * ((2 : ℝ) ^ n + 1))) *
            ∫ s in B..τ, (Real.log (s / B)) ^ (q n * p) / s ≤
          ∫ s in B..τ, (L n) ^ p / 2 * ((Real.log (s / B)) ^ (q n * p) / s) *
            (1 - Real.exp (2 * (ρ * s - s))) := by
        rw [← intervalIntegral.integral_const_mul]
        have hcont_rhs : ContinuousOn
            (fun s ↦ (L n) ^ p / 2 * ((Real.log (s / B)) ^ (q n * p) / s) *
              (1 - Real.exp (2 * (ρ * s - s)))) (Icc B τ) :=
          hφ_cont.mul (continuousOn_const.sub ((continuousOn_const.mul
            ((continuousOn_const.mul continuousOn_id).sub continuousOn_id)).rexp))
        have hcont_lhs : ContinuousOn
            (fun s ↦ (L n) ^ p / (2 * ((2 : ℝ) ^ n + 1)) *
              ((Real.log (s / B)) ^ (q n * p) / s)) (Icc B τ) := by
          refine continuousOn_const.mul ?_
          rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
          · simp only [← hα0, Real.rpow_zero]
            exact continuousOn_const.div continuousOn_id fun s hs ↦ (lt_of_lt_of_le hB_pos hs.1).ne'
          · exact (hlog_cont.rpow_const fun _ _ ↦ Or.inr hα_pos.le).div continuousOn_id
              fun s hs ↦ (lt_of_lt_of_le hB_pos hs.1).ne'
        refine intervalIntegral.integral_mono_on hτ.1
          ((hcont_lhs.mono (by rw [uIcc_of_le hτ.1])).intervalIntegrable)
          ((hcont_rhs.mono (by rw [uIcc_of_le hτ.1])).intervalIntegrable) fun s hs ↦ ?_
        have hexp := lzCritRatio_exp_ge hE'_ge1 n hs.1
        have harg : 2 * (ρ * s - s) = 2 * (lzCritSeq n / lzCritSeq (n + 1) - 1) * s := by
          dsimp [ρ]; ring
        rw [harg]
        have hnn : 0 ≤ (L n) ^ p / 2 * ((Real.log (s / B)) ^ (q n * p) / s) :=
          mul_nonneg (div_nonneg (Real.rpow_nonneg (hL_pos n).le _) zero_le_two) (div_nonneg
            (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hB_pos).mpr hs.1)) _)
            (lt_of_lt_of_le hB_pos hs.1).le)
        calc (L n) ^ p / (2 * ((2 : ℝ) ^ n + 1)) * ((Real.log (s / B)) ^ (q n * p) / s)
            = (L n) ^ p / 2 * ((Real.log (s / B)) ^ (q n * p) / s) * (1 / ((2 : ℝ) ^ n + 1)) := by
              have h2n1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
              field_simp [h2n1]
          _ ≤ (L n) ^ p / 2 * ((Real.log (s / B)) ^ (q n * p) / s) *
                (1 - Real.exp (2 * (lzCritSeq n / lzCritSeq (n + 1) - 1) * s)) :=
              mul_le_mul_of_nonneg_left hexp hnn
      rw [integral_log_div_rpow_div hB_pos hτ.1 hα_nn, ← hq_succ] at hstep_int
      have hcomb := (mul_le_mul_of_nonneg_left hstep_int (by positivity : 0 ≤ M₂ / 2)).trans hslice
      have hident : M₂ / 2 * ((L n) ^ p / (2 * ((2 : ℝ) ^ n + 1)) *
          ((Real.log (τ / B)) ^ q (n + 1) / q (n + 1))) =
          L (n + 1) * (Real.log (τ / B)) ^ q (n + 1) := by
        rw [hL_succ]
        have h2n1 : (2 : ℝ) ^ n + 1 ≠ 0 := by positivity
        field_simp [h2n1, (hq_succ_pos n).ne']; ring
      linarith
  set M₅ : ℝ := 4 / (M₂ * (p - 1))
  have hM₅_pos : 0 < M₅ := by positivity
  have hlogL : ∀ n, Real.log (L (n + 1)) ≥
      p * Real.log (L n) - (n + 1 : ℝ) * Real.log (2 * p) + (-Real.log M₅) := fun n ↦ by
    have h2n_le : (2 : ℝ) ^ n + 1 ≤ (2 : ℝ) ^ (n + 1) := by
      rw [pow_succ]; have : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num); linarith
    have hq_le : q (n + 1) ≤ p ^ (n + 1) / (p - 1) := by
      dsimp only [q]; rw [sub_div]; linarith [div_pos zero_lt_one hp1_pos]
    have hden_le : 4 * ((2 : ℝ) ^ n + 1) * q (n + 1) ≤ 4 / (p - 1) * (2 * p) ^ (n + 1) := by
      rw [mul_pow]
      have h1 : 4 * ((2 : ℝ) ^ n + 1) * q (n + 1) ≤
          4 * (2 : ℝ) ^ (n + 1) * (p ^ (n + 1) / (p - 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2n_le (by norm_num)) hq_le (hq_succ_pos n).le
          (by positivity)
      linarith [show 4 * (2 : ℝ) ^ (n + 1) * (p ^ (n + 1) / (p - 1)) =
        4 / (p - 1) * ((2 : ℝ) ^ (n + 1) * p ^ (n + 1)) by ring]
    have hL_ge : (L n) ^ p / (M₅ * (2 * p) ^ (n + 1)) ≤ L (n + 1) := by
      rw [hL_succ]
      have hsub : (L n) ^ p / (M₅ * (2 * p) ^ (n + 1)) =
          M₂ * (L n) ^ p / (4 / (p - 1) * (2 * p) ^ (n + 1)) := by
        dsimp [M₅]; field_simp [hM₂.ne', hp1_pos.ne', (pow_pos h2p_pos _).ne']
      rw [hsub]
      exact div_le_div_of_nonneg_left (mul_nonneg hM₂.le (Real.rpow_nonneg (hL_pos n).le _))
        (mul_pos (by positivity) (hq_succ_pos n)) hden_le
    have hLp : 0 < (L n) ^ p := Real.rpow_pos_of_pos (hL_pos n) _
    have hlog := Real.log_le_log (div_pos hLp (mul_pos hM₅_pos (pow_pos h2p_pos _))) hL_ge
    rw [Real.log_div hLp.ne' (mul_pos hM₅_pos (pow_pos h2p_pos _)).ne',
      Real.log_mul hM₅_pos.ne' (pow_pos h2p_pos _).ne',
      Real.log_rpow (hL_pos n), Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    linarith
  have hlog_bd := lz_log_seq_lower hp hlogL
  set α := Real.log (2 * p)
  set β := -Real.log M₅
  set c₁ := α / (p - 1)
  set c₀ := p * α / (p - 1) ^ 2 - β / (p - 1)
  have hc₁_nn : 0 ≤ c₁ := div_nonneg (Real.log_pos (by linarith)).le hp1_pos.le
  set γ := (Real.log M₁ - c₀) + 1 / (p - 1) * (Real.log (Real.log t) - Real.log 2)
  have hγ_pos : 0 < γ := by
    have hM_pos : 0 < M₁⁻¹ * liZhouConst M₂ p 1 0 :=
      mul_pos (inv_pos.mpr hM₁) (liZhouConst_pos hp hM₂)
    have hlog_t_gt : (M₁⁻¹ * liZhouConst M₂ p 1 0) ^ (p - 1) < Real.log t := by
      have h := Real.log_lt_log (Real.exp_pos _) ht_exp; rwa [Real.log_exp] at h
    have hlog_log_t : Real.log (liZhouConst M₂ p 1 0) - Real.log M₁ <
        1 / (p - 1) * Real.log (Real.log t) := by
      have h := Real.log_lt_log (Real.rpow_pos_of_pos hM_pos _) hlog_t_gt
      rw [Real.log_rpow hM_pos,
        Real.log_mul (inv_ne_zero hM₁.ne') (liZhouConst_pos hp hM₂).ne', Real.log_inv] at h
      have hdiv := (div_lt_div_iff_of_pos_right hp1_pos).mpr h
      rw [mul_div_cancel_left₀ _ hp1_pos.ne'] at hdiv
      linarith [show Real.log (Real.log t) / (p - 1) = 1 / (p - 1) * Real.log (Real.log t) by ring]
    have hlog_M : Real.log (liZhouConst M₂ p 1 0) = c₀ + 1 / (p - 1) * Real.log 2 := by
      rw [liZhouConst_of_eq_one, Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_rpow two_pos, Real.log_rpow hp_pos, Real.log_rpow hM₅_pos]
      have hlog2p : α = Real.log 2 + Real.log p := Real.log_mul two_ne_zero hp_pos.ne'
      simp only [c₀, β, hlog2p, M₅]; field_simp [hp1_pos.ne']; ring
    linarith
  refine lz_blowup_contradiction hp hγ_pos hc₁_nn
    (c₀ := c₀ - 1 / (p - 1) * (Real.log (Real.log t) - Real.log 2)) (Gval := G t) fun n _ ↦ ?_
  have hkE_pos : 0 < lzCritSeq n * E' :=
    mul_pos (lt_of_lt_of_le zero_lt_one (one_le_lzCritSeq n)) hE'_pos
  have hkE_lt : lzCritSeq n * E' < 2 * E' := by have := lzCritSeq_lt_two n; nlinarith
  have ht_mem : t ∈ Ico (lzCritSeq n * E') T := ⟨by nlinarith, ht_T⟩
  have hhalf_log : Real.log t / 2 ≤ Real.log (t / (lzCritSeq n * E')) := by
    have hsq : t ≤ (t / (lzCritSeq n * E')) ^ 2 := by
      rw [div_pow, le_div_iff₀ (sq_pos_of_pos hkE_pos)]
      have h1 : (lzCritSeq n * E') ^ 2 ≤ (2 * E') ^ 2 := by nlinarith
      nlinarith
    have hlog := Real.log_le_log ht_pos hsq
    rw [Real.log_pow, Nat.cast_ofNat] at hlog; linarith
  have h1 : L n * (Real.log t / 2) ^ (q n) ≤ G t :=
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhalf_log (hq_nonneg n))
      (hL_pos n).le).trans (hiter n t ht_mem)
  have hlog_comb : p ^ n * γ + n * c₁ + (c₀ - 1 / (p - 1) * (Real.log (Real.log t) - Real.log 2)) ≤
      Real.log (L n) + q n * Real.log (Real.log t / 2) := by
    have hLn := hlog_bd n; rw [hL_zero] at hLn; rw [Real.log_div hlogt_pos.ne' two_ne_zero]
    have hlin : p ^ n * γ + n * c₁ + (c₀ - 1 / (p - 1) * (Real.log (Real.log t) - Real.log 2)) =
        (p ^ n * (Real.log M₁ - c₀) + n * c₁ + c₀) +
          q n * (Real.log (Real.log t) - Real.log 2) := by
      dsimp only [γ, q]; field_simp [hp1_pos.ne']; ring
    linarith
  have hexp_eq : Real.exp (Real.log (L n) + q n * Real.log (Real.log t / 2)) =
      L n * (Real.log t / 2) ^ (q n) := by
    rw [Real.exp_add, Real.exp_log (hL_pos n), Real.rpow_def_of_pos (by positivity), mul_comm (q n)]
  exact (Real.exp_le_exp.mpr hlog_comb).trans (hexp_eq ▸ h1)

/-- **Remark 4.1** (`\label{rem:Li-Zhou}`, `\label{Gt}` to `\label{2lem12}`): integrating the
second-order differential inequality $G''(t) + 2 G'(t) \ge M_6 |G(t)|^p / (1 + t)^a$ on $(0, T)$
yields the exponentially weighted double integral lower bound for $G(t)$ on $[0, T)$. -/
theorem liZhou_integral_of_odi {a p M₆ T : ℝ} {G G' G'' : ℝ → ℝ}
    (hp : 0 < p) (hG_cont : ContinuousOn G (Ico 0 T)) (hG'_cont : ContinuousOn G' (Ico 0 T))
    (hG''_cont : ContinuousOn G'' (Ico 0 T))
    (hG_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt G (G' t) t)
    (hG'_deriv : ∀ t ∈ Ioo 0 T, HasDerivAt G' (G'' t) t)
    (hodi : ∀ t ∈ Ioo 0 T, M₆ * |G t| ^ p / (1 + t) ^ a ≤ G'' t + 2 * G' t) :
    ∀ t ∈ Ico 0 T,
      G 0 + ((1 - Real.exp (-2 * t)) / 2) * G' 0 +
        M₆ * ∫ s in (0 : ℝ)..t, Real.exp (-2 * s) *
          ∫ r in (0 : ℝ)..s, Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a ≤ G t := by
  intro t ht
  let f : ℝ → ℝ := fun r ↦ Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    refine ((continuous_const.mul continuous_id).rexp.continuousOn.mul ?_).div ?_ ?_
    · exact (hG_cont.mono (Icc_subset_Ico_right ht.2)).abs.rpow_const fun _ _ ↦ Or.inr hp.le
    · exact (continuousOn_const.add continuousOn_id).rpow_const fun r hr ↦
        Or.inl (show (1 : ℝ) + r ≠ 0 by linarith [hr.1])
    · intro r hr; exact (Real.rpow_pos_of_pos (by linarith [hr.1]) _).ne'
  have hf_int : ∀ s ∈ Icc 0 t, IntervalIntegrable f volume 0 s := fun s hs ↦
    (hf_cont.mono (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc_right hs.2)).intervalIntegrable
  have hstep1 : ∀ s ∈ Icc 0 t,
      Real.exp (-2 * s) * G' 0 + M₆ * (Real.exp (-2 * s) * ∫ r in (0 : ℝ)..s, f r) ≤ G' s := by
    intro s hs
    have hcont_w : ContinuousOn (fun r ↦ Real.exp (2 * r) * G' r) (Icc 0 s) :=
      (continuous_const.mul continuous_id).rexp.continuousOn.mul
        (hG'_cont.mono (Icc_subset_Ico_right (hs.2.trans_lt ht.2)))
    have hderiv_w : ∀ r ∈ Ioo 0 s,
        HasDerivAt (fun τ ↦ Real.exp (2 * τ) * G' τ)
          (Real.exp (2 * r) * (G'' r + 2 * G' r)) r := fun r hr ↦ by
      have hrT : r ∈ Ioo 0 T := ⟨hr.1, hr.2.trans (hs.2.trans_lt ht.2)⟩
      have hd1 : HasDerivAt (fun τ ↦ Real.exp (2 * τ)) (Real.exp (2 * r) * 2) r :=
        ((Real.hasDerivAt_exp (2 * r)).comp r ((hasDerivAt_id r).const_mul 2)).congr_deriv (by ring)
      exact (hd1.mul (hG'_deriv r hrT)).congr_deriv (by ring)
    have hrhs_cont : ContinuousOn (fun r ↦ Real.exp (2 * r) * (G'' r + 2 * G' r)) (Icc 0 s) :=
      (continuous_const.mul continuous_id).rexp.continuousOn.mul
        ((hG''_cont.mono (Icc_subset_Ico_right (hs.2.trans_lt ht.2))).add
          (continuousOn_const.mul (hG'_cont.mono (Icc_subset_Ico_right (hs.2.trans_lt ht.2)))))
    have hftc1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hcont_w hderiv_w
      ((hrhs_cont.mono (by rw [uIcc_of_le hs.1])).intervalIntegrable)
    simp only [mul_zero, Real.exp_zero, one_mul] at hftc1
    have hmono1 : ∫ r in (0 : ℝ)..s, M₆ * f r ≤
        ∫ r in (0 : ℝ)..s, Real.exp (2 * r) * (G'' r + 2 * G' r) := by
      refine intervalIntegral.integral_mono_ae_restrict hs.1
        ((hf_int s hs).const_mul M₆)
        ((hrhs_cont.mono (by rw [uIcc_of_le hs.1])).intervalIntegrable) ?_
      have hne0 : ∀ᵐ r ∂volume, r ≠ (0 : ℝ) := by rw [ae_iff]; simp [measure_singleton]
      have hnes : ∀ᵐ r ∂volume, r ≠ s := by rw [ae_iff]; simp [measure_singleton]
      filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne0,
        ae_restrict_of_ae hnes] with r hr hr0 hrs
      have hrT : r ∈ Ioo 0 T :=
        ⟨lt_of_le_of_ne hr.1 hr0.symm, (lt_of_le_of_ne hr.2 hrs).trans (hs.2.trans_lt ht.2)⟩
      have h1 := mul_le_mul_of_nonneg_left (hodi r hrT) (Real.exp_pos (2 * r)).le
      dsimp only [f]
      linarith [show M₆ * (Real.exp (2 * r) * |G r| ^ p / (1 + r) ^ a) =
        Real.exp (2 * r) * (M₆ * |G r| ^ p / (1 + r) ^ a) by ring]
    rw [intervalIntegral.integral_const_mul, hftc1] at hmono1
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      G' 0 + M₆ * ∫ r in (0 : ℝ)..s, f r ≤ Real.exp (2 * s) * G' s) (Real.exp_pos (-2 * s)).le
    have hcancel : Real.exp (-2 * s) * (Real.exp (2 * s) * G' s) = G' s := by
      rw [← mul_assoc, ← Real.exp_add]; ring_nf; simp
    linarith
  have hprim : ContinuousOn (fun s ↦ Real.exp (-2 * s) * ∫ r in (0 : ℝ)..s, f r) (Icc 0 t) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := 0) (b := t)
      (by rw [uIcc_of_le ht.1]; exact hf_cont.integrableOn_Icc (μ := volume))
    rw [uIcc_of_le ht.1] at h1
    exact (continuous_const.mul continuous_id).rexp.continuousOn.mul h1
  have hint1 : IntervalIntegrable (fun s ↦ Real.exp (-2 * s) * G' 0) volume 0 t :=
    ((continuous_const.mul continuous_id).rexp.mul continuous_const).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s ↦ M₆ * (Real.exp (-2 * s) * ∫ r in (0 : ℝ)..s, f r))
      volume 0 t := ((hprim.mono (by rw [uIcc_of_le ht.1])).intervalIntegrable).const_mul M₆
  have hG'_int : IntervalIntegrable G' volume 0 t :=
    ((hG'_cont.mono (Icc_subset_Ico_right ht.2)).mono (by rw [uIcc_of_le ht.1])).intervalIntegrable
  have hmono2 := intervalIntegral.integral_mono_on ht.1 (hint1.add hint2) hG'_int hstep1
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hG_cont.mono (Icc_subset_Ico_right ht.2))
    (fun s hs ↦ hG_deriv s ⟨hs.1, hs.2.trans ht.2⟩) hG'_int
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_exp_neg_two_sub, mul_zero, Real.exp_zero,
    hftc2] at hmono2
  linarith

end Papers.arxiv_2605_07310
