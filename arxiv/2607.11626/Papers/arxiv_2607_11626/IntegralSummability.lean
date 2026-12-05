module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenye Li, Ke Wei, "On the Policy
   Convergence of Policy Mirror Descent Methods", arXiv:2607.11626v1,
   https://arxiv.org/abs/2607.11626. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_11626.MonotoneInverses
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Integral Summability Criterion for Inverse Boundary Profiles

Section 3 and Section 5.3 of Li & Wei (*On the Policy Convergence of Policy Mirror Descent
Methods*, `arXiv:2607.11626v1`): the integral discrimination criterion (Lemma 3.3) showing that a
nonnegative, continuous, strictly decreasing function $f$ on $(0, \epsilon]$ with improper integral
$\int_0^\epsilon f(x)\,dx < \infty$ yields $\sum_{k \ge 0} f^{-1}(c_0 + c_1 k) < \infty$,
together with its direct instantiations for $\varphi^{-1}$ and $\chi^{-1}$ when $0$ or $1$ lies on
the boundary of $\mathrm{dom}\,\psi$.

## Main declarations

- `summable_strictAntiInv_linear_of_improper_integral`: general integral discrimination criterion
  (Lemma 3.3).
- `summable_phiInv_linear`: summability of $\sum_{k \ge 0} \varphi^{-1}(c_0 + c_1 k)$ whenever
  $0 \notin \mathrm{int}(\mathrm{dom}\,\psi)$ and $c_1 > 0$.
- `summable_chiInv_linear`: summability of $\sum_{k \ge 0} \chi^{-1}(c_0 + c_1 k)$ whenever
  $1 \notin \mathrm{int}(\mathrm{dom}\,\psi)$ and $c_1 > 0$.

## Source correspondence

- `main.tex`:
  - `\label{lem:integral-discrimination}` (lines 587–597, 2040–2061):
    `summable_strictAntiInv_linear_of_improper_integral`.
  - Section 4.3 (lines 1217–1224): `summable_phiInv_linear`.
  - Section 4.5 (lines 1344–1349) & Section 4.10 (lines 1668–1676): `summable_chiInv_linear`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology MeasureTheory
open scoped BigOperators

namespace Papers.arxiv_2607_11626

/-! ### Integral Summability Criterion (Lemma 3.3) -/

section IntegralSummability

private lemma abel_sum_identity (c₀ c₁ : ℝ) (x : ℕ → ℝ) (N : ℕ) :
    (c₀ + c₁ * ((N : ℝ) + 1)) * x (N + 1) +
        ∑ k ∈ Finset.range (N + 1), (c₀ + c₁ * (k : ℝ)) * (x k - x (k + 1)) =
      c₀ * x 0 + c₁ * ∑ k ∈ Finset.range (N + 1), x (k + 1) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Finset.sum_range_one, mul_zero, add_zero]
    ring
  | succ N ih =>
    nth_rw 1 [Finset.sum_range_succ]
    nth_rw 2 [Finset.sum_range_succ]
    have ih' : ∑ k ∈ Finset.range (N + 1), (c₀ + c₁ * (k : ℝ)) * (x k - x (k + 1)) =
        c₀ * x 0 + c₁ * ∑ k ∈ Finset.range (N + 1), x (k + 1) -
          (c₀ + c₁ * ((N : ℝ) + 1)) * x (N + 1) := by linarith [ih]
    rw [ih']
    push_cast
    ring

private lemma sum_integral_descending_Ico {f : ℝ → ℝ} {ε : ℝ}
    (hf_cont : ContinuousOn f (Set.Ioc (0 : ℝ) ε)) {x : ℕ → ℝ}
    (hx_pos : ∀ k, 0 < x k) (hx_le : ∀ k, x k ≤ ε) (hx_anti : ∀ k, x (k + 1) ≤ x k) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), ∫ u in x (k + 1)..x k, f u = ∫ u in x (N + 1)..x 0, f u := by
  have hint : ∀ k ∈ Set.Ico 0 (N + 1), IntervalIntegrable f volume (x k) (x (k + 1)) := by
    intro k _
    refine (hf_cont.mono ?_).intervalIntegrable
    intro u hu
    rw [Set.uIcc_of_ge (hx_anti k)] at hu
    exact ⟨lt_of_lt_of_le (hx_pos (k + 1)) hu.1, hu.2.trans (hx_le k)⟩
  have hsum := intervalIntegral.sum_integral_adjacent_intervals_Ico (Nat.zero_le (N + 1)) hint
  rw [Nat.Ico_zero_eq_range] at hsum
  have hneg : ∑ k ∈ Finset.range (N + 1), ∫ u in x (k + 1)..x k, f u =
      -(∑ k ∈ Finset.range (N + 1), ∫ u in x k..x (k + 1), f u) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact intervalIntegral.integral_symm (x k) (x (k + 1))
  rw [hneg, hsum, intervalIntegral.integral_symm, neg_neg]

private lemma intervalIntegral_le_limit_of_nonneg {ε : ℝ}
    {f : ℝ → ℝ} (hf_nonneg : ∀ x ∈ Set.Ioc (0 : ℝ) ε, 0 ≤ f x)
    (hf_cont : ContinuousOn f (Set.Ioc (0 : ℝ) ε))
    {L : ℝ} (hlim : Tendsto (fun t ↦ ∫ x in t..ε, f x) (𝓝[>] 0) (𝓝 L))
    {t : ℝ} (ht0 : 0 < t) (htε : t ≤ ε) :
    ∫ x in t..ε, f x ≤ L := by
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT ht0] with s hs
  have hs0 : 0 < s := hs.1
  have hst : s < t := hs.2
  have hi_st : IntervalIntegrable f volume s t := (hf_cont.mono (by
    intro u hu
    rw [Set.uIcc_of_le hst.le] at hu
    exact ⟨lt_of_lt_of_le hs0 hu.1, hu.2.trans htε⟩)).intervalIntegrable
  have hi_tε : IntervalIntegrable f volume t ε := (hf_cont.mono (by
    intro u hu
    rw [Set.uIcc_of_le htε] at hu
    exact ⟨lt_of_lt_of_le ht0 hu.1, hu.2⟩)).intervalIntegrable
  have hnn : 0 ≤ ∫ u in s..t, f u :=
    intervalIntegral.integral_nonneg hst.le fun u hu ↦
      hf_nonneg u ⟨lt_of_lt_of_le hs0 hu.1, hu.2.trans htε⟩
  linarith [intervalIntegral.integral_add_adjacent_intervals hi_st hi_tε]

/-- **Integral summability criterion**: if $f$ is nonnegative, continuous, and strictly
decreasing on $(0, \epsilon]$ with $\lim_{x \downarrow 0} f(x) = +\infty$ and finite improper
integral $\lim_{t \downarrow 0} \int_t^\epsilon f(x)\,dx = L$, then for any $c_0 \ge f(\epsilon)$
and $c_1 > 0$, the series $\sum_{k=0}^\infty f^{-1}(c_0 + c_1 k)$ converges. -/
theorem summable_strictAntiInv_linear_of_improper_integral {ε : ℝ} (hε : 0 < ε)
    {f : ℝ → ℝ}
    (hf_nonneg : ∀ x ∈ Set.Ioc (0 : ℝ) ε, 0 ≤ f x)
    (hf_anti : StrictAntiOn f (Set.Ioc (0 : ℝ) ε))
    (hf_cont : ContinuousOn f (Set.Ioc (0 : ℝ) ε))
    (hf_tendsto : Tendsto f (𝓝[>] 0) atTop)
    {L : ℝ} (hlim : Tendsto (fun t ↦ ∫ x in t..ε, f x) (𝓝[>] 0) (𝓝 L))
    {c₀ c₁ : ℝ} (hc₀ : f ε ≤ c₀) (hc₁ : 0 < c₁) :
    Summable (fun k : ℕ ↦ strictAntiInv (Set.Ioc (0 : ℝ) ε) f (c₀ + c₁ * k)) := by
  let y : ℕ → ℝ := fun k ↦ c₀ + c₁ * (k : ℝ)
  let x : ℕ → ℝ := fun k ↦ strictAntiInv (Set.Ioc (0 : ℝ) ε) f (y k)
  have hfε_nn : 0 ≤ f ε := hf_nonneg ε ⟨hε, le_rfl⟩
  have hy_ge (k : ℕ) : f ε ≤ y k := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    dsimp only [y]; nlinarith
  have hy_nn (k : ℕ) : 0 ≤ y k := hfε_nn.trans (hy_ge k)
  have hy_mem (k : ℕ) : y k ∈ f '' Set.Ioc (0 : ℝ) ε :=
    Ici_subset_image_Ioc_of_strictAntiOn hε hf_cont hf_tendsto (hy_ge k)
  have hx_mem (k : ℕ) : x k ∈ Set.Ioc (0 : ℝ) ε := strictAntiInv_mem (hy_mem k)
  have hfx (k : ℕ) : f (x k) = y k := apply_strictAntiInv (hy_mem k)
  have hx_anti (k : ℕ) : x (k + 1) ≤ x k := by
    refine (strictAntiOn_strictAntiInv hf_anti (hy_mem k) (hy_mem (k + 1)) ?_).le
    dsimp only [y]; push_cast; linarith
  have hL_nn : 0 ≤ L := by
    have hnn : 0 ≤ ∫ u in (ε / 2)..ε, f u :=
      intervalIntegral.integral_nonneg (by linarith) fun u hu ↦
        hf_nonneg u ⟨by linarith [hu.1], hu.2⟩
    exact hnn.trans (intervalIntegral_le_limit_of_nonneg hf_nonneg hf_cont hlim
      (by linarith) (by linarith))
  have hpart_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, x (k + 1) ≤ (L + 1) / c₁ := by
    intro n
    cases n with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact div_nonneg (by linarith) hc₁.le
    | succ N =>
      let t : ℝ := min (x (N + 1) / 2) (1 / (y (N + 1) + 1))
      have ht0 : 0 < t := lt_min (by linarith [(hx_mem (N + 1)).1])
        (by positivity [hy_nn (N + 1)])
      have htx : t < x (N + 1) :=
        (min_le_left _ _).trans_lt (by linarith [(hx_mem (N + 1)).1])
      have htε : t ≤ ε := htx.le.trans (hx_mem (N + 1)).2
      have hty : t * y (N + 1) ≤ 1 := by
        have ht1 : t ≤ 1 / (y (N + 1) + 1) := min_le_right _ _
        have hpos : 0 < y (N + 1) + 1 := by linarith [hy_nn (N + 1)]
        calc t * y (N + 1) ≤ t * (y (N + 1) + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht0.le
          _ ≤ (1 / (y (N + 1) + 1)) * (y (N + 1) + 1) :=
              mul_le_mul_of_nonneg_right ht1 hpos.le
          _ = 1 := one_div_mul_cancel hpos.ne'
      have hxx0 : x (N + 1) ≤ x 0 := by
        induction N + 1 with
        | zero => exact le_rfl
        | succ m hm => exact (hx_anti m).trans hm
      have htx0 : t ≤ x 0 := htx.le.trans hxx0
      have hi_tx : IntervalIntegrable f volume t (x (N + 1)) := (hf_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le htx.le] at hu
        exact ⟨lt_of_lt_of_le ht0 hu.1, hu.2.trans (hx_mem (N + 1)).2⟩)).intervalIntegrable
      have hi_xε : IntervalIntegrable f volume (x 0) ε := (hf_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le (hx_mem 0).2] at hu
        exact ⟨lt_of_lt_of_le (hx_mem 0).1 hu.1, hu.2⟩)).intervalIntegrable
      have hi_tx0 : IntervalIntegrable f volume t (x 0) := (hf_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le htx0] at hu
        exact ⟨lt_of_lt_of_le ht0 hu.1, hu.2.trans (hx_mem 0).2⟩)).intervalIntegrable
      have htail : y (N + 1) * (x (N + 1) - t) ≤ ∫ u in t..x (N + 1), f u := by
        have hconst : ∫ _ in t..x (N + 1), y (N + 1) = (x (N + 1) - t) * y (N + 1) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        have hmono := intervalIntegral.integral_mono_on (f := fun _ ↦ y (N + 1))
          htx.le intervalIntegrable_const hi_tx fun u hu ↦ by
            rw [← hfx (N + 1)]
            exact hf_anti.antitoneOn ⟨lt_of_lt_of_le ht0 hu.1,
              hu.2.trans (hx_mem (N + 1)).2⟩ (hx_mem (N + 1)) hu.2
        linarith [hconst]
      have hmid (k : ℕ) : y k * (x k - x (k + 1)) ≤ ∫ u in x (k + 1)..x k, f u := by
        have hconst : ∫ _ in x (k + 1)..x k, y k = (x k - x (k + 1)) * y k := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
        have hi : IntervalIntegrable f volume (x (k + 1)) (x k) := (hf_cont.mono (by
          intro u hu
          rw [Set.uIcc_of_le (hx_anti k)] at hu
          exact ⟨lt_of_lt_of_le (hx_mem (k + 1)).1 hu.1,
            hu.2.trans (hx_mem k).2⟩)).intervalIntegrable
        have hmono := intervalIntegral.integral_mono_on (f := fun _ ↦ y k)
          (hx_anti k) intervalIntegrable_const hi fun u hu ↦ by
            rw [← hfx k]
            exact hf_anti.antitoneOn ⟨lt_of_lt_of_le (hx_mem (k + 1)).1 hu.1,
              hu.2.trans (hx_mem k).2⟩ (hx_mem k) hu.2
        linarith [hconst]
      have hsum_int : ∑ k ∈ Finset.range (N + 1), ∫ u in x (k + 1)..x k, f u =
          ∫ u in x (N + 1)..x 0, f u :=
        sum_integral_descending_Ico hf_cont (fun k ↦ (hx_mem k).1) (fun k ↦ (hx_mem k).2)
          hx_anti N
      have hi_xx0 : IntervalIntegrable f volume (x (N + 1)) (x 0) := (hf_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le hxx0] at hu
        exact ⟨lt_of_lt_of_le (hx_mem (N + 1)).1 hu.1, hu.2.trans (hx_mem 0).2⟩)).intervalIntegrable
      have hadd1 := intervalIntegral.integral_add_adjacent_intervals hi_tx hi_xx0
      have hadd2 := intervalIntegral.integral_add_adjacent_intervals hi_tx0 hi_xε
      have hnn_xε : 0 ≤ ∫ u in x 0..ε, f u :=
        intervalIntegral.integral_nonneg (hx_mem 0).2 fun u hu ↦
          hf_nonneg u ⟨lt_of_lt_of_le (hx_mem 0).1 hu.1, hu.2⟩
      have hlim_bd := intervalIntegral_le_limit_of_nonneg hf_nonneg hf_cont hlim ht0 htε
      have habel := abel_sum_identity c₀ c₁ x N
      have hc0x0 : 0 ≤ c₀ * x 0 := by
        have hc0_nn : 0 ≤ c₀ := by simpa [y] using hy_nn 0
        exact mul_nonneg hc0_nn (hx_mem 0).1.le
      have hmul : c₁ * ∑ k ∈ Finset.range (N + 1), x (k + 1) ≤ L + 1 := by
        have hsum_le : ∑ k ∈ Finset.range (N + 1), y k * (x k - x (k + 1)) ≤
            ∫ u in x (N + 1)..x 0, f u :=
          hsum_int ▸ Finset.sum_le_sum fun k _ ↦ hmid k
        have hyn1 : y (N + 1) = c₀ + c₁ * ((N : ℝ) + 1) := by
          dsimp only [y]; push_cast; ring
        rw [← hyn1] at habel
        linarith [htail, hsum_le, hadd1, hadd2, hnn_xε, hlim_bd, habel, hty, hc0x0]
      rwa [le_div_iff₀' hc₁]
  have hsumm_shift : Summable (fun k : ℕ ↦ x (k + 1)) :=
    summable_of_sum_range_le (fun k ↦ (hx_mem (k + 1)).1.le) hpart_le
  exact (summable_nat_add_iff 1).mp hsumm_shift

private lemma strictAntiInv_Ioc_eq_Ioo {ε : ℝ} (hε1 : ε < 1)
    {g f : ℝ → ℝ} (hg_anti : StrictAntiOn g (Set.Ioo (0 : ℝ) 1))
    (heq : ∀ x ∈ Set.Ioc (0 : ℝ) ε, g x = f x)
    {y : ℝ} (hy : y ∈ f '' Set.Ioc (0 : ℝ) ε) :
    strictAntiInv (Set.Ioo (0 : ℝ) 1) g y = strictAntiInv (Set.Ioc (0 : ℝ) ε) f y := by
  have hx := strictAntiInv_mem hy
  have hfx := apply_strictAntiInv hy
  have hx_Ioo : strictAntiInv (Set.Ioc (0 : ℝ) ε) f y ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨hx.1, hx.2.trans_lt hε1⟩
  conv_lhs => rw [← hfx, ← heq _ hx, strictAntiInv_apply hg_anti hx_Ioo]

/-- For Case 2 and Case 4 ($0 \notin \mathrm{int}(\mathrm{dom}\,\psi)$), the inverse series
$\sum_{k=0}^\infty \varphi^{-1}(c_0 + c_1 k)$ converges for every $c_0 \in \mathbb{R}$ and
$c_1 > 0$. -/
theorem summable_phiInv_linear {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    (h0 : (0 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}) (c₀ : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Summable (fun k : ℕ ↦ phiInv ψ (c₀ + c₁ * k)) := by
  have hblow : Tendsto (phiFun ψ) (𝓝[>] 0) atTop := by
    change Tendsto (fun x ↦ -deriv (fun z ↦ (ψ z).toReal) x) (𝓝[>] 0) atTop
    exact tendsto_neg_atTop_iff.mpr (tendsto_deriv_nhdsGT_zero_atBot hψ h0)
  obtain ⟨ε, hε_ge, hε0, hε1⟩ :=
    ((Filter.tendsto_atTop.mp hblow 0).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hf_sub : Set.Ioc (0 : ℝ) ε ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hε1⟩
  have hf_anti : StrictAntiOn (phiFun ψ) (Set.Ioc (0 : ℝ) ε) :=
    (strictAntiOn_phiFun hψ).mono hf_sub
  have hf_cont : ContinuousOn (phiFun ψ) (Set.Ioc (0 : ℝ) ε) :=
    (continuousOn_phiFun hψ).mono hf_sub
  have hf_nonneg : ∀ x ∈ Set.Ioc (0 : ℝ) ε, 0 ≤ phiFun ψ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hε_ge
    · exact hε_ge.trans (hf_anti hx ⟨hε0, le_rfl⟩ hlt).le
  have hlim : Tendsto (fun t ↦ ∫ x in t..ε, phiFun ψ x) (𝓝[>] 0)
      (𝓝 ((ψ 0).toReal - (ψ ε).toReal)) := by
    have hcont0 : Tendsto (fun t ↦ (ψ t).toReal - (ψ ε).toReal) (𝓝[>] 0)
        (𝓝 ((ψ 0).toReal - (ψ ε).toReal)) := by
      have hcw : ContinuousWithinAt (fun t ↦ (ψ t).toReal) (Set.Icc (0 : ℝ) 1) 0 :=
        hψ.continuousOn_toReal_Icc 0 (by norm_num)
      have hlim0 : Tendsto (fun t ↦ (ψ t).toReal) (𝓝[>] 0) (𝓝 (ψ 0).toReal) :=
        hcw.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset
          (Ioo_mem_nhdsGT zero_lt_one) Ioo_subset_Icc_self))
      exact hlim0.sub_const _
    refine hcont0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε0] with t ht
    have hderiv : ∀ x ∈ Set.uIcc t ε,
        HasDerivAt (fun z ↦ -(ψ z).toReal) (phiFun ψ x) x := fun x hx ↦ by
      rw [Set.uIcc_of_le ht.2.le] at hx
      have hx_int : x ∈ interior {z : ℝ | ψ z ≠ ⊤} :=
        hψ.Ioo_subset_interior_dom ⟨lt_of_lt_of_le ht.1 hx.1, hx.2.trans_lt hε1⟩
      rw [phiFun_def]
      exact (hψ.differentiableAt_toReal hx_int).hasDerivAt.neg
    have hint : IntervalIntegrable (phiFun ψ) volume t ε :=
      (hf_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le ht.2.le] at hu
        exact ⟨lt_of_lt_of_le ht.1 hu.1, hu.2⟩)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  obtain ⟨N, hN⟩ := exists_nat_gt ((phiFun ψ ε - c₀) / c₁)
  have hc₀' : phiFun ψ ε ≤ c₀ + c₁ * N := by
    have := (div_lt_iff₀' hc₁).mp hN
    linarith
  have hsumm := summable_strictAntiInv_linear_of_improper_integral hε0 hf_nonneg hf_anti hf_cont
    hblow hlim hc₀' hc₁
  have hcongr : (fun k : ℕ ↦ strictAntiInv (Set.Ioc (0 : ℝ) ε) (phiFun ψ)
        ((c₀ + c₁ * N) + c₁ * k)) =
      fun k : ℕ ↦ phiInv ψ (c₀ + c₁ * ((k + N : ℕ) : ℝ)) := by
    ext k
    have hy_ge : phiFun ψ ε ≤ (c₀ + c₁ * N) + c₁ * k := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hy_mem := Ici_subset_image_Ioc_of_strictAntiOn hε0 hf_cont hblow hy_ge
    rw [phiInv_def, ← strictAntiInv_Ioc_eq_Ioo hε1 (strictAntiOn_phiFun hψ)
      (fun _ _ ↦ rfl) hy_mem]
    congr 1; push_cast; ring
  rw [hcongr] at hsumm
  exact (summable_nat_add_iff N).mp hsumm

/-- For Case 3 and Case 4 ($1 \notin \mathrm{int}(\mathrm{dom}\,\psi)$), the inverse series
$\sum_{k=0}^\infty \chi^{-1}(c_0 + c_1 k)$ converges for every $c_0 \in \mathbb{R}$ and
$c_1 > 0$. -/
theorem summable_chiInv_linear {ψ : ℝ → EReal} (hψ : IsAdmissiblePotential ψ)
    (h1 : (1 : ℝ) ∉ interior {x : ℝ | ψ x ≠ ⊤}) (c₀ : ℝ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Summable (fun k : ℕ ↦ chiInv ψ (c₀ + c₁ * k)) := by
  have h1sub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝[<] 1) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ 1 - x) 0 :=
      (continuous_const.sub continuous_id).continuousAt
    have hc : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[>] 0) (𝓝 1) := by
      simpa only [sub_zero] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhdsWithin_iff.mpr ⟨hc, eventually_nhdsWithin_of_forall fun x hx ↦
      show 1 - x < 1 by linarith [Set.mem_Ioi.mp hx]⟩
  have hblow : Tendsto (chiFun ψ) (𝓝[>] 0) atTop :=
    (tendsto_deriv_nhdsLT_one_atTop hψ h1).comp h1sub
  obtain ⟨ε, hε_ge, hε0, hε1⟩ :=
    ((Filter.tendsto_atTop.mp hblow 0).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hf_sub : Set.Ioc (0 : ℝ) ε ⊆ Set.Ioo (0 : ℝ) 1 := fun x hx ↦ ⟨hx.1, hx.2.trans_lt hε1⟩
  have hf_anti : StrictAntiOn (chiFun ψ) (Set.Ioc (0 : ℝ) ε) :=
    (strictAntiOn_chiFun hψ).mono hf_sub
  have hf_cont : ContinuousOn (chiFun ψ) (Set.Ioc (0 : ℝ) ε) :=
    (continuousOn_chiFun hψ).mono hf_sub
  have hf_nonneg : ∀ x ∈ Set.Ioc (0 : ℝ) ε, 0 ≤ chiFun ψ x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hlt
    · exact hε_ge
    · exact hε_ge.trans (hf_anti hx ⟨hε0, le_rfl⟩ hlt).le
  have hlim : Tendsto (fun t ↦ ∫ x in t..ε, chiFun ψ x) (𝓝[>] 0)
      (𝓝 ((ψ 1).toReal - (ψ (1 - ε)).toReal)) := by
    have hcont0 : Tendsto (fun t ↦ (ψ (1 - t)).toReal - (ψ (1 - ε)).toReal) (𝓝[>] 0)
        (𝓝 ((ψ 1).toReal - (ψ (1 - ε)).toReal)) := by
      have hcw : ContinuousWithinAt (fun z ↦ (ψ z).toReal) (Set.Icc (0 : ℝ) 1) 1 :=
        hψ.continuousOn_toReal_Icc 1 (by norm_num)
      have hlim1 : Tendsto (fun z ↦ (ψ z).toReal) (𝓝[<] 1) (𝓝 (ψ 1).toReal) :=
        hcw.tendsto.mono_left (nhdsWithin_le_of_mem (mem_of_superset
          (Ioo_mem_nhdsLT zero_lt_one) Ioo_subset_Icc_self))
      exact (hlim1.comp h1sub).sub_const _
    refine hcont0.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hε0] with t ht
    have hderiv : ∀ x ∈ Set.uIcc t ε,
        HasDerivAt (fun z ↦ -(ψ (1 - z)).toReal) (chiFun ψ x) x := fun x hx ↦ by
      rw [Set.uIcc_of_le ht.2.le] at hx
      have hx_int : 1 - x ∈ interior {z : ℝ | ψ z ≠ ⊤} :=
        hψ.Ioo_subset_interior_dom ⟨by linarith [hx.2, hε1], by linarith [ht.1, hx.1]⟩
      have hd1 := (hψ.differentiableAt_toReal hx_int).hasDerivAt
      have hd2 : HasDerivAt (fun z : ℝ ↦ 1 - z) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hcomp := ((hd1.comp x hd2).neg).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
      rw [chiFun_def]
      exact hcomp.congr_deriv (by ring)
    have hint : IntervalIntegrable (chiFun ψ) volume t ε :=
      (hf_cont.mono (by
        intro u hu
        rw [Set.uIcc_of_le ht.2.le] at hu
        exact ⟨lt_of_lt_of_le ht.1 hu.1, hu.2⟩)).intervalIntegrable
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  obtain ⟨N, hN⟩ := exists_nat_gt ((chiFun ψ ε - c₀) / c₁)
  have hc₀' : chiFun ψ ε ≤ c₀ + c₁ * N := by
    have := (div_lt_iff₀' hc₁).mp hN
    linarith
  have hsumm := summable_strictAntiInv_linear_of_improper_integral hε0 hf_nonneg hf_anti hf_cont
    hblow hlim hc₀' hc₁
  have hcongr : (fun k : ℕ ↦ strictAntiInv (Set.Ioc (0 : ℝ) ε) (chiFun ψ)
        ((c₀ + c₁ * N) + c₁ * k)) =
      fun k : ℕ ↦ chiInv ψ (c₀ + c₁ * ((k + N : ℕ) : ℝ)) := by
    ext k
    have hy_ge : chiFun ψ ε ≤ (c₀ + c₁ * N) + c₁ * k := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    have hy_mem := Ici_subset_image_Ioc_of_strictAntiOn hε0 hf_cont hblow hy_ge
    rw [chiInv_def, ← strictAntiInv_Ioc_eq_Ioo hε1 (strictAntiOn_chiFun hψ)
      (fun _ _ ↦ rfl) hy_mem]
    congr 1; push_cast; ring
  rw [hcongr] at hsumm
  exact (summable_nat_add_iff N).mp hsumm

end IntegralSummability

end Papers.arxiv_2607_11626
