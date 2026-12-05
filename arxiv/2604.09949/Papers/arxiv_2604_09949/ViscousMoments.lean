module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishad Shahmurov, "Vorticity-Response
   Blowup in Axisymmetric Models", arXiv:2604.09949, https://arxiv.org/abs/2604.09949. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2604_09949.WholeLineReduction

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace

/-!
# Whole-Line `L^p` Moment Identities and Continuation A Priori Bounds

Formalizes the `L^p` moment and mass identities and continuation a priori bounds from Rishad
Shahmurov, *"Vorticity-Response Blowup in Axisymmetric Models"* (`arXiv:2604.09949`), proved
under standard Lean axioms:

1. Channel-exchange symmetry `IsTwoChannelModel.symm` for `(a_+, a_-, V)`.
2. Whole-line `L^p` moment identity (`p ≥ 1`) and `L^1` mass identity for decaying solutions of
   the two-channel Riccati--diffusion system.
3. Exponential bounds on channel masses `M_j(t) ≤ M_j(0) \exp(3 A t)`, drift velocity
   `|V(t, x)| ≤ M_+(t) + M_-(t)`, first spatial derivatives `|(a_j)_x(t, x)| ≤ H_0 \exp(2 A t)`,
   and higher-order spatial derivatives `D^n a_j` via the differentiated PDE and whole-line
   parabolic maximum principle.

## Main declarations

* `Papers.arxiv_2604_09949.IsTwoChannelModel.symm`: channel-swap symmetry.
* `Papers.arxiv_2604_09949.lp_moment_identity`, `lp_moment_identity_neg`,
  `mass_identity`, `mass_identity_neg`: whole-line `L^p` and `L^1` identities (`p ≥ 1`, `a ≥ 0`).
* `Papers.arxiv_2604_09949.mass_apriori_bound`, `mass_apriori_bound_of_twoChannel`,
  `velocity_apriori_bound`, `first_deriv_pde`, `first_deriv_apriori_bound`, `higherDerivRem`,
  `higher_deriv_pde`, `higher_deriv_pde_neg`, `higher_deriv_apriori_bound`: continuation bounds.

## Source correspondence

* Source: `arXiv:2604.09949` (`main.tex`).
* `prop:Lp` (`(eq:Lp)`, `(eq:mass-id)`) -- `lp_moment_identity`, `lp_moment_identity_neg`,
  `mass_identity`, `mass_identity_neg`.
* `(eq:hpm)` -- `first_deriv_pde`.
* `prop:continue` (`(eq:massbound)`, `(eq:Vbound)`, `(eq:hbound)`, `(eq:higher)`) --
  `mass_apriori_bound`, `mass_apriori_bound_of_twoChannel`, `velocity_apriori_bound`,
  `first_deriv_apriori_bound`, `higherDerivRem`, `higher_deriv_pde`, `higher_deriv_apriori_bound`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_09949

open Bornology Filter MeasureTheory Set Topology

section Symmetry

/-- Exchanging `aPos` and `aNeg` preserves `IsTwoChannelModel`. -/
theorem IsTwoChannelModel.symm {ν : ℝ} {T : Set ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (h : IsTwoChannelModel ν T aPos aNeg V) : IsTwoChannelModel ν T aNeg aPos V := by
  rw [isTwoChannelModel_iff] at h ⊢
  exact ⟨fun t ht x ↦ ⟨(h.1 t ht x).2.1, (h.1 t ht x).1, by linarith [(h.1 t ht x).2.2]⟩, h.2⟩

end Symmetry

section LpMoments

private lemma hasDerivAt_rpow_of_one_le {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ} {f' z₀ : ℝ}
    (hf : HasDerivAt f f' z₀) :
    HasDerivAt (fun z ↦ f z ^ p) (p * f z₀ ^ (p - 1) * f') z₀ :=
  (hf.rpow_const (Or.inr hp)).congr_deriv (by ring)

private lemma rpow_sub_one_mul_sq_of_nonneg {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    x ^ (p - 1) * x ^ 2 = x ^ (p + 1) := by
  rcases hp.eq_or_lt with rfl | hp1
  · norm_num [Real.rpow_two]
  · rcases hx.eq_or_lt with rfl | hpos
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
    · rw [← Real.rpow_two, ← Real.rpow_add hpos]; congr 1; ring

private lemma rpow_sub_one_mul_self_of_nonneg {p x : ℝ} (hp : 1 ≤ p) (hx : 0 ≤ x) :
    x ^ (p - 1) * x = x ^ p := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  · rcases hx.eq_or_lt with rfl | hpos
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
    · conv_lhs => enter [2]; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hpos, sub_add_cancel]

private lemma aestronglyMeasurable_timeDeriv_of_cont {T₁ : ℝ} {a : ℝ → ℝ → ℝ}
    (hcont : ∀ t ∈ Ioo 0 T₁, Continuous (a t)) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo 0 T₁)
    (hdiff : ∀ x, DifferentiableAt ℝ (fun s ↦ a s x) t₀) :
    AEStronglyMeasurable (timeDeriv a t₀) volume := by
  let δ : ℕ → ℝ := fun n ↦ (T₁ - t₀) / (2 * (n + 1 : ℝ))
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by have := sub_pos.mpr ht₀.2; positivity
  have hδ_lt : ∀ n, t₀ + δ n < T₁ := fun n ↦ by
    have := div_le_div_of_nonneg_left (sub_nonneg.mpr ht₀.2.le) (by norm_num : (0 : ℝ) < 2)
      (by linarith [Nat.cast_nonneg (α := ℝ) n] : (2 : ℝ) ≤ 2 * (n + 1 : ℝ))
    linarith [ht₀.2]
  have hδ_tendsto : Tendsto δ atTop (𝓝[≠] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa [δ] using tendsto_const_nhds.div_atTop (Tendsto.const_mul_atTop (by norm_num)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)),
      Eventually.of_forall fun n ↦ (hδ_pos n).ne'⟩
  have hmeas : ∀ n, AEStronglyMeasurable (fun x ↦ (δ n)⁻¹ * (a (t₀ + δ n) x - a t₀ x)) volume :=
    fun n ↦ (continuous_const.mul ((hcont (t₀ + δ n) ⟨by linarith [ht₀.1, hδ_pos n],
      hδ_lt n⟩).sub (hcont t₀ ht₀))).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae atTop hmeas (ae_of_all _ fun x ↦ ?_)
  simpa only [Function.comp_def, timeDeriv_def, smul_eq_mul] using
    (hasDerivAt_iff_tendsto_slope_zero.mp (hdiff x).hasDerivAt).comp hδ_tendsto

private lemma continuous_rpow_sub_one_of_one_le {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ}
    (hcont : Continuous f) : Continuous (fun x ↦ f x ^ (p - 1)) := by
  rcases hp.eq_or_lt with rfl | hp1
  · simpa using continuous_const
  · exact hcont.rpow_const fun _ ↦ Or.inr (by linarith)

private lemma contDiffAt_deriv_of_succ {k : ℕ} {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) g x) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (deriv g) x := by
  have hclm : ContDiffAt ℝ (k : WithTop ℕ∞) (fun y : ℝ ↦ fderiv ℝ g y 1) x :=
    (hg.fderiv_right (m := (k : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hg.eventually (mt WithTop.coe_inj.mp (ENat.natCast_ne_top (k + 1)))] with y hy
  exact (hy.differentiableAt (by norm_cast)).hasFDerivAt.hasDerivAt.deriv.symm

private lemma deriv_sq_le_of_nonneg_contDiff {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g)
    (hnonneg : ∀ x, 0 ≤ g x) {R M : ℝ} (hM_pos : 0 < M)
    (hM1 : ∀ y ∈ Icc (-R) R, |deriv g y| ≤ M)
    (hM2 : ∀ y ∈ Icc (-(R + 1)) (R + 1), |deriv (deriv g) y| ≤ M) :
    ∀ x ∈ Icc (-R) R, deriv g x ^ 2 ≤ 2 * M * g x := by
  have hg1_cd : ContDiff ℝ 1 (deriv g) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_deriv_of_succ (k := 1) hg.contDiffAt
  have hg2_cd : ContDiff ℝ 0 (deriv (deriv g)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_deriv_of_succ (k := 0) hg1_cd.contDiffAt
  have hg1 : ∀ y, HasDerivAt g (deriv g y) y := fun y ↦
    (hg.differentiable (by norm_num) y).hasDerivAt
  have hg2 : ∀ y, HasDerivAt (deriv g) (deriv (deriv g) y) y := fun y ↦
    (hg1_cd.differentiable one_ne_zero y).hasDerivAt
  intro x hx
  set h : ℝ := -deriv g x / M
  have hh_abs : |h| ≤ 1 := by
    dsimp only [h]; rw [abs_div, abs_neg, abs_of_pos hM_pos]
    exact div_le_one_of_le₀ (hM1 x hx) hM_pos.le
  obtain ⟨hh_lo, hh_hi⟩ := abs_le.mp hh_abs
  let ψ : ℝ → ℝ := fun s ↦ g (x + s * h) + (1 - s) * h * deriv g (x + s * h)
  have hdψ : ∀ s : ℝ, HasDerivAt ψ ((1 - s) * h ^ 2 * deriv (deriv g) (x + s * h)) s := by
    intro s
    have hxs : HasDerivAt (fun τ : ℝ ↦ x + τ * h) h s := by
      simpa using (hasDerivAt_const s x).fun_add ((hasDerivAt_id s).mul_const h)
    have hd1 := (hg1 (x + s * h)).comp s hxs
    have hd2 := (((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).mul_const h).fun_mul
      ((hg2 (x + s * h)).comp s hxs)
    exact (hd1.fun_add hd2).congr_deriv (by simp; ring)
  have hint_lhs : IntervalIntegrable
      (fun s ↦ (1 - s) * h ^ 2 * deriv (deriv g) (x + s * h)) volume 0 1 :=
    ((((continuous_const.sub continuous_id).mul continuous_const).mul
      (hg2_cd.continuous.comp (continuous_const.add
        (continuous_id.mul continuous_const))))).intervalIntegrable 0 1
  have hint_rhs : IntervalIntegrable (fun s : ℝ ↦ (1 - s) * h ^ 2 * M) volume 0 1 :=
    (((continuous_const.sub continuous_id).mul continuous_const).mul
      continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdψ s) hint_lhs
  have hmono : ∫ s in (0 : ℝ)..1, (1 - s) * h ^ 2 * deriv (deriv g) (x + s * h) ≤
      ∫ s in (0 : ℝ)..1, (1 - s) * h ^ 2 * M := by
    refine intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs fun s hs ↦ ?_
    have hsh : x + s * h ∈ Icc (-(R + 1)) (R + 1) :=
      ⟨by nlinarith [hx.1, hs.1, hs.2, hh_lo, hh_hi],
       by nlinarith [hx.2, hs.1, hs.2, hh_lo, hh_hi]⟩
    exact mul_le_mul_of_nonneg_left (abs_le.mp (hM2 _ hsh)).2
      (mul_nonneg (sub_nonneg.mpr hs.2) (sq_nonneg h))
  have hrhs_val : ∫ s in (0 : ℝ)..1, (1 - s) * h ^ 2 * M = 1 / 2 * M * h ^ 2 := by
    have hd_quad : ∀ s : ℝ,
        HasDerivAt (fun τ : ℝ ↦ -((1 - τ) ^ 2 / 2) * M * h ^ 2) ((1 - s) * h ^ 2 * M) s :=
      fun s ↦ (((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)).pow 2).div_const 2
        |>.neg.mul_const M).mul_const (h ^ 2)).congr_deriv (by simp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hd_quad s) hint_rhs]
    ring
  have hψ1 : ψ 1 = g (x + h) := by simp [ψ]
  have hψ0 : ψ 0 = g x + h * deriv g x := by simp [ψ]
  have hcomb : 0 ≤ g x + h * deriv g x + 1 / 2 * M * h ^ 2 := by
    linarith [hnonneg (x + h)]
  have hquad : h * deriv g x + 1 / 2 * M * h ^ 2 = -(deriv g x ^ 2) / (2 * M) := by
    dsimp only [h]; field_simp [hM_pos.ne']; ring
  rw [add_assoc, hquad, neg_div] at hcomb
  have hle : deriv g x ^ 2 / (2 * M) ≤ g x := by linarith
  exact ((div_le_iff₀ (by positivity : 0 < 2 * M)).mp hle).trans_eq (by ring)

private lemma integral_rpow_sub_one_mul_deriv2_of_Ioo {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hnonneg : ∀ x, 0 ≤ g x)
    (hint_grad : Integrable (fun x ↦ g x ^ (p - 2) * deriv g x ^ 2))
    (hint_diff : Integrable (fun x ↦ g x ^ (p - 1) * deriv (deriv g) x))
    (hdec : Tendsto (fun x ↦ g x ^ (p - 1) * deriv g x) (cobounded ℝ) (𝓝 0)) :
    ∫ x, g x ^ (p - 1) * deriv (deriv g) x =
      -((p - 1) * ∫ x, g x ^ (p - 2) * deriv g x ^ 2) := by
  have hg1_cd : ContDiff ℝ 1 (deriv g) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_deriv_of_succ (k := 1) hg.contDiffAt
  have hg2_cd : ContDiff ℝ 0 (deriv (deriv g)) :=
    contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_deriv_of_succ (k := 0) hg1_cd.contDiffAt
  have hg1 : ∀ y, HasDerivAt g (deriv g y) y := fun y ↦
    (hg.differentiable (by norm_num) y).hasDerivAt
  have hg2 : ∀ y, HasDerivAt (deriv g) (deriv (deriv g) y) y := fun y ↦
    (hg1_cd.differentiable one_ne_zero y).hasDerivAt
  have hR_ibp : ∀ R : ℝ, 0 ≤ R →
      ∫ x in (-R)..R, g x ^ (p - 1) * deriv (deriv g) x =
        g R ^ (p - 1) * deriv g R - g (-R) ^ (p - 1) * deriv g (-R) -
          (p - 1) * ∫ x in (-R)..R, g x ^ (p - 2) * deriv g x ^ 2 := by
    intro R hR
    obtain ⟨B₀, hB₀⟩ := (isCompact_Icc (a := -R) (b := R)).image hg.continuous |>.bddAbove
    obtain ⟨M₁, hM₁⟩ := (isCompact_Icc (a := -R) (b := R)).image hg1_cd.continuous.abs |>.bddAbove
    obtain ⟨M₂, hM₂⟩ :=
      (isCompact_Icc (a := -(R + 1)) (b := R + 1)).image hg2_cd.continuous.abs |>.bddAbove
    set B : ℝ := max B₀ 0; set M : ℝ := max (max M₁ M₂) 1
    have hB0 : 0 ≤ B := le_max_right _ _
    have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hB_le : ∀ y ∈ Icc (-R) R, g y ≤ B := fun y hy ↦
      (hB₀ ⟨y, hy, rfl⟩).trans (le_max_left _ _)
    have hM1_le : ∀ y ∈ Icc (-R) R, |deriv g y| ≤ M := fun y hy ↦
      (hM₁ ⟨y, hy, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
    have hM2_le : ∀ y ∈ Icc (-(R + 1)) (R + 1), |deriv (deriv g) y| ≤ M := fun y hy ↦
      (hM₂ ⟨y, hy, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
    have hlandau := deriv_sq_le_of_nonneg_contDiff hg hnonneg hM0 hM1_le hM2_le
    let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
    have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
    have hε_le1 : ∀ n, ε n ≤ 1 := fun n ↦
      inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hε_tendsto : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hε_ibp : ∀ n : ℕ,
        ∫ x in (-R)..R, (g x + ε n) ^ (p - 1) * deriv (deriv g) x =
          (g R + ε n) ^ (p - 1) * deriv g R - (g (-R) + ε n) ^ (p - 1) * deriv g (-R) -
            (p - 1) * ∫ x in (-R)..R, (g x + ε n) ^ (p - 2) * deriv g x ^ 2 := by
      intro n
      have hpos : ∀ x, 0 < g x + ε n := fun x ↦ by linarith [hnonneg x, hε_pos n]
      have hu : ∀ x ∈ uIcc (-R) R, HasDerivAt (fun y ↦ (g y + ε n) ^ (p - 1))
          ((p - 1) * (g x + ε n) ^ (p - 2) * deriv g x) x := fun x _ ↦ by
        have hd := ((hg1 x).add_const (ε n)).rpow_const (p := p - 1) (Or.inl (hpos x).ne')
        rw [show p - 1 - 1 = p - 2 by ring] at hd; exact hd.congr_deriv (by ring)
      have hu'_c : Continuous fun x ↦ (p - 1) * (g x + ε n) ^ (p - 2) * deriv g x :=
        (continuous_const.mul ((hg.continuous.add continuous_const).rpow_const
          fun x ↦ Or.inl (hpos x).ne')).mul hg1_cd.continuous
      have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu (fun x _ ↦ hg2 x)
        (hu'_c.intervalIntegrable (-R) R) (hg2_cd.continuous.intervalIntegrable (-R) R)
      have hr : ∫ x in (-R)..R, ((p - 1) * (g x + ε n) ^ (p - 2) * deriv g x) * deriv g x =
          (p - 1) * ∫ x in (-R)..R, (g x + ε n) ^ (p - 2) * deriv g x ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun x _ ↦ by ring
      linarith
    have hcont_pow1 : Continuous (fun y : ℝ ↦ y ^ (p - 1)) :=
      continuous_id.rpow_const fun _ ↦ Or.inr (by linarith)
    have ht_lhs : Tendsto (fun n : ℕ ↦ ∫ x in (-R)..R, (g x + ε n) ^ (p - 1) * deriv (deriv g) x)
        atTop (𝓝 (∫ x in (-R)..R, g x ^ (p - 1) * deriv (deriv g) x)) := by
      simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (B + 1) ^ (p - 1) * M)
        (fun n ↦ ((hcont_pow1.comp (hg.continuous.add continuous_const)).mul
          hg2_cd.continuous).aestronglyMeasurable)
        (continuous_const.integrableOn_Ioc) (fun n ↦ ?_) (ae_of_all _ fun x ↦ ?_)
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ ?_)
        have hx_icc : x ∈ Icc (-R) R := Ioc_subset_Icc_self hx
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg
          (add_nonneg (hnonneg x) (hε_pos n).le) _)]
        exact mul_le_mul (Real.rpow_le_rpow (add_nonneg (hnonneg x) (hε_pos n).le)
          (by linarith [hB_le x hx_icc, hε_le1 n]) (by linarith))
          (hM2_le x ⟨by linarith [hx_icc.1], by linarith [hx_icc.2]⟩)
          (abs_nonneg _) (Real.rpow_nonneg (by linarith) _)
      · exact ((hcont_pow1.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.add hε_tendsto)).mul_const _)
    have ht_rhs_bd : Tendsto (fun n : ℕ ↦
        (g R + ε n) ^ (p - 1) * deriv g R - (g (-R) + ε n) ^ (p - 1) * deriv g (-R))
        atTop (𝓝 (g R ^ (p - 1) * deriv g R - g (-R) ^ (p - 1) * deriv g (-R))) := by
      refine Tendsto.sub ?_ ?_
      · exact (hcont_pow1.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.add hε_tendsto)).mul_const _
      · exact (hcont_pow1.continuousAt.tendsto.comp
          (by simpa using tendsto_const_nhds.add hε_tendsto)).mul_const _
    have ht_rhs_int : Tendsto (fun n : ℕ ↦
        (p - 1) * ∫ x in (-R)..R, (g x + ε n) ^ (p - 2) * deriv g x ^ 2)
        atTop (𝓝 ((p - 1) * ∫ x in (-R)..R, g x ^ (p - 2) * deriv g x ^ 2)) := by
      refine tendsto_const_nhds.mul ?_
      simp_rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R)]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * M * (B + 1) ^ (p - 1))
        (fun n ↦ (((hg.continuous.add continuous_const).rpow_const fun x ↦
          Or.inl (by linarith [hnonneg x, hε_pos n] : g x + ε n ≠ 0)).mul
          (hg1_cd.continuous.pow 2)).aestronglyMeasurable)
        (continuous_const.integrableOn_Ioc) (fun n ↦ ?_) ?_
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ ?_)
        have hx_icc : x ∈ Icc (-R) R := Ioc_subset_Icc_self hx
        have hgxε : 0 < g x + ε n := by linarith [hnonneg x, hε_pos n]
        have hsq : deriv g x ^ 2 ≤ 2 * M * (g x + ε n) := by
          nlinarith [hlandau x hx_icc, hε_pos n, hM0]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hgxε.le _) (sq_nonneg _))]
        calc (g x + ε n) ^ (p - 2) * deriv g x ^ 2
            ≤ (g x + ε n) ^ (p - 2) * (2 * M * (g x + ε n)) :=
              mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hgxε.le _)
          _ = 2 * M * ((g x + ε n) ^ (p - 2) * (g x + ε n) ^ (1 : ℝ)) := by
              rw [Real.rpow_one]; ring
          _ = 2 * M * (g x + ε n) ^ (p - 1) := by
              rw [← Real.rpow_add hgxε, show p - 2 + 1 = p - 1 by ring]
          _ ≤ 2 * M * (B + 1) ^ (p - 1) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hgxε.le
                (by linarith [hB_le x hx_icc, hε_le1 n]) (by linarith)) (by positivity)
      · refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun x hx ↦ ?_)
        have hx_icc : x ∈ Icc (-R) R := Ioc_subset_Icc_self hx
        rcases (hnonneg x).eq_or_lt with hg0 | hg_pos
        · have hd0 : deriv g x = 0 := by
            have hle := hlandau x hx_icc; rw [← hg0, mul_zero] at hle
            exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
          simp [hd0]
        · exact ((continuousAt_id.rpow_const (Or.inl hg_pos.ne')).tendsto.comp
            (by simpa using tendsto_const_nhds.add hε_tendsto)).mul_const _
    exact tendsto_nhds_unique ht_lhs ((ht_rhs_bd.sub ht_rhs_int).congr fun n ↦ (hε_ibp n).symm)
  have hL : Tendsto (fun R : ℝ ↦ ∫ x in (-R)..R, g x ^ (p - 1) * deriv (deriv g) x)
      atTop (𝓝 (∫ x, g x ^ (p - 1) * deriv (deriv g) x)) :=
    intervalIntegral_tendsto_integral hint_diff tendsto_neg_atTop_atBot tendsto_id
  have hR_int : Tendsto (fun R : ℝ ↦ (p - 1) * ∫ x in (-R)..R, g x ^ (p - 2) * deriv g x ^ 2)
      atTop (𝓝 ((p - 1) * ∫ x, g x ^ (p - 2) * deriv g x ^ 2)) :=
    tendsto_const_nhds.mul
      (intervalIntegral_tendsto_integral hint_grad tendsto_neg_atTop_atBot tendsto_id)
  have hdec_pos : Tendsto (fun R : ℝ ↦ g R ^ (p - 1) * deriv g R) atTop (𝓝 0) :=
    hdec.mono_left IsOrderBornology.atTop_le_cobounded
  have hdec_neg : Tendsto (fun R : ℝ ↦ g (-R) ^ (p - 1) * deriv g (-R)) atTop (𝓝 0) :=
    hdec.comp (tendsto_neg_atTop_atBot.mono_right IsOrderBornology.atBot_le_cobounded)
  have hR_rhs : Tendsto (fun R : ℝ ↦ g R ^ (p - 1) * deriv g R - g (-R) ^ (p - 1) * deriv g (-R) -
      (p - 1) * ∫ x in (-R)..R, g x ^ (p - 2) * deriv g x ^ 2)
      atTop (𝓝 (-((p - 1) * ∫ x, g x ^ (p - 2) * deriv g x ^ 2))) := by
    simpa only [sub_zero, zero_sub] using (hdec_pos.sub hdec_neg).sub hR_int
  exact tendsto_nhds_unique hL (hR_rhs.congr'
    (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ (hR_ibp R hR).symm))

/-- **Whole-line `L^p` moment identity**:
For every `p ≥ 1` and every smooth decaying nonnegative solution `(aPos, aNeg, V)` of
`IsTwoChannelModel`,
`\frac{d}{dt} \int_\R a_+^p\,dx = -\nu p(p-1) \int_\R a_+^{p-2} (a_+)_x^2\,dx
+ (p+1)\int_\R a_+^{p+1}\,dx + \int_\R a_- a_+^p\,dx`. -/
theorem lp_moment_identity {ν p T₁ t₀ : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (hsol : IsTwoChannelModel ν (Ioo 0 T₁) aPos aNeg V) (hp : 1 ≤ p)
    (hnonneg : ∀ t ∈ Ioo 0 T₁, ∀ x, 0 ≤ aPos t x) (ht₀ : t₀ ∈ Ioo 0 T₁)
    (hdiff_t : ∀ t ∈ Ioo 0 T₁, ∀ x, DifferentiableAt ℝ (fun s ↦ aPos s x) t)
    (ha_cd : ∀ t ∈ Ioo 0 T₁, ContDiff ℝ 2 (aPos t))
    (hV_diff : ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (V t))
    (hInt_p : ∀ t ∈ Ioo 0 T₁, Integrable (fun x ↦ aPos t x ^ p))
    (hDom : ∃ δ > 0, Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T₁ ∧ ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x, |p * aPos t x ^ (p - 1) * timeDeriv aPos t x| ≤ bound x)
    (hInt_p1 : Integrable (fun x ↦ aPos t₀ x ^ (p + 1)))
    (hInt_cross : Integrable (fun x ↦ aNeg t₀ x * aPos t₀ x ^ p))
    (hInt_Vp' : Integrable (fun x ↦ V t₀ x * (p * aPos t₀ x ^ (p - 1) * spaceDeriv aPos t₀ x)))
    (hInt_grad : p ≠ 1 → Integrable (fun x ↦ aPos t₀ x ^ (p - 2) * spaceDeriv aPos t₀ x ^ 2))
    (hInt_diff : Integrable (fun x ↦ aPos t₀ x ^ (p - 1) * spaceDeriv2 aPos t₀ x))
    (hDec_Vp : Tendsto (fun x ↦ V t₀ x * aPos t₀ x ^ p) (cobounded ℝ) (𝓝 0))
    (hDec_grad : Tendsto (fun x ↦ aPos t₀ x ^ (p - 1) * spaceDeriv aPos t₀ x)
      (cobounded ℝ) (𝓝 0)) :
    HasDerivAt (fun t ↦ ∫ x, aPos t x ^ p)
      (-(ν * p * (p - 1) * ∫ x, aPos t₀ x ^ (p - 2) * spaceDeriv aPos t₀ x ^ 2) +
        (p + 1) * (∫ x, aPos t₀ x ^ (p + 1)) + ∫ x, aNeg t₀ x * aPos t₀ x ^ p) t₀ := by
  have hsol_pde := ((isTwoChannelModel_iff _ _ _ _ _).mp hsol).1
  obtain ⟨δ, hδ_pos, hδ_sub, bound, hbound_int, hbound⟩ := hDom
  have hs_nhds : Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun x ↦ aPos t x ^ p) volume := by
    filter_upwards [hs_nhds] with t ht; exact (hInt_p t (hδ_sub ht)).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ p * aPos t₀ x ^ (p - 1) * timeDeriv aPos t₀ x) volume :=
    (((continuous_rpow_sub_one_of_one_le hp (ha_cd t₀ ht₀).continuous).const_mul
      p).aestronglyMeasurable).mul (aestronglyMeasurable_timeDeriv_of_cont
      (fun t ht ↦ (ha_cd t ht).continuous) ht₀ (hdiff_t t₀ ht₀))
  have hderiv_int := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t x ↦ aPos t x ^ p) (F' := fun t x ↦ p * aPos t x ^ (p - 1) * timeDeriv aPos t x)
    hs_nhds hF_meas (hInt_p t₀ ht₀) hF'_meas
    (ae_of_all _ fun x t ht ↦ (Real.norm_eq_abs _).trans_le (hbound t ht x)) hbound_int
    (ae_of_all _ fun x t ht ↦ hasDerivAt_rpow_of_one_le hp
      (by simpa only [timeDeriv_def] using (hdiff_t t (hδ_sub ht) x).hasDerivAt))).2
  have ha1 : ∀ x, DifferentiableAt ℝ (aPos t₀) x := (ha_cd t₀ ht₀).differentiable (by norm_num)
  have hsp1_eq : spaceDeriv aPos t₀ = deriv (aPos t₀) := funext (spaceDeriv_def aPos t₀)
  have hsp2_eq : spaceDeriv2 aPos t₀ = deriv (spaceDeriv aPos t₀) :=
    funext fun x ↦ by rw [spaceDeriv2_def, hsp1_eq]
  have ha2 : ∀ x, DifferentiableAt ℝ (spaceDeriv aPos t₀) x := fun x ↦ by
    rw [hsp1_eq]
    exact (contDiffAt_deriv_of_succ (k := 1) (ha_cd t₀ ht₀).contDiffAt).differentiableAt one_ne_zero
  have hbot : (atBot : Filter ℝ) ≤ cobounded ℝ := IsOrderBornology.atBot_le_cobounded
  have htop : (atTop : Filter ℝ) ≤ cobounded ℝ := IsOrderBornology.atTop_le_cobounded
  have heq_Vp : (fun x ↦ spaceDeriv V t₀ x * aPos t₀ x ^ p) =
      fun x ↦ aPos t₀ x ^ (p + 1) + aNeg t₀ x * aPos t₀ x ^ p := funext fun x ↦ by
    rw [(hsol_pde t₀ ht₀ x).2.2, add_mul,
      ← rpow_sub_one_mul_self_of_nonneg hp (hnonneg t₀ ht₀ x)]
    congr 1
    exact (by ring : aPos t₀ x * (aPos t₀ x ^ (p - 1) * aPos t₀ x) = _).trans
      (rpow_sub_one_mul_sq_of_nonneg hp (hnonneg t₀ ht₀ x))
  have hibp_trans : ∫ x, V t₀ x * (p * aPos t₀ x ^ (p - 1) * spaceDeriv aPos t₀ x) =
      -((∫ x, aPos t₀ x ^ (p + 1)) + ∫ x, aNeg t₀ x * aPos t₀ x ^ p) := by
    have h1 := integral_mul_deriv_eq_deriv_mul
      (u := V t₀) (u' := spaceDeriv V t₀) (v := fun x ↦ aPos t₀ x ^ p)
      (v' := fun x ↦ p * aPos t₀ x ^ (p - 1) * spaceDeriv aPos t₀ x)
      (fun x _ ↦ by simpa only [spaceDeriv_def] using (hV_diff t₀ ht₀ x).hasDerivAt)
      (fun x _ ↦ hasDerivAt_rpow_of_one_le hp
        (by simpa only [spaceDeriv_def] using (ha1 x).hasDerivAt))
      hInt_Vp' (by change Integrable (fun x ↦ spaceDeriv V t₀ x * aPos t₀ x ^ p)
                   rw [heq_Vp]; exact hInt_p1.add hInt_cross)
      (hDec_Vp.mono_left hbot) (hDec_Vp.mono_left htop)
    rw [h1, show ∫ x, spaceDeriv V t₀ x * aPos t₀ x ^ p = _ by
      rw [heq_Vp, integral_add hInt_p1 hInt_cross]]; ring
  have hibp_diff : ν * p * ∫ x, aPos t₀ x ^ (p - 1) * spaceDeriv2 aPos t₀ x =
      -(ν * p * (p - 1) * ∫ x, aPos t₀ x ^ (p - 2) * spaceDeriv aPos t₀ x ^ 2) := by
    rcases hp.eq_or_lt with rfl | hp1
    · have h0 : ∫ x, spaceDeriv2 aPos t₀ x = 0 := by
        rw [hsp2_eq]
        exact (integral_of_hasDerivAt_of_tendsto (fun x ↦ (ha2 x).hasDerivAt)
          (by rw [← hsp2_eq]; simpa only [sub_self, Real.rpow_zero, one_mul] using hInt_diff)
          ((by simpa using hDec_grad : Tendsto (spaceDeriv aPos t₀) _ _).mono_left hbot)
          ((by simpa using hDec_grad : Tendsto (spaceDeriv aPos t₀) _ _).mono_left htop)).trans
          (sub_zero 0)
      simp [h0]
    · by_cases hp2 : p < 2
      · have h_ibp := integral_rpow_sub_one_mul_deriv2_of_Ioo hp1 hp2 (ha_cd t₀ ht₀)
          (hnonneg t₀ ht₀) (by simpa only [spaceDeriv_def] using hInt_grad hp1.ne')
          (by simpa only [spaceDeriv2_def] using hInt_diff)
          (by simpa only [spaceDeriv_def] using hDec_grad)
        have h_l : (fun x ↦ aPos t₀ x ^ (p - 1) * spaceDeriv2 aPos t₀ x) =
            fun x ↦ aPos t₀ x ^ (p - 1) * deriv (deriv (aPos t₀)) x :=
          funext fun x ↦ by rw [spaceDeriv2_def]
        have h_r : (fun x ↦ aPos t₀ x ^ (p - 2) * spaceDeriv aPos t₀ x ^ 2) =
            fun x ↦ aPos t₀ x ^ (p - 2) * deriv (aPos t₀) x ^ 2 :=
          funext fun x ↦ by rw [spaceDeriv_def]
        rw [h_l, h_ibp, h_r]; ring
      · have hp2' : 2 ≤ p := not_lt.mp hp2
        have h1 := integral_mul_deriv_eq_deriv_mul (u := fun x ↦ aPos t₀ x ^ (p - 1))
          (u' := fun x ↦ (p - 1) * aPos t₀ x ^ (p - 2) * spaceDeriv aPos t₀ x)
          (v := spaceDeriv aPos t₀) (v' := spaceDeriv2 aPos t₀)
          (fun x _ ↦ (((ha1 x).hasDerivAt.rpow_const (Or.inr (by linarith))).congr_deriv
            (by rw [spaceDeriv_def]; ring)))
          (fun x _ ↦ by rw [hsp2_eq]; exact (ha2 x).hasDerivAt) hInt_diff
          (by
            rw [show ((fun x ↦ (p - 1) * aPos t₀ x ^ (p - 2) * spaceDeriv aPos t₀ x) *
              spaceDeriv aPos t₀) = fun x ↦ (p - 1) * (aPos t₀ x ^ (p - 2) *
                spaceDeriv aPos t₀ x ^ 2) from funext fun x ↦ by dsimp only [Pi.mul_apply]; ring]
            exact (hInt_grad hp1.ne').const_mul (p - 1))
          (hDec_grad.mono_left hbot) (hDec_grad.mono_left htop)
        rw [h1, show ∫ x, ((p - 1) * aPos t₀ x ^ (p - 2) * spaceDeriv aPos t₀ x) *
            spaceDeriv aPos t₀ x = (p - 1) * ∫ x, aPos t₀ x ^ (p - 2) * spaceDeriv aPos t₀ x ^ 2 by
          rw [← integral_const_mul]; congr 1; funext x; ring]; ring
  refine hderiv_int.congr_deriv ?_
  have hpoint : (fun x ↦ p * aPos t₀ x ^ (p - 1) * timeDeriv aPos t₀ x) =
      fun x ↦ p * aPos t₀ x ^ (p + 1) + ν * p * (aPos t₀ x ^ (p - 1) * spaceDeriv2 aPos t₀ x) -
        V t₀ x * (p * aPos t₀ x ^ (p - 1) * spaceDeriv aPos t₀ x) := funext fun x ↦ by
    have hdt : timeDeriv aPos t₀ x =
        aPos t₀ x ^ 2 + ν * spaceDeriv2 aPos t₀ x - V t₀ x * spaceDeriv aPos t₀ x := by
      linarith [(hsol_pde t₀ ht₀ x).1]
    rw [hdt, ← rpow_sub_one_mul_sq_of_nonneg hp (hnonneg t₀ ht₀ x)]; ring
  have hint_a := hInt_p1.const_mul p
  have hint_b := hInt_diff.const_mul (ν * p)
  have hsub := integral_sub (hint_a.add hint_b) hInt_Vp'
  have hadd := integral_add hint_a hint_b
  simp only [Pi.add_apply] at hsub hadd
  rw [hpoint, hsub, hadd, integral_const_mul, integral_const_mul, hibp_diff, hibp_trans]; ring

/-- Symmetric `L^p` moment identity for the negative channel `aNeg` (`p ≥ 1`, `aNeg ≥ 0`). -/
theorem lp_moment_identity_neg {ν p T₁ t₀ : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (hsol : IsTwoChannelModel ν (Ioo 0 T₁) aPos aNeg V) (hp : 1 ≤ p)
    (hnonneg : ∀ t ∈ Ioo 0 T₁, ∀ x, 0 ≤ aNeg t x) (ht₀ : t₀ ∈ Ioo 0 T₁)
    (hdiff_t : ∀ t ∈ Ioo 0 T₁, ∀ x, DifferentiableAt ℝ (fun s ↦ aNeg s x) t)
    (ha_cd : ∀ t ∈ Ioo 0 T₁, ContDiff ℝ 2 (aNeg t))
    (hV_diff : ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (V t))
    (hInt_p : ∀ t ∈ Ioo 0 T₁, Integrable (fun x ↦ aNeg t x ^ p))
    (hDom : ∃ δ > 0, Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T₁ ∧ ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x, |p * aNeg t x ^ (p - 1) * timeDeriv aNeg t x| ≤ bound x)
    (hInt_p1 : Integrable (fun x ↦ aNeg t₀ x ^ (p + 1)))
    (hInt_cross : Integrable (fun x ↦ aPos t₀ x * aNeg t₀ x ^ p))
    (hInt_Vp' : Integrable (fun x ↦ V t₀ x * (p * aNeg t₀ x ^ (p - 1) * spaceDeriv aNeg t₀ x)))
    (hInt_grad : p ≠ 1 → Integrable (fun x ↦ aNeg t₀ x ^ (p - 2) * spaceDeriv aNeg t₀ x ^ 2))
    (hInt_diff : Integrable (fun x ↦ aNeg t₀ x ^ (p - 1) * spaceDeriv2 aNeg t₀ x))
    (hDec_Vp : Tendsto (fun x ↦ V t₀ x * aNeg t₀ x ^ p) (cobounded ℝ) (𝓝 0))
    (hDec_grad : Tendsto (fun x ↦ aNeg t₀ x ^ (p - 1) * spaceDeriv aNeg t₀ x)
      (cobounded ℝ) (𝓝 0)) :
    HasDerivAt (fun t ↦ ∫ x, aNeg t x ^ p)
      (-(ν * p * (p - 1) * ∫ x, aNeg t₀ x ^ (p - 2) * spaceDeriv aNeg t₀ x ^ 2) +
        (p + 1) * (∫ x, aNeg t₀ x ^ (p + 1)) + ∫ x, aPos t₀ x * aNeg t₀ x ^ p) t₀ :=
  lp_moment_identity hsol.symm hp hnonneg ht₀ hdiff_t ha_cd hV_diff hInt_p hDom hInt_p1 hInt_cross
    hInt_Vp' hInt_grad hInt_diff hDec_Vp hDec_grad

/-- **Whole-line channel mass identity**:
Setting `p = 1` in `lp_moment_identity` gives
`\frac{d}{dt} \int_\R a_+\,dx = 2 \int_\R a_+^2\,dx + \int_\R a_+ a_-\,dx`. -/
theorem mass_identity {ν T₁ t₀ : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (hsol : IsTwoChannelModel ν (Ioo 0 T₁) aPos aNeg V)
    (hnonneg : ∀ t ∈ Ioo 0 T₁, ∀ x, 0 ≤ aPos t x) (ht₀ : t₀ ∈ Ioo 0 T₁)
    (hdiff_t : ∀ t ∈ Ioo 0 T₁, ∀ x, DifferentiableAt ℝ (fun s ↦ aPos s x) t)
    (ha_cd : ∀ t ∈ Ioo 0 T₁, ContDiff ℝ 2 (aPos t))
    (hV_diff : ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (V t)) (hInt : ∀ t ∈ Ioo 0 T₁, Integrable (aPos t))
    (hDom : ∃ δ > 0, Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T₁ ∧ ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x, |timeDeriv aPos t x| ≤ bound x)
    (hInt_sq : Integrable (fun x ↦ aPos t₀ x ^ 2))
    (hInt_cross : Integrable (fun x ↦ aPos t₀ x * aNeg t₀ x))
    (hInt_Vx : Integrable (fun x ↦ V t₀ x * spaceDeriv aPos t₀ x))
    (hInt_xx : Integrable (fun x ↦ spaceDeriv2 aPos t₀ x))
    (hDec_Va : Tendsto (fun x ↦ V t₀ x * aPos t₀ x) (cobounded ℝ) (𝓝 0))
    (hDec_ax : Tendsto (fun x ↦ spaceDeriv aPos t₀ x) (cobounded ℝ) (𝓝 0)) :
    HasDerivAt (fun t ↦ ∫ x, aPos t x)
      (2 * (∫ x, aPos t₀ x ^ 2) + ∫ x, aPos t₀ x * aNeg t₀ x) t₀ := by
  obtain ⟨δ, hδ_pos, hδ_sub, bound, hbound_int, hbound⟩ := hDom
  have h2 : (1 : ℝ) + 1 = 2 := by norm_num
  have hLp := lp_moment_identity (p := 1) hsol le_rfl hnonneg ht₀ hdiff_t ha_cd hV_diff
    (fun t ht ↦ by simpa only [Real.rpow_one] using hInt t ht)
    ⟨δ, hδ_pos, hδ_sub, bound, hbound_int, fun t ht x ↦ by
      simpa only [sub_self, Real.rpow_zero, one_mul] using hbound t ht x⟩
    (by simpa only [h2, Real.rpow_two] using hInt_sq)
    (by simpa only [Real.rpow_one, mul_comm (aNeg t₀ _)] using hInt_cross)
    (by simpa only [sub_self, Real.rpow_zero, one_mul] using hInt_Vx) (fun h ↦ absurd rfl h)
    (by simpa only [sub_self, Real.rpow_zero, one_mul] using hInt_xx)
    (by simpa only [Real.rpow_one] using hDec_Va)
    (by simpa only [sub_self, Real.rpow_zero, one_mul] using hDec_ax)
  rw [show (fun t ↦ ∫ x, aPos t x ^ (1 : ℝ)) = fun t ↦ ∫ x, aPos t x from
    funext fun t ↦ by simp only [Real.rpow_one]] at hLp
  refine hLp.congr_deriv ?_
  have hcross_eq : ∫ x, aNeg t₀ x * aPos t₀ x ^ (1 : ℝ) = ∫ x, aPos t₀ x * aNeg t₀ x := by
    congr 1; funext x; simp [mul_comm]
  simp only [sub_self, mul_zero, zero_mul, neg_zero, zero_add, h2, Real.rpow_two, hcross_eq]

/-- Symmetric whole-line mass identity for the negative channel `aNeg`. -/
theorem mass_identity_neg {ν T₁ t₀ : ℝ} {aPos aNeg V : ℝ → ℝ → ℝ}
    (hsol : IsTwoChannelModel ν (Ioo 0 T₁) aPos aNeg V)
    (hnonneg : ∀ t ∈ Ioo 0 T₁, ∀ x, 0 ≤ aNeg t x) (ht₀ : t₀ ∈ Ioo 0 T₁)
    (hdiff_t : ∀ t ∈ Ioo 0 T₁, ∀ x, DifferentiableAt ℝ (fun s ↦ aNeg s x) t)
    (ha_cd : ∀ t ∈ Ioo 0 T₁, ContDiff ℝ 2 (aNeg t))
    (hV_diff : ∀ t ∈ Ioo 0 T₁, Differentiable ℝ (V t)) (hInt : ∀ t ∈ Ioo 0 T₁, Integrable (aNeg t))
    (hDom : ∃ δ > 0, Ioo (t₀ - δ) (t₀ + δ) ⊆ Ioo 0 T₁ ∧ ∃ bound : ℝ → ℝ, Integrable bound ∧
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x, |timeDeriv aNeg t x| ≤ bound x)
    (hInt_sq : Integrable (fun x ↦ aNeg t₀ x ^ 2))
    (hInt_cross : Integrable (fun x ↦ aNeg t₀ x * aPos t₀ x))
    (hInt_Vx : Integrable (fun x ↦ V t₀ x * spaceDeriv aNeg t₀ x))
    (hInt_xx : Integrable (fun x ↦ spaceDeriv2 aNeg t₀ x))
    (hDec_Va : Tendsto (fun x ↦ V t₀ x * aNeg t₀ x) (cobounded ℝ) (𝓝 0))
    (hDec_ax : Tendsto (fun x ↦ spaceDeriv aNeg t₀ x) (cobounded ℝ) (𝓝 0)) :
    HasDerivAt (fun t ↦ ∫ x, aNeg t x)
      (2 * (∫ x, aNeg t₀ x ^ 2) + ∫ x, aNeg t₀ x * aPos t₀ x) t₀ :=
  mass_identity hsol.symm hnonneg ht₀ hdiff_t ha_cd hV_diff hInt hDom hInt_sq hInt_cross
    hInt_Vx hInt_xx hDec_Va hDec_ax

end LpMoments

section ContinuationBounds

/-- **Exponential mass bound**:
If `M : ℝ → ℝ` is continuous on `[0, T₁]`, differentiable on `(0, T₁)`, and satisfies
`M'(t) ≤ 3 A M(t)` on `(0, T₁)`, then `M(t) ≤ M(0) \exp(3 A t)` on `[0, T₁]`. -/
theorem mass_apriori_bound {A T₁ : ℝ} {M : ℝ → ℝ} (hcont : ContinuousOn M (Icc 0 T₁))
    (hdiff : ∀ t ∈ Ioo 0 T₁, DifferentiableAt ℝ M t)
    (hderiv : ∀ t ∈ Ioo 0 T₁, deriv M t ≤ 3 * A * M t) :
    ∀ t ∈ Icc 0 T₁, M t ≤ M 0 * Real.exp (3 * A * t) := by
  let f : ℝ → ℝ := fun t ↦ M t * Real.exp (-(3 * A * t))
  have hf_deriv : ∀ t ∈ Ioo 0 T₁,
      HasDerivAt f ((deriv M t - 3 * A * M t) * Real.exp (-(3 * A * t))) t := fun t ht ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(3 * A * s)))
        (Real.exp (-(3 * A * t)) * (-(3 * A))) t :=
      (((hasDerivAt_id t).const_mul (3 * A)).neg.exp).congr_deriv (by simp)
    exact ((hdiff t ht).hasDerivAt.mul hexp).congr_deriv (by ring)
  have hf_anti : AntitoneOn f (Icc 0 T₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T₁)
      (hcont.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn)
      (by rw [interior_Icc]
          exact fun t ht ↦ (hf_deriv t ht).differentiableAt.differentiableWithinAt)
      (by rw [interior_Icc]; intro t ht; rw [(hf_deriv t ht).deriv]
          exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hderiv t ht)) (Real.exp_pos _).le)
  intro t ht
  have hle : M t * Real.exp (-(3 * A * t)) ≤ M 0 := by
    simpa [f] using hf_anti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  calc M t = (M t * Real.exp (-(3 * A * t))) * Real.exp (3 * A * t) := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ M 0 * Real.exp (3 * A * t) := mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le

/-- **Channel mass bound from the two-channel mass identity**:
When `0 ≤ a_+ ≤ A` and `0 ≤ a_- ≤ A`, the differential identity `M_j' = 2 \int a_j^2 + \int a_j a_k`
implies `M_j'(t) ≤ 3 A M_j(t)` and hence `M_j(t) ≤ M_j(0) \exp(3 A t)` on `[0, T₁]`. -/
theorem mass_apriori_bound_of_twoChannel {A T₁ : ℝ} {aPos aNeg : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (fun t ↦ ∫ x, aPos t x) (Icc 0 T₁))
    (hderiv : ∀ t ∈ Ioo 0 T₁,
      HasDerivAt (fun s ↦ ∫ x, aPos s x) (2 * (∫ x, aPos t x ^ 2) + ∫ x, aPos t x * aNeg t x) t)
    (hnonneg : ∀ t ∈ Ioo 0 T₁, ∀ x, 0 ≤ aPos t x) (haPos_le : ∀ t ∈ Ioo 0 T₁, ∀ x, aPos t x ≤ A)
    (haNeg_le : ∀ t ∈ Ioo 0 T₁, ∀ x, aNeg t x ≤ A) (hInt : ∀ t ∈ Ioo 0 T₁, Integrable (aPos t))
    (hInt_sq : ∀ t ∈ Ioo 0 T₁, Integrable (fun x ↦ aPos t x ^ 2))
    (hInt_cross : ∀ t ∈ Ioo 0 T₁, Integrable (fun x ↦ aPos t x * aNeg t x)) :
    ∀ t ∈ Icc 0 T₁, ∫ x, aPos t x ≤ (∫ x, aPos 0 x) * Real.exp (3 * A * t) := by
  refine mass_apriori_bound hcont (fun t ht ↦ (hderiv t ht).differentiableAt) fun t ht ↦ ?_
  rw [(hderiv t ht).deriv]
  have h1 : ∫ x, aPos t x ^ 2 ≤ A * ∫ x, aPos t x := by
    rw [← integral_const_mul]
    exact integral_mono (hInt_sq t ht) ((hInt t ht).const_mul A) fun x ↦ by
      nlinarith [hnonneg t ht x, haPos_le t ht x]
  have h2 : ∫ x, aPos t x * aNeg t x ≤ A * ∫ x, aPos t x := by
    rw [← integral_const_mul]
    exact integral_mono (hInt_cross t ht) ((hInt t ht).const_mul A) fun x ↦ by
      nlinarith [hnonneg t ht x, haNeg_le t ht x]
  linarith

/-- **Velocity a priori bound**:
If `V(0, t) = 0`, `V_x = a_+ + a_-`, and `a_+, a_- ≥ 0` are integrable on `ℝ`, then
`|V(x, t)| ≤ \int_\R a_+(y, t)\,dy + \int_\R a_-(y, t)\,dy` for all `x ∈ ℝ`. -/
theorem velocity_apriori_bound {aPos aNeg V : ℝ → ℝ → ℝ} {t : ℝ} (hV0 : V t 0 = 0)
    (hVx : ∀ x, HasDerivAt (V t) (aPos t x + aNeg t x) x)
    (haPos_nonneg : ∀ x, 0 ≤ aPos t x) (haNeg_nonneg : ∀ x, 0 ≤ aNeg t x)
    (haPos_int : Integrable (aPos t)) (haNeg_int : Integrable (aNeg t)) :
    ∀ x, |V t x| ≤ (∫ y, aPos t y) + (∫ y, aNeg t y) := by
  have hsum_int : Integrable (fun y ↦ aPos t y + aNeg t y) := haPos_int.add haNeg_int
  have hsum_nonneg : ∀ y, 0 ≤ aPos t y + aNeg t y := fun y ↦
    add_nonneg (haPos_nonneg y) (haNeg_nonneg y)
  have hseg : ∀ {a b : ℝ}, a ≤ b → ∫ y in a..b, (aPos t y + aNeg t y) ≤
      (∫ y, aPos t y) + (∫ y, aNeg t y) := fun hab ↦ by
    rw [intervalIntegral.integral_of_le hab, ← integral_add haPos_int haNeg_int]
    exact setIntegral_le_integral hsum_int (ae_of_all _ hsum_nonneg)
  intro x
  rcases le_or_gt 0 x with hx | hx
  · have hftc : ∫ y in (0 : ℝ)..x, (aPos t y + aNeg t y) = V t x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hVx y)
        hsum_int.integrableOn.intervalIntegrable, hV0, sub_zero]
    have hV_nonneg : 0 ≤ V t x := by
      rw [← hftc, intervalIntegral.integral_of_le hx]
      exact setIntegral_nonneg measurableSet_Ioc fun y _ ↦ hsum_nonneg y
    rw [abs_of_nonneg hV_nonneg, ← hftc]; exact hseg hx
  · have hftc : ∫ y in x..(0 : ℝ), (aPos t y + aNeg t y) = -V t x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hVx y)
        hsum_int.integrableOn.intervalIntegrable, hV0, zero_sub]
    have hV_nonpos : 0 ≤ -V t x := by
      rw [← hftc, intervalIntegral.integral_of_le hx.le]
      exact setIntegral_nonneg measurableSet_Ioc fun y _ ↦ hsum_nonneg y
    rw [abs_of_nonpos (by linarith), ← hftc]; exact hseg hx.le

/-- Coordinate equivalence between `EuclideanSpace ℝ (Fin 1)` and `ℝ`. -/
private abbrev coord1D : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] ℝ :=
  PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 ↦ ℝ

private lemma sum_mul_fderiv_fderiv_add_fderiv_comp_coord1D (f : ℝ → ℝ) (A B : ℝ)
    (z : EuclideanSpace ℝ (Fin 1)) :
    ∑ i, ∑ j, Matrix.of (fun _ _ : Fin 1 ↦ A) i j *
        fderiv ℝ (fderiv ℝ (f ∘ coord1D)) z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
      fderiv ℝ (f ∘ coord1D) z (EuclideanSpace.single 0 B) =
      A * deriv (deriv f) (coord1D z) + B * deriv f (coord1D z) := by
  rw [coord1D.comp_right_fderiv]; simp [coord1D.fderiv_fderiv_comp_right_apply]

/-- Whole-line two-sided parabolic a priori bound deduced from
`TauCeti.PDE` whole-space maximum principle. -/
private lemma wholeLine_parabolic_abs_le {a b c u : ℝ → ℝ → ℝ} {T Lam β γ M F : ℝ}
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, 0 ≤ a t x)
    (ha' : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, a t x ≤ Lam * (1 + x ^ 2))
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |b t x| ≤ β * (1 + |x|))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ) (hγ : 0 ≤ γ)
    (hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hbdd : BddAbove (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hbdd' : BddBelow (Function.uncurry u '' Icc 0 T ×ˢ univ))
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, |deriv (fun s ↦ u s x) t -
      (a t x * deriv (deriv (u t)) x + b t x * deriv (u t) x + c t x * u t x)| ≤ F)
    (hinit : ∀ x, |u 0 x| ≤ M) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, |u t x| ≤ Real.exp (γ * t) * (M + t * F) := by
  have hnorm (z : EuclideanSpace ℝ (Fin 1)) : ‖z‖ = |coord1D z| := by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hop (t : ℝ) (z : EuclideanSpace ℝ (Fin 1)) :
      deriv (fun s ↦ (u s ∘ coord1D) z) t -
        (∑ i, ∑ j, Matrix.of (fun _ _ : Fin 1 ↦ a t (coord1D z)) i j *
            fderiv ℝ (fderiv ℝ (u t ∘ coord1D)) z (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1) +
          fderiv ℝ (u t ∘ coord1D) z (EuclideanSpace.single 0 (b t (coord1D z))) +
          c t (coord1D z) * (u t ∘ coord1D) z) =
      deriv (fun s ↦ u s (coord1D z)) t - (a t (coord1D z) * deriv (deriv (u t)) (coord1D z) +
        b t (coord1D z) * deriv (u t) (coord1D z) + c t (coord1D z) * u t (coord1D z)) := by
    rw [sum_mul_fderiv_fderiv_add_fderiv_comp_coord1D]; rfl
  have h := open TauCeti.PDE in
    abs_le_exp_mul_mul_add_mul_of_abs_deriv_sub_sum_mul_fderiv_fderiv_add_fderiv_add_mul_le
      (a := fun t z ↦ Matrix.of fun _ _ ↦ a t (coord1D z))
      (b := fun t z ↦ EuclideanSpace.single 0 (b t (coord1D z)))
      (c := fun t z ↦ c t (coord1D z))
      (u := fun t ↦ u t ∘ coord1D) (Lam := Lam) (β := β) (γ := γ) (M := M) (F := F)
      (fun t ht z ξ ↦ by
        simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
          Fin.sum_univ_one]
        nlinarith [ha ht (coord1D z), mul_self_nonneg (ξ 0)])
      (fun t ht z ↦ by simpa [Matrix.trace_fin_one, hnorm] using ha' ht (coord1D z))
      (fun t ht z ↦ by simpa [hnorm] using hb ht (coord1D z)) (fun t ht z ↦ hc ht (coord1D z)) hγ
      (hcont.comp (continuous_id.prodMap coord1D.continuous).continuousOn
        fun p hp ↦ ⟨hp.1, mem_univ _⟩)
      (hbdd.mono <| by rintro _ ⟨⟨t, z⟩, hp, rfl⟩; exact ⟨(t, coord1D z), ⟨hp.1, mem_univ _⟩, rfl⟩)
      (hbdd'.mono <| by rintro _ ⟨⟨t, z⟩, hp, rfl⟩; exact ⟨(t, coord1D z), ⟨hp.1, mem_univ _⟩, rfl⟩)
      (fun t ht z ↦ (hcd ht (coord1D z)).comp z coord1D.contDiff.contDiffAt)
      (fun t ht z ↦ hdiff ht (coord1D z)) (fun t ht z ↦ by simpa only [hop] using hP ht (coord1D z))
      (fun z ↦ hinit (coord1D z))
  intro t ht x; simpa using h ht (coord1D.symm x)

private lemma contDiff_slice_of_contDiffAt {f : ℝ → ℝ → ℝ} {k : ℕ} {t x : ℝ}
    (hf : ContDiffAt ℝ (k : WithTop ℕ∞) (Function.uncurry f) (t, x)) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (f t) x :=
  hf.comp x (contDiffAt_const.prodMk contDiffAt_id)

private lemma contDiffAt_timeDeriv_slice {k : ℕ} {f : ℝ → ℝ → ℝ} {t x : ℝ}
    (hf : ContDiffAt ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry f) (t, x)) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (timeDeriv f t) x := by
  have hclm : ContDiffAt ℝ (k : WithTop ℕ∞)
      (fun p : ℝ × ℝ ↦ fderiv ℝ (Function.uncurry f) p (1, 0)) (t, x) :=
    (hf.fderiv_right (m := (k : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const
  have heq : timeDeriv f t =ᶠ[𝓝 x] fun y ↦ fderiv ℝ (Function.uncurry f) (t, y) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hf.eventually (mt WithTop.coe_inj.mp (ENat.natCast_ne_top (k + 1))))] with y hy
    have hd := ((hy.differentiableAt (by norm_cast)).hasFDerivAt.comp t
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) t y)).hasDerivAt
    simpa [Function.comp_def, timeDeriv_def] using hd.deriv
  exact (hclm.comp x (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq heq

/-- **Linearized PDE for first spatial derivatives**:
Differentiating the `a_+` equation in `x` gives
`(h_+)_t + V (h_+)_x = \nu (h_+)_{xx} + (a_+ - a_-) h_+` for `h_+ = (a_+)_x`. -/
theorem first_deriv_pde {ν : ℝ} {T : Set ℝ} (hT : IsOpen T) {aPos aNeg V : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ 3 (Function.uncurry aPos) (T ×ˢ univ))
    (hV : ∀ t ∈ T, Differentiable ℝ (V t)) (hsol : IsTwoChannelModel ν T aPos aNeg V) :
    ∀ t ∈ T, ∀ x,
      timeDeriv (spaceDeriv aPos) t x + V t x * spaceDeriv (spaceDeriv aPos) t x =
        ν * spaceDeriv2 (spaceDeriv aPos) t x + (aPos t x - aNeg t x) * spaceDeriv aPos t x := by
  have hsol_pde := ((isTwoChannelModel_iff _ _ _ _ _).mp hsol).1
  intro t ht x
  have hAt3 : ContDiffAt ℝ 3 (Function.uncurry aPos) (t, x) :=
    hp.contDiffAt ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have ha_sl : ContDiffAt ℝ (3 : WithTop ℕ∞) (aPos t) x := contDiff_slice_of_contDiffAt hAt3
  have hd1 : ContDiffAt ℝ (2 : WithTop ℕ∞) (deriv (aPos t)) x := contDiffAt_deriv_of_succ ha_sl
  have hd2 : ContDiffAt ℝ (1 : WithTop ℕ∞) (deriv (deriv (aPos t))) x :=
    contDiffAt_deriv_of_succ hd1
  have hsp1_eq : spaceDeriv aPos t = deriv (aPos t) := funext (spaceDeriv_def aPos t)
  have hsp2_eq : spaceDeriv2 aPos t = deriv (deriv (aPos t)) := funext (spaceDeriv2_def aPos t)
  have hx_sp : DifferentiableAt ℝ (spaceDeriv aPos t) x := by
    rw [hsp1_eq]; exact hd1.differentiableAt (by norm_num)
  have hxx_sp : DifferentiableAt ℝ (spaceDeriv2 aPos t) x := by
    rw [hsp2_eq]; exact hd2.differentiableAt one_ne_zero
  have ht_sp : DifferentiableAt ℝ (timeDeriv aPos t) x :=
    (contDiffAt_timeDeriv_slice (k := 2) hAt3).differentiableAt (by norm_num)
  have hV_prod : HasDerivAt (fun y ↦ V t y * spaceDeriv aPos t y)
      (spaceDeriv V t x * spaceDeriv aPos t x + V t x * spaceDeriv2 aPos t x) x := by
    have h1 := (hV t ht x).hasDerivAt.fun_mul hx_sp.hasDerivAt
    rw [hsp1_eq] at h1; simpa only [spaceDeriv_def, spaceDeriv2_def] using h1
  have hsq : HasDerivAt (fun y ↦ aPos t y ^ 2) (2 * aPos t x * spaceDeriv aPos t x) x := by
    convert (ha_sl.differentiableAt (by norm_num)).hasDerivAt.fun_pow 2 using 1
    rw [spaceDeriv_def]; ring
  have hres : HasDerivAt
      (fun y ↦ timeDeriv aPos t y + V t y * spaceDeriv aPos t y -
        (aPos t y ^ 2 + ν * spaceDeriv2 aPos t y))
      (spaceDeriv (timeDeriv aPos) t x +
        (spaceDeriv V t x * spaceDeriv aPos t x + V t x * spaceDeriv2 aPos t x) -
        (2 * aPos t x * spaceDeriv aPos t x + ν * spaceDeriv (spaceDeriv2 aPos) t x)) x := by
    refine ((ht_sp.hasDerivAt.fun_add hV_prod).fun_sub
      (hsq.fun_add (hxx_sp.hasDerivAt.const_mul ν))).congr_deriv ?_
    simp only [spaceDeriv_def]
  have hconst : (fun y ↦ timeDeriv aPos t y + V t y * spaceDeriv aPos t y -
      (aPos t y ^ 2 + ν * spaceDeriv2 aPos t y)) = fun _ ↦ 0 := funext fun y ↦ by
    linarith [(hsol_pde t ht y).1]
  have hd0 : spaceDeriv (timeDeriv aPos) t x +
      (spaceDeriv V t x * spaceDeriv aPos t x + V t x * spaceDeriv2 aPos t x) -
      (2 * aPos t x * spaceDeriv aPos t x + ν * spaceDeriv (spaceDeriv2 aPos) t x) = 0 := by
    have h := hres.deriv; rw [hconst, deriv_const x (0 : ℝ)] at h; exact h.symm
  rw [← timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv (hAt3.of_le (by norm_num)),
    spaceDeriv_spaceDeriv2_eq_spaceDeriv2_spaceDeriv,
    spaceDeriv2_eq_spaceDeriv_spaceDeriv, (hsol_pde t ht x).2.2] at hd0
  linear_combination hd0

/-- **First spatial derivative a priori bound**:
Applying the whole-line parabolic maximum principle to the linearized derivative PDE gives
`|(a_j)_x(t, x)| ≤ H_0 \exp(2 A t)` on `[0, T₁] × ℝ` whenever `|a_+|, |a_-| ≤ A`. -/
theorem first_deriv_apriori_bound {ν A β H₀ T₁ : ℝ} (hν : 0 ≤ ν) (hA : 0 ≤ A)
    {aPos aNeg V : ℝ → ℝ → ℝ}
    (hcont : ContinuousOn (Function.uncurry (spaceDeriv aPos)) (Icc 0 T₁ ×ˢ univ))
    (hbdd : ∃ B, ∀ t ∈ Icc 0 T₁, ∀ x, |spaceDeriv aPos t x| ≤ B)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, ContDiffAt ℝ 2 (spaceDeriv aPos t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, DifferentiableAt ℝ (fun s ↦ spaceDeriv aPos s x) t)
    (hpde : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x,
      timeDeriv (spaceDeriv aPos) t x + V t x * spaceDeriv (spaceDeriv aPos) t x =
        ν * spaceDeriv2 (spaceDeriv aPos) t x + (aPos t x - aNeg t x) * spaceDeriv aPos t x)
    (haPos_bdd : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, |aPos t x| ≤ A)
    (haNeg_bdd : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, |aNeg t x| ≤ A)
    (hV_bdd : ∀ ⦃t⦄, t ∈ Ioo 0 T₁ → ∀ x, |V t x| ≤ β * (1 + |x|))
    (hinit : ∀ x, |spaceDeriv aPos 0 x| ≤ H₀) :
    ∀ t ∈ Icc 0 T₁, ∀ x, |spaceDeriv aPos t x| ≤ H₀ * Real.exp (2 * A * t) := by
  obtain ⟨B, hB⟩ := hbdd
  have hbound := wholeLine_parabolic_abs_le
    (a := fun _ _ ↦ ν) (b := fun t x ↦ -V t x) (c := fun t x ↦ aPos t x - aNeg t x)
    (u := spaceDeriv aPos) (T := T₁) (Lam := ν) (β := β) (γ := 2 * A) (M := H₀) (F := 0)
    (fun _ _ _ ↦ hν) (fun _ _ x ↦ by nlinarith [sq_nonneg x])
    (fun t ht x ↦ by simpa [abs_neg] using hV_bdd ht x)
    (fun t ht x ↦ by linarith [(abs_le.mp (haPos_bdd ht x)).2, (abs_le.mp (haNeg_bdd ht x)).1])
    (by positivity) hcont ⟨B, by rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩; exact (abs_le.mp (hB t ht x)).2⟩
    ⟨-B, by rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩; exact (abs_le.mp (hB t ht x)).1⟩ hcd hdiff
    (fun t ht x ↦ by
      have heq := hpde ht x; rw [timeDeriv_def, spaceDeriv_def, spaceDeriv2_def] at heq
      rw [show deriv (fun s ↦ spaceDeriv aPos s x) t -
          (ν * deriv (deriv (spaceDeriv aPos t)) x + (-V t x) * deriv (spaceDeriv aPos t) x +
            (aPos t x - aNeg t x) * spaceDeriv aPos t x) = 0 by linarith, abs_zero]) hinit
  exact fun t ht x ↦ by simpa [mul_comm (Real.exp (2 * A * t)) H₀] using hbound ht x

/-- Lower-order commutator remainder `P_{j,n}` in the `n`-times differentiated two-channel
PDE, containing only spatial derivatives of `a_+` and `a_-` of order `< n`. -/
def higherDerivRem (aSelf aOther : ℝ → ℝ → ℝ) (n : ℕ) (t x : ℝ) : ℝ :=
  (∑ i ∈ Finset.Ioo 0 n,
    (n.choose i : ℝ) * iteratedDeriv i (aSelf t) x * iteratedDeriv (n - i) (aSelf t) x) -
  ∑ k ∈ Finset.Icc 2 n,
    (n.choose k : ℝ) * iteratedDeriv (k - 1) (fun y ↦ aSelf t y + aOther t y) x *
      iteratedDeriv (n - k + 1) (aSelf t) x

/-- Definitional formula for `higherDerivRem`. -/
theorem higherDerivRem_def (aSelf aOther : ℝ → ℝ → ℝ) (n : ℕ) (t x : ℝ) :
    higherDerivRem aSelf aOther n t x =
      (∑ i ∈ Finset.Ioo 0 n,
        (n.choose i : ℝ) * iteratedDeriv i (aSelf t) x * iteratedDeriv (n - i) (aSelf t) x) -
      ∑ k ∈ Finset.Icc 2 n,
        (n.choose k : ℝ) * iteratedDeriv (k - 1) (fun y ↦ aSelf t y + aOther t y) x *
          iteratedDeriv (n - k + 1) (aSelf t) x := by rfl

/-- `higherDerivRem` vanishes at order `n = 0`. -/
@[simp] theorem higherDerivRem_zero (aSelf aOther : ℝ → ℝ → ℝ) (t x : ℝ) :
    higherDerivRem aSelf aOther 0 t x = 0 := by simp [higherDerivRem]

/-- `higherDerivRem` vanishes at order `n = 1`. -/
@[simp] theorem higherDerivRem_one (aSelf aOther : ℝ → ℝ → ℝ) (t x : ℝ) :
    higherDerivRem aSelf aOther 1 t x = 0 := by
  simp [higherDerivRem, show Finset.Ioo 0 1 = ∅ by decide]

private lemma contDiffOn_iteratedDeriv_space {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S)
    (hslice : ∀ p ∈ S, ∀ y, (p.1, y) ∈ S) {f : ℝ → ℝ → ℝ} {n k : ℕ}
    (hf : ContDiffOn ℝ ((n + k : ℕ) : WithTop ℕ∞) (Function.uncurry f) S) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (Function.uncurry fun s y ↦ iteratedDeriv n (f s) y) S := by
  induction n generalizing k with
  | zero => simpa [Function.uncurry_def] using hf
  | succ n ih =>
    have ih' : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞)
        (Function.uncurry fun s y ↦ iteratedDeriv n (f s) y) S := by
      convert ih (k := k + 1) (by
        rw [show ((n + (k + 1) : ℕ) : WithTop ℕ∞) = ((n + 1 + k : ℕ) : _) by congr 1; ring]
        exact hf) using 2
    refine ((ih'.fderivWithin hS (by norm_cast)).clm_apply
      (contDiffOn_const (c := ((0 : ℝ), (1 : ℝ))))).congr fun p hp ↦ ?_
    have hd : HasDerivAt (fun y ↦ iteratedDeriv n (f p.1) y)
        (fderivWithin ℝ (Function.uncurry fun s y ↦ iteratedDeriv n (f s) y) S p (0, 1)) p.2 := by
      simpa [Function.comp_def] using
        (ih'.differentiableOn (by norm_cast) p hp).hasFDerivWithinAt.comp_hasDerivAt p.2
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2).hasDerivAt
          (Filter.Eventually.of_forall (hslice p hp))
    rw [Function.uncurry_apply_pair, iteratedDeriv_succ, hd.deriv]

private lemma contDiffAt_iteratedDeriv_space {T : Set ℝ} (hT : IsOpen T) {f : ℝ → ℝ → ℝ}
    {n k : ℕ} (hf : ContDiffOn ℝ ((n + k : ℕ) : WithTop ℕ∞) (Function.uncurry f) (T ×ˢ univ))
    {t : ℝ} (ht : t ∈ T) (x : ℝ) :
    ContDiffAt ℝ (k : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ iteratedDeriv n (f p.1) p.2) (t, x) :=
  (contDiffOn_iteratedDeriv_space (hT.uniqueDiffOn.prod uniqueDiffOn_univ)
    (fun _ hp y ↦ ⟨hp.1, mem_univ y⟩) hf).contDiffAt
    ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)

private lemma timeDeriv_iteratedDeriv_comm {T : Set ℝ} (hT : IsOpen T) {f : ℝ → ℝ → ℝ} {n : ℕ}
    (hf : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) (Function.uncurry f) (T ×ˢ univ))
    {t : ℝ} (ht : t ∈ T) (x : ℝ) :
    timeDeriv (fun s y ↦ iteratedDeriv n (f s) y) t x = iteratedDeriv n (timeDeriv f t) x := by
  induction n generalizing x with
  | zero => simp [timeDeriv_def]
  | succ n ih =>
    have hAt : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ iteratedDeriv n (f p.1) p.2) (t, x) := by
      convert contDiffAt_iteratedDeriv_space hT
        (hf.of_le (by norm_cast; omega : ((n + 2 : ℕ) : WithTop ℕ∞) ≤ ((n + 1 + 2 : ℕ) : _)))
        ht x using 2
    have hswap := timeDeriv_spaceDeriv_eq_spaceDeriv_timeDeriv
      (f := fun s y ↦ iteratedDeriv n (f s) y) hAt
    rw [spaceDeriv_def] at hswap
    calc timeDeriv (fun s y ↦ iteratedDeriv (n + 1) (f s) y) t x
        = timeDeriv (spaceDeriv (fun s y ↦ iteratedDeriv n (f s) y)) t x := by
          simp only [timeDeriv_def, iteratedDeriv_succ, spaceDeriv_def]
      _ = deriv (iteratedDeriv n (timeDeriv f t)) x := by
          rw [hswap, funext fun y ↦ ih (hf.of_le (by norm_cast; omega)) y]
      _ = iteratedDeriv (n + 1) (timeDeriv f t) x := (congrFun iteratedDeriv_succ x).symm

private lemma iteratedDeriv_sq_split {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ} {x : ℝ}
    (hg : ContDiffAt ℝ n g x) :
    iteratedDeriv n (fun y ↦ g y ^ 2) x = 2 * g x * iteratedDeriv n g x +
      ∑ i ∈ Finset.Ioo 0 n, (n.choose i : ℝ) * iteratedDeriv i g x * iteratedDeriv (n - i) g x := by
  rw [show (fun y ↦ g y ^ 2) = g * g from funext fun y ↦ sq (g y),
    iteratedDeriv_mul hg hg, Finset.range_add_one, Finset.sum_insert Finset.notMem_range_self,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (by omega : 0 < n))]
  have herase : (Finset.range n).erase 0 = Finset.Ioo 0 n := by
    ext i; simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_Ioo]; omega
  rw [herase]
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero,
    Nat.choose_zero_right, Nat.sub_zero]
  ring

private lemma iteratedDeriv_transport_split {n : ℕ} (hn : 1 ≤ n) {V_t g S_t : ℝ → ℝ} {x : ℝ}
    (hV : ContDiffAt ℝ n V_t x) (hg : ContDiffAt ℝ (n + 1) g x) (hVx : ∀ y, deriv V_t y = S_t y) :
    iteratedDeriv n (fun y ↦ V_t y * deriv g y) x =
      V_t x * deriv (iteratedDeriv n g) x + (n : ℝ) * deriv V_t x * iteratedDeriv n g x +
      ∑ k ∈ Finset.Icc 2 n,
        (n.choose k : ℝ) * iteratedDeriv (k - 1) S_t x * iteratedDeriv (n - k + 1) g x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  change iteratedDeriv (m + 1) (V_t * deriv g) x = _
  rw [iteratedDeriv_mul hV (contDiffAt_deriv_of_succ hg),
    Finset.sum_range_succ', Finset.sum_range_succ']
  have h0 : ((m + 1).choose 0 : ℝ) * iteratedDeriv 0 V_t x *
      iteratedDeriv (m + 1 - 0) (deriv g) x = V_t x * deriv (iteratedDeriv (m + 1) g) x := by
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero,
      ← iteratedDeriv_succ', iteratedDeriv_succ]
  have h1 : ((m + 1).choose (0 + 1) : ℝ) * iteratedDeriv (0 + 1) V_t x *
      iteratedDeriv (m + 1 - (0 + 1)) (deriv g) x =
      ((m + 1 : ℕ) : ℝ) * deriv V_t x * iteratedDeriv (m + 1) g x := by
    simp only [zero_add, Nat.choose_one_right, Nat.add_sub_cancel, iteratedDeriv_succ',
      iteratedDeriv_zero]
  have hsum : ∑ j ∈ Finset.range m, ((m + 1).choose (j + 1 + 1) : ℝ) *
      iteratedDeriv (j + 1 + 1) V_t x * iteratedDeriv (m + 1 - (j + 1 + 1)) (deriv g) x =
      ∑ k ∈ Finset.Icc 2 (m + 1), ((m + 1).choose k : ℝ) * iteratedDeriv (k - 1) S_t x *
        iteratedDeriv (m + 1 - k + 1) g x := by
    change _ = ∑ k ∈ Finset.Ico 2 (m + 2),
      ((m + 1).choose k : ℝ) * iteratedDeriv (k - 1) S_t x * iteratedDeriv (m + 1 - k + 1) g x
    rw [Finset.sum_Ico_eq_sum_range, show m + 2 - 2 = m by omega]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 + j = j + 1 + 1 by omega]
    simp only [Nat.add_sub_cancel, congrFun iteratedDeriv_succ' x, funext hVx]
  rw [h0, h1, hsum]; ring

/-- **Higher-order differentiated two-channel PDE**:
For every `n ≥ 1`, `w_{j,n} = D^n a_j` satisfies
`(w_{j,n})_t + V (w_{j,n})_x = \nu (w_{j,n})_{xx} + (2 a_j - n V_x) w_{j,n} + P_{j,n}`. -/
theorem higher_deriv_pde {ν : ℝ} {n : ℕ} (hn : 1 ≤ n) {T : Set ℝ} (hT : IsOpen T)
    {aPos aNeg V : ℝ → ℝ → ℝ}
    (hp : ContDiffOn ℝ ((n + 3 : ℕ) : WithTop ℕ∞) (Function.uncurry aPos) (T ×ˢ univ))
    (hV : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry V) (T ×ˢ univ))
    (hsol : IsTwoChannelModel ν T aPos aNeg V) :
    let w : ℝ → ℝ → ℝ := fun s y ↦ iteratedDeriv n (aPos s) y
    ∀ t ∈ T, ∀ x,
      timeDeriv w t x + V t x * spaceDeriv w t x =
        ν * spaceDeriv2 w t x + (2 * aPos t x - (n : ℝ) * spaceDeriv V t x) * w t x +
          higherDerivRem aPos aNeg n t x := by
  have hsol_pde := ((isTwoChannelModel_iff _ _ _ _ _).mp hsol).1
  intro w t ht x
  have hp_at : ContDiffAt ℝ ((n + 3 : ℕ) : WithTop ℕ∞) (Function.uncurry aPos) (t, x) :=
    hp.contDiffAt ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩)
  have ha_sl : ContDiffAt ℝ ((n + 3 : ℕ) : WithTop ℕ∞) (aPos t) x :=
    contDiff_slice_of_contDiffAt hp_at
  have hV_sl : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (V t) x :=
    contDiff_slice_of_contDiffAt (hV.contDiffAt ((hT.prod isOpen_univ).mem_nhds ⟨ht, mem_univ x⟩))
  have hd1 := contDiffAt_deriv_of_succ ha_sl
  have hd2 := contDiffAt_deriv_of_succ hd1
  have hVdx_at : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y ↦ V t y * spaceDeriv aPos t y) x := by
    rw [show spaceDeriv aPos t = deriv (aPos t) from funext (spaceDeriv_def aPos t)]
    exact (hV_sl.of_le (by norm_cast; omega)).mul (hd1.of_le (by norm_cast; omega))
  have hxx_at : ContDiffAt ℝ (n : WithTop ℕ∞) (fun y ↦ ν * spaceDeriv2 aPos t y) x := by
    rw [show spaceDeriv2 aPos t = deriv (deriv (aPos t)) from funext (spaceDeriv2_def aPos t)]
    exact contDiffAt_const.mul (hd2.of_le (by norm_cast; omega))
  have hit := congrArg (fun f ↦ iteratedDeriv n f x)
    (funext fun y ↦ (hsol_pde t ht y).1 :
      (fun y ↦ timeDeriv aPos t y + V t y * spaceDeriv aPos t y) =
        fun y ↦ aPos t y ^ 2 + ν * spaceDeriv2 aPos t y)
  rw [iteratedDeriv_fun_add
      ((contDiffAt_timeDeriv_slice (k := n + 2) hp_at).of_le (by norm_cast; omega)) hVdx_at,
    iteratedDeriv_fun_add ((ha_sl.of_le (by norm_cast; omega)).pow 2) hxx_at,
    (timeDeriv_iteratedDeriv_comm hT (hp.of_le (by norm_cast; omega)) ht x).symm,
    show iteratedDeriv n (fun y ↦ V t y * spaceDeriv aPos t y) x =
      V t x * spaceDeriv w t x + (n : ℝ) * spaceDeriv V t x * w t x +
      ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * iteratedDeriv (k - 1) (fun y ↦ aPos t y + aNeg t y)
        x * iteratedDeriv (n - k + 1) (aPos t) x from by
      simpa only [spaceDeriv_def, w] using iteratedDeriv_transport_split hn
        (hV_sl.of_le (by norm_cast; omega)) (ha_sl.of_le (by norm_cast; omega))
        (fun y ↦ by rw [← spaceDeriv_def]; exact (hsol_pde t ht y).2.2),
    iteratedDeriv_sq_split hn (ha_sl.of_le (by norm_cast; omega)),
    show iteratedDeriv n (fun y ↦ ν * spaceDeriv2 aPos t y) x = ν * spaceDeriv2 w t x from by
      rw [iteratedDeriv_const_mul_field,
        show spaceDeriv2 aPos t = deriv (deriv (aPos t)) from funext (spaceDeriv2_def aPos t),
        ← iteratedDeriv_succ', ← iteratedDeriv_succ', iteratedDeriv_succ, iteratedDeriv_succ,
        spaceDeriv2_def]] at hit
  rw [higherDerivRem_def]; linarith

/-- Symmetric higher-order differentiated PDE for `aNeg`. -/
theorem higher_deriv_pde_neg {ν : ℝ} {n : ℕ} (hn : 1 ≤ n) {T : Set ℝ} (hT : IsOpen T)
    {aPos aNeg V : ℝ → ℝ → ℝ}
    (hn_cd : ContDiffOn ℝ ((n + 3 : ℕ) : WithTop ℕ∞) (Function.uncurry aNeg) (T ×ˢ univ))
    (hV : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry V) (T ×ˢ univ))
    (hsol : IsTwoChannelModel ν T aPos aNeg V) :
    let w : ℝ → ℝ → ℝ := fun s y ↦ iteratedDeriv n (aNeg s) y
    ∀ t ∈ T, ∀ x,
      timeDeriv w t x + V t x * spaceDeriv w t x =
        ν * spaceDeriv2 w t x + (2 * aNeg t x - (n : ℝ) * spaceDeriv V t x) * w t x +
          higherDerivRem aNeg aPos n t x :=
  higher_deriv_pde hn hT hn_cd hV hsol.symm

private lemma abs_higherDerivRem_le {aSelf aOther : ℝ → ℝ → ℝ} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    {t x : ℝ} (haSelf : ContDiff ℝ n (aSelf t)) (haOther : ContDiff ℝ n (aOther t))
    (hbound : ∀ m < n, |iteratedDeriv m (aSelf t) x| ≤ C ∧ |iteratedDeriv m (aOther t) x| ≤ C) :
    |higherDerivRem aSelf aOther n t x| ≤
      ((Finset.Ioo 0 n).sum (fun i ↦ (n.choose i : ℝ)) +
        2 * (Finset.Icc 2 n).sum (fun k ↦ (n.choose k : ℝ))) * C ^ 2 := by
  rw [higherDerivRem_def]
  have hsum1 : |∑ i ∈ Finset.Ioo 0 n,
      (n.choose i : ℝ) * iteratedDeriv i (aSelf t) x * iteratedDeriv (n - i) (aSelf t) x| ≤
      (Finset.Ioo 0 n).sum (fun i ↦ (n.choose i : ℝ)) * C ^ 2 := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
    obtain ⟨_, hin⟩ := Finset.mem_Ioo.mp hi
    rw [abs_mul, abs_mul, Nat.abs_cast, mul_assoc, sq]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hbound i hin).1 (hbound (n - i) (by omega)).1 (abs_nonneg _) hC)
      (Nat.cast_nonneg _)
  have hsum2 : |∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) *
      iteratedDeriv (k - 1) (fun y ↦ aSelf t y + aOther t y) x *
        iteratedDeriv (n - k + 1) (aSelf t) x| ≤
      (2 * (Finset.Icc 2 n).sum (fun k ↦ (n.choose k : ℝ))) * C ^ 2 := by
    rw [show (2 * (Finset.Icc 2 n).sum fun k ↦ (n.choose k : ℝ)) * C ^ 2 =
      ∑ k ∈ Finset.Icc 2 n, (n.choose k : ℝ) * (2 * C ^ 2) by rw [← Finset.sum_mul]; ring]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    obtain ⟨_, _⟩ := Finset.mem_Icc.mp hk
    rw [iteratedDeriv_fun_add ((haSelf.of_le (by norm_cast; omega)).contDiffAt)
      ((haOther.of_le (by norm_cast; omega)).contDiffAt), abs_mul, abs_mul, Nat.abs_cast, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hsum_le : |iteratedDeriv (k - 1) (aSelf t) x + iteratedDeriv (k - 1) (aOther t) x| ≤
        2 * C := by
      linarith [abs_add_le (iteratedDeriv (k - 1) (aSelf t) x) (iteratedDeriv (k - 1) (aOther t) x),
        (hbound (k - 1) (by omega)).1, (hbound (k - 1) (by omega)).2]
    nlinarith [hbound (n - k + 1) (by omega), abs_nonneg (iteratedDeriv (n - k + 1) (aSelf t) x)]
  exact (abs_sub _ _).trans (by linarith [hsum1, hsum2])

private lemma contDiff_slice_of_contDiffOn {S : Set (ℝ × ℝ)} {f : ℝ → ℝ → ℝ} {m : ℕ}
    (hf : ContDiffOn ℝ m (Function.uncurry f) S) {t : ℝ} (ht : ∀ y, (t, y) ∈ S) :
    ContDiff ℝ m (f t) :=
  contDiff_iff_contDiffAt.mpr fun y ↦ contDiffWithinAt_univ.mp <|
    (hf (t, y) (ht y)).comp y (contDiff_const.prodMk contDiff_id).contDiffWithinAt fun z _ ↦ ht z

private lemma higher_deriv_channel_step {ν T A M₀ F_rem : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hν : 0 ≤ ν) (hT : 0 < T) (hA : 0 ≤ A) (hM₀ : 0 ≤ M₀) (hF : 0 ≤ F_rem)
    {aSelf aOther V : ℝ → ℝ → ℝ} (hsol : IsTwoChannelModel ν (Ioo 0 T) aSelf aOther V)
    (hV_diff : ∀ t ∈ Ioo 0 T, Differentiable ℝ (V t))
    (hSelf_smooth : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry aSelf) (Ico 0 T ×ˢ univ))
    (hV_smooth : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry V) (Ico 0 T ×ˢ univ))
    (hA_bdd : ∀ t ∈ Ico 0 T, ∀ x, |aSelf t x| + |aOther t x| ≤ A)
    (hrem_bdd : ∀ t ∈ Ico 0 T, ∀ x, |higherDerivRem aSelf aOther n t x| ≤ F_rem)
    (hinit : ∀ x, |iteratedDeriv n (aSelf 0) x| ≤ M₀)
    (hsub_bdd : ∀ T₁ ∈ Ioo 0 T, ∃ B, ∀ t ∈ Icc 0 T₁, ∀ x, |iteratedDeriv n (aSelf t) x| ≤ B) :
    ∀ t ∈ Ico 0 T, ∀ x,
      |iteratedDeriv n (aSelf t) x| ≤ Real.exp ((2 + (n : ℝ)) * A * T) * (M₀ + T * F_rem) := by
  obtain ⟨hsol_pde, hsol_V0⟩ := (isTwoChannelModel_iff _ _ _ _ _).mp hsol
  have hSelf_open : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry aSelf) (Ioo 0 T ×ˢ univ) := fun m ↦
    (hSelf_smooth m).mono (prod_mono_left Ioo_subset_Ico_self)
  have hV_growth : ∀ t ∈ Ioo 0 T, ∀ x, |V t x| ≤ A * (1 + |x|) := fun t ht x ↦ by
    have hlip : LipschitzWith (Real.nnabs A) (V t) :=
      lipschitzWith_of_nnNorm_deriv_le (hV_diff t ht) fun y ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, Real.coe_nnabs, abs_of_nonneg hA,
          ← spaceDeriv_def, (hsol_pde t ht y).2.2]
        exact (abs_add_le _ _).trans (hA_bdd t (Ioo_subset_Ico_self ht) y)
    have hdist := hlip.dist_le_mul x 0
    rw [Real.dist_eq, hsol_V0 t ht, sub_zero, Real.dist_eq, sub_zero, Real.coe_nnabs,
      abs_of_nonneg hA] at hdist
    nlinarith [abs_nonneg x]
  let γ : ℝ := (2 + (n : ℝ)) * A
  have hγ_nonneg : 0 ≤ γ := by positivity
  have hw_cont : ContinuousOn
      (Function.uncurry fun s y ↦ iteratedDeriv n (aSelf s) y) (Ico 0 T ×ˢ univ) :=
    (contDiffOn_iteratedDeriv_space (n := n) (k := 0)
      ((uniqueDiffOn_Ico 0 T).prod uniqueDiffOn_univ)
      (fun _ hp y ↦ ⟨hp.1, mem_univ y⟩) (hSelf_smooth n)).continuousOn
  have hpde := higher_deriv_pde hn isOpen_Ioo (hSelf_open (n + 3))
    ((hV_smooth (n + 1)).mono (prod_mono_left Ioo_subset_Ico_self)) hsol
  intro t ht x
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · exact (by simpa using hinit x : |iteratedDeriv n (aSelf 0) x| ≤ 1 * M₀).trans
      (mul_le_mul (Real.one_le_exp (by positivity)) (le_add_of_nonneg_right (by positivity))
        hM₀ (Real.exp_pos _).le)
  · obtain ⟨B_sub, hB_sub⟩ := hsub_bdd t ⟨ht_pos, ht.2⟩
    have hIoo_sub : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
    have hest := wholeLine_parabolic_abs_le (a := fun _ _ ↦ ν) (b := fun s y ↦ -V s y)
      (c := fun s y ↦ 2 * aSelf s y - (n : ℝ) * spaceDeriv V s y)
      (u := fun s y ↦ iteratedDeriv n (aSelf s) y) (T := t) (Lam := ν) (β := A) (γ := γ)
      (M := M₀) (F := F_rem) (fun _ _ _ ↦ hν) (fun _ _ y ↦ by nlinarith [sq_nonneg y])
      (fun s hs y ↦ by simpa [abs_neg] using hV_growth s (hIoo_sub hs) y)
      (fun s hs y ↦ by
        have hsT := hIoo_sub hs; have hA_s := hA_bdd s (Ioo_subset_Ico_self hsT) y
        rw [(hsol_pde s hsT y).2.2]
        have ha1 : |aSelf s y| ≤ A := by linarith [abs_nonneg (aOther s y)]
        have hsum_ge : -A ≤ aSelf s y + aOther s y :=
          (abs_le.mp ((abs_add_le _ _).trans hA_s)).1
        dsimp only [γ]; nlinarith [(abs_le.mp ha1).2, hsum_ge, Nat.cast_nonneg (α := ℝ) n])
      hγ_nonneg (hw_cont.mono (prod_mono_left (Icc_subset_Ico_right ht.2)))
      ⟨B_sub, by rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩; exact (abs_le.mp (hB_sub s hs y)).2⟩
      ⟨-B_sub, by rintro _ ⟨⟨s, y⟩, ⟨hs, -⟩, rfl⟩; exact (abs_le.mp (hB_sub s hs y)).1⟩
      (fun s hs y ↦ contDiff_slice_of_contDiffAt (f := fun τ z ↦ iteratedDeriv n (aSelf τ) z)
        (contDiffAt_iteratedDeriv_space (n := n) (k := 2) isOpen_Ioo
          (hSelf_open (n + 2)) (hIoo_sub hs) y))
      (fun s hs y ↦ by
        have hAt := contDiffAt_iteratedDeriv_space (n := n) (k := 2) isOpen_Ioo
          (hSelf_open (n + 2)) (hIoo_sub hs) y
        simpa [Function.comp_def] using ((hAt.differentiableAt (by norm_num)).comp s
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) s y).differentiableAt))
      (fun s hs y ↦ by
        have heq := hpde s (hIoo_sub hs) y
        rw [timeDeriv_def, spaceDeriv_def, spaceDeriv2_def] at heq
        rw [show deriv (fun τ ↦ iteratedDeriv n (aSelf τ) y) s -
            (ν * deriv (deriv (fun z ↦ iteratedDeriv n (aSelf s) z)) y +
              (-V s y) * deriv (fun z ↦ iteratedDeriv n (aSelf s) z) y +
              (2 * aSelf s y - (n : ℝ) * spaceDeriv V s y) * iteratedDeriv n (aSelf s) y) =
            higherDerivRem aSelf aOther n s y by linarith]
        exact hrem_bdd s (Ioo_subset_Ico_self (hIoo_sub hs)) y)
      hinit ⟨ht_pos.le, le_rfl⟩ x
    exact hest.trans (mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hγ_nonneg))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2.le hF)) (by positivity)
      (Real.exp_pos _).le)

/-- **Inductive uniform bounds on all spatial derivatives**:
If `\nu \ge 0` and `\sup_{t \in [0, T)} (\|a_+(t)\|_\infty + \|a_-(t)\|_\infty) \le A < \infty`,
then by induction on `n \ge 1` using the differentiated PDE and whole-line maximum principle,
every spatial derivative `D^n a_\pm` is uniformly bounded on `[0, T) \times \mathbb{R}`. -/
theorem higher_deriv_apriori_bound {ν T A : ℝ} (hν : 0 ≤ ν) (hT : 0 < T) (hA : 0 ≤ A)
    {aPos aNeg V : ℝ → ℝ → ℝ} (hsol : IsTwoChannelModel ν (Ioo 0 T) aPos aNeg V)
    (hV_diff : ∀ t ∈ Ioo 0 T, Differentiable ℝ (V t))
    (hp_smooth : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry aPos) (Ico 0 T ×ˢ univ))
    (hn_smooth : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry aNeg) (Ico 0 T ×ˢ univ))
    (hV_smooth : ∀ m : ℕ, ContDiffOn ℝ m (Function.uncurry V) (Ico 0 T ×ˢ univ))
    (hA_bdd : ∀ t ∈ Ico 0 T, ∀ x, |aPos t x| + |aNeg t x| ≤ A)
    (hinit : ∀ n : ℕ, ∃ M, ∀ x, |iteratedDeriv n (aPos 0) x| ≤ M ∧ |iteratedDeriv n (aNeg 0) x| ≤ M)
    (hsub_bdd : ∀ T₁ ∈ Ioo 0 T, ∀ n : ℕ, ∃ B, ∀ t ∈ Icc 0 T₁, ∀ x,
      |iteratedDeriv n (aPos t) x| ≤ B ∧ |iteratedDeriv n (aNeg t) x| ≤ B) :
    ∀ n : ℕ, ∃ C, ∀ t ∈ Ico 0 T, ∀ x,
      |iteratedDeriv n (aPos t) x| ≤ C ∧ |iteratedDeriv n (aNeg t) x| ≤ C := by
  suffices hstrong : ∀ N : ℕ, ∀ n ≤ N, ∃ C, ∀ t ∈ Ico 0 T, ∀ x,
      |iteratedDeriv n (aPos t) x| ≤ C ∧ |iteratedDeriv n (aNeg t) x| ≤ C from
    fun n ↦ hstrong n n le_rfl
  intro N
  induction N with
  | zero =>
    intro n hn; obtain rfl := Nat.eq_zero_of_le_zero hn
    exact ⟨A, fun t ht x ↦ ⟨by simpa using by linarith [hA_bdd t ht x, abs_nonneg (aNeg t x)],
      by simpa using by linarith [hA_bdd t ht x, abs_nonneg (aPos t x)]⟩⟩
  | succ N ih =>
    intro n hn; rcases Nat.of_le_succ hn with hnN | rfl; · exact ih n hnN
    let C_k : ℕ → ℝ := fun k ↦ if hk : k ≤ N then max (Classical.choose (ih k hk)) 0 else 0
    let B_prev : ℝ := ∑ k ∈ Finset.range (N + 1), C_k k
    have hC_k_nonneg : ∀ k, 0 ≤ C_k k := fun k ↦ by
      dsimp only [C_k]; split_ifs; exacts [le_max_right _ _, le_rfl]
    have hB_prev_nonneg : 0 ≤ B_prev := Finset.sum_nonneg fun k _ ↦ hC_k_nonneg k
    have hB_prev : ∀ k < N + 1, ∀ t ∈ Ico 0 T, ∀ x,
        |iteratedDeriv k (aPos t) x| ≤ B_prev ∧ |iteratedDeriv k (aNeg t) x| ≤ B_prev := by
      intro k hk t ht x; have hkN : k ≤ N := Nat.lt_succ_iff.mp hk
      have hspec := Classical.choose_spec (ih k hkN) t ht x
      have hle_Ck : C_k k ≤ B_prev :=
        Finset.single_le_sum (fun j _ ↦ hC_k_nonneg j) (Finset.mem_range.mpr hk)
      rw [show C_k k = max (Classical.choose (ih k hkN)) 0 by simp [C_k, hkN]] at hle_Ck
      exact ⟨hspec.1.trans ((le_max_left _ _).trans hle_Ck),
        hspec.2.trans ((le_max_left _ _).trans hle_Ck)⟩
    let F_rem : ℝ := ((Finset.Ioo 0 (N + 1)).sum (fun i ↦ ((N + 1).choose i : ℝ)) +
      2 * (Finset.Icc 2 (N + 1)).sum (fun k ↦ ((N + 1).choose k : ℝ))) * B_prev ^ 2
    have hF_rem_nonneg : 0 ≤ F_rem := by positivity
    obtain ⟨M_raw, hM_raw⟩ := hinit (N + 1)
    refine ⟨Real.exp ((2 + ((N + 1 : ℕ) : ℝ)) * A * T) * (max M_raw 0 + T * F_rem), fun t ht x ↦
      ⟨higher_deriv_channel_step (Nat.succ_pos N) hν hT hA (le_max_right _ _) hF_rem_nonneg
        hsol hV_diff hp_smooth hV_smooth hA_bdd
        (fun s hs y ↦ abs_higherDerivRem_le hB_prev_nonneg
          (contDiff_slice_of_contDiffOn (hp_smooth (N + 1)) fun z ↦ ⟨hs, mem_univ z⟩)
          (contDiff_slice_of_contDiffOn (hn_smooth (N + 1)) fun z ↦ ⟨hs, mem_univ z⟩)
          fun m hm ↦ hB_prev m hm s hs y)
        (fun y ↦ (hM_raw y).1.trans (le_max_left _ _))
        (fun T₁ hT₁ ↦ let ⟨B, hB⟩ := hsub_bdd T₁ hT₁ (N + 1); ⟨B, fun s hs y ↦ (hB s hs y).1⟩)
        t ht x,
       higher_deriv_channel_step (Nat.succ_pos N) hν hT hA (le_max_right _ _) hF_rem_nonneg
        hsol.symm hV_diff hn_smooth hV_smooth (fun s hs y ↦ by linarith [hA_bdd s hs y])
        (fun s hs y ↦ abs_higherDerivRem_le hB_prev_nonneg
          (contDiff_slice_of_contDiffOn (hn_smooth (N + 1)) fun z ↦ ⟨hs, mem_univ z⟩)
          (contDiff_slice_of_contDiffOn (hp_smooth (N + 1)) fun z ↦ ⟨hs, mem_univ z⟩)
          fun m hm ↦ ⟨(hB_prev m hm s hs y).2, (hB_prev m hm s hs y).1⟩)
        (fun y ↦ (hM_raw y).2.trans (le_max_left _ _))
        (fun T₁ hT₁ ↦ let ⟨B, hB⟩ := hsub_bdd T₁ hT₁ (N + 1); ⟨B, fun s hs y ↦ (hB s hs y).2⟩)
        t ht x⟩⟩

end ContinuationBounds

end Papers.arxiv_2604_09949

end
