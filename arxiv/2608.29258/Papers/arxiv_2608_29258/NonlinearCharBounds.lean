module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qianqian Li, Qiao Xin, Huicheng Yin, "Global small data radial symmetric solutions of 3D
semilinear Euler-Poisson-Darboux equations", arXiv:2608.29258, https://arxiv.org/abs/2608.29258v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2608_29258.Defs
public import Papers.arxiv_2608_29258.WeightedSpace

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2608_29258.KernelEstimates
import Papers.arxiv_2608_29258.NonlinearKernel

/-!
# Characteristic Piece Bounds for the Nonlinear Riemann Operator (`arXiv:2608.29258`, Section 4)

Elementary power-integral utilities, 2D characteristic domain change of variables, and the outer and
inner characteristic integral bounds used in `NonlinearEstimates` to establish
`Proposition \ref{prop:nonlinear}`.

## Main declarations

* `weightB_pos`, `ii_rpow`, `rpow_le_two_rpow_one_add`: elementary weight/power lemmas.
* `epdKernel_continuousOn_triple`, `inner_mapsTo_triple`: joint continuity and cone mapping lemmas
  for `epdKernel` and its spatial derivative.
* `outer_char_bound`, `inner_char_bound`: outer and inner characteristic integral bounds on
  `1 ≤ t`, `0 ≤ r ≤ t`.

## Source correspondence

* `Li-XinQ-Yin_F2_.tex` (§4, proof of `\label{prop:nonlinear}`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff

namespace Papers.arxiv_2608_29258

/-! ### 1. Elementary Inequalities, Power Integrals, and 2D Characteristic Reduction -/

section Helpers

theorem weightB_pos {t r : ℝ} (hrt : r ≤ t) : 0 < weightB t r := by
  linarith [one_le_weightB hrt]

private lemma contOn_one_add_rpow {a b α : ℝ} (ha : 0 < 1 + a) :
    ContinuousOn (fun x : ℝ ↦ (1 + x) ^ α) (Icc a b) :=
  (by fun_prop : Continuous fun x : ℝ ↦ 1 + x).continuousOn.rpow_const fun _ hx ↦
    Or.inl (by linarith [hx.1])

private lemma ii_one_add_rpow {a b α : ℝ} (hab : a ≤ b) (ha : 0 < 1 + a) :
    IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ α) volume a b :=
  ((contOn_one_add_rpow ha).mono (Set.uIcc_of_le hab).subset).intervalIntegrable

theorem ii_rpow {a b α : ℝ} (hab : a ≤ b) (ha : 0 < a) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ α) volume a b :=
  ((continuousOn_id.rpow_const (s := Icc a b) fun _ hx ↦
    Or.inl (by dsimp; linarith [hx.1])).mono
    (Set.uIcc_of_le hab).subset).intervalIntegrable

private lemma one_sub_rpow_le {z α : ℝ} (hz0 : 0 < z) (hz1 : z ≤ 1) (hα : 0 < α) :
    1 - z ^ α ≤ max 1 α * (1 - z) := by
  rcases lt_or_ge α 1 with hα1 | hα1
  · have hz_le : z ≤ z ^ α := by simpa using Real.rpow_le_rpow_of_exponent_ge hz0 hz1 hα1.le
    exact (sub_le_sub_left hz_le 1).trans (le_mul_of_one_le_left (by linarith) (le_max_left 1 α))
  · rcases hz1.eq_or_lt with rfl | hz_lt
    · simp
    · obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ α)
        (fun x : ℝ ↦ α * x ^ (α - 1)) hz_lt
        (fun x _ ↦ (Real.continuousAt_rpow_const x α (Or.inr hα.le)).continuousWithinAt)
        (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (hz0.trans hx.1).ne'))
      have h1z : 0 < 1 - z := sub_pos.mpr hz_lt
      rw [Real.one_rpow] at hslope
      have heq : 1 - z ^ α = α * c ^ (α - 1) * (1 - z) := by
        rw [hslope, div_mul_cancel₀ _ h1z.ne']
      have hc_pow : c ^ (α - 1) ≤ 1 :=
        (Real.rpow_le_rpow (hz0.trans_le hc.1.le).le hc.2.le (sub_nonneg.mpr hα1)).trans_eq
          (Real.one_rpow _)
      calc 1 - z ^ α = α * c ^ (α - 1) * (1 - z) := heq
        _ ≤ α * 1 * (1 - z) := by gcongr
        _ ≤ max 1 α * (1 - z) := by rw [mul_one]; gcongr; exact le_max_right 1 α

theorem rpow_le_two_rpow_one_add {ξ a : ℝ} (hξ : 1 ≤ ξ) (ha : a ≤ 0) :
    ξ ^ a ≤ (2 : ℝ) ^ (-a) * (1 + ξ) ^ a := by
  have hξ0 : 0 < ξ := by linarith
  have h2ξ : (1 + ξ) ^ (-a) ≤ (2 : ℝ) ^ (-a) * ξ ^ (-a) := by
    rw [← Real.mul_rpow zero_le_two hξ0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have h1 := (one_le_div (Real.rpow_pos_of_pos (by linarith : 0 < 1 + ξ) (-a))).mpr h2ξ
  rw [show ξ ^ a = (ξ ^ (-a))⁻¹ by rw [Real.rpow_neg hξ0.le, inv_inv],
    show (1 + ξ) ^ a = ((1 + ξ) ^ (-a))⁻¹ by rw [Real.rpow_neg (by linarith), inv_inv],
    inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hξ0 _)]
  linarith [show (2 : ℝ) ^ (-a) * ξ ^ (-a) / (1 + ξ) ^ (-a) =
    ξ ^ (-a) * ((2 : ℝ) ^ (-a) * ((1 + ξ) ^ (-a))⁻¹) by ring]

private lemma rpow_le_const_one_add_of_le {ξ α lam : ℝ} (hξ : 1 ≤ ξ) (hα : α ≤ lam) :
    ξ ^ α ≤ max 1 ((2 : ℝ) ^ (-α)) * (1 + ξ) ^ lam := by
  have h1 : ξ ^ α ≤ max 1 ((2 : ℝ) ^ (-α)) * (1 + ξ) ^ α := by
    rcases le_or_gt 0 α with ha | ha
    · exact (Real.rpow_le_rpow (by linarith) (by linarith) ha).trans
        (le_mul_of_one_le_left (by positivity) (le_max_left _ _))
    · exact (rpow_le_two_rpow_one_add hξ ha.le).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  exact h1.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) hα) (by positivity))

private lemma integral_one_add_rpow_eq {a b α : ℝ} (hab : a ≤ b) (ha : 0 < 1 + a)
    (hα : α ≠ -1) :
    (∫ x in a..b, (1 + x) ^ α) = ((1 + b) ^ (α + 1) - (1 + a) ^ (α + 1)) / (α + 1) := by
  rw [intervalIntegral.integral_congr fun x _ ↦ by rw [add_comm],
    intervalIntegral.integral_comp_add_right (fun y : ℝ ↦ y ^ α) 1]
  have h0 : (0 : ℝ) ∉ Set.uIcc (a + 1) (b + 1) := by
    rw [Set.uIcc_of_le (by linarith)]; exact fun h ↦ by linarith [h.1]
  rw [integral_rpow (Or.inr ⟨hα, h0⟩), add_comm a 1, add_comm b 1]

private lemma integral_one_add_neg_kappa_le {κ t r : ℝ} (hκ : 1 < κ) (ht : 1 ≤ t) (hr0 : 0 ≤ r)
    (hrt : r ≤ t) :
    (∫ ξ in (max 1 (t - r))..(t + r), (1 + ξ) ^ (-κ)) ≤
      (2 * max 1 (κ - 1) / (κ - 1)) * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  let A₀ : ℝ := t + r; let B₀ : ℝ := t - r
  have hBA : B₀ ≤ A₀ := by dsimp [A₀, B₀]; linarith
  have hmono := intervalIntegral.integral_mono_interval (f := fun ξ : ℝ ↦ (1 + ξ) ^ (-κ))
    (le_max_right 1 B₀) (max_le (by dsimp [A₀]; linarith) hBA) le_rfl
    (ae_restrict_of_forall_mem measurableSet_Ioc fun ξ hξ ↦
      Real.rpow_nonneg (by dsimp [B₀] at hξ; linarith [hξ.1]) _)
    (ii_one_add_rpow hBA (by dsimp [B₀]; linarith))
  have hA : weightA t r = 1 + A₀ := by rw [weightA_def]; ring
  have hB : weightB t r = 1 + B₀ := by rw [weightB_def]; ring
  have hA_pos : 0 < weightA t r := weightA_pos ht hr0
  have hB_pos : 0 < weightB t r := weightB_pos hrt
  have heval : (∫ ξ in B₀..A₀, (1 + ξ) ^ (-κ)) =
      (weightB t r ^ (1 - κ) - weightA t r ^ (1 - κ)) / (κ - 1) := by
    rw [integral_one_add_rpow_eq hBA (by dsimp [B₀]; linarith) (by linarith),
      show -κ + 1 = -(κ - 1) by ring, hA, hB, show 1 - κ = -(κ - 1) by ring,
      div_neg, ← neg_div, neg_sub]
  have hfrac : weightB t r ^ (1 - κ) - weightA t r ^ (1 - κ) =
      weightB t r ^ (1 - κ) * (1 - (weightB t r / weightA t r) ^ (κ - 1)) := by
    have hAB_eq : weightB t r ^ (1 - κ) * (weightB t r / weightA t r) ^ (κ - 1) =
        weightA t r ^ (1 - κ) := by
      rw [Real.div_rpow hB_pos.le hA_pos.le,
        show weightB t r ^ (1 - κ) = (weightB t r ^ (κ - 1))⁻¹ by
          rw [← Real.rpow_neg hB_pos.le, neg_sub],
        show weightA t r ^ (1 - κ) = (weightA t r ^ (κ - 1))⁻¹ by
          rw [← Real.rpow_neg hA_pos.le, neg_sub]]
      field_simp [(Real.rpow_pos_of_pos hB_pos (κ - 1)).ne',
        (Real.rpow_pos_of_pos hA_pos (κ - 1)).ne']
    rw [mul_sub, mul_one, hAB_eq]
  have h1z := one_sub_rpow_le (div_pos hB_pos hA_pos)
    ((div_le_one hA_pos).mpr (by rw [weightA_def, weightB_def]; linarith))
    (by linarith : 0 < κ - 1)
  have hsub_eq : 1 - weightB t r / weightA t r = 2 * r * (weightA t r)⁻¹ := by
    rw [weightA_def, weightB_def]; field_simp [show 1 + t + r ≠ 0 by linarith]; ring
  have hB_nn : 0 ≤ weightB t r ^ (1 - κ) := by positivity
  calc (∫ ξ in (max 1 B₀)..A₀, (1 + ξ) ^ (-κ))
      ≤ weightB t r ^ (1 - κ) * (1 - (weightB t r / weightA t r) ^ (κ - 1)) / (κ - 1) := by
        rw [← hfrac]; exact hmono.trans_eq heval
    _ ≤ weightB t r ^ (1 - κ) * (max 1 (κ - 1) * (1 - weightB t r / weightA t r)) / (κ - 1) := by
        gcongr
    _ = (2 * max 1 (κ - 1) / (κ - 1)) * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
        rw [hsub_eq]; ring

theorem epdKernel_continuousOn_triple (lam : ℝ) :
    let Ω : Set (ℝ × (ℝ × ℝ)) := { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 }
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ epdKernel lam q.1 q.2.1 q.2.2) Ω ∧
      ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ deriv (fun y ↦ epdKernel lam q.1 q.2.1 y) q.2.2) Ω := by
  intro Ω
  have hD_pos : ∀ q ∈ Ω, 0 < epdD q.1 q.2.1 q.2.2 := fun q hq ↦ by
    have h1 := hq.1; have h2 := hq.2.1
    exact lt_of_lt_of_le (by positivity) (epdD_gt_two_mul hq.2.2).le
  have hQ_gt : ∀ q ∈ Ω, 1 / 2 < epdQ q.1 q.2.1 q.2.2 := fun q hq ↦ by
    have h1 := hq.1; have h2 := hq.2.1
    rw [epdQ_def, lt_div_iff₀ (by positivity)]; linarith [epdD_gt_two_mul hq.2.2]
  have hD : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ epdD q.1 q.2.1 q.2.2) Ω :=
    (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ (q.1 + q.2.1) ^ 2 - q.2.2 ^ 2).continuousOn
      |>.congr fun q _ ↦ epdD_def q.1 q.2.1 q.2.2
  have hQ : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ epdQ q.1 q.2.1 q.2.2) Ω :=
    (hD.div (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ 4 * q.1 * q.2.1).continuousOn
      fun _ hq ↦ mul_ne_zero (mul_ne_zero four_ne_zero hq.1.ne') hq.2.1.ne').congr
      fun q _ ↦ epdQ_def q.1 q.2.1 q.2.2
  have hF0 := (epdAuxF_contDiffOn lam).continuousOn
  have hF1 := ((epdAuxF_contDiffOn lam).deriv_of_isOpen isOpen_Ioi (m := ∞) (by simp)).continuousOn
  refine ⟨(continuousOn_const.mul (hF0.comp hQ hQ_gt)).congr fun q hq ↦
      epdKernel_eq_four_rpow_mul_epdAuxF lam hq.1 hq.2.1 (hD_pos q hq), ?_⟩
  have hfac : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ -q.2.2 / (2 * q.1 * q.2.1)) Ω :=
    (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ -q.2.2).continuousOn.div
      (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) ↦ 2 * q.1 * q.2.1).continuousOn
      fun _ hq ↦ mul_ne_zero (mul_ne_zero two_ne_zero hq.1.ne') hq.2.1.ne'
  refine (((continuous_const (y := (4 : ℝ) ^ lam)).continuousOn.mul
      (hF1.comp hQ hQ_gt)).mul hfac).congr fun q hq ↦ ?_
  have h1 := hq.1; have h2 := hq.2.1
  have hev : (fun z ↦ epdKernel lam q.1 q.2.1 z) =ᶠ[𝓝 q.2.2]
      fun z ↦ (4 : ℝ) ^ lam * epdAuxF lam (epdQ q.1 q.2.1 z) := by
    filter_upwards [(isOpen_lt (continuous_pow 2) continuous_const).mem_nhds hq.2.2] with z hz
    exact epdKernel_eq_four_rpow_mul_epdAuxF lam h1 h2
      (lt_of_lt_of_le (by positivity) (epdD_gt_two_mul hz).le)
  have hdF := (((epdAuxF_contDiffOn lam).differentiableOn (by simp) _
    (hQ_gt q hq)).differentiableAt (isOpen_Ioi.mem_nhds (hQ_gt q hq))).hasDerivAt
  have hdQ : HasDerivAt (fun z ↦ epdQ q.1 q.2.1 z) (-q.2.2 / (2 * q.1 * q.2.1)) q.2.2 := by
    rw [show (fun z ↦ epdQ q.1 q.2.1 z) = fun z ↦ ((q.1 + q.2.1) ^ 2 - z ^ 2) / (4 * q.1 * q.2.1)
      from funext fun z ↦ by rw [epdQ_def, epdD_def]]
    exact (((hasDerivAt_const q.2.2 _).sub (by simpa using hasDerivAt_pow 2 q.2.2)).div_const
      (4 * q.1 * q.2.1)).congr_deriv (by field_simp [h1.ne', h2.ne']; ring)
  have hder : deriv (fun z ↦ epdKernel lam q.1 q.2.1 z) q.2.2 =
      (4 : ℝ) ^ lam * deriv (epdAuxF lam) (epdQ q.1 q.2.1 q.2.2) *
        (-q.2.2 / (2 * q.1 * q.2.1)) := by
    calc deriv (fun z ↦ epdKernel lam q.1 q.2.1 z) q.2.2
        = deriv (fun z ↦ (4 : ℝ) ^ lam * epdAuxF lam (epdQ q.1 q.2.1 z)) q.2.2 := hev.deriv_eq
      _ = (4 : ℝ) ^ lam * (deriv (epdAuxF lam) (epdQ q.1 q.2.1 q.2.2) *
            (-q.2.2 / (2 * q.1 * q.2.1))) :=
          ((hdF.comp q.2.2 hdQ).const_mul ((4 : ℝ) ^ lam)).deriv
      _ = (4 : ℝ) ^ lam * deriv (epdAuxF lam) (epdQ q.1 q.2.1 q.2.2) *
            (-q.2.2 / (2 * q.1 * q.2.1)) := by ring
  dsimp only [Pi.mul_apply, Function.comp_apply]
  exact hder

private lemma iterated_intervalIntegral_le_char_domain
    {a b A B ξ_lo ξ_hi : ℝ} (hab : a ≤ b) (hξ_one : 1 ≤ ξ_lo) (hξ : ξ_lo ≤ ξ_hi)
    {c d : ℝ → ℝ} (hc : ContinuousOn c (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hcd : ∀ s ∈ Icc a b, A ≤ c s ∧ c s ≤ d s ∧ d s ≤ B)
    {f : ℝ → ℝ → ℝ} (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.2 p.1) (Icc A B ×ˢ Icc a b))
    {ψ : ℝ → ℝ → ℝ}
    (hψ_cont : ContinuousOn (Function.uncurry ψ) (Icc ξ_lo ξ_hi ×ˢ Icc (-ξ_hi) 0))
    (hψ_nn : ∀ ξ η, ξ_lo ≤ ξ → ξ ≤ ξ_hi → -ξ ≤ η → η ≤ 0 → 0 ≤ ψ ξ η)
    (hf_van : ∀ s ∈ Icc a b, ∀ q ∈ Icc (c s) (d s), s < q → f s q = 0)
    (hf_bd : ∀ s ∈ Icc a b, ∀ q ∈ Icc (c s) (d s), q ≤ s →
      ξ_lo ≤ s + q ∧ s + q ≤ ξ_hi ∧ -(s + q) ≤ q - s ∧ q - s ≤ 0 ∧
        |f s q| ≤ ψ (s + q) (q - s)) :
    |∫ s in a..b, ∫ q in (c s)..(d s), f s q| ≤
      (1 / 2 : ℝ) * ∫ ξ in ξ_lo..ξ_hi, ∫ η in (-ξ)..0, ψ ξ η := by
  let S_ξη : Set (ℝ × ℝ) := { p : ℝ × ℝ | ξ_lo ≤ p.1 ∧ p.1 ≤ ξ_hi ∧ -p.1 ≤ p.2 ∧ p.2 ≤ 0 }
  let S_sξ : Set (ℝ × ℝ) := { p : ℝ × ℝ | (p.2, p.2 - 2 * p.1) ∈ S_ξη }
  have hS_closed : IsClosed S_ξη := (isClosed_le continuous_const continuous_fst).inter <|
    (isClosed_le continuous_fst continuous_const).inter <|
    (isClosed_le continuous_fst.neg continuous_snd).inter
      (isClosed_le continuous_snd continuous_const)
  have hS_sub : S_ξη ⊆ Icc ξ_lo ξ_hi ×ˢ Icc (-ξ_hi) 0 := fun p hp ↦
    ⟨⟨hp.1, hp.2.1⟩, ⟨by linarith [hp.2.1, hp.2.2.1], hp.2.2.2⟩⟩
  have hshear_cont : Continuous (fun p : ℝ × ℝ ↦ (p.2, p.2 - 2 * p.1)) := by fun_prop
  have hSsξ_comp : IsCompact S_sξ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (ξ_lo / 2) ξ_hi ×ˢ Icc ξ_lo ξ_hi)
      ).of_isClosed_subset (hS_closed.preimage hshear_cont) fun p hp ↦
      ⟨⟨by linarith [hp.1, hp.2.2.2], by linarith [hp.2.1, hp.2.2.1]⟩, ⟨hp.1, hp.2.1⟩⟩
  let G : ℝ × ℝ → ℝ := S_ξη.indicator (Function.uncurry ψ)
  let F : ℝ × ℝ → ℝ := S_sξ.indicator (fun p ↦ ψ p.2 (p.2 - 2 * p.1))
  have hF_int : Integrable F (volume.prod volume) :=
    ((hψ_cont.comp hshear_cont.continuousOn fun _ hp ↦ hS_sub hp).integrableOn_compact' hSsξ_comp
      (hS_closed.preimage hshear_cont).measurableSet).integrable_indicator
      (hS_closed.preimage hshear_cont).measurableSet
  have hF_eq : ∀ s ξ : ℝ, G (ξ, ξ - 2 * s) = F (s, ξ) := fun s ξ ↦ by
    simp only [G, F, S_sξ, Set.indicator_apply, Set.mem_ofPred_eq, Function.uncurry_apply_pair]
  have hG_nn : ∀ p : ℝ × ℝ, 0 ≤ G p := fun p ↦ by
    dsimp only [G]
    by_cases hp : p ∈ S_ξη
    · rw [Set.indicator_of_mem hp]
      exact hψ_nn p.1 p.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    · rw [Set.indicator_of_notMem hp]
  have hs_int_slice : ∀ s : ℝ, Integrable (fun q : ℝ ↦ G (s + q, q - s)) volume := fun s ↦ by
    let Is : Set ℝ := { q : ℝ | (s + q, q - s) ∈ S_ξη }
    have hm_s : Continuous (fun q : ℝ ↦ (s + q, q - s)) := by fun_prop
    have hEq_s : (fun q : ℝ ↦ G (s + q, q - s)) = Is.indicator (fun q ↦ ψ (s + q) (q - s)) :=
      funext fun q ↦ by
        simp only [G, Is, Set.indicator_apply, Set.mem_ofPred_eq, Function.uncurry_apply_pair]
    rw [hEq_s]
    exact ((hψ_cont.comp hm_s.continuousOn fun _ hq ↦ hS_sub hq).integrableOn_compact'
      ((isCompact_Icc (a := ξ_lo - s) (b := ξ_hi - s)).of_isClosed_subset
        (hS_closed.preimage hm_s) fun _ hq ↦
        ⟨by linarith [hq.1], by linarith [hq.2.1]⟩)
      (hS_closed.preimage hm_s).measurableSet).integrable_indicator
      (hS_closed.preimage hm_s).measurableSet
  have hs_shift : ∀ s : ℝ, (∫ q : ℝ, G (s + q, q - s)) = ∫ ξ : ℝ, F (s, ξ) := fun s ↦ by
    have h1 := integral_add_right_eq_self (μ := volume) (fun ξ : ℝ ↦ G (ξ, ξ - 2 * s)) s
    rw [show (fun q : ℝ ↦ G (q + s, q + s - 2 * s)) = fun q : ℝ ↦ G (s + q, q - s) from
      funext fun q ↦ by rw [add_comm q s]; congr 2; ring] at h1
    exact h1.trans (integral_congr_ae (Eventually.of_forall fun ξ ↦ hF_eq s ξ))
  have houter_int : Integrable (fun s : ℝ ↦ ∫ q : ℝ, G (s + q, q - s)) volume := by
    simp_rw [hs_shift]; exact hF_int.integral_prod_left
  have hinner_le : ∀ s ∈ Icc a b,
      |∫ q in (c s)..(d s), f s q| ≤ ∫ q : ℝ, G (s + q, q - s) := fun s hs ↦ by
    obtain ⟨hAc, hcd_s, hdB⟩ := hcd s hs
    have hf_s_int : IntervalIntegrable (fun q : ℝ ↦ |f s q|) volume (c s) (d s) :=
      (((hf_cont.comp (continuous_id.prodMk continuous_const).continuousOn
        (s := Icc (c s) (d s)) fun q (hq : q ∈ Icc (c s) (d s)) ↦
        ⟨⟨hAc.trans hq.1, hq.2.trans hdB⟩, hs⟩).abs).mono
        (Set.uIcc_of_le hcd_s).subset).intervalIntegrable
    have hpt : ∀ q ∈ Icc (c s) (d s), |f s q| ≤ G (s + q, q - s) := fun q hq ↦ by
      rcases le_or_gt q s with hqs | hsq
      · obtain ⟨h1, h2, h3, h4, hbd⟩ := hf_bd s hs q hq hqs
        have hmem : (s + q, q - s) ∈ S_ξη := ⟨h1, h2, h3, h4⟩
        simpa [G, Set.indicator_of_mem hmem] using hbd
      · rw [hf_van s hs q hq hsq, abs_zero]; exact hG_nn _
    have h3 : (∫ q in (c s)..(d s), G (s + q, q - s)) ≤ ∫ q : ℝ, G (s + q, q - s) := by
      rw [intervalIntegral.integral_of_le hcd_s]
      exact setIntegral_le_integral (hs_int_slice s) (Eventually.of_forall fun _ ↦ hG_nn _)
    exact (intervalIntegral.abs_integral_le_integral_abs hcd_s).trans
      ((intervalIntegral.integral_mono_on hcd_s hf_s_int (hs_int_slice s).intervalIntegrable
        hpt).trans h3)
  have houter_cont : ContinuousOn (fun s : ℝ ↦ |∫ q in (c s)..(d s), f s q|) (Icc a b) :=
    (intervalIntegral.continuousOn_integral_of_continuousOn (F := fun q s ↦ f s q) hf_cont hc hd
      (fun s hs ↦ ⟨(hcd s hs).1, (hcd s hs).2.1.trans (hcd s hs).2.2⟩)
      (fun s hs ↦ ⟨(hcd s hs).1.trans (hcd s hs).2.1, (hcd s hs).2.2⟩)).abs
  have hstep1 : |∫ s in a..b, ∫ q in (c s)..(d s), f s q| ≤ ∫ s : ℝ, ∫ q : ℝ, G (s + q, q - s) :=
    (intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab ((houter_cont.mono (Set.uIcc_of_le hab).subset)
        ).intervalIntegrable houter_int.intervalIntegrable hinner_le).trans (by
        rw [intervalIntegral.integral_of_le hab]
        exact setIntegral_le_integral houter_int
          (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ hG_nn _)))
  have hinner_ξ : ∀ ξ : ℝ, (∫ s : ℝ, F (s, ξ)) = (1 / 2 : ℝ) * ∫ η : ℝ, G (ξ, η) := fun ξ ↦ by
    have heq : (fun s : ℝ ↦ F (s, ξ)) = fun s : ℝ ↦ G (ξ, ξ + (-2 : ℝ) * s) :=
      funext fun s ↦ by rw [← hF_eq s ξ]; congr 2; ring
    rw [heq, Measure.integral_comp_mul_left (fun u : ℝ ↦ G (ξ, ξ + u)) (-2 : ℝ), smul_eq_mul,
      abs_inv, show |(-2 : ℝ)| = 2 by norm_num, one_div,
      integral_add_left_eq_self (fun η : ℝ ↦ G (ξ, η)) ξ]
  have hfinal_eq : (∫ ξ : ℝ, ∫ η : ℝ, G (ξ, η)) = ∫ ξ in ξ_lo..ξ_hi, ∫ η in (-ξ)..0, ψ ξ η := by
    have hslice_ξ : ∀ ξ : ℝ, (∫ η : ℝ, G (ξ, η)) =
        (Icc ξ_lo ξ_hi).indicator (fun x ↦ ∫ η in (-x)..0, ψ x η) ξ := fun ξ ↦ by
      by_cases hξm : ξ ∈ Icc ξ_lo ξ_hi
      · rw [indicator_of_mem hξm]
        have hGξ : (fun η : ℝ ↦ G (ξ, η)) = (Icc (-ξ) 0).indicator (ψ ξ) := by
          ext η; simp only [G, S_ξη, Set.indicator_apply, Set.mem_ofPred_eq,
            Function.uncurry_apply_pair, Set.mem_Icc]
          split_ifs with h1 h2 h2 <;> first | rfl | exact absurd ⟨h1.2.2.1, h1.2.2.2⟩ h2 |
            exact absurd ⟨hξm.1, hξm.2, h2.1, h2.2⟩ h1
        rw [hGξ, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith [hξ_one, hξm.1] : -ξ ≤ 0)]
      · rw [indicator_of_notMem hξm, show (fun η : ℝ ↦ G (ξ, η)) = fun _ ↦ 0 from funext fun η ↦ by
          simp only [G, S_ξη, Set.indicator_apply, Set.mem_ofPred_eq]
          split_ifs with h
          · exact absurd ⟨h.1, h.2.1⟩ hξm
          · rfl, integral_zero]
    simp_rw [hslice_ξ]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hξ]
  calc |∫ s in a..b, ∫ q in (c s)..(d s), f s q|
      ≤ ∫ s : ℝ, ∫ q : ℝ, G (s + q, q - s) := hstep1
    _ = ∫ ξ : ℝ, ∫ s : ℝ, F (s, ξ) :=
        (integral_congr_ae (Eventually.of_forall hs_shift)).trans
          (integral_integral_swap (f := fun s ξ ↦ F (s, ξ)) hF_int)
    _ = (1 / 2 : ℝ) * ∫ ξ in ξ_lo..ξ_hi, ∫ η in (-ξ)..0, ψ ξ η := by
        rw [integral_congr_ae (Eventually.of_forall hinner_ξ), integral_const_mul, hfinal_eq]

private lemma char_psi_continuousOn {ξ_lo ξ_hi β lam p κ : ℝ} (hξ_one : 1 ≤ ξ_lo)
    (j : ℕ) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc ξ_lo ξ_hi)) :
    ContinuousOn
      (Function.uncurry fun ξ η : ℝ ↦
        g ξ * (ξ + η) ^ j * (ξ - η) ^ (-β - lam) * (1 - η) ^ (-p * (κ - 1)))
      (Icc ξ_lo ξ_hi ×ˢ Icc (-ξ_hi) 0) :=
  (((hg.comp continuous_fst.continuousOn (s := Icc ξ_lo ξ_hi ×ˢ Icc (-ξ_hi) 0)
      fun _ hq ↦ hq.1).mul (by fun_prop)).mul
    ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ q.1 - q.2).continuousOn.rpow_const fun _ hq ↦
      Or.inl (by linarith [hξ_one, hq.1.1, hq.2.2]))).mul
    ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ 1 - q.2).continuousOn.rpow_const fun _ hq ↦
      Or.inl (by linarith [hq.2.2]))

private lemma charIntegral_continuousOn (μ p κ : ℝ) (j : ℕ) {ξ_lo ξ_hi : ℝ}
    (hξ_one : 1 ≤ ξ_lo) (hξ : ξ_lo ≤ ξ_hi) :
    ContinuousOn (charIntegral μ p κ j) (Icc ξ_lo ξ_hi) := by
  let β := nonlinearBeta μ p; let lam := liouvilleLambda μ
  have hsub : ContinuousOn (fun q : ℝ × ℝ ↦ (q.2 + q.1) ^ j *
      (q.2 - q.1) ^ (-β - lam) * (1 - q.1) ^ (-p * (κ - 1))) (Icc (-ξ_hi) 0 ×ˢ Icc ξ_lo ξ_hi) :=
    (((by fun_prop : Continuous fun q : ℝ × ℝ ↦ (q.2 + q.1) ^ j).continuousOn).mul
      ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ q.2 - q.1).continuousOn.rpow_const fun _ hq ↦
        Or.inl (by linarith [hξ_one, hq.2.1, hq.1.2]))).mul
      ((by fun_prop : Continuous fun q : ℝ × ℝ ↦ 1 - q.1).continuousOn.rpow_const fun _ hq ↦
        Or.inl (by linarith [hq.1.2]))
  exact (intervalIntegral.continuousOn_integral_of_continuousOn
    (F := fun η ξ ↦ (ξ + η) ^ j * (ξ - η) ^ (-β - lam) * (1 - η) ^ (-p * (κ - 1))) hsub
    (by fun_prop : Continuous fun x : ℝ ↦ -x).continuousOn continuousOn_const
    (fun _ hξm ↦ ⟨by linarith [hξm.2], by linarith [hξ_one, hξm.1]⟩)
    (fun _ _ ↦ ⟨by linarith [hξ_one, hξ], le_rfl⟩)).congr fun ξ _ ↦ by
      rw [charIntegral_def]

private lemma charIntegral_nonneg (μ p κ : ℝ) (j : ℕ) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    0 ≤ charIntegral μ p κ j ξ := by
  rw [charIntegral_def]
  exact intervalIntegral.integral_nonneg (by linarith) fun η hη ↦ by
    have h1 : 0 ≤ ξ + η := by linarith [hη.1]
    have h2 : 0 ≤ ξ - η := by linarith [hη.2]
    have h3 : 0 ≤ 1 - η := by linarith [hη.2]
    positivity

private lemma charIntegral_weighted_mono {μ p κ ξ_lo ξ_hi α α_top c CI : ℝ} (j : ℕ)
    (hξ_one : 1 ≤ ξ_lo) (hξ : ξ_lo ≤ ξ_hi) (hc : 0 ≤ c) (hα : α ≤ α_top)
    (hCI : ∀ ξ : ℝ, 1 ≤ ξ →
      charIntegral μ p κ j ξ ≤ CI * (1 + ξ) ^ (p + (j : ℝ) - 1 - κ - liouvilleLambda μ)) :
    (∫ ξ in ξ_lo..ξ_hi, c * (ξ ^ α * (1 + ξ) ^ (-p)) * charIntegral μ p κ j ξ) ≤
      c * CI * max 1 ((2 : ℝ) ^ (-α)) *
        ∫ ξ in ξ_lo..ξ_hi, (1 + ξ) ^ (α_top + (j : ℝ) - 1 - κ - liouvilleLambda μ) := by
  let K := max 1 ((2 : ℝ) ^ (-α)); let E := α_top + (j : ℝ) - 1 - κ - liouvilleLambda μ
  have hpow_c : ContinuousOn (fun ξ : ℝ ↦ c * (ξ ^ α * (1 + ξ) ^ (-p))) (Icc ξ_lo ξ_hi) :=
    continuousOn_const.mul
      ((continuousOn_id.rpow_const (s := Icc ξ_lo ξ_hi) fun _ hξm ↦
        Or.inl (by dsimp; linarith [hξ_one, hξm.1])).mul (contOn_one_add_rpow (by linarith)))
  have hint1 : IntervalIntegrable
      (fun ξ : ℝ ↦ c * (ξ ^ α * (1 + ξ) ^ (-p)) * charIntegral μ p κ j ξ) volume ξ_lo ξ_hi :=
    ((hpow_c.mul (charIntegral_continuousOn μ p κ j hξ_one hξ)).mono
      (Set.uIcc_of_le hξ).subset).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hξ hint1
    ((ii_one_add_rpow hξ (by linarith)).const_mul (c * CI * K)) fun ξ hξm ↦ ?_
  have hξ1 := hξ_one.trans hξm.1; have h1ξ : 0 < 1 + ξ := by linarith
  have hI := hCI ξ hξ1; have hrp := rpow_le_const_one_add_of_le hξ1 hα
  have hnn1 : 0 ≤ ξ ^ α := Real.rpow_nonneg (by linarith) _
  have hnn2 : 0 ≤ (1 + ξ) ^ (-p) := by positivity
  have hnn3 : 0 ≤ charIntegral μ p κ j ξ := charIntegral_nonneg μ p κ j (by linarith)
  calc c * (ξ ^ α * (1 + ξ) ^ (-p)) * charIntegral μ p κ j ξ
      ≤ c * (K * (1 + ξ) ^ α_top * (1 + ξ) ^ (-p)) *
          (CI * (1 + ξ) ^ (p + (j : ℝ) - 1 - κ - liouvilleLambda μ)) := by gcongr
    _ = c * CI * K * ((1 + ξ) ^ α_top * (1 + ξ) ^ (-p) *
          (1 + ξ) ^ (p + (j : ℝ) - 1 - κ - liouvilleLambda μ)) := by ring
    _ = c * CI * K * (1 + ξ) ^ E := by
        rw [← Real.rpow_add h1ξ, ← Real.rpow_add h1ξ]; congr 2; dsimp [E]; ring

private lemma char_source_rpow_le {μ p κ : ℝ} {H : ℝ → ℝ → ℝ} {M s q : ℝ}
    (hH_bd : ∀ s q, 1 ≤ s → 0 ≤ q → q ≤ s →
      |H s q| ≤ M * q * s ^ (-nonlinearBeta μ p) *
        weightA s q ^ (-p) * weightB s q ^ (-p * (κ - 1)))
    (hs : 1 ≤ s) (hq0 : 0 ≤ q) (hqs : q ≤ s) (k : ℕ) :
    q ^ k * (2 * s) ^ (-liouvilleLambda μ) * |H s q| ≤
      (2 : ℝ) ^ (nonlinearBeta μ p - (k + 1 : ℕ)) * M * (1 + (s + q)) ^ (-p) *
        ((s + q) + (q - s)) ^ (k + 1) *
        ((s + q) - (q - s)) ^ (-nonlinearBeta μ p - liouvilleLambda μ) *
        (1 - (q - s)) ^ (-p * (κ - 1)) := by
  let β := nonlinearBeta μ p; let lam := liouvilleLambda μ
  have hs_pos : 0 < s := by linarith
  have h2s : (2 * s) ^ (-β - lam) = (2 : ℝ) ^ (-β) * (2 * s) ^ (-lam) * s ^ (-β) := by
    rw [show -β - lam = (-lam) + (-β) by ring, Real.rpow_add (by positivity),
      show (2 * s) ^ (-β) = (2 : ℝ) ^ (-β) * s ^ (-β) from Real.mul_rpow zero_le_two hs_pos.le]
    ring
  have h2k : (2 : ℝ) ^ (β - (k + 1 : ℕ)) * (2 : ℝ) ^ (-β) * (2 : ℝ) ^ (k + 1) = 1 := by
    rw [← Real.rpow_add two_pos, show β - (k + 1 : ℕ) + -β = -((k + 1 : ℕ) : ℝ) by ring,
      Real.rpow_neg zero_le_two, Real.rpow_natCast, inv_mul_cancel₀ (by positivity)]
  calc q ^ k * (2 * s) ^ (-lam) * |H s q|
      ≤ q ^ k * (2 * s) ^ (-lam) * (M * q * s ^ (-β) * (1 + (s + q)) ^ (-p) *
          (1 - (q - s)) ^ (-p * (κ - 1))) := by
        rw [show 1 + (s + q) = weightA s q by rw [weightA_def]; ring,
          show 1 - (q - s) = weightB s q by rw [weightB_def]; ring]
        exact mul_le_mul_of_nonneg_left (hH_bd s q hs hq0 hqs) (by positivity)
    _ = M * q ^ k * q * (1 + (s + q)) ^ (-p) * ((2 * s) ^ (-lam) * s ^ (-β)) *
          (1 - (q - s)) ^ (-p * (κ - 1)) *
          ((2 : ℝ) ^ (β - (k + 1 : ℕ)) * (2 : ℝ) ^ (-β) * (2 : ℝ) ^ (k + 1)) := by
        rw [h2k, mul_one]; ring
    _ = (2 : ℝ) ^ (β - (k + 1 : ℕ)) * M * (1 + (s + q)) ^ (-p) *
          ((s + q) + (q - s)) ^ (k + 1) * ((s + q) - (q - s)) ^ (-β - lam) *
          (1 - (q - s)) ^ (-p * (κ - 1)) := by
        rw [show (s + q) - (q - s) = 2 * s by ring,
          show (s + q) + (q - s) = 2 * q by ring, mul_pow, pow_succ, h2s]; ring

private lemma inner_kernel_factor_le {lam t r s q : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hB : 1 < t - r)
    (hq : q ≤ s) :
    (t - r) ^ lam / ((t + r) * ((t - r) - (q - s))) ≤ (t + r)⁻¹ * (t - r) ^ (lam - 1) := by
  have hA₀ : 0 < t + r := by linarith
  have hB₀ : 0 < t - r := by linarith
  have hpow : (t - r) ^ lam * (t - r)⁻¹ = (t - r) ^ (lam - 1) := by
    rw [← Real.rpow_neg_one (t - r), ← Real.rpow_add hB₀, ← sub_eq_add_neg]
  calc (t - r) ^ lam / ((t + r) * ((t - r) - (q - s)))
      ≤ (t - r) ^ lam / ((t + r) * (t - r)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) hA₀.le)
    _ = (t + r)⁻¹ * (t - r) ^ (lam - 1) := by
        rw [← hpow]; field_simp [hA₀.ne', hB₀.ne']

end Helpers

/-! ### 2. Outer and Inner Characteristic Integral Estimates (§4, Prop. 4.4) -/

section IntegralPieces

theorem outer_char_bound {μ p κ CK α : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) (hκ : IsAdmissibleKappa μ p κ)
    (hCK : 0 < CK) (hα : α ≤ liouvilleLambda μ) (K : ℝ → ℝ → ℝ → ℝ)
    (hK_cont : ContinuousOn (fun q : ℝ × (ℝ × ℝ) ↦ K q.1 q.2.1 q.2.2)
      { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 })
    (hK_bd : ∀ t r s q : ℝ, 1 ≤ t → 0 ≤ r → r ≤ t → 1 ≤ s → s ≤ t → 0 ≤ q → q ≤ s →
      |t - s - r| ≤ q → q ≤ t - s + r →
      |K t s (r - q)| ≤ CK * (s + q) ^ α * ((s + q) - (q - s)) ^ (-liouvilleLambda μ)) :
    ∃ C > 0, ∀ (H : ℝ → ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContinuousOn (Function.uncurry H) (Ici (1 : ℝ) ×ˢ univ) →
      (∀ s ρ, 1 ≤ s → s ≤ |ρ| → H s ρ = 0) →
      (∀ s q, 1 ≤ s → 0 ≤ q → q ≤ s →
        |H s q| ≤ M * q * s ^ (-nonlinearBeta μ p) *
          weightA s q ^ (-p) * weightB s q ^ (-p * (κ - 1))) →
      ∀ (t r : ℝ), 1 ≤ t → 0 ≤ r → r ≤ t →
        |∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r), K t s (r - q) * H s q| ≤
          C * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  let β := nonlinearBeta μ p; let lam := liouvilleLambda μ
  have hκ_gt1 : 1 < κ := (one_lt_two_sub_beta_div hμ_lo hμ_hi hp_lo hp_hi).trans
    ((isAdmissibleKappa_def μ p κ).mp hκ).1
  obtain ⟨CI, hCI0, hCI⟩ := characteristic_integral_bound hμ_lo hμ_hi hp_lo hp_hi hκ 1
  let Kα : ℝ := max 1 ((2 : ℝ) ^ (-α))
  let C : ℝ := (1 / 2 : ℝ) * (CK * (2 : ℝ) ^ (β - 1)) * CI * Kα * (2 * max 1 (κ - 1) / (κ - 1))
  refine ⟨C, by positivity, fun H M hM hH_cont hH_van hH_bd t r ht hr0 hrt ↦ ?_⟩
  let A₀ : ℝ := t + r; let B₀ : ℝ := t - r; let ξ_lo : ℝ := max 1 B₀
  have hξ_one : 1 ≤ ξ_lo := le_max_left _ _
  have hξ_le : ξ_lo ≤ A₀ := max_le (by dsimp [A₀]; linarith) (by dsimp [A₀, B₀]; linarith)
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ K t p.2 (r - p.1) * H p.2 p.1)
      (Icc 0 (t - 1 + r) ×ˢ Icc 1 t) := by
    refine (hK_cont.comp (by fun_prop : Continuous fun p : ℝ × ℝ ↦ (t, (p.2, r - p.1))).continuousOn
      ?_).mul (hH_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun _ hp ↦ ⟨hp.2.1, trivial⟩)
    rintro ⟨q, s⟩ ⟨hq, hs⟩
    have hsq : (r - q) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs (r - q)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hq.2, hs.1], by linarith [hq.1, hrt]⟩) 2
    exact ⟨by linarith, by linarith [hs.1], by change (r - q) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
  let c₀ : ℝ := CK * (2 : ℝ) ^ (β - 1) * M
  let ψ : ℝ → ℝ → ℝ := fun ξ η ↦
    c₀ * (ξ ^ α * (1 + ξ) ^ (-p)) * (ξ + η) ^ 1 * (ξ - η) ^ (-β - lam) * (1 - η) ^ (-p * (κ - 1))
  have hg_cont : ContinuousOn (fun ξ : ℝ ↦ c₀ * (ξ ^ α * (1 + ξ) ^ (-p))) (Icc ξ_lo A₀) :=
    continuousOn_const.mul ((continuousOn_id.rpow_const (s := Icc ξ_lo A₀)
      fun _ hξ ↦ Or.inl (by dsimp; linarith [hξ_one, hξ.1])).mul
      (contOn_one_add_rpow (by linarith)))
  have hf_bd : ∀ s ∈ Icc (1 : ℝ) t, ∀ q ∈ Icc |t - s - r| (t - s + r), q ≤ s →
      ξ_lo ≤ s + q ∧ s + q ≤ A₀ ∧ -(s + q) ≤ q - s ∧ q - s ≤ 0 ∧
        |K t s (r - q) * H s q| ≤ ψ (s + q) (q - s) := fun s hs q hq hqs ↦ by
    have hq0 : 0 ≤ q := (abs_nonneg _).trans hq.1
    have hlo := (abs_le.mp hq.1).1
    have hlo_ξ : ξ_lo ≤ s + q :=
      max_le (by linarith [hs.1]) (by dsimp only [B₀]; linarith [(abs_le.mp hq.1).2])
    refine ⟨hlo_ξ, by dsimp [A₀]; linarith [hq.2], by linarith, by linarith, ?_⟩
    have hKb := hK_bd t r s q ht hr0 hrt hs.1 hs.2 hq0 hqs hq.1 hq.2
    rw [show (s + q) - (q - s) = 2 * s by ring] at hKb
    have hsrc := char_source_rpow_le hH_bd hs.1 hq0 hqs 0
    rw [pow_zero, one_mul, Nat.cast_one] at hsrc
    have hsq_nn : 0 ≤ s + q := by linarith [hs.1]
    rw [abs_mul]
    calc |K t s (r - q)| * |H s q|
        ≤ CK * (s + q) ^ α * ((2 * s) ^ (-lam) * |H s q|) :=
          (mul_le_mul_of_nonneg_right hKb (abs_nonneg _)).trans_eq (by ring)
      _ ≤ CK * (s + q) ^ α * ((2 : ℝ) ^ (β - 1) * M * (1 + (s + q)) ^ (-p) *
            ((s + q) + (q - s)) ^ 1 * ((s + q) - (q - s)) ^ (-β - lam) *
            (1 - (q - s)) ^ (-p * (κ - 1))) := mul_le_mul_of_nonneg_left hsrc (by positivity)
      _ = ψ (s + q) (q - s) := by dsimp [ψ, c₀, β, lam]; ring
  have hit := iterated_intervalIntegral_le_char_domain ht hξ_one hξ_le
    (by fun_prop : Continuous fun s ↦ |t - s - r|).continuousOn
    (by fun_prop : Continuous fun s ↦ t - s + r).continuousOn
    (fun s hs ↦ ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [hs.2], by linarith⟩, by linarith [hs.1]⟩)
    hf_cont (char_psi_continuousOn hξ_one 1 hg_cont)
    (fun ξ η h1 _ h3 h4 ↦ by
      have hξ0 : 0 ≤ ξ := by linarith [hξ_one]
      have hξη : 0 ≤ ξ - η := by linarith
      have h1η : 0 ≤ 1 - η := by linarith
      have h1ξ : 0 ≤ 1 + ξ := by linarith
      have hξp : 0 ≤ ξ + η := by linarith
      dsimp only [ψ, c₀]; positivity)
    (fun s hs q hq hsq ↦ by
      rw [hH_van s q hs.1 (by rw [abs_of_nonneg ((abs_nonneg _).trans hq.1)]; exact hsq.le),
        mul_zero])
    hf_bd
  have houter_eval : (∫ ξ in ξ_lo..A₀, ∫ η in (-ξ)..0, ψ ξ η) =
      ∫ ξ in ξ_lo..A₀, c₀ * (ξ ^ α * (1 + ξ) ^ (-p)) * charIntegral μ p κ 1 ξ :=
    intervalIntegral.integral_congr fun ξ _ ↦ by
      rw [charIntegral_def, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun η _ ↦ by dsimp [ψ, β, lam]; rw [pow_one]; ring
  have hξ_int := charIntegral_weighted_mono 1 hξ_one hξ_le (by dsimp [c₀]; positivity : 0 ≤ c₀)
    hα hCI
  rw [Nat.cast_one, show lam + 1 - 1 - κ - lam = -κ by dsimp [lam]; ring] at hξ_int
  have hκ_int := integral_one_add_neg_kappa_le hκ_gt1 ht hr0 hrt
  calc |∫ s in (1 : ℝ)..t, ∫ q in |t - s - r|..(t - s + r), K t s (r - q) * H s q|
      ≤ (1 / 2 : ℝ) * ∫ ξ in ξ_lo..A₀, c₀ * (ξ ^ α * (1 + ξ) ^ (-p)) * charIntegral μ p κ 1 ξ := by
        rw [← houter_eval]; exact hit
    _ ≤ (1 / 2 : ℝ) * (c₀ * CI * Kα * ∫ ξ in ξ_lo..A₀, (1 + ξ) ^ (-κ)) := by gcongr
    _ ≤ (1 / 2 : ℝ) * (c₀ * CI * Kα *
          ((2 * max 1 (κ - 1) / (κ - 1)) * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ))) := by
        gcongr
    _ = C * M * r * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by dsimp [C, c₀]; ring

private lemma inner_xi_integrals_bound {μ p κ : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) (hκ : IsAdmissibleKappa μ p κ) :
    let lam := liouvilleLambda μ
    ∃ C > 0, ∀ t r : ℝ, 1 ≤ t → 0 ≤ r → 1 < t - r →
      let A₀ := t + r; let B₀ := t - r
      A₀⁻¹ * B₀ ^ (lam - 1) * (∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (-κ - lam)) ≤
        C * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) ∧
      A₀⁻¹ * B₀ ^ (lam - 1) * (∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (1 - κ - lam)) ≤
        C * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  let lam := liouvilleLambda μ
  have hlam := liouvilleLambda_mem_Ico hμ_lo hμ_hi
  obtain ⟨hκ_lo, hκ_hi⟩ := (isAdmissibleKappa_def μ p κ).mp hκ
  have hκ_gt1 : 1 < κ := (one_lt_two_sub_beta_div hμ_lo hμ_hi hp_lo hp_hi).trans hκ_lo
  have hκlam_hi : κ + lam < 2 := by have := hκ_hi.trans_le (min_le_right _ _); dsimp [lam]; linarith
  have hκlam_lo : 1 < κ + lam := by linarith [hlam.1]
  let C₁ : ℝ := 2 * (2 : ℝ) ^ (1 - κ - lam) / (κ + lam - 1) * (2 : ℝ) ^ (κ - 1)
  let C₂ : ℝ := 2 * (2 : ℝ) ^ (2 - κ - lam) / (2 - κ - lam) * (2 : ℝ) ^ (κ - 1)
  refine ⟨max C₁ C₂, lt_max_of_lt_left (by positivity), fun t r ht hr0 hB_gt ↦ ?_⟩
  let A₀ := t + r; let B₀ := t - r
  have hA₀_pos : 0 < A₀ := by dsimp [A₀]; linarith
  have hB₀_pos : 0 < B₀ := by dsimp [B₀]; linarith
  have hA_inv : A₀⁻¹ ≤ 2 * (weightA t r)⁻¹ := by
    have hA_pos := weightA_pos ht hr0
    rw [inv_le_iff_one_le_mul₀' hA₀_pos]
    calc (1 : ℝ) ≤ 2 * A₀ * (weightA t r)⁻¹ :=
          (one_le_div hA_pos).mpr (by rw [weightA_def]; dsimp [A₀]; linarith)
      _ = A₀ * (2 * (weightA t r)⁻¹) := by ring
  have hB_pow : B₀ ^ (1 - κ) ≤ (2 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ) := by
    have hB_pos : 0 < weightB t r := by rw [weightB_def]; linarith
    have h1 := Real.rpow_le_rpow_of_nonpos hB_pos (by rw [weightB_def]; dsimp [B₀]; linarith :
      weightB t r ≤ 2 * B₀) (by linarith : 1 - κ ≤ 0)
    rw [Real.mul_rpow zero_le_two hB₀_pos.le, show (2 : ℝ) ^ (1 - κ) = ((2 : ℝ) ^ (κ - 1))⁻¹ by
      rw [← Real.rpow_neg zero_le_two, show -(κ - 1) = 1 - κ by ring]] at h1
    have h2p : 0 < (2 : ℝ) ^ (κ - 1) := by positivity
    calc B₀ ^ (1 - κ) = (2 : ℝ) ^ (κ - 1) * (((2 : ℝ) ^ (κ - 1))⁻¹ * B₀ ^ (1 - κ)) := by
          field_simp [h2p.ne']
      _ ≤ (2 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ) := mul_le_mul_of_nonneg_left h1 h2p.le
  have hB_nn : 0 ≤ B₀ ^ (lam - 1) := by positivity
  have hA_w_nn : 0 ≤ (weightA t r)⁻¹ := inv_nonneg.mpr (weightA_pos ht hr0).le
  have hB_w_nn : 0 ≤ weightB t r ^ (1 - κ) :=
    Real.rpow_nonneg (weightB_pos (by linarith : r ≤ t)).le _
  refine ⟨?_, ?_⟩
  · have hint : (∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (-κ - lam)) ≤
        (2 : ℝ) ^ (1 - κ - lam) / (κ + lam - 1) := by
      rw [integral_one_add_rpow_eq hB_gt.le (by norm_num) (by linarith),
        show -κ - lam + 1 = -(κ + lam - 1) by ring, show (1 + (1 : ℝ)) = 2 by norm_num,
        div_neg, ← neg_div, neg_sub, show -(κ + lam - 1) = 1 - κ - lam by ring]
      exact div_le_div_of_nonneg_right (sub_le_self _ (Real.rpow_nonneg (by linarith) _))
        (by linarith)
    have hB_cmp : B₀ ^ (lam - 1) ≤ (2 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ) :=
      (Real.rpow_le_rpow_of_exponent_le hB_gt.le (by linarith)).trans hB_pow
    have hint_nn : 0 ≤ ∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (-κ - lam) :=
      intervalIntegral.integral_nonneg hB_gt.le fun ξ hξ ↦ Real.rpow_nonneg (by linarith [hξ.1]) _
    calc A₀⁻¹ * B₀ ^ (lam - 1) * ∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (-κ - lam)
        ≤ (2 * (weightA t r)⁻¹) * ((2 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ)) *
            ((2 : ℝ) ^ (1 - κ - lam) / (κ + lam - 1)) := by gcongr
      _ = C₁ * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by dsimp [C₁]; ring
      _ ≤ max C₁ C₂ * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by gcongr; exact le_max_left _ _
  · have hint : (∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (1 - κ - lam)) ≤
        (2 : ℝ) ^ (2 - κ - lam) / (2 - κ - lam) * B₀ ^ (2 - κ - lam) := by
      rw [integral_one_add_rpow_eq hB_gt.le (by norm_num) (by linarith),
        show 1 - κ - lam + 1 = 2 - κ - lam by ring]
      have hle := Real.rpow_le_rpow (by linarith) (by linarith : 1 + B₀ ≤ 2 * B₀)
        (by linarith : 0 ≤ 2 - κ - lam)
      rw [Real.mul_rpow zero_le_two hB₀_pos.le] at hle
      have h1B : (1 + B₀) ^ (2 - κ - lam) - (1 + 1) ^ (2 - κ - lam) ≤
          (2 : ℝ) ^ (2 - κ - lam) * B₀ ^ (2 - κ - lam) := by
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 + 1) (2 - κ - lam)]
      exact (div_le_div_of_nonneg_right h1B (by linarith)).trans_eq (by ring)
    have hmul_B : B₀ ^ (lam - 1) * B₀ ^ (2 - κ - lam) = B₀ ^ (1 - κ) := by
      rw [← Real.rpow_add hB₀_pos]; congr 1; ring
    have hint_nn : 0 ≤ ∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (1 - κ - lam) :=
      intervalIntegral.integral_nonneg hB_gt.le fun ξ hξ ↦ Real.rpow_nonneg (by linarith [hξ.1]) _
    have h2c : 0 ≤ 2 * (2 : ℝ) ^ (2 - κ - lam) / (2 - κ - lam) := by
      have : 0 < 2 - κ - lam := by linarith
      positivity
    calc A₀⁻¹ * B₀ ^ (lam - 1) * ∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (1 - κ - lam)
        ≤ (2 * (weightA t r)⁻¹) * (B₀ ^ (lam - 1) *
            ((2 : ℝ) ^ (2 - κ - lam) / (2 - κ - lam) * B₀ ^ (2 - κ - lam))) := by
          rw [mul_assoc (A₀⁻¹)]
          exact mul_le_mul hA_inv (mul_le_mul_of_nonneg_left hint hB_nn)
            (mul_nonneg hB_nn hint_nn) (by positivity)
      _ = (2 * (2 : ℝ) ^ (2 - κ - lam) / (2 - κ - lam)) * (weightA t r)⁻¹ * B₀ ^ (1 - κ) := by
          rw [← hmul_B]; ring
      _ ≤ (2 * (2 : ℝ) ^ (2 - κ - lam) / (2 - κ - lam)) * (weightA t r)⁻¹ *
            ((2 : ℝ) ^ (κ - 1) * weightB t r ^ (1 - κ)) := by gcongr
      _ = C₂ * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by dsimp [C₂]; ring
      _ ≤ max C₁ C₂ * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by gcongr; exact le_max_right _ _

theorem inner_mapsTo_triple {t r : ℝ} (ht : 1 ≤ t) (hr0 : 0 ≤ r) (hrt : r ≤ t) :
    let Ω : Set (ℝ × (ℝ × ℝ)) := { q | 0 < q.1 ∧ 0 < q.2.1 ∧ q.2.2 ^ 2 < q.1 ^ 2 + q.2.1 ^ 2 }
    MapsTo (fun q : ℝ × ℝ ↦ (t, (q.2, r - q.1))) (Icc 0 (t - 1 - r) ×ˢ Icc 1 (t - r)) Ω ∧
      MapsTo (fun q : ℝ × ℝ ↦ (t, (q.2, r + q.1))) (Icc 0 (t - 1 - r) ×ˢ Icc 1 (t - r)) Ω := by
  refine ⟨fun ⟨q, s⟩ ⟨hq, hs⟩ ↦ ?_, fun ⟨q, s⟩ ⟨hq, hs⟩ ↦ ?_⟩
  · have hsq : (r - q) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs (r - q)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hq.2, hs.1], by linarith [hq.1, hrt]⟩) 2
    exact ⟨by linarith, by linarith [hs.1], by change (r - q) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩
  · have hsq : (r + q) ^ 2 ≤ t ^ 2 := by
      rw [← sq_abs (r + q)]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_le.mpr ⟨by linarith [hq.1, hr0], by linarith [hq.2]⟩) 2
    exact ⟨by linarith, by linarith [hs.1], by change (r + q) ^ 2 < t ^ 2 + s ^ 2; nlinarith [hs.1]⟩

theorem inner_char_bound {μ p κ CK : ℝ} (hμ_lo : 14 / 5 ≤ μ) (hμ_hi : μ < 3)
    (hp_lo : 5 / 3 < p) (hp_hi : p ≤ 1 + 2 / μ) (hκ : IsAdmissibleKappa μ p κ) (hCK : 0 < CK) :
    ∃ C > 0, ∀ (ΔK : ℝ → ℝ → ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ) (M : ℝ), 0 ≤ M →
      ContinuousOn (Function.uncurry H) (Ici (1 : ℝ) ×ˢ univ) →
      (∀ s ρ, 1 ≤ s → s ≤ |ρ| → H s ρ = 0) →
      (∀ s q, 1 ≤ s → 0 ≤ q → q ≤ s →
        |H s q| ≤ M * q * s ^ (-nonlinearBeta μ p) *
          weightA s q ^ (-p) * weightB s q ^ (-p * (κ - 1))) →
      ∀ (t r a b : ℝ), 1 ≤ t → 0 ≤ r → r ≤ t → 0 ≤ a → 0 ≤ b →
        (1 < t - r → ContinuousOn (fun q : ℝ × ℝ ↦ ΔK t q.2 r q.1)
          (Icc 0 (t - 1 - r) ×ˢ Icc 1 (t - r))) →
        (∀ s q, 1 ≤ s → s ≤ t - r → 0 ≤ q → q ≤ min s (t - s - r) →
          |ΔK t s r q| ≤ CK * ((a * q + b) * (t - r) ^ liouvilleLambda μ /
            ((t + r) * ((t - r) - (q - s)))) * ((s + q) - (q - s)) ^ (-liouvilleLambda μ)) →
        |∫ s in (1 : ℝ)..max 1 (t - r), ∫ q in (0 : ℝ)..(t - s - r), ΔK t s r q * H s q| ≤
          C * M * (a + b) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by
  let β := nonlinearBeta μ p; let lam := liouvilleLambda μ
  obtain ⟨CI1, hCI10, hCI1⟩ := characteristic_integral_bound hμ_lo hμ_hi hp_lo hp_hi hκ 1
  obtain ⟨CI2, hCI20, hCI2⟩ := characteristic_integral_bound hμ_lo hμ_hi hp_lo hp_hi hκ 2
  obtain ⟨Cxi, hCxi0, hCxi⟩ := inner_xi_integrals_bound hμ_lo hμ_hi hp_lo hp_hi hκ
  let Kmax : ℝ := max ((2 : ℝ) ^ (β - 1) * CI1) ((2 : ℝ) ^ (β - 2) * CI2)
  let C : ℝ := (1 / 2 : ℝ) * CK * Kmax * Cxi
  refine ⟨C, by positivity,
    fun ΔK H M hM hH_cont hH_van hH_bd t r a b ht hr0 hrt ha hb hK_c hK_in ↦ ?_⟩
  rcases le_or_gt (t - r) 1 with hB_le | hB_gt
  · rw [max_eq_left hB_le, intervalIntegral.integral_same, abs_zero]
    have hA : 0 ≤ (weightA t r)⁻¹ := inv_nonneg.mpr (weightA_pos ht hr0).le
    have hB : 0 ≤ weightB t r ^ (1 - κ) := Real.rpow_nonneg (weightB_pos hrt).le _
    positivity
  · rw [max_eq_right hB_gt.le]
    let A₀ : ℝ := t + r; let B₀ : ℝ := t - r
    have hA₀_pos : 0 < A₀ := by dsimp [A₀]; linarith
    have hB₀_pos : 0 < B₀ := by dsimp [B₀]; linarith
    let c₀ : ℝ := CK * M * A₀⁻¹ * B₀ ^ (lam - 1)
    let c₁ : ℝ := c₀ * (2 : ℝ) ^ (β - 1) * b; let c₂ : ℝ := c₀ * (2 : ℝ) ^ (β - 2) * a
    let ψ₁ : ℝ → ℝ → ℝ := fun ξ η ↦
      c₁ * (1 + ξ) ^ (-p) * (ξ + η) ^ 1 * (ξ - η) ^ (-β - lam) * (1 - η) ^ (-p * (κ - 1))
    let ψ₂ : ℝ → ℝ → ℝ := fun ξ η ↦
      c₂ * (1 + ξ) ^ (-p) * (ξ + η) ^ 2 * (ξ - η) ^ (-β - lam) * (1 - η) ^ (-p * (κ - 1))
    let ψ : ℝ → ℝ → ℝ := fun ξ η ↦ ψ₁ ξ η + ψ₂ ξ η
    have hc₀_nn : 0 ≤ c₀ := by dsimp [c₀]; positivity
    have hpow_c : ContinuousOn (fun ξ : ℝ ↦ (1 + ξ) ^ (-p)) (Icc 1 B₀) :=
      contOn_one_add_rpow (by norm_num)
    have hψ_cont : ContinuousOn (Function.uncurry ψ) (Icc 1 B₀ ×ˢ Icc (-B₀) 0) :=
      ((char_psi_continuousOn (ξ_lo := 1) (ξ_hi := B₀) (β := β) (lam := lam) (p := p) (κ := κ)
        le_rfl 1 (continuousOn_const.mul hpow_c)).add
        (char_psi_continuousOn (ξ_lo := 1) (ξ_hi := B₀) (β := β) (lam := lam) (p := p) (κ := κ)
          le_rfl 2 (continuousOn_const.mul hpow_c))).congr fun _ _ ↦ rfl
    have hf_bd : ∀ s ∈ Icc (1 : ℝ) B₀, ∀ q ∈ Icc (0 : ℝ) (t - s - r), q ≤ s →
        1 ≤ s + q ∧ s + q ≤ B₀ ∧ -(s + q) ≤ q - s ∧ q - s ≤ 0 ∧
          |ΔK t s r q * H s q| ≤ ψ (s + q) (q - s) := fun s hs q hq hqs ↦ by
      refine ⟨by linarith [hs.1, hq.1], by dsimp [B₀]; linarith [hq.2], by linarith [hq.1],
        by linarith, ?_⟩
      have hq0 := hq.1
      have hKb := hK_in s q hs.1 hs.2 hq0 (le_min hqs hq.2)
      rw [show (s + q) - (q - s) = 2 * s by ring] at hKb
      have hden := inner_kernel_factor_le (lam := lam) ht hr0 hB_gt hqs
      have hsrc0 := char_source_rpow_le hH_bd hs.1 hq0 hqs 0
      rw [pow_zero, one_mul, Nat.cast_one] at hsrc0
      have hsrc1 := char_source_rpow_le hH_bd hs.1 hq0 hqs 1
      rw [pow_one, show ((1 + 1 : ℕ) : ℝ) = 2 by norm_num, show (1 + 1 : ℕ) = 2 by rfl] at hsrc1
      have hlin : (a * q + b) * (t - r) ^ lam / ((t + r) * (t - r - (q - s))) ≤
          (a * q + b) * (A₀⁻¹ * B₀ ^ (lam - 1)) := by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hden (by positivity)
      rw [abs_mul]
      calc |ΔK t s r q| * |H s q|
          ≤ (CK * ((a * q + b) * (A₀⁻¹ * B₀ ^ (lam - 1))) * (2 * s) ^ (-lam)) * |H s q| :=
            mul_le_mul_of_nonneg_right (hKb.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hlin hCK.le)
              (Real.rpow_nonneg (by linarith [hs.1] : 0 ≤ 2 * s) _))) (abs_nonneg _)
        _ = CK * A₀⁻¹ * B₀ ^ (lam - 1) * b * ((2 * s) ^ (-lam) * |H s q|) +
              CK * A₀⁻¹ * B₀ ^ (lam - 1) * a * (q * (2 * s) ^ (-lam) * |H s q|) := by ring
        _ ≤ CK * A₀⁻¹ * B₀ ^ (lam - 1) * b * ((2 : ℝ) ^ (β - 1) * M * (1 + (s + q)) ^ (-p) *
              ((s + q) + (q - s)) ^ 1 * ((s + q) - (q - s)) ^ (-β - lam) *
              (1 - (q - s)) ^ (-p * (κ - 1))) +
            CK * A₀⁻¹ * B₀ ^ (lam - 1) * a * ((2 : ℝ) ^ (β - 2) * M * (1 + (s + q)) ^ (-p) *
              ((s + q) + (q - s)) ^ 2 * ((s + q) - (q - s)) ^ (-β - lam) *
              (1 - (q - s)) ^ (-p * (κ - 1))) :=
            add_le_add (mul_le_mul_of_nonneg_left hsrc0 (by positivity))
              (mul_le_mul_of_nonneg_left hsrc1 (by positivity))
        _ = ψ (s + q) (q - s) := by dsimp [ψ, ψ₁, ψ₂, c₁, c₂, c₀, β, lam]; ring
    have hit := iterated_intervalIntegral_le_char_domain hB_gt.le le_rfl hB_gt.le
      continuousOn_const (by fun_prop : Continuous fun s ↦ t - s - r).continuousOn
      (fun s hs ↦ ⟨le_rfl, by have : s ≤ t - r := hs.2; linarith, by linarith [hs.1]⟩)
      ((hK_c hB_gt).mul (hH_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
        fun _ hp ↦ ⟨hp.2.1, trivial⟩))
      hψ_cont
      (fun ξ η h1 _ h3 h4 ↦ by
        have h1ξ : 0 ≤ 1 + ξ := by linarith
        have hξη : 0 ≤ ξ - η := by linarith
        have h1η : 0 ≤ 1 - η := by linarith
        have hξp : 0 ≤ ξ + η := by linarith
        dsimp only [ψ, ψ₁, ψ₂, c₁, c₂]; positivity)
      (fun s hs q hq hsq ↦ by
        rw [hH_van s q hs.1 (by rw [abs_of_nonneg hq.1]; exact hsq.le), mul_zero])
      hf_bd
    have houter_eval : (∫ ξ in (1 : ℝ)..B₀, ∫ η in (-ξ)..0, ψ ξ η) =
        ∫ ξ in (1 : ℝ)..B₀,
          (c₁ * (1 + ξ) ^ (-p) * charIntegral μ p κ 1 ξ +
            c₂ * (1 + ξ) ^ (-p) * charIntegral μ p κ 2 ξ) := by
      refine intervalIntegral.integral_congr fun ξ hξu ↦ ?_
      rw [Set.uIcc_of_le hB_gt.le] at hξu
      have h_int : ∀ (j : ℕ) (cj : ℝ), IntervalIntegrable (fun η : ℝ ↦
          cj * (1 + ξ) ^ (-p) * (ξ + η) ^ j * (ξ - η) ^ (-β - lam) * (1 - η) ^ (-p * (κ - 1)))
          volume (-ξ) 0 := fun j cj ↦
        (((((continuousOn_const.mul (by fun_prop)).mul
          ((by fun_prop : Continuous fun η : ℝ ↦ ξ - η).continuousOn.rpow_const fun _ hη ↦
            Or.inl (by linarith [hξu.1, hη.2]))).mul
          ((by fun_prop : Continuous fun η : ℝ ↦ 1 - η).continuousOn.rpow_const fun _ hη ↦
            Or.inl (by linarith [hη.2])))).mono
          (Set.uIcc_of_le (by linarith [hξu.1] : -ξ ≤ 0)).subset).intervalIntegrable
      rw [show (∫ η in (-ξ)..0, ψ ξ η) = (∫ η in (-ξ)..0, ψ₁ ξ η) + ∫ η in (-ξ)..0, ψ₂ ξ η from
        intervalIntegral.integral_add (h_int 1 c₁) (h_int 2 c₂),
        charIntegral_def, charIntegral_def, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      congr 1 <;> refine intervalIntegral.integral_congr fun η _ ↦ ?_ <;>
        [dsimp [ψ₁, β, lam]; dsimp [ψ₂, β, lam]] <;> ring
    have hc1_nn : 0 ≤ c₁ := by dsimp [c₁]; positivity
    have hc2_nn : 0 ≤ c₂ := by dsimp [c₂]; positivity
    have hi1 : IntervalIntegrable
        (fun ξ : ℝ ↦ c₁ * (1 + ξ) ^ (-p) * charIntegral μ p κ 1 ξ) volume 1 B₀ :=
      (((continuousOn_const.mul hpow_c).mul
        (charIntegral_continuousOn μ p κ 1 le_rfl hB_gt.le)).mono
        (Set.uIcc_of_le hB_gt.le).subset).intervalIntegrable
    have hi2 : IntervalIntegrable
        (fun ξ : ℝ ↦ c₂ * (1 + ξ) ^ (-p) * charIntegral μ p κ 2 ξ) volume 1 B₀ :=
      (((continuousOn_const.mul hpow_c).mul
        (charIntegral_continuousOn μ p κ 2 le_rfl hB_gt.le)).mono
        (Set.uIcc_of_le hB_gt.le).subset).intervalIntegrable
    have hm1 := charIntegral_weighted_mono (α := 0) (α_top := 0) 1 le_rfl hB_gt.le
      hc1_nn le_rfl hCI1
    have hm2 := charIntegral_weighted_mono (α := 0) (α_top := 0) 2 le_rfl hB_gt.le
      hc2_nn le_rfl hCI2
    simp only [Real.rpow_zero, one_mul, neg_zero, max_self, mul_one] at hm1 hm2
    rw [show (0 : ℝ) + (1 : ℕ) - 1 - κ - liouvilleLambda μ = -κ - lam by dsimp [lam]; ring]
      at hm1
    rw [show (0 : ℝ) + (2 : ℕ) - 1 - κ - liouvilleLambda μ = 1 - κ - lam by dsimp [lam]; ring]
      at hm2
    obtain ⟨hxi1, hxi2⟩ := hCxi t r ht hr0 hB_gt
    have hK1 := le_max_left ((2 : ℝ) ^ (β - 1) * CI1) ((2 : ℝ) ^ (β - 2) * CI2)
    have hK2 := le_max_right ((2 : ℝ) ^ (β - 1) * CI1) ((2 : ℝ) ^ (β - 2) * CI2)
    have hnn1 : 0 ≤ A₀⁻¹ * B₀ ^ (lam - 1) * ∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (-κ - lam) :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hB_gt.le fun ξ hξ ↦
        Real.rpow_nonneg (by linarith [hξ.1]) _)
    have hnn2 : 0 ≤ A₀⁻¹ * B₀ ^ (lam - 1) * ∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (1 - κ - lam) :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hB_gt.le fun ξ hξ ↦
        Real.rpow_nonneg (by linarith [hξ.1]) _)
    have hA_nn : 0 ≤ (weightA t r)⁻¹ := inv_nonneg.mpr (weightA_pos ht hr0).le
    have hB_nn : 0 ≤ weightB t r ^ (1 - κ) := Real.rpow_nonneg (weightB_pos hrt).le _
    calc |∫ s in (1 : ℝ)..B₀, ∫ q in (0 : ℝ)..(t - s - r), ΔK t s r q * H s q|
        ≤ (1 / 2 : ℝ) * ((∫ ξ in (1 : ℝ)..B₀, c₁ * (1 + ξ) ^ (-p) * charIntegral μ p κ 1 ξ) +
            ∫ ξ in (1 : ℝ)..B₀, c₂ * (1 + ξ) ^ (-p) * charIntegral μ p κ 2 ξ) := by
          rw [← intervalIntegral.integral_add hi1 hi2, ← houter_eval]; exact hit
      _ ≤ (1 / 2 : ℝ) * (c₁ * CI1 * (∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (-κ - lam)) +
            c₂ * CI2 * (∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (1 - κ - lam))) :=
          mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (by norm_num)
      _ = (1 / 2 : ℝ) * CK * M * ((2 : ℝ) ^ (β - 1) * CI1) * b *
            (A₀⁻¹ * B₀ ^ (lam - 1) * ∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (-κ - lam)) +
          (1 / 2 : ℝ) * CK * M * ((2 : ℝ) ^ (β - 2) * CI2) * a *
            (A₀⁻¹ * B₀ ^ (lam - 1) * ∫ ξ in (1 : ℝ)..B₀, (1 + ξ) ^ (1 - κ - lam)) := by
          dsimp [c₁, c₂, c₀]; ring
      _ ≤ (1 / 2 : ℝ) * CK * M * Kmax * b * (Cxi * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) +
          (1 / 2 : ℝ) * CK * M * Kmax * a * (Cxi * (weightA t r)⁻¹ * weightB t r ^ (1 - κ)) :=
          add_le_add (by gcongr) (by gcongr)
      _ = C * M * (a + b) * (weightA t r)⁻¹ * weightB t r ^ (1 - κ) := by dsimp [C]; ring

end IntegralPieces

end Papers.arxiv_2608_29258

end
