module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martijn Gösgens, Bart P. G. van Parys,
   Bert Zwart, "Large and Moderate Deviations for Conservative Tail-Index Estimation",
   arXiv:2609.31127v1, https://arxiv.org/abs/2609.31127v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_31127.Defs

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Function.Egorov
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Second-Order Regular Variation Auxiliary Machinery and Negative-`ρ` Case

Develops the auxiliary second-order regular variation machinery for conservative tail-index
estimation from Martijn Gösgens, Bart P. G. van Parys, and Bert Zwart, *Large and Moderate
Deviations for Conservative Tail-Index Estimation* (`arXiv:2609.31127`):

1. Measurable surrogate `socRatioAux` for `A`, regular variation of `|socRatioAux|`, eventual
   constant sign of `A` via Egorov's theorem, and uniform convergence / supremum asymptotics.
2. Slowly varying part `socSlowlyVaryingPart`, uniform convergence of the second-order ratio, and
   the direct `ρ < 0` case (`exists_secondOrderAux_haan_neg`) of de Haan–Ferreira
   Theorem 2.3.9.

## Main declarations

* `socRatioAux`, `socRatioAux_measurable`, `socRatioAux_isEquivalent`,
  `abs_socRatioAux_isRegularlyVarying`, `abs_socRatioAux_tendstoUniformlyOn`,
  `eventually_pos_or_neg_of_satisfiesSecondOrderCond`.
* `tendsto_sSup_div_of_isRegularlyVarying`, `abs_isEquivalent_tendsto_sup`.
* `socSlowlyVaryingPart`, `exists_secondOrderAux_haan_neg`.

## Source correspondence

Corresponds to `body.tex` (`\label{eq:haan-soc}` and supporting
second-order regular variation preliminaries).
-/

public section

noncomputable section

open Filter MeasureTheory Real Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2609_31127

/-! ### 1. Measurable Surrogate for `A`, Regular Variation, and Eventual Constant Sign -/

lemma secondOrderKernel_pos {ρ x : ℝ} (hx : 1 < x) : 0 < secondOrderKernel ρ x := by
  rw [secondOrderKernel_def]
  split_ifs with hρ
  · exact Real.log_pos hx
  · rcases lt_or_gt_of_ne hρ with hneg | hpos
    · exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.rpow_lt_one_of_one_lt_of_neg hx hneg)) hneg
    · exact div_pos (sub_pos.mpr (Real.one_lt_rpow hx hpos)) hpos

/-- Measurable surrogate for the second-order rate function `A`, built from `tailRestrict U`
so it is Borel measurable without assuming measurability of `U` or `A`. -/
def socRatioAux (U : ℝ → ℝ) (α ρ t : ℝ) : ℝ :=
  (tailRestrict U (2 * t) / tailRestrict U t - 2 ^ (1 / α)) /
    (2 ^ (1 / α) * secondOrderKernel ρ 2)

lemma socRatioAux_def (U : ℝ → ℝ) (α ρ t : ℝ) :
    socRatioAux U α ρ t =
      (tailRestrict U (2 * t) / tailRestrict U t - 2 ^ (1 / α)) /
        (2 ^ (1 / α) * secondOrderKernel ρ 2) := (rfl)

lemma socRatioAux_measurable {U : ℝ → ℝ} (hU : MonotoneOn U (Set.Ioi 1)) (α ρ : ℝ) :
    Measurable (socRatioAux U α ρ) := by
  have hfun : socRatioAux U α ρ = fun t ↦
      (tailRestrict U (2 * t) / tailRestrict U t - 2 ^ (1 / α)) /
        (2 ^ (1 / α) * secondOrderKernel ρ 2) := funext (socRatioAux_def U α ρ)
  rw [hfun]
  have hm := measurable_tailRestrict hU
  exact (((hm.comp (measurable_const.mul measurable_id)).div hm).sub measurable_const).div_const _

lemma IsSignedRegularlyVarying.eventually_ne_zero {A : ℝ → ℝ} {ρ : ℝ}
    (hA : IsSignedRegularlyVarying A ρ) : ∀ᶠ t in atTop, A t ≠ 0 :=
  (isSignedRegularlyVarying_def A ρ ▸ hA).1

lemma IsSignedRegularlyVarying.tendsto_div {A : ℝ → ℝ} {ρ : ℝ}
    (hA : IsSignedRegularlyVarying A ρ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ A (t * x) / A t) atTop (𝓝 (x ^ ρ)) :=
  (isSignedRegularlyVarying_def A ρ ▸ hA).2 x hx

lemma IsSignedRegularlyVarying.abs_isRegularlyVarying {A : ℝ → ℝ} {ρ : ℝ}
    (hA : IsSignedRegularlyVarying A ρ) :
    Asymptotics.IsRegularlyVarying (fun t ↦ |A t|) ρ := by
  rw [Asymptotics.isRegularlyVarying_iff]
  refine ⟨hA.eventually_ne_zero.mono fun _ ht ↦ abs_pos.mpr ht, fun c hc ↦ ?_⟩
  have hlim := ((continuous_abs.tendsto (c ^ ρ)).comp (hA.tendsto_div hc)).congr
    (f₂ := fun t ↦ |A (c * t)| / |A t|)
    fun t ↦ by simp only [Function.comp_apply, abs_div, mul_comm c t]
  simpa only [abs_of_pos (Real.rpow_pos_of_pos hc ρ)] using hlim

lemma isEquivalent_ne_zero_left {f g : ℝ → ℝ} (h : f ~[atTop] g)
    (hg : ∀ᶠ t in atTop, g t ≠ 0) : ∀ᶠ t in atTop, f t ≠ 0 := by
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hg).mp h
  filter_upwards [hg, hlim.eventually (lt_mem_nhds zero_lt_one)] with t _ hdiv h0
  rw [Pi.div_apply, h0, zero_div] at hdiv; exact lt_irrefl 0 hdiv

lemma IsSignedRegularlyVarying.of_isEquivalent {A B : ℝ → ℝ} {ρ : ℝ}
    (hB : IsSignedRegularlyVarying B ρ) (hAB : A ~[atTop] B) :
    IsSignedRegularlyVarying A ρ := by
  rw [isSignedRegularlyVarying_def]
  have hBne := hB.eventually_ne_zero
  have hAne := isEquivalent_ne_zero_left hAB hBne
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hBne).mp hAB
  refine ⟨hAne, fun x hx ↦ ?_⟩
  have hmul_x : Tendsto (fun t ↦ t * x) atTop atTop :=
    (tendsto_id.const_mul_atTop hx).congr fun t ↦ mul_comm x t
  have hprod := ((hlim.comp hmul_x).mul (hB.tendsto_div hx)).mul (hlim.inv₀ one_ne_zero)
  rw [one_mul, inv_one, mul_one] at hprod
  refine hprod.congr' ?_
  filter_upwards [hBne, hmul_x.eventually hBne, hAne] with t hBt hBxt hAt
  simp only [Function.comp_apply, Pi.div_apply]; field_simp [hBt, hBxt, hAt]

lemma isEquivalent_abs {f g : ℝ → ℝ} (h : f ~[atTop] g) :
    (fun t ↦ |f t|) ~[atTop] (fun t ↦ |g t|) := by
  rw [Asymptotics.IsEquivalent, Asymptotics.isLittleO_iff] at h ⊢
  intro c hc
  filter_upwards [h hc] with t ht
  simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs] at ht ⊢
  exact (abs_abs_sub_abs_le_abs_sub (f t) (g t)).trans ht

private lemma sign_of_tendsto_div_one {f g : ℝ → ℝ}
    (hlim : Tendsto (fun t ↦ f t / g t) atTop (𝓝 1))
    (hg : (∀ᶠ t in atTop, 0 < g t) ∨ (∀ᶠ t in atTop, g t < 0)) :
    (∀ᶠ t in atTop, 0 < f t) ∨ (∀ᶠ t in atTop, f t < 0) := by
  have hpos := hlim.eventually (lt_mem_nhds zero_lt_one)
  rcases hg with hp | hn
  · exact Or.inl (hp.and hpos |>.mono fun _ ⟨h1, h2⟩ ↦ (div_pos_iff_of_pos_right h1).mp h2)
  · exact Or.inr (hn.and hpos |>.mono fun _ ⟨h1, h2⟩ ↦
      (div_pos_iff.mp h2).elim (fun hx ↦ False.elim (lt_asymm h1 hx.2)) And.left)

private lemma div_eq_abs_div_abs_of_sign {g : ℝ → ℝ}
    (hsign : (∀ᶠ t in atTop, 0 < g t) ∨ (∀ᶠ t in atTop, g t < 0)) :
    ∃ T : ℝ, ∀ t₁ ≥ T, ∀ t₂ ≥ T, g t₂ / g t₁ = |g t₂| / |g t₁| := by
  rcases hsign with hp | hn
  · obtain ⟨T, hT⟩ := eventually_atTop.mp hp
    exact ⟨T, fun t₁ h₁ t₂ h₂ ↦ by rw [abs_of_pos (hT t₁ h₁), abs_of_pos (hT t₂ h₂)]⟩
  · obtain ⟨T, hT⟩ := eventually_atTop.mp hn
    exact ⟨T, fun t₁ h₁ t₂ h₂ ↦ by
      rw [abs_of_neg (hT t₁ h₁), abs_of_neg (hT t₂ h₂), neg_div_neg_eq]⟩

theorem socRatioAux_isEquivalent {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (h : SatisfiesSecondOrderCond U α A ρ) :
    socRatioAux U α ρ ~[atTop] A := by
  obtain ⟨_, _, _, _, hA_srv, _, hsoc⟩ := satisfiesSecondOrderCond_def U α A ρ ▸ h
  have hc_pos : 0 < 2 ^ (1 / α) * secondOrderKernel ρ 2 :=
    mul_pos (Real.rpow_pos_of_pos two_pos _) (secondOrderKernel_pos one_lt_two)
  rw [Asymptotics.isEquivalent_iff_tendsto_one hA_srv.eventually_ne_zero]
  have hlim := (hsoc 2 two_pos).div_const (2 ^ (1 / α) * secondOrderKernel ρ 2)
  rw [div_self hc_pos.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have h2t : 1 < 2 * t := by linarith
  change _ = socRatioAux U α ρ t / A t
  rw [socRatioAux_def, tailRestrict_def, tailRestrict_def,
    ite_eq_left_iff.mpr fun hn ↦ (hn h2t).elim,
    ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim, mul_comm t 2]
  ring

theorem abs_socRatioAux_isRegularlyVarying {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (h : SatisfiesSecondOrderCond U α A ρ) :
    Asymptotics.IsRegularlyVarying (fun t ↦ |socRatioAux U α ρ t|) ρ :=
  (satisfiesSecondOrderCond_def U α A ρ ▸ h).2.2.2.2.1.abs_isRegularlyVarying.of_isEquivalent
    (isEquivalent_abs (socRatioAux_isEquivalent h))

theorem abs_socRatioAux_tendstoUniformlyOn {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (h : SatisfiesSecondOrderCond U α A ρ) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun x c ↦ |socRatioAux U α ρ (c * x)| / |socRatioAux U α ρ x|)
      (fun c ↦ c ^ ρ) atTop (Icc a b) :=
  (abs_socRatioAux_isRegularlyVarying h).tendstoUniformlyOn_div
    (continuous_abs.measurable.comp
      (socRatioAux_measurable (satisfiesSecondOrderCond_def U α A ρ ▸ h).2.2.2.1 α ρ)) ha

private lemma exists_shift_mem_sdiff {B : ℝ} {t₁ t₂ : Set ℝ}
    (ht₁ : volume t₁ ≤ ENNReal.ofReal (1 / 3)) (ht₂ : volume t₂ ≤ ENNReal.ofReal (1 / 3))
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (-B) B) :
    ∃ z ∈ Icc (0 : ℝ) 1 \ t₂, s₀ + z ∈ Icc (-B) (B + 1) \ t₁ := by
  let F : Set ℝ := Icc (0 : ℝ) 1 \ t₂
  have hF_vol : ENNReal.ofReal (2 / 3) ≤ volume F := by
    have h1 : ENNReal.ofReal 1 ≤ volume F + volume t₂ := by
      rw [← (by simp [Real.volume_Icc] : volume (Icc (0 : ℝ) 1) = ENNReal.ofReal 1)]
      exact (measure_mono fun x hx ↦ (em (x ∈ t₂)).elim Or.inr fun h ↦ Or.inl ⟨hx, h⟩).trans
        (measure_union_le F t₂)
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      ((by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num :
        ENNReal.ofReal (2 / 3) + ENNReal.ofReal (1 / 3) = ENNReal.ofReal 1).trans_le
        (h1.trans (add_le_add_right ht₂ _)))
  by_contra h_empty; push Not at h_empty
  have hK_t₁ : (fun z ↦ s₀ + z) '' F ⊆ t₁ := by
    rintro _ ⟨z, hz, rfl⟩; by_contra hyt₁
    exact h_empty z hz ⟨⟨by linarith [hs₀.1, hz.1.1], by linarith [hs₀.2, hz.1.2]⟩, hyt₁⟩
  have h_real := (ENNReal.ofReal_le_ofReal_iff (by norm_num)).mp
    (hF_vol.trans ((by simp [Set.image_add_left, measure_preimage_add] :
      volume ((fun z ↦ s₀ + z) '' F) = volume F).symm.trans_le
        ((measure_mono hK_t₁).trans ht₁)))
  norm_num at h_real

private lemma tendstoUniformlyOn_cocycle {H w : ℝ → ℝ → ℝ} {q w_lim : ℝ → ℝ} {B M_q M_e : ℝ}
    (hMq : 0 ≤ M_q) (hMe : 0 ≤ M_e) (hHm : ∀ v : ℝ, Measurable (H v))
    (hqm : StronglyMeasurable q) (hlim : ∀ y : ℝ, Tendsto (fun u ↦ H u y) atTop (𝓝 (q y)))
    (hq_bdd : ∀ z ∈ Icc (0 : ℝ) 1, |q z| ≤ M_q)
    (hw_unif : TendstoUniformlyOn w w_lim atTop (Icc (-B) B))
    (hw_bdd : ∀ s ∈ Icc (-B) B, |w_lim s| ≤ M_e)
    (hq_coc : ∀ s ∈ Icc (-B) B, ∀ z ∈ Icc (0 : ℝ) 1, q (s + z) = q s + w_lim s * q z)
    (hcoc : ∀ᶠ u in atTop, ∀ s ∈ Icc (-B) B, ∀ z ∈ Icc (0 : ℝ) 1,
      H u (s + z) - H u s = H (u + s) z * w u s) :
    TendstoUniformlyOn H q atTop (Icc (-B) B) := by
  by_contra h_not; rw [Metric.tendstoUniformlyOn_iff] at h_not; push Not at h_not
  obtain ⟨ε, hε, h_bad⟩ := h_not
  have h_ex : ∀ n : ℕ, ∃ p : ℝ × ℝ, (n : ℝ) ≤ p.1 ∧ p.2 ∈ Icc (-B) B ∧
      ε ≤ |H p.1 p.2 - q p.2| := fun n ↦ by
    obtain ⟨u, hu, s, hs, hd⟩ := Filter.frequently_atTop.mp h_bad n
    exact ⟨(u, s), hu, hs, by simpa [Real.dist_eq, abs_sub_comm] using hd⟩
  choose p hp_ge hp_mem hp_dist using h_ex
  let u : ℕ → ℝ := fun n ↦ (p n).1; let s : ℕ → ℝ := fun n ↦ (p n).2
  have hu_top : Tendsto u atTop atTop := tendsto_atTop_mono hp_ge tendsto_natCast_atTop_atTop
  have hus_top : Tendsto (fun n ↦ u n + s n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by dsimp only [u, s]; linarith [(hp_mem n).1])
      (hu_top.atTop_add (tendsto_const_nhds (x := -B)))
  have hδ : (0 : ENNReal) < ENNReal.ofReal (1 / 3) := ENNReal.ofReal_pos.mpr (by norm_num)
  obtain ⟨t₁, _, _, ht₁_le, ht₁_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (fun n ↦ (hHm (u n)).stronglyMeasurable) hqm (s := Icc (-B) (B + 1)) measurableSet_Icc
    measure_Icc_lt_top.ne (Eventually.of_forall fun y _ ↦ (hlim y).comp hu_top) hδ
  obtain ⟨t₂, _, _, ht₂_le, ht₂_unif⟩ := tendstoUniformlyOn_of_ae_tendsto (μ := volume)
    (fun n ↦ (hHm (u n + s n)).stronglyMeasurable) hqm (s := Icc (0 : ℝ) 1) measurableSet_Icc
    measure_Icc_lt_top.ne (Eventually.of_forall fun z _ ↦ (hlim z).comp hus_top) hδ
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp hw_unif 1 one_pos).and
      ((Metric.tendstoUniformlyOn_iff.mp hw_unif (ε / (4 * (M_q + 1))) (by positivity)).and
        hcoc))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendstoUniformlyOn_iff.mp ht₁_unif (ε / 4) (by linarith)).and
      ((Metric.tendstoUniformlyOn_iff.mp ht₂_unif (ε / (4 * (M_e + 1))) (by positivity)).and
        (hu_top.eventually_ge_atTop U₀)))
  obtain ⟨z, hzF, hyE⟩ := exists_shift_mem_sdiff ht₁_le ht₂_le (hp_mem N)
  obtain ⟨hN₁, hN₂, huN⟩ := hN N le_rfl; obtain ⟨hw1, hw_err, hUc⟩ := hU₀ (u N) huN
  have h1 : |H (u N) (s N + z) - q (s N + z)| < ε / 4 := by
    simpa [Real.dist_eq, abs_sub_comm] using hN₁ (s N + z) hyE
  have h2 : |H (u N + s N) z - q z| < ε / (4 * (M_e + 1)) := by
    simpa [Real.dist_eq, abs_sub_comm] using hN₂ z hzF
  have hw_e : |w (u N) (s N) - w_lim (s N)| < ε / (4 * (M_q + 1)) := by
    simpa [Real.dist_eq, abs_sub_comm] using hw_err (s N) (hp_mem N)
  have hw_abs : |w (u N) (s N)| ≤ M_e + 1 := by
    have h := hw1 (s N) (hp_mem N); rw [Real.dist_eq, abs_sub_comm] at h
    linarith [abs_sub_abs_le_abs_sub (w (u N) (s N)) (w_lim (s N)), hw_bdd (s N) (hp_mem N)]
  have h_ident : H (u N) (s N) - q (s N) = (H (u N) (s N + z) - q (s N + z)) -
      (H (u N + s N) z - q z) * w (u N) (s N) - q z * (w (u N) (s N) - w_lim (s N)) := by
    rw [hq_coc (s N) (hp_mem N) z hzF.1]; linear_combination -(hUc (s N) (hp_mem N) z hzF.1)
  have ht2 : |H (u N + s N) z - q z| * |w (u N) (s N)| ≤ ε / 4 :=
    (mul_le_mul h2.le hw_abs (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [(show M_e + 1 ≠ 0 by positivity)])
  have ht3 : |q z| * |w (u N) (s N) - w_lim (s N)| ≤ ε / 4 :=
    (mul_le_mul ((hq_bdd z hzF.1).trans (le_add_of_nonneg_right zero_le_one)) hw_e.le
      (abs_nonneg _) (by positivity)).trans_eq
      (by field_simp [(show M_q + 1 ≠ 0 by positivity)])
  have h_tri : |H (u N) (s N) - q (s N)| ≤ |H (u N) (s N + z) - q (s N + z)| +
      |H (u N + s N) z - q z| * |w (u N) (s N)| + |q z| * |w (u N) (s N) - w_lim (s N)| :=
    h_ident ▸ (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (by rw [abs_mul]))
      (by rw [abs_mul]))
  linarith [hp_dist N]

private lemma tendstoUniformlyOn_sub_of_measurable {g : ℝ → ℝ} (hg : Measurable g)
    (hlim : ∀ s : ℝ, Tendsto (fun u ↦ g (u + s) - g u) atTop (𝓝 0)) (B : ℝ) :
    TendstoUniformlyOn (fun u s ↦ g (u + s) - g u) (fun _ ↦ 0) atTop (Icc (-B) B) := by
  have hw : TendstoUniformlyOn (fun _ _ : ℝ ↦ (1 : ℝ)) (fun _ ↦ 1) atTop (Icc (-B) B) :=
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa
  exact tendstoUniformlyOn_cocycle le_rfl zero_le_one
    (fun v ↦ (hg.comp (measurable_const.add measurable_id)).sub measurable_const)
    stronglyMeasurable_const hlim (fun _ _ ↦ by simp) hw (fun _ _ ↦ by norm_num)
    (fun _ _ _ _ ↦ by ring) (Eventually.of_forall fun _ _ _ _ _ ↦ by rw [add_assoc]; ring)

theorem eventually_pos_or_neg_of_satisfiesSecondOrderCond {U : ℝ → ℝ} {α : ℝ}
    {A : ℝ → ℝ} {ρ : ℝ} (h : SatisfiesSecondOrderCond U α A ρ) :
    (∀ᶠ t in atTop, 0 < A t) ∨ (∀ᶠ t in atTop, A t < 0) := by
  have hBA := socRatioAux_isEquivalent h
  have hB_srv := (satisfiesSecondOrderCond_def U α A ρ ▸ h).2.2.2.2.1.of_isEquivalent hBA
  have hB_meas := socRatioAux_measurable (satisfiesSecondOrderCond_def U α A ρ ▸ h).2.2.2.1 α ρ
  let B := socRatioAux U α ρ
  let σ : ℝ → ℝ := fun u ↦ if 0 < B (Real.exp u) then 1 else 0
  have hσ_meas : Measurable σ :=
    Measurable.ite (measurableSet_lt measurable_const (hB_meas.comp Real.measurable_exp))
      measurable_const measurable_const
  have hσ_lim : ∀ s : ℝ, Tendsto (fun u ↦ σ (u + s) - σ u) atTop (𝓝 0) := fun s ↦ by
    have hratio := (hB_srv.tendsto_div (Real.exp_pos s)).comp Real.tendsto_exp_atTop
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hratio.eventually (lt_mem_nhds (Real.rpow_pos_of_pos (Real.exp_pos s) ρ))]
      with u hpos
    simp only [Function.comp_apply, ← Real.exp_add] at hpos
    have hiff : 0 < B (Real.exp (u + s)) ↔ 0 < B (Real.exp u) := by
      rcases lt_trichotomy (B (Real.exp u)) 0 with hlt | heq | hgt
      · exact ⟨fun h1 ↦ (not_lt.mpr (div_neg_of_pos_of_neg h1 hlt).le hpos).elim,
          fun h1 ↦ (lt_asymm hlt h1).elim⟩
      · dsimp only [B] at heq; rw [heq, div_zero] at hpos; exact (lt_irrefl 0 hpos).elim
      · exact ⟨fun _ ↦ hgt, fun _ ↦ (div_pos_iff_of_pos_right hgt).mp hpos⟩
    simp only [σ, hiff, sub_self]
  obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_sub_of_measurable hσ_meas hσ_lim 1) (1 / 2) (by norm_num))
  have hstep : ∀ u ≥ U₀, ∀ s ∈ Icc (0 : ℝ) 1, σ (u + s) = σ u := fun u hu s hs ↦ by
    have hd := hU₀ u hu s ⟨by linarith [hs.1], hs.2⟩
    rw [Real.dist_eq, zero_sub, abs_neg] at hd; dsimp only [σ] at hd ⊢
    split_ifs at hd ⊢ with h1 h2 h2 <;> simp_all <;> norm_num at hd
  have hconst : ∀ v ≥ U₀, σ v = σ U₀ := fun v hv ↦ by
    have hnat : ∀ k : ℕ, σ (U₀ + k) = σ U₀ := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc,
          hstep (U₀ + k) (by linarith [Nat.cast_nonneg (α := ℝ) k]) 1 ⟨zero_le_one, le_rfl⟩, ih]
    let k : ℕ := ⌊v - U₀⌋₊
    rw [show v = U₀ + k + ((v - U₀) - k) by ring,
      hstep (U₀ + k) (by linarith [Nat.cast_nonneg (α := ℝ) k]) _
        ⟨sub_nonneg.mpr (Nat.floor_le (sub_nonneg.mpr hv)),
          by linarith [Nat.lt_floor_add_one (v - U₀)]⟩, hnat k]
  have hB_sign : ∀ t ≥ Real.exp U₀, 0 < B t ↔ 0 < B (Real.exp U₀) := fun t ht ↦ by
    have heq := hconst (Real.log t)
      ((Real.log_exp U₀).symm.trans_le (Real.log_le_log (Real.exp_pos U₀) ht))
    dsimp only [σ] at heq; rw [Real.exp_log ((Real.exp_pos U₀).trans_le ht)] at heq
    split_ifs at heq with h1 h2 h2 <;> [exact iff_of_true h1 h2; norm_num at heq;
      norm_num at heq; exact iff_of_false h1 h2]
  have hB_ev : (∀ᶠ t in atTop, 0 < B t) ∨ (∀ᶠ t in atTop, B t < 0) := by
    by_cases hU₀_pos : 0 < B (Real.exp U₀)
    · exact Or.inl ((eventually_ge_atTop (Real.exp U₀)).mono fun t ht ↦ (hB_sign t ht).mpr hU₀_pos)
    · exact Or.inr (((eventually_ge_atTop (Real.exp U₀)).and hB_srv.eventually_ne_zero).mono
        fun t ⟨ht, hne⟩ ↦ lt_of_le_of_ne (not_lt.mp fun hp ↦ hU₀_pos ((hB_sign t ht).mp hp)) hne)
  exact sign_of_tendsto_div_one
    ((Asymptotics.isEquivalent_iff_tendsto_one hB_srv.eventually_ne_zero).mp hBA.symm) hB_ev

theorem tendsto_sSup_div_of_isRegularlyVarying {g : ℝ → ℝ} {ρ : ℝ}
    (hg : Asymptotics.IsRegularlyVarying g ρ) (hmeas : Measurable g) (hρ : ρ < 0) :
    (∀ᶠ t in atTop, BddAbove (g '' Set.Ici t)) ∧
      Tendsto (fun t ↦ sSup (g '' Set.Ici t) / g t) atTop (𝓝 1) := by
  obtain ⟨C, hC, T_P, hTP, hpos_P, hpot⟩ := hg.hasPotterBound hmeas (-ρ / 2) (by linarith)
  have hpot_ge : ∀ t ≥ T_P, ∀ y ≥ t, g y / g t ≤ C * (y / t) ^ (ρ / 2) := fun t ht y hy ↦ by
    have hp := hpot t ht y (ht.trans hy)
    have hyt : 1 ≤ y / t := (one_le_div (hTP.trans_le ht)).mpr hy
    rwa [Asymptotics.max_rpow_eq_of_one_le hyt (by linarith), mul_assoc,
      ← Real.rpow_add (zero_lt_one.trans_le hyt), show ρ + -ρ / 2 = ρ / 2 by ring] at hp
  have hbdd_at : ∀ t ≥ T_P, BddAbove (g '' Set.Ici t) := fun t ht ↦ ⟨C * g t, by
    rintro _ ⟨y, hy, rfl⟩
    exact (div_le_iff₀ (hpos_P t ht)).mp ((hpot_ge t ht y hy).trans (mul_le_of_le_one_right hC.le
      (Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div (hTP.trans_le ht)).mpr hy)
        (by linarith))))⟩
  refine ⟨(eventually_ge_atTop T_P).mono hbdd_at, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  let M : ℝ := max 2 (C ^ (-(2 / ρ)))
  have hM_gt1 : 1 < M := by linarith [le_max_left (2 : ℝ) (C ^ (-(2 / ρ)))]
  have hCM : C * M ^ (ρ / 2) ≤ 1 := by
    have hpow : M ^ (ρ / 2) ≤ (C ^ (-(2 / ρ))) ^ (ρ / 2) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hC _) (le_max_right _ _) (by linarith)
    rw [← Real.rpow_mul hC.le, show -(2 / ρ) * (ρ / 2) = -1 by field_simp [hρ.ne],
      Real.rpow_neg_one] at hpow
    exact (mul_le_mul_of_nonneg_left hpow hC.le).trans_eq (mul_inv_cancel₀ hC.ne')
  obtain ⟨T_U, hTU⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hg.tendstoUniformlyOn_div hmeas (a := 1) (b := M) zero_lt_one) (ε / 2) (half_pos hε))
  refine ⟨max T_P T_U, fun t ht ↦ ?_⟩
  have htP : T_P ≤ t := (le_max_left _ _).trans ht
  have ht_pos : 0 < t := hTP.trans_le htP; have hgt_pos : 0 < g t := hpos_P t htP
  have h_ge_one : 1 ≤ sSup (g '' Set.Ici t) / g t :=
    (one_le_div hgt_pos).mpr (le_csSup (hbdd_at t htP) ⟨t, le_rfl, rfl⟩)
  have h_sup_le : sSup (g '' Set.Ici t) ≤ (1 + ε / 2) * g t := by
    refine csSup_le ⟨g t, ⟨t, le_rfl, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    by_cases hyM : y ≤ M * t
    · have hc1 : 1 ≤ y / t := (one_le_div ht_pos).mpr hy
      have hcρ : (y / t) ^ ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hc1 hρ.le
      have hd := hTU t ((le_max_right _ _).trans ht) (y / t) ⟨hc1, (div_le_iff₀ ht_pos).mpr hyM⟩
      rw [Real.dist_eq, abs_sub_lt_iff, div_mul_cancel₀ y ht_pos.ne'] at hd
      exact (div_le_iff₀ hgt_pos).mp (by linarith [hd.2])
    · push Not at hyM
      have hleM := Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hM_gt1)
        ((le_div_iff₀ ht_pos).mpr hyM.le) (by linarith : ρ / 2 ≤ 0)
      exact (div_le_iff₀ hgt_pos).mp
        ((hpot_ge t htP y hy).trans ((mul_le_mul_of_nonneg_left hleM hC.le).trans (by linarith)))
  have h_le_eps : sSup (g '' Set.Ici t) / g t ≤ 1 + ε / 2 := (div_le_iff₀ hgt_pos).mpr h_sup_le
  rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith

theorem abs_isEquivalent_tendsto_sup {f₀ A : ℝ → ℝ} {ρ : ℝ} (hf₀_meas : Measurable f₀)
    (hf₀_eq : f₀ ~[atTop] A) (hf₀_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |f₀ t|) ρ)
    (hρ : ρ < 0) :
    Tendsto (fun t ↦ sSup ((fun t' ↦ |f₀ t'|) '' Set.Ici t) / |A t|) atTop (𝓝 1) := by
  have h_sup := (tendsto_sSup_div_of_isRegularlyVarying hf₀_rv
    (continuous_abs.measurable.comp hf₀_meas) hρ).2
  have h_abs_eq := isEquivalent_abs hf₀_eq
  have h_ratio := (Asymptotics.isEquivalent_iff_tendsto_one
    (isEquivalent_ne_zero_left h_abs_eq.symm hf₀_rv.eventually_ne_zero)).mp h_abs_eq
  simpa only [mul_one] using (h_sup.mul h_ratio).congr'
    (hf₀_rv.eventually_ne_zero.mono fun t hne ↦ by simp only [Pi.div_apply]; field_simp [hne])

private lemma one_le_max_rpow_abs {x c : ℝ} (hx : 0 < x) (hc : 0 ≤ c) :
    1 ≤ max (x ^ c) (x ^ (-c)) := by
  rcases le_total 1 x with h1 | h1
  · exact (Real.one_le_rpow h1 hc).trans (le_max_left _ _)
  · rw [Real.rpow_neg hx.le]
    exact ((one_le_inv₀ (Real.rpow_pos_of_pos hx c)).mpr
      (Real.rpow_le_one hx.le h1 hc)).trans (le_max_right _ _)

private lemma abs_exp_sub_one_le_abs_mul_exp (y : ℝ) :
    |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
  rcases le_total 0 y with hy | hy
  · have h1 : (-y + 1) * Real.exp y ≤ Real.exp (-y) * Real.exp y :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h1
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp hy)), abs_of_nonneg hy]; linarith
  · have h2 : -y ≤ -y * Real.exp (-y) :=
      le_mul_of_one_le_right (neg_nonneg.mpr hy) (Real.one_le_exp (neg_nonneg.mpr hy))
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr hy)), neg_sub, abs_of_nonpos hy]
    linarith [Real.add_one_le_exp y]

/-- Slowly varying part `t ↦ t ^ (-(1 / α)) * tailRestrict U t` of the tail quantile function `U`,
used to construct the smooth second-order auxiliary function. -/
def socSlowlyVaryingPart (U : ℝ → ℝ) (α t : ℝ) : ℝ :=
  t ^ (-(1 / α)) * tailRestrict U t

lemma socSlowlyVaryingPart_def (U : ℝ → ℝ) (α t : ℝ) :
    socSlowlyVaryingPart U α t = t ^ (-(1 / α)) * tailRestrict U t := (rfl)

lemma socSlowlyVaryingPart_measurable {U : ℝ → ℝ}
    (hU : MonotoneOn U (Set.Ioi (1 : ℝ))) (α : ℝ) :
    Measurable (socSlowlyVaryingPart U α) :=
  (measurable_id.pow_const (-(1 / α))).mul (measurable_tailRestrict hU)

lemma socSlowlyVaryingPart_pos {U : ℝ → ℝ} (hU : ∀ t > (1 : ℝ), 0 < U t)
    {α t : ℝ} (ht : 1 < t) : 0 < socSlowlyVaryingPart U α t := by
  dsimp only [socSlowlyVaryingPart]
  rw [tailRestrict_def, ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim]
  exact mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans ht) _) (hU t ht)

lemma socSlowlyVaryingPart_eq_zero_of_le {U : ℝ → ℝ} {α t : ℝ} (ht : t ≤ 1) :
    socSlowlyVaryingPart U α t = 0 := by
  dsimp only [socSlowlyVaryingPart]
  rw [tailRestrict_def, ite_eq_right_iff.mpr fun h1 ↦ (not_le.mpr h1 ht).elim, mul_zero]

lemma socSlowlyVaryingPart_eq_div_sub {U : ℝ → ℝ}
    {α t x : ℝ} (ht : 1 < t) (hx : 0 < x) (htx : 1 < t * x) :
    U (t * x) / U t - x ^ (1 / α) =
      x ^ (1 / α) * (socSlowlyVaryingPart U α (t * x) / socSlowlyVaryingPart U α t - 1) := by
  have ht0 : 0 < t := zero_lt_one.trans ht
  have hxp : x ^ (1 / α) * x ^ (-(1 / α)) = 1 := by
    rw [← Real.rpow_add hx, add_neg_cancel, Real.rpow_zero]
  have htp : t ^ (-(1 / α)) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
  dsimp only [socSlowlyVaryingPart]
  rw [tailRestrict_def, ite_eq_left_iff.mpr fun hn ↦ (hn htx).elim,
    tailRestrict_def, ite_eq_left_iff.mpr fun hn ↦ (hn ht).elim, Real.mul_rpow ht0.le hx.le,
    show t ^ (-(1 / α)) * x ^ (-(1 / α)) * U (t * x) =
      t ^ (-(1 / α)) * (x ^ (-(1 / α)) * U (t * x)) by ring,
    mul_div_mul_left _ _ htp, mul_sub, mul_one, mul_div_assoc', ← mul_assoc, hxp, one_mul]

private lemma socSlowlyVaryingPart_tendsto_div_sub {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t ↦ (socSlowlyVaryingPart U α (t * x) / socSlowlyVaryingPart U α t - 1) / A t)
      atTop (𝓝 (secondOrderKernel ρ x)) := by
  have hlim := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).2.2.2.2.2.2 x hx
  have hxp : x ^ (-(1 / α)) * x ^ (1 / α) = 1 := by
    rw [← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero]
  simpa only [← mul_assoc, hxp, one_mul] using (hlim.const_mul (x ^ (-(1 / α)))).congr'
    ((eventually_gt_atTop (1 : ℝ)).and (eventually_gt_atTop (1 / x)) |>.mono fun t ⟨ht, htx⟩ ↦ by
      rw [socSlowlyVaryingPart_eq_div_sub ht hx ((div_lt_iff₀' hx).mp htx |>.trans_eq
        (mul_comm x t)), mul_div_assoc', ← mul_assoc, hxp, one_mul])

lemma socSlowlyVaryingPart_tendsto_div_sub_aux {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ}
    {ρ x : ℝ} (hsoc : SatisfiesSecondOrderCond U α A ρ) (hx : 0 < x) :
    Tendsto (fun t ↦ (socSlowlyVaryingPart U α (t * x) / socSlowlyVaryingPart U α t - 1) /
      socRatioAux U α ρ t) atTop (𝓝 (secondOrderKernel ρ x)) := by
  have hA_srv := (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).2.2.2.2.1
  have hBA := socRatioAux_isEquivalent hsoc
  have hB_srv : IsSignedRegularlyVarying (socRatioAux U α ρ) ρ := hA_srv.of_isEquivalent hBA
  have hAB := (Asymptotics.isEquivalent_iff_tendsto_one hB_srv.eventually_ne_zero).mp hBA.symm
  simpa only [mul_one] using ((socSlowlyVaryingPart_tendsto_div_sub hsoc hx).mul hAB).congr'
    (hA_srv.eventually_ne_zero.and hB_srv.eventually_ne_zero |>.mono fun t ⟨hAt, hBt⟩ ↦ by
      rw [Pi.div_apply]; field_simp [hAt, hBt])

lemma socSlowlyVaryingPart_isSlowlyVarying {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) :
    Asymptotics.IsSlowlyVarying (socSlowlyVaryingPart U α) := by
  obtain ⟨_, _, hU_pos, _, hA_srv, hA_zero, _⟩ := satisfiesSecondOrderCond_def U α A ρ ▸ hsoc
  rw [Asymptotics.isSlowlyVarying_iff]
  refine ⟨(eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦ socSlowlyVaryingPart_pos hU_pos ht,
    fun c hc ↦ ?_⟩
  have hsub : Tendsto (fun t ↦ socSlowlyVaryingPart U α (c * t) / socSlowlyVaryingPart U α t - 1)
      atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (hA_zero.mul (socSlowlyVaryingPart_tendsto_div_sub hsoc hc)).congr'
        (hA_srv.eventually_ne_zero.mono fun t hAne ↦ by rw [mul_comm c t, mul_div_cancel₀ _ hAne])
  simpa only [sub_add_cancel, zero_add] using hsub.add (tendsto_const_nhds (x := (1 : ℝ)))

private lemma qRho_add (ρ s z : ℝ) :
    qRho ρ (s + z) = qRho ρ s + Real.exp (ρ * s) * qRho ρ z := by
  by_cases hρ : ρ = 0
  · subst hρ; simp [qRho_def, secondOrderKernel_zero, Real.log_exp]
  · rw [qRho_of_ne_zero hρ, qRho_of_ne_zero hρ, qRho_of_ne_zero hρ, mul_add, Real.exp_add]
    field_simp [hρ]; ring

private lemma abs_qRho_le_exp_add {ρ z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    |qRho ρ z| ≤ Real.exp |ρ| + 1 := by
  by_cases hρ : ρ = 0
  · subst hρ; rw [qRho_def, secondOrderKernel_zero, Real.log_exp, abs_of_nonneg hz.1, abs_zero,
      Real.exp_zero]; linarith [hz.2]
  · rw [qRho_of_ne_zero hρ, abs_div]
    have h1 : |ρ * z| ≤ |ρ| := by
      rw [abs_mul, abs_of_nonneg hz.1]; exact mul_le_of_le_one_right (abs_nonneg ρ) hz.2
    have h_abs : |Real.exp (ρ * z) - 1| ≤ |ρ| * Real.exp |ρ| :=
      (abs_exp_sub_one_le_abs_mul_exp (ρ * z)).trans
        (mul_le_mul h1 (Real.exp_le_exp.mpr h1) (Real.exp_pos _).le (abs_nonneg ρ))
    exact ((div_le_div_of_nonneg_right h_abs (abs_nonneg ρ)).trans_eq
      (mul_div_cancel_left₀ _ (abs_pos.mpr hρ).ne')).trans (by linarith)

private lemma socRatioAux_eventually_pos_or_neg {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) :
    (∀ᶠ t in atTop, 0 < socRatioAux U α ρ t) ∨ (∀ᶠ t in atTop, socRatioAux U α ρ t < 0) :=
  sign_of_tendsto_div_one ((Asymptotics.isEquivalent_iff_tendsto_one
    (satisfiesSecondOrderCond_def U α A ρ ▸ hsoc).2.2.2.2.1.eventually_ne_zero).mp
    (socRatioAux_isEquivalent hsoc)) (eventually_pos_or_neg_of_satisfiesSecondOrderCond hsoc)

private lemma tendstoUniformlyOn_exp_div {g : ℝ → ℝ} {ρ : ℝ} (hmeas : Measurable g)
    (hrv : Asymptotics.IsRegularlyVarying (fun t ↦ |g t|) ρ)
    (hsign : (∀ᶠ t in atTop, 0 < g t) ∨ (∀ᶠ t in atTop, g t < 0)) (B : ℝ) :
    TendstoUniformlyOn (fun u s ↦ g (Real.exp (u + s)) / g (Real.exp u))
      (fun s ↦ Real.exp (ρ * s)) atTop (Icc (-B) B) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp (hrv.tendstoUniformlyOn_div
    (continuous_abs.measurable.comp hmeas) (a := Real.exp (-B)) (b := Real.exp B)
    (Real.exp_pos (-B)))
  obtain ⟨T_s, hTs⟩ := div_eq_abs_div_abs_of_sign hsign
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  obtain ⟨T_U, hTU⟩ := eventually_atTop.mp (hunif η hη)
  refine eventually_atTop.mpr ⟨max (Real.log (max T_s 1) + B) (Real.log (max T_U 1)),
    fun v hv r hr ↦ ?_⟩
  have hexp : ∀ {d w : ℝ}, Real.log (max d 1) ≤ w → d ≤ Real.exp w := fun hlog ↦
    (le_max_left _ 1).trans ((Real.exp_log (by positivity)).symm.trans_le
      (Real.exp_le_exp.mpr hlog))
  have hd := hTU (Real.exp v) (hexp ((le_max_right _ _).trans hv)) (Real.exp r)
    ⟨Real.exp_le_exp.mpr hr.1, Real.exp_le_exp.mpr hr.2⟩
  rw [hTs _ (hexp (by linarith [(le_max_left _ _).trans hv, hr.1, hr.2])) _
      (hexp (by linarith [(le_max_left _ _).trans hv, hr.1])),
    Real.exp_add, mul_comm (Real.exp v) (Real.exp r)]
  rwa [show (Real.exp r) ^ ρ = Real.exp (ρ * r) by rw [← Real.exp_mul, mul_comm r ρ]] at hd

private lemma tendstoUniformlyOn_soc_ratio_aux {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) (B : ℝ) :
    TendstoUniformlyOn
      (fun u s ↦ (socSlowlyVaryingPart U α (Real.exp (u + s)) /
        socSlowlyVaryingPart U α (Real.exp u) - 1) / socRatioAux U α ρ (Real.exp u))
      (fun s ↦ qRho ρ s) atTop (Icc (-B) B) := by
  by_cases hB : 0 ≤ B
  · obtain ⟨_, _, hU_pos, hU_mono, hA_srv, _, _⟩ := satisfiesSecondOrderCond_def U α A ρ ▸ hsoc
    let L := socSlowlyVaryingPart U α; let Baux := socRatioAux U α ρ
    have hL_sv := socSlowlyVaryingPart_isSlowlyVarying hsoc
    have hL_meas := socSlowlyVaryingPart_measurable hU_mono α
    have hB_srv : IsSignedRegularlyVarying Baux ρ :=
      hA_srv.of_isEquivalent (socRatioAux_isEquivalent hsoc)
    let Φ : ℝ → ℝ := fun u ↦ L (Real.exp u); let a : ℝ → ℝ := fun u ↦ Baux (Real.exp u)
    let H : ℝ → ℝ → ℝ := fun u s ↦ (Φ (u + s) / Φ u - 1) / a u
    let w : ℝ → ℝ → ℝ := fun u s ↦ (a (u + s) / a u) * (Φ (u + s) / Φ u)
    have hH_lim : ∀ s : ℝ, Tendsto (fun u ↦ H u s) atTop (𝓝 (qRho ρ s)) := fun s ↦ by
      rw [qRho_def]
      exact ((socSlowlyVaryingPart_tendsto_div_sub_aux hsoc (Real.exp_pos s)).comp
        Real.tendsto_exp_atTop).congr fun u ↦ by simp [H, Φ, a, L, Baux, Real.exp_add]
    have hq_sm : StronglyMeasurable (qRho ρ) := by
      by_cases hρ : ρ = 0
      · exact ((show qRho ρ = id from funext fun y ↦ by simp [hρ, qRho_def]) ▸
          continuous_id).stronglyMeasurable
      · exact ((show qRho ρ = fun y ↦ (Real.exp (ρ * y) - 1) / ρ from
          funext (qRho_of_ne_zero hρ)) ▸ (((Real.continuous_exp.comp
            (continuous_const.mul continuous_id)).sub continuous_const).div_const
              ρ)).stronglyMeasurable
    have hL_pos : ∀ᶠ t in atTop, 0 < L t :=
      (eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦ socSlowlyVaryingPart_pos hU_pos ht
    have h_a_unif : TendstoUniformlyOn (fun u s ↦ a (u + s) / a u) (fun s ↦ Real.exp (ρ * s))
        atTop (Icc (-B) B) :=
      tendstoUniformlyOn_exp_div (socRatioAux_measurable hU_mono α ρ)
        (abs_socRatioAux_isRegularlyVarying hsoc) (socRatioAux_eventually_pos_or_neg hsoc) B
    have h_Phi_unif : TendstoUniformlyOn (fun u s ↦ Φ (u + s) / Φ u) (fun _ ↦ 1)
        atTop (Icc (-B) B) := by
      have hL_abs_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |L t|) 0 :=
        hL_sv.isRegularlyVarying.of_isEquivalent (Asymptotics.IsEquivalent.refl.congr_left
          (hL_pos.mono fun _ ht ↦ (abs_of_pos ht).symm))
      simpa only [zero_mul, Real.exp_zero] using
        tendstoUniformlyOn_exp_div hL_meas hL_abs_rv (Or.inl hL_pos) B
    let M_e : ℝ := Real.exp (|ρ| * B)
    have he_bdd : ∀ s ∈ Icc (-B) B, |Real.exp (ρ * s)| ≤ M_e := fun s hs ↦ by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans
        ((abs_mul ρ s).symm ▸ mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg ρ)))
    have h_w_unif : TendstoUniformlyOn w (fun s ↦ Real.exp (ρ * s)) atTop (Icc (-B) B) := by
      rw [Metric.tendstoUniformlyOn_iff] at h_a_unif h_Phi_unif ⊢; intro η hη
      obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
        ((h_a_unif (min 1 (η / 2)) (lt_min one_pos (half_pos hη))).and
          (h_Phi_unif (η / (2 * (M_e + 1))) (by positivity)))
      refine eventually_atTop.mpr ⟨U₀, fun v hv r hr ↦ ?_⟩
      have ha_d := (hU₀ v hv).1 r hr; have hP_d := (hU₀ v hv).2 r hr
      rw [Real.dist_eq] at ha_d hP_d ⊢
      have ha_abs : |a (v + r) / a v| ≤ M_e + 1 := by
        have h1 := (abs_sub_abs_le_abs_sub (a (v + r) / a v) (Real.exp (ρ * r))).trans_lt
          (by rw [abs_sub_comm]; exact ha_d)
        linarith [he_bdd r hr, abs_of_pos (Real.exp_pos (ρ * r)), min_le_left (1 : ℝ) (η / 2)]
      have h_bd : |a (v + r) / a v| * |1 - Φ (v + r) / Φ v| ≤ η / 2 :=
        (mul_le_mul ha_abs hP_d.le (abs_nonneg _) (by positivity)).trans_eq
          (by field_simp [(show M_e + 1 ≠ 0 by positivity)])
      rw [show Real.exp (ρ * r) - w v r = (Real.exp (ρ * r) - a (v + r) / a v) +
        (a (v + r) / a v) * (1 - Φ (v + r) / Φ v) by dsimp only [w]; ring]
      exact (abs_add_le _ _).trans_lt (by
        rw [abs_mul]; linarith [ha_d.trans_le (min_le_right (1 : ℝ) (η / 2))])
    obtain ⟨T_nz, hT_nz⟩ := eventually_atTop.mp
      (hL_sv.eventually_ne_zero.and hB_srv.eventually_ne_zero)
    refine tendstoUniformlyOn_cocycle (by positivity) (Real.exp_pos _).le (fun v ↦
        ((((hL_meas.comp Real.measurable_exp).comp (measurable_const.add measurable_id)).div_const
          _).sub measurable_const).div_const _) hq_sm hH_lim (fun _ ↦ abs_qRho_le_exp_add)
      h_w_unif he_bdd (fun s _ z _ ↦ qRho_add ρ s z) ?_
    refine eventually_atTop.mpr ⟨Real.log (max T_nz 1) + B, fun u hu s hs z _ ↦ ?_⟩
    have hexp : ∀ {w' : ℝ}, Real.log (max T_nz 1) ≤ w' → T_nz ≤ Real.exp w' := fun hw' ↦
      (le_max_left T_nz 1).trans ((Real.exp_log (by positivity)).symm.trans_le
        (Real.exp_le_exp.mpr hw'))
    have hu_nz := hT_nz (Real.exp u) (hexp (by linarith))
    have hus_nz := hT_nz (Real.exp (u + s)) (hexp (by linarith [hs.1]))
    dsimp only [H, w, Φ, a, L, Baux] at *; rw [add_assoc]
    field_simp [hu_nz.1, hu_nz.2, hus_nz.1, hus_nz.2]; ring
  · rw [Icc_eq_empty (by linarith)]; exact tendstoUniformlyOn_empty

lemma tendstoUniformlyOn_soc_ratio_mul_aux {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) {a b : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn
      (fun t x ↦ (socSlowlyVaryingPart U α (t * x) / socSlowlyVaryingPart U α t - 1) /
        socRatioAux U α ρ t)
      (fun x ↦ secondOrderKernel ρ x) atTop (Icc a b) := by
  by_cases hab : a ≤ b
  · let B : ℝ := max |Real.log a| |Real.log b|
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    obtain ⟨U₀, hU₀⟩ := eventually_atTop.mp
      (Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_soc_ratio_aux hsoc B) ε hε)
    refine eventually_atTop.mpr ⟨max 1 (Real.exp U₀), fun t ht x hx ↦ ?_⟩
    have ht_pos : 0 < t := zero_lt_one.trans_le ((le_max_left _ _).trans ht)
    have hx_pos : 0 < x := ha.trans_le hx.1
    have hlog_t : U₀ ≤ Real.log t := (Real.log_exp U₀).symm.trans_le
      (Real.log_le_log (Real.exp_pos U₀) ((le_max_right _ _).trans ht))
    have hlog_x : Real.log x ∈ Icc (-B) B :=
      ⟨by linarith [Real.log_le_log ha hx.1, neg_abs_le (Real.log a),
            le_max_left |Real.log a| |Real.log b|],
       by linarith [Real.log_le_log hx_pos hx.2, le_abs_self (Real.log b),
            le_max_right |Real.log a| |Real.log b|]⟩
    simpa [Real.exp_add, Real.exp_log ht_pos, Real.exp_log hx_pos, qRho_def] using
      hU₀ (Real.log t) hlog_t (Real.log x) hlog_x
  · rw [Icc_eq_empty hab]; exact tendstoUniformlyOn_empty

lemma rv_ratio_sub_rpow_bound {g : ℝ → ℝ} {ρ : ℝ} (hρ : ρ ≤ 0)
    (hg_meas : Measurable g) (hg_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |g t|) ρ)
    (hg_sign : (∀ᶠ t in atTop, 0 < g t) ∨ (∀ᶠ t in atTop, g t < 0)) :
    ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, ∀ x > (0 : ℝ), t * x ≥ t₀ →
      |g (t * x) / g t - x ^ ρ| ≤ ε * x ^ ρ * max (x ^ δ) (x ^ (-δ)) := by
  intro ε hε δ hδ
  have hm : Measurable (fun t ↦ |g t|) := continuous_abs.measurable.comp hg_meas
  obtain ⟨A_P, hAP, T_P, hTP, _, hpot⟩ := hg_rv.hasPotterBound hm (δ / 2) (half_pos hδ)
  let M : ℝ := max 2 ((2 * (A_P + 1) / ε) ^ (2 / δ))
  have hM1 : 1 < M := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hM0 : 0 < M := zero_lt_one.trans hM1
  have hAM : (A_P + 1) * M ^ (-δ / 2) ≤ ε / 2 := by
    have hb : 0 < 2 * (A_P + 1) / ε := by positivity
    have hpow : M ^ (-δ / 2) ≤ ((2 * (A_P + 1) / ε) ^ (2 / δ)) ^ (-δ / 2) :=
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hb _) (le_max_right _ _) (by linarith)
    rw [← Real.rpow_mul hb.le, show (2 / δ) * (-δ / 2) = -1 by field_simp [hδ.ne'],
      Real.rpow_neg_one, inv_div] at hpow
    exact (mul_le_mul_of_nonneg_left hpow (by linarith)).trans_eq
      (by field_simp [(show A_P + 1 ≠ 0 by linarith)])
  obtain ⟨T_U, hTU⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (hg_rv.tendstoUniformlyOn_div hm (a := M⁻¹) (b := M) (inv_pos.mpr hM0))
    (ε * M ^ ρ) (mul_pos hε (Real.rpow_pos_of_pos hM0 ρ)))
  obtain ⟨T_s, hTs⟩ := div_eq_abs_div_abs_of_sign hg_sign
  refine ⟨max (max 2 T_P) (max T_s T_U), one_lt_two.trans_le ((le_max_left _ _).trans
    (le_max_left _ _)), fun t ht x hx htx ↦ ?_⟩
  have htP : T_P ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have htxP : T_P ≤ t * x := (le_max_right _ _).trans ((le_max_left _ _).trans htx)
  have hsign := hTs t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))
    (t * x) ((le_max_left _ _).trans ((le_max_right _ _).trans htx))
  have hxp : 0 < x ^ ρ := Real.rpow_pos_of_pos hx ρ
  by_cases h_out : M ≤ x ∨ x ≤ M⁻¹
  · have hsub_le : |g (t * x) / g t - x ^ ρ| ≤ |g (t * x)| / |g t| + x ^ ρ := by
      rw [hsign]; exact (abs_sub _ _).trans (by rw [abs_of_nonneg (by positivity), abs_of_pos hxp])
    have hpot' := hpot t htP (t * x) htxP
    dsimp only at hpot'; rw [mul_div_cancel_left₀ x (hTP.trans_le htP).ne'] at hpot'
    have h_max_le :
        max (x ^ (δ / 2)) (x ^ (-(δ / 2))) ≤ M ^ (-δ / 2) * max (x ^ δ) (x ^ (-δ)) := by
      rcases h_out with hxM | hxMinv
      · rw [Asymptotics.max_rpow_eq_of_one_le (hM1.le.trans hxM) (half_pos hδ),
          show δ / 2 = -δ / 2 + δ by ring, Real.rpow_add hx]
        exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hM0 hxM (by linarith))
          (le_max_left _ _) (Real.rpow_nonneg hx.le _) (by positivity)
      · rw [Asymptotics.max_rpow_eq_of_le_one hx (hxMinv.trans (inv_le_one_of_one_le₀ hM1.le))
          (half_pos hδ), show -(δ / 2) = δ / 2 + -δ by ring, Real.rpow_add hx]
        refine mul_le_mul ((Real.rpow_le_rpow hx.le hxMinv (by linarith)).trans_eq ?_)
          (le_max_right _ _) (Real.rpow_nonneg hx.le _) (by positivity)
        rw [Real.inv_rpow hM0.le, ← Real.rpow_neg hM0.le]; congr 1; ring
    calc |g (t * x) / g t - x ^ ρ| ≤ |g (t * x)| / |g t| + x ^ ρ := hsub_le
      _ ≤ (A_P + 1) * x ^ ρ * max (x ^ (δ / 2)) (x ^ (-(δ / 2))) := by
          rw [add_mul, one_mul, add_mul]
          exact add_le_add hpot' (le_mul_of_one_le_right hxp.le
            (one_le_max_rpow_abs hx (half_pos hδ).le))
      _ ≤ (A_P + 1) * x ^ ρ * (M ^ (-δ / 2) * max (x ^ δ) (x ^ (-δ))) := by gcongr
      _ = ((A_P + 1) * M ^ (-δ / 2)) * x ^ ρ * max (x ^ δ) (x ^ (-δ)) := by ring
      _ ≤ ε * x ^ ρ * max (x ^ δ) (x ^ (-δ)) := by gcongr; linarith
  · push Not at h_out
    have hd := hTU t ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) x
      ⟨h_out.2.le, h_out.1.le⟩
    rw [Real.dist_eq, abs_sub_comm, mul_comm x t, ← hsign] at hd
    calc |g (t * x) / g t - x ^ ρ| ≤ ε * M ^ ρ := hd.le
      _ ≤ ε * x ^ ρ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hx h_out.1.le hρ)
          hε.le
      _ ≤ ε * x ^ ρ * max (x ^ δ) (x ^ (-δ)) :=
          le_mul_of_one_le_right (by positivity) (one_le_max_rpow_abs hx hδ.le)

private lemma abs_log_one_add_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |Real.log (1 + u)| ≤ 2 * |u| := by
  have hu' := abs_le.mp hu; have hpos : 0 < 1 + u := by linarith
  refine abs_le.mpr ⟨?_,
    (Real.log_le_sub_one_of_pos hpos).trans (by linarith [le_abs_self u, abs_nonneg u])⟩
  have h_lo : -Real.log (1 + u) ≤ 2 * |u| := by
    rw [← Real.log_inv]
    refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)).trans ?_
    rw [show (1 + u)⁻¹ - 1 = -u / (1 + u) by field_simp [hpos.ne']; ring]
    calc -u / (1 + u) ≤ |-u / (1 + u)| := le_abs_self _
      _ = |u| / (1 + u) := by rw [abs_div, abs_neg, abs_of_pos hpos]
      _ ≤ |u| / (1 / 2) := div_le_div_of_nonneg_left (abs_nonneg u) (by norm_num) (by linarith)
      _ = 2 * |u| := by ring
  linarith

private lemma isSignedRegularlyVarying_mul_slowlyVarying {L A₀ : ℝ → ℝ} {ρ : ℝ}
    (hL : Asymptotics.IsSlowlyVarying L) (hA : IsSignedRegularlyVarying A₀ ρ) :
    IsSignedRegularlyVarying (fun t ↦ L t * A₀ t) ρ := by
  rw [isSignedRegularlyVarying_def]
  refine ⟨hL.eventually_ne_zero.and hA.eventually_ne_zero |>.mono fun _ ⟨h1, h2⟩ ↦
    mul_ne_zero h1 h2, fun x hx ↦ ?_⟩
  simpa only [one_mul] using ((hL.tendsto_div hx).mul (hA.tendsto_div hx)).congr'
    (Eventually.of_forall fun t ↦ by rw [mul_comm x t]; ring)

lemma socAux_properties_of_tendsto_div {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    {A₀ : ℝ → ℝ} (hsoc : SatisfiesSecondOrderCond U α A ρ)
    (hA₀B_lim : Tendsto (fun t ↦ A₀ t / socRatioAux U α ρ t) atTop (𝓝 1)) :
    A₀ ~[atTop] A ∧ IsSignedRegularlyVarying A₀ ρ ∧ Tendsto A₀ atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A₀ t) ∨ (∀ᶠ t in atTop, A₀ t < 0)) ∧
      Asymptotics.IsRegularlyVarying (fun t ↦ |A₀ t|) ρ := by
  obtain ⟨_, _, _, _, hA_srv, hA_zero, _⟩ := satisfiesSecondOrderCond_def U α A ρ ▸ hsoc
  have hBA := socRatioAux_isEquivalent hsoc
  have hB_srv : IsSignedRegularlyVarying (socRatioAux U α ρ) ρ := hA_srv.of_isEquivalent hBA
  have hA₀B : A₀ ~[atTop] socRatioAux U α ρ :=
    (Asymptotics.isEquivalent_iff_tendsto_one hB_srv.eventually_ne_zero).mpr hA₀B_lim
  have hA₀A : A₀ ~[atTop] A := hA₀B.trans hBA
  have hA₀_srv : IsSignedRegularlyVarying A₀ ρ := hB_srv.of_isEquivalent hA₀B
  have hA₀_zero : Tendsto A₀ atTop (𝓝 0) := by
    have hlim := ((Asymptotics.isEquivalent_iff_tendsto_one
      hA_srv.eventually_ne_zero).mp hA₀A).mul hA_zero
    simpa only [one_mul, mul_zero] using hlim.congr'
      (hA_srv.eventually_ne_zero.mono fun t ht ↦ by simp [div_mul_cancel₀ _ ht])
  exact ⟨hA₀A, hA₀_srv, hA₀_zero,
    sign_of_tendsto_div_one hA₀B_lim (socRatioAux_eventually_pos_or_neg hsoc),
    hA₀_srv.abs_isRegularlyVarying⟩

lemma signedRV_sign_of_mul_slowlyVarying {L A₀ D : ℝ → ℝ} {ρ : ℝ}
    (hL_pos : ∀ᶠ t in atTop, 0 < L t) (hL_sv : Asymptotics.IsSlowlyVarying L)
    (hA₀_srv : IsSignedRegularlyVarying A₀ ρ)
    (hA₀_sign : (∀ᶠ t in atTop, 0 < A₀ t) ∨ (∀ᶠ t in atTop, A₀ t < 0))
    (heq : ∀ᶠ t in atTop, D t = L t * A₀ t) :
    IsSignedRegularlyVarying D ρ ∧ ((∀ᶠ t in atTop, 0 < D t) ∨ (∀ᶠ t in atTop, D t < 0)) := by
  refine ⟨(isSignedRegularlyVarying_mul_slowlyVarying hL_sv hA₀_srv).of_isEquivalent
    (Asymptotics.IsEquivalent.refl.congr_left (heq.mono fun _ h ↦ h.symm)), ?_⟩
  rcases hA₀_sign with hp | hn
  · exact Or.inl (heq.and (hL_pos.and hp) |>.mono fun _ ⟨h1, h2, h3⟩ ↦ h1 ▸ mul_pos h2 h3)
  · exact Or.inr (heq.and (hL_pos.and hn) |>.mono fun _ ⟨h1, h2, h3⟩ ↦
      h1 ▸ mul_neg_of_pos_of_neg h2 h3)

lemma two_pow_rpow_swap (j : ℕ) (x : ℝ) : ((2 : ℝ) ^ j) ^ x = ((2 : ℝ) ^ x) ^ j := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm (j : ℝ) x,
    Real.rpow_mul two_pos.le, Real.rpow_natCast]

private lemma dyad_floor_bounds {y : ℝ} (hy : 1 ≤ y) :
    let m : ℕ := ⌊Real.log y / Real.log 2⌋₊
    (2 : ℝ) ^ m ≤ y ∧ y < 2 * (2 : ℝ) ^ m := by
  intro m; have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_nn : 0 ≤ Real.log y / Real.log 2 := div_nonneg (Real.log_nonneg hy) hl2.le
  refine ⟨(Real.log_le_log_iff (pow_pos two_pos m) (zero_lt_one.trans_le hy)).mp ?_,
    (Real.log_lt_log_iff (zero_lt_one.trans_le hy) (by positivity)).mp ?_⟩
  · rw [Real.log_pow]; exact (le_div_iff₀ hl2).mp (Nat.floor_le hm_nn)
  · rw [Real.log_mul two_pos.ne' (pow_pos two_pos m).ne', Real.log_pow]
    linarith [(div_lt_iff₀ hl2).mp (Nat.lt_floor_add_one (Real.log y / Real.log 2))]

lemma soc_dyad_term_eq {L B : ℝ → ℝ} {t s : ℝ} (hLs : L s ≠ 0) (hBs : B s ≠ 0)
    (hLt : L t ≠ 0) (hBt : B t ≠ 0) :
    ((L (2 * s) / L s - 1) / B s) * (L s / L t) * (B s / B t) =
      L (2 * s) / (L t * B t) - L s / (L t * B t) := by
  field_simp [hLs, hBs, hLt, hBt]

lemma exists_secondOrderAux_haan_neg {U : ℝ → ℝ} {α : ℝ} {A : ℝ → ℝ} {ρ : ℝ}
    (hsoc : SatisfiesSecondOrderCond U α A ρ) (hρ : ρ < 0) :
    ∃ A₀ : ℝ → ℝ, Measurable A₀ ∧ A₀ ~[atTop] A ∧ IsSignedRegularlyVarying A₀ ρ ∧
      Tendsto A₀ atTop (𝓝 0) ∧
      ((∀ᶠ t in atTop, 0 < A₀ t) ∨ (∀ᶠ t in atTop, A₀ t < 0)) ∧
      Asymptotics.IsRegularlyVarying (fun t ↦ |A₀ t|) ρ ∧
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ t₀ > (1 : ℝ), ∀ t ≥ t₀, ∀ x > (0 : ℝ), t * x ≥ t₀ →
        |((U (t * x) / U t - x ^ (1 / α)) / A₀ t) - x ^ (1 / α) * secondOrderKernel ρ x| ≤
          ε * x ^ (1 / α + ρ) * max (x ^ δ) (x ^ (-δ)) := by
  obtain ⟨_, _, hU_pos, hU_mono, hA_srv, hA_zero, _⟩ := satisfiesSecondOrderCond_def U α A ρ ▸ hsoc
  let L := socSlowlyVaryingPart U α; let Baux := socRatioAux U α ρ
  have hL_sv := socSlowlyVaryingPart_isSlowlyVarying hsoc
  have hL_meas := socSlowlyVaryingPart_measurable hU_mono α
  have hBA := socRatioAux_isEquivalent hsoc
  have hB_srv : IsSignedRegularlyVarying Baux ρ := hA_srv.of_isEquivalent hBA
  have hB_rv : Asymptotics.IsRegularlyVarying (fun t ↦ |Baux t|) ρ :=
    abs_socRatioAux_isRegularlyVarying hsoc
  have hB_abs_meas : Measurable (fun t ↦ |Baux t|) :=
    continuous_abs.measurable.comp (socRatioAux_measurable hU_mono α ρ)
  have hB_zero : Tendsto Baux atTop (𝓝 0) := by
    have hlim := (Asymptotics.isEquivalent_iff_tendsto_one hA_srv.eventually_ne_zero).mp hBA
    simpa using (hlim.mul hA_zero).congr'
      (hA_srv.eventually_ne_zero.mono fun t ht ↦ by dsimp only [Baux]; simp [div_mul_cancel₀ _ ht])
  have hB_two : Tendsto (fun s ↦ (L (2 * s) / L s - 1) / Baux s) atTop
      (𝓝 (secondOrderKernel ρ 2)) :=
    (socSlowlyVaryingPart_tendsto_div_sub_aux hsoc two_pos).congr fun s ↦ by rw [mul_comm s 2]
  let K₂ : ℝ := |secondOrderKernel ρ 2| + 1
  have hK₂_pos : 0 < K₂ := by positivity
  obtain ⟨C_P, hCP_pos, T_P, hTP_pos, hB_pos_P, hpot_B⟩ :=
    hB_rv.hasPotterBound hB_abs_meas (-ρ / 2) (by linarith)
  let r : ℝ := (2 : ℝ) ^ (ρ / 2)
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hB_dyad : ∀ t ≥ T_P, ∀ j : ℕ, |Baux ((2 : ℝ) ^ j * t)| ≤ C_P * |Baux t| * r ^ j :=
    fun t ht j ↦ by
      have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
      have hp := hpot_B t ht ((2 : ℝ) ^ j * t)
        (ht.trans (le_mul_of_one_le_left (hTP_pos.le.trans ht) h2j))
      rw [mul_div_cancel_right₀ _ (hTP_pos.trans_le ht).ne',
        Asymptotics.max_rpow_eq_of_one_le h2j (by linarith), mul_assoc,
        ← Real.rpow_add (by positivity), show ρ + -ρ / 2 = ρ / 2 by ring,
        two_pow_rpow_swap] at hp
      exact ((div_le_iff₀ (hB_pos_P t ht)).mp hp).trans_eq (by ring)
  obtain ⟨T₀', hT₀'⟩ := eventually_atTop.mp (hB_srv.eventually_ne_zero.and
    ((hB_two.eventually (Metric.ball_mem_nhds _ one_pos)).and
      (hB_zero.eventually (Metric.ball_mem_nhds (0 : ℝ)
        (div_pos (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < K₂ * C_P + 1))))))
  let T₀ : ℝ := max (max 2 T_P) T₀'
  have hT₀_2 : 2 ≤ T₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hT₀_P : T_P ≤ T₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hT₀_prop : ∀ s ≥ T₀, 0 < L s ∧ Baux s ≠ 0 ∧ |(L (2 * s) / L s - 1) / Baux s| ≤ K₂ ∧
      K₂ * C_P * |Baux s| ≤ 1 / 2 := fun s hs ↦ by
    obtain ⟨hBs, d1, d2⟩ := hT₀' s ((le_max_right _ _).trans hs)
    rw [Real.dist_eq] at d1
    rw [Real.dist_eq, sub_zero] at d2
    have h_tri := abs_sub_abs_le_abs_sub ((L (2 * s) / L s - 1) / Baux s) (secondOrderKernel ρ 2)
    refine ⟨socSlowlyVaryingPart_pos hU_pos (one_lt_two.trans_le (hT₀_2.trans hs)), hBs,
      by dsimp only [K₂]; linarith,
      (mul_le_mul (le_add_of_nonneg_right zero_le_one) d2.le (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp [(show K₂ * C_P + 1 ≠ 0 by positivity)])⟩
  have hlog_step : ∀ j : ℕ, dist (Real.log (L ((2 : ℝ) ^ j * T₀)))
      (Real.log (L ((2 : ℝ) ^ (j + 1) * T₀))) ≤ (2 * K₂ * C_P * |Baux T₀|) * r ^ j := fun j ↦ by
    let s : ℝ := (2 : ℝ) ^ j * T₀
    have hs_ge : T₀ ≤ s := le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two)
    obtain ⟨hLs, hBs, hKs, _⟩ := hT₀_prop s hs_ge
    have hL2s : 0 < L (2 * s) := (hT₀_prop (2 * s) (by linarith)).1
    have hu_le : |L (2 * s) / L s - 1| ≤ K₂ * C_P * |Baux T₀| * r ^ j := by
      rw [← div_mul_cancel₀ (L (2 * s) / L s - 1) hBs, abs_mul]
      exact (mul_le_mul hKs (hB_dyad T₀ hT₀_P j) (abs_nonneg _) hK₂_pos.le).trans_eq (by ring)
    have hu_half : |L (2 * s) / L s - 1| ≤ 1 / 2 :=
      hu_le.trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (Real.rpow_pos_of_pos two_pos _).le hr_lt.le)) |>.trans
        (hT₀_prop T₀ le_rfl).2.2.2
    rw [Real.dist_eq, abs_sub_comm, show (2 : ℝ) ^ (j + 1) * T₀ = 2 * s by rw [pow_succ']; ring,
      ← Real.log_div hL2s.ne' hLs.ne', show L (2 * s) / L s = 1 + (L (2 * s) / L s - 1) by ring]
    exact (abs_log_one_add_le hu_half).trans (by linarith)
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric r (2 * K₂ * C_P * |Baux T₀|) hr_lt hlog_step)
  let L_inf : ℝ := Real.exp l
  have hL_dyad : Tendsto (fun m : ℕ ↦ L ((2 : ℝ) ^ m * T₀)) atTop (𝓝 L_inf) :=
    ((Real.continuous_exp.tendsto l).comp hl).congr fun m ↦ Real.exp_log
      (hT₀_prop _ (le_mul_of_one_le_left (by linarith) (one_le_pow₀ one_le_two))).1
  have hL_lim : Tendsto L atTop (𝓝 L_inf) := by
    let k : ℝ → ℕ := fun t ↦ ⌊Real.log (t / T₀) / Real.log 2⌋₊
    let s : ℝ → ℝ := fun t ↦ (2 : ℝ) ^ k t * T₀
    have hk_top : Tendsto k atTop atTop := tendsto_atTop_atTop.mpr fun N ↦
      ⟨T₀ * (2 : ℝ) ^ N, fun t ht ↦ Nat.le_floor ((le_div_iff₀ (Real.log_pos one_lt_two)).mpr
        (by rw [← Real.log_pow]
            exact Real.log_le_log (pow_pos two_pos N) ((le_div_iff₀' (by linarith)).mpr ht)))⟩
    have hs_top : Tendsto s atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (by linarith)).comp hk_top
    have hc_mem : ∀ᶠ t in atTop, t / s t ∈ Icc (1 : ℝ) 2 := by
      filter_upwards [eventually_ge_atTop T₀] with t ht
      have hlog_nn : 0 ≤ Real.log (t / T₀) / Real.log 2 := div_nonneg
        (Real.log_nonneg ((one_le_div (by linarith)).mpr ht)) (Real.log_pos one_lt_two).le
      have hs_pos : 0 < s t := mul_pos (pow_pos two_pos _) (by linarith)
      have hpow_le : (2 : ℝ) ^ k t ≤ t / T₀ :=
        (Real.log_le_log_iff (pow_pos two_pos _) (div_pos (by linarith) (by linarith))).mp
          (by rw [Real.log_pow]
              exact (le_div_iff₀ (Real.log_pos one_lt_two)).mp (Nat.floor_le hlog_nn))
      have hpow_lt : t / T₀ ≤ 2 * (2 : ℝ) ^ k t :=
        (Real.log_le_log_iff (div_pos (by linarith) (by linarith)) (by positivity)).mp
          (by rw [Real.log_mul two_pos.ne' (pow_pos two_pos _).ne', Real.log_pow]
              linarith [(div_lt_iff₀ (Real.log_pos one_lt_two)).mp
                (Nat.lt_floor_add_one (Real.log (t / T₀) / Real.log 2))])
      exact ⟨(one_le_div hs_pos).mpr ((le_div_iff₀ (by linarith)).mp hpow_le),
        (div_le_iff₀ hs_pos).mpr (((div_le_iff₀ (by linarith : 0 < T₀)).mp hpow_lt).trans_eq
          (by dsimp only [s]; ring))⟩
    have h_ratio_lim : Tendsto (fun t ↦ L t / L (s t)) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨M_U, hMU⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
        (hL_sv.tendstoUniformlyOn_div hL_meas (a := 1) (b := 2) zero_lt_one) ε hε)
      obtain ⟨T_s, hTs⟩ := eventually_atTop.mp ((hs_top.eventually_ge_atTop M_U).and hc_mem)
      refine ⟨max T₀ T_s, fun t ht ↦ ?_⟩
      obtain ⟨hsM, hcI⟩ := hTs t ((le_max_right _ _).trans ht)
      have hd := hMU (s t) hsM (t / s t) hcI
      rwa [div_mul_cancel₀ t (mul_pos (pow_pos two_pos _) (by linarith)).ne', dist_comm] at hd
    simpa only [one_mul] using (h_ratio_lim.mul (hL_dyad.comp hk_top)).congr'
      (hs_top.eventually hL_sv.eventually_ne_zero |>.mono fun t hne ↦ div_mul_cancel₀ _ hne)
  obtain ⟨C_L, _, T_LP, _, hL_pos_P, hpot_L⟩ := hL_sv.hasPotterBound hL_meas (-ρ / 4) (by linarith)
  let T₁ : ℝ := max T₀ T_LP
  let f : ℝ → ℕ → ℝ := fun t j ↦
    ((L (2 * ((2 : ℝ) ^ j * t)) / L ((2 : ℝ) ^ j * t) - 1) / Baux ((2 : ℝ) ^ j * t)) *
      (L ((2 : ℝ) ^ j * t) / L t) * (Baux ((2 : ℝ) ^ j * t) / Baux t)
  let r' : ℝ := (2 : ℝ) ^ (ρ / 4)
  let bound : ℕ → ℝ := fun j ↦ (K₂ * C_L * C_P) * r' ^ j
  have hbound_sum : Summable bound :=
    (summable_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos _).le
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))).mul_left _
  have hf_bound_at : ∀ t ≥ T₁, ∀ j : ℕ, ‖f t j‖ ≤ bound j := fun t ht j ↦ by
    have ht0 : T₀ ≤ t := (le_max_left _ _).trans ht
    have htL : T_LP ≤ t := (le_max_right _ _).trans ht
    have htP : T_P ≤ t := hT₀_P.trans ht0
    have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ one_le_two
    have hsL : T_LP ≤ (2 : ℝ) ^ j * t := htL.trans (le_mul_of_one_le_left (by linarith) h2j)
    have h_f1 := (hT₀_prop _ (ht0.trans (le_mul_of_one_le_left (by linarith) h2j))).2.2.1
    have h_f2 : |L ((2 : ℝ) ^ j * t) / L t| ≤ C_L * ((2 : ℝ) ^ j) ^ (-ρ / 4) := by
      have hpL := hpot_L t htL ((2 : ℝ) ^ j * t) hsL
      rw [mul_div_cancel_right₀ _ (by linarith), Real.rpow_zero, mul_one,
        Asymptotics.max_rpow_eq_of_one_le h2j (by linarith)] at hpL
      rwa [abs_of_nonneg (div_nonneg (hL_pos_P _ hsL).le (hL_pos_P t htL).le)]
    have h_f3 : |Baux ((2 : ℝ) ^ j * t) / Baux t| ≤ C_P * r ^ j := by
      rw [abs_div]; exact (div_le_iff₀ (hB_pos_P t htP)).mpr (by linarith [hB_dyad t htP j])
    have h_rpow : ((2 : ℝ) ^ j) ^ (-ρ / 4) * r ^ j = r' ^ j := by
      rw [two_pow_rpow_swap j (-ρ / 4), ← mul_pow, ← Real.rpow_add two_pos,
        show -ρ / 4 + ρ / 2 = ρ / 4 by ring]
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    calc |(L (2 * ((2 : ℝ) ^ j * t)) / L ((2 : ℝ) ^ j * t) - 1) / Baux ((2 : ℝ) ^ j * t)| *
          |L ((2 : ℝ) ^ j * t) / L t| * |Baux ((2 : ℝ) ^ j * t) / Baux t|
        ≤ K₂ * (C_L * ((2 : ℝ) ^ j) ^ (-ρ / 4)) * (C_P * r ^ j) :=
          mul_le_mul (mul_le_mul h_f1 h_f2 (abs_nonneg _) hK₂_pos.le) h_f3 (abs_nonneg _)
            (by positivity)
      _ = K₂ * C_L * C_P * (((2 : ℝ) ^ j) ^ (-ρ / 4) * r ^ j) := by ring
      _ = bound j := by rw [h_rpow]
  have hf_lim : ∀ j : ℕ, Tendsto (fun t ↦ f t j) atTop
      (𝓝 (secondOrderKernel ρ 2 * ((2 : ℝ) ^ ρ) ^ j)) := fun j ↦ by
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos two_pos j
    have h3 := (hB_srv.tendsto_div h2j_pos).congr fun t ↦ by rw [mul_comm]
    rw [two_pow_rpow_swap j ρ] at h3
    simpa [f, Function.comp_apply, mul_one] using
      ((hB_two.comp (tendsto_id.const_mul_atTop h2j_pos)).mul (hL_sv.tendsto_div h2j_pos)).mul h3
  have h_tsum_lim := tendsto_tsum_of_dominated_convergence hbound_sum hf_lim
    (eventually_atTop.mpr ⟨T₁, hf_bound_at⟩)
  have h_tsum_val : ∀ t ≥ T₁, ∑' j : ℕ, f t j = (L_inf - L t) / (L t * Baux t) := fun t ht ↦ by
    have ht0 : T₀ ≤ t := (le_max_left _ _).trans ht
    have h_part : ∀ m : ℕ, ∑ j ∈ Finset.range m, f t j =
        (L ((2 : ℝ) ^ m * t) - L t) / (L t * Baux t) := fun m ↦ by
      have h_term : ∀ j : ℕ, f t j =
          L ((2 : ℝ) ^ (j + 1) * t) / (L t * Baux t) - L ((2 : ℝ) ^ j * t) / (L t * Baux t) :=
        fun j ↦ by
          obtain ⟨hLs, hBs, _, _⟩ := hT₀_prop _ (ht0.trans (le_mul_of_one_le_left (by linarith)
            (one_le_pow₀ one_le_two)))
          obtain ⟨hLt, hBt, _, _⟩ := hT₀_prop t ht0
          dsimp only [f]
          rw [show (2 : ℝ) ^ (j + 1) * t = 2 * ((2 : ℝ) ^ j * t) by rw [pow_succ']; ring]
          exact soc_dyad_term_eq hLs.ne' hBs hLt.ne' hBt
      simp_rw [h_term, Finset.sum_range_sub (fun j ↦ L ((2 : ℝ) ^ j * t) / (L t * Baux t)),
        pow_zero, one_mul, sub_div]
    exact tendsto_nhds_unique (hbound_sum.of_norm_bounded (hf_bound_at t ht)).hasSum.tendsto_sum_nat
      ((((hL_lim.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const
        (by linarith))).sub_const (L t)).div_const (L t * Baux t)).congr fun m ↦ (h_part m).symm)
  have h_sum_lim_val : ∑' j : ℕ, secondOrderKernel ρ 2 * ((2 : ℝ) ^ ρ) ^ j = (-ρ)⁻¹ := by
    have h2r_lt : (2 : ℝ) ^ ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hρ
    rw [tsum_mul_left, tsum_geometric_of_lt_one (Real.rpow_pos_of_pos two_pos ρ).le h2r_lt,
      secondOrderKernel_of_ne_zero hρ.ne]
    field_simp [hρ.ne, (sub_ne_zero.mpr h2r_lt.ne')]; ring
  have h_inv_lim : Tendsto (fun t ↦ (L_inf - L t) / (L t * Baux t)) atTop (𝓝 (-ρ)⁻¹) :=
    (h_sum_lim_val ▸ h_tsum_lim).congr' (eventually_ge_atTop T₁ |>.mono h_tsum_val)
  let B₀ : ℝ → ℝ := fun t ↦ (-ρ) * (L_inf - L t)
  let A₀ : ℝ → ℝ := fun t ↦ B₀ t / L t
  have hB₀_meas : Measurable B₀ := measurable_const.mul (measurable_const.sub hL_meas)
  have hA₀B_lim : Tendsto (fun t ↦ A₀ t / Baux t) atTop (𝓝 1) := by
    refine ((h_inv_lim.const_mul (-ρ)).congr' ?_).trans (by rw [mul_inv_cancel₀ (by linarith)])
    filter_upwards [eventually_ge_atTop T₀] with t ht
    obtain ⟨hLt, hBt, _, _⟩ := hT₀_prop t ht
    dsimp only [A₀, B₀]; field_simp [hLt.ne', hBt]
  obtain ⟨hA₀A, hA₀_srv, hA₀_zero, hA₀_sign, hA₀_rv⟩ :=
    socAux_properties_of_tendsto_div hsoc hA₀B_lim
  have hL_ev : ∀ᶠ t in atTop, 0 < L t :=
    (eventually_gt_atTop (1 : ℝ)).mono fun _ ht ↦ socSlowlyVaryingPart_pos hU_pos ht
  obtain ⟨hB₀_srv, hB₀_sign⟩ := signedRV_sign_of_mul_slowlyVarying (D := B₀) hL_ev hL_sv
    hA₀_srv hA₀_sign (hL_ev.mono fun t hLt ↦ by dsimp only [A₀]; rw [mul_div_cancel₀ _ hLt.ne'])
  refine ⟨A₀, hB₀_meas.div hL_meas, hA₀A, hA₀_srv, hA₀_zero, hA₀_sign, hA₀_rv,
    fun ε hε δ hδ ↦ ?_⟩
  obtain ⟨t₀, ht₀, hbound⟩ := rv_ratio_sub_rpow_bound hρ.le hB₀_meas
    hB₀_srv.abs_isRegularlyVarying hB₀_sign (ε * (-ρ)) (mul_pos hε (neg_pos.mpr hρ)) δ hδ
  obtain ⟨T_nz, hT_nz⟩ :=
    eventually_atTop.mp (hA₀_srv.eventually_ne_zero.and hB₀_srv.eventually_ne_zero)
  refine ⟨max t₀ T_nz, ht₀.trans_le (le_max_left _ _), fun t ht x hx htx ↦ ?_⟩
  have ht1 : 1 < t := ht₀.trans_le ((le_max_left _ _).trans ht)
  have hLt_pos : 0 < L t := socSlowlyVaryingPart_pos hU_pos ht1
  have hBt_ne : B₀ t ≠ 0 := (hT_nz t ((le_max_right _ _).trans ht)).2
  have h_id : (U (t * x) / U t - x ^ (1 / α)) / A₀ t - x ^ (1 / α) * secondOrderKernel ρ x =
      x ^ (1 / α) * ((B₀ (t * x) / B₀ t - x ^ ρ) / ρ) := by
    rw [socSlowlyVaryingPart_eq_div_sub ht1 hx (ht₀.trans_le ((le_max_left _ _).trans htx)),
      secondOrderKernel_of_ne_zero hρ.ne,
      show L (t * x) / L t - 1 = (B₀ t - B₀ (t * x)) / ((-ρ) * L t) by
        dsimp only [B₀]; field_simp [hρ.ne, hLt_pos.ne']; ring]
    dsimp only [A₀]; field_simp [hρ.ne, hLt_pos.ne', hBt_ne]; ring
  rw [h_id, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx _), abs_div, abs_of_neg hρ,
    Real.rpow_add hx]
  have hdiv_le : |B₀ (t * x) / B₀ t - x ^ ρ| / (-ρ) ≤ ε * x ^ ρ * max (x ^ δ) (x ^ (-δ)) :=
    (div_le_iff₀ (neg_pos.mpr hρ)).mpr
      ((hbound t ((le_max_left _ _).trans ht) x hx ((le_max_left _ _).trans htx)).trans_eq
        (by ring))
  exact (mul_le_mul_of_nonneg_left hdiv_le (Real.rpow_pos_of_pos hx _).le).trans_eq (by ring)

end Papers.arxiv_2609_31127
