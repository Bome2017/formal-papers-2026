module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "Dirichlet problems and exit distributions for the telegraph process and its planar
   extensions", arXiv:2605.05430, https://arxiv.org/abs/2605.05430. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05430.TelegraphProcess

/-!
# Renewal Integral Equations and Boundary-Value ODEs for Telegraph Exit Laws

Coupled first-jump renewal integral equations, continuity on `[a, b]`, boundary conditions at `a`
and `b`, endpoint positivity bounds, and interior ODE systems for the upper-exit probability
`telegraphExitUpperProb` and mean exit time `telegraphMeanExitTime` of the 1D telegraph process
(with and without drift) on `[a, b]`.

## Main declarations

* `telegraphExitUpperProb_zero_right`, `telegraphExitUpperProb_one_left`,
  `telegraphMeanExitTime_zero_right`, `telegraphMeanExitTime_one_left`.
* `ae_pos_canonicalTelegraphExitTime_zero_left`,
  `pos_telegraphExitUpperProb_and_mean_zero_left`,
  `ae_pos_canonicalTelegraphExitTime_one_right`,
  `lt_one_telegraphExitUpperProb_and_pos_mean_one_right`.
* `telegraphExitUpperProb_zero_eq_integral`, `telegraphExitUpperProb_one_eq_integral`,
  `telegraphMeanExitTime_zero_eq_integral`, `telegraphMeanExitTime_one_eq_integral`.
* `continuousOn_telegraphExitUpperProb`, `continuousOn_telegraphMeanExitTime`.
* `hasDerivAt_telegraphExitUpperProb_zero`, `hasDerivAt_telegraphExitUpperProb_one`,
  `hasDerivAt_telegraphMeanExitTime_zero`, `hasDerivAt_telegraphMeanExitTime_one`.

## Source correspondence

Formalizes the first-jump renewal equations, boundary conditions, and boundary-value ODE
derivations in Sections 2–3 of `arXiv:2605.05430`:
* `\label{bcep}`, `\label{hboundcond}`: boundary conditions at `b` (`j₀ = 0`) and `a` (`j₀ = 1`).
* `\label{ujdsys}`, `\label{hjdsys}`, `\label{ujdsys_drift}`, `\label{hjdsysdrift}`:
  `hasDerivAt_telegraphExitUpperProb_zero`, `hasDerivAt_telegraphExitUpperProb_one`,
  `hasDerivAt_telegraphMeanExitTime_zero`, `hasDerivAt_telegraphMeanExitTime_one`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2605_05430

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

section TelegraphRenewalAndODEs

private lemma strictFirstExitTime_eq_coe_of_head {X : ℝ≥0 → Unit → ℝ} {U : Set ℝ}
    {t₀ T₀ : ℝ≥0} (hT₀ : t₀ < T₀)
    (hin : ∀ r : ℝ≥0, 0 < r → r ≤ t₀ → X r () ∈ U)
    (hout : ∀ r : ℝ≥0, t₀ < r → r < T₀ → X r () ∉ U) :
    strictFirstExitTime X U () = (t₀ : WithTop ℝ≥0) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨r₀, hr₀1, hr₀2⟩ := exists_between hT₀
    have hlt_top := (strictFirstExitTime_le_of_notMem (lt_of_le_of_lt bot_le hr₀1)
      (hout r₀ hr₀1 hr₀2)).trans_lt (WithTop.coe_lt_top r₀)
    cases hτ : strictFirstExitTime X U () with
    | top => exact absurd hτ hlt_top.ne
    | coe u =>
      refine WithTop.coe_le_coe.mpr (not_lt.mp fun htu ↦ ?_)
      obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min htu hT₀)
      have hle_s := strictFirstExitTime_le_of_notMem (lt_of_le_of_lt bot_le hs1)
        (hout s hs1 (hs2.trans_le (min_le_right _ _)))
      rw [hτ, WithTop.coe_le_coe] at hle_s
      exact (hs2.trans_le (min_le_left _ _)).not_ge hle_s
  · rw [strictFirstExitTime_apply]; refine le_sInf ?_
    rintro _ ⟨r, hr_pos, rfl, hr_not⟩
    exact WithTop.coe_le_coe.mpr (not_lt.mp fun hlt ↦ hr_not (hin r hr_pos hlt.le))

private lemma withTop_eq_of_forall_lt_coe {α β : WithTop ℝ≥0}
    (h : ∀ t : ℝ≥0, α < (t : WithTop ℝ≥0) ↔ β < (t : WithTop ℝ≥0)) : α = β := by
  have hle : ∀ x y : WithTop ℝ≥0, (∀ t : ℝ≥0, x < t → y < t) → y ≤ x := by
    intro x y hxy
    cases x with
    | top => exact le_top
    | coe r =>
      by_contra! hlt
      cases y with
      | top => exact (hxy (r + 1) (WithTop.coe_lt_coe.mpr (lt_add_one r))).not_ge le_top
      | coe s => exact (hxy s (WithTop.coe_lt_coe.mpr (WithTop.coe_lt_coe.mp hlt))).false
  exact le_antisymm (hle β α fun t ht ↦ (h t).mpr ht) (hle α β fun t ht ↦ (h t).mp ht)

private lemma strictFirstExitTime_shift_eq {X X' : ℝ≥0 → Unit → ℝ} {U : Set ℝ} {T₀ : ℝ≥0}
    (hin : ∀ r : ℝ≥0, 0 < r → r ≤ T₀ → X r () ∈ U)
    (hshift : ∀ u : ℝ≥0, X (T₀ + u) () = X' u ()) :
    strictFirstExitTime X U () = (T₀ : WithTop ℝ≥0) + strictFirstExitTime X' U () := by
  refine withTop_eq_of_forall_lt_coe fun t ↦ ?_
  rw [strictFirstExitTime_lt_iff]
  by_cases ht : t ≤ T₀
  · constructor
    · rintro ⟨r, hr_pos, hrt, hr_not⟩; exact absurd (hin r hr_pos (hrt.le.trans ht)) hr_not
    · intro hlt; exact absurd hlt (not_lt_of_ge (le_trans (WithTop.coe_le_coe.mpr ht) le_self_add))
  · push Not at ht
    have hadd_lt : (T₀ : WithTop ℝ≥0) + strictFirstExitTime X' U () < (t : WithTop ℝ≥0) ↔
        strictFirstExitTime X' U () < ((t - T₀ : ℝ≥0) : WithTop ℝ≥0) := by
      cases hτ' : strictFirstExitTime X' U () with
      | top =>
        rw [WithTop.add_eq_top.mpr (Or.inr rfl)]
        exact iff_of_false (not_lt_of_ge (le_top : (t : WithTop ℝ≥0) ≤ ⊤))
          (not_lt_of_ge (le_top : ((t - T₀ : ℝ≥0) : WithTop ℝ≥0) ≤ ⊤))
      | coe u =>
        rw [← WithTop.coe_add, WithTop.coe_lt_coe, WithTop.coe_lt_coe, add_comm,
          lt_tsub_iff_right]
    rw [hadd_lt, strictFirstExitTime_lt_iff]
    constructor
    · rintro ⟨r, hr_pos, hrt, hr_not⟩
      have hTr : T₀ < r := by by_contra! hrT; exact hr_not (hin r hr_pos hrT)
      refine ⟨r - T₀, tsub_pos_of_lt hTr, lt_tsub_iff_right.mpr (by rwa [tsub_add_cancel_of_le
        hTr.le]), ?_⟩
      rwa [← hshift (r - T₀), add_tsub_cancel_of_le hTr.le]
    · rintro ⟨u, hu_pos, hut, hu_not⟩
      exact ⟨T₀ + u, add_pos_of_nonneg_of_pos T₀.2 hu_pos,
        add_comm u T₀ ▸ lt_tsub_iff_right.mp hut, by rwa [hshift u]⟩

private lemma telegraph_head_mem {a b c₀ c₁ x : ℝ} (hx : x ∈ Set.Icc a b) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (j₀ : Fin 2) :
    let t_b := if j₀ = 0 then (b - x) / c₀ else (x - a) / c₁
    0 ≤ t_b ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ t_b → x + telegraphVel c₀ c₁ j₀ * s ∈ Set.Icc a b) ∧
    (∀ s : ℝ, t_b < s → x + telegraphVel c₀ c₁ j₀ * s ∉ Set.Icc a b) ∧
    x + telegraphVel c₀ c₁ j₀ * t_b = if j₀ = 0 then b else a := by
  dsimp only
  fin_cases j₀
  · simp only [Fin.zero_eta, Fin.isValue, ite_true, telegraphVel_zero]
    refine ⟨div_nonneg (sub_nonneg.mpr hx.2) hc₀.le, fun s hs1 hs2 ↦
      ⟨by linarith [hx.1, mul_nonneg hc₀.le hs1], by linarith [(le_div_iff₀ hc₀).mp hs2]⟩,
      fun s hs ⟨_, h⟩ ↦ by linarith [(div_lt_iff₀ hc₀).mp hs],
      by rw [mul_div_cancel₀ _ hc₀.ne']; ring⟩
  · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ite_false, telegraphVel_one]
    refine ⟨div_nonneg (sub_nonneg.mpr hx.1) hc₁.le, fun s hs1 hs2 ↦
      ⟨by linarith [(le_div_iff₀ hc₁).mp hs2], by linarith [hx.2, mul_nonneg hc₁.le hs1]⟩,
      fun s hs ⟨h, _⟩ ↦ by linarith [(div_lt_iff₀ hc₁).mp hs],
      by rw [neg_mul, mul_div_cancel₀ _ hc₁.ne']; ring⟩

private lemma canonicalTelegraphExitTime_eq_of_gt_head {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hx : x ∈ Set.Icc a b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (j₀ : Fin 2) {ω : UnitExpSpace}
    (hhead : Real.toNNReal (if j₀ = 0 then (b - x) / c₀ else (x - a) / c₁) <
      telegraphInterarrivals j₀ lam₀ lam₁ ω 0) :
    canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω =
      (Real.toNNReal (if j₀ = 0 then (b - x) / c₀ else (x - a) / c₁) : WithTop ℝ≥0) ∧
      canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b ω = if j₀ = 0 then b else a := by
  obtain ⟨htb_nn, hin, hout, hend⟩ := telegraph_head_mem hx hc₀ hc₁ j₀
  let t_b : ℝ≥0 := Real.toNNReal (if j₀ = 0 then (b - x) / c₀ else (x - a) / c₁)
  have htb_coe : (t_b : ℝ) = if j₀ = 0 then (b - x) / c₀ else (x - a) / c₁ :=
    Real.coe_toNNReal _ htb_nn
  have hτ : canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω = (t_b : WithTop ℝ≥0) := by
    change strictFirstExitTime (fun t (_ : Unit) ↦ canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ t ω)
      (Set.Icc a b) () = (t_b : WithTop ℝ≥0)
    refine strictFirstExitTime_eq_coe_of_head hhead (fun r _ hr ↦ ?_) (fun r hr1 hr2 ↦ ?_)
    · rw [canonicalTelegraphX_apply, telegraphPos_of_lt_head (hr.trans_lt hhead)]
      exact hin r (NNReal.coe_nonneg r) (htb_coe ▸ NNReal.coe_le_coe.mpr hr)
    · rw [canonicalTelegraphX_apply, telegraphPos_of_lt_head hr2]
      exact hout r (htb_coe ▸ NNReal.coe_lt_coe.mpr hr1)
  refine ⟨hτ, ?_⟩
  rw [canonicalTelegraphExitPos_def, hτ, WithTop.untopD_coe, canonicalTelegraphX_apply,
    telegraphPos_of_lt_head hhead, htb_coe]
  exact hend

private lemma canonicalTelegraphExitTime_shift {a b c₀ c₁ lam₀ lam₁ x : ℝ}
    (hx : x ∈ Set.Icc a b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (j₀ : Fin 2) {ω : UnitExpSpace}
    (htend : Tendsto (fun m ↦ ∑ i ∈ Finset.range m, telegraphInterarrivals j₀ lam₀ lam₁ ω i)
      atTop atTop)
    (hlt : telegraphInterarrivals j₀ lam₀ lam₁ ω 0 <
      Real.toNNReal (if j₀ = 0 then (b - x) / c₀ else (x - a) / c₁)) :
    let T₀ := telegraphInterarrivals j₀ lam₀ lam₁ ω 0
    let y := x + telegraphVel c₀ c₁ j₀ * (T₀ : ℝ)
    canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω =
      (T₀ : WithTop ℝ≥0) +
        canonicalTelegraphExitTime y (j₀ + 1) c₀ c₁ lam₀ lam₁ a b (seqShift ω) := by
  intro T₀ y
  obtain ⟨htb_nn, hin, _, _⟩ := telegraph_head_mem hx hc₀ hc₁ j₀
  have hlt_real : (T₀ : ℝ) < if j₀ = 0 then (b - x) / c₀ else (x - a) / c₁ :=
    (NNReal.coe_lt_coe.mpr hlt).trans_eq (Real.coe_toNNReal _ htb_nn)
  change strictFirstExitTime (fun t (_ : Unit) ↦ canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁ t ω)
      (Set.Icc a b) () = (T₀ : WithTop ℝ≥0) + strictFirstExitTime (fun u (_ : Unit) ↦
        canonicalTelegraphX y (j₀ + 1) c₀ c₁ lam₀ lam₁ u (seqShift ω)) (Set.Icc a b) ()
  refine strictFirstExitTime_shift_eq (fun r _ hr_le ↦ ?_) (fun u ↦ ?_)
  · rw [canonicalTelegraphX_apply, telegraphPos_of_le_head hr_le]
    exact hin r (NNReal.coe_nonneg r) ((NNReal.coe_le_coe.mpr hr_le).trans_lt hlt_real).le
  · rw [canonicalTelegraphX_apply, telegraphPos_shift htend le_self_add, add_tsub_cancel_left,
      canonicalTelegraphX_apply]
    have hseq : seqShift (telegraphInterarrivals j₀ lam₀ lam₁ ω) =
        telegraphInterarrivals (j₀ + 1) lam₀ lam₁ (seqShift ω) :=
      funext fun n ↦ telegraphInterarrivals_seqShift j₀ lam₀ lam₁ ω n
    rw [hseq]

/-- Boundary condition at `b` for rightward start (`j₀ = 0`): upper exit probability is `1`. -/
theorem telegraphExitUpperProb_zero_right {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a ≤ b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 b = 1 := by
  have hae : ∀ᵐ ω ∂unitExpProb, canonicalTelegraphExitPos b 0 c₀ c₁ lam₀ lam₁ a b ω = b := by
    filter_upwards [ae_interarrivals_pos_and_tendsto 0 hlam₀ hlam₁] with ω ⟨_, hpos, _⟩
    exact (canonicalTelegraphExitTime_eq_of_gt_head ⟨hab, le_rfl⟩ hc₀ hc₁ 0
      (by simpa using hpos 0)).2
  rw [telegraphExitUpperProb_def]
  change unitExpProb.real {ω | canonicalTelegraphExitPos b 0 c₀ c₁ lam₀ lam₁ a b ω = b} = 1
  have hset : {ω | canonicalTelegraphExitPos b 0 c₀ c₁ lam₀ lam₁ a b ω = b} =ᵐ[unitExpProb]
      Set.univ := eventuallyEqSet_iff.mpr (by filter_upwards [hae] with ω hω; simp [hω])
  rw [measureReal_congr hset, measureReal_def, measure_univ, ENNReal.toReal_one]

/-- Boundary condition at `a` for leftward start (`j₀ = 1`): upper exit probability is `0`. -/
theorem telegraphExitUpperProb_one_left {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 a = 0 := by
  have hae : ∀ᵐ ω ∂unitExpProb, canonicalTelegraphExitPos a 1 c₀ c₁ lam₀ lam₁ a b ω ≠ b := by
    filter_upwards [ae_interarrivals_pos_and_tendsto 1 hlam₀ hlam₁] with ω ⟨_, hpos, _⟩
    rw [(canonicalTelegraphExitTime_eq_of_gt_head ⟨le_rfl, hab.le⟩ hc₀ hc₁ 1
      (by simpa using hpos 0)).2]
    simpa using hab.ne
  rw [telegraphExitUpperProb_def]
  change unitExpProb.real {ω | canonicalTelegraphExitPos a 1 c₀ c₁ lam₀ lam₁ a b ω = b} = 0
  have hset : {ω | canonicalTelegraphExitPos a 1 c₀ c₁ lam₀ lam₁ a b ω = b} =ᵐ[unitExpProb] ∅ :=
    eventuallyEqSet_iff.mpr (by filter_upwards [hae] with ω hω; simp [hω])
  rw [measureReal_congr hset, measureReal_empty]

/-- Boundary condition at `b` for rightward start (`j₀ = 0`): mean exit time is `0`. -/
theorem telegraphMeanExitTime_zero_right {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a ≤ b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 b = 0 := by
  rw [telegraphMeanExitTime_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_interarrivals_pos_and_tendsto 0 hlam₀ hlam₁] with ω ⟨_, hpos, _⟩
  rw [(canonicalTelegraphExitTime_eq_of_gt_head ⟨hab, le_rfl⟩ hc₀ hc₁ 0
    (by simpa using hpos 0)).1]
  simp

/-- Boundary condition at `a` for leftward start (`j₀ = 1`): mean exit time is `0`. -/
theorem telegraphMeanExitTime_one_left {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a ≤ b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 a = 0 := by
  rw [telegraphMeanExitTime_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_interarrivals_pos_and_tendsto 1 hlam₀ hlam₁] with ω ⟨_, hpos, _⟩
  rw [(canonicalTelegraphExitTime_eq_of_gt_head ⟨le_rfl, hab⟩ hc₀ hc₁ 1
    (by simpa using hpos 0)).1]
  simp

/-- Starting at `a` moving rightwards (`j₀ = 0`), the exit time is a.s. strictly positive. -/
theorem ae_pos_canonicalTelegraphExitTime_zero_left {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ∀ᵐ ω ∂unitExpProb, 0 < canonicalTelegraphExitTime a 0 c₀ c₁ lam₀ lam₁ a b ω := by
  filter_upwards [ae_interarrivals_pos_and_tendsto 0 hlam₀ hlam₁] with ω ⟨_, hpos, _⟩
  let t₀ := Real.toNNReal ((b - a) / c₀)
  rcases lt_or_ge t₀ (telegraphInterarrivals 0 lam₀ lam₁ ω 0) with hgt | hle
  · rw [(canonicalTelegraphExitTime_eq_of_gt_head ⟨le_rfl, hab.le⟩ hc₀ hc₁ 0
      (by simpa using hgt)).1]
    exact WithTop.coe_pos.mpr (Real.toNNReal_pos.mpr (div_pos (sub_pos.mpr hab) hc₀))
  · refine lt_of_lt_of_le (WithTop.coe_pos.mpr (hpos 0)) ?_
    rw [canonicalTelegraphExitTime_apply, strictFirstExitTime_apply]
    refine le_sInf ?_
    rintro _ ⟨r, _, rfl, hr_not⟩
    by_contra! hlt
    have hr_le := (WithTop.coe_lt_coe.mp hlt).le
    have hr_t₀ : (r : ℝ) ≤ (b - a) / c₀ :=
      (NNReal.coe_le_coe.mpr (hr_le.trans hle)).trans_eq
        (Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hab.le) hc₀.le))
    exact hr_not (by
      rw [canonicalTelegraphX_apply, telegraphPos_of_le_head hr_le]
      exact (telegraph_head_mem ⟨le_rfl, hab.le⟩ hc₀ hc₁ 0).2.1 r (NNReal.coe_nonneg r) hr_t₀)

private lemma head_tail_measureReal {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    MeasurableSet {ω : UnitExpSpace | t < (ω 0 : ℝ) / lam} ∧
      0 < unitExpProb.real {ω : UnitExpSpace | t < (ω 0 : ℝ) / lam} := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hcoord0 : HasLaw (fun ω : UnitExpSpace ↦ (ω 0 : ℝ) / lam) (expMeasure lam) unitExpProb := by
    rw [unitExpProb_def]
    exact (hasLaw_nnrealExp_div hlam).comp (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) 0).hasLaw
  refine ⟨measurableSet_lt measurable_const
    (((measurable_pi_apply 0).coe_nnreal_real).div_const lam), ?_⟩
  rw [hcoord0.measureReal_eq (p := fun s : ℝ ↦ t < s) measurableSet_Ioi]
  change 0 < (expMeasure lam).real (Set.Ioi t)
  rw [TauCeti.Probability.measureReal_Ioi_expMeasure hlam t, ite_eq_left ht.le]
  positivity

/-- Starting at `a` moving rightwards (`j₀ = 0`), both `u₀ a` and `h₀ a` are strictly positive. -/
theorem pos_telegraphExitUpperProb_and_mean_zero_left {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    0 < telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 a ∧
      0 < telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 a := by
  let t₀ := (b - a) / c₀
  have ht₀ : 0 < t₀ := div_pos (sub_pos.mpr hab) hc₀
  obtain ⟨hE_meas, hE_pos⟩ := head_tail_measureReal hlam₀ ht₀
  let E : Set UnitExpSpace := {ω | t₀ < (ω 0 : ℝ) / lam₀}
  have hhead (ω) (hω : ω ∈ E) : Real.toNNReal t₀ < telegraphInterarrivals 0 lam₀ lam₁ ω 0 := by
    rw [mem_ofPred_eq] at hω; rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht₀.le]
    simpa [telegraphInterarrivals_apply, telegraphRate_zero, Real.coe_toNNReal _ hlam₀.le] using hω
  refine ⟨?_, ?_⟩
  · rw [telegraphExitUpperProb_def]
    exact hE_pos.trans_le (measureReal_mono fun ω hω ↦
      (canonicalTelegraphExitTime_eq_of_gt_head ⟨le_rfl, hab.le⟩ hc₀ hc₁ 0
        (by simpa using hhead ω hω)).2)
  · have hint := integrable_canonicalTelegraphExitTime hab hc₀ hc₁ hlam₀ hlam₁ 0 ⟨le_rfl, hab.le⟩
    rw [telegraphMeanExitTime_def]
    have hset_le : t₀ * unitExpProb.real E ≤
        ∫ ω in E, (((canonicalTelegraphExitTime a 0 c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ)
          ∂unitExpProb := by
      rw [show t₀ * unitExpProb.real E = ∫ _ in E, t₀ ∂unitExpProb by simp [mul_comm]]
      refine setIntegral_mono_on (integrable_const t₀).integrableOn hint.integrableOn hE_meas ?_
      intro ω hω
      rw [(canonicalTelegraphExitTime_eq_of_gt_head ⟨le_rfl, hab.le⟩ hc₀ hc₁ 0
        (by simpa using hhead ω hω)).1]
      simp only [ite_true, WithTop.untopD_coe]; exact (Real.coe_toNNReal t₀ ht₀.le).ge
    exact lt_of_lt_of_le (mul_pos ht₀ hE_pos)
      (hset_le.trans (setIntegral_le_integral hint
        (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)))

/-- Starting at `b` moving leftwards (`j₀ = 1`), the exit time is a.s. strictly positive. -/
theorem ae_pos_canonicalTelegraphExitTime_one_right {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    ∀ᵐ ω ∂unitExpProb, 0 < canonicalTelegraphExitTime b 1 c₀ c₁ lam₀ lam₁ a b ω := by
  filter_upwards [ae_interarrivals_pos_and_tendsto 1 hlam₀ hlam₁] with ω ⟨_, hpos, _⟩
  let t₁ := Real.toNNReal ((b - a) / c₁)
  rcases lt_or_ge t₁ (telegraphInterarrivals 1 lam₀ lam₁ ω 0) with hgt | hle
  · rw [(canonicalTelegraphExitTime_eq_of_gt_head ⟨hab.le, le_rfl⟩ hc₀ hc₁ 1
      (by simpa using hgt)).1]
    simp only [one_ne_zero, ite_false]
    exact WithTop.coe_pos.mpr (Real.toNNReal_pos.mpr (div_pos (sub_pos.mpr hab) hc₁))
  · refine lt_of_lt_of_le (WithTop.coe_pos.mpr (hpos 0)) ?_
    rw [canonicalTelegraphExitTime_apply, strictFirstExitTime_apply]
    refine le_sInf ?_; rintro _ ⟨r, _, rfl, hr_not⟩; by_contra! hlt
    have hr_le := (WithTop.coe_lt_coe.mp hlt).le
    have hr_t₁ : (r : ℝ) ≤ (b - a) / c₁ :=
      (NNReal.coe_le_coe.mpr (hr_le.trans hle)).trans_eq
        (Real.coe_toNNReal _ (div_nonneg (sub_nonneg.mpr hab.le) hc₁.le))
    exact hr_not (by
      rw [canonicalTelegraphX_apply, telegraphPos_of_le_head hr_le]
      exact (telegraph_head_mem ⟨hab.le, le_rfl⟩ hc₀ hc₁ 1).2.1 r (NNReal.coe_nonneg r)
        (by simpa using hr_t₁))

/-- Starting at `b` moving leftwards (`j₀ = 1`), `u₁ b < 1` and `0 < h₁ b`. -/
theorem lt_one_telegraphExitUpperProb_and_pos_mean_one_right {a b c₀ c₁ lam₀ lam₁ : ℝ}
    (hab : a < b) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 b < 1 ∧
      0 < telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 b := by
  let t₁ := (b - a) / c₁
  have ht₁ : 0 < t₁ := div_pos (sub_pos.mpr hab) hc₁
  obtain ⟨hE_meas, hE_pos⟩ := head_tail_measureReal hlam₁ ht₁
  let E : Set UnitExpSpace := {ω | t₁ < (ω 0 : ℝ) / lam₁}
  have hhead (ω) (hω : ω ∈ E) : Real.toNNReal t₁ < telegraphInterarrivals 1 lam₀ lam₁ ω 0 := by
    rw [mem_ofPred_eq] at hω; rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ ht₁.le]
    simpa [telegraphInterarrivals_apply, telegraphRate_one, Real.coe_toNNReal _ hlam₁.le] using hω
  refine ⟨?_, ?_⟩
  · rw [telegraphExitUpperProb_def]
    have hsub : {ω | canonicalTelegraphX b 1 c₀ c₁ lam₀ lam₁
        ((canonicalTelegraphExitTime b 1 c₀ c₁ lam₀ lam₁ a b ω).untopD 0) ω = b} ⊆ Eᶜ := by
      intro ω hω he
      have ha := (canonicalTelegraphExitTime_eq_of_gt_head (lam₀ := lam₀) ⟨hab.le, le_rfl⟩ hc₀
        hc₁ 1 (by simpa using hhead ω he)).2
      simp only [one_ne_zero, ite_false] at ha; exact hab.ne (ha.symm.trans hω)
    have hle := measureReal_mono (μ := unitExpProb) hsub
    rw [probReal_compl_eq_one_sub hE_meas] at hle; linarith
  · have hint := integrable_canonicalTelegraphExitTime hab hc₀ hc₁ hlam₀ hlam₁ 1 ⟨hab.le, le_rfl⟩
    rw [telegraphMeanExitTime_def]
    have hset_le : t₁ * unitExpProb.real E ≤
        ∫ ω in E, (((canonicalTelegraphExitTime b 1 c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ)
          ∂unitExpProb := by
      rw [show t₁ * unitExpProb.real E = ∫ _ in E, t₁ ∂unitExpProb by simp [mul_comm]]
      refine setIntegral_mono_on (integrable_const t₁).integrableOn hint.integrableOn hE_meas ?_
      intro ω hω
      rw [(canonicalTelegraphExitTime_eq_of_gt_head (lam₀ := lam₀) ⟨hab.le, le_rfl⟩ hc₀ hc₁ 1
        (by simpa using hhead ω hω)).1]
      simp only [one_ne_zero, ite_false, WithTop.untopD_coe]; exact (Real.coe_toNNReal t₁ ht₁.le).ge
    exact lt_of_lt_of_le (mul_pos ht₁ hE_pos)
      (hset_le.trans (setIntegral_le_integral hint
        (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)))

/-! #### Coupled renewal integral equations, continuity, and ODEs on `[a, b]` -/

private lemma integrableOn_exp_mul_Ioi {lam : ℝ} (hlam : 0 < lam) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    IntegrableOn (fun s : ℝ ↦ lam * Real.exp (-(lam * s))) (Set.Ioi t₀) :=
  ((by simpa only [pow_zero, smul_eq_mul, mul_one] using
    (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam
      (fun _ : ℝ ↦ (1 : ℝ))).mp (TauCeti.Probability.integrable_pow_expMeasure hlam 0) :
    IntegrableOn (fun s : ℝ ↦ lam * Real.exp (-(lam * s))) (Set.Ioi 0)).mono_set
    (Set.Ioi_subset_Ioi ht₀))

private lemma integral_exp_Ioi {lam : ℝ} (hlam : 0 < lam) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∫ s in Set.Ioi t₀, lam * Real.exp (-(lam * s)) = Real.exp (-(lam * t₀)) := by
  let F : ℝ → ℝ := fun s ↦ -Real.exp (-(lam * s))
  have hderiv (s : ℝ) (_ : s ∈ Set.Ici t₀) : HasDerivAt F (lam * Real.exp (-(lam * s))) s := by
    have hlin : HasDerivAt (fun x : ℝ ↦ -(lam * x)) (-lam) s := by
      simpa [mul_comm] using ((hasDerivAt_id s).const_mul (-lam))
    convert hlin.exp.neg using 1; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (Real.tendsto_exp_atBot.comp
      (tendsto_neg_atBot_iff.mpr (tendsto_id.const_mul_atTop hlam))).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_exp_mul_Ioi hlam ht₀) htend,
    zero_sub, neg_neg]

private lemma ae_div_ne_unitExpProb {lam : ℝ} (hlam : 0 < lam) (t₀ : ℝ) :
    ∀ᵐ ω ∂unitExpProb, (ω 0 : ℝ) / lam ≠ t₀ := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  have hm0 : Measurable (fun ω : UnitExpSpace ↦ (ω 0 : ℝ) / lam) :=
    ((measurable_pi_apply 0).coe_nnreal_real).div_const lam
  have hl : HasLaw (fun ω : UnitExpSpace ↦ (ω 0 : ℝ) / lam) (expMeasure lam) unitExpProb := by
    rw [unitExpProb_def]
    exact (hasLaw_nnrealExp_div hlam).comp (measurePreserving_eval_infinitePi
      (fun _ : ℕ ↦ TauCeti.Probability.nnrealExpMeasure 1) 0).hasLaw
  have hzero : unitExpProb {ω : UnitExpSpace | (ω 0 : ℝ) / lam = t₀} = 0 := by
    rw [show {ω : UnitExpSpace | (ω 0 : ℝ) / lam = t₀} = (fun ω ↦ (ω 0 : ℝ) / lam) ⁻¹' {t₀}
      from rfl, ← Measure.map_apply hm0 (measurableSet_singleton t₀), hl.map_eq,
      TauCeti.Probability.expMeasure_eq_withDensity]
    exact withDensity_absolutelyContinuous volume _ (measure_singleton t₀)
  rw [ae_iff]; simpa only [not_ne_iff] using hzero

private lemma integral_unitExpProb_head_split {lam t₀ c_tail : ℝ} (hlam : 0 < lam) (ht₀ : 0 ≤ t₀)
    {F : UnitExpSpace → ℝ} {H : ℝ → UnitExpSpace → ℝ} {φ : ℝ → ℝ}
    (hae : F =ᵐ[unitExpProb] fun ω ↦ H ((ω 0 : ℝ) / lam) (seqShift ω))
    (hH_int : Integrable (fun p : ℝ≥0 × UnitExpSpace ↦ H ((p.1 : ℝ) / lam) p.2)
      ((TauCeti.Probability.nnrealExpMeasure 1).prod unitExpProb))
    (htail : ∀ s ∈ Set.Ioi t₀, ∫ ω', H s ω' ∂unitExpProb = c_tail)
    (hhead : ∀ s ∈ Set.Ioo 0 t₀, ∫ ω', H s ω' ∂unitExpProb = φ s)
    (hI : IntegrableOn (fun s ↦ (lam * Real.exp (-(lam * s))) * ∫ ω', H s ω' ∂unitExpProb)
      (Set.Ioi (0 : ℝ))) :
    ∫ ω, F ω ∂unitExpProb = c_tail * Real.exp (-(lam * t₀)) +
      ∫ s in Set.Ioo (0 : ℝ) t₀, (lam * Real.exp (-(lam * s))) * φ s := by
  have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
  let K : ℝ≥0 × UnitExpSpace → ℝ := fun p ↦ H ((p.1 : ℝ) / lam) p.2
  rw [integral_congr_ae hae, show (fun ω : UnitExpSpace ↦ H ((ω 0 : ℝ) / lam) (seqShift ω)) =
      fun ω ↦ K (seqSplit ω) from rfl,
    ← integral_map measurable_seqSplit.aemeasurable
      (map_seqSplit_unitExpProb ▸ hH_int.aestronglyMeasurable),
    map_seqSplit_unitExpProb, integral_prod K hH_int,
    show ∫ u, ∫ ω', K (u, ω') ∂unitExpProb ∂TauCeti.Probability.nnrealExpMeasure 1 =
      ∫ s in Set.Ioi (0 : ℝ), (lam * Real.exp (-(lam * s))) * ∫ ω', H s ω' ∂unitExpProb from by
      simpa only [K, smul_eq_mul] using
        integral_nnrealExp_div_eq hlam (fun s ↦ ∫ ω', H s ω' ∂unitExpProb)]
  have hae_set : Set.Ioi (0 : ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) t₀ ∪ Set.Ioi t₀ := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun s ⟨h0, h⟩ ↦ ?_) (measure_singleton t₀),
      measure_mono_null (fun s ⟨h, h0⟩ ↦ ?_) (measure_singleton t₀)⟩
    · simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Ioo, not_or, not_and_or, not_lt] at h
      exact le_antisymm h.2 (h.1.resolve_left h0.not_ge)
    · exfalso; rcases h with ⟨h1, _⟩ | h1 <;> [exact h0 h1; exact h0 (ht₀.trans_lt h1)]
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) t₀) (Set.Ioi t₀) :=
    disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
  rw [setIntegral_congr_set hae_set, setIntegral_union hdisj measurableSet_Ioi
    (hI.mono_set fun _ h ↦ h.1) (hI.mono_set (Set.Ioi_subset_Ioi ht₀))]
  have h1 : ∫ s in Set.Ioo (0 : ℝ) t₀, (lam * Real.exp (-(lam * s))) *
      ∫ ω', H s ω' ∂unitExpProb = ∫ s in Set.Ioo (0 : ℝ) t₀,
        (lam * Real.exp (-(lam * s))) * φ s :=
    setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [hhead s hs]
  have h2 : ∫ s in Set.Ioi t₀, (lam * Real.exp (-(lam * s))) *
      ∫ ω', H s ω' ∂unitExpProb = c_tail * Real.exp (-(lam * t₀)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by rw [htail s hs],
      integral_mul_const, integral_exp_Ioi hlam ht₀, mul_comm]
  rw [h1, h2, add_comm]

private lemma integral_exp_kernel_right_subst {lam c x b : ℝ} (hc : 0 < c) (hxb : x ≤ b)
    (g : ℝ → ℝ) :
    ∫ s in Set.Ioo (0 : ℝ) ((b - x) / c), (lam * Real.exp (-(lam * s))) * g (x + c * s) =
      ∫ y in x..b, (lam / c) * Real.exp (-(lam / c) * (y - x)) * g y := by
  have ht₀ : 0 ≤ (b - x) / c := div_nonneg (sub_nonneg.mpr hxb) hc.le
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₀]
  have hmul : (c * ∫ s in (0 : ℝ)..((b - x) / c),
      (lam / c) * Real.exp (-(lam / c) * (x + c * s - x)) * g (x + c * s)) =
      ∫ y in x..b, (lam / c) * Real.exp (-(lam / c) * (y - x)) * g y := by
    simpa [smul_eq_mul, mul_div_cancel₀ _ hc.ne', mul_zero, add_zero] using
      intervalIntegral.smul_integral_comp_add_mul
        (fun y : ℝ ↦ (lam / c) * Real.exp (-(lam / c) * (y - x)) * g y) c x
        (a := (0 : ℝ)) (b := (b - x) / c)
  rw [← hmul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show -(lam / c) * (x + c * s - x) = -(lam * s) by field_simp [hc.ne']; ring]
  field_simp [hc.ne']

private lemma integral_exp_kernel_left_subst {lam c a x : ℝ} (hc : 0 < c) (hax : a ≤ x)
    (g : ℝ → ℝ) :
    ∫ s in Set.Ioo (0 : ℝ) ((x - a) / c), (lam * Real.exp (-(lam * s))) * g (x - c * s) =
      ∫ y in a..x, (lam / c) * Real.exp (-(lam / c) * (x - y)) * g y := by
  have ht₀ : 0 ≤ (x - a) / c := div_nonneg (sub_nonneg.mpr hax) hc.le
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht₀]
  have hmul : (c * ∫ s in (0 : ℝ)..((x - a) / c),
      (lam / c) * Real.exp (-(lam / c) * (x - (x - c * s))) * g (x - c * s)) =
      ∫ y in a..x, (lam / c) * Real.exp (-(lam / c) * (x - y)) * g y := by
    simpa [smul_eq_mul, mul_div_cancel₀ _ hc.ne', mul_zero, sub_zero] using
      intervalIntegral.smul_integral_comp_sub_mul
        (fun y : ℝ ↦ (lam / c) * Real.exp (-(lam / c) * (x - y)) * g y) c x
        (a := (0 : ℝ)) (b := (x - a) / c)
  rw [← hmul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show -(lam / c) * (x - (x - c * s)) = -(lam * s) by field_simp [hc.ne']; ring]
  field_simp [hc.ne']

private lemma ae_shift_pair {a b c₀ c₁ lam₀ lam₁ x : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (hx : x ∈ Set.Icc a b) (j₀ : Fin 2) :
    let lam := telegraphRate lam₀ lam₁ j₀
    let t_b := if j₀ = 0 then (b - x) / c₀ else (x - a) / c₁
    ∀ᵐ ω ∂unitExpProb, (ω 0 : ℝ) / lam ≠ t_b ∧
      ((ω 0 : ℝ) / lam < t_b →
        let y := x + telegraphVel c₀ c₁ j₀ * ((ω 0 : ℝ) / lam)
        canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b ω =
          canonicalTelegraphExitPos y (j₀ + 1) c₀ c₁ lam₀ lam₁ a b (seqShift ω) ∧
        (((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ) =
          (ω 0 : ℝ) / lam + (((canonicalTelegraphExitTime y (j₀ + 1) c₀ c₁ lam₀ lam₁ a b
            (seqShift ω)).untopD 0 : ℝ≥0) : ℝ)) ∧
      (t_b < (ω 0 : ℝ) / lam →
        canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b ω = (if j₀ = 0 then b else a) ∧
        (((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0 : ℝ≥0) : ℝ) = t_b) := by
  intro lam t_b
  have hlam : 0 < lam := telegraphRate_pos hlam₀ hlam₁ j₀
  have htb : 0 ≤ t_b := (telegraph_head_mem hx hc₀ hc₁ j₀).1
  filter_upwards [ae_interarrivals_pos_and_tendsto j₀ hlam₀ hlam₁,
    ae_div_ne_unitExpProb hlam t_b,
    ae_canonicalTelegraphExitTime_lt_top hab hc₀ hc₁ hlam₀ hlam₁ j₀ hx] with
    ω ⟨_, _, htend⟩ hne hτ_fin
  have hT0_coe : (telegraphInterarrivals j₀ lam₀ lam₁ ω 0 : ℝ) = (ω 0 : ℝ) / lam := by
    simp [telegraphInterarrivals_apply, lam, Real.coe_toNNReal _ hlam.le]
  refine ⟨hne, fun hlt ↦ ?_, fun hgt ↦ ?_⟩
  · have hlt_nn : telegraphInterarrivals j₀ lam₀ lam₁ ω 0 < Real.toNNReal t_b := by
      rw [← NNReal.coe_lt_coe, hT0_coe, Real.coe_toNNReal _ htb]; exact hlt
    have hτ_shift := canonicalTelegraphExitTime_shift (c₀ := c₀) (c₁ := c₁) hx hc₀ hc₁ j₀
      htend hlt_nn
    have hτ'_fin : canonicalTelegraphExitTime
        (x + telegraphVel c₀ c₁ j₀ * (telegraphInterarrivals j₀ lam₀ lam₁ ω 0 : ℝ))
        (j₀ + 1) c₀ c₁ lam₀ lam₁ a b (seqShift ω) < ⊤ := by
      rw [hτ_shift] at hτ_fin
      by_contra! htop
      rw [top_le_iff.mp htop, WithTop.add_eq_top.mpr (Or.inr rfl)] at hτ_fin
      exact lt_irrefl _ hτ_fin
    cases hτ'_eq : canonicalTelegraphExitTime
        (x + telegraphVel c₀ c₁ j₀ * (telegraphInterarrivals j₀ lam₀ lam₁ ω 0 : ℝ))
        (j₀ + 1) c₀ c₁ lam₀ lam₁ a b (seqShift ω) with
    | top => rw [hτ'_eq] at hτ'_fin; exact absurd hτ'_fin (lt_irrefl _)
    | coe u =>
      refine ⟨?_, ?_⟩
      · rw [canonicalTelegraphExitPos_def, canonicalTelegraphExitPos_def, ← hT0_coe, hτ_shift,
          hτ'_eq, ← WithTop.coe_add, WithTop.untopD_coe, WithTop.untopD_coe,
          canonicalTelegraphX_apply, telegraphPos_shift htend le_self_add, add_tsub_cancel_left,
          canonicalTelegraphX_apply,
          show seqShift (telegraphInterarrivals j₀ lam₀ lam₁ ω) =
            telegraphInterarrivals (j₀ + 1) lam₀ lam₁ (seqShift ω) from
            funext fun n ↦ telegraphInterarrivals_seqShift j₀ lam₀ lam₁ ω n]
      · rw [← hT0_coe, hτ_shift, hτ'_eq, ← WithTop.coe_add, WithTop.untopD_coe,
          WithTop.untopD_coe, NNReal.coe_add]
  · have hgt_nn : Real.toNNReal t_b < telegraphInterarrivals j₀ lam₀ lam₁ ω 0 := by
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ htb, hT0_coe]; exact hgt
    have heq := canonicalTelegraphExitTime_eq_of_gt_head (c₀ := c₀) (c₁ := c₁) hx hc₀ hc₁ j₀
      hgt_nn
    refine ⟨heq.2, ?_⟩
    rw [heq.1, WithTop.untopD_coe, Real.coe_toNNReal _ htb]

private lemma telegraphExitUpperProb_head_formula {a b c₀ c₁ lam₀ lam₁ : ℝ} {j₀ : Fin 2}
    {x lam t_b c_tail : ℝ} {x_next : ℝ → ℝ} (hlam : 0 < lam) (ht_b : 0 ≤ t_b)
    (hc_tail : |c_tail| ≤ 1) (hm_next : Measurable x_next)
    (hae_eq : Set.indicator {ω | canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b ω = b}
      (fun _ ↦ (1 : ℝ)) =ᵐ[unitExpProb] fun ω ↦
        let s := (ω 0 : ℝ) / lam
        if t_b < s then c_tail else if s < t_b then
          Set.indicator {ω' | canonicalTelegraphExitPos (x_next s) (j₀ + 1) c₀ c₁ lam₀ lam₁ a b
            ω' = b} (fun _ ↦ 1) (seqShift ω)
        else 0) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀ x =
      c_tail * Real.exp (-(lam * t_b)) +
        ∫ s in Set.Ioo (0 : ℝ) t_b, (lam * Real.exp (-(lam * s))) *
          telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s) := by
  let H : ℝ → UnitExpSpace → ℝ := fun s ω' ↦ if t_b < s then c_tail else if s < t_b then
    Set.indicator {ω | canonicalTelegraphExitPos (x_next s) (j₀ + 1) c₀ c₁ lam₀ lam₁ a b ω = b}
      (fun _ ↦ 1) ω' else 0
  have hS : MeasurableSet {q : ℝ × UnitExpSpace |
      canonicalTelegraphExitPos q.1 (j₀ + 1) c₀ c₁ lam₀ lam₁ a b q.2 = b} :=
    (measurable_canonicalTelegraphExitPos_uncurry (j₀ + 1) c₀ c₁ lam₀ lam₁ a b)
      (measurableSet_singleton b)
  have hH_meas_r : Measurable (fun p : ℝ × UnitExpSpace ↦ H p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
      (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        (Measurable.indicator measurable_const
          (hS.preimage ((hm_next.comp measurable_fst).prodMk measurable_snd)))
        measurable_const)
  have hH_meas : Measurable (fun p : ℝ≥0 × UnitExpSpace ↦ H ((p.1 : ℝ) / lam) p.2) :=
    hH_meas_r.comp (((measurable_fst.coe_nnreal_real).div_const lam).prodMk measurable_snd)
  have hH_int : Integrable (fun p : ℝ≥0 × UnitExpSpace ↦ H ((p.1 : ℝ) / lam) p.2)
      ((TauCeti.Probability.nnrealExpMeasure 1).prod unitExpProb) := by
    have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
    refine Integrable.of_bound hH_meas.aestronglyMeasurable 1 (Eventually.of_forall fun p ↦ ?_)
    dsimp only [H]; split_ifs
    · simpa [Real.norm_eq_abs] using hc_tail
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
    · norm_num
  have hI : IntegrableOn (fun s ↦ (lam * Real.exp (-(lam * s))) * ∫ ω', H s ω' ∂unitExpProb)
      (Set.Ioi (0 : ℝ)) := by
    have hm_exp : AEStronglyMeasurable (fun s : ℝ ↦ lam * Real.exp (-(lam * s)))
        (volume.restrict (Set.Ioi 0)) :=
      (by fun_prop : Continuous fun s : ℝ ↦ lam * Real.exp (-(lam * s))).aestronglyMeasurable
    have hm_int : AEStronglyMeasurable (fun s : ℝ ↦ ∫ ω', H s ω' ∂unitExpProb)
        (volume.restrict (Set.Ioi 0)) :=
      (hH_meas_r.stronglyMeasurable.integral_prod_right' (ν := unitExpProb)).aestronglyMeasurable
    refine (integrableOn_exp_mul_Ioi hlam le_rfl).mono' (hm_exp.mul hm_int) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
    have hle : ∫ ω', |H s ω'| ∂unitExpProb ≤ 1 :=
      (integral_mono_of_nonneg (μ := unitExpProb)
        (Eventually.of_forall fun ω' ↦ abs_nonneg (H s ω'))
        (integrable_const (1 : ℝ)) (Eventually.of_forall fun ω' ↦ by
          dsimp only [H]; split_ifs
          · simpa using hc_tail
          · simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs <;> norm_num
          · norm_num)).trans_eq (by simp [measureReal_def])
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      ((abs_integral_le_integral_abs (f := fun ω' ↦ H s ω')).trans hle)
  have hsplit := integral_unitExpProb_head_split (c_tail := c_tail)
    (φ := fun s ↦ telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s))
    hlam ht_b hae_eq hH_int (fun s (hs : t_b < s) ↦ by simp [H, hs])
    (fun s hs ↦ by
      have hne1 : ¬ t_b < s := hs.2.not_gt
      have hite : ∀ ω', H s ω' = Set.indicator {ω | canonicalTelegraphExitPos (x_next s)
          (j₀ + 1) c₀ c₁ lam₀ lam₁ a b ω = b} (fun _ ↦ 1) ω' := fun ω' ↦ by
        dsimp only [H]; rw [ite_eq_right hne1, ite_eq_left hs.2]
      simp_rw [hite]
      rw [show {ω | canonicalTelegraphExitPos (x_next s) (j₀ + 1) c₀ c₁ lam₀ lam₁ a b ω = b} =
          canonicalTelegraphExitPos (x_next s) (j₀ + 1) c₀ c₁ lam₀ lam₁ a b ⁻¹' {b} from rfl,
        integral_indicator ((measurable_canonicalTelegraphExitPos _ (j₀ + 1) c₀ c₁ lam₀ lam₁ a b)
          (measurableSet_singleton b)), setIntegral_one_eq_measureReal, telegraphExitUpperProb_def]
      rfl) hI
  rw [telegraphExitUpperProb_def, show unitExpProb.real
      {ω | canonicalTelegraphX x j₀ c₀ c₁ lam₀ lam₁
        ((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD 0) ω = b} =
      ∫ ω, Set.indicator {ω | canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b ω = b}
        (fun _ ↦ (1 : ℝ)) ω ∂unitExpProb from by
    rw [show {ω | canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b ω = b} =
        canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b ⁻¹' {b} from rfl,
      integral_indicator ((measurable_canonicalTelegraphExitPos x j₀ c₀ c₁ lam₀ lam₁ a b)
        (measurableSet_singleton b)), setIntegral_one_eq_measureReal]
    rfl]
  exact hsplit

/-- Coupled renewal integral equation for `u₀` on `x ∈ [a, b]`. -/
theorem telegraphExitUpperProb_zero_eq_integral {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 x =
      Real.exp (-(lam₀ / c₀) * (b - x)) +
        ∫ y in x..b, (lam₀ / c₀) * Real.exp (-(lam₀ / c₀) * (y - x)) *
          telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 y := by
  let t₀ : ℝ := (b - x) / c₀
  have ht₀ : 0 ≤ t₀ := div_nonneg (sub_nonneg.mpr hx.2) hc₀.le
  have hae : Set.indicator {ω | canonicalTelegraphExitPos x 0 c₀ c₁ lam₀ lam₁ a b ω = b}
      (fun _ ↦ (1 : ℝ)) =ᵐ[unitExpProb] fun ω ↦
        let s := (ω 0 : ℝ) / lam₀
        if t₀ < s then 1 else if s < t₀ then
          Set.indicator {ω' | canonicalTelegraphExitPos (x + c₀ * s) (0 + 1) c₀ c₁ lam₀ lam₁ a b
            ω' = b} (fun _ ↦ 1) (seqShift ω) else 0 := by
    filter_upwards [ae_shift_pair hab hc₀ hc₁ hlam₀ hlam₁ hx 0] with ω ⟨hne, hlt_fn, hgt_fn⟩
    simp only [telegraphRate_zero, ite_true, telegraphVel_zero] at hne hlt_fn hgt_fn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · change (ω 0 : ℝ) / lam₀ < t₀ at hlt
      dsimp only; split_ifs <;> try linarith
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, show (0 : Fin 2) + 1 = 1 by decide,
        (hlt_fn hlt).1]
    · change t₀ < (ω 0 : ℝ) / lam₀ at hgt
      simp [hgt, Set.indicator_of_mem (show ω ∈ {ω | canonicalTelegraphExitPos x 0 c₀ c₁ lam₀
        lam₁ a b ω = b} from (hgt_fn hgt).1)]
  rw [telegraphExitUpperProb_head_formula (x_next := fun s ↦ x + c₀ * s) hlam₀ ht₀ (by norm_num)
    (by fun_prop) hae, one_mul, show (0 : Fin 2) + 1 = 1 by decide,
    show -(lam₀ * t₀) = -(lam₀ / c₀) * (b - x) by dsimp only [t₀]; field_simp [hc₀.ne'],
    integral_exp_kernel_right_subst hc₀ hx.2]

/-- Coupled renewal integral equation for `u₁` on `x ∈ [a, b]`. -/
theorem telegraphExitUpperProb_one_eq_integral {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 x =
      ∫ y in a..x, (lam₁ / c₁) * Real.exp (-(lam₁ / c₁) * (x - y)) *
        telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 y := by
  let t₁ : ℝ := (x - a) / c₁
  have ht₁ : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hx.1) hc₁.le
  have hae : Set.indicator {ω | canonicalTelegraphExitPos x 1 c₀ c₁ lam₀ lam₁ a b ω = b}
      (fun _ ↦ (1 : ℝ)) =ᵐ[unitExpProb] fun ω ↦
        let s := (ω 0 : ℝ) / lam₁
        if t₁ < s then 0 else if s < t₁ then
          Set.indicator {ω' | canonicalTelegraphExitPos (x - c₁ * s) (1 + 1) c₀ c₁ lam₀ lam₁ a b
            ω' = b} (fun _ ↦ 1) (seqShift ω) else 0 := by
    filter_upwards [ae_shift_pair hab hc₀ hc₁ hlam₀ hlam₁ hx 1] with ω ⟨hne, hlt_fn, hgt_fn⟩
    simp only [telegraphRate_one, one_ne_zero, ite_false, telegraphVel_one, neg_mul,
      ← sub_eq_add_neg] at hne hlt_fn hgt_fn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · change (ω 0 : ℝ) / lam₁ < t₁ at hlt
      dsimp only; split_ifs <;> try linarith
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, show (1 : Fin 2) + 1 = 0 by decide,
        (hlt_fn hlt).1]
    · change t₁ < (ω 0 : ℝ) / lam₁ at hgt
      have hne_b : canonicalTelegraphExitPos x 1 c₀ c₁ lam₀ lam₁ a b ω ≠ b := by
        rw [(hgt_fn hgt).1]; exact hab.ne
      simp [hgt, Set.indicator_of_notMem (show ω ∉ {ω | canonicalTelegraphExitPos x 1 c₀ c₁
        lam₀ lam₁ a b ω = b} from hne_b)]
  rw [telegraphExitUpperProb_head_formula (x_next := fun s ↦ x - c₁ * s) hlam₁ ht₁ (by norm_num)
    (by fun_prop) hae, zero_mul, zero_add, show (1 : Fin 2) + 1 = 0 by decide,
    integral_exp_kernel_left_subst hc₁ hx.1]

private lemma telegraphMeanExitTime_head_formula {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    {j₀ : Fin 2} {x lam t_b : ℝ} {x_next : ℝ → ℝ} (hlam : 0 < lam) (ht_b : 0 ≤ t_b)
    (hm_next : Measurable x_next) (hy_mem : ∀ s, 0 ≤ s → s < t_b → x_next s ∈ Set.Icc a b)
    (hae_eq : (fun ω ↦ (((canonicalTelegraphExitTime x j₀ c₀ c₁ lam₀ lam₁ a b ω).untopD
      0 : ℝ≥0) : ℝ)) =ᵐ[unitExpProb] fun ω ↦
        let s := (ω 0 : ℝ) / lam
        if t_b < s then t_b else if s < t_b then
          s + (((canonicalTelegraphExitTime (x_next s) (j₀ + 1) c₀ c₁ lam₀ lam₁ a b
            (seqShift ω)).untopD 0 : ℝ≥0) : ℝ) else 0) :
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j₀ x =
      (1 - Real.exp (-(lam * t_b))) / lam +
        ∫ s in Set.Ioo (0 : ℝ) t_b, (lam * Real.exp (-(lam * s))) *
          telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s) := by
  obtain ⟨M₀, hM₀, hbound⟩ :=
    integrable_canonicalTelegraphExitTime_and_uniform_bound hab hc₀ hc₁ hlam₀ hlam₁
  let H : ℝ → UnitExpSpace → ℝ := fun s ω' ↦ if t_b < s then t_b else if s < t_b then
    s + (((canonicalTelegraphExitTime (x_next s) (j₀ + 1) c₀ c₁ lam₀ lam₁ a b ω').untopD
      0 : ℝ≥0) : ℝ) else 0
  have hτ_meas : Measurable (fun p : ℝ × UnitExpSpace ↦
      (((canonicalTelegraphExitTime (x_next p.1) (j₀ + 1) c₀ c₁ lam₀ lam₁ a b p.2).untopD
        0 : ℝ≥0) : ℝ)) :=
    (((measurable_canonicalTelegraphExitTime_uncurry (j₀ + 1) c₀ c₁ lam₀ lam₁ a b).comp
      ((hm_next.comp measurable_fst).prodMk measurable_snd)).untopD 0).coe_nnreal_real
  have hH_meas_r : Measurable (fun p : ℝ × UnitExpSpace ↦ H p.1 p.2) :=
    Measurable.ite (measurableSet_lt measurable_const measurable_fst) measurable_const
      (Measurable.ite (measurableSet_lt measurable_fst measurable_const)
        (measurable_fst.add hτ_meas) measurable_const)
  have hH_meas : Measurable (fun p : ℝ≥0 × UnitExpSpace ↦ H ((p.1 : ℝ) / lam) p.2) :=
    hH_meas_r.comp (((measurable_fst.coe_nnreal_real).div_const lam).prodMk measurable_snd)
  have hrow : ∀ s : ℝ, 0 ≤ s → Integrable (fun ω' ↦ H s ω') unitExpProb ∧
      |∫ ω', H s ω' ∂unitExpProb| ≤ s + (t_b + M₀) ∧
      ∫ ω', ‖H s ω'‖ ∂unitExpProb ≤ s + (t_b + M₀) := by
    intro s hs_nn
    rcases lt_trichotomy s t_b with hlt | h_eq | hgt
    · have hy := hy_mem s hs_nn hlt
      have hint_y := (hbound (j₀ + 1) (x_next s) hy).1
      have hH_eq : ∀ ω', H s ω' = s + (((canonicalTelegraphExitTime (x_next s) (j₀ + 1) c₀ c₁ lam₀
          lam₁ a b ω').untopD 0 : ℝ≥0) : ℝ) := fun ω' ↦ by
        dsimp only [H]; split_ifs <;> first | exact absurd ‹_› hlt.not_gt | rfl
      refine ⟨(funext hH_eq) ▸ (integrable_const s).add hint_y, ?_⟩
      have h_int : ∫ ω', H s ω' ∂unitExpProb =
          s + telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s) := by
        simp_rw [hH_eq]
        rw [integral_add (integrable_const s) hint_y, integral_const, smul_eq_mul,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, telegraphMeanExitTime_def]
      have hle : s + telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s) ≤
          s + (t_b + M₀) := by linarith [(hbound (j₀ + 1) (x_next s) hy).2]
      have hnn : 0 ≤ s + telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s) :=
        add_nonneg hs_nn (telegraphMeanExitTime_nonneg _ _ _ _ _ _ _ _)
      refine ⟨by rw [h_int, abs_of_nonneg hnn]; exact hle, ?_⟩
      simp_rw [hH_eq, Real.norm_of_nonneg (add_nonneg hs_nn (NNReal.coe_nonneg _))]
      rw [integral_add (integrable_const s) hint_y, integral_const, smul_eq_mul,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_mul, ← telegraphMeanExitTime_def]
      exact hle
    · have hH0 : ∀ ω', H s ω' = 0 := fun ω' ↦ by
        dsimp only [H]; split_ifs <;> linarith
      simp_rw [hH0]
      refine ⟨integrable_zero _ _ _, ?_, ?_⟩ <;> simp <;> linarith
    · have hHc : ∀ ω', H s ω' = t_b := fun ω' ↦ ite_eq_left hgt
      simp_rw [hHc]; refine ⟨integrable_const t_b, ?_, ?_⟩
      · rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
          one_mul, abs_of_nonneg ht_b]; linarith
      · rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
          one_mul, Real.norm_of_nonneg ht_b]; linarith
  have hH_int : Integrable (fun p : ℝ≥0 × UnitExpSpace ↦ H ((p.1 : ℝ) / lam) p.2)
      ((TauCeti.Probability.nnrealExpMeasure 1).prod unitExpProb) := by
    have : IsProbabilityMeasure (TauCeti.Probability.nnrealExpMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_nnrealExpMeasure one_pos
    rw [integrable_prod_iff hH_meas.aestronglyMeasurable]
    have hid1 : Integrable (fun u : ℝ≥0 ↦ (u : ℝ) / lam)
        (TauCeti.Probability.nnrealExpMeasure 1) := by
      have hmap := (hasLaw_nnrealExp_div hlam).map_eq
      have hpow : Integrable (fun y : ℝ ↦ y) (expMeasure lam) := by
        simpa using TauCeti.Probability.integrable_pow_expMeasure hlam 1
      rw [← hmap] at hpow
      exact (integrable_map_measure measurable_id.aestronglyMeasurable
        (((measurable_coe_nnreal_real).div_const lam).aemeasurable)).mp hpow
    have hmeas_norm : AEStronglyMeasurable (fun u : ℝ≥0 ↦ ∫ ω', ‖H ((u : ℝ) / lam) ω'‖ ∂unitExpProb)
        (TauCeti.Probability.nnrealExpMeasure 1) :=
      (hH_meas.norm.stronglyMeasurable.integral_prod_right' (ν := unitExpProb)).aestronglyMeasurable
    refine ⟨Eventually.of_forall fun u ↦ (hrow ((u : ℝ) / lam)
        (div_nonneg (NNReal.coe_nonneg u) hlam.le)).1,
      (hid1.add (integrable_const (t_b + M₀))).mono' hmeas_norm (Eventually.of_forall fun u ↦ ?_)⟩
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
    exact (hrow ((u : ℝ) / lam) (div_nonneg (NNReal.coe_nonneg u) hlam.le)).2.2
  have hI : IntegrableOn (fun s ↦ (lam * Real.exp (-(lam * s))) * ∫ ω', H s ω' ∂unitExpProb)
      (Set.Ioi (0 : ℝ)) := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (lam * Real.exp (-(lam * s))) * (s + (t_b + M₀)))
        (Set.Ioi (0 : ℝ)) := by
      have h1 : IntegrableOn (fun s : ℝ ↦ (lam * Real.exp (-(lam * s))) * s) (Set.Ioi 0) :=
        (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hlam
          (fun s : ℝ ↦ s)).mp (by simpa using TauCeti.Probability.integrable_pow_expMeasure hlam 1)
      have h2 : IntegrableOn (fun s : ℝ ↦ (lam * Real.exp (-(lam * s))) * (t_b + M₀))
          (Set.Ioi 0) := (integrableOn_exp_mul_Ioi hlam le_rfl).mul_const _
      convert h1.add h2 using 1; ext s; dsimp only [Pi.add_apply]; ring
    have hm_exp : AEStronglyMeasurable (fun s : ℝ ↦ lam * Real.exp (-(lam * s)))
        (volume.restrict (Set.Ioi 0)) :=
      (by fun_prop : Continuous fun s : ℝ ↦ lam * Real.exp (-(lam * s))).aestronglyMeasurable
    have hm_int : AEStronglyMeasurable (fun s : ℝ ↦ ∫ ω', H s ω' ∂unitExpProb)
        (volume.restrict (Set.Ioi 0)) :=
      (hH_meas_r.stronglyMeasurable.integral_prod_right' (ν := unitExpProb)).aestronglyMeasurable
    refine hdom.mono' (hm_exp.mul hm_int) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hrow s hs.le).2.1 (by positivity)
  have hsplit := integral_unitExpProb_head_split (c_tail := t_b)
    (φ := fun s ↦ s + telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s))
    hlam ht_b hae_eq hH_int (fun s (hs : t_b < s) ↦ by simp [H, hs])
    (fun s hs ↦ by
      have hH_eq : ∀ ω', H s ω' = s + (((canonicalTelegraphExitTime (x_next s) (j₀ + 1) c₀ c₁ lam₀
          lam₁ a b ω').untopD 0 : ℝ≥0) : ℝ) := fun ω' ↦ by
        dsimp only [H]
        split_ifs <;> first | exact absurd ‹_› hs.2.not_gt | rfl | exact absurd hs.2 ‹_›
      simp_rw [hH_eq]
      rw [integral_add (integrable_const s) (hbound (j₀ + 1) (x_next s) (hy_mem s hs.1.le hs.2)).1,
        integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
        telegraphMeanExitTime_def]) hI
  have hi1 : IntegrableOn (fun s : ℝ ↦ (lam * Real.exp (-(lam * s))) * s) (Set.Ioo 0 t_b) :=
    (by fun_prop : Continuous fun s : ℝ ↦
      (lam * Real.exp (-(lam * s))) * s).continuousOn.integrableOn_Icc.mono_set
        Set.Ioo_subset_Icc_self
  have hi2 : IntegrableOn (fun s : ℝ ↦ (lam * Real.exp (-(lam * s))) *
      telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s)) (Set.Ioo 0 t_b) := by
    refine ((integrableOn_exp_mul_Ioi hlam le_rfl).mono_set Set.Ioo_subset_Ioi_self |>.mul_const
      M₀).mono'
      (((by fun_prop : Continuous fun s : ℝ ↦ lam * Real.exp (-(lam * s))).aestronglyMeasurable).mul
        ((measurable_telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ (j₀ + 1)).comp
          hm_next).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
      abs_of_nonneg (telegraphMeanExitTime_nonneg _ _ _ _ _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (hbound (j₀ + 1) (x_next s) (hy_mem s hs.1.le hs.2)).2
      (by positivity)
  rw [telegraphMeanExitTime_def, hsplit]
  have hadd_i : ∫ s in Set.Ioo 0 t_b, (lam * Real.exp (-(lam * s))) *
      (s + telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s)) =
      (∫ s in Set.Ioo 0 t_b, s * (lam * Real.exp (-(lam * s)))) +
      ∫ s in Set.Ioo 0 t_b, (lam * Real.exp (-(lam * s))) *
        telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ (j₀ + 1) (x_next s) := by
    simp_rw [mul_add]; rw [integral_add hi1 hi2]; congr 1
    exact setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ mul_comm _ _
  rw [hadd_i, ← add_assoc, integral_mul_exp_Ioo hlam ht_b]
  ring

/-- Coupled renewal integral equation for `h₀` on `x ∈ [a, b]`. -/
theorem telegraphMeanExitTime_zero_eq_integral {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 x =
      (1 - Real.exp (-(lam₀ / c₀) * (b - x))) / lam₀ +
        ∫ y in x..b, (lam₀ / c₀) * Real.exp (-(lam₀ / c₀) * (y - x)) *
          telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 y := by
  let t₀ : ℝ := (b - x) / c₀
  have ht₀ : 0 ≤ t₀ := div_nonneg (sub_nonneg.mpr hx.2) hc₀.le
  have hae : (fun ω ↦ (((canonicalTelegraphExitTime x 0 c₀ c₁ lam₀ lam₁ a b ω).untopD
      0 : ℝ≥0) : ℝ)) =ᵐ[unitExpProb] fun ω ↦
        let s := (ω 0 : ℝ) / lam₀
        if t₀ < s then t₀ else if s < t₀ then
          s + (((canonicalTelegraphExitTime (x + c₀ * s) (0 + 1) c₀ c₁ lam₀ lam₁ a b
            (seqShift ω)).untopD 0 : ℝ≥0) : ℝ) else 0 := by
    filter_upwards [ae_shift_pair hab hc₀ hc₁ hlam₀ hlam₁ hx 0] with ω ⟨hne, hlt_fn, hgt_fn⟩
    simp only [telegraphRate_zero, ite_true, telegraphVel_zero] at hne hlt_fn hgt_fn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · change (ω 0 : ℝ) / lam₀ < t₀ at hlt
      dsimp only; split_ifs <;> first | exact (hlt_fn hlt).2 | linarith
    · change t₀ < (ω 0 : ℝ) / lam₀ at hgt
      dsimp only; split_ifs; exact (hgt_fn hgt).2
  rw [telegraphMeanExitTime_head_formula (x_next := fun s ↦ x + c₀ * s)
    hab hc₀ hc₁ hlam₀ hlam₁ hlam₀ ht₀ (by fun_prop)
    (fun s hs1 hs2 ↦ ⟨by linarith [hx.1, mul_nonneg hc₀.le hs1],
      by linarith [(lt_div_iff₀ hc₀).mp hs2]⟩) hae,
    show (0 : Fin 2) + 1 = 1 by decide,
    show -(lam₀ * t₀) = -(lam₀ / c₀) * (b - x) by dsimp only [t₀]; field_simp [hc₀.ne'],
    integral_exp_kernel_right_subst hc₀ hx.2]

/-- Coupled renewal integral equation for `h₁` on `x ∈ [a, b]`. -/
theorem telegraphMeanExitTime_one_eq_integral {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    {x : ℝ} (hx : x ∈ Set.Icc a b) :
    telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 x =
      (1 - Real.exp (-(lam₁ / c₁) * (x - a))) / lam₁ +
        ∫ y in a..x, (lam₁ / c₁) * Real.exp (-(lam₁ / c₁) * (x - y)) *
          telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 y := by
  let t₁ : ℝ := (x - a) / c₁
  have ht₁ : 0 ≤ t₁ := div_nonneg (sub_nonneg.mpr hx.1) hc₁.le
  have hae : (fun ω ↦ (((canonicalTelegraphExitTime x 1 c₀ c₁ lam₀ lam₁ a b ω).untopD
      0 : ℝ≥0) : ℝ)) =ᵐ[unitExpProb] fun ω ↦
        let s := (ω 0 : ℝ) / lam₁
        if t₁ < s then t₁ else if s < t₁ then
          s + (((canonicalTelegraphExitTime (x - c₁ * s) (1 + 1) c₀ c₁ lam₀ lam₁ a b
            (seqShift ω)).untopD 0 : ℝ≥0) : ℝ) else 0 := by
    filter_upwards [ae_shift_pair hab hc₀ hc₁ hlam₀ hlam₁ hx 1] with ω ⟨hne, hlt_fn, hgt_fn⟩
    simp only [telegraphRate_one, one_ne_zero, ite_false, telegraphVel_one, neg_mul,
      ← sub_eq_add_neg] at hne hlt_fn hgt_fn
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · change (ω 0 : ℝ) / lam₁ < t₁ at hlt
      dsimp only; split_ifs <;> first | exact (hlt_fn hlt).2 | linarith
    · change t₁ < (ω 0 : ℝ) / lam₁ at hgt
      dsimp only; split_ifs; exact (hgt_fn hgt).2
  rw [telegraphMeanExitTime_head_formula (x_next := fun s ↦ x - c₁ * s)
    hab hc₀ hc₁ hlam₀ hlam₁ hlam₁ ht₁ (by fun_prop)
    (fun s hs1 hs2 ↦ ⟨by linarith [(lt_div_iff₀ hc₁).mp hs2],
      by linarith [hx.2, mul_nonneg hc₁.le hs1]⟩) hae,
    show (1 : Fin 2) + 1 = 0 by decide,
    show -(lam₁ * t₁) = -(lam₁ / c₁) * (x - a) by dsimp only [t₁]; field_simp [hc₁.ne'],
    integral_exp_kernel_left_subst hc₁ hx.1]

/-- Continuity of `x ↦ telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀ x` on `[a, b]`. -/
theorem continuousOn_telegraphExitUpperProb {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (j₀ : Fin 2) :
    ContinuousOn (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j₀) (Set.Icc a b) := by
  have hint : ∀ j : Fin 2, IntegrableOn (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j)
      (Set.Icc a b) := fun j ↦
    IntegrableOn.of_bound measure_Icc_lt_top
      (measurable_telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ j).aestronglyMeasurable 1
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (telegraphExitUpperProb_nonneg _ _ _ _ _ _ _ _)]
        exact telegraphExitUpperProb_le_one _ _ _ _ _ _ _ _)
  fin_cases j₀
  · have hc : ContinuousOn (fun x ↦ Real.exp (-(lam₀ / c₀) * (b - x)) + ∫ y in x..b,
        ((lam₀ / c₀) * Real.exp (-(lam₀ / c₀) * (y - x))) •
          telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 y) (Set.Icc a b) :=
      (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(lam₀ / c₀) * (b - x))).continuousOn.add
        (continuousOn_expKernelRight (hint 1))
    refine hc.congr fun x hx ↦ ?_
    simpa [smul_eq_mul] using
      (telegraphExitUpperProb_zero_eq_integral hab hc₀ hc₁ hlam₀ hlam₁ hx)
  · have hc : ContinuousOn (fun x ↦ ∫ y in a..x,
        ((lam₁ / c₁) * Real.exp (-(lam₁ / c₁) * (x - y))) •
          telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 y) (Set.Icc a b) :=
      continuousOn_expKernelLeft (hint 0)
    refine hc.congr fun x hx ↦ ?_
    simpa [smul_eq_mul] using
      (telegraphExitUpperProb_one_eq_integral hab hc₀ hc₁ hlam₀ hlam₁ hx)

/-- Continuity of `x ↦ telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j₀ x` on `[a, b]`. -/
theorem continuousOn_telegraphMeanExitTime {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁) (j₀ : Fin 2) :
    ContinuousOn (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j₀) (Set.Icc a b) := by
  obtain ⟨M₀, _, hbound⟩ :=
    integrable_canonicalTelegraphExitTime_and_uniform_bound hab hc₀ hc₁ hlam₀ hlam₁
  have hint : ∀ j : Fin 2, IntegrableOn (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j)
      (Set.Icc a b) := fun j ↦
    IntegrableOn.of_bound measure_Icc_lt_top
      (measurable_telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ j).aestronglyMeasurable M₀
      (ae_restrict_of_forall_mem measurableSet_Icc fun y hy ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (telegraphMeanExitTime_nonneg _ _ _ _ _ _ _ _)]
        exact (hbound j y hy).2)
  fin_cases j₀
  · have hc : ContinuousOn (fun x ↦ (1 - Real.exp (-(lam₀ / c₀) * (b - x))) / lam₀ + ∫ y in x..b,
        ((lam₀ / c₀) * Real.exp (-(lam₀ / c₀) * (y - x))) •
          telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 y) (Set.Icc a b) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        (1 - Real.exp (-(lam₀ / c₀) * (b - x))) / lam₀).continuousOn.add
        (continuousOn_expKernelRight (hint 1))
    refine hc.congr fun x hx ↦ ?_
    simpa [smul_eq_mul] using
      (telegraphMeanExitTime_zero_eq_integral hab hc₀ hc₁ hlam₀ hlam₁ hx)
  · have hc : ContinuousOn (fun x ↦ (1 - Real.exp (-(lam₁ / c₁) * (x - a))) / lam₁ + ∫ y in a..x,
        ((lam₁ / c₁) * Real.exp (-(lam₁ / c₁) * (x - y))) •
          telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 y) (Set.Icc a b) :=
      (by fun_prop : Continuous fun x : ℝ ↦
        (1 - Real.exp (-(lam₁ / c₁) * (x - a))) / lam₁).continuousOn.add
        (continuousOn_expKernelLeft (hint 0))
    refine hc.congr fun x hx ↦ ?_
    simpa [smul_eq_mul] using
      (telegraphMeanExitTime_one_eq_integral hab hc₀ hc₁ hlam₀ hlam₁ hx)

/-- Interior ODE for `u₀` on `(a, b)`: `u₀'(x) = (lam₀ / c₀) * (u₀ x - u₁ x)`. -/
theorem hasDerivAt_telegraphExitUpperProb_zero {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0)
      ((lam₀ / c₀) * (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 x -
        telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 x)) x := by
  let k₀ := lam₀ / c₀
  have hcont₁ := continuousOn_telegraphExitUpperProb hab hc₀ hc₁ hlam₀ hlam₁ 1
  have hd_ker := hasDerivAt_expKernelRight (k := k₀) hcont₁ hx
  have hd_exp : HasDerivAt (fun t : ℝ ↦ Real.exp (-k₀ * (b - t))) (k₀ * Real.exp (-k₀ * (b - x)))
      x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -k₀ * (b - t)) k₀ x := by
      simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (-k₀)
    simpa [mul_comm] using hlin.exp
  have heq_nhds : telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 =ᶠ[𝓝 x]
      fun t ↦ Real.exp (-k₀ * (b - t)) + ∫ y in t..b,
        (k₀ * Real.exp (-k₀ * (y - t))) • telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    simpa [k₀, smul_eq_mul, neg_mul] using
      telegraphExitUpperProb_zero_eq_integral hab hc₀ hc₁ hlam₀ hlam₁ ht
  have hu₀_eq := telegraphExitUpperProb_zero_eq_integral hab hc₀ hc₁ hlam₀ hlam₁
    (Set.Ioo_subset_Icc_self hx)
  refine (hd_exp.add hd_ker).congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_
  simp only [smul_eq_mul, k₀, neg_mul] at hu₀_eq ⊢
  rw [hu₀_eq]; ring

/-- Interior ODE for `u₁` on `(a, b)`: `u₁'(x) = (lam₁ / c₁) * (u₀ x - u₁ x)`. -/
theorem hasDerivAt_telegraphExitUpperProb_one {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1)
      ((lam₁ / c₁) * (telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 x -
        telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 x)) x := by
  let k₁ := lam₁ / c₁
  have hcont₀ := continuousOn_telegraphExitUpperProb hab hc₀ hc₁ hlam₀ hlam₁ 0
  have hd_ker := hasDerivAt_expKernelLeft (k := k₁) hcont₀ hx
  have heq_nhds : telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 1 =ᶠ[𝓝 x]
      fun t ↦ ∫ y in a..t,
        (k₁ * Real.exp (-k₁ * (t - y))) • telegraphExitUpperProb a b c₀ c₁ lam₀ lam₁ 0 y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    simpa [k₁, smul_eq_mul, neg_mul] using
      telegraphExitUpperProb_one_eq_integral hab hc₀ hc₁ hlam₀ hlam₁ ht
  have hu₁_eq := telegraphExitUpperProb_one_eq_integral hab hc₀ hc₁ hlam₀ hlam₁
    (Set.Ioo_subset_Icc_self hx)
  refine hd_ker.congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_
  simp only [smul_eq_mul, k₁, neg_mul] at hu₁_eq ⊢
  rw [hu₁_eq]; ring

/-- Interior ODE for `h₀` on `(a, b)`: `h₀'(x) = (lam₀ / c₀) * (h₀ x - h₁ x) - 1 / c₀`. -/
theorem hasDerivAt_telegraphMeanExitTime_zero {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0)
      ((lam₀ / c₀) * (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 x -
        telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 x) - 1 / c₀) x := by
  let k₀ := lam₀ / c₀
  have hcont₁ := continuousOn_telegraphMeanExitTime hab hc₀ hc₁ hlam₀ hlam₁ 1
  have hd_ker := hasDerivAt_expKernelRight (k := k₀) hcont₁ hx
  have hd_exp : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-k₀ * (b - t))) / lam₀)
      (-(k₀ * Real.exp (-k₀ * (b - x))) / lam₀) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -k₀ * (b - t)) k₀ x := by
      simpa using ((hasDerivAt_const x b).sub (hasDerivAt_id x)).const_mul (-k₀)
    simpa [mul_comm] using (((hasDerivAt_const x (1 : ℝ)).sub hlin.exp).div_const lam₀)
  have heq_nhds : telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 =ᶠ[𝓝 x]
      fun t ↦ (1 - Real.exp (-k₀ * (b - t))) / lam₀ + ∫ y in t..b,
        (k₀ * Real.exp (-k₀ * (y - t))) • telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    simpa [k₀, smul_eq_mul, neg_mul] using
      telegraphMeanExitTime_zero_eq_integral hab hc₀ hc₁ hlam₀ hlam₁ ht
  have hh₀_eq := telegraphMeanExitTime_zero_eq_integral hab hc₀ hc₁ hlam₀ hlam₁
    (Set.Ioo_subset_Icc_self hx)
  refine (hd_exp.add hd_ker).congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_
  simp only [smul_eq_mul, k₀, neg_mul] at hh₀_eq ⊢
  rw [hh₀_eq]; field_simp [hc₀.ne', hlam₀.ne']; ring

/-- Interior ODE for `h₁` on `(a, b)`: `h₁'(x) = (lam₁ / c₁) * (h₀ x - h₁ x) + 1 / c₁`. -/
theorem hasDerivAt_telegraphMeanExitTime_one {a b c₀ c₁ lam₀ lam₁ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hlam₀ : 0 < lam₀) (hlam₁ : 0 < lam₁)
    {x : ℝ} (hx : x ∈ Set.Ioo a b) :
    HasDerivAt (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1)
      ((lam₁ / c₁) * (telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 x -
        telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 x) + 1 / c₁) x := by
  let k₁ := lam₁ / c₁
  have hcont₀ := continuousOn_telegraphMeanExitTime hab hc₀ hc₁ hlam₀ hlam₁ 0
  have hd_ker := hasDerivAt_expKernelLeft (k := k₁) hcont₀ hx
  have hd_exp : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-k₁ * (t - a))) / lam₁)
      ((k₁ * Real.exp (-k₁ * (x - a))) / lam₁) x := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -k₁ * (t - a)) (-k₁) x := by
      simpa using ((hasDerivAt_id x).sub_const a).const_mul (-k₁)
    simpa [mul_comm] using (((hasDerivAt_const x (1 : ℝ)).sub hlin.exp).div_const lam₁)
  have heq_nhds : telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 1 =ᶠ[𝓝 x]
      fun t ↦ (1 - Real.exp (-k₁ * (t - a))) / lam₁ + ∫ y in a..t,
        (k₁ * Real.exp (-k₁ * (t - y))) • telegraphMeanExitTime a b c₀ c₁ lam₀ lam₁ 0 y := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with t ht
    simpa [k₁, smul_eq_mul, neg_mul] using
      telegraphMeanExitTime_one_eq_integral hab hc₀ hc₁ hlam₀ hlam₁ ht
  have hh₁_eq := telegraphMeanExitTime_one_eq_integral hab hc₀ hc₁ hlam₀ hlam₁
    (Set.Ioo_subset_Icc_self hx)
  refine (hd_exp.add hd_ker).congr_of_eventuallyEq heq_nhds |>.congr_deriv ?_
  simp only [smul_eq_mul, k₁, neg_mul] at hh₁_eq ⊢
  rw [hh₁_eq]; field_simp [hc₁.ne', hlam₁.ne']; ring

end TelegraphRenewalAndODEs

end Papers.arxiv_2605_05430

end
