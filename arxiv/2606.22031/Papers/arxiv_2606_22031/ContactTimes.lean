module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renan J.S. Isneri, Piero Montecchiari,
   "Prescribed–energy connecting orbits for quasilinear conservative systems", arXiv:2606.22031,
   https://arxiv.org/abs/2606.22031, DOI: https://doi.org/10.1016/j.jde.2026.114667. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22031.Minimization

import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Normalized Minimal Set, Contact Times, and Weak Euler–Lagrange Equation

Section 3.2 of `Piero-Renan_2026_.tex`: `normalizedMinimizerSet`, contact times `contactLeft` /
`contactRight`, concentration bounds, contact
properties, and the weak Euler–Lagrange equation on `(α_q, ω_q)`.

## Main declarations

* `Papers.arxiv_2606_22031.normalizedMinimizerSet`,
  `Papers.arxiv_2606_22031.nonempty_normalizedMinimizerSet`,
  `Papers.arxiv_2606_22031.exists_translate_mem_normalizedMinimizerSet`.
* `Papers.arxiv_2606_22031.contactLeft`, `Papers.arxiv_2606_22031.contactRight`,
  `Papers.arxiv_2606_22031.exists_concentration_contact_bounds`.
* `Papers.arxiv_2606_22031.contactLeft_lt_contactRight`,
  `Papers.arxiv_2606_22031.contactLeft_lt_zero`, `Papers.arxiv_2606_22031.zero_lt_contactRight`,
  `Papers.arxiv_2606_22031.mem_vcMinus_of_contactLeft_coe`,
  `Papers.arxiv_2606_22031.mem_vcPlus_of_contactRight_coe`,
  `Papers.arxiv_2606_22031.eq_const_of_le_contactLeft`,
  `Papers.arxiv_2606_22031.eq_const_of_contactRight_le`,
  `Papers.arxiv_2606_22031.lt_potential_on_openInterval_contact`,
  `Papers.arxiv_2606_22031.actionFun_eq_actionOn_contact`,
  `Papers.arxiv_2606_22031.actionOn_contact_eq_minAction`,
  `Papers.arxiv_2606_22031.tendsto_infDist_rightAt_contactLeft`,
  `Papers.arxiv_2606_22031.tendsto_infDist_leftAt_contactRight`.
* `Papers.arxiv_2606_22031.isWeakEulerLagrangeOn_contact`.

## Source correspondence

* `\label{l7}`, `\label{19}`:
  Section 3.2.

## Formalization Notes

None.
-/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology TopologicalSpace intervalIntegral
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2606_22031

/-! ### Normalized minimal set and translation invariance -/

section NormalizedMinimizerSet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Normalized minimal set `M_c` of admissible minimizers bounded in `L^∞` by `R` and
normalized at `t = 0` so that `infDist (q 0) (sublevel V c) ≥ setDist VcMinus VcPlus / 8`. -/
def normalizedMinimizerSet (ϕ : ℝ → ℝ) (V : E → ℝ) (c R : ℝ) (VcMinus VcPlus : Set E) :
    Set (ℝ → E) :=
  {q ∈ admissibleSet ϕ V c VcMinus VcPlus |
    setDist VcMinus VcPlus / 8 ≤ Metric.infDist (q 0) (sublevel V c) ∧
      actionFun ϕ V c q = minAction ϕ V c VcMinus VcPlus ∧ ∀ t : ℝ, ‖q t‖ ≤ R}

theorem normalizedMinimizerSet_def (ϕ : ℝ → ℝ) (V : E → ℝ) (c R : ℝ) (VcMinus VcPlus : Set E) :
    normalizedMinimizerSet ϕ V c R VcMinus VcPlus = {q ∈ admissibleSet ϕ V c VcMinus VcPlus |
      setDist VcMinus VcPlus / 8 ≤ Metric.infDist (q 0) (sublevel V c) ∧
        actionFun ϕ V c q = minAction ϕ V c VcMinus VcPlus ∧ ∀ t : ℝ, ‖q t‖ ≤ R} := rfl

@[simp, grind =]
theorem mem_normalizedMinimizerSet_iff {ϕ : ℝ → ℝ} {V : E → ℝ} {c R : ℝ} {VcMinus VcPlus : Set E}
    {q : ℝ → E} : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus ↔
      q ∈ admissibleSet ϕ V c VcMinus VcPlus ∧
        setDist VcMinus VcPlus / 8 ≤ Metric.infDist (q 0) (sublevel V c) ∧
          actionFun ϕ V c q = minAction ϕ V c VcMinus VcPlus ∧ ∀ t : ℝ, ‖q t‖ ≤ R := Iff.rfl

/-- Every admissible curve crosses out to distance at least `setDist VcMinus VcPlus / 8` from
`sublevel V c` at some time `τ : ℝ`. -/
theorem exists_infDist_sublevel_ge_of_mem_admissibleSet {ϕ : ℝ → ℝ} {V : E → ℝ} {c : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
    (hq : q ∈ admissibleSet ϕ V c VcMinus VcPlus) :
    ∃ τ : ℝ, setDist VcMinus VcPlus / 8 ≤ Metric.infDist (q τ) (sublevel V c) := by
  let ρ₀ := setDist VcMinus VcPlus; have hρ₀ : 0 < ρ₀ := hsep.setDist_pos
  have hfreq := mem_admissibleSet_iff_frequently.1 hq
  obtain ⟨s, hs⟩ := (hfreq.2.1 (ρ₀ / 8) (by positivity)).exists
  obtain ⟨t, _, ht⟩ := frequently_atTop.1 (hfreq.2.2 (ρ₀ / 4) (by positivity)) (s + 1)
  have htm : ρ₀ / 2 ≤ Metric.infDist (q t) VcMinus := by
    linarith [setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (q t)]
  obtain ⟨τ, _, _, _, _, hτ_eq, _⟩ := exists_crossing_up_Icc (by linarith : s ≤ t)
    ((Metric.continuous_infDist_pt VcMinus).comp
      (mem_admissibleSet_iff.1 hq).1.1.continuous).continuousOn hs.le htm
    (by linarith : ρ₀ / 8 < ρ₀ / 2)
  have htri := setDist_le_infDist_add_infDist hsep.nonempty_left hsep.nonempty_right (q τ)
  have hτ' : Metric.infDist (q τ) VcMinus = setDist VcMinus VcPlus / 8 := hτ_eq
  refine ⟨τ, ?_⟩; rw [hsep.infDist_sublevel_eq_min]; exact le_min hτ'.ge (by linarith)

/-- Translation normalization: every bounded minimizer in `admissibleSet` admits a time shift in
`normalizedMinimizerSet`. -/
theorem exists_translate_mem_normalizedMinimizerSet {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} {c R : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
    (hq : q ∈ admissibleSet ϕ V c VcMinus VcPlus)
    (hact : actionFun ϕ V c q = minAction ϕ V c VcMinus VcPlus) (hbdd : ∀ t : ℝ, ‖q t‖ ≤ R) :
    ∃ τ : ℝ, (fun t ↦ q (t + τ)) ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus := by
  obtain ⟨τ, hτ⟩ := exists_infDist_sublevel_ge_of_mem_admissibleSet hsep hq
  exact ⟨τ, mem_normalizedMinimizerSet_iff.2 ⟨admissibleSet_translate hϕ hq τ,
    by simpa using hτ, by rwa [actionFun_translate], fun t ↦ hbdd (t + τ)⟩⟩

end NormalizedMinimizerSet

/-- Existence of a normalized minimizer in `normalizedMinimizerSet`. -/
theorem nonempty_normalizedMinimizerSet {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : Continuous V) {c R : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    (hJ : HasBoundedMinimization (actionFun ϕ V c) (admissibleSet ϕ V c VcMinus VcPlus) R) :
    (normalizedMinimizerSet ϕ V c R VcMinus VcPlus).Nonempty := by
  obtain ⟨q₀, hq₀, hact, hdist, hbdd⟩ := exists_minimizer_admissibleSet hϕ hV hsep hJ
  exact ⟨q₀, mem_normalizedMinimizerSet_iff.2 ⟨hq₀, hdist, hact, hbdd⟩⟩

/-! ### Contact times and concentration bounds -/

section ContactTimes

/-- Left contact time `α_q = sup {t : ℝ | q t ∈ VcMinus}` in `EReal`, returning `⊥` when `q`
never enters `VcMinus`. -/
def contactLeft {E : Type*} (q : ℝ → E) (VcMinus : Set E) : EReal :=
  @ite EReal (q ⁻¹' VcMinus).Nonempty (Classical.propDecidable _)
    ((sSup (q ⁻¹' VcMinus) : ℝ) : EReal) ⊥

/-- Right contact time `ω_q = inf {t > α_q | q t ∈ VcPlus}` in `EReal`, returning `⊤` when
`q` never enters `VcPlus` after `α_q`. -/
def contactRight {E : Type*} (q : ℝ → E) (VcMinus VcPlus : Set E) : EReal :=
  @ite EReal {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus}.Nonempty
    (Classical.propDecidable _)
    ((sInf {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus} : ℝ) : EReal) ⊤

theorem contactLeft_def {E : Type*} (q : ℝ → E) (VcMinus : Set E) : contactLeft q VcMinus =
    @ite EReal (q ⁻¹' VcMinus).Nonempty (Classical.propDecidable _)
      ((sSup (q ⁻¹' VcMinus) : ℝ) : EReal) ⊥ := rfl

theorem contactRight_def {E : Type*} (q : ℝ → E) (VcMinus VcPlus : Set E) :
    contactRight q VcMinus VcPlus = @ite EReal
      {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus}.Nonempty
      (Classical.propDecidable _)
      ((sInf {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus} : ℝ) : EReal) ⊤ := rfl

theorem contactLeft_of_nonempty {E : Type*} {q : ℝ → E} {VcMinus : Set E}
    (h : (q ⁻¹' VcMinus).Nonempty) :
    contactLeft q VcMinus = ((sSup (q ⁻¹' VcMinus) : ℝ) : EReal) := by
  classical
  rw [contactLeft_def]; exact ite_eq_left_iff.2 fun hn ↦ absurd h hn

theorem contactLeft_of_not_nonempty {E : Type*} {q : ℝ → E} {VcMinus : Set E}
    (h : ¬ (q ⁻¹' VcMinus).Nonempty) : contactLeft q VcMinus = ⊥ := by
  classical
  rw [contactLeft_def]; exact ite_eq_right_iff.2 fun hp ↦ absurd hp h

theorem contactRight_of_nonempty {E : Type*} {q : ℝ → E} {VcMinus VcPlus : Set E}
    (h : {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus}.Nonempty) :
    contactRight q VcMinus VcPlus =
      ((sInf {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus} : ℝ) : EReal) := by
  classical
  rw [contactRight_def]; exact ite_eq_left_iff.2 fun hn ↦ absurd h hn

theorem contactRight_of_not_nonempty {E : Type*} {q : ℝ → E} {VcMinus VcPlus : Set E}
    (h : ¬ {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus}.Nonempty) :
    contactRight q VcMinus VcPlus = ⊤ := by
  classical
  rw [contactRight_def]; exact ite_eq_right_iff.2 fun hp ↦ absurd hp h

theorem contactLeft_lt_top {E : Type*} (q : ℝ → E) (VcMinus : Set E) :
    contactLeft q VcMinus < ⊤ := by
  by_cases h : (q ⁻¹' VcMinus).Nonempty
  · rw [contactLeft_of_nonempty h]; exact EReal.coe_lt_top _
  · rw [contactLeft_of_not_nonempty h]; exact bot_lt_top

theorem contactLeft_ne_top {E : Type*} (q : ℝ → E) (VcMinus : Set E) : contactLeft q VcMinus ≠ ⊤ :=
  (contactLeft_lt_top q VcMinus).ne

theorem bot_lt_contactRight {E : Type*} (q : ℝ → E) (VcMinus VcPlus : Set E) :
    ⊥ < contactRight q VcMinus VcPlus := by
  by_cases h : {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus}.Nonempty
  · rw [contactRight_of_nonempty h]; exact EReal.bot_lt_coe _
  · rw [contactRight_of_not_nonempty h]; exact bot_lt_top

theorem contactRight_ne_bot {E : Type*} (q : ℝ → E) (VcMinus VcPlus : Set E) :
    contactRight q VcMinus VcPlus ≠ ⊥ := (bot_lt_contactRight q VcMinus VcPlus).ne'

@[simp, grind =]
theorem contactLeft_eq_bot_iff {E : Type*} {q : ℝ → E} {VcMinus : Set E} :
    contactLeft q VcMinus = ⊥ ↔ q ⁻¹' VcMinus = ∅ := by
  by_cases h : (q ⁻¹' VcMinus).Nonempty
  · rw [contactLeft_of_nonempty h]; simp [EReal.coe_ne_bot, h.ne_empty]
  · rw [contactLeft_of_not_nonempty h]; simp [Set.not_nonempty_iff_eq_empty.1 h]

@[simp, grind =]
theorem contactRight_eq_top_iff {E : Type*} {q : ℝ → E} {VcMinus VcPlus : Set E} :
    contactRight q VcMinus VcPlus = ⊤ ↔
      {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus} = ∅ := by
  by_cases h : {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus}.Nonempty
  · rw [contactRight_of_nonempty h]; simp [EReal.coe_ne_top, h.ne_empty]
  · rw [contactRight_of_not_nonempty h]; simp [Set.not_nonempty_iff_eq_empty.1 h]

theorem contactLeft_le_of_forall_gt {E : Type*} {q : ℝ → E} {VcMinus : Set E} {L : ℝ}
    (h : ∀ t > L, q t ∉ VcMinus) : contactLeft q VcMinus ≤ (L : EReal) := by
  by_cases hne : (q ⁻¹' VcMinus).Nonempty
  · rw [contactLeft_of_nonempty hne]
    exact EReal.coe_le_coe_iff.2 (csSup_le hne fun t ht ↦ by_contra fun hgt ↦ h t (not_le.1 hgt) ht)
  · rw [contactLeft_of_not_nonempty hne]; exact bot_le

theorem le_contactRight_of_forall_lt {E : Type*} {q : ℝ → E} {VcMinus VcPlus : Set E} {L : ℝ}
    (h : ∀ t < L, q t ∉ VcPlus) : (L : EReal) ≤ contactRight q VcMinus VcPlus := by
  by_cases hne : {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus}.Nonempty
  · rw [contactRight_of_nonempty hne]; exact EReal.coe_le_coe_iff.2
      (le_csInf hne fun t ht ↦ by_contra fun hlt ↦ h t (not_le.1 hlt) ht.2)
  · rw [contactRight_of_not_nonempty hne]; exact le_top

private lemma tail_notMem_of_infDist_lt {E : Type*} [PseudoMetricSpace E]
    {V : E → ℝ} {c : ℝ} {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus)
    {q : ℝ → E} {r L₁ L₂ : ℝ} (hr : r < setDist VcMinus VcPlus)
    (hp : ∀ t > L₁, Metric.infDist (q t) VcPlus < r)
    (hm : ∀ t < L₂, Metric.infDist (q t) VcMinus < r) :
    (∀ t > L₁, q t ∉ VcMinus) ∧ (∀ t < L₂, q t ∉ VcPlus) :=
  ⟨fun t ht hm' ↦ by linarith [setDist_le_infDist_of_mem hm' hsep.nonempty_right, hp t ht],
   fun t ht hp' ↦ by
     have h1 := setDist_le_infDist_of_mem hp' hsep.nonempty_left
     rw [setDist_comm] at h1; linarith [hm t ht]⟩

/-- Contact-time concentration bounds: low-action normalized
curves satisfy `contactLeft ≤ L₀ < ⊤` and `-L₀ ≤ contactRight` (`> ⊥`). -/
theorem exists_concentration_contact_bounds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : Continuous V) {c : ℝ} (R : ℝ)
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus) :
    ∃ ν₀ > 0, ∃ L₀ : ℝ, 0 < L₀ ∧ ∀ q ∈ admissibleSet ϕ V c VcMinus VcPlus,
      setDist VcMinus VcPlus / 8 ≤ Metric.infDist (q 0) (sublevel V c) → (∀ t, ‖q t‖ ≤ R) →
      actionFun ϕ V c q ≤ minAction ϕ V c VcMinus VcPlus + ENNReal.ofReal ν₀ →
      contactLeft q VcMinus ≤ (L₀ : EReal) ∧ contactLeft q VcMinus < ⊤ ∧
        (-L₀ : EReal) ≤ contactRight q VcMinus VcPlus ∧ ⊥ < contactRight q VcMinus VcPlus := by
  obtain ⟨ν₀, hν₀, L₀, hL₀, hconc⟩ := exists_concentration_constants hϕ hV R hsep
  refine ⟨ν₀, hν₀, L₀, hL₀, fun q hq hq0 hbdd hact ↦ ?_⟩
  obtain ⟨hp, hm⟩ := hconc q hq hq0 hbdd hact
  obtain ⟨hnotM, hnotP⟩ := tail_notMem_of_infDist_lt hsep (by linarith [hsep.setDist_pos]) hp hm
  exact ⟨contactLeft_le_of_forall_gt hnotM, contactLeft_lt_top q VcMinus,
    le_contactRight_of_forall_lt hnotP, bot_lt_contactRight q VcMinus VcPlus⟩

end ContactTimes

/-! ### Lemma `\label{l8}`: Properties of contact times for normalized minimizers -/

section ContactProperties

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : Continuous V)
  {c R : ℝ} {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
  (hq : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus)

include hϕ hV hsep hq in
private lemma normalized_tail_notMem :
    (∃ L : ℝ, ∀ t > L, q t ∉ VcMinus) ∧ (∃ L : ℝ, ∀ t < L, q t ∉ VcPlus) := by
  have hm := mem_normalizedMinimizerSet_iff.1 hq
  have hf : actionFun ϕ V c q < ⊤ := hm.2.2.1 ▸ minAction_lt_top hϕ hV hsep
  have hρ := hsep.setDist_pos
  obtain ⟨B, hB⟩ := eventually_atTop.1 ((tendsto_infDist_atTop_zero hϕ hV hsep hm.1 hf
    hm.2.2.2).eventually (Iio_mem_nhds (by positivity : 0 < setDist VcMinus VcPlus / 2)))
  obtain ⟨A, hA⟩ := eventually_atBot.1 ((tendsto_infDist_atBot_zero hϕ hV hsep hm.1 hf
    hm.2.2.2).eventually (Iio_mem_nhds (by positivity : 0 < setDist VcMinus VcPlus / 2)))
  obtain ⟨h1, h2⟩ := tail_notMem_of_infDist_lt hsep (by linarith) (fun t ht ↦ hB t ht.le)
    (fun t ht ↦ hA t ht.le)
  exact ⟨⟨B, h1⟩, ⟨A, h2⟩⟩

include hϕ hV hsep hq in
/-- If `contactLeft q VcMinus = a` is finite for a normalized minimizer `q`, then
`q a ∈ VcMinus`. -/
theorem mem_vcMinus_of_contactLeft_coe {a : ℝ} (ha : contactLeft q VcMinus = (a : EReal)) :
    q a ∈ VcMinus := by
  obtain ⟨⟨L, hL⟩, _⟩ := normalized_tail_notMem hϕ hV hsep hq
  have hne : (q ⁻¹' VcMinus).Nonempty := by
    by_contra he; rw [contactLeft_eq_bot_iff.2 (Set.not_nonempty_iff_eq_empty.1 he)] at ha
    exact EReal.bot_ne_coe _ ha
  rw [contactLeft_of_nonempty hne, EReal.coe_eq_coe_iff] at ha
  exact ha ▸ (hsep.isClosed_left.preimage
    (mem_normalizedMinimizerSet_iff.1 hq).1.1.1.continuous).csSup_mem hne
    ⟨L, fun t ht ↦ by_contra fun hgt ↦ hL t (not_le.1 hgt) ht⟩

include hϕ hV hsep hq in
/-- If `contactRight q VcMinus VcPlus = b` is finite for a normalized minimizer `q`, then
`q b ∈ VcPlus`. -/
theorem mem_vcPlus_of_contactRight_coe {b : ℝ}
    (hb : contactRight q VcMinus VcPlus = (b : EReal)) : q b ∈ VcPlus := by
  let S : Set ℝ := {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus}
  have hne : S.Nonempty := by
    by_contra he; rw [contactRight_eq_top_iff.2 (Set.not_nonempty_iff_eq_empty.1 he)] at hb
    exact EReal.top_ne_coe _ hb
  rw [contactRight_of_nonempty hne, EReal.coe_eq_coe_iff] at hb
  obtain ⟨_, ⟨L, hL⟩⟩ := normalized_tail_notMem hϕ hV hsep hq
  have hbdd : BddBelow S := ⟨L, fun t ht ↦ by_contra fun hlt ↦ hL t (not_le.1 hlt) ht.2⟩
  have hseq : ∀ n : ℕ, ∃ t ∈ S, t < b + (n + 1 : ℝ)⁻¹ := fun n ↦
    exists_lt_of_csInf_lt hne (by rw [hb]; linarith [show (0 : ℝ) < (n + 1 : ℝ)⁻¹ by positivity])
  choose ts hts_mem hts_lt using hseq
  have hadd : Tendsto (fun n : ℕ ↦ b + (n + 1 : ℝ)⁻¹) atTop (𝓝 (b + 0)) := tendsto_const_nhds.add
    (by simpa only [inv_eq_one_div] using tendsto_one_div_add_atTop_nhds_zero_nat)
  exact hsep.isClosed_right.mem_of_tendsto
    ((mem_normalizedMinimizerSet_iff.1 hq).1.1.1.continuous.continuousAt.tendsto.comp
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hadd)
        (fun n ↦ hb ▸ csInf_le hbdd (hts_mem n)) (fun n ↦ (hts_lt n).le)))
    (Eventually.of_forall fun n ↦ (hts_mem n).2)

include hϕ hV hsep hq in
/-- Strict ordering of contact times `contactLeft q VcMinus < contactRight q VcMinus VcPlus`
for normalized minimizers. -/
theorem contactLeft_lt_contactRight : contactLeft q VcMinus < contactRight q VcMinus VcPlus := by
  cases hα : contactLeft q VcMinus using EReal.rec with
  | bot => exact bot_lt_contactRight q VcMinus VcPlus
  | top => exact absurd hα (contactLeft_ne_top q VcMinus)
  | coe a =>
    cases hω : contactRight q VcMinus VcPlus using EReal.rec with
    | bot => exact absurd hω (contactRight_ne_bot q VcMinus VcPlus)
    | top => exact EReal.coe_lt_top a
    | coe b =>
      have hne : {t : ℝ | contactLeft q VcMinus < (t : EReal) ∧ q t ∈ VcPlus}.Nonempty := by
        by_contra he; rw [contactRight_eq_top_iff.2 (Set.not_nonempty_iff_eq_empty.1 he)] at hω
        exact EReal.top_ne_coe _ hω
      have hω' := hω; rw [contactRight_of_nonempty hne, EReal.coe_eq_coe_iff] at hω'
      have hle : a ≤ b := hω' ▸ le_csInf hne fun t ht ↦ (EReal.coe_lt_coe_iff.1 (hα ▸ ht.1)).le
      exact EReal.coe_lt_coe_iff.2 (lt_of_le_of_ne hle fun hab ↦ hsep.disjoint.ne_of_mem
        (mem_vcMinus_of_contactLeft_coe hϕ hV hsep hq hα)
        (hab ▸ mem_vcPlus_of_contactRight_coe hϕ hV hsep hq hω) rfl)

include hϕ hV hsep hq in
/-- Strict potential gap `c < V (q t)` on `openInterval (contactLeft q VcMinus)
(contactRight q VcMinus VcPlus)` (`\label{l8}`(a)). -/
theorem lt_potential_on_openInterval_contact :
    ∀ t ∈ openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus), c < V (q t) := by
  obtain ⟨⟨L₁, hL₁⟩, ⟨L₂, hL₂⟩⟩ := normalized_tail_notMem hϕ hV hsep hq
  intro t ht
  have hnotM : q t ∉ VcMinus := fun hm ↦ ht.1.not_ge (by
    rw [contactLeft_of_nonempty ⟨t, hm⟩]; exact EReal.coe_le_coe_iff.2 (le_csSup
      ⟨L₁, fun s hs ↦ by_contra fun hgt ↦ hL₁ s (not_le.1 hgt) hs⟩ hm))
  have hnotP : q t ∉ VcPlus := fun hp ↦ ht.2.not_ge (by
    rw [contactRight_of_nonempty ⟨t, ht.1, hp⟩]; exact EReal.coe_le_coe_iff.2 (csInf_le
      ⟨L₂, fun s hs ↦ by_contra fun hlt ↦ hL₂ s (not_le.1 hlt) hs.2⟩ ⟨ht.1, hp⟩))
  exact lt_of_not_ge fun hle ↦
    (show q t ∈ VcMinus ∪ VcPlus from hsep.union_eq.symm ▸ (hle : q t ∈ sublevel V c)).elim
      hnotM hnotP

private lemma eq_const_of_actionOn_zero_on_Ioo {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ϕ' : ℝ → ℝ} {ℓ' m' : ℝ} (hϕ' : IsQuasilinearProfile ϕ' ℓ' m') {V' : F → ℝ} {c' : ℝ}
    {I : Set ℝ} (hI : MeasurableSet I) {p : ℝ → F} (hp : p ∈ admissibleClass ϕ' V' c')
    (hzero : actionOn ϕ' V' c' I p = 0) {s t : ℝ} (hst : s ≤ t) (hsub : Ioo s t ⊆ I) :
    p s = p t := by
  rcases eq_or_lt_of_le hst with rfl | hlt; · rfl
  have hmod : ∫⁻ r in I, toYoungFunction (nFunctionOfDensity ϕ') ‖deriv p r‖₊ ∂volume = 0 := by
    rw [actionOn_eq_add_lintegral_of_measurableSet hϕ'.isNFunction hI hp.1 (fun r _ ↦ hp.2 r),
      add_eq_zero] at hzero; exact hzero.1
  have hae : ∀ᵐ r ∂(volume.restrict I), toYoungFunction (nFunctionOfDensity ϕ') ‖deriv p r‖₊ = 0 :=
    (lintegral_eq_zero_iff' (hϕ'.isNFunction.isYoungFunction.measurable.comp_aemeasurable
      hp.1.aestronglyMeasurable_deriv.nnNorm.aemeasurable).restrict).1 hmod
  have hderiv0 : deriv p =ᵐ[volume.restrict (Ioo s t)] 0 := by
    refine (ae_restrict_of_ae_restrict_of_subset hsub hae).mono fun r hr ↦ ?_
    rw [toYoungFunction_apply, coe_nnNorm, ENNReal.ofReal_eq_zero] at hr
    exact norm_eq_zero.1 (hϕ'.isNFunction.eq_zero_iff.1 (le_antisymm hr (hϕ'.isNFunction.nonneg _)))
  have hint : ∫ r in s..t, deriv p r = 0 := by
    rw [intervalIntegral.integral_of_le hlt.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hderiv0]; simp
  have hsub_ftc := hp.1.integral_eq_sub s t; rw [hint] at hsub_ftc
  exact (sub_eq_zero.1 hsub_ftc.symm).symm

/-- Splitting `actionFun` across `(-∞, a)` and `(a, ∞)`. -/
theorem actionFun_eq_add_Iio_Ioi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (ϕ' : ℝ → ℝ) (V' : F → ℝ) (c' a : ℝ) (p : ℝ → F) :
    actionFun ϕ' V' c' p = actionOn ϕ' V' c' (Iio a) p + actionOn ϕ' V' c' (Ioi a) p := by
  have hunion : Iio a ∪ Ioi a =ᵐ[volume] (univ : Set ℝ) := by
    filter_upwards [Measure.ae_ne volume a] with t ht; simp [ht]
  rw [← actionOn_univ, ← actionOn_congr_set hunion, actionOn_union_of_disjoint
    (Set.disjoint_left.2 fun _ h1 h2 ↦ lt_asymm h1 h2) measurableSet_Ioi]

private lemma actionOn_eq_zero_of_const_ae {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ϕ' : ℝ → ℝ} {ℓ' m' : ℝ} (hϕ' : IsQuasilinearProfile ϕ' ℓ' m') {V' : F → ℝ} {c' : ℝ}
    {I : Set ℝ} (hI : MeasurableSet I) {p : ℝ → F} (x₀ : F) (hV₀ : V' x₀ = c')
    (hconst : ∀ t ∈ I, p =ᶠ[𝓝 t] fun _ ↦ x₀) : actionOn ϕ' V' c' I p = 0 := by
  rw [actionOn_def, ← lintegral_zero (μ := (volume : Measure ℝ).restrict I)]
  refine lintegral_congr_ae ((ae_restrict_mem hI).mono fun t ht ↦ ?_)
  have hev := hconst t ht; dsimp only
  rw [hev.deriv_eq, deriv_const', norm_zero, hϕ'.isNFunction.map_zero, hev.eq_of_nhds,
    hV₀, sub_self, add_zero, ENNReal.ofReal_zero]

include hϕ hV hsep hq in
private lemma actionOn_clamp_eq_zero {I₀ I₁ : Set ℝ} {q1 : ℝ → E}
    (hq1_mem : q1 ∈ admissibleSet ϕ V c VcMinus VcPlus)
    (hsplit_q : actionFun ϕ V c q = actionOn ϕ V c I₀ q + actionOn ϕ V c I₁ q)
    (hsplit_q1 : actionFun ϕ V c q1 = actionOn ϕ V c I₀ q1 + actionOn ϕ V c I₁ q1)
    (hzero : actionOn ϕ V c I₀ q1 = 0) (heq : actionOn ϕ V c I₁ q1 = actionOn ϕ V c I₁ q) :
    actionOn ϕ V c I₀ q = 0 := by
  have hmem := mem_normalizedMinimizerSet_iff.1 hq
  have hfin_q : actionFun ϕ V c q < ⊤ := hmem.2.2.1 ▸ minAction_lt_top hϕ hV hsep
  have hle : actionOn ϕ V c I₀ q + actionOn ϕ V c I₁ q ≤ 0 + actionOn ϕ V c I₁ q := by
    rw [zero_add, ← hsplit_q, hmem.2.2.1, ← heq, ← zero_add (actionOn ϕ V c I₁ q1), ← hzero,
      ← hsplit_q1]; exact iInf₂_le q1 hq1_mem
  exact le_antisymm ((ENNReal.add_le_add_iff_right
    ((actionOn_le_actionFun I₁ q).trans_lt hfin_q).ne).1 hle) zero_le

include hϕ hV hsep hq in
private lemma actionOn_Iio_contactLeft_eq_zero {a : ℝ}
    (ha : contactLeft q VcMinus = (a : EReal)) : actionOn ϕ V c (Iio a) q = 0 := by
  have hm := mem_normalizedMinimizerSet_iff.1 hq
  have hqa := mem_vcMinus_of_contactLeft_coe hϕ hV hsep hq ha
  have hVqa : V (q a) = c := le_antisymm (hsep.subset_sublevel_left hqa) (hm.1.1.2 a)
  let q1 : ℝ → E := fun t ↦ if t ≤ a then q a else q t
  have hfin_q : actionFun ϕ V c q < ⊤ := hm.2.2.1 ▸ minAction_lt_top hϕ hV hsep
  have hq1_mem : q1 ∈ admissibleSet ϕ V c VcMinus VcPlus := admissibleSet_tendsto
    ⟨hm.1.1.1.clampLeft hϕ a, fun t ↦ by dsimp [q1]; split_ifs; exacts [hVqa.ge, hm.1.1.2 t]⟩
    (tendsto_const_nhds.congr' <| Filter.Eventually.mono (Iic_mem_atBot a) fun t (ht : t ≤ a) ↦
      by simp [q1, ht, Metric.infDist_zero_of_mem hqa])
    ((tendsto_infDist_atTop_zero hϕ hV hsep hm.1 hfin_q hm.2.2.2).congr' <|
      Filter.Eventually.mono (Ioi_mem_atTop a) fun t (ht : a < t) ↦ by simp [q1, not_le.2 ht])
  refine actionOn_clamp_eq_zero hϕ hV hsep hq hq1_mem (actionFun_eq_add_Iio_Ioi ϕ V c a q)
    (actionFun_eq_add_Iio_Ioi ϕ V c a q1)
    (actionOn_eq_zero_of_const_ae hϕ measurableSet_Iio (q a) hVqa fun t (ht : t < a) ↦
      Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < a) ↦ by simp [q1, hs.le])
    (actionOn_congr_on_ae measurableSet_Ioi (fun t (ht : a < t) ↦ by simp [q1, not_le.2 ht]) <|
      (ae_restrict_mem measurableSet_Ioi).mono fun t (ht : a < t) ↦ by
        have hev : q1 =ᶠ[𝓝 t] q :=
          Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : a < s) ↦ by simp [q1, not_le.2 hs]
        exact hev.deriv_eq)

include hϕ hV hsep hq in
private lemma actionOn_Ioi_contactRight_eq_zero {b : ℝ}
    (hb : contactRight q VcMinus VcPlus = (b : EReal)) : actionOn ϕ V c (Ioi b) q = 0 := by
  have hm := mem_normalizedMinimizerSet_iff.1 hq
  have hqb := mem_vcPlus_of_contactRight_coe hϕ hV hsep hq hb
  have hVqb : V (q b) = c := le_antisymm (hsep.subset_sublevel_right hqb) (hm.1.1.2 b)
  let q1 : ℝ → E := fun t ↦ if t ≤ b then q t else q b
  have hfin_q : actionFun ϕ V c q < ⊤ := hm.2.2.1 ▸ minAction_lt_top hϕ hV hsep
  have hq1_mem : q1 ∈ admissibleSet ϕ V c VcMinus VcPlus := admissibleSet_tendsto
    ⟨hm.1.1.1.clampRight hϕ b, fun t ↦ by dsimp [q1]; split_ifs; exacts [hm.1.1.2 t, hVqb.ge]⟩
    ((tendsto_infDist_atBot_zero hϕ hV hsep hm.1 hfin_q hm.2.2.2).congr' <|
      Filter.Eventually.mono (Iio_mem_atBot b) fun t (ht : t < b) ↦ by simp [q1, ht.le])
    (tendsto_const_nhds.congr' <| Filter.Eventually.mono (Ioi_mem_atTop b) fun t (ht : b < t) ↦
      by simp [q1, not_le.2 ht, Metric.infDist_zero_of_mem hqb])
  refine actionOn_clamp_eq_zero hϕ hV hsep hq (I₀ := Ioi b) (I₁ := Iio b) hq1_mem
    (by rw [actionFun_eq_add_Iio_Ioi ϕ V c b q, add_comm])
    (by rw [actionFun_eq_add_Iio_Ioi ϕ V c b q1, add_comm])
    (actionOn_eq_zero_of_const_ae hϕ measurableSet_Ioi (q b) hVqb fun t (ht : b < t) ↦
      Filter.Eventually.mono (Ioi_mem_nhds ht) fun s (hs : b < s) ↦ by simp [q1, not_le.2 hs])
    (actionOn_congr_on_ae measurableSet_Iio (fun t (ht : t < b) ↦ by simp [q1, ht.le]) <|
      (ae_restrict_mem measurableSet_Iio).mono fun t (ht : t < b) ↦ by
        have hev : q1 =ᶠ[𝓝 t] q :=
          Filter.Eventually.mono (Iio_mem_nhds ht) fun s (hs : s < b) ↦ by simp [q1, hs.le]
        exact hev.deriv_eq)

include hϕ hV hsep hq in
/-- Constancy to the left of a finite left contact time (`\label{l8}`(b)). -/
theorem eq_const_of_le_contactLeft {a : ℝ} (ha : contactLeft q VcMinus = (a : EReal)) {t : ℝ}
    (ht : t ≤ a) : q t = q a :=
  eq_const_of_actionOn_zero_on_Ioo hϕ measurableSet_Iio (mem_normalizedMinimizerSet_iff.1 hq).1.1
    (actionOn_Iio_contactLeft_eq_zero hϕ hV hsep hq ha) ht Ioo_subset_Iio_self

include hϕ hV hsep hq in
/-- Constancy to the right of a finite right contact time (`\label{l8}`(c)). -/
theorem eq_const_of_contactRight_le {b : ℝ} (hb : contactRight q VcMinus VcPlus = (b : EReal))
    {t : ℝ} (ht : b ≤ t) : q t = q b :=
  (eq_const_of_actionOn_zero_on_Ioo hϕ measurableSet_Ioi (mem_normalizedMinimizerSet_iff.1 hq).1.1
    (actionOn_Ioi_contactRight_eq_zero hϕ hV hsep hq hb) ht Ioo_subset_Ioi_self).symm

include hϕ hV hsep hq in
/-- Strict negativity of the left contact time `contactLeft q VcMinus < 0` (`\label{l8}`(d)). -/
theorem contactLeft_lt_zero : contactLeft q VcMinus < 0 := by
  cases hα : contactLeft q VcMinus using EReal.rec with
  | bot => exact EReal.bot_lt_coe 0
  | top => exact absurd hα (contactLeft_ne_top q VcMinus)
  | coe a =>
    by_contra hle; push Not at hle
    have hmem : q 0 ∈ sublevel V c :=
      (eq_const_of_le_contactLeft hϕ hV hsep hq hα (EReal.coe_le_coe_iff.1 hle)) ▸
        hsep.subset_sublevel_left (mem_vcMinus_of_contactLeft_coe hϕ hV hsep hq hα)
    have hd0 := Metric.infDist_zero_of_mem hmem
    linarith [(mem_normalizedMinimizerSet_iff.1 hq).2.1, hsep.setDist_pos]

include hϕ hV hsep hq in
/-- Strict positivity of the right contact time `0 < contactRight q VcMinus VcPlus`
(`\label{l8}`(d)). -/
theorem zero_lt_contactRight : 0 < contactRight q VcMinus VcPlus := by
  cases hω : contactRight q VcMinus VcPlus using EReal.rec with
  | bot => exact absurd hω (contactRight_ne_bot q VcMinus VcPlus)
  | top => exact EReal.coe_lt_top 0
  | coe b =>
    by_contra hle; push Not at hle
    have hmem : q 0 ∈ sublevel V c :=
      (eq_const_of_contactRight_le hϕ hV hsep hq hω (EReal.coe_le_coe_iff.1 hle)) ▸
        hsep.subset_sublevel_right (mem_vcPlus_of_contactRight_coe hϕ hV hsep hq hω)
    have hd0 := Metric.infDist_zero_of_mem hmem
    linarith [(mem_normalizedMinimizerSet_iff.1 hq).2.1, hsep.setDist_pos]

include hϕ hV hsep hq in
/-- Action equality on the contact interval:
`actionFun ϕ V c q = actionOn ϕ V c (openInterval α_q ω_q) q`. -/
theorem actionFun_eq_actionOn_contact :
    actionFun ϕ V c q =
      actionOn ϕ V c (openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus)) q := by
  have hlt := contactLeft_lt_contactRight hϕ hV hsep hq
  cases hα : contactLeft q VcMinus using EReal.rec with
  | top => exact absurd hα (contactLeft_ne_top q VcMinus)
  | bot =>
    cases hω : contactRight q VcMinus VcPlus using EReal.rec with
    | bot => exact absurd hω (contactRight_ne_bot q VcMinus VcPlus)
    | top => rw [openInterval_bot_top, actionOn_univ]
    | coe b => rw [openInterval_bot_coe, actionFun_eq_add_Iio_Ioi ϕ V c b q,
        actionOn_Ioi_contactRight_eq_zero hϕ hV hsep hq hω, add_zero]
  | coe a =>
    cases hω : contactRight q VcMinus VcPlus using EReal.rec with
    | bot => exact absurd hω (contactRight_ne_bot q VcMinus VcPlus)
    | top => rw [openInterval_coe_top, actionFun_eq_add_Iio_Ioi ϕ V c a q,
        actionOn_Iio_contactLeft_eq_zero hϕ hV hsep hq hα, zero_add]
    | coe b =>
      have hab : a < b := EReal.coe_lt_coe_iff.1 (by rw [← hα, ← hω]; exact hlt)
      have hsplit : openInterval (a : EReal) (b : EReal) ∪ Ioi b =ᵐ[volume] Ioi a := by
        rw [openInterval_coe_coe]
        filter_upwards [Measure.ae_ne volume b] with t ht
        simp only [mem_union, mem_Ioo, mem_Ioi]
        exact ⟨fun h ↦ h.elim And.left (hab.trans ·),
          fun ha_lt ↦ (lt_or_gt_of_ne ht).elim (fun hb ↦ Or.inl ⟨ha_lt, hb⟩) Or.inr⟩
      rw [actionFun_eq_add_Iio_Ioi ϕ V c a q,
        actionOn_Iio_contactLeft_eq_zero hϕ hV hsep hq hα, zero_add,
        ← actionOn_congr_set hsplit, actionOn_union_of_disjoint
          (Set.disjoint_left.2 fun t ht1 ht2 ↦ by
            rw [openInterval_coe_coe] at ht1; exact not_lt_of_ge ht1.2.le ht2)
          measurableSet_Ioi,
        actionOn_Ioi_contactRight_eq_zero hϕ hV hsep hq hω, add_zero, openInterval_coe_coe]

include hϕ hV hsep hq in
/-- The action on the contact interval equals `minAction`. -/
theorem actionOn_contact_eq_minAction :
    actionOn ϕ V c (openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus)) q =
      minAction ϕ V c VcMinus VcPlus :=
  (actionFun_eq_actionOn_contact hϕ hV hsep hq).symm.trans
    (mem_normalizedMinimizerSet_iff.1 hq).2.2.1

include hϕ hV hsep hq in
/-- Approach to `VcMinus` along `rightAt (contactLeft q VcMinus)`. -/
theorem tendsto_infDist_rightAt_contactLeft :
    Tendsto (fun t ↦ Metric.infDist (q t) VcMinus) (rightAt (contactLeft q VcMinus)) (𝓝 0) := by
  have hm := mem_normalizedMinimizerSet_iff.1 hq
  cases hα : contactLeft q VcMinus using EReal.rec with
  | top => exact absurd hα (contactLeft_ne_top q VcMinus)
  | bot =>
    rw [rightAt_bot]
    exact tendsto_infDist_atBot_zero hϕ hV hsep hm.1 (hm.2.2.1 ▸ minAction_lt_top hϕ hV hsep)
      hm.2.2.2
  | coe a =>
    rw [rightAt_coe, ← Metric.infDist_zero_of_mem (mem_vcMinus_of_contactLeft_coe hϕ hV hsep hq hα)]
    exact ((Metric.continuous_infDist_pt VcMinus).comp
      hm.1.1.1.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

include hϕ hV hsep hq in
/-- Approach to `VcPlus` along `leftAt (contactRight q VcMinus VcPlus)`. -/
theorem tendsto_infDist_leftAt_contactRight :
    Tendsto (fun t ↦ Metric.infDist (q t) VcPlus)
      (leftAt (contactRight q VcMinus VcPlus)) (𝓝 0) := by
  have hm := mem_normalizedMinimizerSet_iff.1 hq
  cases hω : contactRight q VcMinus VcPlus using EReal.rec with
  | bot => exact absurd hω (contactRight_ne_bot q VcMinus VcPlus)
  | coe b =>
    rw [leftAt_coe, ← Metric.infDist_zero_of_mem (mem_vcPlus_of_contactRight_coe hϕ hV hsep hq hω)]
    exact ((Metric.continuous_infDist_pt VcPlus).comp
      hm.1.1.1.continuous).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  | top =>
    rw [leftAt_top]
    exact tendsto_infDist_atTop_zero hϕ hV hsep hm.1 (hm.2.2.1 ▸ minAction_lt_top hϕ hV hsep)
      hm.2.2.2

end ContactProperties

/-! ### Lemma `\label{l9}`: Weak Euler–Lagrange equation on `(α_q, ω_q)` -/

section WeakEulerLagrangeContact

open scoped ContDiff

/-- Continuity of `gradient V` when `V` is `C¹`. -/
theorem continuous_gradient_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ} (hV : ContDiff ℝ 1 V) :
    Continuous (gradient V) := by
  rw [gradient_eq fun x ↦ ((hV.differentiable one_ne_zero x).hasFDerivAt).hasGradientAt]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp (hV.continuous_fderiv one_ne_zero)

/-- Any continuous function `f : ℝ → E` belongs to `L^Φ` on bounded open intervals `(a, b)`. -/
theorem memOrlicz_Ioo_of_continuous {E : Type*} [NormedAddCommGroup E]
    {Φ : ℝ → ℝ} (hΦ : IsNFunction Φ) {f : ℝ → E} (hf : Continuous f) (a b : ℝ) :
    MemOrlicz (toYoungFunction Φ) f (volume.restrict (Ioo a b)) := by
  rcases le_or_gt b a with hba | hab
  · simp [Ioo_eq_empty_of_le hba]
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  have hC_nn : 0 ≤ C := (norm_nonneg _).trans (hC a (left_mem_Icc.2 hab.le))
  refine memOrlicz_of_orliczModular_le hΦ (hf.aestronglyMeasurable.mono_measure
    Measure.restrict_le_self) (C := Φ C * (volume (Ioo a b)).toReal) ?_
  rw [orliczModular_def]
  calc ∫⁻ t in Ioo a b, toYoungFunction Φ ‖f t‖₊ ∂volume
      ≤ ∫⁻ _ in Ioo a b, ENNReal.ofReal (Φ C) ∂volume := setLIntegral_mono measurable_const
        fun t ht ↦ by
          rw [toYoungFunction_apply, coe_nnNorm]
          exact ENNReal.ofReal_le_ofReal (hΦ.strictMonoOn_Ici.monotoneOn
            (norm_nonneg _) hC_nn (hC t (Ioo_subset_Icc_self ht)))
    _ = ENNReal.ofReal (Φ C * (volume (Ioo a b)).toReal) := by
        rw [setLIntegral_const, ENNReal.ofReal_mul (hΦ.nonneg C),
          ENNReal.ofReal_toReal measure_Ioo_lt_top.ne]

private lemma isW1PhiCurve_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ϕ : ℝ → ℝ} (hΦ : IsNFunction (nFunctionOfDensity ϕ))
    {η : ℝ → E} (hη : ContDiff ℝ ∞ η) : IsW1PhiCurve ϕ η :=
  IsW1PhiCurve.of_memW1PhiLoc hη.continuous (MemW1PhiLoc.of_integral_eq_sub hΦ
    (fun s t ↦ integral_deriv_eq_sub (fun x _ ↦ hη.differentiable (by simp) x)
      ((hη.continuous_deriv (by simp)).intervalIntegrable s t))
    (fun a b _ ↦ memOrlicz_Ioo_of_continuous hΦ hη.continuous a b)
    (fun a b _ ↦ memOrlicz_Ioo_of_continuous hΦ (hη.continuous_deriv (by simp)) a b))

/-- Uniform positive potential gap `c + δ ≤ V (q t)` on `[a, b] ⊆ (α_q, ω_q)` for a normalized
minimizer `q`. -/
theorem potential_gap_on_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c R : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
    (hq : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus) {a b : ℝ} (hab : a ≤ b)
    (hsub : Icc a b ⊆ openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus)) :
    ∃ δ > 0, ∀ t ∈ Icc a b, c + δ ≤ V (q t) := by
  obtain ⟨t₀, ht₀, hmin⟩ := (isCompact_Icc (a := a) (b := b)).exists_isMinOn
    ⟨a, left_mem_Icc.2 hab⟩
    (hV.comp (mem_normalizedMinimizerSet_iff.1 hq).1.1.1.continuous).continuousOn
  refine ⟨V (q t₀) - c, sub_pos.2 (lt_potential_on_openInterval_contact hϕ hV hsep hq t₀
    (hsub ht₀)), fun t ht ↦ ?_⟩
  have hle := isMinOn_iff.1 hmin t ht; dsimp only [Function.comp_apply] at hle; linarith

private lemma admissibleSet_add_smul_of_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m)
    {V : E → ℝ} (hV : Continuous V) {c R : ℝ} {VcMinus VcPlus : Set E}
    (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q η : ℝ → E}
    (hq : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus)
    (hη : ContDiff ℝ ∞ η) {a b : ℝ} (hab : a ≤ b)
    (hIcc_sub : Icc a b ⊆ openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus))
    (hη_out : ∀ t ∉ Icc a b, η t = 0) :
    ∃ h₀ ∈ Ioo (0 : ℝ) (1 / 2 : ℝ), ∀ h ∈ Ioo (-h₀) h₀,
      (∀ t : ℝ, c ≤ V (q t + h • η t)) ∧ q + h • η ∈ admissibleSet ϕ V c VcMinus VcPlus := by
  have hm := mem_normalizedMinimizerSet_iff.1 hq
  have _ := hm.1.1.1.memW1PhiLoc.hasWeakLineDerivOn_top.completeSpace
  obtain ⟨δ, hδ_pos, hV_delta⟩ := potential_gap_on_Icc hϕ hV hsep hq hab hIcc_sub
  obtain ⟨Rη, hRη⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hη.continuous.continuousOn
  have hRη_nn : 0 ≤ Rη := (norm_nonneg (η a)).trans (hRη a (left_mem_Icc.2 hab))
  obtain ⟨ε, hε_pos, hV_unif⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_closedBall (0 : E) (R + Rη + 1)).uniformContinuousOn_of_continuous
      hV.continuousOn) δ hδ_pos
  let h₀ : ℝ := min (1 / 3) (min (ε / (Rη + 1)) (1 / (Rη + 1)))
  have hV_pert : ∀ h ∈ Ioo (-h₀) h₀, ∀ t : ℝ, c ≤ V (q t + h • η t) := fun h hh t ↦ by
    by_cases ht : t ∈ Icc a b
    · have ha : |h| < h₀ := abs_lt.2 hh
      have hpertB : q t + h • η t ∈ Metric.closedBall (0 : E) (R + Rη + 1) := by
        simp only [Metric.mem_closedBall, dist_zero_right]
        have htri := (norm_add_le (q t) (h • η t)).trans (by rw [norm_smul, Real.norm_eq_abs])
        have h1 : |h| * ‖η t‖ ≤ Rη := by
          simpa using mul_le_mul (ha.le.trans ((min_le_left _ _).trans (by norm_num)))
            (hRη t ht) (norm_nonneg _) zero_le_one
        linarith [hm.2.2.2 t]
      have hdist : dist (q t + h • η t) (q t) < ε := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        calc |h| * ‖η t‖ ≤ |h| * (Rη + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [hRη t ht]) (abs_nonneg h)
          _ < (ε / (Rη + 1)) * (Rη + 1) := mul_lt_mul_of_pos_right
              (ha.trans_le ((min_le_right _ _).trans (min_le_left _ _))) (by linarith)
          _ = ε := div_mul_cancel₀ _ (by linarith)
      have hclose := hV_unif _ hpertB (q t) (by
        simp only [Metric.mem_closedBall, dist_zero_right]; linarith [hm.2.2.2 t]) hdist
      rw [Real.dist_eq, abs_lt] at hclose; linarith [hV_delta t ht]
    · rw [hη_out t ht, smul_zero, add_zero]; exact hm.1.1.2 t
  refine ⟨h₀, ⟨lt_min (by norm_num) (lt_min (div_pos hε_pos (by linarith)) (by positivity)),
    (min_le_left _ _).trans_lt (by norm_num)⟩, fun h hh ↦ ⟨hV_pert h hh, ?_⟩⟩
  rw [mem_admissibleSet_iff_frequently]
  refine ⟨⟨hm.1.1.1.add hϕ ((isW1PhiCurve_of_contDiff hϕ.isNFunction hη).smul hϕ h),
    hV_pert h hh⟩, fun r hr ↦ frequently_atBot.2 fun M ↦ ?_,
    fun r hr ↦ frequently_atTop.2 fun M ↦ ?_⟩
  · obtain ⟨t, ht1, ht2⟩ := frequently_atBot.1 ((mem_admissibleSet_iff_frequently.1 hm.1).2.1 r hr)
      (min M (a - 1))
    exact ⟨t, ht1.trans (min_le_left _ _), by
      simpa [hη_out t fun hI ↦ by linarith [hI.1, le_min_iff.1 ht1]] using ht2⟩
  · obtain ⟨t, ht1, ht2⟩ := frequently_atTop.1 ((mem_admissibleSet_iff_frequently.1 hm.1).2.2 r hr)
      (max M (b + 1))
    exact ⟨t, (le_max_left _ _).trans ht1, by
      simpa [hη_out t fun hI ↦ by linarith [hI.2, max_le_iff.1 ht1]] using ht2⟩

private lemma integrable_nFunction_add_smul_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) {q η : ℝ → E}
    (hq_curve : IsW1PhiCurve ϕ q) (hΦ_int : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖)
      volume) (hη : ContDiff ℝ ∞ η) {a b h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t + h • deriv η t‖)
      (volume.restrict (Icc a b)) := by
  refine (((hΦ_int.integrableOn).add ((hϕ.isNFunction.continuous.comp
    (hη.continuous_deriv (by simp)).norm).continuousOn.integrableOn_Icc)).const_mul
    (2 ^ (m - 1))).mono' (hϕ.isNFunction.continuous.comp_aestronglyMeasurable
      ((hq_curve.aestronglyMeasurable_deriv.add
        ((hη.continuous_deriv (by simp)).aestronglyMeasurable.const_smul h)).norm)).restrict
    (Eventually.of_forall fun t ↦ ?_)
  rw [Real.norm_of_nonneg (hϕ.isNFunction.nonneg _)]
  simpa using hϕ.nFunctionOfDensity_norm_smul_add_smul_le (by norm_num : |(1 : ℝ)| ≤ 1)
    (abs_le.2 hh) (deriv q t) (deriv η t)

private lemma hasDerivAt_kinetic_add_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) {q η : ℝ → E}
    (hq_curve : IsW1PhiCurve ϕ q) (hΦ_int : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖)
      volume) (hη : ContDiff ℝ ∞ η) {a b : ℝ} :
    Integrable (fun t ↦ ⟪momentumField ϕ (deriv q t), deriv η t⟫_ℝ) (volume.restrict (Icc a b)) ∧
    HasDerivAt (fun h : ℝ ↦ ∫ t in Icc a b, nFunctionOfDensity ϕ ‖deriv q t + h • deriv η t‖)
      (∫ t in Icc a b, ⟪momentumField ϕ (deriv q t), deriv η t⟫_ℝ) 0 := by
  let μI : Measure ℝ := volume.restrict (Icc a b)
  let F₁ : ℝ → ℝ → ℝ := fun h t ↦ nFunctionOfDensity ϕ ‖deriv q t + h • deriv η t‖
  let F₁' : ℝ → ℝ → ℝ := fun h t ↦ ⟪momentumField ϕ (deriv q t + h • deriv η t), deriv η t⟫_ℝ
  obtain ⟨R₁, hR₁⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hη.continuous_deriv (by simp)).continuousOn
  have hF₁'_eq : F₁' 0 = fun t ↦ ⟪momentumField ϕ (deriv q t), deriv η t⟫_ℝ := by ext t; simp [F₁']
  have hF₁'_meas : AEStronglyMeasurable (F₁' 0) μI := by
    rw [hF₁'_eq]; exact ((hϕ.continuous_momentumField.comp_aestronglyMeasurable
      hq_curve.aestronglyMeasurable_deriv).inner
      (hη.continuous_deriv (by simp)).aestronglyMeasurable).restrict
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μI)
    (F := F₁) (F' := F₁') (x₀ := 0) (s := Ioo (-1 : ℝ) 1)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.mono (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      fun h hh ↦ (integrable_nFunction_add_smul_Icc hϕ hq_curve hΦ_int hη
        ⟨hh.1.le, hh.2.le⟩).aestronglyMeasurable)
    (integrable_nFunction_add_smul_Icc hϕ hq_curve hΦ_int hη ⟨by norm_num, by norm_num⟩) hF₁'_meas
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht h hh ↦ by
      have hconv : nFunctionOfDensity ϕ ‖deriv q t + h • deriv η t‖ ≤
          2 ^ (m - 1) * (nFunctionOfDensity ϕ ‖deriv q t‖ + nFunctionOfDensity ϕ ‖deriv η t‖) := by
        simpa using hϕ.nFunctionOfDensity_norm_smul_add_smul_le (by norm_num : |(1 : ℝ)| ≤ 1)
          (abs_lt.2 hh).le (deriv q t) (deriv η t)
      have hmom_bd : ‖momentumField ϕ (deriv q t + h • deriv η t)‖ ≤ m * 2 ^ (m - 1) *
          (nFunctionOfDensity ϕ ‖deriv q t‖ + nFunctionOfDensity ϕ ‖deriv η t‖) + ϕ 1 :=
        (hϕ.norm_momentumField_le _).trans (by
          have := mul_le_mul_of_nonneg_left hconv hϕ.right_pos.le; linarith)
      exact (norm_inner_le_norm _ _).trans (mul_le_mul hmom_bd (hR₁ t ht) (norm_nonneg _)
        ((norm_nonneg _).trans hmom_bd)))
    ((((hΦ_int.integrableOn.add ((hϕ.isNFunction.continuous.comp
      (hη.continuous_deriv (by simp)).norm).continuousOn.integrableOn_Icc)).const_mul _).add
      (integrableOn_const
        (hs := (isCompact_Icc (a := a) (b := b)).measure_lt_top.ne))).mul_const R₁)
    (Eventually.of_forall fun t h _ ↦
      hϕ.hasDerivAt_nFunctionOfDensity_norm_add_smul (deriv q t) (deriv η t) h)
  refine ⟨?_, ?_⟩
  · have h1 := hd.1; change Integrable (F₁' 0) μI at h1; rwa [hF₁'_eq] at h1
  · have h2 := hd.2
    change HasDerivAt (fun h ↦ ∫ t in Icc a b, F₁ h t) (∫ t in Icc a b, F₁' 0 t) 0 at h2
    rwa [hF₁'_eq] at h2

private lemma hasDerivAt_potential_add_smul {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V : E → ℝ} (hV : ContDiff ℝ 1 V) (c : ℝ)
    {q η : ℝ → E} (hq_cont : Continuous q) (hη : ContDiff ℝ ∞ η) {a b : ℝ} (hab : a ≤ b) :
    Integrable (fun t ↦ ⟪gradient V (q t), η t⟫_ℝ) (volume.restrict (Icc a b)) ∧
    HasDerivAt (fun h : ℝ ↦ ∫ t in Icc a b, (V (q t + h • η t) - c))
      (∫ t in Icc a b, ⟪gradient V (q t), η t⟫_ℝ) 0 := by
  let μI : Measure ℝ := volume.restrict (Icc a b)
  let F₂ : ℝ → ℝ → ℝ := fun h t ↦ V (q t + h • η t) - c
  let F₂' : ℝ → ℝ → ℝ := fun h t ↦ ⟪gradient V (q t + h • η t), η t⟫_ℝ
  have hgrad_cont : Continuous (gradient V) := continuous_gradient_of_contDiff hV
  obtain ⟨Rη, hRη⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hη.continuous.continuousOn
  have hg₂_int : ∀ h : ℝ, Integrable (fun t ↦ V (q t + h • η t) - c) μI := fun h ↦
    ((hV.continuous.comp (hq_cont.add (hη.continuous.const_smul h))).sub
      continuous_const).continuousOn.integrableOn_Icc
  obtain ⟨M₂, hM₂⟩ := (((isCompact_Icc (a := a) (b := b)).prod
    (isCompact_Icc (a := (-1 : ℝ)) (b := (1 : ℝ)))).image ((hq_cont.comp continuous_fst).add
      (continuous_snd.smul (hη.continuous.comp continuous_fst)))
    ).exists_bound_of_continuousOn hgrad_cont.continuousOn
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans (hM₂ (q a + 0 • η a)
    ⟨(a, 0), ⟨left_mem_Icc.2 hab, ⟨by norm_num, by norm_num⟩⟩, by simp⟩)
  have hF₂'_eq : F₂' 0 = fun t ↦ ⟪gradient V (q t), η t⟫_ℝ := by ext t; simp [F₂']
  have hF₂'_meas : AEStronglyMeasurable (F₂' 0) μI := by
    rw [hF₂'_eq]
    exact (((hgrad_cont.comp hq_cont).inner hη.continuous).aestronglyMeasurable).restrict
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μI)
    (F := F₂) (F' := F₂') (x₀ := 0) (s := Ioo (-1 : ℝ) 1)
    (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Eventually.of_forall fun h ↦ (hg₂_int h).aestronglyMeasurable) (hg₂_int 0) hF₂'_meas
    ((ae_restrict_mem measurableSet_Icc).mono fun t ht h hh ↦
      (norm_inner_le_norm _ _).trans (mul_le_mul (hM₂ _ ⟨(t, h), ⟨ht, hh.1.le, hh.2.le⟩, rfl⟩)
        (hRη t ht) (norm_nonneg _) hM₂_nn))
    (integrableOn_const (hs := (isCompact_Icc (a := a) (b := b)).measure_lt_top.ne))
    (Eventually.of_forall fun t h _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ q t + s • η t) (η t) h := by
        simpa using ((hasDerivAt_id h).smul_const (η t)).const_add (q t)
      have hfd := (hV.differentiable one_ne_zero (q t + h • η t)).hasGradientAt.hasFDerivAt
      simpa [F₂, F₂'] using (hfd.comp_hasDerivAt h hlin).sub_const c)
  refine ⟨?_, ?_⟩
  · have h1 := hd.1; change Integrable (F₂' 0) μI at h1; rwa [hF₂'_eq] at h1
  · have h2 := hd.2
    change HasDerivAt (fun h ↦ ∫ t in Icc a b, F₂ h t) (∫ t in Icc a b, F₂' 0 t) 0 at h2
    rwa [hF₂'_eq] at h2

private lemma actionOn_Icc_add_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ϕ : ℝ → ℝ} {ℓ m : ℝ} (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : Continuous V)
    (c : ℝ) {q η : ℝ → E} (hq_curve : IsW1PhiCurve ϕ q)
    (hΦ_int : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖) volume)
    (hη : ContDiff ℝ ∞ η) {a b h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    (hge : ∀ t : ℝ, c ≤ V (q t + h • η t)) :
    actionOn ϕ V c (Icc a b) (q + h • η) = ENNReal.ofReal
      ((∫ t in Icc a b, nFunctionOfDensity ϕ ‖deriv q t + h • deriv η t‖) +
        ∫ t in Icc a b, (V (q t + h • η t) - c)) := by
  have hg₁ := integrable_nFunction_add_smul_Icc hϕ hq_curve hΦ_int hη (a := a) (b := b) hh
  have hg₂ : Integrable (fun t ↦ V (q t + h • η t) - c) (volume.restrict (Icc a b)) :=
    ((hV.comp (hq_curve.continuous.add (hη.continuous.const_smul h))).sub
      continuous_const).continuousOn.integrableOn_Icc
  have hp_deriv : deriv (q + h • η) =ᵐ[volume] fun t ↦ deriv q t + h • deriv η t :=
    hq_curve.ae_hasDerivAt.mono fun t ht ↦
      (ht.add (((hη.differentiable (by simp) t).hasDerivAt).const_smul h)).deriv
  rw [actionOn_def]
  have hcongr : ∫⁻ t in Icc a b,
      ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv (q + h • η) t‖ + (V ((q + h • η) t) - c)) =
      ∫⁻ t in Icc a b, ENNReal.ofReal
        (nFunctionOfDensity ϕ ‖deriv q t + h • deriv η t‖ + (V (q t + h • η t) - c)) :=
    lintegral_congr_ae ((ae_restrict_of_ae hp_deriv).mono fun t ht ↦ by
      change ENNReal.ofReal (nFunctionOfDensity ϕ ‖deriv (q + h • η) t‖ +
        (V (q t + h • η t) - c)) = _; rw [ht])
  rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (by simpa [Pi.add_def] using hg₁.add hg₂)
      (Eventually.of_forall fun t ↦ add_nonneg (hϕ.isNFunction.nonneg _) (sub_nonneg.2 (hge t)))]
  congr 1; exact integral_add hg₁ hg₂

/-- A normalized minimizer satisfies the weak Euler–Lagrange equation `(ϕ(‖q'‖) q')' = ∇V(q)` on
the open contact interval `(α_q, ω_q)`. -/
theorem isWeakEulerLagrangeOn_contact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ϕ : ℝ → ℝ} {ℓ m : ℝ}
    (hϕ : IsQuasilinearProfile ϕ ℓ m) {V : E → ℝ} (hV : ContDiff ℝ 1 V) {c R : ℝ}
    {VcMinus VcPlus : Set E} (hsep : IsSublevelSeparated V c VcMinus VcPlus) {q : ℝ → E}
    (hq : q ∈ normalizedMinimizerSet ϕ V c R VcMinus VcPlus) :
    IsWeakEulerLagrangeOn ϕ V
      ⟨openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus),
        isOpen_openInterval _ _⟩ q (deriv q) := by
  let U : Opens ℝ := ⟨openInterval (contactLeft q VcMinus) (contactRight q VcMinus VcPlus),
    isOpen_openInterval _ _⟩
  have hmem := mem_normalizedMinimizerSet_iff.1 hq
  have hq_curve : IsW1PhiCurve ϕ q := hmem.1.1.1
  have hfin_q : actionFun ϕ V c q < ⊤ := hmem.2.2.1 ▸ minAction_lt_top hϕ hV.continuous hsep
  have hΦ_int_univ : Integrable (fun t ↦ nFunctionOfDensity ϕ ‖deriv q t‖) volume := by
    rw [← integrableOn_univ]
    exact integrableOn_nFunction_deriv_of_actionOn_lt_top hϕ.isNFunction MeasurableSet.univ hq_curve
      (fun t _ ↦ hmem.1.1.2 t) hfin_q
  have hmom_loc : LocallyIntegrableOn (fun t ↦ momentumField ϕ (deriv q t)) U volume := by
    rw [MeasureTheory.locallyIntegrableOn_iff U.isOpen.isLocallyClosed]
    exact fun K _ hKc ↦ (((hΦ_int_univ.const_mul m).integrableOn).add
      (integrableOn_const (hs := hKc.measure_lt_top.ne))).mono'
      (hϕ.continuous_momentumField.comp_aestronglyMeasurable
        hq_curve.aestronglyMeasurable_deriv).restrict
      (Eventually.of_forall fun t ↦ hϕ.norm_momentumField_le (deriv q t))
  rw [isWeakEulerLagrangeOn_iff_vectorTestFunction]
  refine ⟨hmom_loc, ((continuous_gradient_of_contDiff hV).comp
    hq_curve.continuous).locallyIntegrable.locallyIntegrableOn _, fun η hη hηc hηs ↦ ?_⟩
  rcases eq_empty_or_nonempty (tsupport η) with hemp | hts_ne
  · have hη0 : ∀ t, η t = 0 := fun t ↦ image_eq_zero_of_notMem_tsupport (by simp [hemp])
    have hdη0 : ∀ t, deriv η t = 0 := fun t ↦ by simp [funext hη0]
    simp [hη0, hdη0]
  let a := sInf (tsupport η); let b := sSup (tsupport η)
  have ha_mem := hηc.isClosed.csInf_mem hts_ne hηc.bddBelow
  have hb_mem := hηc.isClosed.csSup_mem hts_ne hηc.bddAbove
  have hab : a ≤ b := csInf_le hηc.bddBelow hb_mem
  have hη_out : ∀ t ∉ Icc a b, η t = 0 ∧ deriv η t = 0 := fun t ht ↦ by
    have hev : η =ᶠ[𝓝 t] fun _ ↦ (0 : E) := Filter.Eventually.mono
      ((isClosed_tsupport η).isOpen_compl.mem_nhds fun h ↦
        ht ⟨csInf_le hηc.bddBelow h, le_csSup hηc.bddAbove h⟩)
      fun _ hs ↦ image_eq_zero_of_notMem_tsupport hs
    exact ⟨hev.eq_of_nhds, by rw [hev.deriv_eq, deriv_const']⟩
  obtain ⟨h₀, ⟨hh₀_pos, hh₀_lt⟩, hadm⟩ := admissibleSet_add_smul_of_tsupport hϕ hV.continuous hsep
    hq hη hab (fun t ht ↦ ⟨(hηs ha_mem).1.trans_le (EReal.coe_le_coe_iff.2 ht.1),
      (EReal.coe_le_coe_iff.2 ht.2).trans_lt (hηs hb_mem).2⟩) fun t ht ↦ (hη_out t ht).1
  let g : ℝ → ℝ := fun h ↦ (∫ t in Icc a b, nFunctionOfDensity ϕ ‖deriv q t + h • deriv η t‖) +
    ∫ t in Icc a b, (V (q t + h • η t) - c)
  have hloc_min : IsLocalMin g 0 := Filter.Eventually.mono
    (Ioo_mem_nhds (neg_lt_zero.2 hh₀_pos) hh₀_pos) fun h hh ↦ by
      have hh1 : h ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hh.1, hh₀_lt], by linarith [hh.2, hh₀_lt]⟩
      have hact_le : actionFun ϕ V c q ≤ actionFun ϕ V c (q + h • η) :=
        hmem.2.2.1 ▸ iInf₂_le (q + h • η) (hadm h hh).2
      have hcomp_eq : actionOn ϕ V c (Icc a b)ᶜ (q + h • η) = actionOn ϕ V c (Icc a b)ᶜ q :=
        actionOn_congr_on_ae measurableSet_Icc.compl (fun t ht ↦ by simp [(hη_out t ht).1])
          ((ae_restrict_mem measurableSet_Icc.compl).mono fun t ht ↦ by
            have hev : q + h • η =ᶠ[𝓝 t] q := Filter.Eventually.mono
              (isClosed_Icc.isOpen_compl.mem_nhds ht) fun s hs ↦ by simp [(hη_out s hs).1]
            exact hev.deriv_eq)
      have hsplit : ∀ p : ℝ → E,
          actionFun ϕ V c p = actionOn ϕ V c (Icc a b) p + actionOn ϕ V c (Icc a b)ᶜ p := fun p ↦
        by rw [← actionOn_univ, ← union_compl_self (Icc a b),
          actionOn_union_of_disjoint disjoint_compl_right measurableSet_Icc.compl]
      rw [hsplit q, hsplit (q + h • η), hcomp_eq] at hact_le
      have hIcc_le := (ENNReal.add_le_add_iff_right
        ((actionOn_le_actionFun _ _).trans_lt hfin_q).ne).1 hact_le
      have hq_eq : actionOn ϕ V c (Icc a b) q = ENNReal.ofReal (g 0) := by
        dsimp only [g]
        simpa only [zero_smul, add_zero] using actionOn_Icc_add_smul_eq hϕ hV.continuous c hq_curve
          hΦ_int_univ hη (a := a) (b := b) (h := 0) ⟨by norm_num, by norm_num⟩
          (by simpa using hmem.1.1.2)
      rw [hq_eq, actionOn_Icc_add_smul_eq hϕ hV.continuous c hq_curve hΦ_int_univ hη hh1
        (hadm h hh).1, ENNReal.ofReal_le_ofReal_iff (add_nonneg
        (integral_nonneg fun _ ↦ hϕ.isNFunction.nonneg _)
        (integral_nonneg fun t ↦ sub_nonneg.2 ((hadm h hh).1 t)))] at hIcc_le
      exact hIcc_le
  obtain ⟨hint₁, hd₁⟩ := hasDerivAt_kinetic_add_smul hϕ hq_curve hΦ_int_univ hη (a := a) (b := b)
  obtain ⟨hint₂, hd₂⟩ := hasDerivAt_potential_add_smul hV c hq_curve.continuous hη hab
  have h0 : ∫ t in Icc a b,
      (⟪momentumField ϕ (deriv q t), deriv η t⟫_ℝ + ⟪gradient V (q t), η t⟫_ℝ) = 0 := by
    rw [integral_add hint₁ hint₂, ← (hd₁.add hd₂).deriv]; exact hloc_min.deriv_eq_zero
  rw [← h0, ← MeasureTheory.integral_indicator measurableSet_Icc]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Icc a b
  · simp [ht]
  · simp [ht, (hη_out t ht).1, (hη_out t ht).2]

end WeakEulerLagrangeContact

end Papers.arxiv_2606_22031
