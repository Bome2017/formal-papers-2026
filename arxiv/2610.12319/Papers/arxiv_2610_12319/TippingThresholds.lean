module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Hennessy, Nikola Popović, Zak
   Sattar, "A minimal model for rate-induced tipping to extinction", arXiv:2610.12319 (v1),
   https://arxiv.org/abs/2610.12319. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_12319.SeparatrixAsymptotics

import Mathlib.Tactic

/-!
# Critical Tipping Rate `r_{\mathrm{crit}}` and Fold Perturbation Asymptotics

Formalizes the critical tipping rate `r_{\mathrm{crit}}(a, \delta)` separating tracking from
tipping in Proposition 5, its first- and second-order
`\delta \to 0^+` asymptotics (`\eqref{eq-rcrit}`, `\eqref{eq-rcrit-order2}`,
`Corollary~\ref{cor:critical rate}`), the fold perturbation asymptotics (`main.tex:550`) with
uniform positivity of `\dot u` near `F_\phi`, the Case-1 minor proof-step erratum at
`main.tex:552`, and the remarks on total coexistence biomass and the `a \to 1^-` tipping limit
(`main.tex:361-363, 420-421`).

## Main declarations

- `Papers.arxiv_2610_12319.deltaCritBound`, `tippingDeltaBound`, `rCrit`: admissible `\delta`
  thresholds and exact critical rate `r_{\mathrm{crit}}(a, \delta)` solving
  `\phi_{\mathrm{cross}}(a, r) = \phi_{\min,\delta}`.
- `Papers.arxiv_2610_12319.rCrit_spec`, `rCrit_unique`, `rCrit_strictMono`,
  `rCrit_continuousOn`: existence, uniqueness, strict monotonicity, and continuity of `rCrit`.
- `Papers.arxiv_2610_12319.rCritApprox2`, `rCrit_sub_approx2_bound`, `cor_critical_rate`,
  `rCrit_asymptotic`: second-order and first-order `\delta \to 0^+` expansions of `rCrit`.
- `Papers.arxiv_2610_12319.foldPerturbFactor`, `foldPerturbFactor_sign`,
  `prop5_fold_perturbation_asymptotic`, `rampedReducedPreyFlow_pos_near_fold`: fold-curve
  perturbation expansion and uniform positivity of `\dot u` near `F_\phi`.
- `Papers.arxiv_2610_12319.erratum_prop5_proof_phiMinDelta_lt_phiStar`: Case-1 proof-step
  erratum showing `\phi_{\min,\delta} < \phi^*(a, r)` near `r = r_{\mathrm{crit}}`.
- `Papers.arxiv_2610_12319.remark_totalBiomass_max_at_phiMin`,
  `remark_tipping_as_a_to_one`: coexistence biomass maximum and `a \to 1^-` tipping limit.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2610.12319v1`), Section 5
(`Proposition~\ref{prop:critical rate}`, `Corollary~\ref{cor:critical rate}`, `\eqref{eq-rcrit}`,
`\eqref{eq-rcrit-order2}`, and remarks at lines 361–363 and 420–421) and Appendix A.6
(lines 543–563). Verified under standard Lean axioms.

## Formalization Notes

- Case-1 minor proof-step erratum (`main.tex:552`): in item 1 of the proof of
  `Proposition~\ref{prop:critical rate}`, the source asserts `\phi_{\min,\delta} > \phi^*`
  simply because `r < r_{\mathrm{crit}}`; in fact, at `r = r_{\mathrm{crit}}` one has
  `\phi_{\min,\delta} = \phi_{\mathrm{cross}}(a, r_{\mathrm{crit}}) < \phi^*(a, r_{\mathrm{crit}})`,
  so `\phi_{\min,\delta} < \phi^*(a, r)` persists on a left neighborhood `(r_0, r_{\mathrm{crit}})`
  (formalized in `erratum_prop5_proof_phiMinDelta_lt_phiStar`).
-/

public section

open Filter Metric Set Topology
open scoped Asymptotics

namespace Papers.arxiv_2610_12319

/-! ### 1. Critical Tipping Rate `rCrit` -/

section CriticalRate

/-- Maximum `\delta` covered by the separatrix crossing value on `[0, r_{\mathrm{sep}}(a)]`:
`\delta_{\mathrm{crit}}(a) = \phi_{\mathrm{cross}}(a, r_{\mathrm{sep}}(a)) - \phi_{\min}(a)`. -/
noncomputable def deltaCritBound (a : ℝ) : ℝ := phiCross a (sepRateBound a) - phiMin a

theorem deltaCritBound_def (a : ℝ) :
    deltaCritBound a = phiCross a (sepRateBound a) - phiMin a := (rfl)

theorem deltaCritBound_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < deltaCritBound a := by
  rw [deltaCritBound_def]
  exact sub_pos.mpr (phiCross_bounds ha0 ha1 (sepRateBound_pos ha1) le_rfl).1

theorem deltaCritBound_lt_one_sub_phiMin {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    deltaCritBound a < 1 - phiMin a := by
  have hbd := phiCross_bounds ha0 ha1 (sepRateBound_pos ha1) le_rfl
  rw [deltaCritBound_def]; linarith [hbd.2.1, hbd.2.2]

/-- Jointly admissible `\delta` bound ensuring `r_{\mathrm{crit}}(a, \delta)` exists,
`\phi_{\min,\delta} < \phi_{\max,\delta}`, and `\phi^*(a, r) < \phi_{\max,\delta}`. -/
noncomputable def tippingDeltaBound (a : ℝ) : ℝ :=
  min (deltaCritBound a) (min ((1 - phiMin a) / 2) (1 - fsPhiPlus a (sepRateBound a)))

theorem tippingDeltaBound_def (a : ℝ) :
    tippingDeltaBound a =
      min (deltaCritBound a) (min ((1 - phiMin a) / 2) (1 - fsPhiPlus a (sepRateBound a))) :=
  (rfl)

theorem tippingDeltaBound_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < tippingDeltaBound a := by
  have h1 := deltaCritBound_pos ha0 ha1
  have h2 : 0 < (1 - phiMin a) / 2 := by linarith [(phiMin_mem_Ioo ha0 ha1).2]
  have h3 : 0 < 1 - fsPhiPlus a (sepRateBound a) :=
    sub_pos.mpr (phiCross_bounds ha0 ha1 (sepRateBound_pos ha1) le_rfl).2.2
  rw [tippingDeltaBound_def]; exact lt_min h1 (lt_min h2 h3)

theorem tippingDeltaBound_le_deltaCritBound (a : ℝ) :
    tippingDeltaBound a ≤ deltaCritBound a := by
  rw [tippingDeltaBound_def]; exact min_le_left _ _

private lemma exists_rCrit {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ)
    (hδ : δ ≤ deltaCritBound a) :
    ∃ r ∈ Ioc 0 (sepRateBound a), phiCross a r = phiMinDelta a δ := by
  have hmem : phiMinDelta a δ ∈ Icc (phiCross a 0) (phiCross a (sepRateBound a)) := by
    rw [phiCross_zero, phiMinDelta_def, deltaCritBound_def] at *; exact ⟨by linarith, by linarith⟩
  obtain ⟨r, hr_mem, hcross⟩ :=
    intermediate_value_Icc (sepRateBound_pos ha1).le (phiCross_continuousOn ha0 ha1) hmem
  have hr_pos : 0 < r := by
    rcases eq_or_lt_of_le hr_mem.1 with rfl | hpos
    · exfalso; rw [phiCross_zero, phiMinDelta_def] at hcross; linarith
    · exact hpos
  exact ⟨r, ⟨hr_pos, hr_mem.2⟩, hcross⟩

/-- Critical tipping rate `r_{\mathrm{crit}}(a, \delta) \in (0, r_{\mathrm{sep}}(a)]` solving
`\phi_{\mathrm{cross}}(a, r_{\mathrm{crit}}(a, \delta)) = \phi_{\min,\delta}` (extended by `0`
at `\delta = 0`). -/
noncomputable def rCrit (a δ : ℝ) : ℝ :=
  if h : 0 < a ∧ a < 1 ∧ 0 < δ ∧ δ ≤ deltaCritBound a then
    Classical.choose (exists_rCrit h.1 h.2.1 h.2.2.1 h.2.2.2)
  else 0

@[simp, grind =]
theorem rCrit_zero (a : ℝ) : rCrit a 0 = 0 := by
  dsimp only [rCrit]; exact dite_eq_right_iff.mpr fun h ↦ absurd h.2.2.1 (lt_irrefl 0)

theorem rCrit_spec {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ)
    (hδ : δ ≤ deltaCritBound a) :
    0 < rCrit a δ ∧ rCrit a δ ≤ sepRateBound a ∧ phiCross a (rCrit a δ) = phiMinDelta a δ := by
  have hcond : 0 < a ∧ a < 1 ∧ 0 < δ ∧ δ ≤ deltaCritBound a := ⟨ha0, ha1, hδ0, hδ⟩
  have hspec := Classical.choose_spec (exists_rCrit ha0 ha1 hδ0 hδ)
  dsimp only [rCrit]; rw [dite_eq_left hcond]; exact ⟨hspec.1.1, hspec.1.2, hspec.2⟩

private lemma rCrit_mem_Icc {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδ : δ ∈ Icc 0 (deltaCritBound a)) :
    rCrit a δ ∈ Icc 0 (sepRateBound a) ∧ phiCross a (rCrit a δ) = phiMinDelta a δ := by
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ0
  · simp [phiMinDelta_def, (sepRateBound_pos ha1).le]
  · obtain ⟨h1, h2, h3⟩ := rCrit_spec ha0 ha1 hδ0 hδ.2; exact ⟨⟨h1.le, h2⟩, h3⟩

theorem rCrit_lt_sepRateBound {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 < δ)
    (hδ : δ < deltaCritBound a) : rCrit a δ < sepRateBound a := by
  obtain ⟨_, hr_le, hcross⟩ := rCrit_spec ha0 ha1 hδ0 hδ.le
  rcases hr_le.lt_or_eq with hlt | heq
  · exact hlt
  · exfalso; rw [heq, phiMinDelta_def] at hcross; rw [deltaCritBound_def] at hδ; linarith

theorem rCrit_unique {a δ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ deltaCritBound a) (hr0 : 0 ≤ r) (hr : r ≤ sepRateBound a)
    (hcross : phiCross a r = phiMinDelta a δ) : r = rCrit a δ := by
  obtain ⟨hmem, hcross_c⟩ := rCrit_mem_Icc ha0 ha1 ⟨hδ0, hδ⟩
  exact (phiCross_strictMono ha0 ha1).injOn ⟨hr0, hr⟩ hmem (hcross.trans hcross_c.symm)

private lemma rCrit_phiCross_sub {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : r ∈ Icc 0 (sepRateBound a)) :
    phiCross a r - phiMin a ∈ Icc 0 (deltaCritBound a) ∧
      rCrit a (phiCross a r - phiMin a) = r := by
  have hm := phiCross_strictMono ha0 ha1
  have h0 : phiCross a 0 ≤ phiCross a r :=
    hm.monotoneOn ⟨le_rfl, (sepRateBound_pos ha1).le⟩ hr hr.1
  have h1 : phiCross a r ≤ phiCross a (sepRateBound a) :=
    hm.monotoneOn hr ⟨(sepRateBound_pos ha1).le, le_rfl⟩ hr.2
  rw [phiCross_zero] at h0
  have hmem : phiCross a r - phiMin a ∈ Icc 0 (deltaCritBound a) := by
    rw [deltaCritBound_def]; exact ⟨by linarith, by linarith⟩
  refine ⟨hmem, (rCrit_unique ha0 ha1 hmem.1 hmem.2 hr.1 hr.2 ?_).symm⟩
  rw [phiMinDelta_def]; ring

/-- Strict monotonicity of `\delta \mapsto r_{\mathrm{crit}}(a, \delta)` on
`[0, \delta_{\mathrm{crit}}(a)]`. -/
theorem rCrit_strictMono {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    StrictMonoOn (rCrit a) (Icc 0 (deltaCritBound a)) := by
  intro δ₁ hδ₁ δ₂ hδ₂ hlt
  obtain ⟨hm₁, hc₁⟩ := rCrit_mem_Icc ha0 ha1 hδ₁
  obtain ⟨hm₂, hc₂⟩ := rCrit_mem_Icc ha0 ha1 hδ₂
  refine ((phiCross_strictMono ha0 ha1).lt_iff_lt hm₁ hm₂).mp ?_
  rw [hc₁, hc₂, phiMinDelta_def, phiMinDelta_def]; linarith

/-- Continuity of `\delta \mapsto r_{\mathrm{crit}}(a, \delta)` on
`[0, \delta_{\mathrm{crit}}(a)]`. -/
theorem rCrit_continuousOn {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ContinuousOn (rCrit a) (Icc 0 (deltaCritBound a)) := by
  intro δ₀ hδ₀
  rw [Metric.continuousWithinAt_iff]; intro ε hε
  obtain ⟨hr₀_mem, hcross₀⟩ := rCrit_mem_Icc ha0 ha1 hδ₀
  set r₀ := rCrit a δ₀
  have hlo : ∃ η₁ > 0, ∀ δ ∈ Icc 0 (deltaCritBound a),
      δ₀ - δ < η₁ → r₀ - ε < rCrit a δ := by
    rcases eq_or_lt_of_le hδ₀.1 with h0 | hpos
    · refine ⟨1, one_pos, fun δ hδ _ ↦ ?_⟩
      have hr₀_eq : r₀ = 0 := by dsimp [r₀]; rw [← h0, rCrit_zero]
      linarith [(rCrit_mem_Icc ha0 ha1 hδ).1.1]
    · set r₁ := max 0 (r₀ - ε / 2)
      have hr₁_lt : r₁ < r₀ := max_lt (rCrit_spec ha0 ha1 hpos hδ₀.2).1 (by linarith)
      have hr₁_mem : r₁ ∈ Icc 0 (sepRateBound a) := ⟨le_max_left _ _, hr₁_lt.le.trans hr₀_mem.2⟩
      obtain ⟨hδ₁_mem, hr₁_eq⟩ := rCrit_phiCross_sub ha0 ha1 hr₁_mem
      have hδ₁_lt : phiCross a r₁ - phiMin a < δ₀ := by
        have h := phiCross_strictMono ha0 ha1 hr₁_mem hr₀_mem hr₁_lt
        rw [hcross₀, phiMinDelta_def] at h; linarith
      refine ⟨δ₀ - (phiCross a r₁ - phiMin a), sub_pos.mpr hδ₁_lt, fun δ hδ hdiff ↦ ?_⟩
      have hmono := rCrit_strictMono ha0 ha1 hδ₁_mem hδ (by linarith)
      rw [hr₁_eq] at hmono
      linarith [le_max_right (0 : ℝ) (r₀ - ε / 2)]
  have hhi : ∃ η₂ > 0, ∀ δ ∈ Icc 0 (deltaCritBound a),
      δ - δ₀ < η₂ → rCrit a δ < r₀ + ε := by
    rcases eq_or_lt_of_le hδ₀.2 with htop | hlt_top
    · refine ⟨1, one_pos, fun δ hδ _ ↦ ?_⟩
      have hr₀_eq : r₀ = sepRateBound a := by
        refine (rCrit_unique ha0 ha1 hδ₀.1 hδ₀.2 (sepRateBound_pos ha1).le le_rfl ?_).symm
        rw [htop, deltaCritBound_def, phiMinDelta_def]; ring
      linarith [(rCrit_mem_Icc ha0 ha1 hδ).1.2]
    · have hr₀_lt : r₀ < sepRateBound a := by
        rcases eq_or_lt_of_le hδ₀.1 with h0 | hpos
        · dsimp [r₀]; rw [← h0, rCrit_zero]; exact sepRateBound_pos ha1
        · exact rCrit_lt_sepRateBound ha0 ha1 hpos hlt_top
      set r₂ := min (sepRateBound a) (r₀ + ε / 2)
      have hr₂_gt : r₀ < r₂ := lt_min hr₀_lt (by linarith)
      have hr₂_mem : r₂ ∈ Icc 0 (sepRateBound a) :=
        ⟨hr₀_mem.1.trans hr₂_gt.le, min_le_left _ _⟩
      obtain ⟨hδ₂_mem, hr₂_eq⟩ := rCrit_phiCross_sub ha0 ha1 hr₂_mem
      have hδ₂_gt : δ₀ < phiCross a r₂ - phiMin a := by
        have h := phiCross_strictMono ha0 ha1 hr₀_mem hr₂_mem hr₂_gt
        rw [hcross₀, phiMinDelta_def] at h; linarith
      refine ⟨(phiCross a r₂ - phiMin a) - δ₀, sub_pos.mpr hδ₂_gt, fun δ hδ hdiff ↦ ?_⟩
      have hmono := rCrit_strictMono ha0 ha1 hδ hδ₂_mem (by linarith)
      rw [hr₂_eq] at hmono
      linarith [min_le_right (sepRateBound a) (r₀ + ε / 2)]
  obtain ⟨η₁, hη₁, h1⟩ := hlo; obtain ⟨η₂, hη₂, h2⟩ := hhi
  refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun δ hδ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢; obtain ⟨hd1, hd2⟩ := abs_lt.mp hdist
  have h_lo := h1 δ hδ (by linarith [min_le_left η₁ η₂])
  have h_hi := h2 δ hδ (by linarith [min_le_right η₁ η₂])
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

theorem phiCross_lt_phiMinDelta_iff {a δ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ deltaCritBound a) (hr0 : 0 ≤ r) (hr : r ≤ sepRateBound a) :
    phiCross a r < phiMinDelta a δ ↔ r < rCrit a δ := by
  obtain ⟨hm, hc⟩ := rCrit_mem_Icc ha0 ha1 ⟨hδ0, hδ⟩; rw [← hc]
  exact (phiCross_strictMono ha0 ha1).lt_iff_lt ⟨hr0, hr⟩ hm

theorem phiMinDelta_lt_phiCross_iff {a δ r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ deltaCritBound a) (hr0 : 0 ≤ r) (hr : r ≤ sepRateBound a) :
    phiMinDelta a δ < phiCross a r ↔ rCrit a δ < r := by
  obtain ⟨hm, hc⟩ := rCrit_mem_Icc ha0 ha1 ⟨hδ0, hδ⟩; rw [← hc]
  exact (phiCross_strictMono ha0 ha1).lt_iff_lt hm ⟨hr0, hr⟩

end CriticalRate

/-! ### 2. First- and Second-Order Expansions of `rCrit` -/

section CriticalRateAsymptotics

/-- Second-order Taylor approximation in `\delta` to `r_{\mathrm{crit}}(a, \delta)`
(`\eqref{eq-rcrit-order2}`). -/
noncomputable def rCritApprox2 (a δ : ℝ) : ℝ :=
  (1 - a) * (2 - a) / 2 * δ + (1 - a) * (2 - a) ^ 3 / 2 * δ ^ 2

theorem rCritApprox2_def (a δ : ℝ) :
    rCritApprox2 a δ = (1 - a) * (2 - a) / 2 * δ + (1 - a) * (2 - a) ^ 3 / 2 * δ ^ 2 :=
  (rfl)

private lemma phiCrossApprox2_shift_eq {a δ s : ℝ} (ha1 : a ≠ 1) (ha2 : a ≠ 2) :
    let c₁ := (1 - a) * (2 - a) / 2
    let c₂ := (1 - a) * (2 - a) ^ 3 / 2
    let α := 2 / ((1 - a) * (2 - a))
    let β := 4 / (1 - a) ^ 2
    phiCrossApprox2 a (rCritApprox2 a δ + s) - phiMinDelta a δ =
      α * s - β * (2 * c₁ * c₂ * δ ^ 3 + c₂ ^ 2 * δ ^ 4 +
        (2 * (c₁ * δ + c₂ * δ ^ 2) * s + s ^ 2)) := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have h2a : 2 - a ≠ 0 := sub_ne_zero.mpr ha2.symm
  rw [phiCrossApprox2_def, rCritApprox2_def, phiMinDelta_def, phiMin_def]
  field_simp [h1a, h2a]; ring

/-- Quantitative `O(\delta^3)` error bound for `rCrit a \delta - rCritApprox2 a \delta` on
`[0, \delta_0)`. -/
theorem rCrit_sub_approx2_bound {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ δ₀ > 0, δ₀ ≤ deltaCritBound a ∧
      ∃ K > 0, ∀ δ ∈ Ico 0 δ₀, |rCrit a δ - rCritApprox2 a δ| ≤ K * δ ^ 3 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1; have h2a : 0 < 2 - a := by linarith
  obtain ⟨r₀, hr₀_pos, hr₀_sep, C, hC_pos, hbd⟩ := phiCross_sub_approx2_bound ha0 ha1
  set c₁ := (1 - a) * (2 - a) / 2; set c₂ := (1 - a) * (2 - a) ^ 3 / 2
  set α := 2 / ((1 - a) * (2 - a)); set β := 4 / (1 - a) ^ 2; set B := 2 * c₁ + c₂
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hα : 0 < α := by positivity
  have hβ : 0 < β := by positivity
  have hB : 0 < B := by positivity
  set K := (C * B ^ 3 + β * (2 * c₁ * c₂ + c₂ ^ 2) + 1) / (α / 2)
  have hK : 0 < K := by positivity
  set δ₀ := min (deltaCritBound a)
    (min 1 (min (r₀ / B) (min (c₁ / (2 * K)) (α / (4 * β * B)))))
  have hδ₀_pos : 0 < δ₀ := lt_min (deltaCritBound_pos ha0 ha1) (lt_min one_pos
    (lt_min (div_pos hr₀_pos hB) (lt_min (div_pos hc₁ (by positivity))
      (div_pos hα (by positivity)))))
  refine ⟨δ₀, hδ₀_pos, min_le_left _ _, K, hK, fun δ hδ ↦ ?_⟩
  rcases eq_or_lt_of_le hδ.1 with rfl | hδ_pos
  · rw [rCrit_zero, rCritApprox2_def]; simp
  obtain ⟨hδ_crit, hδ_1, hδ_r₀, hδ_c₁, hδ_lin⟩ :
      δ < deltaCritBound a ∧ δ < 1 ∧ δ < r₀ / B ∧ δ < c₁ / (2 * K) ∧
      δ < α / (4 * β * B) := by simpa only [δ₀, lt_min_iff] using hδ.2
  have hKδ2 : K * δ ^ 2 ≤ c₁ / 2 := by
    have h1 : K * δ < c₁ / 2 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * K)).mp hδ_c₁; linarith
    exact (mul_le_mul_of_nonneg_left (by nlinarith) hK.le).trans h1.le
  have hKδ3 : K * δ ^ 3 ≤ c₁ / 2 * δ := by nlinarith
  have hBδ_lt : B * δ < r₀ := by linarith [(lt_div_iff₀ hB).mp hδ_r₀]
  have hδ4_le : δ ^ 4 ≤ δ ^ 3 := by nlinarith [pow_nonneg hδ_pos.le 3]
  have hlin_bd : β * (2 * B * δ) ≤ α / 2 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * β * B)).mp hδ_lin; linarith
  have hstep : ∀ s : ℝ, |s| ≤ K * δ ^ 3 → rCritApprox2 a δ + s ∈ Ico 0 r₀ ∧
      |phiCross a (rCritApprox2 a δ + s) - phiMinDelta a δ - α * s| ≤
        (C * B ^ 3 + β * (2 * c₁ * c₂ + c₂ ^ 2)) * δ ^ 3 + (α / 2) * |s| := by
    intro s hs_bd
    obtain ⟨hs_lo, hs_hi⟩ := abs_le.mp (hs_bd.trans hKδ3)
    have hr₀_eq : rCritApprox2 a δ = c₁ * δ + c₂ * δ ^ 2 := rCritApprox2_def a δ
    have hc₂_le : c₂ * δ ^ 2 ≤ c₂ * δ := mul_le_mul_of_nonneg_left (by nlinarith) hc₂.le
    set r := rCritApprox2 a δ + s
    have hr_nn : 0 ≤ r := by
      dsimp [r]; rw [hr₀_eq]
      have : 0 ≤ c₂ * δ ^ 2 := by positivity
      linarith
    have hr_le_Bδ : r ≤ B * δ := by dsimp [r, B]; rw [hr₀_eq]; linarith
    have hr_mem : r ∈ Ico 0 r₀ := ⟨hr_nn, hr_le_Bδ.trans_lt hBδ_lt⟩
    have herr_cross : |phiCross a r - phiCrossApprox2 a r| ≤ C * B ^ 3 * δ ^ 3 := by
      have hr3 : r ^ 3 ≤ (B * δ) ^ 3 := pow_le_pow_left₀ hr_nn hr_le_Bδ 3
      exact (hbd r hr_mem).trans ((mul_le_mul_of_nonneg_left hr3 hC_pos.le).trans_eq (by ring))
    have hshift := phiCrossApprox2_shift_eq (δ := δ) (s := s) ha1.ne (by linarith)
    have h2r_abs : |2 * (c₁ * δ + c₂ * δ ^ 2) + s| ≤ 2 * B * δ := by
      have : 0 ≤ 2 * (c₁ * δ + c₂ * δ ^ 2) := by positivity
      rw [abs_le]; constructor <;> dsimp [B] <;> linarith
    have hs_quad : |β * (2 * (c₁ * δ + c₂ * δ ^ 2) * s + s ^ 2)| ≤ (α / 2) * |s| := by
      rw [show 2 * (c₁ * δ + c₂ * δ ^ 2) * s + s ^ 2 = s * (2 * (c₁ * δ + c₂ * δ ^ 2) + s) by ring,
        abs_mul, abs_mul, abs_of_pos hβ]
      calc β * (|s| * |2 * (c₁ * δ + c₂ * δ ^ 2) + s|) ≤ β * (|s| * (2 * B * δ)) := by gcongr
        _ = (β * (2 * B * δ)) * |s| := by ring
        _ ≤ (α / 2) * |s| := by gcongr
    have hpoly_bd : |β * (2 * c₁ * c₂ * δ ^ 3 + c₂ ^ 2 * δ ^ 4)| ≤
        β * (2 * c₁ * c₂ + c₂ ^ 2) * δ ^ 3 := by
      rw [abs_of_nonneg (by positivity)]
      calc β * (2 * c₁ * c₂ * δ ^ 3 + c₂ ^ 2 * δ ^ 4)
          ≤ β * (2 * c₁ * c₂ * δ ^ 3 + c₂ ^ 2 * δ ^ 3) := by gcongr
        _ = β * (2 * c₁ * c₂ + c₂ ^ 2) * δ ^ 3 := by ring
    have htri1 : |phiCross a r - phiMinDelta a δ - α * s| ≤ |phiCross a r - phiCrossApprox2 a r| +
        |phiCrossApprox2 a r - phiMinDelta a δ - α * s| := by
      rw [show phiCross a r - phiMinDelta a δ - α * s = (phiCross a r - phiCrossApprox2 a r) +
        (phiCrossApprox2 a r - phiMinDelta a δ - α * s) by ring]; exact abs_add_le _ _
    have htri2 : |phiCrossApprox2 a r - phiMinDelta a δ - α * s| ≤
        |β * (2 * c₁ * c₂ * δ ^ 3 + c₂ ^ 2 * δ ^ 4)| +
        |β * (2 * (c₁ * δ + c₂ * δ ^ 2) * s + s ^ 2)| := by
      rw [show phiCrossApprox2 a r - phiMinDelta a δ - α * s =
        -(β * (2 * c₁ * c₂ * δ ^ 3 + c₂ ^ 2 * δ ^ 4)) -
          β * (2 * (c₁ * δ + c₂ * δ ^ 2) * s + s ^ 2) by dsimp [r]; rw [hshift]; ring]
      exact (abs_sub _ _).trans_eq (by rw [abs_neg])
    exact ⟨hr_mem, by linarith⟩
  have hKδ3_nn : 0 ≤ K * δ ^ 3 := by positivity
  obtain ⟨hm_pos, herr_pos⟩ := hstep (K * δ ^ 3) (by rw [abs_of_nonneg hKδ3_nn])
  obtain ⟨hm_neg, herr_neg⟩ := hstep (-(K * δ ^ 3)) (by rw [abs_neg, abs_of_nonneg hKδ3_nn])
  have hK_eq : α / 2 * K = C * B ^ 3 + β * (2 * c₁ * c₂ + c₂ ^ 2) + 1 := by
    dsimp [K]; field_simp [(half_pos hα).ne']
  have hgap : (C * B ^ 3 + β * (2 * c₁ * c₂ + c₂ ^ 2)) * δ ^ 3 ≤ α / 2 * (K * δ ^ 3) := by
    rw [← mul_assoc, hK_eq]; have : 0 < δ ^ 3 := pow_pos hδ_pos 3; linarith
  have hupper : phiMinDelta a δ ≤ phiCross a (rCritApprox2 a δ + K * δ ^ 3) := by
    have h1 := (abs_le.mp herr_pos).1; rw [abs_of_nonneg hKδ3_nn] at h1; linarith
  have hlower : phiCross a (rCritApprox2 a δ - K * δ ^ 3) ≤ phiMinDelta a δ := by
    have h1 := (abs_le.mp herr_neg).2
    rw [abs_neg, abs_of_nonneg hKδ3_nn, ← sub_eq_add_neg] at h1; linarith
  have hrc := rCrit_spec ha0 ha1 hδ_pos hδ_crit.le
  rw [← hrc.2.2] at hupper hlower
  have hle_pos := ((phiCross_strictMono ha0 ha1).le_iff_le ⟨hrc.1.le, hrc.2.1⟩
    ⟨hm_pos.1, hm_pos.2.le.trans hr₀_sep⟩).mp hupper
  have hle_neg := ((phiCross_strictMono ha0 ha1).le_iff_le (by
    rw [sub_eq_add_neg]; exact ⟨hm_neg.1, hm_neg.2.le.trans hr₀_sep⟩)
    ⟨hrc.1.le, hrc.2.1⟩).mp hlower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Second-order `\delta \to 0^+` asymptotic expansion of `r_{\mathrm{crit}}(a, \delta)`
(`\eqref{eq-rcrit-order2}`, `Corollary~\ref{cor:critical rate}`). -/
theorem cor_critical_rate {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun δ ↦ rCrit a δ - rCritApprox2 a δ) =O[𝓝[>] 0] (fun δ ↦ δ ^ 3) := by
  obtain ⟨δ₀, hδ₀, _, K, _, hbd⟩ := rCrit_sub_approx2_bound ha0 ha1
  refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hδ.1 3)]
  exact hbd δ ⟨hδ.1.le, hδ.2⟩

/-- First-order `\delta \to 0^+` asymptotic expansion of `r_{\mathrm{crit}}(a, \delta)`
(`\eqref{eq-rcrit}`, `Proposition~\ref{prop:critical rate}`). -/
theorem rCrit_asymptotic {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (fun δ ↦ rCrit a δ - (1 - a) * (2 - a) / 2 * δ) =O[𝓝[>] 0] (fun δ ↦ δ ^ 2) := by
  have hquad : (fun δ : ℝ ↦ (1 - a) * (2 - a) ^ 3 / 2 * δ ^ 2) =O[𝓝[>] 0]
      (fun δ ↦ δ ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨|(1 - a) * (2 - a) ^ 3 / 2|, Eventually.of_forall fun δ ↦ ?_⟩
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg δ)]; exact le_rfl
  have hδ3 : (fun δ : ℝ ↦ δ ^ 3) =O[𝓝[>] 0] (fun δ ↦ δ ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Ioo_mem_nhdsGT one_pos] with δ hδ
    simp only [Real.norm_eq_abs, one_mul, abs_of_pos (pow_pos hδ.1 3),
      abs_of_pos (pow_pos hδ.1 2)]
    nlinarith [sq_nonneg δ, hδ.2]
  refine ((cor_critical_rate ha0 ha1).trans hδ3 |>.add hquad).congr'
    (Eventually.of_forall fun δ ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only; rw [rCritApprox2_def]; ring

end CriticalRateAsymptotics

/-! ### 3. Fold Perturbation Asymptotics and Uniform Positivity Near `F_\phi` -/

section FoldPerturbation

/-- Quadratic fold-perturbation sign factor
`Q(a, r, \phi) = (1 - a \phi)(1 - (2 - a) \phi) + 2 r (1 + a \phi)` appearing in the `\rho^{-1}`
coefficient of `\dot u|_{u = u_F(\phi) + \rho}` (`main.tex:550`). -/
def foldPerturbFactor (a r φ : ℝ) : ℝ :=
  (1 - a * φ) * (1 - (2 - a) * φ) + 2 * r * (1 + a * φ)

theorem foldPerturbFactor_def (a r φ : ℝ) :
    foldPerturbFactor a r φ = (1 - a * φ) * (1 - (2 - a) * φ) + 2 * r * (1 + a * φ) :=
  (rfl)

private lemma foldQuad_at_foldU {a r φ : ℝ} (hφ : φ ≠ 0) :
    (1 - φ * foldU a φ) * (foldU a φ - 1) + r * foldU a φ =
      foldPerturbFactor a r φ / (4 * φ) := by
  rw [foldU_def, foldPerturbFactor_def]; field_simp [hφ]; ring

private lemma foldQuad_shift_eq {a r φ ρ : ℝ} (hφ : φ ≠ 0) :
    (1 - φ * (foldU a φ + ρ)) * (foldU a φ + ρ - 1) + r * (foldU a φ + ρ) =
      foldPerturbFactor a r φ / (4 * φ) + ρ * ((1 - a) * φ + r - φ * ρ) := by
  have h0 := foldQuad_at_foldU (a := a) (r := r) hφ
  have h2u : 2 * φ * foldU a φ = 1 + a * φ := by rw [foldU_def]; field_simp [hφ]
  linear_combination h0 - ρ * h2u

theorem foldPerturbFactor_at_fsPhiPlus {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ fsRateBound a) : foldPerturbFactor a r (fsPhiPlus a r) = 0 := by
  have hdisc : 0 ≤ fsDisc a r :=
    (lt_trans (by positivity) (fsDisc_lower_bound ha0 ha1 hr0.le hr)).le
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr
  have h2u : 2 * fsUPlus a r - a ≠ 0 := by linarith [hbd.1]
  have hφ_pos : 0 < fsPhiPlus a r :=
    (lt_trans (by norm_num) (phiMin_mem_Ioo ha0 ha1).1).trans hbd.2.2.2.1
  have hzero := congrArg Prod.fst (fsPoint_zero hr0.le hdisc h2u)
  simp only [fsPoint_def, desingVecField_apply, Prod.fst_zero] at hzero
  have hq : (1 - fsPhiPlus a r * fsUPlus a r) * (fsUPlus a r - 1) + r * fsUPlus a r = 0 :=
    (mul_eq_zero.mp hzero).resolve_left (by linarith [hbd.2.2.1])
  rw [fsUPlus_eq_foldU h2u, foldQuad_at_foldU hφ_pos.ne'] at hq
  exact (div_eq_zero_iff.mp hq).resolve_right (by positivity)

private lemma foldPerturbFactor_sub_eq (a r φ₁ φ₂ : ℝ) :
    foldPerturbFactor a r φ₁ - foldPerturbFactor a r φ₂ =
      (φ₁ - φ₂) * (a * (2 - a) * (φ₁ + φ₂) - (2 - 2 * a * r)) := by
  rw [foldPerturbFactor_def, foldPerturbFactor_def]; ring

private lemma foldPerturbFactor_linear_neg {a r φ₁ φ₂ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr : r ≤ sepRateBound a) (h1 : φ₁ ≤ 1) (h2 : φ₂ < 1) :
    a * (2 - a) * (φ₁ + φ₂) - (2 - 2 * a * r) < 0 := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hprod : 0 < a * (2 - a) := mul_pos ha0 (by linarith)
  have hsum : φ₁ + φ₂ < 2 := by linarith
  rw [sepRateBound_def] at hr
  have hr_bd : 2 * a * r ≤ 2 * (1 - a) ^ 2 / 32 := by nlinarith
  have hid : a * (2 - a) * 2 - (2 - 2 * a * r) = -2 * (1 - a) ^ 2 + 2 * a * r := by ring
  nlinarith [sq_pos_of_pos h1a, mul_lt_mul_of_pos_left hsum hprod]

theorem foldPerturbFactor_sign {a r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hr0 : 0 < r)
    (hr : r ≤ sepRateBound a) :
    ∀ φ ≤ 1, (φ < fsPhiPlus a r → 0 < foldPerturbFactor a r φ) ∧
      (fsPhiPlus a r < φ → foldPerturbFactor a r φ < 0) := by
  intro φ hφ
  have hr_fs := hr.trans sepRateBound_le_fsRateBound
  have hbd := fsUPlus_bounds ha0 ha1 hr0 hr_fs
  have hlin := foldPerturbFactor_linear_neg ha0 ha1 hr hφ hbd.2.2.2.2
  have hsub : foldPerturbFactor a r φ =
      (φ - fsPhiPlus a r) * (a * (2 - a) * (φ + fsPhiPlus a r) - (2 - 2 * a * r)) := by
    have hz := foldPerturbFactor_at_fsPhiPlus ha0 ha1 hr0 hr_fs
    linarith [foldPerturbFactor_sub_eq a r φ (fsPhiPlus a r)]
  rw [hsub]
  exact ⟨fun hlt ↦ mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hlin,
    fun hgt ↦ mul_neg_of_pos_of_neg (sub_pos.mpr hgt) hlin⟩

/-- Laurent expansion of `\dot u|_{u = u_F(\phi) + \rho}` as `\rho \to 0^+` (`main.tex:550`). -/
theorem prop5_fold_perturbation_asymptotic {a r φ : ℝ} (hφ : 0 < φ) :
    (fun ρ ↦ rampedReducedPreyFlow a r (foldU a φ + ρ, φ) -
      (-(1 - a * φ) * foldPerturbFactor a r φ / (16 * φ ^ 3 * ρ))) =O[𝓝[>] 0]
      (fun _ ↦ (1 : ℝ)) := by
  set u₀ := foldU a φ
  set rem : ℝ → ℝ := fun ρ ↦ -((u₀ - a) * ((1 - a) * φ + r - φ * ρ) +
    (foldPerturbFactor a r φ / (4 * φ) + ρ * ((1 - a) * φ + r - φ * ρ))) / (2 * φ)
  set M : ℝ := (|u₀ - a| * (|(1 - a) * φ + r| + φ) +
    (|foldPerturbFactor a r φ / (4 * φ)| + (|(1 - a) * φ + r| + φ))) / (2 * φ)
  refine Asymptotics.isBigO_iff.mpr ⟨M, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ hρ
  have hden : 1 + a * φ - 2 * φ * (u₀ + ρ) = -2 * φ * ρ := by
    dsimp [u₀]; rw [foldU_def]; field_simp [hφ.ne']; ring
  have hid : rampedReducedPreyFlow a r (u₀ + ρ, φ) -
      (-(1 - a * φ) * foldPerturbFactor a r φ / (16 * φ ^ 3 * ρ)) = rem ρ := by
    rw [rampedReducedPreyFlow_apply, hden, foldQuad_shift_eq (a := a) (r := r) (ρ := ρ) hφ.ne']
    dsimp [u₀, rem]; rw [foldU_def, foldPerturbFactor_def]
    field_simp [hφ.ne', hρ.1.ne']; ring
  rw [hid, Real.norm_eq_abs, norm_one, mul_one]
  have hlin : |(1 - a) * φ + r - φ * ρ| ≤ |(1 - a) * φ + r| + φ := by
    have h1 := abs_sub ((1 - a) * φ + r) (φ * ρ)
    rw [abs_mul, abs_of_pos hφ, abs_of_pos hρ.1] at h1; nlinarith [hρ.2]
  have hterm1 : |(u₀ - a) * ((1 - a) * φ + r - φ * ρ)| ≤
      |u₀ - a| * (|(1 - a) * φ + r| + φ) := (abs_mul _ _).trans_le
    (mul_le_mul_of_nonneg_left hlin (abs_nonneg _))
  have hterm2 : |foldPerturbFactor a r φ / (4 * φ) + ρ * ((1 - a) * φ + r - φ * ρ)| ≤
      |foldPerturbFactor a r φ / (4 * φ)| + (|(1 - a) * φ + r| + φ) := by
    have h1 := abs_add_le (foldPerturbFactor a r φ / (4 * φ)) (ρ * ((1 - a) * φ + r - φ * ρ))
    rw [abs_mul, abs_of_pos hρ.1] at h1
    nlinarith [hρ.2, abs_nonneg ((1 - a) * φ + r - φ * ρ)]
  dsimp [rem, M]
  rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * φ)]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hterm1 hterm2))
    (by positivity)

/-- Uniform positivity of `rampedReducedPreyFlow` immediately to the right of the fold curve
`F_\phi` on any compact `\phi`-interval `[\phi, \phi_{\mathrm{hi}}] \subset (\phi^*(a, r), 1)`. -/
theorem rampedReducedPreyFlow_pos_near_fold {a r φ φ_hi : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hr0 : 0 < r) (hr : r ≤ sepRateBound a) (hφ_star : fsPhiPlus a r < φ) (hφ_le : φ ≤ φ_hi)
    (hφ_hi : φ_hi < 1) :
    ∃ ρ₀ > 0, ∀ φ' ∈ Icc φ φ_hi, ∀ u ∈ Ioo (foldU a φ') (foldU a φ' + ρ₀),
      0 < rampedReducedPreyFlow a r (u, φ') := by
  have hbd := fsUPlus_bounds ha0 ha1 hr0 (hr.trans sepRateBound_le_fsRateBound)
  have hφ_lt1 : φ < 1 := hφ_le.trans_lt hφ_hi
  have hQ_neg : foldPerturbFactor a r φ < 0 :=
    (foldPerturbFactor_sign ha0 ha1 hr0 hr φ hφ_lt1.le).2 hφ_star
  refine ⟨(-foldPerturbFactor a r φ) / (8 * (1 + r)), div_pos (neg_pos.mpr hQ_neg) (by positivity),
    fun φ' hφ' u hu ↦ ?_⟩
  set ρ := u - foldU a φ'
  have hρ_pos : 0 < ρ := sub_pos.mpr hu.1
  have hρ_lt : ρ < (-foldPerturbFactor a r φ) / (8 * (1 + r)) := by dsimp [ρ]; linarith [hu.2]
  have hu_eq : u = foldU a φ' + ρ := by dsimp [ρ]; ring
  have hφ'_pos : 0 < φ' := ((phiMin_mem_Ioo ha0 ha1).1.trans' (by norm_num)).trans
    (hbd.2.2.2.1.trans (hφ_star.trans_le hφ'.1))
  have hφ'_lt1 : φ' < 1 := hφ'.2.trans_lt hφ_hi
  have hQ'_le : foldPerturbFactor a r φ' ≤ foldPerturbFactor a r φ := by
    have hlin := foldPerturbFactor_linear_neg ha0 ha1 hr hφ'_lt1.le hφ_lt1
    have hnp := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hφ'.1) hlin.le
    linarith [foldPerturbFactor_sub_eq a r φ' φ]
  have hden_neg : 1 + a * φ' - 2 * φ' * u < 0 := by
    rw [show 1 + a * φ' - 2 * φ' * u = -2 * φ' * ρ by
      rw [hu_eq, foldU_def]; field_simp [hφ'_pos.ne']; ring]; nlinarith
  have hua : 0 < u - a := by
    have h1 : 0 < (1 - a * φ') / (2 * φ') := div_pos (by nlinarith) (by positivity)
    rw [hu_eq, foldU_def]
    calc 0 < (1 - a * φ') / (2 * φ') + ρ := add_pos h1 hρ_pos
      _ = (1 + a * φ') / (2 * φ') + ρ - a := by field_simp [hφ'_pos.ne']; ring
  have hq : (1 - φ' * u) * (u - 1) + r * u =
      foldPerturbFactor a r φ' / (4 * φ') + ρ * ((1 - a) * φ' + r - φ' * ρ) := by
    rw [hu_eq]; exact foldQuad_shift_eq hφ'_pos.ne'
  have hq_div : foldPerturbFactor a r φ' / (4 * φ') ≤ foldPerturbFactor a r φ / 4 := by
    have h1 : foldPerturbFactor a r φ' / (4 * φ') ≤ foldPerturbFactor a r φ / (4 * φ') :=
      div_le_div_of_nonneg_right hQ'_le (by positivity)
    have h2 : foldPerturbFactor a r φ / (4 * φ') ≤ foldPerturbFactor a r φ / 4 := by
      rw [div_le_div_iff₀ (by positivity) zero_lt_four]; nlinarith
    exact h1.trans h2
  have hq_rem : ρ * ((1 - a) * φ' + r - φ' * ρ) < (-foldPerturbFactor a r φ) / 8 := by
    have h1 : ρ * ((1 - a) * φ' + r - φ' * ρ) ≤ ρ * (1 + r) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hρ_pos.le
    have h2 : ρ * (1 + r) < (-foldPerturbFactor a r φ) / 8 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 8 * (1 + r))).mp hρ_lt; linarith
    exact h1.trans_lt h2
  have hq_neg : (1 - φ' * u) * (u - 1) + r * u < 0 := by rw [hq]; linarith
  rw [rampedReducedPreyFlow_apply]
  exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hua hq_neg) hden_neg

end FoldPerturbation

/-! ### 4. Proof-Step Erratum (`main.tex:552`) and Remarks -/

section ErratumAndRemarks

/-- Case-1 minor proof-step erratum (`main.tex:552`): in item 1 of the proof of Proposition 5,
the source claims `\phi_{\min,\delta} > \phi^*(a, r)` for `r < r_{\mathrm{crit}}`. In fact, at
`r = r_{\mathrm{crit}}` we have `\phi_{\min,\delta} = \phi_{\mathrm{cross}}(a, r_{\mathrm{crit}})
< \phi^*(a, r_{\mathrm{crit}})`, so `\phi_{\min,\delta} < \phi^*(a, r)` and
`foldPerturbFactor a r (\phi_{\min,\delta}) > 0` persist for all `r` in a left neighborhood
`(r_0, r_{\mathrm{crit}}(a, \delta))`. -/
theorem erratum_prop5_proof_phiMinDelta_lt_phiStar {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hδ : δ ∈ Ioo 0 (deltaCritBound a)) :
    ∃ r₀ ∈ Ico 0 (rCrit a δ), ∀ r ∈ Ioo r₀ (rCrit a δ),
      0 < r ∧ r < rCrit a δ ∧ phiMinDelta a δ < fsPhiPlus a r ∧
      0 < foldPerturbFactor a r (phiMinDelta a δ) := by
  set rc := rCrit a δ
  have hrc := rCrit_spec ha0 ha1 hδ.1 hδ.2.le
  have hbd := phiCross_bounds ha0 ha1 hrc.1 hrc.2.1; rw [hrc.2.2] at hbd
  have hgap : 0 < fsPhiPlus a rc - phiMinDelta a δ := sub_pos.mpr hbd.2.1
  have hrc_fs : rc ∈ Icc 0 (fsRateBound a) := ⟨hrc.1.le, hrc.2.1.trans sepRateBound_le_fsRateBound⟩
  obtain ⟨η, hη, hcont⟩ := Metric.continuousWithinAt_iff.mp
    (fsPhiPlus_continuousOn ha0 ha1 rc hrc_fs) (fsPhiPlus a rc - phiMinDelta a δ) hgap
  have hφ_lt1 : phiMinDelta a δ < 1 := by
    rw [phiMinDelta_def]; linarith [hδ.2, deltaCritBound_lt_one_sub_phiMin ha0 ha1]
  refine ⟨max 0 (rc - η), ⟨le_max_left _ _, max_lt hrc.1 (sub_lt_self rc hη)⟩, fun r hr ↦ ?_⟩
  have hr_pos : 0 < r := (le_max_left (0 : ℝ) (rc - η)).trans_lt hr.1
  have hr_sep : r ≤ sepRateBound a := hr.2.le.trans hrc.2.1
  have hr_fs : r ∈ Icc 0 (fsRateBound a) := ⟨hr_pos.le, hr_sep.trans sepRateBound_le_fsRateBound⟩
  have hdist : dist r rc < η := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr.2), neg_sub]
    linarith [le_max_right (0 : ℝ) (rc - η), hr.1]
  have hφ_star : phiMinDelta a δ < fsPhiPlus a r := by
    have h := hcont hr_fs hdist; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
  exact ⟨hr_pos, hr.2, hφ_star,
    (foldPerturbFactor_sign ha0 ha1 hr_pos hr_sep (phiMinDelta a δ) hφ_lt1.le).1 hφ_star⟩

/-- Coexistence biomass remark (`main.tex:361-363`): along the extended coexistence curve
`S_\phi = (1, (1 - \phi)(1 - a), \phi)`, total biomass `u + v = 1 + (1 - \phi)(1 - a)` is
strictly decreasing in `\phi` for `a < 1`, attaining its unique maximum on
`[\phi_{\min}, \phi_{\max}]` at `\phi_{\min}` (and on `[\phi_{\min,\delta}, \phi_{\max,\delta}]`
at `\phi_{\min,\delta}`). -/
theorem remark_totalBiomass_max_at_phiMin {a : ℝ} (ha1 : a < 1) :
    (∀ φ, (extEqS a φ).1 + (extEqS a φ).2.1 = 1 + (1 - φ) * (1 - a)) ∧
    StrictAnti (fun φ ↦ (extEqS a φ).1 + (extEqS a φ).2.1) ∧
    (∀ φ ∈ Icc (phiMin a) phiMax,
      (extEqS a φ).1 + (extEqS a φ).2.1 ≤ (extEqS a (phiMin a)).1 + (extEqS a (phiMin a)).2.1 ∧
      ((extEqS a φ).1 + (extEqS a φ).2.1 =
        (extEqS a (phiMin a)).1 + (extEqS a (phiMin a)).2.1 ↔ φ = phiMin a)) ∧
    (∀ δ, ∀ φ ∈ Icc (phiMinDelta a δ) (phiMaxDelta δ),
      (extEqS a φ).1 + (extEqS a φ).2.1 ≤
        (extEqS a (phiMinDelta a δ)).1 + (extEqS a (phiMinDelta a δ)).2.1 ∧
      ((extEqS a φ).1 + (extEqS a φ).2.1 =
        (extEqS a (phiMinDelta a δ)).1 + (extEqS a (phiMinDelta a δ)).2.1 ↔
        φ = phiMinDelta a δ)) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have heq : ∀ φ, (extEqS a φ).1 + (extEqS a φ).2.1 = 1 + (1 - φ) * (1 - a) := fun φ ↦ by
    simp [extEqS_apply]
  have hanti : StrictAnti (fun φ ↦ (extEqS a φ).1 + (extEqS a φ).2.1) := by
    intro φ₁ φ₂ hlt; dsimp only; rw [heq φ₁, heq φ₂]; nlinarith
  refine ⟨heq, hanti, fun φ hφ ↦ ⟨hanti.antitone hφ.1, ⟨fun h ↦ hanti.injective h,
    fun h ↦ by rw [h]⟩⟩, fun δ φ hφ ↦ ⟨hanti.antitone hφ.1, ⟨fun h ↦ hanti.injective h,
    fun h ↦ by rw [h]⟩⟩⟩

/-- Degeneration as `a \to 1^-` (`main.tex:420-421`):
1. `r_{\mathrm{crit}, 2}(1, \delta) = 0` and tends to `0` as `a \to 1^-`.
2. For `0 < a < 1` and `\delta \in (0, \delta_{\mathrm{crit}}(a))`,
   `r_{\mathrm{crit}}(a, \delta) < (1 - a)^2 / 32`, so admissible families satisfy
   `r_{\mathrm{crit}}(a, \delta(a)) \to 0^+` as `a \to 1^-`.
3. For fixed `r \in (0, 4)`, there is `a_0 \in (0, 1)` with `\Delta(a, r) < 0` and
   `r_{\mathrm{sep}}(a) < r` for all `a \in (a_0, 1)`. -/
theorem remark_tipping_as_a_to_one :
    ((∀ δ, rCritApprox2 1 δ = 0) ∧
      ∀ δ, Tendsto (fun a ↦ rCritApprox2 a δ) (𝓝[<] 1) (𝓝 0)) ∧
    ((∀ {a δ : ℝ}, 0 < a → a < 1 → δ ∈ Ioo 0 (deltaCritBound a) →
      rCrit a δ < (1 - a) ^ 2 / 32) ∧
      ∀ δ : ℝ → ℝ, (∀ᶠ a in 𝓝[<] 1, δ a ∈ Ioo 0 (deltaCritBound a)) →
        Tendsto (fun a ↦ rCrit a (δ a)) (𝓝[<] 1) (𝓝[>] 0)) ∧
    (∀ {r : ℝ}, r ∈ Ioo 0 4 →
      ∃ a₀ ∈ Ioo 0 1, ∀ a ∈ Ioo a₀ 1, fsDisc a r < 0 ∧ sepRateBound a < r) := by
  refine ⟨⟨fun δ ↦ ?_, fun δ ↦ ?_⟩, ⟨fun {a δ} ha0 ha1 hδ ↦ ?_, fun δ hδ ↦ ?_⟩, fun {r} hr ↦ ?_⟩
  · rw [rCritApprox2_def]; simp
  · have hcont : Continuous (fun a : ℝ ↦ rCritApprox2 a δ) := by
      simp_rw [rCritApprox2_def]; fun_prop
    have hval : rCritApprox2 1 δ = 0 := by rw [rCritApprox2_def]; simp
    exact (hcont.tendsto' 1 0 hval).mono_left nhdsWithin_le_nhds
  · rw [← sepRateBound_def]; exact rCrit_lt_sepRateBound ha0 ha1 hδ.1 hδ.2
  · rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have htop : Tendsto (fun a : ℝ ↦ (1 - a) ^ 2 / 32) (𝓝[<] 1) (𝓝 0) :=
        ((by fun_prop : Continuous fun a : ℝ ↦ (1 - a) ^ 2 / 32).tendsto' 1 0
          (by norm_num)).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hδ] with a ha hδa
        exact (rCrit_spec ha.1 ha.2 hδa.1 hδa.2.le).1.le
      · filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hδ] with a ha hδa
        exact (rCrit_lt_sepRateBound ha.1 ha.2 hδa.1 hδa.2).le.trans (by rw [sepRateBound_def])
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one, hδ] with a ha hδa
      exact (rCrit_spec ha.1 ha.2 hδa.1 hδa.2.le).1
  · have hdisc_cont : Continuous (fun a : ℝ ↦ fsDisc a r) := by simp_rw [fsDisc_def]; fun_prop
    have hsep_cont : Continuous (fun a : ℝ ↦ sepRateBound a) := by
      simp_rw [sepRateBound_def]; fun_prop
    have hev1 : ∀ᶠ a in 𝓝[<] 1, fsDisc a r < 0 := (hdisc_cont.tendsto 1).mono_left
      nhdsWithin_le_nhds |>.eventually (Iio_mem_nhds (by rw [fsDisc_def]; nlinarith [hr.1, hr.2]))
    have hev2 : ∀ᶠ a in 𝓝[<] 1, sepRateBound a < r := (hsep_cont.tendsto 1).mono_left
      nhdsWithin_le_nhds |>.eventually (Iio_mem_nhds (by rw [sepRateBound_def]; nlinarith [hr.1]))
    obtain ⟨a₁, ha₁_lt, ha₁_sub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp (hev1.and hev2)
    refine ⟨max (1 / 2) a₁, ⟨by norm_num, max_lt (by norm_num) ha₁_lt⟩, fun a ha ↦
      ha₁_sub ⟨(le_max_right (1 / 2) a₁).trans_lt ha.1, ha.2⟩⟩

end ErratumAndRemarks

end Papers.arxiv_2610_12319
