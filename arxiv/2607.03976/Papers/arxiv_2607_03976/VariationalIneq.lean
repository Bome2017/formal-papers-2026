module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Sezer, Shanukie Vithana, Sara
   Hastings-Simon, Souren Iwazian, "A Static Mean Field Game for Optimal Renewable Energy
   Investment", arXiv:2607.03976, https://arxiv.org/abs/2607.03976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_03976.Defs

/-!
# Variational Inequality Characterization of Static MFG Solutions

This module formalizes the variational inequality necessary condition (Theorem 2, `thm:MFE`)
and the sufficiency / equivalence characterizations under boundary total-capacity or constant
capacity constraints (Remark 1, `rmk:additionalconstraints`) from Sezer, Vithana, Hastings-Simon,
and Iwazian (`arXiv:2607.03976`).

## Main declarations

- `Papers.arxiv_2607_03976.sum_payoffF_mul_eq_sum_tildeF_mul`: pairing identity between the
  full action payoff $F(\cdot, \mu)$ against $m$ and the marginal site payoff $\tilde{F}$
  against $\tilde{m}$.
- `Papers.arxiv_2607_03976.tildeF_ge_of_saturated`,
  `Papers.arxiv_2607_03976.tildeF_le_of_not_saturated`,
  `Papers.arxiv_2607_03976.tildeF_eq_sSup_of_not_saturated_pos`: marginal site payoff
  comparisons across saturated and unsaturated locations for an MFG solution.
- `Papers.arxiv_2607_03976.variationalIneq_tildeF_of_isMFGSolution`,
  `Papers.arxiv_2607_03976.variationalIneq_of_isMFGSolution`: repaired variational inequality
  necessary condition under `IsFeasibleDensity cap cMax m`, handling `cMax = 0`,
  `saturatedSites = ∅`, and `(saturatedSites)ᶜ = ∅`, and relaxing the strict inequality claim in
  the source proof to `≤`.
- `Papers.arxiv_2607_03976.isMFGSolution_iff_variationalIneq_of_sum_eq_cMaxCap`,
  `Papers.arxiv_2607_03976.isMFGSolution_of_variationalIneq_of_sum_eq_cMinCap`,
  `Papers.arxiv_2607_03976.isMFGSolution_iff_variationalIneq_of_const_cap`: direct two-site
  mass-shift characterizations at total capacity $\tilde{C}$, $\tilde{c}$, and constant action
  capacity $c^1 = c^k$.

## Source correspondence

- `StaticMFG.tex:350-355` and `StaticMFG.tex:1638-1708`:
  `variationalIneq_of_isMFGSolution` and supporting `tildeF` comparisons.
- `StaticMFG.tex:359-373`:
  `isMFGSolution_iff_variationalIneq_of_sum_eq_cMaxCap`,
  `isMFGSolution_of_variationalIneq_of_sum_eq_cMinCap`, and
  `isMFGSolution_iff_variationalIneq_of_const_cap`.

## Source repairs

- `StaticMFG.tex:351`: Theorem 2 writes "$\tilde{m}$ satisfies (1)" (the total capacity constraint)
  instead of the site density constraint `IsFeasibleDensity cap cMax m`; `StaticMFG.tex:1645`
  uses $\tilde{m}(x) \le C_{\max}$, so the density hypothesis is required.
- `StaticMFG.tex:1665`: the proof claims strict inequality
  $\inf_{X_{\max}} \tilde{F} - \sup_{X_{\max}^c} \tilde{F} > 0$, whereas MFG equilibrium only
  implies weak inequality `≤` (`tildeF_ge_of_saturated`), and empty `saturatedSites` or empty
  complement must be handled separately.
- `StaticMFG.tex:361`: `cMin ∈ Set.range cap` (equivalently `∃ j, cap j < cMaxCap`) is needed
  for the necessity direction of `isMFGSolution_iff_variationalIneq_of_sum_eq_cMaxCap`.
-/

public section

open scoped BigOperators
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_03976

section VariationalInequality

variable {ιC ιX Ω : Type*}

private lemma tildeMu_nonneg [Fintype ιC] {cap : ιC → ℝ} (hcap : ∀ i, 0 ≤ cap i)
    {μ : ιC × ιX → ℝ} (hμ : ∀ p, 0 ≤ μ p) (x : ιX) : 0 ≤ tildeMu cap μ x := by
  rw [tildeMu_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcap i) (hμ (i, x))

private lemma exists_pos_of_tildeMu_pos [Fintype ιC] {cap : ιC → ℝ} (hcap : ∀ i, 0 < cap i)
    {μ : ιC × ιX → ℝ} {x : ιX} (hx : 0 < tildeMu cap μ x) : ∃ i : ιC, 0 < μ (i, x) := by
  by_contra! hle
  have hsum_le : tildeMu cap μ x ≤ 0 := by
    rw [tildeMu_apply]
    exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hcap i).le (hle i)
  exact not_lt_of_ge hsum_le hx

private lemma sum_tildeMu_eq [Fintype ιC] [Fintype ιX] (cap : ιC → ℝ) (μ : ιC × ιX → ℝ) :
    ∑ x : ιX, tildeMu cap μ x = ∑ p : ιC × ιX, cap p.1 * μ p := by
  calc ∑ x : ιX, tildeMu cap μ x
      = ∑ x : ιX, ∑ i : ιC, cap i * μ (i, x) := by simp only [tildeMu_apply]
    _ = ∑ i : ιC, ∑ x : ιX, cap i * μ (i, x) := Finset.sum_comm
    _ = ∑ p : ιC × ιX, cap p.1 * μ p :=
        (Fintype.sum_prod_type (fun p : ιC × ιX ↦ cap p.1 * μ p)).symm

private lemma cMax_pos_of_feasible [Fintype ιC] [Fintype ιX] {cap : ιC → ℝ}
    (hcap : ∀ i, 0 < cap i) {cMax : ℝ} {μ : ιC × ιX → ℝ} (hμ : IsProbDist μ)
    (hfeas : IsFeasibleDensity cap cMax μ) : 0 < cMax := by
  obtain ⟨⟨i, x⟩, hpos⟩ := hμ.exists_pos
  have h1 : 0 < cap i * μ (i, x) := mul_pos (hcap i) hpos
  have h2 : cap i * μ (i, x) ≤ tildeMu cap μ x := by
    rw [tildeMu_apply]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hcap j).le (hμ.nonneg (j, x)))
      (Finset.mem_univ i)
  exact lt_of_lt_of_le (lt_of_lt_of_le h1 h2) (isFeasibleDensity_iff.mp hfeas x)

private lemma tildeMu_pos_of_pos [Fintype ιC] {cap : ιC → ℝ} (hcap : ∀ i, 0 < cap i)
    {μ : ιC × ιX → ℝ} (hμ : ∀ p, 0 ≤ μ p) {i : ιC} {x : ιX} (hi : 0 < μ (i, x)) :
    0 < tildeMu cap μ x := by
  have h1 : 0 < cap i * μ (i, x) := mul_pos (hcap i) hi
  have h2 : cap i * μ (i, x) ≤ tildeMu cap μ x := by
    rw [tildeMu_apply]
    exact Finset.single_le_sum (fun j _ ↦ mul_nonneg (hcap j).le (hμ (j, x)))
      (Finset.mem_univ i)
  exact lt_of_lt_of_le h1 h2

private lemma cap_eq_cMaxCap_of_pos [Fintype ιC] [Fintype ιX] {cap : ιC → ℝ} {cMaxCap : ℝ}
    {μ : ιC × ιX → ℝ} (hcap_le : ∀ i, cap i ≤ cMaxCap) (hμ : IsProbDist μ)
    (hsum : ∑ x : ιX, tildeMu cap μ x = cMaxCap) {i : ιC} {x : ιX}
    (hpos : 0 < μ (i, x)) : cap i = cMaxCap := by
  have htot : ∑ p : ιC × ιX, (cMaxCap - cap p.1) * μ p = 0 := by
    calc ∑ p : ιC × ιX, (cMaxCap - cap p.1) * μ p
        = ∑ p : ιC × ιX, (cMaxCap * μ p - cap p.1 * μ p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          ring
      _ = cMaxCap * (∑ p : ιC × ιX, μ p) - ∑ p : ιC × ιX, cap p.1 * μ p := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = cMaxCap * 1 - ∑ x : ιX, tildeMu cap μ x := by
          rw [hμ.sum_eq_one, sum_tildeMu_eq]
      _ = 0 := by
          rw [hsum]
          ring
  have hnonneg : ∀ p ∈ (Finset.univ : Finset (ιC × ιX)), 0 ≤ (cMaxCap - cap p.1) * μ p :=
    fun p _ ↦ mul_nonneg (sub_nonneg.mpr (hcap_le p.1)) (hμ.nonneg p)
  have hzero : (cMaxCap - cap i) * μ (i, x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htot (i, x) (Finset.mem_univ (i, x))
  rcases mul_eq_zero.mp hzero with hdiff | hmu
  · exact (sub_eq_zero.mp hdiff).symm
  · exact absurd hmu hpos.ne'

private lemma cap_eq_cMin_of_pos [Fintype ιC] [Fintype ιX] {cap : ιC → ℝ} {cMin : ℝ}
    {μ : ιC × ιX → ℝ} (hcap_ge : ∀ i, cMin ≤ cap i) (hμ : IsProbDist μ)
    (hsum : ∑ x : ιX, tildeMu cap μ x = cMin) {i : ιC} {x : ιX}
    (hpos : 0 < μ (i, x)) : cap i = cMin := by
  have htot : ∑ p : ιC × ιX, (cap p.1 - cMin) * μ p = 0 := by
    calc ∑ p : ιC × ιX, (cap p.1 - cMin) * μ p
        = ∑ p : ιC × ιX, (cap p.1 * μ p - cMin * μ p) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          ring
      _ = (∑ p : ιC × ιX, cap p.1 * μ p) - cMin * (∑ p : ιC × ιX, μ p) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ x : ιX, tildeMu cap μ x) - cMin * 1 := by
          rw [hμ.sum_eq_one, sum_tildeMu_eq]
      _ = 0 := by
          rw [hsum]
          ring
  have hnonneg : ∀ p ∈ (Finset.univ : Finset (ιC × ιX)), 0 ≤ (cap p.1 - cMin) * μ p :=
    fun p _ ↦ mul_nonneg (sub_nonneg.mpr (hcap_ge p.1)) (hμ.nonneg p)
  have hzero : (cap i - cMin) * μ (i, x) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp htot (i, x) (Finset.mem_univ (i, x))
  rcases mul_eq_zero.mp hzero with hdiff | hmu
  · exact sub_eq_zero.mp hdiff
  · exact absurd hmu hpos.ne'

private lemma sum_tildeMu_eq_const_cap [Fintype ιC] [Fintype ιX] {cap : ιC → ℝ} {c₀ : ℝ}
    (hcap : ∀ i, cap i = c₀) {m : ιC × ιX → ℝ} (hm : IsProbDist m) :
    ∑ x : ιX, tildeMu cap m x = c₀ := by
  rw [sum_tildeMu_eq]
  simp_rw [hcap]
  rw [← Finset.mul_sum, hm.sum_eq_one, mul_one]

/-- Pairing identity equating the expected agent payoff against `m` to the marginal site payoff
pairing against `tildeMu cap m`. -/
theorem sum_payoffF_mul_eq_sum_tildeF_mul [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ) (μ m : ιC × ιX → ℝ) :
    ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * m p =
      ∑ x : ιX, tildeF P W lam sig (tildeMu cap μ) x * tildeMu cap m x := by
  calc ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * m p
      = ∑ i : ιC, ∑ x : ιX, payoffF P W cap lam sig (i, x) μ * m (i, x) :=
        Fintype.sum_prod_type _
    _ = ∑ x : ιX, ∑ i : ιC, payoffF P W cap lam sig (i, x) μ * m (i, x) :=
        Finset.sum_comm
    _ = ∑ x : ιX, tildeF P W lam sig (tildeMu cap μ) x * tildeMu cap m x := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [payoffF_apply, tildeMu_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

/-- At an MFG solution with strictly positive capacities and `0 < cMax`, the marginal payoff at
any saturated site dominates the marginal payoff at any unsaturated site. -/
theorem tildeF_ge_of_saturated [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ}
    {μ : ιC × ιX → ℝ} {x y : ιX}
    (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hcap : ∀ i, 0 < cap i) (hcMax : 0 < cMax)
    (hx : x ∈ saturatedSites cap cMax μ) (hy : y ∉ saturatedSites cap cMax μ) :
    tildeF P W lam sig (tildeMu cap μ) y ≤ tildeF P W lam sig (tildeMu cap μ) x := by
  obtain ⟨_, hfeas, hsat, _⟩ := (isMFGSolution_def P W cap lam sig cMax μ).mp hμ
  have hx_eq : tildeMu cap μ x = cMax := (mem_saturatedSites_iff).mp hx
  have hx_pos : 0 < tildeMu cap μ x := hx_eq.symm ▸ hcMax
  obtain ⟨i, hi⟩ := exists_pos_of_tildeMu_pos hcap hx_pos
  have hy_lt : tildeMu cap μ y < cMax := by
    refine lt_of_le_of_ne (isFeasibleDensity_iff.mp hfeas y) ?_
    simpa [mem_saturatedSites_iff] using hy
  have hle : payoffF P W cap lam sig (i, y) μ ≤ payoffF P W cap lam sig (i, x) μ :=
    (hsat x hx i hi).1 i y hy_lt
  simp only [payoffF_apply] at hle
  exact le_of_mul_le_mul_left hle (hcap i)

/-- At an MFG solution with strictly positive capacities, any unsaturated site carrying positive
aggregated mass attains at least the marginal payoff of every unsaturated site. -/
theorem tildeF_le_of_not_saturated [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ}
    {μ : ιC × ιX → ℝ} {x y : ιX}
    (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hcap : ∀ i, 0 < cap i)
    (hx : x ∉ saturatedSites cap cMax μ) (hx_pos : 0 < tildeMu cap μ x)
    (hy : y ∉ saturatedSites cap cMax μ) :
    tildeF P W lam sig (tildeMu cap μ) y ≤ tildeF P W lam sig (tildeMu cap μ) x := by
  obtain ⟨i, hi⟩ := exists_pos_of_tildeMu_pos hcap hx_pos
  obtain ⟨_, hfeas, _, hunsat⟩ := (isMFGSolution_iff P).mp hμ
  have hx_lt : tildeMu cap μ x < cMax :=
    lt_of_le_of_ne (hfeas x) (by simpa [mem_saturatedSites_iff] using hx)
  have hy_lt : tildeMu cap μ y < cMax :=
    lt_of_le_of_ne (hfeas y) (by simpa [mem_saturatedSites_iff] using hy)
  have hle : payoffF P W cap lam sig (i, y) μ ≤ payoffF P W cap lam sig (i, x) μ :=
    hunsat x hx_lt i hi i y hy_lt
  simp only [payoffF_apply] at hle
  exact le_of_mul_le_mul_left hle (hcap i)

/-- At an MFG solution with strictly positive capacities, the marginal site payoff at any
unsaturated site with positive aggregated mass equals the supremum of marginal payoffs over
unsaturated sites, regardless of the sign of that supremum. -/
theorem tildeF_eq_sSup_of_not_saturated_pos [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ}
    {μ : ιC × ιX → ℝ} {x : ιX}
    (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hcap : ∀ i, 0 < cap i)
    (hx : x ∉ saturatedSites cap cMax μ) (hx_pos : 0 < tildeMu cap μ x) :
    tildeF P W lam sig (tildeMu cap μ) x =
      sSup {r : ℝ | ∃ y ∉ saturatedSites cap cMax μ,
        r = tildeF P W lam sig (tildeMu cap μ) y} := by
  let S : Set ℝ := {r : ℝ | ∃ y ∉ saturatedSites cap cMax μ,
    r = tildeF P W lam sig (tildeMu cap μ) y}
  have hne : S.Nonempty := ⟨tildeF P W lam sig (tildeMu cap μ) x, x, hx, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨tildeF P W lam sig (tildeMu cap μ) x, ?_⟩
    rintro r ⟨y, hy, rfl⟩
    exact tildeF_le_of_not_saturated hμ hcap hx hx_pos hy
  exact le_antisymm (le_csSup hbdd ⟨x, hx, rfl⟩)
    (csSup_le hne fun r ⟨y, hy, hr⟩ ↦ hr ▸ tildeF_le_of_not_saturated hμ hcap hx hx_pos hy)

/-- Marginal site-payoff variational inequality satisfied by every MFG solution against any
density-feasible probability distribution with matching total aggregated capacity. -/
theorem variationalIneq_tildeF_of_isMFGSolution [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ}
    {μ m : ιC × ιX → ℝ}
    (hcap : ∀ i, 0 < cap i)
    (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hm : IsProbDist m)
    (hm_feas : IsFeasibleDensity cap cMax m)
    (hsum : ∑ x : ιX, tildeMu cap m x = ∑ x : ιX, tildeMu cap μ x) :
    ∑ x : ιX, tildeF P W lam sig (tildeMu cap μ) x * tildeMu cap m x ≤
      ∑ x : ιX, tildeF P W lam sig (tildeMu cap μ) x * tildeMu cap μ x := by
  classical
  let F : ιX → ℝ := fun x ↦ tildeF P W lam sig (tildeMu cap μ) x
  let Δ : ιX → ℝ := fun x ↦ tildeMu cap μ x - tildeMu cap m x
  obtain ⟨hμ_prob, hμ_feas, _, _⟩ := (isMFGSolution_def P W cap lam sig cMax μ).mp hμ
  have hcap0 : ∀ i, 0 ≤ cap i := fun i ↦ (hcap i).le
  have hcMax : 0 < cMax := cMax_pos_of_feasible hcap hμ_prob hμ_feas
  have hm_feas' : ∀ x : ιX, tildeMu cap m x ≤ cMax := isFeasibleDensity_iff.mp hm_feas
  have hsum_Δ : ∑ x : ιX, Δ x = 0 := by
    simp only [Δ, Finset.sum_sub_distrib, hsum, sub_self]
  suffices h : 0 ≤ ∑ x : ιX, F x * Δ x by
    have hdiff : ∑ x : ιX, F x * tildeMu cap μ x - ∑ x : ιX, F x * tildeMu cap m x =
        ∑ x : ιX, F x * Δ x := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp only [Δ]
      ring
    change ∑ x : ιX, F x * tildeMu cap m x ≤ ∑ x : ιX, F x * tildeMu cap μ x
    linarith
  by_cases hsat : ∀ x : ιX, x ∈ saturatedSites cap cMax μ
  · have hΔ0 : ∀ x ∈ (Finset.univ : Finset ιX), 0 ≤ Δ x := fun x _ ↦ by
      have hx_eq : tildeMu cap μ x = cMax := (mem_saturatedSites_iff).mp (hsat x)
      exact sub_nonneg.mpr (hx_eq ▸ hm_feas' x)
    have hzero : ∀ x : ιX, Δ x = 0 := fun x ↦
      (Finset.sum_eq_zero_iff_of_nonneg hΔ0).mp hsum_Δ x (Finset.mem_univ x)
    have hsum0 : ∑ x : ιX, F x * Δ x = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by simp [hzero x]
    rw [hsum0]
  · have hbound_of_threshold : ∀ M : ℝ, (∀ x : ιX, M * Δ x ≤ F x * Δ x) →
        0 ≤ ∑ x : ιX, F x * Δ x := by
      intro M hM
      calc 0 = M * (∑ x : ιX, Δ x) := by rw [hsum_Δ, mul_zero]
        _ = ∑ x : ιX, M * Δ x := Finset.mul_sum _ _ _
        _ ≤ ∑ x : ιX, F x * Δ x := Finset.sum_le_sum fun x _ ↦ hM x
    by_cases hpos : ∃ x₀ : ιX, x₀ ∉ saturatedSites cap cMax μ ∧ 0 < tildeMu cap μ x₀
    · obtain ⟨x₀, hx₀, hx₀_pos⟩ := hpos
      refine hbound_of_threshold (F x₀) fun x ↦ ?_
      by_cases hx : x ∈ saturatedSites cap cMax μ
      · have hle : F x₀ ≤ F x := tildeF_ge_of_saturated hμ hcap hcMax hx hx₀
        have hΔ : 0 ≤ Δ x := sub_nonneg.mpr (((mem_saturatedSites_iff).mp hx) ▸ hm_feas' x)
        exact mul_le_mul_of_nonneg_right hle hΔ
      · by_cases hx_pos : 0 < tildeMu cap μ x
        · have h1 : F x ≤ F x₀ := tildeF_le_of_not_saturated hμ hcap hx₀ hx₀_pos hx
          have h2 : F x₀ ≤ F x := tildeF_le_of_not_saturated hμ hcap hx hx_pos hx₀
          rw [le_antisymm h1 h2]
        · have hle : F x ≤ F x₀ := tildeF_le_of_not_saturated hμ hcap hx₀ hx₀_pos hx
          have hμ0 : tildeMu cap μ x = 0 :=
            le_antisymm (not_lt.mp hx_pos) (tildeMu_nonneg hcap0 hμ_prob.nonneg x)
          have hΔ : Δ x ≤ 0 := by
            simp only [Δ, hμ0, zero_sub]
            exact neg_nonpos.mpr (tildeMu_nonneg hcap0 hm.nonneg x)
          exact mul_le_mul_of_nonpos_right hle hΔ
    · let Sc : Finset ιX := Finset.univ.filter fun y ↦ y ∉ saturatedSites cap cMax μ
      have hSc_ne : Sc.Nonempty := by
        obtain ⟨y₀, hy₀⟩ := not_forall.mp hsat
        exact ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
      obtain ⟨x₁, hx₁_mem, hx₁_max⟩ := Finset.exists_max_image Sc F hSc_ne
      have hx₁ : x₁ ∉ saturatedSites cap cMax μ := (Finset.mem_filter.mp hx₁_mem).2
      refine hbound_of_threshold (F x₁) fun x ↦ ?_
      by_cases hx : x ∈ saturatedSites cap cMax μ
      · have hle : F x₁ ≤ F x := tildeF_ge_of_saturated hμ hcap hcMax hx hx₁
        have hΔ : 0 ≤ Δ x := sub_nonneg.mpr (((mem_saturatedSites_iff).mp hx) ▸ hm_feas' x)
        exact mul_le_mul_of_nonneg_right hle hΔ
      · have hx_mem : x ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
        have hle : F x ≤ F x₁ := hx₁_max x hx_mem
        have hμ_le : tildeMu cap μ x ≤ 0 := not_lt.mp fun hlt ↦ hpos ⟨x, hx, hlt⟩
        have hμ0 : tildeMu cap μ x = 0 :=
          le_antisymm hμ_le (tildeMu_nonneg hcap0 hμ_prob.nonneg x)
        have hΔ : Δ x ≤ 0 := by
          simp only [Δ, hμ0, zero_sub]
          exact neg_nonpos.mpr (tildeMu_nonneg hcap0 hm.nonneg x)
        exact mul_le_mul_of_nonpos_right hle hΔ

/-- Variational inequality necessary condition for a static MFG solution against any
density-feasible probability distribution with matching total aggregated capacity. -/
theorem variationalIneq_of_isMFGSolution [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ}
    {μ m : ιC × ιX → ℝ}
    (hcap : ∀ i, 0 < cap i)
    (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hm : IsProbDist m)
    (hm_feas : IsFeasibleDensity cap cMax m)
    (hsum : ∑ x : ιX, tildeMu cap m x = ∑ x : ιX, tildeMu cap μ x) :
    ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * m p ≤
      ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * μ p := by
  rw [sum_payoffF_mul_eq_sum_tildeF_mul, sum_payoffF_mul_eq_sum_tildeF_mul]
  exact variationalIneq_tildeF_of_isMFGSolution hcap hμ hm hm_feas hsum

private lemma tildeF_le_of_variationalIneq_site_shift [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ}
    {μ : ιC × ιX → ℝ} {i : ιC} {x y : ιX}
    (hμ : IsProbDist μ) (hfeas : IsFeasibleDensity cap cMax μ)
    (hcap_i : 0 < cap i) (hi_pos : 0 < μ (i, x))
    (hxy : x ≠ y) (hy_lt : tildeMu cap μ y < cMax)
    (hVI : ∀ m, IsProbDist m → IsFeasibleDensity cap cMax m →
      ∑ z : ιX, tildeMu cap m z = ∑ z : ιX, tildeMu cap μ z →
      ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * m p ≤
        ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * μ p) :
    tildeF P W lam sig (tildeMu cap μ) y ≤ tildeF P W lam sig (tildeMu cap μ) x := by
  classical
  let ε : ℝ := min (μ (i, x)) ((cMax - tildeMu cap μ y) / cap i)
  have hε_pos : 0 < ε := lt_min hi_pos (div_pos (sub_pos.mpr hy_lt) hcap_i)
  let m : ιC × ιX → ℝ := fun p ↦
    μ p + (if p = (i, y) then ε else 0) - (if p = (i, x) then ε else 0)
  have hm_nonneg : ∀ p : ιC × ιX, 0 ≤ m p := by
    intro p
    have hp0 : 0 ≤ μ p := hμ.nonneg p
    by_cases hpx : p = (i, x)
    · have hxy' : (i, x) ≠ (i, y) := fun h ↦ hxy (congrArg Prod.snd h)
      have hε_le : ε ≤ μ (i, x) := min_le_left _ _
      simp only [m, hpx, hxy', ↓reduceIte, add_zero]
      linarith
    · by_cases hpy : p = (i, y)
      · have hyx' : (i, y) ≠ (i, x) := fun h ↦ hxy (congrArg Prod.snd h).symm
        simp only [m, hpy, hyx', ↓reduceIte, sub_zero]
        rw [hpy] at hp0
        linarith
      · simp only [m, hpx, hpy, ↓reduceIte, add_zero, sub_zero]
        exact hp0
  have hm_sum_one : ∑ p : ιC × ιX, m p = 1 := by
    simp only [m, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, hμ.sum_eq_one]
    ring
  have hm_prob : IsProbDist m := isProbDist_iff.mpr ⟨hm_nonneg, hm_sum_one⟩
  have hm_tildeMu : ∀ z : ιX,
      tildeMu cap m z = tildeMu cap μ z + (if z = y then cap i * ε else 0) -
        (if z = x then cap i * ε else 0) := by
    intro z
    have hsum_ite : ∀ w : ιX,
        (∑ k : ιC, cap k * (if (k, z) = (i, w) then ε else 0)) =
          if z = w then cap i * ε else 0 := by
      intro w
      by_cases hzw : z = w
      · have hcongr : (∑ k : ιC, cap k * (if (k, z) = (i, w) then ε else 0)) =
            ∑ k : ιC, if k = i then cap k * ε else 0 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          by_cases hki : k = i
          · simp [hki, hzw]
          · simp [Prod.ext_iff, hki]
        rw [hcongr, Finset.sum_ite_eq' Finset.univ i (fun k ↦ cap k * ε)]
        simp [hzw]
      · simp [Prod.ext_iff, hzw]
    simp only [tildeMu_apply, m]
    calc ∑ k : ιC, cap k * (μ (k, z) + (if (k, z) = (i, y) then ε else 0) -
          (if (k, z) = (i, x) then ε else 0))
        = (∑ k : ιC, cap k * μ (k, z)) +
            (∑ k : ιC, cap k * (if (k, z) = (i, y) then ε else 0)) -
            (∑ k : ιC, cap k * (if (k, z) = (i, x) then ε else 0)) := by
          simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      _ = (∑ k : ιC, cap k * μ (k, z)) + (if z = y then cap i * ε else 0) -
            (if z = x then cap i * ε else 0) := by
          rw [hsum_ite y, hsum_ite x]
  have hfeas' : ∀ z : ιX, tildeMu cap μ z ≤ cMax := isFeasibleDensity_iff.mp hfeas
  have hm_feas : IsFeasibleDensity cap cMax m := by
    rw [isFeasibleDensity_iff]
    intro z
    rw [hm_tildeMu z]
    by_cases hzx : z = x
    · simp only [hzx, hxy, ↓reduceIte, add_zero]
      have hnonneg : 0 ≤ cap i * ε := mul_nonneg hcap_i.le hε_pos.le
      linarith [hfeas' x]
    · by_cases hzy : z = y
      · have hyx : y ≠ x := hxy.symm
        simp only [hzy, hyx, ↓reduceIte, sub_zero]
        have hε_le : ε ≤ (cMax - tildeMu cap μ y) / cap i := min_le_right _ _
        have hmul : cap i * ε ≤ cMax - tildeMu cap μ y := by
          calc cap i * ε ≤ cap i * ((cMax - tildeMu cap μ y) / cap i) :=
                mul_le_mul_of_nonneg_left hε_le hcap_i.le
            _ = cMax - tildeMu cap μ y := mul_div_cancel₀ _ hcap_i.ne'
        linarith
      · simp only [hzx, hzy, ↓reduceIte, add_zero, sub_zero]
        exact hfeas' z
  have hm_sum : ∑ z : ιX, tildeMu cap m z = ∑ z : ιX, tildeMu cap μ z := by
    simp_rw [hm_tildeMu]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  have hineq := hVI m hm_prob hm_feas hm_sum
  have hrewrite :
      ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * m p =
        (∑ p : ιC × ιX, payoffF P W cap lam sig p μ * μ p) +
          payoffF P W cap lam sig (i, y) μ * ε -
          payoffF P W cap lam sig (i, x) μ * ε := by
    calc ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * m p
        = ∑ p : ιC × ιX, (payoffF P W cap lam sig p μ * μ p +
            (if p = (i, y) then payoffF P W cap lam sig p μ * ε else 0) -
            (if p = (i, x) then payoffF P W cap lam sig p μ * ε else 0)) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          simp only [m]
          by_cases hpy : p = (i, y) <;> by_cases hpx : p = (i, x) <;> simp [hpy, hpx, mul_sub,
            mul_add]
      _ = (∑ p : ιC × ιX, payoffF P W cap lam sig p μ * μ p) +
            payoffF P W cap lam sig (i, y) μ * ε -
            payoffF P W cap lam sig (i, x) μ * ε := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
  rw [hrewrite] at hineq
  have hpayoff : payoffF P W cap lam sig (i, y) μ * ε ≤
      payoffF P W cap lam sig (i, x) μ * ε := by linarith
  have hpayoff' : payoffF P W cap lam sig (i, y) μ ≤ payoffF P W cap lam sig (i, x) μ :=
    le_of_mul_le_mul_right hpayoff hε_pos
  simp only [payoffF_apply] at hpayoff'
  exact le_of_mul_le_mul_left hpayoff' hcap_i

private lemma isMFGSolution_of_cross [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax : ℝ} {μ : ιC × ιX → ℝ}
    (hμ : IsProbDist μ) (hfeas : IsFeasibleDensity cap cMax μ)
    (hcross : ∀ {i : ιC} {x y : ιX} (j : ιC),
      0 < μ (i, x) → tildeMu cap μ y < cMax →
      payoffF P W cap lam sig (j, y) μ ≤ payoffF P W cap lam sig (i, x) μ)
    (hdiag : ∀ {i : ιC} {x : ιX} (j : ιC),
      0 < μ (i, x) → cap j < cap i →
      payoffF P W cap lam sig (j, x) μ ≤ payoffF P W cap lam sig (i, x) μ) :
    IsMFGSolution P W cap lam sig cMax μ := by
  rw [isMFGSolution_iff]
  exact ⟨hμ, isFeasibleDensity_iff.mp hfeas,
    fun x _ i hi ↦ ⟨fun j y hy_lt ↦ hcross j hi hy_lt, fun j hj ↦ hdiag j hi hj⟩,
    fun x _ i hi j y hy_lt ↦ hcross j hi hy_lt⟩

/-- Equivalence between MFG solutions and the variational inequality together with nonnegativity
of marginal payoffs on the support of `tildeMu cap μ` when total capacity attains the upper
bound `cMaxCap`. -/
theorem isMFGSolution_iff_variationalIneq_of_sum_eq_cMaxCap
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax cMin cMaxCap : ℝ}
    {μ : ιC × ιX → ℝ}
    (hcMin : 0 < cMin) (hc : cMin < cMaxCap) (hcMin_mem : cMin ∈ Set.range cap)
    (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    (hsum : ∑ x : ιX, tildeMu cap μ x = cMaxCap)
    (hμ : IsProbDist μ) :
    IsMFGSolution P W cap lam sig cMax μ ↔
      IsFeasibleDensity cap cMax μ ∧
      (∀ m, IsProbDist m → IsFeasibleDensity cap cMax m →
        ∑ x : ιX, tildeMu cap m x = cMaxCap →
        ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * m p ≤
          ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * μ p) ∧
      (∀ x : ιX, 0 < tildeMu cap μ x → 0 ≤ tildeF P W lam sig (tildeMu cap μ) x) := by
  have hcap_pos : ∀ i, 0 < cap i := fun i ↦ lt_of_lt_of_le hcMin (hcap i).1
  have hcap_le : ∀ i, cap i ≤ cMaxCap := fun i ↦ (hcap i).2
  constructor
  · intro hMFG
    obtain ⟨_, hfeas, hsat, _⟩ := (isMFGSolution_def P W cap lam sig cMax μ).mp hMFG
    refine ⟨hfeas, fun m hm hm_feas hm_sum ↦ ?_, fun x hx_pos ↦ ?_⟩
    · exact variationalIneq_of_isMFGSolution hcap_pos hMFG hm hm_feas (hm_sum.trans hsum.symm)
    · obtain ⟨i, hi⟩ := exists_pos_of_tildeMu_pos hcap_pos hx_pos
      have hcap_i : cap i = cMaxCap := cap_eq_cMaxCap_of_pos hcap_le hμ hsum hi
      obtain ⟨j, hj⟩ := hcMin_mem
      have hpayoff : payoffF P W cap lam sig (j, x) μ ≤ payoffF P W cap lam sig (i, x) μ := by
        by_cases hxsat : x ∈ saturatedSites cap cMax μ
        · exact (hsat x hxsat i hi).2 j (by rw [hj, hcap_i]; exact hc)
        · have hiff := (isMFGSolution_iff P).mp hMFG
          have hx_lt : tildeMu cap μ x < cMax :=
            lt_of_le_of_ne (hiff.2.1 x) (by simpa [mem_saturatedSites_iff] using hxsat)
          exact hiff.2.2.2 x hx_lt i hi j x hx_lt
      simp only [payoffF_apply, hj, hcap_i] at hpayoff
      have hmul : 0 ≤ (cMaxCap - cMin) * tildeF P W lam sig (tildeMu cap μ) x := by linarith
      exact nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hc)
  · rintro ⟨hfeas, hVI, hF_nonneg⟩
    have hcMaxCap_pos : 0 < cMaxCap := hcMin.trans hc
    refine isMFGSolution_of_cross hμ hfeas ?_ ?_
    · intro i x y j hi hy_lt
      have hcap_i : cap i = cMaxCap := cap_eq_cMaxCap_of_pos hcap_le hμ hsum hi
      have hx_pos : 0 < tildeMu cap μ x := tildeMu_pos_of_pos hcap_pos hμ.nonneg hi
      have hFx_nonneg : 0 ≤ tildeF P W lam sig (tildeMu cap μ) x := hF_nonneg x hx_pos
      simp only [payoffF_apply, hcap_i]
      by_cases hxy : x = y
      · subst hxy
        exact mul_le_mul_of_nonneg_right (hcap_le j) hFx_nonneg
      · have hFy_le : tildeF P W lam sig (tildeMu cap μ) y ≤
            tildeF P W lam sig (tildeMu cap μ) x :=
          tildeF_le_of_variationalIneq_site_shift hμ hfeas (hcap_pos i) hi hxy hy_lt
            fun m hm hm_feas hm_sum ↦ hVI m hm hm_feas (hm_sum.trans hsum)
        rcases le_or_gt 0 (tildeF P W lam sig (tildeMu cap μ) y) with hFy0 | hFy0
        · calc cap j * tildeF P W lam sig (tildeMu cap μ) y
              ≤ cMaxCap * tildeF P W lam sig (tildeMu cap μ) y :=
                mul_le_mul_of_nonneg_right (hcap_le j) hFy0
            _ ≤ cMaxCap * tildeF P W lam sig (tildeMu cap μ) x :=
                mul_le_mul_of_nonneg_left hFy_le hcMaxCap_pos.le
        · have hleft : cap j * tildeF P W lam sig (tildeMu cap μ) y ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (hcap_pos j).le hFy0.le
          have hright : 0 ≤ cMaxCap * tildeF P W lam sig (tildeMu cap μ) x :=
            mul_nonneg hcMaxCap_pos.le hFx_nonneg
          exact hleft.trans hright
    · intro i x j hi hj
      have hx_pos : 0 < tildeMu cap μ x := tildeMu_pos_of_pos hcap_pos hμ.nonneg hi
      have hFx_nonneg : 0 ≤ tildeF P W lam sig (tildeMu cap μ) x := hF_nonneg x hx_pos
      simp only [payoffF_apply]
      exact mul_le_mul_of_nonneg_right hj.le hFx_nonneg

/-- Sufficiency of the variational inequality together with nonpositivity of marginal payoffs on
the support of `tildeMu cap μ` when total capacity attains the lower bound `cMin`. -/
theorem isMFGSolution_of_variationalIneq_of_sum_eq_cMinCap
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax cMin : ℝ}
    {μ : ιC × ιX → ℝ}
    (hcMin : 0 < cMin)
    (hcap : ∀ i, cMin ≤ cap i)
    (hsum : ∑ x : ιX, tildeMu cap μ x = cMin)
    (hμ : IsProbDist μ)
    (hfeas : IsFeasibleDensity cap cMax μ)
    (hVI : ∀ m, IsProbDist m → IsFeasibleDensity cap cMax m →
      ∑ x : ιX, tildeMu cap m x = cMin →
      ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * m p ≤
        ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * μ p)
    (hF_nonpos : ∀ x : ιX, 0 < tildeMu cap μ x → tildeF P W lam sig (tildeMu cap μ) x ≤ 0) :
    IsMFGSolution P W cap lam sig cMax μ := by
  have hcap_pos : ∀ i, 0 < cap i := fun i ↦ lt_of_lt_of_le hcMin (hcap i)
  refine isMFGSolution_of_cross hμ hfeas ?_ ?_
  · intro i x y j hi hy_lt
    have hcap_i : cap i = cMin := cap_eq_cMin_of_pos hcap hμ hsum hi
    have hx_pos : 0 < tildeMu cap μ x := tildeMu_pos_of_pos hcap_pos hμ.nonneg hi
    have hFx_nonpos : tildeF P W lam sig (tildeMu cap μ) x ≤ 0 := hF_nonpos x hx_pos
    simp only [payoffF_apply, hcap_i]
    by_cases hxy : x = y
    · subst hxy
      exact mul_le_mul_of_nonpos_right (hcap j) hFx_nonpos
    · have hFy_le : tildeF P W lam sig (tildeMu cap μ) y ≤
          tildeF P W lam sig (tildeMu cap μ) x :=
        tildeF_le_of_variationalIneq_site_shift hμ hfeas (hcap_pos i) hi hxy hy_lt
          fun m hm hm_feas hm_sum ↦ hVI m hm hm_feas (hm_sum.trans hsum)
      have hFy_nonpos : tildeF P W lam sig (tildeMu cap μ) y ≤ 0 := hFy_le.trans hFx_nonpos
      calc cap j * tildeF P W lam sig (tildeMu cap μ) y
          ≤ cMin * tildeF P W lam sig (tildeMu cap μ) y :=
            mul_le_mul_of_nonpos_right (hcap j) hFy_nonpos
        _ ≤ cMin * tildeF P W lam sig (tildeMu cap μ) x :=
            mul_le_mul_of_nonneg_left hFy_le hcMin.le
  · intro i x j hi hj
    have hcap_i : cap i = cMin := cap_eq_cMin_of_pos hcap hμ hsum hi
    exact absurd hj (not_lt.mpr (hcap_i.symm ▸ hcap j))

/-- Equivalence between MFG solutions and the variational inequality in the constant-capacity
regime `∀ i, cap i = c₀` (`0 < c₀`). -/
theorem isMFGSolution_iff_variationalIneq_of_const_cap
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax c₀ : ℝ}
    {μ : ιC × ιX → ℝ}
    (hc₀ : 0 < c₀) (hcap : ∀ i, cap i = c₀) :
    IsMFGSolution P W cap lam sig cMax μ ↔
      IsProbDist μ ∧ IsFeasibleDensity cap cMax μ ∧
      ∀ m, IsProbDist m → IsFeasibleDensity cap cMax m →
        ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * m p ≤
          ∑ p : ιC × ιX, payoffF P W cap lam sig p μ * μ p := by
  have hcap_pos : ∀ i, 0 < cap i := fun i ↦ (hcap i).symm ▸ hc₀
  constructor
  · intro hMFG
    obtain ⟨hμ_prob, hμ_feas, _, _⟩ := (isMFGSolution_def P W cap lam sig cMax μ).mp hMFG
    refine ⟨hμ_prob, hμ_feas, fun m hm hm_feas ↦ ?_⟩
    have hsum : ∑ x : ιX, tildeMu cap m x = ∑ x : ιX, tildeMu cap μ x := by
      rw [sum_tildeMu_eq_const_cap hcap hm, sum_tildeMu_eq_const_cap hcap hμ_prob]
    exact variationalIneq_of_isMFGSolution hcap_pos hMFG hm hm_feas hsum
  · rintro ⟨hμ, hfeas, hVI⟩
    refine isMFGSolution_of_cross hμ hfeas ?_ ?_
    · intro i x y j hi hy_lt
      by_cases hxy : x = y
      · subst hxy
        simp only [payoffF_apply, hcap j, hcap i, le_rfl]
      · have hFy_le : tildeF P W lam sig (tildeMu cap μ) y ≤
            tildeF P W lam sig (tildeMu cap μ) x :=
          tildeF_le_of_variationalIneq_site_shift hμ hfeas (hcap_pos i) hi hxy hy_lt
            fun m hm hm_feas _ ↦ hVI m hm hm_feas
        simp only [payoffF_apply, hcap j, hcap i]
        exact mul_le_mul_of_nonneg_left hFy_le hc₀.le
    · intro i x j _ hj
      rw [hcap j, hcap i] at hj
      exact absurd hj (lt_irrefl c₀)

end VariationalInequality

end Papers.arxiv_2607_03976
