module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongjiang Wu, Lihua Feng, "Random partition
   for Tokushige's $r$-wise intersecting conjecture", arXiv:2606.31075 (v1),
   https://arxiv.org/abs/2606.31075v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31075.AdditiveBound

import PaperLib.Combinatorics.BooleanFunction.MonotoneAmplification

/-!
# Subcritical and Critical-Threshold Regimes for $\mathbf{p}$-Biased $r$-Wise Intersecting Families

Analysis of the subcritical and critical-threshold regimes for Wu and Feng's resolution of
Tokushige's $r$-wise intersecting conjecture (`arXiv:2606.31075v1`, Section 1 and Section 4,
Cases 1 and 2) on finite set families `Finset (Finset α)`, proved under standard Lean axioms:

1. **Uniform subcritical Frankl–Tokushige bound and star rigidity**: for $r \ge 2$ and uniform bias
   $p$, combining the critical additive bound at $p_* = (r - 1) / r$ with single-crossing dictator
   rigidity (`BooleanFunction.exists_eq_principalUpper_singleton_of_pBiasedMeasure_sandwich`)
   establishes $\mu_p(\mathcal{A}) \le p$ whenever $0 \le p \le (r - 1) / r$, with equality for
   $0 < p < (r - 1) / r$ if and only if $\mathcal{A}$ is a principal star $\mathcal{S}_i$.
2. **Non-uniform subcritical bound and star rigidity**: when $r \ge 2$, every coordinate satisfies
   $0 < p_j \le p_{\max} < (r - 1) / r$, and $0 < p_{\max}$, raising all coordinates to $p_{\max}$
   via coordinate monotonicity yields $\mu_{\mathbf{p}}(\mathcal{A}) \le p_{\max}$, with equality
   if and only if $\mathcal{A} = \mathcal{S}_i$ for some coordinate $i$ with $p_i = p_{\max}$.
3. **Critical-threshold rigidity with at most $r$ critical coordinates**: when $r \ge 2$,
   $0 < p_j \le (r - 1) / r$ for all $j$, and $M := \{j \mid p_j = (r - 1) / r\}$ satisfies
   $|M| \le r$, achieving $\mu_{\mathbf{p}}(\mathcal{A}) = (r - 1) / r$ forces coordinate
   independence outside $M$, restricts membership in $\mathcal{A}$ to intersections with $M$, and
   collapses $\mathcal{A}$ to a star $\mathcal{S}_i$ with $p_i = (r - 1) / r$.
4. **Critical-threshold boundary sharpness**: at $r = 2$ and $p_* = 1 / 2$ on `Fin 3`, the majority
   family $\{A \subseteq \mathrm{Fin}\,3 \mid 2 \le |A|\}$ is upward closed and $2$-wise
   intersecting with measure $1 / 2$ and $|M| = 3 = r + 1$, yet is not a star, showing that both
   $p < (r - 1) / r$ in uniform star rigidity and $|M| \le r$ at the critical threshold are sharp.

## Main declarations

- `Papers.arxiv_2606_31075.unif_vecBiasedMeasure_le_of_isUpperSet_isRWiseIntersecting`,
  `Papers.arxiv_2606_31075.exists_eq_starSet_of_unif_vecBiasedMeasure_eq`,
  `Papers.arxiv_2606_31075.unif_vecBiasedMeasure_le_of_isRWiseIntersecting`,
  `Papers.arxiv_2606_31075.unif_vecBiasedMeasure_eq_iff_exists_eq_starSet`
- `Papers.arxiv_2606_31075.vecBiasedMeasure_le_of_forall_lt_critical`,
  `Papers.arxiv_2606_31075.exists_eq_starSet_of_forall_lt_critical_eq`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_le_of_forall_lt_critical_of_isRWiseIntersecting`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_eq_of_forall_lt_critical_iff`
- `Papers.arxiv_2606_31075.coordSliceZero_eq_coordSliceOne_of_forall_le_critical_eq`,
  `Papers.arxiv_2606_31075.mem_inter_critical_iff_of_forall_le_critical_eq`,
  `Papers.arxiv_2606_31075.exists_eq_starSet_of_forall_le_critical_eq`,
  `Papers.arxiv_2606_31075.vecBiasedMeasure_eq_div_of_forall_le_critical_iff`
- `Papers.arxiv_2606_31075.exists_critical_non_starSet_fin_three`

## Source correspondence

`Tokushige_srwise.tex` (`arXiv:2606.31075v1`):
- Section 1 (line 100, uniform Frankl–Tokushige bound and star rigidity):
  `unif_vecBiasedMeasure_le_of_isUpperSet_isRWiseIntersecting`,
  `exists_eq_starSet_of_unif_vecBiasedMeasure_eq`,
  `unif_vecBiasedMeasure_le_of_isRWiseIntersecting`,
  `unif_vecBiasedMeasure_eq_iff_exists_eq_starSet`.
- Section 4, Proof of Theorem 1.2 (`\label{M1}`, Case 1, lines 546–549 & 607–618):
  `vecBiasedMeasure_le_of_forall_lt_critical`,
  `exists_eq_starSet_of_forall_lt_critical_eq`,
  `vecBiasedMeasure_le_of_forall_lt_critical_of_isRWiseIntersecting`,
  `vecBiasedMeasure_eq_of_forall_lt_critical_iff`.
- Section 4, Proof of Theorem 1.2 (`\label{M1}`, Case 2, lines 551–578 & 607–618):
  `coordSliceZero_eq_coordSliceOne_of_forall_le_critical_eq`,
  `mem_inter_critical_iff_of_forall_le_critical_eq`,
  `exists_eq_starSet_of_forall_le_critical_eq`,
  `vecBiasedMeasure_eq_div_of_forall_le_critical_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_31075

open scoped Finset

noncomputable section

private lemma criticalProb_mem_Ioo {r : ℕ} (hr : 2 ≤ r) :
    (r - 1 : ℝ) / r ∈ Set.Ioo (0 : ℝ) 1 := by
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := Nat.ofNat_le_cast.mpr hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  exact ⟨div_pos (by linarith) hr_pos, (div_lt_one hr_pos).mpr (by linarith)⟩

/-! ### 1. Uniform subcritical Frankl–Tokushige bound and star rigidity -/

section UniformSubcritical

/-- **Uniform subcritical Frankl–Tokushige bound for upper sets**: if $r \ge 2$,
$0 < p < (r - 1) / r$, and $\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is upward closed and $r$-wise
intersecting, then $\mu_p(\mathcal{A}) \le p$. -/
theorem unif_vecBiasedMeasure_le_of_isUpperSet_isRWiseIntersecting {α : Type*} [Fintype α] {r : ℕ}
    (hr : 2 ≤ r) {p : ℝ} (hp0 : 0 < p) (hpr : p < (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (hup : IsUpperSet (𝒜 : Set (Finset α))) (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure (fun _ ↦ p) 𝒜 ≤ p := by
  set pStar : ℝ := (r - 1 : ℝ) / r
  have hpStar : pStar ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
  have hμStar : BooleanFunction.pBiasedMeasure pStar (𝒜 : Set (Finset α)) ≤ pStar := by
    rw [← vecBiasedMeasure_const_eq_pBiasedMeasure]
    exact vecBiasedMeasure_le_div_of_isRWiseIntersecting hr (fun _ ↦ hpStar.1.le)
      (fun _ ↦ le_rfl) h𝒜
  rw [vecBiasedMeasure_const_eq_pBiasedMeasure]
  by_contra! hlt
  obtain ⟨i, hi⟩ := BooleanFunction.exists_eq_principalUpper_singleton_of_pBiasedMeasure_sandwich
    hup hp0 hpr hpStar.2 hlt.le hμStar
  rw [hi, BooleanFunction.pBiasedMeasure_principalUpper, Finset.card_singleton, pow_one] at hlt
  exact hlt.false

/-- **Uniform subcritical star rigidity for upper sets**: if $r \ge 2$, $0 < p < (r - 1) / r$, and
$\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is an upward-closed $r$-wise intersecting family with
$\mu_p(\mathcal{A}) = p$, then $\mathcal{A} = \mathcal{S}_i$ for some coordinate $i \in \alpha$. -/
theorem exists_eq_starSet_of_unif_vecBiasedMeasure_eq {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp0 : 0 < p) (hpr : p < (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (hup : IsUpperSet (𝒜 : Set (Finset α))) (h𝒜 : IsRWiseIntersecting r 𝒜)
    (heq : vecBiasedMeasure (fun _ ↦ p) 𝒜 = p) :
    ∃ i : α, 𝒜 = starSet i := by
  set pStar : ℝ := (r - 1 : ℝ) / r
  have hpStar : pStar ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
  have hμStar : BooleanFunction.pBiasedMeasure pStar (𝒜 : Set (Finset α)) ≤ pStar := by
    rw [← vecBiasedMeasure_const_eq_pBiasedMeasure]
    exact vecBiasedMeasure_le_div_of_isRWiseIntersecting hr (fun _ ↦ hpStar.1.le)
      (fun _ ↦ le_rfl) h𝒜
  have hμp : p ≤ BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset α)) := by
    rw [← vecBiasedMeasure_const_eq_pBiasedMeasure, heq]
  obtain ⟨i, hi⟩ := BooleanFunction.exists_eq_principalUpper_singleton_of_pBiasedMeasure_sandwich
    hup hp0 hpr hpStar.2 hμp hμStar
  rw [← coe_starSet_eq_principalUpper] at hi
  exact ⟨i, Finset.coe_inj.mp hi⟩

/-- **Uniform Frankl–Tokushige bound**: for $r \ge 2$, $0 \le p \le (r - 1) / r$, and any $r$-wise
intersecting family $\mathcal{A} \subseteq \mathcal{P}(\alpha)$, $\mu_p(\mathcal{A}) \le p$. -/
theorem unif_vecBiasedMeasure_le_of_isRWiseIntersecting {α : Type*} [Fintype α] {r : ℕ}
    (hr : 2 ≤ r) {p : ℝ} (hp0 : 0 ≤ p) (hpr : p ≤ (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure (fun _ ↦ p) 𝒜 ≤ p := by
  rcases hp0.eq_or_lt with rfl | hp_pos
  · classical
    have hEmp : (∅ : Finset α) ∉ (𝒜 : Set (Finset α)) := by
      rw [Finset.mem_coe]
      exact empty_notMem_of_isRWiseIntersecting (by omega) h𝒜
    simp [vecBiasedMeasure_const_eq_pBiasedMeasure, hEmp]
  · rcases hpr.eq_or_lt with rfl | hp_lt
    · exact vecBiasedMeasure_le_div_of_isRWiseIntersecting hr (fun _ ↦ hp_pos.le)
        (fun _ ↦ le_rfl) h𝒜
    · classical
      have hpStar : (r - 1 : ℝ) / r ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
      have hpIcc : ∀ _ : α, p ∈ Set.Icc (0 : ℝ) 1 :=
        fun _ ↦ ⟨hp_pos.le, (hp_lt.trans hpStar.2).le⟩
      exact (vecBiasedMeasure_le_upset hpIcc 𝒜).trans
        (unif_vecBiasedMeasure_le_of_isUpperSet_isRWiseIntersecting hr hp_pos hp_lt
          (isUpperSet_coe_upset 𝒜) h𝒜.upset)

/-- **Uniform subcritical star characterization**: for $r \ge 2$, $0 < p < (r - 1) / r$, and any
$r$-wise intersecting family $\mathcal{A} \subseteq \mathcal{P}(\alpha)$, $\mu_p(\mathcal{A}) = p$
if and only if $\mathcal{A} = \mathcal{S}_i$ for some coordinate $i \in \alpha$. -/
theorem unif_vecBiasedMeasure_eq_iff_exists_eq_starSet {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 2 ≤ r) {p : ℝ} (hp0 : 0 < p) (hpr : p < (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure (fun _ ↦ p) 𝒜 = p ↔ ∃ i : α, 𝒜 = starSet i := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hpStar : (r - 1 : ℝ) / r ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
    have hpIoo : ∀ _ : α, p ∈ Set.Ioo (0 : ℝ) 1 := fun _ ↦ ⟨hp0, hpr.trans hpStar.2⟩
    have hpIcc : ∀ _ : α, p ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨hp0.le, (hpr.trans hpStar.2).le⟩
    have hLe₁ : vecBiasedMeasure (fun _ ↦ p) 𝒜 ≤ vecBiasedMeasure (fun _ ↦ p) (upset 𝒜) :=
      vecBiasedMeasure_le_upset hpIcc 𝒜
    have hLe₂ : vecBiasedMeasure (fun _ ↦ p) (upset 𝒜) ≤ p :=
      unif_vecBiasedMeasure_le_of_isUpperSet_isRWiseIntersecting hr hp0 hpr
        (isUpperSet_coe_upset 𝒜) h𝒜.upset
    have hUpEq : vecBiasedMeasure (fun _ ↦ p) (upset 𝒜) = p := by linarith
    obtain ⟨i, hi⟩ := exists_eq_starSet_of_unif_vecBiasedMeasure_eq hr hp0 hpr
      (isUpperSet_coe_upset 𝒜) h𝒜.upset hUpEq
    have hSub : 𝒜 ⊆ starSet i := hi ▸ subset_upset 𝒜
    refine ⟨i, eq_of_subset_of_vecBiasedMeasure_eq hpIoo hSub ?_⟩
    rw [heq, vecBiasedMeasure_starSet]
  · rintro ⟨i, rfl⟩
    exact vecBiasedMeasure_starSet (fun _ ↦ p) i

end UniformSubcritical

/-! ### 2. Non-uniform subcritical bound and star rigidity -/

section NonUniformSubcritical

/-- **Non-uniform subcritical bound for upper sets**: if $r \ge 2$, $0 < p_j \le p_{\max}$ for every
coordinate $j$, $0 < p_{\max} < (r - 1) / r$, and $\mathcal{A} \subseteq \mathcal{P}(\alpha)$ is
upward closed and $r$-wise intersecting, then $\mu_{\mathbf{p}}(\mathcal{A}) \le p_{\max}$. -/
theorem vecBiasedMeasure_le_of_forall_lt_critical {α : Type*} [Fintype α] {r : ℕ} (hr : 2 ≤ r)
    {p : α → ℝ} {pMax : ℝ} (hp0 : ∀ j, 0 < p j) (hpMax : ∀ j, p j ≤ pMax)
    (hcrit : pMax < (r - 1 : ℝ) / r) (hpMax_pos : 0 < pMax) {𝒜 : Finset (Finset α)}
    (hup : IsUpperSet (𝒜 : Set (Finset α))) (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 ≤ pMax := by
  have hpStar : (r - 1 : ℝ) / r ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
  have hpMax_lt_one : pMax < 1 := hcrit.trans hpStar.2
  have hp_Icc : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ ⟨(hp0 j).le, (hpMax j).trans hpMax_lt_one.le⟩
  have hq_Icc : ∀ _ : α, pMax ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨hpMax_pos.le, hpMax_lt_one.le⟩
  exact (vecBiasedMeasure_mono_prob_of_isUpperSet hp_Icc hq_Icc hpMax hup).trans
    (unif_vecBiasedMeasure_le_of_isUpperSet_isRWiseIntersecting hr hpMax_pos hcrit hup h𝒜)

/-- **Non-uniform subcritical star rigidity for upper sets**: if $r \ge 2$, $0 < p_j \le p_{\max}$
for every coordinate $j$, $0 < p_{\max} < (r - 1) / r$, and $\mathcal{A} \subseteq
\mathcal{P}(\alpha)$ is an upward-closed $r$-wise intersecting family with
$\mu_{\mathbf{p}}(\mathcal{A}) = p_{\max}$, then $\mathcal{A} = \mathcal{S}_i$ for some coordinate
$i \in \alpha$ satisfying $p_i = p_{\max}$. -/
theorem exists_eq_starSet_of_forall_lt_critical_eq {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 2 ≤ r) {p : α → ℝ} {pMax : ℝ} (hp0 : ∀ j, 0 < p j) (hpMax : ∀ j, p j ≤ pMax)
    (hcrit : pMax < (r - 1 : ℝ) / r) (hpMax_pos : 0 < pMax) {𝒜 : Finset (Finset α)}
    (hup : IsUpperSet (𝒜 : Set (Finset α))) (h𝒜 : IsRWiseIntersecting r 𝒜)
    (heq : vecBiasedMeasure p 𝒜 = pMax) :
    ∃ i : α, p i = pMax ∧ 𝒜 = starSet i := by
  have hpStar : (r - 1 : ℝ) / r ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
  have hpMax_lt_one : pMax < 1 := hcrit.trans hpStar.2
  have hp_Icc : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ ⟨(hp0 j).le, (hpMax j).trans hpMax_lt_one.le⟩
  have hq_Icc : ∀ _ : α, pMax ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨hpMax_pos.le, hpMax_lt_one.le⟩
  have hMono := vecBiasedMeasure_mono_prob_of_isUpperSet hp_Icc hq_Icc hpMax hup
  have hUnif := unif_vecBiasedMeasure_le_of_isUpperSet_isRWiseIntersecting hr hpMax_pos hcrit hup h𝒜
  have hUnifEq : vecBiasedMeasure (fun _ ↦ pMax) 𝒜 = pMax := by linarith
  obtain ⟨i, rfl⟩ :=
    exists_eq_starSet_of_unif_vecBiasedMeasure_eq hr hpMax_pos hcrit hup h𝒜 hUnifEq
  rw [vecBiasedMeasure_starSet] at heq
  exact ⟨i, heq, rfl⟩

/-- **Non-uniform subcritical bound for arbitrary $r$-wise intersecting families**: if $r \ge 2$,
$0 < p_j \le p_{\max}$ for all $j$, $0 < p_{\max} < (r - 1) / r$, and $\mathcal{A}$ is $r$-wise
intersecting, then $\mu_{\mathbf{p}}(\mathcal{A}) \le p_{\max}$. -/
theorem vecBiasedMeasure_le_of_forall_lt_critical_of_isRWiseIntersecting {α : Type*} [Fintype α]
    {r : ℕ} (hr : 2 ≤ r) {p : α → ℝ} {pMax : ℝ} (hp0 : ∀ j, 0 < p j) (hpMax : ∀ j, p j ≤ pMax)
    (hcrit : pMax < (r - 1 : ℝ) / r) (hpMax_pos : 0 < pMax) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 ≤ pMax := by
  classical
  have hpStar : (r - 1 : ℝ) / r ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
  have hp_Icc : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 :=
    fun j ↦ ⟨(hp0 j).le, (hpMax j).trans (hcrit.trans hpStar.2).le⟩
  exact (vecBiasedMeasure_le_upset hp_Icc 𝒜).trans
    (vecBiasedMeasure_le_of_forall_lt_critical hr hp0 hpMax hcrit hpMax_pos
      (isUpperSet_coe_upset 𝒜) h𝒜.upset)

/-- **Non-uniform subcritical star characterization for arbitrary $r$-wise intersecting families**:
under $r \ge 2$, $0 < p_j \le p_{\max}$ for all $j$, and $0 < p_{\max} < (r - 1) / r$, an $r$-wise
intersecting family $\mathcal{A}$ satisfies $\mu_{\mathbf{p}}(\mathcal{A}) = p_{\max}$ if and only
if $\mathcal{A} = \mathcal{S}_i$ for some coordinate $i \in \alpha$ with $p_i = p_{\max}$. -/
theorem vecBiasedMeasure_eq_of_forall_lt_critical_iff {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 2 ≤ r) {p : α → ℝ} {pMax : ℝ} (hp0 : ∀ j, 0 < p j) (hpMax : ∀ j, p j ≤ pMax)
    (hcrit : pMax < (r - 1 : ℝ) / r) (hpMax_pos : 0 < pMax) {𝒜 : Finset (Finset α)}
    (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 = pMax ↔ ∃ i : α, p i = pMax ∧ 𝒜 = starSet i := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hpStar : (r - 1 : ℝ) / r ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
    have hp_Ioo : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1 :=
      fun j ↦ ⟨hp0 j, (hpMax j).trans_lt (hcrit.trans hpStar.2)⟩
    have hp_Icc : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨(hp_Ioo j).1.le, (hp_Ioo j).2.le⟩
    have hLe₁ := vecBiasedMeasure_le_upset hp_Icc 𝒜
    have hLe₂ := vecBiasedMeasure_le_of_forall_lt_critical hr hp0 hpMax hcrit hpMax_pos
      (isUpperSet_coe_upset 𝒜) h𝒜.upset
    have hUpEq : vecBiasedMeasure p (upset 𝒜) = pMax := by linarith
    obtain ⟨i, hpi, hi⟩ := exists_eq_starSet_of_forall_lt_critical_eq hr hp0 hpMax hcrit hpMax_pos
      (isUpperSet_coe_upset 𝒜) h𝒜.upset hUpEq
    have hSub : 𝒜 ⊆ starSet i := hi ▸ subset_upset 𝒜
    refine ⟨i, hpi, eq_of_subset_of_vecBiasedMeasure_eq hp_Ioo hSub ?_⟩
    rw [heq, vecBiasedMeasure_starSet, hpi]
  · rintro ⟨i, hpi, rfl⟩
    rw [vecBiasedMeasure_starSet, hpi]

end NonUniformSubcritical

/-! ### 3. Critical-threshold rigidity with at most $r$ critical coordinates -/

section CriticalThreshold

private lemma mem_iff_mem_erase_of_coordSlice_eq {α : Type*} [Fintype α] [DecidableEq α] {j : α}
    {𝒜 : Finset (Finset α)} (hEq : coordSliceZero j 𝒜 = coordSliceOne j 𝒜) (A : Finset α) :
    A ∈ 𝒜 ↔ A.erase j ∈ 𝒜 := by
  have hInd := coordSliceZero_eq_coordSliceOne_iff.mp hEq A
  by_cases hj : j ∈ A
  · rw [Finset.insert_eq_of_mem hj] at hInd
    exact hInd.symm
  · rw [Finset.erase_eq_of_notMem hj]

private lemma mem_iff_sdiff_mem_of_forall_erase {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} {S : Finset α}
    (hErase : ∀ j ∈ S, ∀ A : Finset α, A ∈ 𝒜 ↔ A.erase j ∈ 𝒜) (A : Finset α) :
    A ∈ 𝒜 ↔ A \ S ∈ 𝒜 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hih := ih fun k hk ↦ hErase k (Finset.mem_insert_of_mem hk)
    have hj' := hErase j (Finset.mem_insert_self j s) (A \ s)
    have hEq : (A \ s).erase j = A \ insert j s := by
      ext x
      by_cases hxj : x = j <;> simp [hxj]
    rw [hih, hj', hEq]

/-- **Subcritical coordinate independence at the critical threshold**: if $r \ge 2$,
$0 < p_k \le (r - 1) / r$ for all $k$, and $\mathcal{A}$ is an upward-closed $r$-wise intersecting
family achieving $\mu_{\mathbf{p}}(\mathcal{A}) = (r - 1) / r$, then every coordinate $j$ with
$p_j < (r - 1) / r$ has identical lower and upper slices $\mathcal{A}_0 = \mathcal{A}_1$. -/
theorem coordSliceZero_eq_coordSliceOne_of_forall_le_critical_eq {α : Type*} [Fintype α]
    [DecidableEq α] {r : ℕ} (hr : 2 ≤ r) {p : α → ℝ} (hp0 : ∀ k, 0 < p k)
    (hp_le : ∀ k, p k ≤ (r - 1 : ℝ) / r) {𝒜 : Finset (Finset α)}
    (hup : IsUpperSet (𝒜 : Set (Finset α))) (h𝒜 : IsRWiseIntersecting r 𝒜)
    (heq : vecBiasedMeasure p 𝒜 = (r - 1 : ℝ) / r) {j : α} (hpj : p j < (r - 1 : ℝ) / r) :
    coordSliceZero j 𝒜 = coordSliceOne j 𝒜 := by
  set pStar : ℝ := (r - 1 : ℝ) / r
  have hpStar : pStar ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
  have hp_Ioo : ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ ⟨hp0 k, (hp_le k).trans_lt hpStar.2⟩
  have hp_Icc : ∀ k, p k ∈ Set.Icc (0 : ℝ) 1 := fun k ↦ ⟨(hp_Ioo k).1.le, (hp_Ioo k).2.le⟩
  have hUpd0 : ∀ k, 0 ≤ Function.update p j pStar k := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp [hpStar.1.le]
    · simp [hkj, (hp0 k).le]
  have hUpdLe : ∀ k, Function.update p j pStar k ≤ pStar := by
    intro k
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, hp_le k]
  have hLeUpd : vecBiasedMeasure p 𝒜 ≤ vecBiasedMeasure (Function.update p j pStar) 𝒜 :=
    vecBiasedMeasure_le_update_of_isUpperSet (fun k _ ↦ hp_Icc k) hpj.le hup
  have hUpdBound : vecBiasedMeasure (Function.update p j pStar) 𝒜 ≤ pStar :=
    vecBiasedMeasure_le_div_of_isRWiseIntersecting hr hUpd0 hUpdLe h𝒜
  have hUpdEq : vecBiasedMeasure (Function.update p j pStar) 𝒜 = vecBiasedMeasure p 𝒜 := by
    linarith
  exact (vecBiasedMeasure_update_eq_iff_coordSlice_eq (fun k _ ↦ hp_Ioo k) hpj.ne hup).mp hUpdEq

/-- **Restriction to critical coordinates at the critical threshold**: if $r \ge 2$,
$0 < p_k \le (r - 1) / r$ for all $k$, and $\mathcal{A}$ is an upward-closed $r$-wise intersecting
family with $\mu_{\mathbf{p}}(\mathcal{A}) = (r - 1) / r$, then membership of $A$ in $\mathcal{A}$
depends only on $A \cap \{j \mid p_j = (r - 1) / r\}$. -/
theorem mem_inter_critical_iff_of_forall_le_critical_eq {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 2 ≤ r) {p : α → ℝ} (hp0 : ∀ k, 0 < p k) (hp_le : ∀ k, p k ≤ (r - 1 : ℝ) / r)
    {𝒜 : Finset (Finset α)} (hup : IsUpperSet (𝒜 : Set (Finset α))) (h𝒜 : IsRWiseIntersecting r 𝒜)
    (heq : vecBiasedMeasure p 𝒜 = (r - 1 : ℝ) / r) (A : Finset α) :
    A ∈ 𝒜 ↔ A ∩ Finset.univ.filter (fun j : α ↦ p j = (r - 1 : ℝ) / r) ∈ 𝒜 := by
  set pStar : ℝ := (r - 1 : ℝ) / r
  let S : Finset α := Finset.univ.filter fun j : α ↦ p j < pStar
  let M : Finset α := Finset.univ.filter fun j : α ↦ p j = pStar
  have hErase : ∀ j ∈ S, ∀ B : Finset α, B ∈ 𝒜 ↔ B.erase j ∈ 𝒜 := fun j hj B ↦
    mem_iff_mem_erase_of_coordSlice_eq
      (coordSliceZero_eq_coordSliceOne_of_forall_le_critical_eq hr hp0 hp_le hup h𝒜 heq
        (Finset.mem_filter.mp hj).2) B
  have hSdiffEq : A \ S = A ∩ M := by
    ext x
    simp only [S, M, Finset.mem_sdiff, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ,
      true_and, not_lt]
    exact ⟨fun ⟨hxA, hge⟩ ↦ ⟨hxA, le_antisymm (hp_le x) hge⟩,
      fun ⟨hxA, hEq⟩ ↦ ⟨hxA, hEq.ge⟩⟩
  rw [mem_iff_sdiff_mem_of_forall_erase hErase A, hSdiffEq]

/-- **Critical-threshold star rigidity for upper sets**: if $r \ge 2$, $0 < p_j \le (r - 1) / r$ for
every coordinate $j$, at most $r$ coordinates satisfy $p_j = (r - 1) / r$, and $\mathcal{A}
\subseteq \mathcal{P}(\alpha)$ is an upward-closed $r$-wise intersecting family with
$\mu_{\mathbf{p}}(\mathcal{A}) = (r - 1) / r$, then $\mathcal{A} = \mathcal{S}_i$ for some
coordinate $i \in \alpha$ satisfying $p_i = (r - 1) / r$. -/
theorem exists_eq_starSet_of_forall_le_critical_eq {α : Type*} [Fintype α] [DecidableEq α] {r : ℕ}
    (hr : 2 ≤ r) {p : α → ℝ} (hp0 : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ (r - 1 : ℝ) / r)
    (hcard_crit : #(Finset.univ.filter fun j : α ↦ p j = (r - 1 : ℝ) / r) ≤ r)
    {𝒜 : Finset (Finset α)} (hup : IsUpperSet (𝒜 : Set (Finset α))) (h𝒜 : IsRWiseIntersecting r 𝒜)
    (heq : vecBiasedMeasure p 𝒜 = (r - 1 : ℝ) / r) :
    ∃ i : α, p i = (r - 1 : ℝ) / r ∧ 𝒜 = starSet i := by
  set pStar : ℝ := (r - 1 : ℝ) / r
  have hpStar : pStar ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
  have hp_Ioo : ∀ k, p k ∈ Set.Ioo (0 : ℝ) 1 := fun k ↦ ⟨hp0 k, (hp_le k).trans_lt hpStar.2⟩
  let M : Finset α := Finset.univ.filter fun j : α ↦ p j = pStar
  have hInd : ∀ A : Finset α, A ∈ 𝒜 ↔ A ∩ M ∈ 𝒜 :=
    mem_inter_critical_iff_of_forall_le_critical_eq hr hp0 hp_le hup h𝒜 heq
  have h𝒜_ne : 𝒜.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun hEmp ↦ ?_
    rw [hEmp, vecBiasedMeasure_empty] at heq
    linarith [hpStar.1]
  obtain ⟨A₀, hA₀⟩ := h𝒜_ne
  have hNotEmp : ∅ ∉ 𝒜 := empty_notMem_of_isRWiseIntersecting (by omega) h𝒜
  have hM_ne : M.Nonempty := by
    refine Finset.nonempty_iff_ne_empty.mpr fun hMEmp ↦ ?_
    have hMemEmp : A₀ ∩ M ∈ 𝒜 := (hInd A₀).mp hA₀
    rw [hMEmp, Finset.inter_empty] at hMemEmp
    exact hNotEmp hMemEmp
  obtain ⟨m₀, hm₀⟩ := hM_ne
  have hCommon : ∃ i ∈ M, ∀ A ∈ 𝒜, i ∈ A := by
    by_contra hNo
    push Not at hNo
    choose f hf_mem hf_notMem using fun y : ↥M ↦ hNo y.1 y.2
    let e : ↥M ≃ Fin #M := Fintype.equivFin ↥M |>.trans (Equiv.cast (by rw [Fintype.card_coe]))
    let g : Fin r → ↥M := fun k ↦ if hk : k.1 < #M then e.symm ⟨k.1, hk⟩ else ⟨m₀, hm₀⟩
    let B : Fin r → Finset α := fun k ↦ f (g k) ∩ M
    have hB : ∀ k : Fin r, B k ∈ 𝒜 := fun k ↦ (hInd (f (g k))).mp (hf_mem (g k))
    obtain ⟨x, hx⟩ := (isRWiseIntersecting_iff.mp h𝒜) B hB
    have hxM : x ∈ M := (Finset.mem_inter.mp (hx ⟨0, by omega⟩)).2
    let y : ↥M := ⟨x, hxM⟩
    let k₀ : Fin r := ⟨(e y).1, (e y).2.trans_le hcard_crit⟩
    have hgk₀ : g k₀ = y := by
      simp only [g, k₀, (e y).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    have hxB : x ∈ f y ∩ M := by simpa only [B, hgk₀] using hx k₀
    exact hf_notMem y (Finset.mem_inter.mp hxB).1
  obtain ⟨i, hiM, hi𝒜⟩ := hCommon
  have hpi : p i = pStar := (Finset.mem_filter.mp hiM).2
  have hSub : 𝒜 ⊆ starSet i := subset_starSet_iff.mpr hi𝒜
  refine ⟨i, hpi, eq_of_subset_of_vecBiasedMeasure_eq hp_Ioo hSub ?_⟩
  rw [heq, vecBiasedMeasure_starSet, hpi]

/-- **Critical-threshold star characterization for arbitrary $r$-wise intersecting families**:
under $r \ge 2$, $0 < p_j \le (r - 1) / r$ for all $j$, and at most $r$ coordinates achieving
$p_j = (r - 1) / r$, an $r$-wise intersecting family $\mathcal{A}$ satisfies
$\mu_{\mathbf{p}}(\mathcal{A}) = (r - 1) / r$ if and only if $\mathcal{A} = \mathcal{S}_i$ for some
coordinate $i \in \alpha$ with $p_i = (r - 1) / r$. -/
theorem vecBiasedMeasure_eq_div_of_forall_le_critical_iff {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr : 2 ≤ r) {p : α → ℝ} (hp0 : ∀ j, 0 < p j) (hp_le : ∀ j, p j ≤ (r - 1 : ℝ) / r)
    (hcard_crit : #(Finset.univ.filter fun j : α ↦ p j = (r - 1 : ℝ) / r) ≤ r)
    {𝒜 : Finset (Finset α)} (h𝒜 : IsRWiseIntersecting r 𝒜) :
    vecBiasedMeasure p 𝒜 = (r - 1 : ℝ) / r ↔
      ∃ i : α, p i = (r - 1 : ℝ) / r ∧ 𝒜 = starSet i := by
  refine ⟨fun heq ↦ ?_, ?_⟩
  · have hpStar : (r - 1 : ℝ) / r ∈ Set.Ioo (0 : ℝ) 1 := criticalProb_mem_Ioo hr
    have hp_Ioo : ∀ j, p j ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦ ⟨hp0 j, (hp_le j).trans_lt hpStar.2⟩
    have hp_Icc : ∀ j, p j ∈ Set.Icc (0 : ℝ) 1 := fun j ↦ ⟨(hp_Ioo j).1.le, (hp_Ioo j).2.le⟩
    have hLe₁ := vecBiasedMeasure_le_upset hp_Icc 𝒜
    have hLe₂ := vecBiasedMeasure_le_div_of_isRWiseIntersecting hr (fun j ↦ (hp0 j).le) hp_le
      h𝒜.upset
    have hUpEq : vecBiasedMeasure p (upset 𝒜) = (r - 1 : ℝ) / r := by linarith
    obtain ⟨i, hpi, hi⟩ := exists_eq_starSet_of_forall_le_critical_eq hr hp0 hp_le hcard_crit
      (isUpperSet_coe_upset 𝒜) h𝒜.upset hUpEq
    have hSub : 𝒜 ⊆ starSet i := hi ▸ subset_upset 𝒜
    refine ⟨i, hpi, eq_of_subset_of_vecBiasedMeasure_eq hp_Ioo hSub ?_⟩
    rw [heq, vecBiasedMeasure_starSet, hpi]
  · rintro ⟨i, hpi, rfl⟩
    rw [vecBiasedMeasure_starSet, hpi]

end CriticalThreshold

/-! ### 4. Boundary sharpness at the critical threshold -/

section BoundarySharpness

/-- **Boundary sharpness at the critical threshold on `Fin 3`**: at $r = 2$ and critical bias
$p_* = (2 - 1) / 2 = 1 / 2$ with $3 = r + 1$ critical coordinates, there exists an upward-closed
$2$-wise intersecting family $\mathcal{A} \subseteq \mathcal{P}(\mathrm{Fin}\,3)$ satisfying
$\mu_{1/2}(\mathcal{A}) = 1 / 2$ that is not equal to any star $\mathcal{S}_i$, demonstrating
sharpness of both $p < (r - 1) / r$ in
`Papers.arxiv_2606_31075.exists_eq_starSet_of_unif_vecBiasedMeasure_eq` and
`#(Finset.univ.filter fun j ↦ p j = (r - 1) / r) ≤ r` in
`Papers.arxiv_2606_31075.exists_eq_starSet_of_forall_le_critical_eq`. -/
theorem exists_critical_non_starSet_fin_three :
    ∃ 𝒜 : Finset (Finset (Fin 3)),
      IsUpperSet (𝒜 : Set (Finset (Fin 3))) ∧
        IsRWiseIntersecting 2 𝒜 ∧
        vecBiasedMeasure (fun _ ↦ (2 - 1 : ℝ) / 2) 𝒜 = (2 - 1 : ℝ) / 2 ∧
        ∀ i : Fin 3, 𝒜 ≠ starSet i := by
  let 𝒜 : Finset (Finset (Fin 3)) := Finset.univ.filter fun A ↦ 2 ≤ #A
  have hCoe : (𝒜 : Set (Finset (Fin 3))) = BooleanFunction.majorityFin3 := by
    ext A
    simp [𝒜]
  refine ⟨𝒜, ?_, ?_, ?_, fun i hEq ↦ ?_⟩
  · rw [hCoe]
    exact BooleanFunction.isNontrivialUpperSet_majorityFin3.isUpperSet
  · rw [isRWiseIntersecting_two_iff]
    intro A hA B hB
    rw [Finset.mem_coe, Finset.mem_filter] at hA hB
    by_contra hDisj
    have hCard := Finset.card_union_of_disjoint hDisj
    have hLe : #(A ∪ B) ≤ 3 := by
      simpa [Fintype.card_fin] using Finset.card_le_univ (A ∪ B)
    omega
  · rw [vecBiasedMeasure_const_eq_pBiasedMeasure, hCoe,
      show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num]
    exact BooleanFunction.pBiasedMeasure_majorityFin3_half
  · have hMem : ({i} : Finset (Fin 3)) ∈ 𝒜 := by
      rw [hEq, mem_starSet, Finset.mem_singleton]
    simp [𝒜] at hMem

end BoundarySharpness

end

end Papers.arxiv_2606_31075
