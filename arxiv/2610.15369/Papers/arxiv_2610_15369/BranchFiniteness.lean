module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rintaro Okahara, Kei Kobayashi, "Three
   Homoscedastic Gaussian Components Have at Most Four Modes", arXiv:2610.15369,
   https://arxiv.org/abs/2610.15369. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15369.InverseBranches

import TauCeti.Analysis.Analytic.IsolatedZeros

/-!
# Coordinate Branch Sums and Unconditional Finiteness of Simplex Stationary Solutions

Coordinate branch sums and unconditional finiteness of simplex stationary solutions for Rintaro
Okahara and Kei Kobayashi, *Three Homoscedastic Gaussian Components Have at Most Four Modes*
(`arXiv:2610.15369`, `Four_Modes_arXiv_HTMLfix.tex`):

* **Boolean-indexed coordinate branches and sums**: `coordBranch` and `coordBranchSum`, together
  with exact characterizations of single-coordinate positive stationary solutions and
  three-coordinate simplex multipliers across all $a_i \in \mathbb{R}$ and $w_i > 0$.
* **All-nonpositive uniqueness**: strict monotonicity of the all-lower branch sum across the
  admissible multiplier domain and global uniqueness (`Set.Subsingleton`) of simplex stationary
  solutions when $a_i \le 0$ for every coordinate.
* **Square-root uniformization and unconditional finiteness**: entire real-analytic uniformization
  $\tau = \sqrt{\lambda_{\max} - \lambda}$ of every valid coordinate branch via `signedBranch`,
  compact-interval zero isolation, and finiteness of simplex stationary solutions and multipliers
  for arbitrary $a, w : \mathrm{Fin}\,3 \to \mathbb{R}$ with $w_i > 0$ (including zero or negative
  $a_i$, repeated coefficients, and tied coordinate barriers).

## Main declarations

* `Papers.arxiv_2610_15369.coordBranch`, `Papers.arxiv_2610_15369.coordBranch_pos`,
  `Papers.arxiv_2610_15369.coordBranch_spec`,
  `Papers.arxiv_2610_15369.coord_pos_and_eq_iff_exists_coordBranch`,
  `Papers.arxiv_2610_15369.finite_coord_stationary_solutions`.
* `Papers.arxiv_2610_15369.coordBranchSum`, `Papers.arxiv_2610_15369.coordBranchSum_pos`,
  `Papers.arxiv_2610_15369.exists_simplex_stationary_eq_iff_exists_coordBranchSum`,
  `Papers.arxiv_2610_15369.subsingleton_simplex_stationary_solutions_of_nonpos`.
* `Papers.arxiv_2610_15369.finite_setOf_coordBranchSum_eq_one`,
  `Papers.arxiv_2610_15369.finite_simplex_stationary_multipliers`,
  `Papers.arxiv_2610_15369.finite_simplex_stationary_solutions`.

## Source correspondence

* `Four_Modes_arXiv_HTMLfix.tex`:
  - Section 2 (`\eqref{eq:stationary}`, `\eqref{eq:branches}`, `\eqref{eq:sumderivative}`,
    lines 255–307): `coordBranch`, `coordBranchSum`,
    `exists_simplex_stationary_eq_iff_exists_coordBranchSum`,
    `subsingleton_simplex_stationary_solutions_of_nonpos`.
  - Appendix B (`\label{app:genericity}`, lines 1146–1159):
    `finite_setOf_coordBranchSum_eq_one`, `finite_coord_stationary_solutions`,
    `finite_simplex_stationary_multipliers`, `finite_simplex_stationary_solutions`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2610_15369

/-! ### 1. Boolean-indexed coordinate branch selector and fixed-multiplier slices -/

/-- Coordinate stationary branch selected by a boolean flag: `coordLower a w lam` for `false` and
`coordUpper a w lam` for `true`. -/
noncomputable def coordBranch (a w : ℝ) (b : Bool) (lam : ℝ) : ℝ :=
  if b then coordUpper a w lam else coordLower a w lam

theorem coordBranch_def (a w : ℝ) (b : Bool) (lam : ℝ) :
    coordBranch a w b lam = if b then coordUpper a w lam else coordLower a w lam := rfl

@[simp, grind =]
theorem coordBranch_false (a w lam : ℝ) :
    coordBranch a w false lam = coordLower a w lam := rfl

@[simp, grind =]
theorem coordBranch_true (a w lam : ℝ) :
    coordBranch a w true lam = coordUpper a w lam := rfl

/-- Every admissible coordinate branch (`b = true → 0 < a`) is strictly positive for $w > 0$. -/
theorem coordBranch_pos {a w : ℝ} (hw : 0 < w) {b : Bool} (hb : b = true → 0 < a) (lam : ℝ) :
    0 < coordBranch a w b lam := by
  cases b with
  | false => simpa using coordLower_pos hw lam
  | true => simpa using coordUpper_pos (hb rfl) w lam

/-- Every admissible coordinate branch solves $\log(p / w) - a p + a / 2 = \lambda$ whenever
$\lambda \le \eta$ for $a > 0$. -/
theorem coordBranch_spec {a w lam : ℝ} (hw : 0 < w) {b : Bool} (hb : b = true → 0 < a)
    (hlam : 0 < a → lam ≤ coordBarrier a w) :
    Real.log (coordBranch a w b lam / w) - a * coordBranch a w b lam + a / 2 = lam := by
  cases b with
  | false =>
    simp only [coordBranch_false]
    rcases lt_or_ge 0 a with ha | ha
    · exact coordLower_spec_of_pos ha hw (hlam ha)
    · exact coordLower_spec_of_nonpos ha hw lam
  | true =>
    simp only [coordBranch_true]
    exact coordUpper_spec (hb rfl) hw (hlam (hb rfl))

/-- Exact characterization of positive solutions to the single-coordinate stationary equation
$\log(t / w) - a t + a / 2 = \lambda$ for $w > 0$ across all $a, \lambda \in \mathbb{R}$. -/
theorem coord_pos_and_eq_iff_exists_coordBranch {a w lam t : ℝ} (hw : 0 < w) :
    0 < t ∧ Real.log (t / w) - a * t + a / 2 = lam ↔
      (0 < a → lam ≤ coordBarrier a w) ∧
        ∃ b : Bool, (b = true → 0 < a) ∧ t = coordBranch a w b lam := by
  refine ⟨fun ⟨ht, heq⟩ ↦ ?_, ?_⟩
  · rcases lt_or_ge 0 a with ha | ha
    · have hle : lam ≤ coordBarrier a w := by
        by_contra hgt
        exact not_coord_eq_of_pos_of_gt ha hw (not_le.mp hgt) ht heq
      refine ⟨fun _ ↦ hle, ?_⟩
      rcases (coord_eq_iff_of_pos_of_le ha hw hle).mp ⟨ht, heq⟩ with rfl | rfl
      · exact ⟨false, fun h ↦ Bool.noConfusion h, rfl⟩
      · exact ⟨true, fun _ ↦ ha, rfl⟩
    · refine ⟨fun hpos ↦ (ha.not_gt hpos).elim, false, fun h ↦ Bool.noConfusion h, ?_⟩
      exact (coord_eq_iff_of_nonpos ha hw).mp ⟨ht, heq⟩
  · rintro ⟨hlam, b, hb, rfl⟩
    exact ⟨coordBranch_pos hw hb lam, coordBranch_spec hw hb hlam⟩

/-- For any fixed multiplier $\lambda \in \mathbb{R}$ and positive weights $w_i > 0$, the system
$\log(p_i / w_i) - a_i p_i + a_i / 2 = \lambda$ with $p_i > 0$ has finitely many solutions
$p : \mathrm{Fin}\,3 \to \mathbb{R}$. -/
theorem finite_coord_stationary_solutions (a w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) (lam : ℝ) :
    { p : Fin 3 → ℝ | (∀ i, 0 < p i) ∧
      ∀ i, Real.log (p i / w i) - a i * p i + a i / 2 = lam }.Finite := by
  refine (Set.finite_range (fun (σ : Fin 3 → Bool) i ↦ coordBranch (a i) (w i) (σ i) lam)).subset ?_
  intro p ⟨hp, heq⟩
  have hmem : ∀ i, ∃ b : Bool, p i = coordBranch (a i) (w i) b lam := fun i ↦ by
    obtain ⟨_, b, _, hpb⟩ := (coord_pos_and_eq_iff_exists_coordBranch (hw i)).mp ⟨hp i, heq i⟩
    exact ⟨b, hpb⟩
  choose σ hσ using hmem
  exact ⟨σ, funext fun i ↦ (hσ i).symm⟩

/-! ### 2. Three-coordinate branch sums and all-lower monotonicity -/

/-- Sum of the three coordinate stationary branches selected by $\sigma : \mathrm{Fin}\,3 \to
\mathrm{Bool}$ at multiplier $\lambda$. -/
noncomputable def coordBranchSum (a w : Fin 3 → ℝ) (σ : Fin 3 → Bool) (lam : ℝ) : ℝ :=
  ∑ i, coordBranch (a i) (w i) (σ i) lam

theorem coordBranchSum_def (a w : Fin 3 → ℝ) (σ : Fin 3 → Bool) (lam : ℝ) :
    coordBranchSum a w σ lam = ∑ i, coordBranch (a i) (w i) (σ i) lam := rfl

private noncomputable def allLowerSum (a w : Fin 3 → ℝ) (lam : ℝ) : ℝ :=
  ∑ i, coordLower (a i) (w i) lam

private lemma allLowerSum_def (a w : Fin 3 → ℝ) (lam : ℝ) :
    allLowerSum a w lam = ∑ i, coordLower (a i) (w i) lam := rfl

private lemma coordBranchSum_const_false (a w : Fin 3 → ℝ) (lam : ℝ) :
    coordBranchSum a w (fun _ ↦ false) lam = allLowerSum a w lam := rfl

/-- Every admissible three-coordinate branch sum is strictly positive when $w_i > 0$. -/
theorem coordBranchSum_pos {a w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) {σ : Fin 3 → Bool}
    (hσ : ∀ i, σ i = true → 0 < a i) (lam : ℝ) :
    0 < coordBranchSum a w σ lam :=
  Finset.sum_pos (fun i _ ↦ coordBranch_pos (hw i) (hσ i) lam) Finset.univ_nonempty

/-- A real number $\lambda$ is the multiplier of a positive simplex stationary solution if and only
if $\lambda$ lies at or below every positive-coordinate barrier and `coordBranchSum a w σ lam = 1`
for some admissible branch choice $\sigma$. -/
theorem exists_simplex_stationary_eq_iff_exists_coordBranchSum {a w : Fin 3 → ℝ}
    (hw : ∀ i, 0 < w i) {lam : ℝ} :
    (∃ p : Fin 3 → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      ∀ i, Real.log (p i / w i) - a i * p i + a i / 2 = lam) ↔
    (∀ i, 0 < a i → lam ≤ coordBarrier (a i) (w i)) ∧
      ∃ σ : Fin 3 → Bool, (∀ i, σ i = true → 0 < a i) ∧ coordBranchSum a w σ lam = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, hsum, heq⟩
    have hcoord := fun i ↦ (coord_pos_and_eq_iff_exists_coordBranch (hw i)).mp ⟨hp i, heq i⟩
    refine ⟨fun i ha ↦ (hcoord i).1 ha, ?_⟩
    choose σ hσ hpeq using fun i ↦ (hcoord i).2
    refine ⟨σ, hσ, ?_⟩
    rw [coordBranchSum_def, ← hsum]
    exact Finset.sum_congr rfl fun i _ ↦ (hpeq i).symm
  · rintro ⟨hlam, σ, hσ, hsum⟩
    refine ⟨fun i ↦ coordBranch (a i) (w i) (σ i) lam,
      fun i ↦ coordBranch_pos (hw i) (hσ i) lam, hsum,
      fun i ↦ coordBranch_spec (hw i) (hσ i) (hlam i)⟩

private lemma strictMonoOn_coordLower_admissible {a w : ℝ} (hw : 0 < w) :
    StrictMonoOn (coordLower a w) { lam : ℝ | 0 < a → lam ≤ coordBarrier a w } := by
  intro x hx y hy hxy
  rcases lt_or_ge 0 a with ha | ha
  · exact strictMonoOn_coordLower_of_pos ha w (hx ha) (hy ha) hxy
  · exact strictMono_coordLower_of_nonpos ha hw hxy

private lemma strictMonoOn_allLowerSum (a : Fin 3 → ℝ) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i) :
    StrictMonoOn (allLowerSum a w) { lam : ℝ | ∀ i, 0 < a i → lam ≤ coordBarrier (a i) (w i) } := by
  intro x hx y hy hxy
  rw [allLowerSum_def, allLowerSum_def, Fin.sum_univ_three, Fin.sum_univ_three]
  have h0 := strictMonoOn_coordLower_admissible (hw 0) (fun h ↦ hx 0 h) (fun h ↦ hy 0 h) hxy
  have h1 := strictMonoOn_coordLower_admissible (hw 1) (fun h ↦ hx 1 h) (fun h ↦ hy 1 h) hxy
  have h2 := strictMonoOn_coordLower_admissible (hw 2) (fun h ↦ hx 2 h) (fun h ↦ hy 2 h) hxy
  linarith

private lemma strictMono_allLowerSum_of_nonpos {a w : Fin 3 → ℝ} (ha : ∀ i, a i ≤ 0)
    (hw : ∀ i, 0 < w i) : StrictMono (allLowerSum a w) := by
  intro x y hxy
  exact strictMonoOn_allLowerSum a hw (fun i hpos ↦ ((ha i).not_gt hpos).elim)
    (fun i hpos ↦ ((ha i).not_gt hpos).elim) hxy

private lemma subsingleton_setOf_allLowerSum_eq (a : Fin 3 → ℝ) {w : Fin 3 → ℝ} (hw : ∀ i, 0 < w i)
    (c : ℝ) :
    { lam : ℝ | (∀ i, 0 < a i → lam ≤ coordBarrier (a i) (w i)) ∧
      allLowerSum a w lam = c }.Subsingleton := by
  intro x ⟨hx_dom, hx_eq⟩ y ⟨hy_dom, hy_eq⟩
  exact (strictMonoOn_allLowerSum a hw).injOn hx_dom hy_dom (hx_eq.trans hy_eq.symm)

/-- When $a_i \le 0$ for every coordinate and $w_i > 0$, the simplex stationary system has at most
one solution. -/
theorem subsingleton_simplex_stationary_solutions_of_nonpos {a w : Fin 3 → ℝ}
    (ha : ∀ i, a i ≤ 0) (hw : ∀ i, 0 < w i) :
    { p : Fin 3 → ℝ | (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      ∃ lam : ℝ, ∀ i, Real.log (p i / w i) - a i * p i + a i / 2 = lam }.Subsingleton := by
  rintro p₁ ⟨hp₁, hsum₁, lam₁, heq₁⟩ p₂ ⟨hp₂, hsum₂, lam₂, heq₂⟩
  have hc₁ : ∀ i, p₁ i = coordLower (a i) (w i) lam₁ := fun i ↦
    (coord_eq_iff_of_nonpos (ha i) (hw i)).mp ⟨hp₁ i, heq₁ i⟩
  have hc₂ : ∀ i, p₂ i = coordLower (a i) (w i) lam₂ := fun i ↦
    (coord_eq_iff_of_nonpos (ha i) (hw i)).mp ⟨hp₂ i, heq₂ i⟩
  have hS₁ : allLowerSum a w lam₁ = 1 := by
    rw [allLowerSum_def, ← hsum₁]
    exact Finset.sum_congr rfl fun i _ ↦ (hc₁ i).symm
  have hS₂ : allLowerSum a w lam₂ = 1 := by
    rw [allLowerSum_def, ← hsum₂]
    exact Finset.sum_congr rfl fun i _ ↦ (hc₂ i).symm
  have hlam : lam₁ = lam₂ :=
    (strictMono_allLowerSum_of_nonpos ha hw).injective (hS₁.trans hS₂.symm)
  funext i
  rw [hc₁ i, hc₂ i, hlam]

/-! ### 3. Entire square-root uniformization and unconditional finiteness -/

private noncomputable def uniCoord (a w lamMax : ℝ) (b : Bool) (τ : ℝ) : ℝ :=
  if 0 < a then
    if coordBarrier a w ≤ lamMax then
      if b then a⁻¹ * signedBranch τ else a⁻¹ * signedBranch (-τ)
    else
      coordBranch a w b (lamMax - τ ^ 2)
  else
    coordLower a w (lamMax - τ ^ 2)

private lemma analyticOnNhd_uniCoord (a : ℝ) {w : ℝ} (hw : 0 < w) (lamMax : ℝ) (b : Bool) :
    AnalyticOnNhd ℝ (uniCoord a w lamMax b) univ := by
  intro τ₀ _
  have hquad : AnalyticAt ℝ (fun τ : ℝ ↦ lamMax - τ ^ 2) τ₀ :=
    analyticAt_const.sub (analyticAt_id.fun_pow 2)
  by_cases ha : 0 < a
  · by_cases hbar : coordBarrier a w ≤ lamMax
    · cases b with
      | false =>
        have hfun : uniCoord a w lamMax false = fun τ ↦ a⁻¹ * signedBranch (-τ) := by
          funext τ; simp only [uniCoord, ha, hbar, ↓reduceIte, Bool.false_eq_true]
        rw [hfun]
        exact analyticAt_const.fun_mul
          ((analyticOnNhd_signedBranch (-τ₀) trivial).comp_of_eq analyticAt_id.neg rfl)
      | true =>
        have hfun : uniCoord a w lamMax true = fun τ ↦ a⁻¹ * signedBranch τ := by
          funext τ; simp only [uniCoord, ha, hbar, ↓reduceIte]
        rw [hfun]
        exact analyticAt_const.fun_mul (analyticOnNhd_signedBranch τ₀ trivial)
    · have hlt : lamMax - τ₀ ^ 2 < coordBarrier a w := by
        linarith [not_le.mp hbar, sq_nonneg τ₀]
      cases b with
      | false =>
        have hfun : uniCoord a w lamMax false = fun τ ↦ coordLower a w (lamMax - τ ^ 2) := by
          funext τ; simp only [uniCoord, ha, hbar, ↓reduceIte, coordBranch_false]
        rw [hfun]
        exact (analyticOnNhd_coordLower_of_pos ha w (lamMax - τ₀ ^ 2) hlt).comp_of_eq hquad rfl
      | true =>
        have hfun : uniCoord a w lamMax true = fun τ ↦ coordUpper a w (lamMax - τ ^ 2) := by
          funext τ; simp only [uniCoord, ha, hbar, ↓reduceIte, coordBranch_true]
        rw [hfun]
        exact (analyticOnNhd_coordUpper a w (lamMax - τ₀ ^ 2) hlt).comp_of_eq hquad rfl
  · have hfun : uniCoord a w lamMax b = fun τ ↦ coordLower a w (lamMax - τ ^ 2) := by
      funext τ; simp only [uniCoord, ha, ↓reduceIte]
    rw [hfun]
    exact (analyticOnNhd_coordLower_of_nonpos (not_lt.mp ha) hw (lamMax - τ₀ ^ 2)
      trivial).comp_of_eq hquad rfl

private lemma uniCoord_eq_coordBranch {a w lamMax : ℝ} {b : Bool} (hb : b = true → 0 < a)
    (hmax : 0 < a → lamMax ≤ coordBarrier a w) {τ : ℝ} (hτ : 0 ≤ τ) :
    uniCoord a w lamMax b τ = coordBranch a w b (lamMax - τ ^ 2) := by
  by_cases ha : 0 < a
  · by_cases hbar : coordBarrier a w ≤ lamMax
    · have heq : coordBarrier a w - (lamMax - τ ^ 2) = τ ^ 2 := by
        linarith [le_antisymm hbar (hmax ha)]
      cases b with
      | false =>
        simp only [uniCoord, ha, hbar, ↓reduceIte, Bool.false_eq_true, coordBranch_false]
        rw [coordLower_of_pos ha, heq, signedBranch_neg_of_nonneg hτ]
      | true =>
        simp only [uniCoord, ha, hbar, ↓reduceIte, coordBranch_true]
        rw [coordUpper_def, heq, signedBranch_of_nonneg hτ]
    · simp only [uniCoord, ha, hbar, ↓reduceIte]
  · cases b with
    | false => simp only [uniCoord, ha, ↓reduceIte, coordBranch_false]
    | true => exact (ha (hb rfl)).elim

private lemma exists_lt_and_one_lt_coordBranchSum_of_le (a w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (σ : Fin 3 → Bool) (hσ : ∀ i, σ i = true → 0 < a i) {i₀ : Fin 3} (hi₀ : σ i₀ = true)
    (lamMax : ℝ) :
    ∃ lam₀ < lamMax, ∀ lam ≤ lam₀, 1 < coordBranchSum a w σ lam := by
  obtain ⟨M, hM⟩ := eventually_atBot.mp
    ((tendsto_coordUpper_atBot (hσ i₀ hi₀) (w i₀)).eventually_gt_atTop 1)
  refine ⟨min M (lamMax - 1), by linarith [min_le_right M (lamMax - 1)], fun lam hlam ↦ ?_⟩
  have h1 : 1 < coordBranch (a i₀) (w i₀) (σ i₀) lam := by
    rw [hi₀, coordBranch_true]
    exact hM lam (hlam.trans (min_le_left M (lamMax - 1)))
  have hle : coordBranch (a i₀) (w i₀) (σ i₀) lam ≤ coordBranchSum a w σ lam :=
    Finset.single_le_sum (fun i _ ↦ (coordBranch_pos (hw i) (hσ i) lam).le) (Finset.mem_univ i₀)
  exact h1.trans_le hle

/-- For any valid sign assignment $\sigma : \mathrm{Fin}\,3 \to \mathrm{Bool}$ (satisfying
$\sigma_i = \mathrm{true} \to 0 < a_i$) and positive weights $w_i > 0$, the equation
`coordBranchSum a w σ lam = 1` has finitely many solutions in the admissible multiplier domain. -/
theorem finite_setOf_coordBranchSum_eq_one (a w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i)
    (σ : Fin 3 → Bool) (hσ : ∀ i, σ i = true → 0 < a i) :
    { lam : ℝ | (∀ i, 0 < a i → lam ≤ coordBarrier (a i) (w i)) ∧
      coordBranchSum a w σ lam = 1 }.Finite := by
  classical
  by_cases hfalse : ∀ i, σ i = false
  · have hsum_eq : ∀ lam, coordBranchSum a w σ lam = allLowerSum a w lam := fun lam ↦ by
      rw [show σ = fun _ ↦ false from funext hfalse, coordBranchSum_const_false]
    refine (subsingleton_setOf_allLowerSum_eq a hw 1).finite.subset fun lam ⟨hdom, heq⟩ ↦ ?_
    exact ⟨hdom, (hsum_eq lam).symm.trans heq⟩
  · push Not at hfalse
    obtain ⟨i₀, hi₀_ne⟩ := hfalse
    have hi₀ : σ i₀ = true := Bool.eq_true_of_not_eq_false hi₀_ne
    have ha₀ : 0 < a i₀ := hσ i₀ hi₀
    let posIdx : Finset (Fin 3) := Finset.univ.filter (fun i ↦ 0 < a i)
    have hpos_ne : posIdx.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, ha₀⟩⟩
    let barriers : Finset ℝ := posIdx.image (fun i ↦ coordBarrier (a i) (w i))
    have hbar_ne : barriers.Nonempty := hpos_ne.image _
    let lamMax : ℝ := barriers.min' hbar_ne
    have hmax_le : ∀ i, 0 < a i → lamMax ≤ coordBarrier (a i) (w i) := fun i hai ↦
      Finset.min'_le barriers _
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hai⟩, rfl⟩)
    obtain ⟨i_min, hi_min_mem, hi_min_eq⟩ := Finset.mem_image.mp (Finset.min'_mem barriers hbar_ne)
    have ha_min : 0 < a i_min := (Finset.mem_filter.mp hi_min_mem).2
    obtain ⟨lam₀, hlam₀_lt, hlam₀_gt_one⟩ :=
      exists_lt_and_one_lt_coordBranchSum_of_le a w hw σ hσ hi₀ lamMax
    let g : ℝ → ℝ := fun τ ↦ (∑ i : Fin 3, uniCoord (a i) (w i) lamMax (σ i) τ) - 1
    have hg_an : AnalyticOnNhd ℝ g univ := by
      intro τ₀ _
      have h0 := analyticOnNhd_uniCoord (a 0) (hw 0) lamMax (σ 0) τ₀ trivial
      have h1 := analyticOnNhd_uniCoord (a 1) (hw 1) lamMax (σ 1) τ₀ trivial
      have h2 := analyticOnNhd_uniCoord (a 2) (hw 2) lamMax (σ 2) τ₀ trivial
      have hfun : g = fun τ ↦ (uniCoord (a 0) (w 0) lamMax (σ 0) τ +
          uniCoord (a 1) (w 1) lamMax (σ 1) τ +
          uniCoord (a 2) (w 2) lamMax (σ 2) τ) - 1 := by
        funext τ; simp only [g, Fin.sum_univ_three]
      rw [hfun]
      exact ((h0.add h1).add h2).sub analyticAt_const
    have hg_eq : ∀ {τ : ℝ}, 0 ≤ τ → g τ = coordBranchSum a w σ (lamMax - τ ^ 2) - 1 :=
      fun {τ} hτ ↦ by
        simp only [g, coordBranchSum_def, sub_left_inj]
        exact Finset.sum_congr rfl fun i _ ↦ uniCoord_eq_coordBranch (hσ i) (hmax_le i) hτ
    let T : ℝ := √(lamMax - lam₀)
    have hT_sq : lamMax - T ^ 2 = lam₀ := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hlam₀_lt.le)]; ring
    have hgT_ne : g T ≠ 0 := by
      rw [hg_eq (Real.sqrt_nonneg _), hT_sq]
      exact (sub_pos.mpr (hlam₀_gt_one lam₀ le_rfl)).ne'
    have hZ_fin : { τ ∈ Icc 0 T | g τ = 0 }.Finite :=
      hg_an.finite_setOf_mem_and_eq_zero_of_isCompact isPreconnected_univ (mem_univ T) hgT_ne
        isCompact_Icc (subset_univ _)
    refine (hZ_fin.image (fun τ : ℝ ↦ lamMax - τ ^ 2)).subset ?_
    rintro lam ⟨hdom, hsum⟩
    have hlam_le_max : lam ≤ lamMax := (hdom i_min ha_min).trans_eq hi_min_eq
    have hlam₀_lt_lam : lam₀ < lam := by
      by_contra hle
      exact (hlam₀_gt_one lam (not_lt.mp hle)).ne' hsum
    let τ : ℝ := √(lamMax - lam)
    have hτ_nonneg : 0 ≤ τ := Real.sqrt_nonneg _
    have hτ_le_T : τ ≤ T := Real.sqrt_le_sqrt (by linarith)
    have hτ_sq : lamMax - τ ^ 2 = lam := by
      rw [Real.sq_sqrt (sub_nonneg.mpr hlam_le_max)]; ring
    refine ⟨τ, ⟨⟨hτ_nonneg, hτ_le_T⟩, ?_⟩, hτ_sq⟩
    rw [hg_eq hτ_nonneg, hτ_sq, hsum, sub_self]

/-- For arbitrary coefficients $a : \mathrm{Fin}\,3 \to \mathbb{R}$ and positive weights $w_i > 0$,
the set of multipliers $\lambda \in \mathbb{R}$ admitting a positive simplex solution to
$\log(p_i / w_i) - a_i p_i + a_i / 2 = \lambda$ is finite. -/
theorem finite_simplex_stationary_multipliers (a w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    { lam : ℝ | ∃ p : Fin 3 → ℝ, (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      ∀ i, Real.log (p i / w i) - a i * p i + a i / 2 = lam }.Finite := by
  have hfin_union :
      (⋃ σ : Fin 3 → Bool,
        { lam : ℝ | (∀ i, 0 < a i → lam ≤ coordBarrier (a i) (w i)) ∧
          (∀ i, σ i = true → 0 < a i) ∧ coordBranchSum a w σ lam = 1 }).Finite := by
    refine finite_iUnion fun σ ↦ ?_
    by_cases hσ : ∀ i, σ i = true → 0 < a i
    · exact (finite_setOf_coordBranchSum_eq_one a w hw σ hσ).subset fun _ ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩
    · exact finite_empty.subset fun _ ⟨_, hσ', _⟩ ↦ (hσ hσ').elim
  refine hfin_union.subset fun lam hlam ↦ ?_
  obtain ⟨hdom, σ, hσ, hsum⟩ := (exists_simplex_stationary_eq_iff_exists_coordBranchSum hw).mp hlam
  exact mem_iUnion.mpr ⟨σ, hdom, hσ, hsum⟩

/-- Unconditional finiteness of simplex stationary solutions: for any $a, w : \mathrm{Fin}\,3 \to
\mathbb{R}$ with $w_i > 0$ (including zero or negative $a_i$, repeated $a_i$, and tied coordinate
barriers), the three-coordinate simplex stationary system has finitely many solutions. -/
theorem finite_simplex_stationary_solutions (a w : Fin 3 → ℝ) (hw : ∀ i, 0 < w i) :
    { p : Fin 3 → ℝ | (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
      ∃ lam : ℝ, ∀ i, Real.log (p i / w i) - a i * p i + a i / 2 = lam }.Finite := by
  refine ((finite_simplex_stationary_multipliers a w hw).biUnion fun lam _ ↦
    finite_coord_stationary_solutions a w hw lam).subset ?_
  rintro p ⟨hp, hsum, lam, heq⟩
  exact mem_biUnion ⟨p, hp, hsum, heq⟩ ⟨hp, heq⟩

end Papers.arxiv_2610_15369
