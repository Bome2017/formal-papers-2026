module

public import PaperLib.MeasureTheory.Function.BoundedLowerOscillation.CoifmanRochberg

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Bellman Function Proof of the Sharp One-Sided John--Nirenberg Inequality for BLO

This module formalizes the Bellman function proof and local-mean-excess refinement from Section 2.2
of Chao Zhang, *Sharp constants in the One-sided John--Nirenberg inequality for functions of
bounded lower oscillation* (`arXiv:2608.10892`). Entirely avoiding F. Riesz's rising sun lemma,
this argument constructs an explicit Bellman candidate on the state strip
$\overline{\mathcal{D}} = \{(z, y) \in \mathbb{R}^2 : -1 \le y \le z \le y + 1\}$ and combines
concavity in the mean variable $z$, antitonicity in the essential-infimum variable $y$, balanced
interval splitting, and one-dimensional Lebesgue differentiation to establish both the sharp
local-mean-excess distribution bound and a second proof of the sharp one-sided John--Nirenberg
inequality with constants $c_1^* = e$ and $c_2^* = 1$.

## Main declarations

All declarations below reside in `namespace Papers.arxiv_2608_10892`:

* `bloBellmanRate`, `bloBellmanDomain`, `bloBellmanCandidate`: auxiliary rate $q(t)$, closed
  Bellman state strip $\overline{\mathcal{D}}$, and Bellman candidate $U_a(z, y)$.
* `indicator_Ioi_le_bloBellmanCandidate_diag`, `concaveOn_bloBellmanCandidate_fst`,
  `bloBellmanCandidate_antitone_snd`, `bloBellmanCandidate_dynamic_le`: diagonal obstacle,
  concavity in $z$, antitonicity in $y$, and dynamic-programming inequality for $U_a$.
* `blo_weighted_split_identity`, `exists_blo_balanced_split_Ico`, `exists_blo_balanced_split`:
  weighted mean-excess identity and balanced interval splitting for $\mathrm{BLO}$ functions.
* `bellman_induction_blo`: Bellman induction tail estimate for zero-mean functions with localized
  $\mathrm{BLO}$ seminorm at most $1$.
* `bloBellmanRefinedBound`, `bellman_refinement_blo`,
  `one_sided_john_nirenberg_blo_of_bellman`, `one_sided_john_nirenberg_blo_full_of_bellman`,
  `bellman_refinement_blo_neg_log_Ioo_zero_one`: refined Bellman tail bound $\mathcal{B}(x_I, L)$,
  its three-regime piecewise form, the local-mean-excess distribution refinement, the resulting
  second proof of the sharp one-sided John--Nirenberg inequality, and concrete non-vacuity
  instantiation on $-\log x$ on $(0, 1)$.

## Source correspondence

Corresponds to Section 1 and Section 2.2 of `arXiv:2608.10892`:

* Eq. (12): `bloBellmanRate`, `bloBellmanRate_def`,
  `bloBellmanRate_of_le_one`, `bloBellmanRate_of_one_le`, `bloBellmanRate_pos`,
  `continuous_bloBellmanRate`, `continuousOn_bloBellmanRate`, `bloBellmanDomain`,
  `bloBellmanDomain_def`, `mem_bloBellmanDomain_iff`, `bloBellmanCandidate`,
  `bloBellmanCandidate_def`, `bloBellmanCandidate_nonneg`, `bloBellmanCandidate_le_one`.
* Eq. (14): `indicator_Ioi_le_bloBellmanCandidate_diag`.
* Eq. (15): `concaveOn_bloBellmanCandidate_fst`, `bloBellmanCandidate_antitone_snd`.
* Eq. (17): `blo_weighted_split_identity`.
* Eq. (16): `exists_blo_balanced_split_Ico`, `exists_blo_balanced_split`.
* Eq. (18): `bloBellmanCandidate_dynamic_le`.
* Lemma 2.8 & Eq. (13): `bellman_induction_blo`.
* Theorem 2.9 & Eq. (19):
  `bloBellmanRefinedBound`, `bloBellmanRefinedBound_def`, `bloBellmanRefinedBound_eq_one`,
  `bloBellmanRefinedBound_eq_div`, `bloBellmanRefinedBound_eq_mul_exp`,
  `bloBellmanRefinedBound_le_min_one_exp`, `bellman_refinement_blo`,
  `one_sided_john_nirenberg_blo_of_bellman`, `one_sided_john_nirenberg_blo_full_of_bellman`,
  `bellman_refinement_blo_neg_log_Ioo_zero_one`.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2608_10892

/-! ### 1. Bellman Auxiliary Rate, State Domain, and Candidate Function -/

section BellmanCandidate

/-- Auxiliary Bellman rate `q(t)` equal to `t` for `t ≤ 1` and `Real.exp (t - 1)` for `1 < t`. -/
noncomputable def bloBellmanRate (t : ℝ) : ℝ :=
  if t ≤ 1 then t else Real.exp (t - 1)

/-- Definitional unfolding of `bloBellmanRate`. -/
theorem bloBellmanRate_def (t : ℝ) :
    bloBellmanRate t = if t ≤ 1 then t else Real.exp (t - 1) := rfl

/-- For `t ≤ 1`, `bloBellmanRate t = t`. -/
theorem bloBellmanRate_of_le_one {t : ℝ} (ht : t ≤ 1) : bloBellmanRate t = t := by
  simp [bloBellmanRate_def, ht]

/-- For `1 ≤ t`, `bloBellmanRate t = Real.exp (t - 1)` (agreeing at `t = 1`). -/
theorem bloBellmanRate_of_one_le {t : ℝ} (ht : 1 ≤ t) :
    bloBellmanRate t = Real.exp (t - 1) := by
  rw [bloBellmanRate_def]
  split_ifs with hle
  · obtain rfl : t = 1 := le_antisymm hle ht
    simp
  · rfl

@[simp]
theorem bloBellmanRate_one : bloBellmanRate 1 = 1 :=
  bloBellmanRate_of_le_one le_rfl

/-- Strict positivity of `bloBellmanRate t` for `0 < t`. -/
theorem bloBellmanRate_pos {t : ℝ} (ht : 0 < t) : 0 < bloBellmanRate t := by
  rw [bloBellmanRate_def]
  split_ifs with hle
  · exact ht
  · exact Real.exp_pos (t - 1)

/-- Nonnegativity of `bloBellmanRate t` for `0 ≤ t`. -/
theorem bloBellmanRate_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ bloBellmanRate t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [bloBellmanRate_of_le_one zero_le_one]
  · exact (bloBellmanRate_pos hpos).le

/-- Global continuity of `bloBellmanRate` across the transition point `t = 1`. -/
theorem continuous_bloBellmanRate : Continuous bloBellmanRate := by
  refine continuous_if_le continuous_id continuous_const continuousOn_id
    (Real.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn fun x hx ↦ ?_
  subst hx
  simp

/-- Continuity of `bloBellmanRate` on `(0, ∞)`. -/
theorem continuousOn_bloBellmanRate : ContinuousOn bloBellmanRate (Ioi 0) :=
  continuous_bloBellmanRate.continuousOn

/-- Closed Bellman state strip `{(z, y) ∈ ℝ × ℝ | -1 ≤ y ∧ y ≤ z ∧ z ≤ y + 1}` for normalized
`(average, essInf)` pairs of `BLO` functions. -/
def bloBellmanDomain : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | -1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ p.2 + 1}

/-- Definitional unfolding of `bloBellmanDomain`. -/
theorem bloBellmanDomain_def :
    bloBellmanDomain = {p : ℝ × ℝ | -1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ p.2 + 1} := rfl

@[simp, grind =]
theorem mem_bloBellmanDomain_iff {p : ℝ × ℝ} :
    p ∈ bloBellmanDomain ↔ -1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ p.2 + 1 := Iff.rfl

/-- Bellman candidate function `U_a(z, y)` equal to `1` when `a ≤ y` and
`min 1 ((z - y) / bloBellmanRate (a - y))` when `y < a`. -/
noncomputable def bloBellmanCandidate (a z y : ℝ) : ℝ :=
  if a ≤ y then 1 else min 1 ((z - y) / bloBellmanRate (a - y))

/-- Definitional unfolding of `bloBellmanCandidate`. -/
theorem bloBellmanCandidate_def (a z y : ℝ) :
    bloBellmanCandidate a z y =
      if a ≤ y then 1 else min 1 ((z - y) / bloBellmanRate (a - y)) := rfl

/-- When `a ≤ y`, `bloBellmanCandidate a z y = 1`. -/
theorem bloBellmanCandidate_of_le {a z y : ℝ} (hay : a ≤ y) :
    bloBellmanCandidate a z y = 1 := by
  simp [bloBellmanCandidate_def, hay]

/-- When `y < a`, `bloBellmanCandidate a z y = min 1 ((z - y) / bloBellmanRate (a - y))`. -/
theorem bloBellmanCandidate_of_lt {a z y : ℝ} (hya : y < a) :
    bloBellmanCandidate a z y = min 1 ((z - y) / bloBellmanRate (a - y)) := by
  simp [bloBellmanCandidate_def, not_le.mpr hya]

/-- Nonnegativity of `bloBellmanCandidate a z y` whenever `y ≤ z`. -/
theorem bloBellmanCandidate_nonneg {a z y : ℝ} (hyz : y ≤ z) :
    0 ≤ bloBellmanCandidate a z y := by
  rw [bloBellmanCandidate_def]
  split_ifs with hay
  · exact zero_le_one
  · refine le_min zero_le_one (div_nonneg (sub_nonneg.mpr hyz) ?_)
    exact (bloBellmanRate_pos (sub_pos.mpr (not_le.mp hay))).le

/-- Upper bound `bloBellmanCandidate a z y ≤ 1` for all `a, z, y : ℝ`. -/
theorem bloBellmanCandidate_le_one (a z y : ℝ) : bloBellmanCandidate a z y ≤ 1 := by
  rw [bloBellmanCandidate_def]
  split_ifs with hay
  · exact le_rfl
  · exact min_le_left 1 _

end BellmanCandidate

/-! ### 2. Bellman Structural Inequalities -/

section BellmanStructural

/-- Diagonal obstacle inequality `(Ioi a).indicator 1 z ≤ bloBellmanCandidate a z z`. -/
theorem indicator_Ioi_le_bloBellmanCandidate_diag (a z : ℝ) :
    (Ioi a).indicator 1 z ≤ bloBellmanCandidate a z z := by
  by_cases hza : z ∈ Ioi a
  · rw [indicator_of_mem hza, Pi.one_apply, bloBellmanCandidate_of_le (mem_Ioi.mp hza).le]
  · rw [indicator_of_notMem hza]
    exact bloBellmanCandidate_nonneg le_rfl

/-- Concavity of `z ↦ bloBellmanCandidate a z y` on `[y, y + 1]` for every `a, y : ℝ`. -/
theorem concaveOn_bloBellmanCandidate_fst (a y : ℝ) :
    ConcaveOn ℝ (Icc y (y + 1)) (fun z ↦ bloBellmanCandidate a z y) := by
  have hconv : Convex ℝ (Icc y (y + 1)) := convex_Icc y (y + 1)
  by_cases hay : a ≤ y
  · have heq : (fun z ↦ bloBellmanCandidate a z y) = fun _ ↦ (1 : ℝ) := by
      ext z; exact bloBellmanCandidate_of_le hay
    rw [heq]
    exact concaveOn_const 1 hconv
  · have hya : y < a := not_le.mp hay
    have hq_pos : 0 < bloBellmanRate (a - y) := bloBellmanRate_pos (sub_pos.mpr hya)
    have haff : ConcaveOn ℝ (Icc y (y + 1))
        (fun z ↦ (bloBellmanRate (a - y))⁻¹ • z + -(y / bloBellmanRate (a - y))) :=
      ((concaveOn_id hconv).smul (inv_nonneg.mpr hq_pos.le)).add_const _
    have heq : (fun z ↦ bloBellmanCandidate a z y) =
        (fun _ ↦ (1 : ℝ)) ⊓
          (fun z ↦ (bloBellmanRate (a - y))⁻¹ • z + -(y / bloBellmanRate (a - y))) := by
      ext z
      rw [bloBellmanCandidate_of_lt hya, Pi.inf_apply, smul_eq_mul]
      congr 1
      ring
    rw [heq]
    exact (concaveOn_const 1 hconv).inf haff

private lemma sub_mul_exp_antitone_aux {a z y₁ y₂ : ℝ} (hy₁ : z - 1 ≤ y₁) (hy₁₂ : y₁ ≤ y₂)
    (hy₂ : y₂ ≤ z) :
    (z - y₂) * Real.exp (1 - a + y₂) ≤ (z - y₁) * Real.exp (1 - a + y₁) := by
  let t : ℝ := y₂ - y₁
  let u : ℝ := z - y₂
  have ht : 0 ≤ t := sub_nonneg.mpr hy₁₂
  have hu : 0 ≤ u := sub_nonneg.mpr hy₂
  have hut : u + t ≤ 1 := by dsimp [u, t]; linarith
  have hexp_ge : 0 ≤ Real.exp t - 1 := sub_nonneg.mpr (Real.one_le_exp ht)
  have h1mt_exp : (1 - t) * Real.exp t ≤ 1 := by
    calc (1 - t) * Real.exp t
        ≤ Real.exp (-t) * Real.exp t := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos t).le
          linarith [Real.add_one_le_exp (-t)]
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hu_exp : u * Real.exp t ≤ u + t := by
    have hmul : u * (Real.exp t - 1) ≤ (1 - t) * (Real.exp t - 1) :=
      mul_le_mul_of_nonneg_right (by linarith) hexp_ge
    nlinarith
  have hsplit : Real.exp (1 - a + y₂) = Real.exp t * Real.exp (1 - a + y₁) := by
    rw [← Real.exp_add]; congr 1; dsimp [t]; ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  dsimp [u, t] at hu_exp
  linarith

private lemma sub_div_bloBellmanRate_antitone_of_lt {a z y₁ y₂ : ℝ} (hza : z < a)
    (hy₁ : z - 1 ≤ y₁) (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ ≤ z) :
    (z - y₂) / bloBellmanRate (a - y₂) ≤ (z - y₁) / bloBellmanRate (a - y₁) := by
  have hexp_form : ∀ y : ℝ, y ≤ a - 1 →
      (z - y) / bloBellmanRate (a - y) = (z - y) * Real.exp (1 - a + y) := fun y hy ↦ by
    rw [bloBellmanRate_of_one_le (by linarith), div_eq_mul_inv, ← Real.exp_neg]
    congr 2; ring
  have hlin_step : ∀ u₁ u₂ : ℝ, a - 1 ≤ u₁ → u₁ ≤ u₂ → u₂ ≤ z →
      (z - u₂) / bloBellmanRate (a - u₂) ≤ (z - u₁) / bloBellmanRate (a - u₁) := by
    intro u₁ u₂ hu₁ hu₁₂ hu₂
    have ha₁ : 0 < a - u₁ := by linarith
    have ha₂ : 0 < a - u₂ := by linarith
    rw [bloBellmanRate_of_le_one (by linarith), bloBellmanRate_of_le_one (by linarith),
      div_le_div_iff₀ ha₂ ha₁]
    nlinarith
  rcases le_or_gt y₂ (a - 1) with hy₂_le | hy₂_gt
  · rw [hexp_form y₂ hy₂_le, hexp_form y₁ (hy₁₂.trans hy₂_le)]
    exact sub_mul_exp_antitone_aux hy₁ hy₁₂ hy₂
  · rcases le_or_gt (a - 1) y₁ with hy₁_ge | hy₁_lt
    · exact hlin_step y₁ y₂ hy₁_ge hy₁₂ hy₂
    · have hmid1 : (z - (a - 1)) / bloBellmanRate (a - (a - 1)) ≤
          (z - y₁) / bloBellmanRate (a - y₁) := by
        rw [hexp_form (a - 1) le_rfl, hexp_form y₁ hy₁_lt.le]
        exact sub_mul_exp_antitone_aux hy₁ hy₁_lt.le (by linarith)
      exact (hlin_step (a - 1) y₂ le_rfl hy₂_gt.le hy₂).trans hmid1

/-- Antitonicity of `y ↦ bloBellmanCandidate a z y` on `[z - 1, z]` for every `a, z : ℝ`. -/
theorem bloBellmanCandidate_antitone_snd (a z : ℝ) {y₁ y₂ : ℝ} (hy₁ : z - 1 ≤ y₁)
    (hy₁₂ : y₁ ≤ y₂) (hy₂ : y₂ ≤ z) :
    bloBellmanCandidate a z y₂ ≤ bloBellmanCandidate a z y₁ := by
  rcases le_or_gt a y₁ with hay₁ | hy₁a
  · rw [bloBellmanCandidate_of_le hay₁]
    exact bloBellmanCandidate_le_one a z y₂
  · rcases le_or_gt a z with haz | hza
    · have ha_le_one : a - y₁ ≤ 1 := by linarith
      have ha_pos : 0 < a - y₁ := sub_pos.mpr hy₁a
      have hone_le : 1 ≤ (z - y₁) / bloBellmanRate (a - y₁) := by
        rw [bloBellmanRate_of_le_one ha_le_one, one_le_div ha_pos]
        linarith
      rw [bloBellmanCandidate_of_lt hy₁a, min_eq_left hone_le]
      exact bloBellmanCandidate_le_one a z y₂
    · have hy₂a : y₂ < a := hy₂.trans_lt hza
      rw [bloBellmanCandidate_of_lt hy₂a, bloBellmanCandidate_of_lt hy₁a]
      exact min_le_min_left 1 (sub_div_bloBellmanRate_antitone_of_lt hza hy₁ hy₁₂ hy₂)

/-- Bellman dynamic-programming step combining concavity in the mean variable and antitonicity in
the essential-infimum variable across a two-branch convex split. -/
theorem bloBellmanCandidate_dynamic_le (a : ℝ) {α₁ α₂ z z₁ z₂ y y₁ y₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hα : α₁ + α₂ = 1) (hz : α₁ * z₁ + α₂ * z₂ = z)
    (hy₁ : y ≤ y₁) (hy₂ : y ≤ y₂) (hyz₁ : y₁ ≤ z₁) (hyz₂ : y₂ ≤ z₂)
    (hz₁_hi : z₁ ≤ y + 1) (hz₂_hi : z₂ ≤ y + 1) :
    α₁ * bloBellmanCandidate a z₁ y₁ + α₂ * bloBellmanCandidate a z₂ y₂ ≤
      bloBellmanCandidate a z y := by
  have hmono₁ : bloBellmanCandidate a z₁ y₁ ≤ bloBellmanCandidate a z₁ y :=
    bloBellmanCandidate_antitone_snd a z₁ (by linarith) hy₁ hyz₁
  have hmono₂ : bloBellmanCandidate a z₂ y₂ ≤ bloBellmanCandidate a z₂ y :=
    bloBellmanCandidate_antitone_snd a z₂ (by linarith) hy₂ hyz₂
  have hconc := (concaveOn_bloBellmanCandidate_fst a y).2
    (x := z₁) ⟨hy₁.trans hyz₁, hz₁_hi⟩ (y := z₂) ⟨hy₂.trans hyz₂, hz₂_hi⟩ hα₁ hα₂ hα
  simp only [smul_eq_mul] at hconc
  rw [hz] at hconc
  calc α₁ * bloBellmanCandidate a z₁ y₁ + α₂ * bloBellmanCandidate a z₂ y₂
      ≤ α₁ * bloBellmanCandidate a z₁ y + α₂ * bloBellmanCandidate a z₂ y :=
        add_le_add (mul_le_mul_of_nonneg_left hmono₁ hα₁) (mul_le_mul_of_nonneg_left hmono₂ hα₂)
    _ ≤ bloBellmanCandidate a z y := hconc

end BellmanStructural

/-! ### 3. Balanced Splitting Lemma for BLO Functions -/

section BalancedSplitting

private lemma volumeReal_Ico_of_lt {u v : ℝ} (huv : u < v) :
    volume.real (Ico u v) = v - u := by
  rw [Real.volume_real_Ico, max_eq_left (sub_nonneg.mpr huv.le)]

private lemma setIntegral_Ico_eq_intervalIntegral {u v : ℝ} (huv : u ≤ v) (h : ℝ → ℝ) :
    ∫ x in Ico u v, h x = ∫ x in u..v, h x := by
  rw [integral_Ico_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le huv]

/-- Weighted mean-excess identity across any interior split `c = u + t * (v - u)` (`0 < t < 1`) of
a half-open interval `Ico u v`. -/
theorem blo_weighted_split_identity {u v t : ℝ} (huv : u < v) (ht₀ : 0 < t) (ht₁ : t < 1)
    {h : ℝ → ℝ} (hh : IntegrableOn h (Ico u v) volume) (y₀ : ℝ) :
    let c := u + t * (v - u)
    t * ((⨍ x in Ico u c, h x) - y₀) + (1 - t) * ((⨍ x in Ico c v, h x) - y₀) =
      (⨍ x in Ico u v, h x) - y₀ := by
  intro c
  have hlen : 0 < v - u := sub_pos.mpr huv
  have huc : u < c := by dsimp [c]; nlinarith
  have hcv : c < v := by dsimp [c]; nlinarith
  have hsub₁ : Ico u c ⊆ Ico u v := Ico_subset_Ico_right hcv.le
  have hsub₂ : Ico c v ⊆ Ico u v := Ico_subset_Ico_left huc.le
  have hdisj : Disjoint (Ico u c) (Ico c v) :=
    disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂.1
  have hunion : Ico u c ∪ Ico c v = Ico u v := Ico_union_Ico_eq_Ico huc.le hcv.le
  have hint_sum : (∫ x in Ico u c, h x) + ∫ x in Ico c v, h x = ∫ x in Ico u v, h x := by
    rw [← setIntegral_union hdisj measurableSet_Ico (hh.mono_set hsub₁) (hh.mono_set hsub₂),
      hunion]
  have hvol_uc : volume.real (Ico u c) = t * (v - u) := by
    rw [volumeReal_Ico_of_lt huc]; dsimp [c]; ring
  have hvol_cv : volume.real (Ico c v) = (1 - t) * (v - u) := by
    rw [volumeReal_Ico_of_lt hcv]; dsimp [c]; ring
  have havg_sum : t * (⨍ x in Ico u c, h x) + (1 - t) * (⨍ x in Ico c v, h x) =
      ⨍ x in Ico u v, h x := by
    rw [setAverage_eq, setAverage_eq, setAverage_eq, hvol_uc, hvol_cv, volumeReal_Ico_of_lt huv,
      smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have ht_ne : t ≠ 0 := ht₀.ne'
    have h1t_ne : 1 - t ≠ 0 := (sub_pos.mpr ht₁).ne'
    have hlen_ne : v - u ≠ 0 := hlen.ne'
    calc t * ((t * (v - u))⁻¹ * ∫ x in Ico u c, h x) +
            (1 - t) * (((1 - t) * (v - u))⁻¹ * ∫ x in Ico c v, h x)
        = (v - u)⁻¹ * ((∫ x in Ico u c, h x) + ∫ x in Ico c v, h x) := by
          field_simp [ht_ne, h1t_ne, hlen_ne]
      _ = (v - u)⁻¹ * ∫ x in Ico u v, h x := by rw [hint_sum]
  calc t * ((⨍ x in Ico u c, h x) - y₀) + (1 - t) * ((⨍ x in Ico c v, h x) - y₀)
      = (t * (⨍ x in Ico u c, h x) + (1 - t) * (⨍ x in Ico c v, h x)) - y₀ := by ring
    _ = (⨍ x in Ico u v, h x) - y₀ := by rw [havg_sum]

/-- Balanced splitting lemma on half-open intervals `Ico u v`: if `0 < η < 1 / 2` and the local
mean excess `(⨍_{Ico u v} h) - essInf_{Ico u v} h` is strictly below `1 - η`, there exists a split
point `c ∈ (u, v)` with relative child lengths in `[η, 1 - η]` such that both child averages are
strictly below `essInf_{Ico u v} h + 1`. -/
theorem exists_blo_balanced_split_Ico {u v η : ℝ} (huv : u < v) (hη₀ : 0 < η)
    (hη₁ : η < 1 / 2) {h : ℝ → ℝ} (hh : IntegrableOn h (Ico u v) volume)
    (hbdd : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (Ico u v), m ≤ h x)
    (hosc : (⨍ x in Ico u v, h x) - essInf h (volume.restrict (Ico u v)) < 1 - η) :
    ∃ c : ℝ, u < c ∧ c < v ∧ η ≤ (c - u) / (v - u) ∧ (c - u) / (v - u) ≤ 1 - η ∧
      (⨍ x in Ico u c, h x) < essInf h (volume.restrict (Ico u v)) + 1 ∧
      (⨍ x in Ico c v, h x) < essInf h (volume.restrict (Ico u v)) + 1 := by
  let y₀ : ℝ := essInf h (volume.restrict (Ico u v))
  let c : ℝ → ℝ := fun t ↦ u + t * (v - u)
  let xMinus : ℝ → ℝ := fun t ↦ (⨍ x in Ico u (c t), h x) - y₀
  let xPlus : ℝ → ℝ := fun t ↦ (⨍ x in Ico (c t) v, h x) - y₀
  have hlen : 0 < v - u := sub_pos.mpr huv
  have hη_le : η ≤ 1 - η := by linarith
  have ht_bounds : ∀ t ∈ Icc η (1 - η), 0 < t ∧ t < 1 ∧ u < c t ∧ c t < v := by
    intro t ht
    have ht0 : 0 < t := hη₀.trans_le ht.1
    have ht1 : t < 1 := ht.2.trans_lt (by linarith)
    exact ⟨ht0, ht1, by dsimp [c]; nlinarith, by dsimp [c]; nlinarith⟩
  have hx_nonneg : ∀ t ∈ Icc η (1 - η), 0 ≤ xMinus t ∧ 0 ≤ xPlus t := by
    intro t ht
    obtain ⟨_, _, huc, hcv⟩ := ht_bounds t ht
    have hI₁ : IsBoundedInterval (Ico u (c t)) := isBoundedInterval_Ico huc
    have hI₂ : IsBoundedInterval (Ico (c t) v) := isBoundedInterval_Ico hcv
    have hsub₁ : Ico u (c t) ⊆ Ico u v := Ico_subset_Ico_right hcv.le
    have hsub₂ : Ico (c t) v ⊆ Ico u v := Ico_subset_Ico_left huc.le
    have hm₁ : y₀ ≤ ⨍ x in Ico u (c t), h x :=
      (essInf_mono_subset hsub₁ hI₁.volume_pos.ne' hbdd).trans
        (essInf_le_setAverage hI₁.volume_pos.ne' hI₁.volume_lt_top.ne (hh.mono_set hsub₁)
          ⟨hbdd.choose, ae_restrict_of_ae_restrict_of_subset hsub₁ hbdd.choose_spec⟩)
    have hm₂ : y₀ ≤ ⨍ x in Ico (c t) v, h x :=
      (essInf_mono_subset hsub₂ hI₂.volume_pos.ne' hbdd).trans
        (essInf_le_setAverage hI₂.volume_pos.ne' hI₂.volume_lt_top.ne (hh.mono_set hsub₂)
          ⟨hbdd.choose, ae_restrict_of_ae_restrict_of_subset hsub₂ hbdd.choose_spec⟩)
    exact ⟨sub_nonneg.mpr hm₁, sub_nonneg.mpr hm₂⟩
  have hweight : ∀ t ∈ Icc η (1 - η),
      t * xMinus t + (1 - t) * xPlus t = (⨍ x in Ico u v, h x) - y₀ := fun t ht ↦ by
    obtain ⟨ht0, ht1, _, _⟩ := ht_bounds t ht
    exact blo_weighted_split_identity huv ht0 ht1 hh y₀
  have hleft_mem : η ∈ Icc η (1 - η) := ⟨le_rfl, hη_le⟩
  have hright_mem : 1 - η ∈ Icc η (1 - η) := ⟨hη_le, le_rfl⟩
  have hxPlus_η : xPlus η < 1 := by
    have hw := hweight η hleft_mem
    have hnn := (hx_nonneg η hleft_mem).1
    nlinarith
  have hxMinus_1η : xMinus (1 - η) < 1 := by
    have hw := hweight (1 - η) hright_mem
    have hnn := (hx_nonneg (1 - η) hright_mem).2
    nlinarith
  have hmk : ∀ t ∈ Icc η (1 - η), xMinus t < 1 → xPlus t < 1 →
      ∃ c₀ : ℝ, u < c₀ ∧ c₀ < v ∧ η ≤ (c₀ - u) / (v - u) ∧ (c₀ - u) / (v - u) ≤ 1 - η ∧
        (⨍ x in Ico u c₀, h x) < y₀ + 1 ∧ (⨍ x in Ico c₀ v, h x) < y₀ + 1 := by
    intro t ht hm hp
    obtain ⟨_, _, huc, hcv⟩ := ht_bounds t ht
    have hrel : (c t - u) / (v - u) = t := by dsimp [c]; field_simp [hlen.ne']; ring
    exact ⟨c t, huc, hcv, by rw [hrel]; exact ht.1, by rw [hrel]; exact ht.2,
      by dsimp [xMinus] at hm; linarith, by dsimp [xPlus] at hp; linarith⟩
  by_cases hm_η : xMinus η < 1
  · exact hmk η hleft_mem hm_η hxPlus_η
  · by_cases hp_1η : xPlus (1 - η) < 1
    · exact hmk (1 - η) hright_mem hxMinus_1η hp_1η
    · push Not at hm_η hp_1η
      have hh_uIcc : IntegrableOn h (uIcc u v) volume := by
        rw [uIcc_of_le huv.le]
        exact (integrableOn_congr_set_ae Ico_ae_eq_Icc).mp hh
      have hc_cont : Continuous c := continuous_const.add (continuous_id.mul continuous_const)
      have hc_maps : MapsTo c (Icc η (1 - η)) (uIcc u v) := fun t ht ↦ by
        rw [uIcc_of_le huv.le]
        exact ⟨(ht_bounds t ht).2.2.1.le, (ht_bounds t ht).2.2.2.le⟩
      have hy₀_cont : ContinuousOn (fun _ : ℝ ↦ y₀) (Icc η (1 - η)) := continuousOn_const
      have hxMinus_cont : ContinuousOn xMinus (Icc η (1 - η)) := by
        have hprim : ContinuousOn (fun t ↦ ∫ x in u..(c t), h x) (Icc η (1 - η)) :=
          (continuousOn_primitive_interval hh_uIcc).comp hc_cont.continuousOn hc_maps
        have hden : ContinuousOn (fun t ↦ (t * (v - u))⁻¹) (Icc η (1 - η)) :=
          (continuousOn_id.mul continuousOn_const).inv₀ fun t ht ↦
            mul_ne_zero (ht_bounds t ht).1.ne' hlen.ne'
        refine ((hden.mul hprim).sub hy₀_cont).congr fun t ht ↦ ?_
        obtain ⟨_, _, huc, _⟩ := ht_bounds t ht
        have hvol : volume.real (Ico u (c t)) = t * (v - u) := by
          rw [volumeReal_Ico_of_lt huc]; dsimp [c]; ring
        dsimp [xMinus]
        rw [setAverage_eq, hvol, smul_eq_mul, setIntegral_Ico_eq_intervalIntegral huc.le]
      have hxPlus_cont : ContinuousOn xPlus (Icc η (1 - η)) := by
        have hprim : ContinuousOn (fun t ↦ ∫ x in (c t)..v, h x) (Icc η (1 - η)) :=
          (continuousOn_primitive_interval_left hh_uIcc).comp hc_cont.continuousOn hc_maps
        have hden : ContinuousOn (fun t ↦ ((1 - t) * (v - u))⁻¹) (Icc η (1 - η)) :=
          ((continuousOn_const.sub continuousOn_id).mul continuousOn_const).inv₀ fun t ht ↦
            mul_ne_zero (sub_pos.mpr (ht_bounds t ht).2.1).ne' hlen.ne'
        refine ((hden.mul hprim).sub hy₀_cont).congr fun t ht ↦ ?_
        obtain ⟨_, _, _, hcv⟩ := ht_bounds t ht
        have hvol : volume.real (Ico (c t) v) = (1 - t) * (v - u) := by
          rw [volumeReal_Ico_of_lt hcv]; dsimp [c]; ring
        dsimp [xPlus]
        rw [setAverage_eq, hvol, smul_eq_mul, setIntegral_Ico_eq_intervalIntegral hcv.le]
      have hdiff_cont : ContinuousOn (fun t ↦ xMinus t - xPlus t) (Icc η (1 - η)) :=
        hxMinus_cont.sub hxPlus_cont
      have hzero_mem : (0 : ℝ) ∈ Icc (xMinus (1 - η) - xPlus (1 - η)) (xMinus η - xPlus η) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨tStar, htStar, heq0⟩ := intermediate_value_Icc' hη_le hdiff_cont hzero_mem
      have heq_x : xMinus tStar = xPlus tStar := sub_eq_zero.mp heq0
      have hwStar := hweight tStar htStar
      rw [heq_x] at hwStar
      have hxStar : xPlus tStar = (⨍ x in Ico u v, h x) - y₀ := by
        linarith [show tStar * xPlus tStar + (1 - tStar) * xPlus tStar = xPlus tStar by ring]
      have hxStar_lt : xPlus tStar < 1 := by rw [hxStar]; linarith
      exact hmk tStar htStar (heq_x ▸ hxStar_lt) hxStar_lt

/-- Balanced splitting lemma on an arbitrary nondegenerate bounded interval `J`: if `h ∈ BLO(J)`,
`0 < η < 1 / 2`, and `(⨍_J h) - essInf_J h < 1 - η`, then `J` partitions into two disjoint
bounded subintervals `J₁` and `J₂` with relative lengths in `[η, 1 - η]` and averages strictly
below `essInf_J h + 1`. -/
theorem exists_blo_balanced_split {J : Set ℝ} (hJ : IsBoundedInterval J) {η : ℝ} (hη₀ : 0 < η)
    (hη₁ : η < 1 / 2) {h : ℝ → ℝ} (hh : MemBLOOn h J)
    (hosc : (⨍ x in J, h x) - essInf h (volume.restrict J) < 1 - η) :
    ∃ J₁ J₂ : Set ℝ, IsBoundedInterval J₁ ∧ IsBoundedInterval J₂ ∧
      Disjoint J₁ J₂ ∧ J₁ ∪ J₂ = J ∧
      η ≤ volume.real J₁ / volume.real J ∧ volume.real J₁ / volume.real J ≤ 1 - η ∧
      η ≤ volume.real J₂ / volume.real J ∧ volume.real J₂ / volume.real J ≤ 1 - η ∧
      (⨍ x in J₁, h x) < essInf h (volume.restrict J) + 1 ∧
      (⨍ x in J₂, h x) < essInf h (volume.restrict J) + 1 := by
  let u : ℝ := sInf J
  let v : ℝ := sSup J
  have huv : u < v := hJ.sInf_lt_sSup
  have hae_J : J =ᵐ[volume] Ico u v := hJ.ae_eq_Ioo_sInf_sSup.trans Ioo_ae_eq_Ico
  have hrest_J : volume.restrict J = volume.restrict (Ico u v) := Measure.restrict_congr_set hae_J
  have havg_J : (⨍ x in J, h x) = ⨍ x in Ico u v, h x := by
    rw [setAverage_eq, setAverage_eq, measureReal_congr hae_J, hrest_J]
  have hh_Ico : IntegrableOn h (Ico u v) volume := by
    rw [IntegrableOn, ← hrest_J]; exact hh.integrableOn
  have hbdd_Ico : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict (Ico u v), m ≤ h x := by
    rw [← hrest_J]; exact hh.bddBelow_ae_restrict Subset.rfl hJ
  have hosc_Ico : (⨍ x in Ico u v, h x) - essInf h (volume.restrict (Ico u v)) < 1 - η := by
    rwa [← havg_J, ← hrest_J]
  obtain ⟨c, huc, hcv, hrel_lo, hrel_hi, havg₁, havg₂⟩ :=
    exists_blo_balanced_split_Ico huv hη₀ hη₁ hh_Ico hbdd_Ico hosc_Ico
  let J₁ : Set ℝ := J ∩ Iio c
  let J₂ : Set ℝ := J ∩ Ici c
  have hJ₁ : IsBoundedInterval J₁ := isBoundedInterval_iff.mpr
    ⟨u, c, huc, fun x hx ↦ ⟨hJ.Ioo_sInf_sSup_subset ⟨hx.1, hx.2.trans hcv⟩, hx.2⟩,
      fun x hx ↦ ⟨(hJ.subset_Icc_sInf_sSup hx.1).1, hx.2.le⟩⟩
  have hJ₂ : IsBoundedInterval J₂ := isBoundedInterval_iff.mpr
    ⟨c, v, hcv, fun x hx ↦ ⟨hJ.Ioo_sInf_sSup_subset ⟨huc.trans hx.1, hx.2⟩, hx.1.le⟩,
      fun x hx ↦ ⟨hx.2, (hJ.subset_Icc_sInf_sSup hx.1).2⟩⟩
  have hdisj : Disjoint J₁ J₂ := disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂.2
  have hunion : J₁ ∪ J₂ = J := by
    ext x
    simp only [J₁, J₂, mem_union, mem_inter_iff, mem_Iio, mem_Ici]
    exact ⟨fun hx ↦ hx.elim And.left And.left,
      fun hx ↦ (lt_or_ge x c).imp (fun hlt ↦ ⟨hx, hlt⟩) (fun hge ↦ ⟨hx, hge⟩)⟩
  have hae₁ : J₁ =ᵐ[volume] Ico u c := by
    obtain ⟨h1, h2⟩ := sInf_eq_and_sSup_eq_Ioo_Icc (s := J₁) huc
      (fun x hx ↦ ⟨hJ.Ioo_sInf_sSup_subset ⟨hx.1, hx.2.trans hcv⟩, hx.2⟩)
      (fun x hx ↦ ⟨(hJ.subset_Icc_sInf_sSup hx.1).1, hx.2.le⟩)
    exact hJ₁.ae_eq_Ioo_sInf_sSup.trans (by rw [h1, h2]; exact Ioo_ae_eq_Ico)
  have hae₂ : J₂ =ᵐ[volume] Ico c v := by
    obtain ⟨h1, h2⟩ := sInf_eq_and_sSup_eq_Ioo_Icc (s := J₂) hcv
      (fun x hx ↦ ⟨hJ.Ioo_sInf_sSup_subset ⟨huc.trans hx.1, hx.2⟩, hx.1.le⟩)
      (fun x hx ↦ ⟨hx.2, (hJ.subset_Icc_sInf_sSup hx.1).2⟩)
    exact hJ₂.ae_eq_Ioo_sInf_sSup.trans (by rw [h1, h2]; exact Ioo_ae_eq_Ico)
  refine ⟨J₁, J₂, hJ₁, hJ₂, hdisj, hunion, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [measureReal_congr hae₁, hJ.volumeReal_eq, volumeReal_Ico_of_lt huc]
  · rwa [measureReal_congr hae₁, hJ.volumeReal_eq, volumeReal_Ico_of_lt huc]
  · rw [measureReal_congr hae₂, hJ.volumeReal_eq, volumeReal_Ico_of_lt hcv]
    have hsum : (v - c) / (v - u) = 1 - (c - u) / (v - u) := by
      field_simp [(sub_pos.mpr huv).ne']; ring
    linarith
  · rw [measureReal_congr hae₂, hJ.volumeReal_eq, volumeReal_Ico_of_lt hcv]
    have hsum : (v - c) / (v - u) = 1 - (c - u) / (v - u) := by
      field_simp [(sub_pos.mpr huv).ne']; ring
    linarith
  · rwa [setAverage_eq, measureReal_congr hae₁, Measure.restrict_congr_set hae₁, ← setAverage_eq,
      hrest_J]
  · rwa [setAverage_eq, measureReal_congr hae₂, Measure.restrict_congr_set hae₂, ← setAverage_eq,
      hrest_J]
where
  sInf_eq_and_sSup_eq_Ioo_Icc {s : Set ℝ} {a b : ℝ} (hab : a < b)
      (hlo : Ioo a b ⊆ s) (hhi : s ⊆ Icc a b) : sInf s = a ∧ sSup s = b := by
    have hne : s.Nonempty := ⟨(a + b) / 2, hlo ⟨by linarith, by linarith⟩⟩
    have hbdd_lo : BddBelow s := ⟨a, fun x hx ↦ (hhi hx).1⟩
    have hbdd_hi : BddAbove s := ⟨b, fun x hx ↦ (hhi hx).2⟩
    refine ⟨le_antisymm ?_ (le_csInf hne fun x hx ↦ (hhi hx).1),
      le_antisymm (csSup_le hne fun x hx ↦ (hhi hx).2) ?_⟩
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      exact (csInf_le hbdd_lo (hlo ⟨lt_min (by linarith) (by linarith),
        (min_le_left _ _).trans_lt (by linarith)⟩)).trans (min_le_right ((a + b) / 2) (a + ε))
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hle := le_csSup hbdd_hi (hlo ⟨lt_of_lt_of_le (by linarith)
        (le_max_left ((a + b) / 2) (b - ε / 2)), max_lt (by linarith) (by linarith)⟩)
      linarith [le_max_right ((a + b) / 2) (b - ε / 2)]

end BalancedSplitting

/-! ### 4. Generation Iteration, 1D Differentiation, and Bellman Induction -/

section BellmanInduction

private noncomputable def bloBellmanTest (ε a t : ℝ) : ℝ :=
  max 0 (min 1 ((t - a) / ε))

private lemma continuous_bloBellmanTest (ε a : ℝ) : Continuous (bloBellmanTest ε a) :=
  continuous_const.max (continuous_const.min ((continuous_id.sub continuous_const).div_const ε))

private lemma bloBellmanTest_nonneg (ε a t : ℝ) : 0 ≤ bloBellmanTest ε a t :=
  le_max_left 0 _

private lemma bloBellmanTest_le_one (ε a t : ℝ) : bloBellmanTest ε a t ≤ 1 :=
  max_le zero_le_one (min_le_left 1 _)

private lemma bloBellmanTest_le_bloBellmanCandidate_diag {ε : ℝ} (hε : 0 < ε) (a t : ℝ) :
    bloBellmanTest ε a t ≤ bloBellmanCandidate a t t := by
  rcases le_or_gt t a with hta | hat
  · have hnp : (t - a) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hta) hε.le
    have hzero : bloBellmanTest ε a t = 0 :=
      max_eq_left ((min_le_right 1 _).trans hnp)
    rw [hzero]
    exact bloBellmanCandidate_nonneg le_rfl
  · rw [bloBellmanCandidate_of_le hat.le]
    exact bloBellmanTest_le_one ε a t

private lemma indicator_Ici_le_bloBellmanTest {ε : ℝ} (hε : 0 < ε) (a t : ℝ) :
    (Ici (a + ε)).indicator (1 : ℝ → ℝ) t ≤ bloBellmanTest ε a t := by
  by_cases ht : t ∈ Ici (a + ε)
  · rw [indicator_of_mem ht, Pi.one_apply]
    have hone : 1 ≤ (t - a) / ε := (one_le_div hε).mpr (by linarith [mem_Ici.mp ht])
    simp [bloBellmanTest, min_eq_left hone]
  · rw [indicator_of_notMem ht]
    exact bloBellmanTest_nonneg ε a t

private noncomputable def bloSplitPoint (u₀ v₀ η : ℝ) (h : ℝ → ℝ)
    (hh : MemBLOOn h (Ico u₀ v₀)) (hη₀ : 0 < η) (hη₁ : η < 1 / 2)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η) (u v : ℝ) : ℝ :=
  if huv : u₀ ≤ u ∧ u < v ∧ v ≤ v₀ then
    have hsub : Ico u v ⊆ Ico u₀ v₀ := Ico_subset_Ico huv.1 huv.2.2
    have hJ : IsBoundedInterval (Ico u v) := isBoundedInterval_Ico huv.2.1
    (exists_blo_balanced_split_Ico huv.2.1 hη₀ hη₁ (hh.integrableOn_subset hsub)
      (hh.bddBelow_ae_restrict hsub hJ)
      ((hh.setAverage_sub_essInf_le hsub hJ).trans_lt hsem)).choose
  else (u + v) / 2

private lemma bloSplitPoint_spec {u₀ v₀ η : ℝ} {h : ℝ → ℝ}
    (hh : MemBLOOn h (Ico u₀ v₀)) (hη₀ : 0 < η) (hη₁ : η < 1 / 2)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η) {u v : ℝ}
    (hu : u₀ ≤ u) (huv : u < v) (hv : v ≤ v₀) :
    let c := bloSplitPoint u₀ v₀ η h hh hη₀ hη₁ hsem u v
    u < c ∧ c < v ∧ η ≤ (c - u) / (v - u) ∧ (c - u) / (v - u) ≤ 1 - η ∧
      (⨍ x in Ico u c, h x) < essInf h (volume.restrict (Ico u v)) + 1 ∧
      (⨍ x in Ico c v, h x) < essInf h (volume.restrict (Ico u v)) + 1 := by
  have hcond : u₀ ≤ u ∧ u < v ∧ v ≤ v₀ := ⟨hu, huv, hv⟩
  simp only [bloSplitPoint, hcond]
  exact (exists_blo_balanced_split_Ico huv hη₀ hη₁
    (hh.integrableOn_subset (Ico_subset_Ico hu hv))
    (hh.bddBelow_ae_restrict (Ico_subset_Ico hu hv) (isBoundedInterval_Ico huv))
    ((hh.setAverage_sub_essInf_le (Ico_subset_Ico hu hv)
      (isBoundedInterval_Ico huv)).trans_lt hsem)).choose_spec

private noncomputable def bloGenStep (u₀ v₀ η : ℝ) (h : ℝ → ℝ)
    (hh : MemBLOOn h (Ico u₀ v₀)) (hη₀ : 0 < η) (hη₁ : η < 1 / 2)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η) : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, u, v, x => (Ico u v).indicator (fun _ ↦ ⨍ s in Ico u v, h s) x
  | n + 1, u, v, x =>
      let c := bloSplitPoint u₀ v₀ η h hh hη₀ hη₁ hsem u v
      bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u c x +
        bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n c v x

private noncomputable def bloGenCell (u₀ v₀ η : ℝ) (h : ℝ → ℝ)
    (hh : MemBLOOn h (Ico u₀ v₀)) (hη₀ : 0 < η) (hη₁ : η < 1 / 2)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η) : ℕ → ℝ → ℝ → ℝ → ℝ × ℝ
  | 0, u, v, _ => (u, v)
  | n + 1, u, v, x =>
      let c := bloSplitPoint u₀ v₀ η h hh hη₀ hη₁ hsem u v
      if x < c then bloGenCell u₀ v₀ η h hh hη₀ hη₁ hsem n u c x
      else bloGenCell u₀ v₀ η h hh hη₀ hη₁ hsem n c v x

private lemma measurable_bloGenStep (u₀ v₀ η : ℝ) (h : ℝ → ℝ)
    (hh : MemBLOOn h (Ico u₀ v₀)) (hη₀ : 0 < η) (hη₁ : η < 1 / 2)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η) :
    ∀ (n : ℕ) (u v : ℝ), Measurable (bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u v)
  | 0, _, _ => measurable_const.indicator measurableSet_Ico
  | n + 1, u, v =>
      (measurable_bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u _).add
        (measurable_bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n _ v)

private lemma bloGenStep_eq_zero_of_notMem {u₀ v₀ η : ℝ} {h : ℝ → ℝ}
    (hh : MemBLOOn h (Ico u₀ v₀)) (hη₀ : 0 < η) (hη₁ : η < 1 / 2)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η) :
    ∀ (n : ℕ) {u v x : ℝ}, u₀ ≤ u → u < v → v ≤ v₀ → x ∉ Ico u v →
      bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u v x = 0
  | 0, _, _, _, _, _, _, hx => indicator_of_notMem hx _
  | n + 1, u, v, x, hu, huv, hv, hx => by
      obtain ⟨huc, hcv, _, _, _, _⟩ := bloSplitPoint_spec hh hη₀ hη₁ hsem hu huv hv
      have hx₁ : x ∉ Ico u (bloSplitPoint u₀ v₀ η h hh hη₀ hη₁ hsem u v) :=
        fun hmem ↦ hx (Ico_subset_Ico_right hcv.le hmem)
      have hx₂ : x ∉ Ico (bloSplitPoint u₀ v₀ η h hh hη₀ hη₁ hsem u v) v :=
        fun hmem ↦ hx (Ico_subset_Ico_left huc.le hmem)
      simp only [bloGenStep,
        bloGenStep_eq_zero_of_notMem hh hη₀ hη₁ hsem n hu huc (hcv.le.trans hv) hx₁,
        bloGenStep_eq_zero_of_notMem hh hη₀ hη₁ hsem n (hu.trans huc.le) hcv hv hx₂, add_zero]

private lemma bloGenCell_spec {u₀ v₀ η : ℝ} {h : ℝ → ℝ}
    (hh : MemBLOOn h (Ico u₀ v₀)) (hη₀ : 0 < η) (hη₁ : η < 1 / 2)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η) :
    ∀ (n : ℕ) {u v x : ℝ}, u₀ ≤ u → u < v → v ≤ v₀ → x ∈ Ico u v →
      let p := bloGenCell u₀ v₀ η h hh hη₀ hη₁ hsem n u v x
      u ≤ p.1 ∧ p.1 ≤ x ∧ x < p.2 ∧ p.2 ≤ v ∧
        p.2 - p.1 ≤ (1 - η) ^ n * (v - u) ∧
        bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u v x = ⨍ s in Ico p.1 p.2, h s
  | 0, _, _, _, _, _, _, hx => by
      simp [bloGenCell, bloGenStep, hx.1, hx.2]
  | n + 1, u, v, x, hu, huv, hv, hx => by
      let c := bloSplitPoint u₀ v₀ η h hh hη₀ hη₁ hsem u v
      obtain ⟨huc, hcv, hrel_lo, hrel_hi, _, _⟩ := bloSplitPoint_spec hh hη₀ hη₁ hsem hu huv hv
      have hlen_pos : 0 < v - u := sub_pos.mpr huv
      have h1η_nonneg : 0 ≤ 1 - η := by linarith
      dsimp only [bloGenCell, bloGenStep]
      split_ifs with hxc
      · have hx_uc : x ∈ Ico u c := ⟨hx.1, hxc⟩
        have hx_not_cv : x ∉ Ico c v := fun hm ↦ not_le_of_gt hxc hm.1
        obtain ⟨h1, h2, h3, h4, hlen_n, hval⟩ :=
          bloGenCell_spec hh hη₀ hη₁ hsem n hu huc (hcv.le.trans hv) hx_uc
        have hcu_le : c - u ≤ (1 - η) * (v - u) := (div_le_iff₀ hlen_pos).mp hrel_hi
        have hpow_le : (1 - η) ^ n * (c - u) ≤ (1 - η) ^ (n + 1) * (v - u) := by
          calc (1 - η) ^ n * (c - u)
              ≤ (1 - η) ^ n * ((1 - η) * (v - u)) :=
                mul_le_mul_of_nonneg_left hcu_le (pow_nonneg h1η_nonneg n)
            _ = (1 - η) ^ (n + 1) * (v - u) := by rw [pow_succ, mul_assoc]
        have hzero_right : bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n c v x = 0 :=
          bloGenStep_eq_zero_of_notMem hh hη₀ hη₁ hsem n (hu.trans huc.le) hcv hv hx_not_cv
        exact ⟨h1, h2, h3, h4.trans hcv.le, hlen_n.trans hpow_le, by
          change bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u c x +
            bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n c v x = _
          rw [hzero_right, add_zero, hval]⟩
      · have hx_cv : x ∈ Ico c v := ⟨not_lt.mp hxc, hx.2⟩
        have hx_not_uc : x ∉ Ico u c := fun hm ↦ hxc hm.2
        obtain ⟨h1, h2, h3, h4, hlen_n, hval⟩ :=
          bloGenCell_spec hh hη₀ hη₁ hsem n (hu.trans huc.le) hcv hv hx_cv
        have hvc_le : v - c ≤ (1 - η) * (v - u) := by
          have hlo : η * (v - u) ≤ c - u := (le_div_iff₀ hlen_pos).mp hrel_lo
          linarith
        have hpow_le : (1 - η) ^ n * (v - c) ≤ (1 - η) ^ (n + 1) * (v - u) := by
          calc (1 - η) ^ n * (v - c)
              ≤ (1 - η) ^ n * ((1 - η) * (v - u)) :=
                mul_le_mul_of_nonneg_left hvc_le (pow_nonneg h1η_nonneg n)
            _ = (1 - η) ^ (n + 1) * (v - u) := by rw [pow_succ, mul_assoc]
        have hzero_left : bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u c x = 0 :=
          bloGenStep_eq_zero_of_notMem hh hη₀ hη₁ hsem n hu huc (hcv.le.trans hv) hx_not_uc
        exact ⟨huc.le.trans h1, h2, h3, h4, hlen_n.trans hpow_le, by
          change bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u c x +
            bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n c v x = _
          rw [hzero_left, zero_add, hval]⟩

private lemma bloGenStep_integral_test_le {u₀ v₀ η ε : ℝ} {h : ℝ → ℝ}
    (hh : MemBLOOn h (Ico u₀ v₀)) (hη₀ : 0 < η) (hη₁ : η < 1 / 2)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η) (hε : 0 < ε) (a : ℝ) :
    ∀ (n : ℕ) {u v : ℝ}, u₀ ≤ u → u < v → v ≤ v₀ →
      (v - u)⁻¹ * ∫ x in Ico u v,
          bloBellmanTest ε a (bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u v x) ≤
        bloBellmanCandidate a (⨍ x in Ico u v, h x) (essInf h (volume.restrict (Ico u v)))
  | 0, u, v, hu, huv, hv => by
      let zJ : ℝ := ⨍ x in Ico u v, h x
      let yJ : ℝ := essInf h (volume.restrict (Ico u v))
      have hsub : Ico u v ⊆ Ico u₀ v₀ := Ico_subset_Ico hu hv
      have hJ : IsBoundedInterval (Ico u v) := isBoundedInterval_Ico huv
      have hyz : yJ ≤ zJ := essInf_le_setAverage hJ.volume_pos.ne' hJ.volume_lt_top.ne
        (hh.integrableOn_subset hsub) (hh.bddBelow_ae_restrict hsub hJ)
      have hosc : zJ - yJ ≤ 1 :=
        ((hh.setAverage_sub_essInf_le hsub hJ).trans hsem.le).trans (by linarith)
      have hcongr : ∫ x in Ico u v,
          bloBellmanTest ε a (bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem 0 u v x) =
            (v - u) * bloBellmanTest ε a zJ := by
        have hfn : EqOn (fun x ↦ bloBellmanTest ε a
            (bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem 0 u v x))
            (fun _ ↦ bloBellmanTest ε a zJ) (Ico u v) := fun x hx ↦ by
          simp [bloGenStep, indicator_of_mem hx, zJ]
        rw [setIntegral_congr_fun measurableSet_Ico hfn, setIntegral_const, smul_eq_mul,
          volumeReal_Ico_of_lt huv]
      rw [hcongr, inv_mul_cancel_left₀ (sub_pos.mpr huv).ne']
      exact (bloBellmanTest_le_bloBellmanCandidate_diag hε a zJ).trans
        (bloBellmanCandidate_antitone_snd a zJ (by linarith) hyz le_rfl)
  | n + 1, u, v, hu, huv, hv => by
      let c := bloSplitPoint u₀ v₀ η h hh hη₀ hη₁ hsem u v
      obtain ⟨huc, hcv, _, _, havg_lt₁, havg_lt₂⟩ :=
        bloSplitPoint_spec hh hη₀ hη₁ hsem hu huv hv
      have hlen : 0 < v - u := sub_pos.mpr huv
      have hlen₁ : 0 < c - u := sub_pos.mpr huc
      have hlen₂ : 0 < v - c := sub_pos.mpr hcv
      let F := fun m p q x ↦ bloBellmanTest ε a (bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem m p q x)
      have hF_int : ∀ m p q (s : Set ℝ), volume s < ∞ → IntegrableOn (F m p q) s volume := by
        intro m p q s hs
        have hmeas : Measurable (F m p q) :=
          (continuous_bloBellmanTest ε a).measurable.comp
            (measurable_bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem m p q)
        have hconst : IntegrableOn (fun _ ↦ (1 : ℝ)) s volume := integrableOn_const hs.ne
        refine Integrable.mono hconst
          hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (bloBellmanTest_nonneg ε a _), Real.norm_eq_abs,
          abs_one]
        exact bloBellmanTest_le_one ε a _
      have hdisj : Disjoint (Ico u c) (Ico c v) :=
        disjoint_left.mpr fun _ hx₁ hx₂ ↦ not_le_of_gt hx₁.2 hx₂.1
      have hunion : Ico u c ∪ Ico c v = Ico u v := Ico_union_Ico_eq_Ico huc.le hcv.le
      have hsplit_int : ∫ x in Ico u v, F (n + 1) u v x =
          (∫ x in Ico u c, F n u c x) + ∫ x in Ico c v, F n c v x := by
        rw [← hunion, setIntegral_union hdisj measurableSet_Ico
          (hF_int (n + 1) u v (Ico u c) (isBoundedInterval_Ico huc).volume_lt_top)
          (hF_int (n + 1) u v (Ico c v) (isBoundedInterval_Ico hcv).volume_lt_top)]
        congr 1
        · refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
          have hx_not : x ∉ Ico c v := fun hm ↦ not_le_of_gt hx.2 hm.1
          simp only [F, bloGenStep,
            bloGenStep_eq_zero_of_notMem hh hη₀ hη₁ hsem n (hu.trans huc.le) hcv hv hx_not,
            add_zero]
          rfl
        · refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
          have hx_not : x ∉ Ico u c := fun hm ↦ not_le_of_gt hm.2 hx.1
          simp only [F, bloGenStep,
            bloGenStep_eq_zero_of_notMem hh hη₀ hη₁ hsem n hu huc (hcv.le.trans hv) hx_not,
            zero_add]
          rfl
      let α₁ : ℝ := (c - u) / (v - u)
      let α₂ : ℝ := (v - c) / (v - u)
      have hα₁ : 0 < α₁ := div_pos hlen₁ hlen
      have hα₂ : 0 < α₂ := div_pos hlen₂ hlen
      have hα_sum : α₁ + α₂ = 1 := by dsimp [α₁, α₂]; field_simp [hlen.ne']; ring
      have hih₁ := bloGenStep_integral_test_le hh hη₀ hη₁ hsem hε a n hu huc (hcv.le.trans hv)
      have hih₂ := bloGenStep_integral_test_le hh hη₀ hη₁ hsem hε a n (hu.trans huc.le) hcv hv
      have hJ : IsBoundedInterval (Ico u v) := isBoundedInterval_Ico huv
      have hJ₁ : IsBoundedInterval (Ico u c) := isBoundedInterval_Ico huc
      have hJ₂ : IsBoundedInterval (Ico c v) := isBoundedInterval_Ico hcv
      have hsub : Ico u v ⊆ Ico u₀ v₀ := Ico_subset_Ico hu hv
      have hsub₁ : Ico u c ⊆ Ico u v := Ico_subset_Ico_right hcv.le
      have hsub₂ : Ico c v ⊆ Ico u v := Ico_subset_Ico_left huc.le
      have hy₁ : essInf h (volume.restrict (Ico u v)) ≤ essInf h (volume.restrict (Ico u c)) :=
        essInf_mono_subset hsub₁ hJ₁.volume_pos.ne' (hh.bddBelow_ae_restrict hsub hJ)
      have hy₂ : essInf h (volume.restrict (Ico u v)) ≤ essInf h (volume.restrict (Ico c v)) :=
        essInf_mono_subset hsub₂ hJ₂.volume_pos.ne' (hh.bddBelow_ae_restrict hsub hJ)
      have hyz₁ : essInf h (volume.restrict (Ico u c)) ≤ ⨍ x in Ico u c, h x :=
        essInf_le_setAverage hJ₁.volume_pos.ne' hJ₁.volume_lt_top.ne
          (hh.integrableOn_subset (hsub₁.trans hsub))
          (hh.bddBelow_ae_restrict (hsub₁.trans hsub) hJ₁)
      have hyz₂ : essInf h (volume.restrict (Ico c v)) ≤ ⨍ x in Ico c v, h x :=
        essInf_le_setAverage hJ₂.volume_pos.ne' hJ₂.volume_lt_top.ne
          (hh.integrableOn_subset (hsub₂.trans hsub))
          (hh.bddBelow_ae_restrict (hsub₂.trans hsub) hJ₂)
      have hz_comb : α₁ * (⨍ x in Ico u c, h x) + α₂ * (⨍ x in Ico c v, h x) =
          ⨍ x in Ico u v, h x := by
        have hc_eq : c = u + α₁ * (v - u) := by
          dsimp [α₁]; field_simp [hlen.ne']; ring
        have hα₂_eq : α₂ = 1 - α₁ := by linarith
        have hw := blo_weighted_split_identity huv hα₁ (by linarith)
          (hh.integrableOn_subset hsub) 0
        simp only [sub_zero, ← hc_eq, ← hα₂_eq] at hw
        exact hw
      have halg : (v - u)⁻¹ * ∫ x in Ico u v, F (n + 1) u v x =
          α₁ * ((c - u)⁻¹ * ∫ x in Ico u c, F n u c x) +
            α₂ * ((v - c)⁻¹ * ∫ x in Ico c v, F n c v x) := by
        rw [hsplit_int]
        dsimp [α₁, α₂]
        field_simp [hlen.ne', hlen₁.ne', hlen₂.ne']
      rw [halg]
      exact (add_le_add (mul_le_mul_of_nonneg_left hih₁ hα₁.le)
        (mul_le_mul_of_nonneg_left hih₂ hα₂.le)).trans
        (bloBellmanCandidate_dynamic_le a hα₁.le hα₂.le hα_sum hz_comb hy₁ hy₂ hyz₁ hyz₂
          havg_lt₁.le havg_lt₂.le)

private lemma ae_tendsto_bloGenStep {u₀ v₀ η : ℝ} (huv₀ : u₀ < v₀) {h : ℝ → ℝ}
    (hh : MemBLOOn h (Ico u₀ v₀)) (hη₀ : 0 < η) (hη₁ : η < 1 / 2)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η) :
    ∀ᵐ x ∂volume.restrict (Ico u₀ v₀),
      Tendsto (fun n ↦ bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u₀ v₀ x) atTop (𝓝 (h x)) := by
  have hh_Icc : IntegrableOn h (Icc u₀ v₀) volume :=
    (integrableOn_congr_set_ae Ico_ae_eq_Icc).mp hh.integrableOn
  have hh_Ioc : IntegrableOn h (Ioc u₀ v₀) volume :=
    hh_Icc.mono_set Ioc_subset_Icc_self
  have hh_int : IntervalIntegrable h volume u₀ v₀ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huv₀.le).mpr hh_Ioc
  let H : ℝ → ℝ := fun y ↦ ∫ s in u₀..y, h s
  have hae_deriv : ∀ᵐ x ∂volume, x ∈ Ioo u₀ v₀ → HasDerivAt H (h x) x := by
    filter_upwards [hh_int.ae_hasDerivAt_integral] with x hx hx_mem
    rw [uIcc_of_le huv₀.le] at hx
    exact hx ⟨hx_mem.1.le, hx_mem.2.le⟩ u₀ ⟨le_rfl, huv₀.le⟩
  have hae_Ioo : ∀ᵐ x ∂volume.restrict (Ico u₀ v₀), x ∈ Ioo u₀ v₀ := by
    rw [ae_restrict_congr_set Ioo_ae_eq_Ico.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [ae_restrict_of_ae hae_deriv, hae_Ioo] with x hx_deriv hx_mem
  have hderiv : HasDerivAt H (h x) x := hx_deriv hx_mem
  have hx_Ico : x ∈ Ico u₀ v₀ := ⟨hx_mem.1.le, hx_mem.2⟩
  let cell := fun n ↦ bloGenCell u₀ v₀ η h hh hη₀ hη₁ hsem n u₀ v₀ x
  have hcell : ∀ n : ℕ, u₀ ≤ (cell n).1 ∧ (cell n).1 ≤ x ∧ x < (cell n).2 ∧ (cell n).2 ≤ v₀ ∧
      (cell n).2 - (cell n).1 ≤ (1 - η) ^ n * (v₀ - u₀) ∧
      bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u₀ v₀ x = ⨍ s in Ico (cell n).1 (cell n).2, h s :=
    fun n ↦ bloGenCell_spec hh hη₀ hη₁ hsem n le_rfl huv₀ le_rfl hx_Ico
  have hlen_tendsto : Tendsto (fun n ↦ (1 - η) ^ n * (v₀ - u₀)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const
      (v₀ - u₀)
  have ha_tendsto : Tendsto (fun n ↦ (cell n).1) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa using tendsto_const_nhds.sub hlen_tendsto) tendsto_const_nhds
      (fun n ↦ ?_) (fun n ↦ (hcell n).2.1)
    linarith [(hcell n).2.2.1, (hcell n).2.2.2.2.1]
  have hb_tendsto : Tendsto (fun n ↦ (cell n).2) atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add hlen_tendsto)
      (fun n ↦ (hcell n).2.2.1.le) (fun n ↦ ?_)
    linarith [(hcell n).2.1, (hcell n).2.2.2.2.1]
  rw [Metric.tendsto_atTop]
  intro δ hδ
  have ho := Asymptotics.isLittleO_iff.mp hderiv.isLittleO (half_pos hδ)
  have ha_ev := ha_tendsto.eventually ho
  have hb_ev := hb_tendsto.eventually ho
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ha_ev.and hb_ev)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hHa, hHb⟩ := hN n hn
  obtain ⟨hu_a, ha_x, hx_b, hb_v, _, hval_n⟩ := hcell n
  have hab : (cell n).1 < (cell n).2 := ha_x.trans_lt hx_b
  have hba_pos : 0 < (cell n).2 - (cell n).1 := sub_pos.mpr hab
  have hint_u₀_a : IntervalIntegrable h volume u₀ (cell n).1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hu_a).mpr
      (hh_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right (hab.le.trans hb_v))))
  have hint_a_b : IntervalIntegrable h volume (cell n).1 (cell n).2 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
      (hh_Icc.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu_a hb_v)))
  have hH_diff : ∫ s in Ico (cell n).1 (cell n).2, h s = H (cell n).2 - H (cell n).1 := by
    rw [setIntegral_Ico_eq_intervalIntegral hab.le]
    have hadj := intervalIntegral.integral_add_adjacent_intervals hint_u₀_a hint_a_b
    dsimp [H]
    linarith
  have havg_eq : bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem n u₀ v₀ x - h x =
      ((cell n).2 - (cell n).1)⁻¹ *
        ((H (cell n).2 - H x - ((cell n).2 - x) * h x) -
          (H (cell n).1 - H x - ((cell n).1 - x) * h x)) := by
    rw [hval_n, setAverage_eq, volumeReal_Ico_of_lt hab, smul_eq_mul, hH_diff]
    field_simp [hba_pos.ne']
    ring
  simp only [Real.norm_eq_abs, smul_eq_mul] at hHa hHb
  rw [abs_of_nonpos (sub_nonpos.mpr ha_x)] at hHa
  rw [abs_of_pos (sub_pos.mpr hx_b)] at hHb
  rw [Real.dist_eq, havg_eq, abs_mul, abs_of_pos (inv_pos.mpr hba_pos)]
  have hnum : |(H (cell n).2 - H x - ((cell n).2 - x) * h x) -
        (H (cell n).1 - H x - ((cell n).1 - x) * h x)| ≤
      (δ / 2) * ((cell n).2 - (cell n).1) := by
    calc |(H (cell n).2 - H x - ((cell n).2 - x) * h x) -
            (H (cell n).1 - H x - ((cell n).1 - x) * h x)|
        ≤ |H (cell n).2 - H x - ((cell n).2 - x) * h x| +
            |H (cell n).1 - H x - ((cell n).1 - x) * h x| := abs_sub _ _
      _ ≤ δ / 2 * ((cell n).2 - x) + δ / 2 * -((cell n).1 - x) := add_le_add hHb hHa
      _ = (δ / 2) * ((cell n).2 - (cell n).1) := by ring
  calc ((cell n).2 - (cell n).1)⁻¹ *
        |(H (cell n).2 - H x - ((cell n).2 - x) * h x) -
          (H (cell n).1 - H x - ((cell n).1 - x) * h x)|
      ≤ ((cell n).2 - (cell n).1)⁻¹ * ((δ / 2) * ((cell n).2 - (cell n).1)) :=
        mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hba_pos.le)
    _ = δ / 2 := by field_simp [hba_pos.ne']
    _ < δ := half_lt_self hδ

private lemma bellman_induction_Ico_of_lt_one {u₀ v₀ : ℝ} (huv₀ : u₀ < v₀) {h : ℝ → ℝ}
    (hmeas : Measurable h) (hh : MemBLOOn h (Ico u₀ v₀)) (havg : ⨍ x in Ico u₀ v₀, h x = 0)
    (hsem : bloSeminormOnReal h (Ico u₀ v₀) < 1) (a : ℝ) :
    volume.real {x ∈ Ico u₀ v₀ | a < h x} / (v₀ - u₀) ≤
      bloBellmanCandidate a 0 (essInf h (volume.restrict (Ico u₀ v₀))) := by
  let B : ℝ := bloSeminormOnReal h (Ico u₀ v₀)
  have hB₀ : 0 ≤ B := bloSeminormOnReal_nonneg h (Ico u₀ v₀)
  let η : ℝ := (1 - B) / 4
  have hη₀ : 0 < η := by dsimp [η]; linarith
  have hη₁ : η < 1 / 2 := by dsimp [η]; linarith
  have hsem_η : bloSeminormOnReal h (Ico u₀ v₀) < 1 - η := by dsimp [η, B]; linarith
  have hlen : 0 < v₀ - u₀ := sub_pos.mpr huv₀
  have hI₀ : IsBoundedInterval (Ico u₀ v₀) := isBoundedInterval_Ico huv₀
  let m : ℝ := essInf h (volume.restrict (Ico u₀ v₀))
  have hae_step := ae_tendsto_bloGenStep huv₀ hh hη₀ hη₁ hsem_η
  have heps_bound : ∀ {ε : ℝ}, 0 < ε →
      volume.real {x ∈ Ico u₀ v₀ | a + ε ≤ h x} / (v₀ - u₀) ≤ bloBellmanCandidate a 0 m := by
    intro ε hε
    let F_n : ℕ → ℝ → ℝ := fun n x ↦
      bloBellmanTest ε a (bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem_η n u₀ v₀ x)
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F_n n) (volume.restrict (Ico u₀ v₀)) :=
      fun n ↦ ((continuous_bloBellmanTest ε a).measurable.comp
        (measurable_bloGenStep u₀ v₀ η h hh hη₀ hη₁ hsem_η n u₀ v₀)).aestronglyMeasurable
    have hF_bound : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ico u₀ v₀), ‖F_n n x‖ ≤ (1 : ℝ) :=
      fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (bloBellmanTest_nonneg ε a _)]
        exact bloBellmanTest_le_one ε a _
    have hF_lim : ∀ᵐ x ∂volume.restrict (Ico u₀ v₀),
        Tendsto (fun n ↦ F_n n x) atTop (𝓝 (bloBellmanTest ε a (h x))) :=
      hae_step.mono fun x hx ↦ ((continuous_bloBellmanTest ε a).tendsto (h x)).comp hx
    have hlim_int : Tendsto (fun n ↦ (v₀ - u₀)⁻¹ * ∫ x in Ico u₀ v₀, F_n n x) atTop
        (𝓝 ((v₀ - u₀)⁻¹ * ∫ x in Ico u₀ v₀, bloBellmanTest ε a (h x))) :=
      (tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
        (integrableOn_const hI₀.volume_lt_top.ne) hF_bound hF_lim).const_mul (v₀ - u₀)⁻¹
    have hlim_le : (v₀ - u₀)⁻¹ * ∫ x in Ico u₀ v₀, bloBellmanTest ε a (h x) ≤
        bloBellmanCandidate a 0 m := by
      refine le_of_tendsto hlim_int (Eventually.of_forall fun n ↦ ?_)
      have hn := bloGenStep_integral_test_le hh hη₀ hη₁ hsem_η hε a n le_rfl huv₀ le_rfl
      rwa [havg] at hn
    let S : Set ℝ := {x ∈ Ico u₀ v₀ | a + ε ≤ h x}
    have hS_meas : MeasurableSet S :=
      measurableSet_Ico.inter (measurableSet_Ici.preimage hmeas)
    have hS_sub : S ⊆ Ico u₀ v₀ := sep_subset _ _
    have hconst₁ : IntegrableOn (fun _ ↦ (1 : ℝ)) (Ico u₀ v₀) volume :=
      integrableOn_const hI₀.volume_lt_top.ne
    have htest_int : IntegrableOn (fun x ↦ bloBellmanTest ε a (h x)) (Ico u₀ v₀) volume := by
      refine Integrable.mono hconst₁
        ((continuous_bloBellmanTest ε a).measurable.comp hmeas).aestronglyMeasurable
        (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (bloBellmanTest_nonneg ε a _), Real.norm_eq_abs,
        abs_one]
      exact bloBellmanTest_le_one ε a _
    have hind_int : IntegrableOn (S.indicator fun _ ↦ (1 : ℝ)) (Ico u₀ v₀) volume :=
      hconst₁.indicator hS_meas
    have hvol_le : volume.real S ≤ ∫ x in Ico u₀ v₀, bloBellmanTest ε a (h x) := by
      have hind_eq : ∫ x in Ico u₀ v₀, S.indicator (fun _ ↦ (1 : ℝ)) x = volume.real S := by
        rw [setIntegral_indicator hS_meas, inter_eq_self_of_subset_right hS_sub,
          setIntegral_const, smul_eq_mul, mul_one]
      rw [← hind_eq]
      refine setIntegral_mono_on hind_int htest_int measurableSet_Ico fun x _ ↦ ?_
      by_cases hxS : x ∈ S
      · rw [indicator_of_mem hxS]
        have hmem_Ici : h x ∈ Ici (a + ε) := hxS.2
        have hind_pt := indicator_Ici_le_bloBellmanTest hε a (h x)
        rwa [indicator_of_mem hmem_Ici, Pi.one_apply] at hind_pt
      · rw [indicator_of_notMem hxS]
        exact bloBellmanTest_nonneg ε a (h x)
    rw [div_eq_inv_mul]
    exact (mul_le_mul_of_nonneg_left hvol_le (inv_nonneg.mpr hlen.le)).trans hlim_le
  let E : ℕ → Set ℝ := fun k ↦ {x ∈ Ico u₀ v₀ | a + 1 / ((k : ℝ) + 1) ≤ h x}
  have hE_mono : Monotone E := by
    intro i j hij x hx
    refine ⟨hx.1, ?_⟩
    have hdiv : 1 / ((j : ℝ) + 1) ≤ 1 / ((i : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hij) 1)
    linarith [hx.2]
  have hE_union : (⋃ k : ℕ, E k) = {x ∈ Ico u₀ v₀ | a < h x} := by
    ext x
    simp only [E, mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨k, hxI, hxk⟩ ↦ ⟨hxI, ?_⟩, fun ⟨hxI, hax⟩ ↦ ?_⟩
    · have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.mpr hax)
      exact ⟨k, hxI, by linarith⟩
  have hvol_lim : Tendsto (fun k : ℕ ↦ volume (E k)) atTop
      (𝓝 (volume {x ∈ Ico u₀ v₀ | a < h x})) := by
    rw [← hE_union]
    exact tendsto_measure_iUnion_atTop hE_mono
  have hfin_union : volume {x ∈ Ico u₀ v₀ | a < h x} ≠ ∞ :=
    ((measure_mono (sep_subset (Ico u₀ v₀) _)).trans_lt hI₀.volume_lt_top).ne
  have hfin_k : ∀ k : ℕ, volume (E k) ≠ ∞ := fun k ↦
    ((measure_mono (sep_subset (Ico u₀ v₀) _)).trans_lt hI₀.volume_lt_top).ne
  have hreal_lim : Tendsto (fun k : ℕ ↦ volume.real (E k) / (v₀ - u₀)) atTop
      (𝓝 (volume.real {x ∈ Ico u₀ v₀ | a < h x} / (v₀ - u₀))) := by
    simp only [measureReal_def]
    exact ((ENNReal.tendsto_toReal_iff hfin_k hfin_union).mpr hvol_lim).div_const (v₀ - u₀)
  refine le_of_tendsto hreal_lim (Eventually.of_forall fun k ↦ ?_)
  exact heps_bound (by positivity : (0 : ℝ) < 1 / ((k : ℝ) + 1))

private lemma bloSeminormOn_eq_Ico_sInf_sSup {I : Set ℝ} (hI : IsBoundedInterval I) (h : ℝ → ℝ) :
    bloSeminormOn h I = bloSeminormOn h (Ico (sInf I) (sSup I)) := by
  let u₀ : ℝ := sInf I
  let v₀ : ℝ := sSup I
  refine le_antisymm ?_ ?_
  · rw [bloSeminormOn_def]
    refine iSup₂_le fun J hsub ↦ iSup_le fun hJ ↦ ?_
    let J' : Set ℝ := Ioo (sInf J) (sSup J)
    have hJ' : IsBoundedInterval J' := isBoundedInterval_Ioo hJ.sInf_lt_sSup
    have hsub' : J' ⊆ Ico u₀ v₀ := fun x hx ↦ by
      obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt
        ⟨(sInf J + sSup J) / 2, hJ.Ioo_sInf_sSup_subset ⟨by linarith [hJ.sInf_lt_sSup],
          by linarith [hJ.sInf_lt_sSup]⟩⟩ hx.1
      obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup
        ⟨(sInf J + sSup J) / 2, hJ.Ioo_sInf_sSup_subset ⟨by linarith [hJ.sInf_lt_sSup],
          by linarith [hJ.sInf_lt_sSup]⟩⟩ hx.2
      exact ⟨(hI.subset_Icc_sInf_sSup (hsub hu)).1.trans (le_of_lt hux),
        hxv.trans_le (hI.subset_Icc_sInf_sSup (hsub hv)).2⟩
    rw [bloOscillation_congr_set hJ.ae_eq_Ioo_sInf_sSup]
    exact bloOscillation_le_bloSeminormOn hsub' hJ'
  · rw [bloSeminormOn_def]
    refine iSup₂_le fun J hsub ↦ iSup_le fun hJ ↦ ?_
    let J' : Set ℝ := Ioo (sInf J) (sSup J)
    have hJ' : IsBoundedInterval J' := isBoundedInterval_Ioo hJ.sInf_lt_sSup
    have hsub' : J' ⊆ I := fun x hx ↦ by
      obtain ⟨u, hu, hux⟩ := exists_lt_of_csInf_lt
        ⟨(sInf J + sSup J) / 2, hJ.Ioo_sInf_sSup_subset ⟨by linarith [hJ.sInf_lt_sSup],
          by linarith [hJ.sInf_lt_sSup]⟩⟩ hx.1
      obtain ⟨v, hv, hxv⟩ := exists_lt_of_lt_csSup
        ⟨(sInf J + sSup J) / 2, hJ.Ioo_sInf_sSup_subset ⟨by linarith [hJ.sInf_lt_sSup],
          by linarith [hJ.sInf_lt_sSup]⟩⟩ hx.2
      exact hI.Ioo_sInf_sSup_subset ⟨(hsub hu).1.trans_lt hux, hxv.trans (hsub hv).2⟩
    rw [bloOscillation_congr_set hJ.ae_eq_Ioo_sInf_sSup]
    exact bloOscillation_le_bloSeminormOn hsub' hJ'

private lemma bellman_induction_blo_of_lt_one {I : Set ℝ} (hI : IsBoundedInterval I)
    {h : ℝ → ℝ} (hh : MemBLOOn h I) (havg : ⨍ x in I, h x = 0)
    (hsem : bloSeminormOnReal h I < 1) (a : ℝ) :
    volume.real {x ∈ I | a < h x} / volume.real I ≤
      bloBellmanCandidate a 0 (essInf h (volume.restrict I)) := by
  let h' : ℝ → ℝ := hh.integrableOn.1.mk h
  have hmeas' : Measurable h' := hh.integrableOn.1.stronglyMeasurable_mk.measurable
  have hae_h : h =ᵐ[volume.restrict I] h' := hh.integrableOn.1.ae_eq_mk
  let u₀ : ℝ := sInf I
  let v₀ : ℝ := sSup I
  have huv₀ : u₀ < v₀ := hI.sInf_lt_sSup
  have hae_set : I =ᵐ[volume] Ico u₀ v₀ := hI.ae_eq_Ioo_sInf_sSup.trans Ioo_ae_eq_Ico
  have hrest : volume.restrict I = volume.restrict (Ico u₀ v₀) :=
    Measure.restrict_congr_set hae_set
  have hh' : MemBLOOn h' I := hh.congr_ae hae_h
  have hh'_Ico : MemBLOOn h' (Ico u₀ v₀) := by
    rw [memBLOOn_iff]
    refine ⟨?_, ?_⟩
    · rw [IntegrableOn, ← hrest]; exact hh'.integrableOn
    · rw [← bloSeminormOn_eq_Ico_sInf_sSup hI h']; exact hh'.bloSeminormOn_lt_top
  have havg'_Ico : ⨍ x in Ico u₀ v₀, h' x = 0 := by
    rw [setAverage_eq, ← measureReal_congr hae_set, ← hrest, ← setAverage_eq,
      average_congr hae_h.symm, havg]
  have hsem'_Ico : bloSeminormOnReal h' (Ico u₀ v₀) < 1 := by
    rw [bloSeminormOnReal_def, ← bloSeminormOn_eq_Ico_sInf_sSup hI h',
      bloSeminormOn_congr_ae hae_h.symm, ← bloSeminormOnReal_def]
    exact hsem
  have hess_eq : essInf h' (volume.restrict (Ico u₀ v₀)) = essInf h (volume.restrict I) := by
    rw [← hrest, essInf_congr_ae hae_h.symm]
  have htail_ae : {x ∈ I | a < h x} =ᵐ[volume] {x ∈ Ico u₀ v₀ | a < h' x} := by
    have hae_imp : ∀ᵐ x ∂volume, x ∈ I → h x = h' x :=
      (ae_restrict_iff' hI.measurableSet).mp hae_h
    filter_upwards [hae_imp, hae_set] with x hx_eq hx_set
    exact ⟨fun ⟨hxI, hax⟩ ↦ ⟨hx_set.mp hxI, hx_eq hxI ▸ hax⟩,
      fun ⟨hxIco, hax⟩ ↦ ⟨hx_set.mpr hxIco, (hx_eq (hx_set.mpr hxIco)).symm ▸ hax⟩⟩
  rw [measureReal_congr htail_ae, hI.volumeReal_eq, ← hess_eq]
  exact bellman_induction_Ico_of_lt_one huv₀ hmeas' hh'_Ico havg'_Ico hsem'_Ico a

/-- Bellman induction tail inequality for zero-mean `BLO(I)` functions with localized seminorm at
most `1`: on every bounded interval `I` and at every threshold `a : ℝ`,
`volume.real {x ∈ I | a < h x} / volume.real I ≤ bloBellmanCandidate a 0 (essInf_I h)`. -/
theorem bellman_induction_blo {I : Set ℝ} (hI : IsBoundedInterval I)
    {h : ℝ → ℝ} (hh : MemBLOOn h I) (havg : ⨍ x in I, h x = 0)
    (hsem : bloSeminormOnReal h I ≤ 1) (a : ℝ) :
    volume.real {x ∈ I | a < h x} / volume.real I ≤
      bloBellmanCandidate a 0 (essInf h (volume.restrict I)) := by
  let m : ℝ := essInf h (volume.restrict I)
  let κ : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hκ_bounds : ∀ k : ℕ, 0 < κ k ∧ κ k < 1 := fun k ↦ by
    have hdiv_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
    have hdiv_le : 1 / ((k : ℝ) + 2) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact ⟨by dsimp [κ]; linarith, by dsimp [κ]; linarith⟩
  have hstep : ∀ k : ℕ, volume.real {x ∈ I | a < h x} / volume.real I ≤
      bloBellmanCandidate (κ k * a) 0 (κ k * m) := by
    intro k
    obtain ⟨hκ_pos, hκ_lt⟩ := hκ_bounds k
    let hk : ℝ → ℝ := fun x ↦ κ k * h x + 0
    have hhk : MemBLOOn hk I := hh.const_mul_add_of_nonneg hκ_pos.le 0 hI
    have hhk_avg : ⨍ x in I, hk x = 0 := by
      have havg0 : (volume.real I)⁻¹ * ∫ x in I, h x = 0 := by
        rwa [← smul_eq_mul, ← setAverage_eq]
      dsimp [hk]
      simp only [add_zero, setAverage_eq, MeasureTheory.integral_const_mul, smul_eq_mul]
      calc (volume.real I)⁻¹ * (κ k * ∫ x in I, h x)
          = κ k * ((volume.real I)⁻¹ * ∫ x in I, h x) := by ring
        _ = 0 := by rw [havg0, mul_zero]
    have hhk_sem : bloSeminormOnReal hk I < 1 := by
      rw [bloSeminormOnReal_const_mul_add_of_nonneg hκ_pos.le 0 hh]
      calc κ k * bloSeminormOnReal h I ≤ κ k * 1 :=
            mul_le_mul_of_nonneg_left hsem hκ_pos.le
        _ < 1 := by linarith
    have hhk_ess : essInf hk (volume.restrict I) = κ k * m := by
      have hμ : volume.restrict I ≠ 0 := fun h0 ↦
        hI.volume_pos.ne' (by simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h0)
      dsimp [hk, m]
      simp only [add_zero]
      exact essInf_const_mul_of_nonneg hμ (hh.bddBelow_ae_restrict Subset.rfl hI) hκ_pos.le
    have hset_eq : {x ∈ I | κ k * a < hk x} = {x ∈ I | a < h x} := by
      ext x
      simp only [hk, add_zero, mem_sep_iff, and_congr_right_iff]
      exact fun _ ↦ ⟨fun hlt ↦ lt_of_mul_lt_mul_left hlt hκ_pos.le,
        fun hlt ↦ mul_lt_mul_of_pos_left hlt hκ_pos⟩
    have hlt_case := bellman_induction_blo_of_lt_one hI hhk hhk_avg hhk_sem (κ k * a)
    rwa [hset_eq, hhk_ess] at hlt_case
  have hκ_tendsto : Tendsto κ atTop (𝓝 1) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1) |>.congr fun k ↦ by
        simp [Function.comp_apply]; ring_nf
    simpa [κ] using tendsto_const_nhds.sub hinv
  rcases le_or_gt a m with ham | hma
  · rw [bloBellmanCandidate_of_le ham]
    have h0 := hstep 0
    rwa [bloBellmanCandidate_of_le
      (mul_le_mul_of_nonneg_left ham (hκ_bounds 0).1.le)] at h0
  · have hlim : Tendsto (fun k : ℕ ↦ bloBellmanCandidate (κ k * a) 0 (κ k * m)) atTop
        (𝓝 (bloBellmanCandidate a 0 m)) := by
      have heq : (fun k : ℕ ↦ bloBellmanCandidate (κ k * a) 0 (κ k * m)) =
          fun k ↦ min 1 ((-κ k * m) / bloBellmanRate (κ k * (a - m))) := by
        ext k
        rw [bloBellmanCandidate_of_lt (mul_lt_mul_of_pos_left hma (hκ_bounds k).1),
          show (0 : ℝ) - κ k * m = -κ k * m by ring,
          show κ k * a - κ k * m = κ k * (a - m) by ring]
      rw [heq, bloBellmanCandidate_of_lt hma]
      have hnum : Tendsto (fun k : ℕ ↦ -κ k * m) atTop (𝓝 (0 - m)) := by
        simpa using (hκ_tendsto.neg).mul_const m
      have hden : Tendsto (fun k : ℕ ↦ bloBellmanRate (κ k * (a - m))) atTop
          (𝓝 (bloBellmanRate (a - m))) := by
        have harg : Tendsto (fun k : ℕ ↦ κ k * (a - m)) atTop (𝓝 (a - m)) := by
          simpa using hκ_tendsto.mul_const (a - m)
        exact (continuous_bloBellmanRate.tendsto (a - m)).comp harg
      exact tendsto_const_nhds.min
        (hnum.div hden (bloBellmanRate_pos (sub_pos.mpr hma)).ne')
    exact ge_of_tendsto' hlim hstep

end BellmanInduction

/-! ### 5. Bellman Refinement and Second Proof of the One-Sided John--Nirenberg Inequality -/

section BellmanRefinement

/-- Refined Bellman tail bound `min 1 (x / bloBellmanRate L)` incorporating the normalized local
mean excess `x` and normalized threshold `L`. -/
noncomputable def bloBellmanRefinedBound (x L : ℝ) : ℝ :=
  min 1 (x / bloBellmanRate L)

/-- Definitional unfolding of `bloBellmanRefinedBound`. -/
theorem bloBellmanRefinedBound_def (x L : ℝ) :
    bloBellmanRefinedBound x L = min 1 (x / bloBellmanRate L) := rfl

/-- First regime of `bloBellmanRefinedBound`: when `0 < L ≤ x ≤ 1`,
`bloBellmanRefinedBound x L = 1`. -/
theorem bloBellmanRefinedBound_eq_one {x L : ℝ} (hL : 0 < L) (hLx : L ≤ x) (hx₁ : x ≤ 1) :
    bloBellmanRefinedBound x L = 1 := by
  rw [bloBellmanRefinedBound_def, bloBellmanRate_of_le_one (hLx.trans hx₁)]
  exact min_eq_left ((one_le_div hL).mpr hLx)

/-- Second regime of `bloBellmanRefinedBound`: when `x ≤ L` and `0 < L ≤ 1`,
`bloBellmanRefinedBound x L = x / L`. -/
theorem bloBellmanRefinedBound_eq_div {x L : ℝ} (hxL : x ≤ L) (hL₀ : 0 < L) (hL₁ : L ≤ 1) :
    bloBellmanRefinedBound x L = x / L := by
  rw [bloBellmanRefinedBound_def, bloBellmanRate_of_le_one hL₁]
  exact min_eq_right ((div_le_one hL₀).mpr hxL)

/-- Third regime of `bloBellmanRefinedBound`: when `x ≤ 1` and `1 ≤ L`,
`bloBellmanRefinedBound x L = x * Real.exp (1 - L)`. -/
theorem bloBellmanRefinedBound_eq_mul_exp {x L : ℝ} (hx₁ : x ≤ 1) (hL₁ : 1 ≤ L) :
    bloBellmanRefinedBound x L = x * Real.exp (1 - L) := by
  have hexp_eq : x / Real.exp (L - 1) = x * Real.exp (1 - L) := by
    rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring
  have hexp_le : x * Real.exp (1 - L) ≤ 1 := by
    rcases le_or_gt x 0 with hx₀ | hx₀
    · exact (mul_nonpos_of_nonpos_of_nonneg hx₀ (Real.exp_pos _).le).trans zero_le_one
    · calc x * Real.exp (1 - L)
          ≤ 1 * Real.exp 0 := mul_le_mul hx₁ (Real.exp_le_exp.mpr (by linarith))
            (Real.exp_pos _).le zero_le_one
        _ = 1 := by simp
  rw [bloBellmanRefinedBound_def, bloBellmanRate_of_one_le hL₁, hexp_eq, min_eq_right hexp_le]

/-- Whenever `x ≤ 1`, `bloBellmanRefinedBound x L ≤ min 1 (Real.exp (1 - L))` for every `L : ℝ`. -/
theorem bloBellmanRefinedBound_le_min_one_exp {x : ℝ} (hx₁ : x ≤ 1) (L : ℝ) :
    bloBellmanRefinedBound x L ≤ min 1 (Real.exp (1 - L)) := by
  rcases le_or_gt L 1 with hL₁ | hL₁
  · have hone_le : 1 ≤ Real.exp (1 - L) := by
      simpa using Real.exp_le_exp.mpr (sub_nonneg.mpr hL₁)
    rw [min_eq_left hone_le, bloBellmanRefinedBound_def]
    exact min_le_left 1 _
  · rw [bloBellmanRefinedBound_eq_mul_exp hx₁ hL₁.le]
    refine le_min ?_ ?_
    · rcases le_or_gt x 0 with hx₀ | hx₀
      · exact (mul_nonpos_of_nonpos_of_nonneg hx₀ (Real.exp_pos _).le).trans zero_le_one
      · calc x * Real.exp (1 - L)
            ≤ 1 * Real.exp 0 := mul_le_mul hx₁ (Real.exp_le_exp.mpr (by linarith))
              (Real.exp_pos _).le zero_le_one
          _ = 1 := by simp
    · calc x * Real.exp (1 - L)
          ≤ 1 * Real.exp (1 - L) := mul_le_mul_of_nonneg_right hx₁ (Real.exp_pos _).le
        _ = Real.exp (1 - L) := one_mul _

/-- Bellman refinement of the one-sided John--Nirenberg distribution inequality for `BLO(I₀)`
retaining the normalized local mean excess
`x_I = ((⨍_I f) - essInf_I f) / bloSeminormOnReal f I₀`. -/
theorem bellman_refinement_blo {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {I : Set ℝ} (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
      bloBellmanRefinedBound
        (((⨍ x in I, f x) - essInf f (volume.restrict I)) / bloSeminormOnReal f I₀)
        (t / bloSeminormOnReal f I₀) := by
  let B : ℝ := bloSeminormOnReal f I₀
  let s : ℝ := essInf f (volume.restrict I)
  let avgf : ℝ := ⨍ x in I, f x
  let xI : ℝ := (avgf - s) / B
  let L : ℝ := t / B
  let h : ℝ → ℝ := fun x ↦ B⁻¹ * f x + (-avgf / B)
  have hh₀ : MemBLOOn h I₀ :=
    hf.const_mul_add_of_nonneg (inv_nonneg.mpr hpos.le) (-avgf / B) hI₀
  have hhI : MemBLOOn h I := hh₀.mono hsub
  have hh_sem : bloSeminormOnReal h I ≤ 1 := by
    calc bloSeminormOnReal h I
        ≤ bloSeminormOnReal h I₀ := hh₀.bloSeminormOnReal_mono hsub
      _ = B⁻¹ * bloSeminormOnReal f I₀ :=
          bloSeminormOnReal_const_mul_add_of_nonneg (inv_nonneg.mpr hpos.le) _ hf
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  have hh_avg : ⨍ x in I, h x = 0 := by
    have hfI : IntegrableOn f I volume := hf.integrableOn_subset hsub
    have hcI : IntegrableOn (fun _ ↦ -avgf / B) I volume :=
      integrableOn_const hI.volume_lt_top.ne
    have havg_f : (volume.real I)⁻¹ * ∫ x in I, f x = avgf := by
      dsimp [avgf]; rw [setAverage_eq, smul_eq_mul]
    dsimp [h]
    rw [setAverage_eq, MeasureTheory.integral_add (hfI.const_mul B⁻¹) hcI,
      MeasureTheory.integral_const_mul, setIntegral_const, smul_eq_mul, smul_eq_mul]
    have hlin : (volume.real I)⁻¹ * (B⁻¹ * (∫ x in I, f x) + volume.real I * (-avgf / B)) =
        B⁻¹ * ((volume.real I)⁻¹ * ∫ x in I, f x) +
          ((volume.real I)⁻¹ * volume.real I) * (-avgf / B) := by ring
    rw [hlin, havg_f, inv_mul_cancel₀ hI.volumeReal_pos.ne']
    field_simp [hpos.ne']; ring
  have hh_ess : essInf h (volume.restrict I) = -xI := by
    have hμ : volume.restrict I ≠ 0 := fun h0 ↦
      hI.volume_pos.ne' (by simpa using congrArg (fun ν : Measure ℝ ↦ ν univ) h0)
    have hbdd_f : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict I, m ≤ f x := hf.bddBelow_ae_restrict hsub hI
    have hbdd_mul : ∃ m : ℝ, ∀ᵐ x ∂volume.restrict I, m ≤ B⁻¹ * f x :=
      ⟨B⁻¹ * hbdd_f.choose, hbdd_f.choose_spec.mono fun _ hx ↦
        mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr hpos.le)⟩
    dsimp [h]
    rw [essInf_add_const hμ hbdd_mul, essInf_const_mul_of_nonneg hμ hbdd_f (inv_nonneg.mpr hpos.le)]
    dsimp [xI, s, B] at hpos ⊢
    field_simp [hpos.ne']
    ring
  have hset_eq : {x ∈ I | t < f x - s} = {x ∈ I | L - xI < h x} := by
    ext x
    simp only [mem_sep_iff, and_congr_right_iff]
    intro _
    have hL_sub : L - xI = (t - (avgf - s)) / B := by
      dsimp [L, xI]; field_simp [hpos.ne']
    have hh_div : h x = (f x - avgf) / B := by
      dsimp [h]; field_simp [hpos.ne']; ring
    rw [hL_sub, hh_div, div_lt_div_iff_of_pos_right hpos]
    constructor <;> intro hlt <;> linarith
  have hL_pos : 0 < L := div_pos ht hpos
  have hind := bellman_induction_blo hI hhI hh_avg hh_sem (L - xI)
  rw [ ← hset_eq, hh_ess] at hind
  refine hind.trans_eq ?_
  rw [bloBellmanCandidate_of_lt (by linarith : -xI < L - xI), bloBellmanRefinedBound_def]
  congr 1
  have hdiff1 : (0 : ℝ) - -xI = xI := by ring
  have hdiff2 : L - xI - -xI = L := by ring
  rw [hdiff1, hdiff2]

/-- Second proof of the sharp one-sided John--Nirenberg distribution inequality for `BLO(I₀)`
(`0 < bloSeminormOnReal f I₀`), deduced directly from the Bellman refinement without using F.
Riesz's rising sun lemma. -/
theorem one_sided_john_nirenberg_blo_of_bellman {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) (hpos : 0 < bloSeminormOnReal f I₀)
    {I : Set ℝ} (hsub : I ⊆ I₀) (hI : IsBoundedInterval I) {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
      min 1 (Real.exp (1 - t / bloSeminormOnReal f I₀)) := by
  have hx₁ : ((⨍ x in I, f x) - essInf f (volume.restrict I)) / bloSeminormOnReal f I₀ ≤ 1 :=
    (div_le_one hpos).mpr (hf.setAverage_sub_essInf_le hsub hI)
  exact (bellman_refinement_blo hI₀ hf hpos hsub hI ht).trans
    (bloBellmanRefinedBound_le_min_one_exp hx₁ (t / bloSeminormOnReal f I₀))

/-- Full sharp one-sided John--Nirenberg distribution inequality via the Bellman method for every
`f ∈ BLO(I₀)`, including the vanishing-seminorm convention when `bloSeminormOnReal f I₀ = 0`. -/
theorem one_sided_john_nirenberg_blo_full_of_bellman {I₀ : Set ℝ} (hI₀ : IsBoundedInterval I₀)
    {f : ℝ → ℝ} (hf : MemBLOOn f I₀) {I : Set ℝ} (hsub : I ⊆ I₀) (hI : IsBoundedInterval I)
    {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ I | t < f x - essInf f (volume.restrict I)} / volume.real I ≤
      if bloSeminormOnReal f I₀ = 0 then 0
      else min 1 (Real.exp (1 - t / bloSeminormOnReal f I₀)) := by
  split_ifs with hzero
  · have hsem0 : bloSeminormOn f I₀ = 0 := by
      rw [← ofReal_bloSeminormOnReal hf, hzero, ENNReal.ofReal_zero]
    have hae_eq := ae_eq_essInf_of_bloSeminormOn_eq_zero hsem0 hsub hI
    have hae_imp : ∀ᵐ x ∂volume, x ∈ I → f x = essInf f (volume.restrict I) :=
      (ae_restrict_iff' hI.measurableSet).mp hae_eq
    have hnull : volume {x ∈ I | t < f x - essInf f (volume.restrict I)} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hae_imp] with x hx hmem
      linarith [hx hmem.1, hmem.2]
    rw [measureReal_def, hnull, ENNReal.toReal_zero, zero_div]
  · have hpos : 0 < bloSeminormOnReal f I₀ :=
      lt_of_le_of_ne (bloSeminormOnReal_nonneg f I₀) (Ne.symm hzero)
    exact one_sided_john_nirenberg_blo_of_bellman hI₀ hf hpos hsub hI ht

/-- Concrete intended-domain instantiation of the Bellman refinement on the logarithmic extremizer
`x ↦ -Real.log x` on `Ioo 0 1` (`bloSeminormOnReal = 1`, `essInf = 0`). -/
theorem bellman_refinement_blo_neg_log_Ioo_zero_one {t : ℝ} (ht : 0 < t) :
    volume.real {x ∈ Ioo (0 : ℝ) 1 | t < -Real.log x} ≤
      min 1 (Real.exp (1 - t)) := by
  have hI₀ : IsBoundedInterval (Ioo (0 : ℝ) 1) := isBoundedInterval_Ioo zero_lt_one
  have hpos : 0 < bloSeminormOnReal (fun x ↦ -Real.log x) (Ioo 0 1) := by
    rw [bloSeminormOnReal_neg_log_Ioo_zero_one]; exact zero_lt_one
  have hmain := one_sided_john_nirenberg_blo_of_bellman hI₀ memBLOOn_neg_log_Ioo_zero_one hpos
    Subset.rfl hI₀ ht
  have hvol : volume.real (Ioo (0 : ℝ) 1) = 1 := by simp [Real.volume_real_Ioo]
  rw [essInf_neg_log_Ioo_zero_one, bloSeminormOnReal_neg_log_Ioo_zero_one, hvol, div_one,
    div_one] at hmain
  simpa only [sub_zero] using hmain

end BellmanRefinement

end Papers.arxiv_2608_10892
