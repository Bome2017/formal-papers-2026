module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jürgen Jeschke, Dirk Lorenz, "Enhanced
   attenuation modelling for multispectral computed tomography", arXiv:2609.25926,
   https://arxiv.org/abs/2609.25926, DOI: https://doi.org/10.1007/s11220-026-00873-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25926.ForwardModel

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Max
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Uniqueness and Non-Surjectivity of the Bin-Reading Map

This module formalizes Theorems 3.2, 3.4, 3.5 and Lemma 3.3 for `binReading` ($\Psi$) under
standard Lean axioms.

## Main declarations

- `strictAnti_integral_spectralInterval_mul_exp`,
  `continuousOn_integral_spectralInterval_mul_exp`,
  `existsUnique_integral_spectralInterval_mul_exp_eq`: monotonicity, continuity, and unique
  solvability of single-interval exponential integrals $\int_{I_i} g(x)\exp(-x^{-c} t)\,dx = y$.
- `theo_uniqueness_ideal`, `theo_uniqueness_ideal_existsUnique`: injectivity under triangular
  support (`theo:uniqueness_ideal`), generalized to `Monotone E` and any `c : ℝ`.
- `binReading_lt_of_eq_index`: single-index lower bound (`article_revised.tex:513`, sentence 1)
  via a pigeonhole split across $m \ge j$.
- `lem_surjectivity`, `binReading_surjective_of_n_eq_one`: non-surjectivity onto
  $\mathbb{R}_{>0}^n$ for `2 ≤ n` (`lem:surjectivity`) and positive surjectivity for $n = 1$.
- `theo_uniqueness_overdetermined`, `theo_uniqueness_overdetermined_existsUnique`,
  `theo_uniqueness_underdetermined`: overdetermined and tail uniqueness
  (`theo:uniqueness_overdetermined`, `theo:uniqueness_underdetermined`), generalized without
  unused `n_spec < n_bin`, `n_bin < n_spec`, `StrictMono E`, or `0 < c`.

## Source correspondence

- `article_revised.tex`: `theo:uniqueness_ideal` (474–489),
  `lem:surjectivity` (492–512) and line 513 sentence 1, `theo:uniqueness_overdetermined`
  (517–526), `theo:uniqueness_underdetermined` (529–538).

## Formalization Notes

- Lemma 3.3 (`lem:surjectivity`, lines 492–512) omits $n_{\mathrm{bin}} \ge 2$: for $n = 1$,
  `binReading_surjective_of_n_eq_one` shows every positive vector lies in
  `Set.range (binReading c E s)`. We therefore repair `lem_surjectivity` with `hn : 2 ≤ n`.
- Section 3.1 implicitly uses the standing hypotheses $s_b \ge 0$, integrability on $I_i$, and
  $0 < E_0$, made explicit here; Theorems 3.2, 3.4, and 3.5 hold for any `c : ℝ`, `Monotone E`,
  and arbitrary bin counts satisfying the support hypothesis (`GENERALIZES`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_25926

open MeasureTheory Set Filter
open scoped Topology

/-! ### Single-Interval Exponential Integrals -/

section IntervalSolvability

private lemma integrableOn_spectralInterval_mul_exp_of_monotone {n_spec : ℕ} (c t : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (hE_pos : 0 < E 0) (i : Fin n_spec)
    {g : ℝ → ℝ} (hg : IntegrableOn g (spectralInterval E i)) :
    IntegrableOn (fun x ↦ g x * Real.exp (-x ^ (-c) * t)) (spectralInterval E i) := by
  rw [spectralInterval_def] at hg ⊢
  have hcont : ContinuousOn (fun x : ℝ ↦ Real.exp (-x ^ (-c) * t))
      (Set.Icc (E i.castSucc) (E i.succ)) := by
    refine Real.continuous_exp.comp_continuousOn
      (ContinuousOn.mul (ContinuousOn.neg ?_) continuousOn_const)
    exact ContinuousOn.rpow_const continuousOn_id fun x hx ↦
      Or.inl (lt_of_lt_of_le hE_pos ((hE (Fin.zero_le _)).trans hx.1)).ne'
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine Integrable.mul_bdd (c := M) hg
    ((hcont.mono Set.Ico_subset_Icc_self).aestronglyMeasurable measurableSet_Ico) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact hM x (Set.Ico_subset_Icc_self hx)

/-- The single-interval exponential integral $t \mapsto \int_{I_i} g(x)\exp(-x^{-c} t)\,dx$
is strictly antitone when $g \ge 0$ is integrable on $I_i$ with nonzero integral and $0 < E_0$.
-/
theorem strictAnti_integral_spectralInterval_mul_exp {n_spec : ℕ} (c : ℝ)
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (hE_pos : 0 < E 0) (i : Fin n_spec)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x ∈ spectralInterval E i, 0 ≤ g x)
    (hg_int : IntegrableOn g (spectralInterval E i))
    (hg_ne : (∫ x in spectralInterval E i, g x) ≠ 0) :
    StrictAnti fun t : ℝ ↦ ∫ x in spectralInterval E i, g x * Real.exp (-x ^ (-c) * t) := by
  intro t₁ t₂ ht
  have hint₁ := integrableOn_spectralInterval_mul_exp_of_monotone c t₁ hE hE_pos i hg_int
  have hint₂ := integrableOn_spectralInterval_mul_exp_of_monotone c t₂ hE hE_pos i hg_int
  have hdiff_int : IntegrableOn
      (fun x ↦ g x * (Real.exp (-x ^ (-c) * t₁) - Real.exp (-x ^ (-c) * t₂)))
      (spectralInterval E i) :=
    (hint₁.sub hint₂).congr_fun (fun x _ ↦ by dsimp only [Pi.sub_apply]; ring)
      (measurableSet_spectralInterval E i)
  have hpos : 0 < ∫ x in spectralInterval E i,
      g x * (Real.exp (-x ^ (-c) * t₁) - Real.exp (-x ^ (-c) * t₂)) := by
    refine integral_spectralInterval_mul_pos hg_nonneg hg_ne (fun x hx ↦ ?_) hdiff_int
    rw [mem_spectralInterval] at hx
    have hrpow : 0 < x ^ (-c) := Real.rpow_pos_of_pos
      (lt_of_lt_of_le hE_pos ((hE (Fin.zero_le _)).trans hx.1)) (-c)
    exact sub_pos.mpr (Real.exp_lt_exp.mpr (by nlinarith))
  have heq : (∫ x in spectralInterval E i,
      g x * (Real.exp (-x ^ (-c) * t₁) - Real.exp (-x ^ (-c) * t₂))) =
      (∫ x in spectralInterval E i, g x * Real.exp (-x ^ (-c) * t₁)) -
        (∫ x in spectralInterval E i, g x * Real.exp (-x ^ (-c) * t₂)) := by
    rw [← integral_sub hint₁ hint₂]
    exact setIntegral_congr_fun (measurableSet_spectralInterval E i) fun x _ ↦ by ring
  linarith

/-- Continuity on $[a, b]$ of $t \mapsto \int_{I_i} g(x)\exp(-x^{-c} t)\,dx$ via dominated
convergence. -/
theorem continuousOn_integral_spectralInterval_mul_exp {n_spec : ℕ} {c : ℝ} (hc : 0 < c)
    {E : Fin (n_spec + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) (i : Fin n_spec)
    {g : ℝ → ℝ} (hg_int : IntegrableOn g (spectralInterval E i)) (a b : ℝ) :
    ContinuousOn (fun t : ℝ ↦ ∫ x in spectralInterval E i, g x * Real.exp (-x ^ (-c) * t))
      (Set.Icc a b) := by
  let R : ℝ := max |a| |b|
  refine MeasureTheory.continuousOn_of_dominated
    (bound := fun x ↦ |g x| * Real.exp (E i.castSucc ^ (-c) * R))
    (fun t _ ↦ (integrableOn_spectralInterval_mul_exp c t hE hE_pos i hg_int).aestronglyMeasurable)
    (fun t ht ↦ ?_) (hg_int.norm.mul_const _) ?_
  · filter_upwards [ae_restrict_mem (measurableSet_spectralInterval E i)] with x hx
    obtain ⟨hx_pos, _, hpow_le⟩ := exp_neg_rpow_bounds_on_spectralInterval hc hE hE_pos i hx
    have ht_le : |t| ≤ R := abs_le.mpr
      ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, ht.1],
       by linarith [le_abs_self b, le_max_right |a| |b|, ht.2]⟩
    have hEi_nonneg : 0 ≤ E i.castSucc ^ (-c) :=
      (Real.rpow_pos_of_pos (lt_of_lt_of_le hE_pos (hE.monotone (Fin.zero_le _))) (-c)).le
    have hexp_arg : -x ^ (-c) * t ≤ E i.castSucc ^ (-c) * R := calc
      -x ^ (-c) * t = -(x ^ (-c) * t) := neg_mul _ _
      _ ≤ |x ^ (-c) * t| := neg_le_abs (x ^ (-c) * t)
      _ = x ^ (-c) * |t| := by rw [abs_mul, abs_of_nonneg (Real.rpow_pos_of_pos hx_pos (-c)).le]
      _ ≤ E i.castSucc ^ (-c) * R := mul_le_mul hpow_le ht_le (abs_nonneg t) hEi_nonneg
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_arg) (abs_nonneg _)
  · filter_upwards with x
    exact (continuous_const.mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn

/-- Existence and uniqueness of a solution $t \in \mathbb{R}$ to
$\int_{I_i} g(x)\exp(-x^{-c} t)\,dx = y$ for any $y > 0$, proved via continuity, the
intermediate value theorem on $[\min 0\, t_0, \max 0\, t_0]$, and strict antitonicity. -/
theorem existsUnique_integral_spectralInterval_mul_exp_eq {n_spec : ℕ} {c : ℝ} (hc : 0 < c)
    {E : Fin (n_spec + 1) → ℝ} (hE : StrictMono E) (hE_pos : 0 < E 0) (i : Fin n_spec)
    {g : ℝ → ℝ} (hg_nonneg : ∀ x ∈ spectralInterval E i, 0 ≤ g x)
    (hg_int : IntegrableOn g (spectralInterval E i))
    (hg_ne : (∫ x in spectralInterval E i, g x) ≠ 0) {y : ℝ} (hy : 0 < y) :
    ∃! t : ℝ, (∫ x in spectralInterval E i, g x * Real.exp (-x ^ (-c) * t)) = y := by
  let F : ℝ → ℝ := fun t ↦ ∫ x in spectralInterval E i, g x * Real.exp (-x ^ (-c) * t)
  let I₀ : ℝ := ∫ x in spectralInterval E i, g x
  have hI₀_pos : 0 < I₀ := lt_of_le_of_ne
    (integral_nonneg_of_ae ((ae_restrict_mem (measurableSet_spectralInterval E i)).mono hg_nonneg))
    hg_ne.symm
  let m : ℝ := E i.succ ^ (-c)
  have hm_pos : 0 < m :=
    Real.rpow_pos_of_pos (lt_of_lt_of_le hE_pos (hE.monotone (Fin.zero_le _))) (-c)
  let t₀ : ℝ := -Real.log (y / I₀) / m
  have hexp_t₀ : Real.exp (-m * t₀) = y / I₀ := by
    have harg : -m * t₀ = Real.log (y / I₀) := by dsimp only [t₀]; field_simp [hm_pos.ne']
    rw [harg, Real.exp_log (div_pos hy hI₀_pos)]
  have hF0 : F 0 = I₀ := by simp [F, I₀]
  have hcont : ContinuousOn F (Set.Icc (min 0 t₀) (max 0 t₀)) :=
    continuousOn_integral_spectralInterval_mul_exp hc hE hE_pos i hg_int _ _
  have hint_t₀ := integrableOn_spectralInterval_mul_exp c t₀ hE hE_pos i hg_int
  have hy_eq : (∫ x in spectralInterval E i, g x * (y / I₀)) = y := by
    rw [integral_mul_const]; exact mul_div_cancel₀ y hI₀_pos.ne'
  have hexists : ∃ t : ℝ, F t = y := by
    rcases le_or_gt y I₀ with hy_le | hy_gt
    · have ht₀_nonneg : 0 ≤ t₀ := div_nonneg (neg_nonneg.mpr
        (Real.log_nonpos (div_pos hy hI₀_pos).le ((div_le_one hI₀_pos).mpr hy_le))) hm_pos.le
      have hFt₀_le : F t₀ ≤ y := hy_eq ▸ setIntegral_mono_on hint_t₀ (hg_int.mul_const _)
        (measurableSet_spectralInterval E i) fun x hx ↦ mul_le_mul_of_nonneg_left
          (hexp_t₀ ▸ Real.exp_le_exp.mpr (by
            nlinarith [(exp_neg_rpow_bounds_on_spectralInterval hc hE hE_pos i hx).2.1]))
          (hg_nonneg x hx)
      have hcont' : ContinuousOn F (Set.Icc 0 t₀) := by
        simpa [min_eq_left ht₀_nonneg, max_eq_right ht₀_nonneg] using hcont
      exact ⟨_, (intermediate_value_Icc' ht₀_nonneg hcont'
        ⟨hFt₀_le, hF0.symm ▸ hy_le⟩).choose_spec.2⟩
    · have ht₀_nonpos : t₀ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (Real.log_pos ((one_lt_div hI₀_pos).mpr hy_gt)).le) hm_pos.le
      have hy_le_Ft₀ : y ≤ F t₀ := hy_eq ▸ setIntegral_mono_on (hg_int.mul_const _) hint_t₀
        (measurableSet_spectralInterval E i) fun x hx ↦ mul_le_mul_of_nonneg_left
          (hexp_t₀ ▸ Real.exp_le_exp.mpr (by
            nlinarith [(exp_neg_rpow_bounds_on_spectralInterval hc hE hE_pos i hx).2.1]))
          (hg_nonneg x hx)
      have hcont' : ContinuousOn F (Set.Icc t₀ 0) := by
        simpa [min_eq_right ht₀_nonpos, max_eq_left ht₀_nonpos] using hcont
      exact ⟨_, (intermediate_value_Icc' ht₀_nonpos hcont'
        ⟨hF0.symm ▸ hy_gt.le, hy_le_Ft₀⟩).choose_spec.2⟩
  obtain ⟨t, ht⟩ := hexists
  have hstrict :=
    strictAnti_integral_spectralInterval_mul_exp c hE.monotone hE_pos i hg_nonneg hg_int hg_ne
  exact ⟨t, ht, fun t' ht' ↦ hstrict.injective (ht'.trans ht.symm)⟩

end IntervalSolvability

/-! ### Theorem 3.2: Ideal Triangular Uniqueness -/

section IdealUniqueness

/-- If $n_{\mathrm{bin}} = n_{\mathrm{spec}}$ and the nonnegative sensitivity functions satisfy
$\int_{I_i} s_b(E)\,dE \ne 0 \iff b \le i$, then the bin-reading map $\Psi$ (`binReading c E s`)
is injective, for any monotone positive grid $E$ and exponent $c \in \mathbb{R}$. -/
theorem theo_uniqueness_ideal {n : ℕ} {c : ℝ} {E : Fin (n + 1) → ℝ} (hE : Monotone E)
    (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_tri : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b ≤ i) :
    Function.Injective (binReading c E s) := by
  intro v w hvw; by_contra hne
  let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ v i ≠ w i
  have hS : S.Nonempty := let ⟨i, hi⟩ := Function.ne_iff.mp hne
    ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j : Fin n := S.max' hS
  have hj_ne : v j ≠ w j := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hj_gt : ∀ i : Fin n, j < i → v i = w i := fun i hi ↦ by
    by_contra hne_i
    exact not_le_of_gt hi (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne_i⟩))
  have hcontra : ∀ {a b : Fin n → ℝ}, binReading c E s a = binReading c E s b →
      (∀ i : Fin n, j < i → a i = b i) → a j < b j → False := by
    intro a b hab hgt hlt
    have hdiff_eq : binReading c E s a j - binReading c E s b j =
        (∫ x in spectralInterval E j, s j x * Real.exp (-x ^ (-c) * a j)) -
          (∫ x in spectralInterval E j, s j x * Real.exp (-x ^ (-c) * b j)) := by
      simp only [binReading_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single j (fun i _ hij ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
      rcases lt_or_gt_of_ne hij with hilt | higt
      · have hzero : (∫ x in spectralInterval E i, s j x) = 0 := by
          by_contra hnz; exact not_le_of_gt hilt ((hs_tri j i).mp hnz)
        rw [integral_spectralInterval_mul_eq_zero _ (hs_nonneg j i) (hs_int j i) hzero,
          integral_spectralInterval_mul_eq_zero _ (hs_nonneg j i) (hs_int j i) hzero, sub_self]
      · rw [hgt i higt, sub_self]
    have hstrict := strictAnti_integral_spectralInterval_mul_exp c hE hE_pos j
      (hs_nonneg j j) (hs_int j j) ((hs_tri j j).mpr le_rfl) hlt
    linarith [congrFun hab j]
  rcases lt_or_gt_of_ne hj_ne with hlt | hgt
  · exact hcontra hvw hj_gt hlt
  · exact hcontra hvw.symm (fun i hi ↦ (hj_gt i hi).symm) hgt

/-- Unique preimage formulation of triangular bin uniqueness: for every $y \in \mathrm{Im}(\Psi)$
there exists a unique $v \in \mathbb{R}^n$ with $\Psi(v) = y$. -/
theorem theo_uniqueness_ideal_existsUnique {n : ℕ} {c : ℝ} {E : Fin (n + 1) → ℝ} (hE : Monotone E)
    (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_tri : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b ≤ i) :
    ∀ y ∈ Set.range (binReading c E s), ∃! v : Fin n → ℝ, binReading c E s v = y := by
  rintro y ⟨v, rfl⟩
  exact ⟨v, rfl, fun w hw ↦ theo_uniqueness_ideal hE hE_pos hs_nonneg hs_int hs_tri hw⟩

end IdealUniqueness

/-! ### Non-Surjectivity and Lower Bounds on Earlier Bins -/

section NonSurjectivity

private lemma integral_spectralInterval_lt_binReading {n : ℕ} {c : ℝ} {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_diag : ∀ b : Fin n, (∫ x in spectralInterval E b, s b x) ≠ 0)
    (v : Fin n → ℝ) {b m : Fin n} (hbm : b ≠ m) :
    (∫ x in spectralInterval E m, s b x * Real.exp (-x ^ (-c) * v m)) < binReading c E s v b := by
  rw [binReading_apply]
  refine Finset.single_lt_sum (f := fun i : Fin n ↦
      ∫ x in spectralInterval E i, s b x * Real.exp (-x ^ (-c) * v i))
    hbm (Finset.mem_univ m) (Finset.mem_univ b)
    (integral_spectralInterval_mul_exp_pos c (v b) hE hE_pos (hs_nonneg b b) (hs_int b b)
      (hs_diag b))
    fun i _ _ ↦ integral_nonneg_of_ae ((ae_restrict_mem (measurableSet_spectralInterval E i)).mono
      fun x hx ↦ mul_nonneg (hs_nonneg b i x hx) (Real.exp_pos _).le)

/-- Single-index lower bound on earlier bins: for any $j : \mathrm{Fin}\ n$ with $0 < j$ and any
$y_j > 0$, a $\mathrm{card}\{m \mid j \le m\}$-way pigeonhole split yields thresholds
$v_{\max}(m)$ and a positive lower bound $\tilde{y}$ with $\tilde{y}_j = y_j$,
$\tilde{y}_b = \min_{m \ge j} \int_{I_m} s_b(x)\exp(-x^{-c} v_{\max}(m))\,dx$ for $b < j$,
strict bounds $\tilde{y}_b < \Psi_b(v)$ whenever $\Psi_j(v) = y_j$, and
$\tilde{y} \notin \mathrm{Im}(\Psi)$. -/
theorem binReading_lt_of_eq_index {n : ℕ} {c : ℝ} (hc : 0 < c) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_tri : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b ≤ i)
    {j : Fin n} (hj : 0 < j.1) {yj : ℝ} (hyj : 0 < yj) :
    ∃ vMax : Fin n → ℝ, ∃ yTilde : Fin n → ℝ,
      (∀ m : Fin n, j ≤ m →
        (∫ x in spectralInterval E m, s j x * Real.exp (-x ^ (-c) * vMax m)) =
          yj / ((Finset.univ.filter fun m : Fin n ↦ j ≤ m).card : ℝ)) ∧
      (∀ b : Fin n, b < j →
        let S : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ j ≤ m
        let hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
        yTilde b = S.inf' hS fun m ↦
          ∫ x in spectralInterval E m, s b x * Real.exp (-x ^ (-c) * vMax m)) ∧
      (∀ b : Fin n, 0 < yTilde b) ∧
      yTilde j = yj ∧
      (∀ v : Fin n → ℝ, binReading c E s v j = yj →
        ∀ b : Fin n, b < j → yTilde b < binReading c E s v b) ∧
      yTilde ∉ Set.range (binReading c E s) := by
  let S : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ j ≤ m
  let hS : S.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, le_rfl⟩⟩
  have hK_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hsol : ∀ m : Fin n, ∃ t : ℝ, j ≤ m →
      (∫ x in spectralInterval E m, s j x * Real.exp (-x ^ (-c) * t)) = yj / (S.card : ℝ) := by
    intro m; by_cases hm : j ≤ m
    · obtain ⟨t, ht, _⟩ := existsUnique_integral_spectralInterval_mul_exp_eq hc hE hE_pos m
        (hs_nonneg j m) (hs_int j m) ((hs_tri j m).mpr hm) (div_pos hyj hK_pos)
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose vMax hvMax using hsol
  let yTilde : Fin n → ℝ := fun b ↦ if b < j then
    S.inf' hS fun m ↦ ∫ x in spectralInterval E m, s b x * Real.exp (-x ^ (-c) * vMax m) else yj
  have hyTilde_pos : ∀ b : Fin n, 0 < yTilde b := fun b ↦ by
    by_cases hb : b < j
    · simp only [yTilde, hb, ↓reduceIte, Finset.lt_inf'_iff]
      intro m hm
      exact integral_spectralInterval_mul_exp_pos c (vMax m) hE hE_pos (hs_nonneg b m) (hs_int b m)
        ((hs_tri b m).mpr (hb.le.trans (Finset.mem_filter.mp hm).2))
    · simp [yTilde, hb, hyj]
  have hyTilde_j : yTilde j = yj := by simp [yTilde]
  have hyTilde_lt : ∀ v : Fin n → ℝ, binReading c E s v j = yj →
      ∀ b : Fin n, b < j → yTilde b < binReading c E s v b := by
    intro v hvj b hb
    have hsum_j :
        yj = ∑ m ∈ S, ∫ x in spectralInterval E m, s j x * Real.exp (-x ^ (-c) * v m) := by
      rw [← hvj, binReading_apply]
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m _ hmS ↦ ?_).symm
      have hm_lt : ¬ j ≤ m := fun hle ↦ hmS (Finset.mem_filter.mpr ⟨Finset.mem_univ m, hle⟩)
      exact integral_spectralInterval_mul_eq_zero _ (hs_nonneg j m) (hs_int j m)
        (by by_contra hnz; exact hm_lt ((hs_tri j m).mp hnz))
    have hpigeon : ∃ m ∈ S,
        yj / (S.card : ℝ) ≤ ∫ x in spectralInterval E m, s j x * Real.exp (-x ^ (-c) * v m) := by
      by_contra hnot; push Not at hnot
      have hlt_sum := Finset.sum_lt_sum_of_nonempty hS hnot
      rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ yj hK_pos.ne'] at hlt_sum; linarith
    obtain ⟨m, hmS, hm_ge⟩ := hpigeon
    have hjm : j ≤ m := (Finset.mem_filter.mp hmS).2
    have hvm_le : v m ≤ vMax m := by
      have hstrict := strictAnti_integral_spectralInterval_mul_exp c hE.monotone hE_pos m
        (hs_nonneg j m) (hs_int j m) ((hs_tri j m).mpr hjm)
      by_contra hlt; push Not at hlt
      have hstrict_lt := hstrict hlt; dsimp only at hstrict_lt
      rw [hvMax m hjm] at hstrict_lt; linarith
    have hm_int_le : (∫ x in spectralInterval E m, s b x * Real.exp (-x ^ (-c) * vMax m)) ≤
        ∫ x in spectralInterval E m, s b x * Real.exp (-x ^ (-c) * v m) :=
      setIntegral_mono_on
        (integrableOn_spectralInterval_mul_exp c (vMax m) hE hE_pos m (hs_int b m))
        (integrableOn_spectralInterval_mul_exp c (v m) hE hE_pos m (hs_int b m))
        (measurableSet_spectralInterval E m) fun x hx ↦ mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [(Real.rpow_pos_of_pos
            (exp_neg_rpow_bounds_on_spectralInterval hc hE hE_pos m hx).1 (-c)).le]))
          (hs_nonneg b m x hx)
    have hyb : yTilde b =
        S.inf' hS fun m' ↦ ∫ x in spectralInterval E m', s b x * Real.exp (-x ^ (-c) * vMax m') :=
      by simp [yTilde, hb]
    exact lt_of_le_of_lt (hyb.symm ▸ (Finset.inf'_le _ hmS).trans hm_int_le)
      (integral_spectralInterval_lt_binReading hE hE_pos hs_nonneg hs_int
        (fun b' ↦ (hs_tri b' b').mpr le_rfl) v (ne_of_lt (lt_of_lt_of_le hb hjm)))
  refine ⟨vMax, yTilde, hvMax, fun b hb ↦ ?_, hyTilde_pos, hyTilde_j, hyTilde_lt, ?_⟩
  · dsimp only [yTilde, S]; exact ite_eq_left_iff.mpr fun h ↦ absurd hb h
  · rintro ⟨v, hv⟩
    let b₀ : Fin n := ⟨0, lt_trans hj j.2⟩
    have hlt := hyTilde_lt v (by simpa [hyTilde_j] using congrFun hv j) b₀ hj
    rw [congrFun hv b₀] at hlt; exact lt_irrefl _ hlt

/-- Non-surjectivity of `binReading` onto $\mathbb{R}_{>0}^n$ for $2 \le n$: for every positive
value `yLast > 0` in the last bin $n - 1$, there exists a positive vector `yTilde : Fin n → ℝ`
with `yTilde ⟨n - 1, _⟩ = yLast` such that every preimage vector $y = \Psi(v)$ matching `yLast`
in the last bin satisfies `yTilde b < y b` for all $b \ne n - 1$, and consequently
`yTilde ∉ Set.range (binReading c E s)`. -/
theorem lem_surjectivity {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) {E : Fin (n + 1) → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin n → ℝ → ℝ}
    (hs_nonneg : ∀ b i : Fin n, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b i : Fin n, IntegrableOn (s b) (spectralInterval E i))
    (hs_tri : ∀ b i : Fin n, (∫ x in spectralInterval E i, s b x) ≠ 0 ↔ b ≤ i)
    {yLast : ℝ} (hyLast : 0 < yLast) :
    let jLast : Fin n := ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt hn) Nat.one_pos⟩
    ∃ yTilde : Fin n → ℝ, (∀ b : Fin n, 0 < yTilde b) ∧ yTilde jLast = yLast ∧
      (∀ v : Fin n → ℝ, binReading c E s v jLast = yLast →
        ∀ b : Fin n, b ≠ jLast → yTilde b < binReading c E s v b) ∧
      yTilde ∉ Set.range (binReading c E s) := by
  intro jLast
  obtain ⟨vLast, _, hvLast_uniq⟩ :=
    existsUnique_integral_spectralInterval_mul_exp_eq hc hE hE_pos jLast
      (hs_nonneg jLast jLast) (hs_int jLast jLast) ((hs_tri jLast jLast).mpr le_rfl) hyLast
  let yTilde : Fin n → ℝ := fun b ↦ if b = jLast then yLast else
    ∫ x in spectralInterval E jLast, s b x * Real.exp (-x ^ (-c) * vLast)
  have hyTilde_pos : ∀ b : Fin n, 0 < yTilde b := fun b ↦ by
    by_cases hb : b = jLast
    · simp [yTilde, hb, hyLast]
    · simp only [yTilde, hb, ↓reduceIte]
      exact integral_spectralInterval_mul_exp_pos c vLast hE hE_pos (hs_nonneg b jLast)
        (hs_int b jLast) ((hs_tri b jLast).mpr (Nat.le_pred_of_lt b.2))
  have hyTilde_last : yTilde jLast = yLast := by simp [yTilde]
  have hyTilde_lt : ∀ v : Fin n → ℝ, binReading c E s v jLast = yLast →
      ∀ b : Fin n, b ≠ jLast → yTilde b < binReading c E s v b := by
    intro v hv_last b hb
    have hbin_last : binReading c E s v jLast =
        ∫ x in spectralInterval E jLast, s jLast x * Real.exp (-x ^ (-c) * v jLast) := by
      rw [binReading_apply]
      refine Finset.sum_eq_single jLast (fun i _ hij ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ jLast) h)
      exact integral_spectralInterval_mul_eq_zero _ (hs_nonneg jLast i) (hs_int jLast i)
        (by by_contra hnz
            exact Nat.not_le_of_gt (lt_of_le_of_ne (Nat.le_pred_of_lt i.2)
              (Fin.val_ne_of_ne hij)) ((hs_tri jLast i).mp hnz))
    have hvj : v jLast = vLast := hvLast_uniq (v jLast) (hbin_last.symm.trans hv_last)
    simpa [yTilde, hb, hvj] using integral_spectralInterval_lt_binReading hE hE_pos hs_nonneg
      hs_int (fun b' ↦ (hs_tri b' b').mpr le_rfl) v hb
  refine ⟨yTilde, hyTilde_pos, hyTilde_last, hyTilde_lt, ?_⟩
  rintro ⟨v, hv⟩
  have hlt := hyTilde_lt v (by simpa [hyTilde_last] using congrFun hv jLast)
    ⟨0, Nat.zero_lt_of_lt hn⟩ (Fin.ne_of_lt (Fin.mk_lt_mk.mpr (by omega)))
  rw [congrFun hv ⟨0, Nat.zero_lt_of_lt hn⟩] at hlt; exact lt_irrefl _ hlt

/-- Positive surjectivity for $n = 1$, showing why `2 ≤ n` is needed in `lem_surjectivity`:
every strictly positive vector $y \in \mathbb{R}_{>0}^1$ lies in `Set.range (binReading c E s)`.
-/
theorem binReading_surjective_of_n_eq_one {c : ℝ} (hc : 0 < c) {E : Fin 2 → ℝ}
    (hE : StrictMono E) (hE_pos : 0 < E 0) {s : Fin 1 → ℝ → ℝ}
    (hs_nonneg : ∀ x ∈ spectralInterval E 0, 0 ≤ s 0 x)
    (hs_int : IntegrableOn (s 0) (spectralInterval E 0))
    (hs_ne : (∫ x in spectralInterval E 0, s 0 x) ≠ 0)
    {y : Fin 1 → ℝ} (hy : 0 < y 0) :
    y ∈ Set.range (binReading c E s) := by
  obtain ⟨v₀, hv₀, _⟩ := existsUnique_integral_spectralInterval_mul_exp_eq hc hE hE_pos 0
    hs_nonneg hs_int hs_ne hy
  exact ⟨fun _ ↦ v₀, by ext b; rw [Fin.eq_zero b]; simpa [binReading_apply] using hv₀⟩

end NonSurjectivity

/-! ### Overdetermined and Underdetermined Bin Uniqueness -/

section GeneralUniqueness

/-- If for every $i : \mathrm{Fin}\ n_{\mathrm{spec}}$ there exists a detector bin
$b_i : \mathrm{Fin}\ n_{\mathrm{bin}}$ whose sensitivity satisfies
$\int_{I_j} s_{b_i}(E)\,dE \ne 0 \iff i \le j$, then `binReading c E s` is injective. -/
theorem theo_uniqueness_overdetermined {n_spec n_bin : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b : Fin n_bin, ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i))
    (hs_sub : ∀ i : Fin n_spec, ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j) :
    Function.Injective (binReading c E s) := by
  choose b hb using hs_sub
  have hinj := theo_uniqueness_ideal (c := c) hE hE_pos
    (fun i j x hx ↦ hs_nonneg (b i) j x hx) (fun i j ↦ hs_int (b i) j) hb
  intro v w hvw
  exact hinj (by ext i; simpa [binReading_apply] using congrFun hvw (b i))

/-- Unique preimage formulation of bin uniqueness under triangular bin selection: for every
$y \in \mathrm{Im}(\Psi)$ there exists a unique $v \in \mathbb{R}^{n_{\mathrm{spec}}}$ with
$\Psi(v) = y$. -/
theorem theo_uniqueness_overdetermined_existsUnique {n_spec n_bin : ℕ} {c : ℝ}
    {E : Fin (n_spec + 1) → ℝ} (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b : Fin n_bin, ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i))
    (hs_sub : ∀ i : Fin n_spec, ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j) :
    ∀ y ∈ Set.range (binReading c E s), ∃! v : Fin n_spec → ℝ, binReading c E s v = y := by
  rintro y ⟨v, rfl⟩
  exact ⟨v, rfl, fun w hw ↦ theo_uniqueness_overdetermined hE hE_pos hs_nonneg hs_int hs_sub hw⟩

/-- Tail bin uniqueness: if for some $k : \mathrm{Fin}\ n_{\mathrm{spec}}$ every tail interval
$i \ge k$ admits a bin $b_i$ with $\int_{I_j} s_{b_i}(E)\,dE \ne 0 \iff i \le j$, then
$\Psi(v) = \Psi(w)$ implies $v_i = w_i$ for all $k \le i$. -/
theorem theo_uniqueness_underdetermined {n_spec n_bin : ℕ} {c : ℝ} {E : Fin (n_spec + 1) → ℝ}
    (hE : Monotone E) (hE_pos : 0 < E 0) {s : Fin n_bin → ℝ → ℝ}
    (hs_nonneg : ∀ b : Fin n_bin, ∀ i : Fin n_spec, ∀ x ∈ spectralInterval E i, 0 ≤ s b x)
    (hs_int : ∀ b : Fin n_bin, ∀ i : Fin n_spec, IntegrableOn (s b) (spectralInterval E i))
    (k : Fin n_spec)
    (hs_tail : ∀ i : Fin n_spec, k ≤ i → ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ i ≤ j) :
    ∀ {v w : Fin n_spec → ℝ}, binReading c E s v = binReading c E s w →
      ∀ i : Fin n_spec, k ≤ i → v i = w i := by
  let m : ℕ := n_spec - k.1
  let shiftSpec : Fin m → Fin n_spec := fun i ↦ ⟨k.1 + i.1, by omega⟩
  let shiftGrid : Fin (m + 1) → Fin (n_spec + 1) := fun i ↦ ⟨k.1 + i.1, by omega⟩
  have hshiftSpec_inj : Function.Injective shiftSpec := fun a b h ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))
  let E' : Fin (m + 1) → ℝ := fun i ↦ E (shiftGrid i)
  have hE' : Monotone E' := fun a b hab ↦ hE (Nat.add_le_add_left hab k.1)
  have hE'_pos : 0 < E' 0 := lt_of_lt_of_le hE_pos (hE (Fin.zero_le _))
  have hI : ∀ i : Fin m, spectralInterval E' i = spectralInterval E (shiftSpec i) := fun i ↦ by
    simp only [spectralInterval_def, E']
    exact congr_arg₂ Set.Ico (congr_arg E (Fin.ext rfl)) (congr_arg E (Fin.ext rfl))
  have hs_tail' : ∀ i : Fin m, ∃ b : Fin n_bin, ∀ j : Fin n_spec,
      (∫ x in spectralInterval E j, s b x) ≠ 0 ↔ shiftSpec i ≤ j :=
    fun i ↦ hs_tail (shiftSpec i) (Nat.le_add_right _ _)
  choose b hb using hs_tail'
  let s' : Fin m → ℝ → ℝ := fun i ↦ s (b i)
  have hinj := theo_uniqueness_ideal (c := c) hE' hE'_pos
    (fun i j x hx ↦ hs_nonneg (b i) (shiftSpec j) x (hI j ▸ hx))
    (fun i j ↦ (hI j).symm ▸ hs_int (b i) (shiftSpec j))
    (fun i j ↦ by rw [hI j, hb i (shiftSpec j)]; exact Nat.add_le_add_iff_left)
  intro v w hvw i hi
  have hred : ∀ u : Fin n_spec → ℝ, ∀ a : Fin m,
      binReading c E' s' (fun j ↦ u (shiftSpec j)) a = binReading c E s u (b a) := by
    intro u a; rw [binReading_apply, binReading_apply]
    have hsum_left :
        (∑ j : Fin m, ∫ x in spectralInterval E' j,
          s' a x * Real.exp (-x ^ (-c) * u (shiftSpec j))) =
          ∑ j : Fin m, ∫ x in spectralInterval E (shiftSpec j),
            s (b a) x * Real.exp (-x ^ (-c) * u (shiftSpec j)) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hI j]
    rw [hsum_left, ← Finset.sum_image (f := fun j : Fin n_spec ↦
      ∫ x in spectralInterval E j, s (b a) x * Real.exp (-x ^ (-c) * u j))
      (fun x _ y _ h ↦ hshiftSpec_inj h)]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjS ↦ ?_
    have hj_lt : ¬ shiftSpec a ≤ j := fun hle ↦
      hjS (Finset.mem_image.mpr ⟨⟨j.1 - k.1, by omega⟩, Finset.mem_univ _,
        Fin.ext (by simp [shiftSpec]; have := le_trans (Nat.le_add_right _ _) hle; omega)⟩)
    exact integral_spectralInterval_mul_eq_zero _ (hs_nonneg (b a) j) (hs_int (b a) j)
      (by by_contra hnz; exact hj_lt ((hb a j).mp hnz))
  have hvw' : binReading c E' s' (fun j ↦ v (shiftSpec j)) =
      binReading c E' s' (fun j ↦ w (shiftSpec j)) := by
    ext a; rw [hred v a, hred w a, congrFun hvw (b a)]
  have hEq := hinj hvw'
  let i' : Fin m := ⟨i.1 - k.1, by omega⟩
  have hi' : shiftSpec i' = i := Fin.ext (by simp [shiftSpec, i']; omega)
  simpa [hi'] using congrFun hEq i'

end GeneralUniqueness

end Papers.arxiv_2609_25926

end
