module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreelakshmi N, Saparya Suresh, Sudheesh K.
   Kattumannil, "Empirical Likelihood Inference for Sen and Sen--Shorrocks--Thon Indices",
   arXiv:2603.17327 (v1), https://arxiv.org/abs/2603.17327. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Asymptotic.UStatisticMoment
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.ChiSquared

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Probability.Moments.Chebyshev

/-!
# Empirical Likelihood and Jackknife Empirical Likelihood Asymptotics

This module develops the primal and dual formulations of Owen's empirical likelihood (EL) ratio
and Jing--Yuan--Zhou's jackknife empirical likelihood (JEL) ratio for symmetric degree-$2$
$U$-statistics, establishing the Lagrange multiplier characterization, Borel measurability of the
profile ratio, the asymptotic Wilks quadratic expansion, and convergence in distribution to
scaled or standard $\chi^2_1$ laws.

## Main declarations

- `elSimplex`, `elFeasible`, `elRatio`, `elLogRatio`, `measurable_elRatio`, `measurable_elLogRatio`:
  primal empirical likelihood ratio
  $\sup\{\prod_{i=1}^n n p_i : p \in \Delta_{n-1},\, \sum_{i=1}^n p_i w_i = 0\}$, log-likelihood
  ratio $-2 \log \mathcal{R}(w)$, and Borel measurability.
- `elScore`, `HasInteriorZero`, `elMultiplier`, `elLogRatio_eq_two_sum_log`: Lagrange multiplier
  equation $n^{-1} \sum_{i=1}^n w_i / (1 + \lambda w_i) = 0$, existence and uniqueness under the
  strict convex-hull condition $\min_i w_i < 0 < \max_i w_i$, and primal-dual equivalence.
- `deterministic_wilks_bound`, `tendstoInDistribution_elLogRatio_scaled_chiSquared`,
  `tendstoInDistribution_elLogRatio_chiSquared`: non-asymptotic and asymptotic Wilks expansions
  yielding $(\tau_1^2 / \tau_2^2) \chi^2_1$ and $\chi^2_1$ limits.
- `uStat2PseudoValues`, `avg_uStat2PseudoValues_eq_empiricalUStat`,
  `tendstoInDistribution_jelLogRatio_uStat2_chiSquared`: jackknife pseudo-values for symmetric
  degree-$2$ $U$-statistics, exact recovery of the $U$-statistic by the pseudo-value mean, and
  Jing--Yuan--Zhou's $\chi^2_1$ Wilks theorem for JEL.

## Source correspondence

Corresponds to the empirical likelihood and jackknife empirical likelihood constructions in
`Final_04_March.tex`, Sections 2.2, 2.3, 3.2, 3.3, and the
Appendix proofs of Theorems 4 and 5 (Owen 1988, 1990; Jing, Yuan, and Zhou 2009).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_17327

/-! ### 1. Primal Empirical Likelihood Ratio and Lagrange Multiplier Duality -/

section PrimalDual

/-- The probability simplex $\{p : \mathrm{Fin}\,n \to \mathbb{R} \mid (\forall i, 0 \le p_i) \wedge
\sum_i p_i = 1\}$. -/
def elSimplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

/-- The empirical likelihood feasible simplex $\{p \in \mathrm{elSimplex}\,n \mid
\sum_i p_i w_i = 0\}$. -/
def elFeasible {n : ℕ} (w : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {p ∈ elSimplex n | ∑ i, p i * w i = 0}

/-- The primal profile empirical likelihood ratio
$\mathcal{R}(w) = \sup\{\prod_{i=1}^n (n p_i) \mid p \in \mathrm{elFeasible}\,w\}$. -/
def elRatio {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  sSup ((fun p : Fin n → ℝ ↦ ∏ i, ((n : ℝ) * p i)) '' elFeasible w)

/-- The empirical log-likelihood ratio $-2 \log \mathcal{R}(w)$. -/
def elLogRatio {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  -2 * Real.log (elRatio w)

/-- The Lagrange multiplier score function
$\phi_w(\lambda) = n^{-1} \sum_{i=1}^n \frac{w_i}{1 + \lambda w_i}$. -/
def elScore {n : ℕ} (w : Fin n → ℝ) (lam : ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i, w i / (1 + lam * w i)

/-- Strict convex-hull condition $\min_i w_i < 0 < \max_i w_i$ ensuring a unique interior
Lagrange multiplier for empirical likelihood. -/
def HasInteriorZero {n : ℕ} (w : Fin n → ℝ) : Prop :=
  (∃ i, w i < 0) ∧ (∃ j, 0 < w j)

/-- Unfolding lemma for `elSimplex`. -/
lemma elSimplex_def (n : ℕ) :
    elSimplex n = {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} := rfl

/-- Unfolding lemma for `elFeasible`. -/
lemma elFeasible_def {n : ℕ} (w : Fin n → ℝ) :
    elFeasible w = {p ∈ elSimplex n | ∑ i, p i * w i = 0} := rfl

/-- Unfolding lemma for `elRatio`. -/
lemma elRatio_def {n : ℕ} (w : Fin n → ℝ) :
    elRatio w = sSup ((fun p : Fin n → ℝ ↦ ∏ i, ((n : ℝ) * p i)) '' elFeasible w) := rfl

/-- Unfolding lemma for `elLogRatio`. -/
lemma elLogRatio_def {n : ℕ} (w : Fin n → ℝ) :
    elLogRatio w = -2 * Real.log (elRatio w) := rfl

/-- Unfolding lemma for `elScore`. -/
lemma elScore_def {n : ℕ} (w : Fin n → ℝ) (lam : ℝ) :
    elScore w lam = ((n : ℝ)⁻¹) * ∑ i, w i / (1 + lam * w i) := rfl

@[simp, grind =]
lemma hasInteriorZero_iff {n : ℕ} (w : Fin n → ℝ) :
    HasInteriorZero w ↔ (∃ i, w i < 0) ∧ (∃ j, 0 < w j) := Iff.rfl

private lemma finset_prod_rpow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (r : ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, (f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.one_rpow]
  | insert a s ha ih =>
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow ha0 (Finset.prod_nonneg hs0), ih hs0]

private lemma prod_scaled_le_one_of_mem_elSimplex {n : ℕ} {p : Fin n → ℝ}
    (hp : p ∈ elSimplex n) : ∏ i, ((n : ℝ) * p i) ≤ 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hsum : ∑ i : Fin n, ((n : ℝ)⁻¹) * ((n : ℝ) * p i) = 1 := by
      simp_rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
      exact hp.2
    have h_amgm := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin n ↦ ((n : ℝ)⁻¹)) (fun i ↦ (n : ℝ) * p i)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
      (fun i _ ↦ mul_nonneg hn_pos.le (hp.1 i))
    rw [hsum] at h_amgm
    have hprod_eq : ∏ i : Fin n, ((n : ℝ) * p i) ^ ((n : ℝ)⁻¹) =
        (∏ i : Fin n, ((n : ℝ) * p i)) ^ ((n : ℝ)⁻¹) :=
      (finset_prod_rpow Finset.univ _ _ fun i _ ↦ mul_nonneg hn_pos.le (hp.1 i)).symm
    rw [hprod_eq] at h_amgm
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg
      (Finset.prod_nonneg fun i _ ↦ mul_nonneg hn_pos.le (hp.1 i)) _) h_amgm hn_pos.le
    rw [← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ mul_nonneg hn_pos.le (hp.1 i)),
      inv_mul_cancel₀ hn_pos.ne', Real.rpow_one, Real.one_rpow] at hpow
    exact hpow

/-- Every feasible probability vector satisfies $\prod_{i=1}^n (n p_i) \le 1$. -/
theorem prod_scaled_le_one_of_mem_elFeasible {n : ℕ} {w p : Fin n → ℝ}
    (hp : p ∈ elFeasible w) : ∏ i, ((n : ℝ) * p i) ≤ 1 :=
  prod_scaled_le_one_of_mem_elSimplex hp.1

private lemma isCompact_elSimplex (n : ℕ) : IsCompact (elSimplex n) := by
  have hsub : elSimplex n ⊆ Set.pi Set.univ fun _ : Fin n ↦ Set.Icc (0 : ℝ) 1 := by
    intro p hp i _
    refine ⟨hp.1 i, ?_⟩
    have hle := Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
    linarith [hp.2]
  have hclosed : IsClosed (elSimplex n) := by
    rw [elSimplex_def]
    have hset_eq : {p : Fin n → ℝ | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1} =
        (⋂ i : Fin n, {p : Fin n → ℝ | 0 ≤ p i}) ∩ {p : Fin n → ℝ | ∑ i, p i = 1} := by
      ext p; simp
    rw [hset_eq]
    refine IsClosed.inter
      (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i))
      (isClosed_eq (by fun_prop) continuous_const)
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub

/-- The empirical likelihood ratio `elRatio w` is always nonnegative. -/
theorem elRatio_nonneg {n : ℕ} (w : Fin n → ℝ) : 0 ≤ elRatio w := by
  rw [elRatio_def]
  rcases (elFeasible w).eq_empty_or_nonempty with hemp | ⟨p, hp⟩
  · simp [hemp]
  · refine le_trans ?_
      (le_csSup ⟨1, by rintro _ ⟨q, hq, rfl⟩; exact prod_scaled_le_one_of_mem_elFeasible hq⟩
        ⟨p, hp, rfl⟩)
    exact Finset.prod_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg n) (hp.1.1 i)

/-- Borel measurability of `elRatio` on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_elRatio (n : ℕ) : Measurable (@elRatio n) := by
  refine measurable_of_Ici fun c ↦ IsClosed.measurableSet ?_
  rw [show (@elRatio n) ⁻¹' Set.Ici c = {w : Fin n → ℝ | c ≤ elRatio w} from rfl]
  by_cases hc : c ≤ 0
  · have huniv : {w : Fin n → ℝ | c ≤ elRatio w} = Set.univ := by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact hc.trans (elRatio_nonneg w)
    rw [huniv]; exact isClosed_univ
  · push Not at hc
    have : CompactSpace (elSimplex n) := isCompact_iff_compactSpace.mp (isCompact_elSimplex n)
    let S : Set ((Fin n → ℝ) × elSimplex n) :=
      {q | ∑ i, q.2.1 i * q.1 i = 0 ∧ c ≤ ∏ i, ((n : ℝ) * q.2.1 i)}
    have hS_closed : IsClosed S := by
      have hcont_sum : Continuous fun q : (Fin n → ℝ) × elSimplex n ↦
          ∑ i, q.2.1 i * q.1 i := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert i s hi ih =>
          simp_rw [Finset.sum_insert hi]
          exact (((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).mul
            ((continuous_apply i).comp continuous_fst)).add ih
      have hcont_prod : Continuous fun q : (Fin n → ℝ) × elSimplex n ↦
          ∏ i, ((n : ℝ) * q.2.1 i) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp [continuous_const]
        | insert i s hi ih =>
          simp_rw [Finset.prod_insert hi]
          exact (continuous_const.mul ((continuous_apply i).comp
            (continuous_subtype_val.comp continuous_snd))).mul ih
      exact IsClosed.inter (isClosed_eq hcont_sum continuous_const)
        (isClosed_le continuous_const hcont_prod)
    have heq : {w : Fin n → ℝ | c ≤ elRatio w} = Prod.fst '' S := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, Subtype.exists, exists_prop, S]
      constructor
      · intro hge
        have hne : (elFeasible w).Nonempty := by
          by_contra! hemp
          rw [elRatio_def, hemp, Set.image_empty, Real.sSup_empty] at hge
          linarith
        have hfeas_closed : IsClosed (elFeasible w) := by
          rw [elFeasible_def]
          refine IsClosed.inter ?_ (isClosed_eq (by fun_prop) continuous_const)
          exact (isCompact_elSimplex n).isClosed
        have hfeas_comp : IsCompact (elFeasible w) :=
          (isCompact_elSimplex n).of_isClosed_subset hfeas_closed fun _ hp ↦ hp.1
        obtain ⟨p, hp, hp_max⟩ := hfeas_comp.exists_isMaxOn hne (by fun_prop : ContinuousOn
          (fun p : Fin n → ℝ ↦ ∏ i, ((n : ℝ) * p i)) (elFeasible w))
        refine ⟨w, p, hp.1, ⟨hp.2, hge.trans ?_⟩, rfl⟩
        rw [elRatio_def]
        refine csSup_le (hne.image _) ?_
        rintro _ ⟨q, hq, rfl⟩
        exact hp_max hq
      · rintro ⟨_, p, hp_simp, ⟨hp_eq, hp_ge⟩, rfl⟩
        refine hp_ge.trans
          (le_csSup ⟨1, by rintro _ ⟨q, hq, rfl⟩; exact prod_scaled_le_one_of_mem_elFeasible hq⟩
            ⟨p, ⟨hp_simp, hp_eq⟩, rfl⟩)
    rw [heq]
    exact isClosedMap_fst_of_compactSpace _ hS_closed

/-- Borel measurability of `elLogRatio` on `Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_elLogRatio (n : ℕ) : Measurable (@elLogRatio n) :=
  measurable_const.mul (Real.measurable_log.comp (measurable_elRatio n))

/-- Whenever a finite sample `w` satisfies `HasInteriorZero w`, there exists a unique Lagrange
multiplier `lam` with `∀ i, 0 < 1 + lam * w i` and `elScore w lam = 0`. -/
theorem existsUnique_elMultiplier {n : ℕ} {w : Fin n → ℝ} (hw : HasInteriorZero w) :
    ∃! lam : ℝ, (∀ i, 0 < 1 + lam * w i) ∧ elScore w lam = 0 := by
  obtain ⟨⟨i₀, hi₀⟩, ⟨j₀, hj₀⟩⟩ := hw
  have hn_ne : n ≠ 0 := (Fin.pos i₀).ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
  let sPos := Finset.univ.filter fun i : Fin n ↦ 0 < w i
  let sNeg := Finset.univ.filter fun i : Fin n ↦ w i < 0
  have hsPos_ne : sPos.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
  have hsNeg_ne : sNeg.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
  let wMax := sPos.sup' hsPos_ne w
  let wMinNeg := sNeg.sup' hsNeg_ne (fun i ↦ -w i)
  have hwMax_pos : 0 < wMax := by
    have hj : j₀ ∈ sPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩
    exact hj₀.trans_le (Finset.le_sup' w hj)
  have hwMinNeg_pos : 0 < wMinNeg := by
    have hi : i₀ ∈ sNeg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩
    exact (neg_pos.mpr hi₀).trans_le (Finset.le_sup' (fun i ↦ -w i) hi)
  let a : ℝ := -(wMax⁻¹)
  let b : ℝ := wMinNeg⁻¹
  have ha_neg : a < 0 := neg_lt_zero.mpr (inv_pos.mpr hwMax_pos)
  have hb_pos : 0 < b := inv_pos.mpr hwMinNeg_pos
  have hden_pos : ∀ lam ∈ Set.Ioo a b, ∀ i : Fin n, 0 < 1 + lam * w i := by
    intro lam hlam i
    rcases lt_trichotomy (w i) 0 with hwi | hwi | hwi
    · have hi : i ∈ sNeg := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
      have hle : -w i ≤ wMinNeg := Finset.le_sup' (fun k ↦ -w k) hi
      have h1 : lam * (-w i) < 1 := by
        have hlt : lam * (-w i) ≤ max 0 lam * wMinNeg := by
          rcases le_total lam 0 with hl0 | hl0
          · have : lam * (-w i) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl0 (by linarith)
            exact this.trans (mul_nonneg (le_max_left _ _) hwMinNeg_pos.le)
          · rw [max_eq_right hl0]
            exact mul_le_mul_of_nonneg_left hle hl0
        refine hlt.trans_lt ?_
        have hmax_lt : max 0 lam < b := max_lt hb_pos hlam.2
        calc max 0 lam * wMinNeg < b * wMinNeg := mul_lt_mul_of_pos_right hmax_lt hwMinNeg_pos
          _ = 1 := inv_mul_cancel₀ hwMinNeg_pos.ne'
      linarith
    · simp [hwi]
    · have hi : i ∈ sPos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩
      have hle : w i ≤ wMax := Finset.le_sup' w hi
      have h1 : (-lam) * w i < 1 := by
        have hlt : (-lam) * w i ≤ max 0 (-lam) * wMax := by
          rcases le_total (-lam) 0 with hl0 | hl0
          · have : (-lam) * w i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hl0 hwi.le
            exact this.trans (mul_nonneg (le_max_left _ _) hwMax_pos.le)
          · rw [max_eq_right hl0]
            exact mul_le_mul_of_nonneg_left hle hl0
        refine hlt.trans_lt ?_
        have hmax_lt : max 0 (-lam) < wMax⁻¹ :=
          max_lt (inv_pos.mpr hwMax_pos) (by linarith [hlam.1])
        calc max 0 (-lam) * wMax < wMax⁻¹ * wMax := mul_lt_mul_of_pos_right hmax_lt hwMax_pos
          _ = 1 := inv_mul_cancel₀ hwMax_pos.ne'
      linarith
  have hanti : StrictAntiOn (elScore w) (Set.Ioo a b) := by
    intro l₁ hl₁ l₂ hl₂ hlt
    simp only [elScore_def]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hn_pos)
    refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
    · have hd1 := hden_pos l₁ hl₁ i
      have hd2 := hden_pos l₂ hl₂ i
      rw [div_le_div_iff₀ hd2 hd1]
      nlinarith [sq_nonneg (w i)]
    · have hd1 := hden_pos l₁ hl₁ i₀
      have hd2 := hden_pos l₂ hl₂ i₀
      rw [div_lt_div_iff₀ hd2 hd1]
      have hw2 : 0 < (w i₀) ^ 2 := sq_pos_of_ne_zero hi₀.ne
      nlinarith
  have hcont : ContinuousOn (elScore w) (Set.Ioo a b) := by
    refine continuousOn_const.mul ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (continuousOn_const.div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        fun lam hlam ↦ (hden_pos lam hlam i).ne').add ih
  obtain ⟨kMax, hkMax_mem, hkMax_eq⟩ := Finset.exists_mem_eq_sup' hsPos_ne w
  obtain ⟨kMin, hkMin_mem, hkMin_eq⟩ := Finset.exists_mem_eq_sup' hsNeg_ne (fun i ↦ -w i)
  have hkMax_pos : 0 < w kMax := (Finset.mem_filter.mp hkMax_mem).2
  have hkMin_neg : w kMin < 0 := (Finset.mem_filter.mp hkMin_mem).2
  have hkMin_pos : 0 < -w kMin := neg_pos.mpr hkMin_neg
  have hex_pos : ∃ l₁ ∈ Set.Ioo a b, 0 < elScore w l₁ := by
    let δ := min (-a / 2) (w kMax / (2 * (n : ℝ) * (2 * wMax + 1) ^ 2))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    let l₁ := a + δ
    have hl₁_neg : l₁ < 0 := by
      have hδ_le_half : δ ≤ -a / 2 := min_le_left _ _
      dsimp [l₁]; linarith
    have hl₁_mem : l₁ ∈ Set.Ioo a b := ⟨by dsimp [l₁]; linarith, by linarith⟩
    refine ⟨l₁, hl₁_mem, ?_⟩
    simp only [elScore_def]
    refine mul_pos (inv_pos.mpr hn_pos) ?_
    have hsplit : ∑ i : Fin n, w i / (1 + l₁ * w i) =
        w kMax / (1 + l₁ * w kMax) + ∑ i ∈ Finset.univ.erase kMax, w i / (1 + l₁ * w i) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kMax)).symm
    rw [hsplit]
    have hterm_kMax : (n : ℝ) * (2 * wMax + 1) < w kMax / (1 + l₁ * w kMax) := by
      have hd := hden_pos l₁ hl₁_mem kMax
      rw [lt_div_iff₀ hd]
      have h1 : 1 + l₁ * w kMax = δ * wMax := by
        dsimp [l₁, a, wMax]
        rw [hkMax_eq]
        field_simp [hkMax_pos.ne']
        ring
      rw [h1]
      have hδ_le : δ ≤ w kMax / (2 * (n : ℝ) * (2 * wMax + 1) ^ 2) := min_le_right _ _
      have hmul : δ * wMax ≤ w kMax / (2 * (n : ℝ) * (2 * wMax + 1) ^ 2) * wMax :=
        mul_le_mul_of_nonneg_right hδ_le hwMax_pos.le
      have hpos_den : 0 < 2 * (n : ℝ) * (2 * wMax + 1) ^ 2 := by positivity
      have h2 : w kMax / (2 * (n : ℝ) * (2 * wMax + 1) ^ 2) * wMax *
          ((n : ℝ) * (2 * wMax + 1)) < w kMax := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hpos_den]
        have hlt : wMax * ((n : ℝ) * (2 * wMax + 1)) < 2 * (n : ℝ) * (2 * wMax + 1) ^ 2 := by
          nlinarith [sq_nonneg (2 * wMax + 1)]
        have hmul_lt := mul_lt_mul_of_pos_left hlt hkMax_pos
        linarith [mul_assoc (w kMax) wMax ((n : ℝ) * (2 * wMax + 1))]
      nlinarith
    have hrest : -((n : ℝ) * (2 * wMax + 1)) ≤
        ∑ i ∈ Finset.univ.erase kMax, w i / (1 + l₁ * w i) := by
      have h_each : ∀ i ∈ Finset.univ.erase kMax, -(2 * wMax + 1) ≤ w i / (1 + l₁ * w i) := by
        intro i _
        have hd := hden_pos l₁ hl₁_mem i
        rw [le_div_iff₀ hd]
        rcases le_total 0 (w i) with hwi | hwi
        · nlinarith
        · have hl₁_le_half : l₁ ≤ a / 2 := by
            have := min_le_left (-a / 2) (w kMax / (2 * (n : ℝ) * (2 * wMax + 1) ^ 2))
            dsimp [l₁]; linarith
          have hcoef : 1 ≤ (-2 * wMax) * l₁ := by
            have hmul_le : (-2 * wMax) * (a / 2) ≤ (-2 * wMax) * l₁ :=
              mul_le_mul_of_nonpos_left hl₁_le_half (by linarith)
            have hid : (-2 * wMax) * (a / 2) = 1 := by
              dsimp [a]; field_simp [hwMax_pos.ne']
            linarith
          have hw_prod : (-2 * wMax * l₁) * w i ≤ 1 * w i :=
            mul_le_mul_of_nonpos_right hcoef hwi
          nlinarith
      calc -((n : ℝ) * (2 * wMax + 1))
            ≤ -(((Finset.univ.erase kMax).card : ℝ) * (2 * wMax + 1)) := by
              have hcard : ((Finset.univ.erase kMax).card : ℝ) ≤ n := by
                exact_mod_cast (Finset.card_erase_le.trans (by simp))
              nlinarith
        _ = ∑ _ ∈ Finset.univ.erase kMax, -(2 * wMax + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ _ := Finset.sum_le_sum h_each
    linarith
  have hex_neg : ∃ l₂ ∈ Set.Ioo a b, elScore w l₂ < 0 := by
    let δ := min (b / 2) ((-w kMin) / (2 * (n : ℝ) * (2 * wMinNeg + 1) ^ 2))
    have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
    let l₂ := b - δ
    have hl₂_pos : 0 < l₂ := by
      have hδ_le_half : δ ≤ b / 2 := min_le_left _ _
      dsimp [l₂]; linarith
    have hl₂_mem : l₂ ∈ Set.Ioo a b := ⟨by linarith, by dsimp [l₂]; linarith⟩
    refine ⟨l₂, hl₂_mem, ?_⟩
    simp only [elScore_def]
    refine mul_neg_of_pos_of_neg (inv_pos.mpr hn_pos) ?_
    have hsplit : ∑ i : Fin n, w i / (1 + l₂ * w i) =
        w kMin / (1 + l₂ * w kMin) + ∑ i ∈ Finset.univ.erase kMin, w i / (1 + l₂ * w i) :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ kMin)).symm
    rw [hsplit]
    have hterm_kMin : w kMin / (1 + l₂ * w kMin) < -((n : ℝ) * (2 * wMinNeg + 1)) := by
      have hd := hden_pos l₂ hl₂_mem kMin
      rw [div_lt_iff₀ hd]
      have h1 : 1 + l₂ * w kMin = δ * wMinNeg := by
        dsimp [l₂, b]
        have hwk : w kMin = -wMinNeg := by linarith [hkMin_eq]
        rw [hwk]
        field_simp [hwMinNeg_pos.ne']
        ring
      rw [h1]
      have hδ_le : δ ≤ (-w kMin) / (2 * (n : ℝ) * (2 * wMinNeg + 1) ^ 2) := min_le_right _ _
      have hmul : δ * wMinNeg ≤ (-w kMin) / (2 * (n : ℝ) * (2 * wMinNeg + 1) ^ 2) * wMinNeg :=
        mul_le_mul_of_nonneg_right hδ_le hwMinNeg_pos.le
      have hpos_den : 0 < 2 * (n : ℝ) * (2 * wMinNeg + 1) ^ 2 := by positivity
      have h2 : (-w kMin) / (2 * (n : ℝ) * (2 * wMinNeg + 1) ^ 2) * wMinNeg *
          ((n : ℝ) * (2 * wMinNeg + 1)) < -w kMin := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hpos_den, mul_assoc (-w kMin)]
        have hlt : wMinNeg * ((n : ℝ) * (2 * wMinNeg + 1)) <
            2 * (n : ℝ) * (2 * wMinNeg + 1) ^ 2 := by
          nlinarith [sq_nonneg (2 * wMinNeg + 1)]
        exact mul_lt_mul_of_pos_left hlt (by linarith)
      nlinarith
    have hrest : ∑ i ∈ Finset.univ.erase kMin, w i / (1 + l₂ * w i) ≤
        (n : ℝ) * (2 * wMinNeg + 1) := by
      have h_each : ∀ i ∈ Finset.univ.erase kMin, w i / (1 + l₂ * w i) ≤ 2 * wMinNeg + 1 := by
        intro i _
        have hd := hden_pos l₂ hl₂_mem i
        rw [div_le_iff₀ hd]
        rcases le_total (w i) 0 with hwi | hwi
        · nlinarith
        · have hl₂_ge_half : b / 2 ≤ l₂ := by
            have := min_le_left (b / 2) ((-w kMin) / (2 * (n : ℝ) * (2 * wMinNeg + 1) ^ 2))
            dsimp [l₂]; linarith
          have hcoef : 1 ≤ (2 * wMinNeg) * l₂ := by
            have hmul_le : (2 * wMinNeg) * (b / 2) ≤ (2 * wMinNeg) * l₂ :=
              mul_le_mul_of_nonneg_left hl₂_ge_half (by positivity)
            have hid : (2 * wMinNeg) * (b / 2) = 1 := by
              dsimp [b]; field_simp [hwMinNeg_pos.ne']
            linarith
          have hw_prod : 1 * w i ≤ (2 * wMinNeg * l₂) * w i :=
            mul_le_mul_of_nonneg_right hcoef hwi
          nlinarith
      calc ∑ i ∈ Finset.univ.erase kMin, w i / (1 + l₂ * w i)
            ≤ ∑ _ ∈ Finset.univ.erase kMin, (2 * wMinNeg + 1) := Finset.sum_le_sum h_each
        _ = ((Finset.univ.erase kMin).card : ℝ) * (2 * wMinNeg + 1) := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * (2 * wMinNeg + 1) := by
              have hcard : ((Finset.univ.erase kMin).card : ℝ) ≤ n := by
                exact_mod_cast (Finset.card_erase_le.trans (by simp))
              nlinarith
    linarith
  obtain ⟨l₁, hl₁, hpos1⟩ := hex_pos
  obtain ⟨l₂, hl₂, hneg2⟩ := hex_neg
  have hl₁_lt_l₂ : l₁ < l₂ := by
    by_contra! hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · linarith [hanti hl₂ hl₁ hgt]
  have hsub : Set.Icc l₁ l₂ ⊆ Set.Ioo a b :=
    fun x hx ↦ ⟨hl₁.1.trans_le hx.1, hx.2.trans_lt hl₂.2⟩
  obtain ⟨lam, hlam_icc, hlam_eq⟩ := intermediate_value_Icc' hl₁_lt_l₂.le
    (hcont.mono hsub) ⟨hneg2.le, hpos1.le⟩
  refine ⟨lam, ⟨hden_pos lam (hsub hlam_icc), hlam_eq⟩, ?_⟩
  intro lam' ⟨hden', hscore'⟩
  by_contra! hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hanti_pair : elScore w lam' > elScore w lam := by
      simp only [elScore_def]
      refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hn_pos)
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
      · rw [div_le_div_iff₀ (hden_pos lam (hsub hlam_icc) i) (hden' i)]
        nlinarith [sq_nonneg (w i)]
      · rw [div_lt_div_iff₀ (hden_pos lam (hsub hlam_icc) i₀) (hden' i₀)]
        have hw2 : 0 < (w i₀) ^ 2 := sq_pos_of_ne_zero hi₀.ne
        nlinarith
    linarith
  · have hanti_pair : elScore w lam > elScore w lam' := by
      simp only [elScore_def]
      refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hn_pos)
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
      · rw [div_le_div_iff₀ (hden' i) (hden_pos lam (hsub hlam_icc) i)]
        nlinarith [sq_nonneg (w i)]
      · rw [div_lt_div_iff₀ (hden' i₀) (hden_pos lam (hsub hlam_icc) i₀)]
        have hw2 : 0 < (w i₀) ^ 2 := sq_pos_of_ne_zero hi₀.ne
        nlinarith
    linarith

/-- The unique Lagrange multiplier solving `elScore w lam = 0` when `HasInteriorZero w` (defaulting
to `0` otherwise). -/
def elMultiplier {n : ℕ} (w : Fin n → ℝ) : ℝ :=
  by
    classical
    exact if hw : HasInteriorZero w then Classical.choose (existsUnique_elMultiplier hw) else 0

lemma elMultiplier_pos_denom {n : ℕ} {w : Fin n → ℝ} (hw : HasInteriorZero w) (i : Fin n) :
    0 < 1 + elMultiplier w * w i := by
  classical
  simp only [elMultiplier, dite_eq_left hw]
  exact (Classical.choose_spec (existsUnique_elMultiplier hw)).1.1 i

lemma elScore_elMultiplier {n : ℕ} {w : Fin n → ℝ} (hw : HasInteriorZero w) :
    elScore w (elMultiplier w) = 0 := by
  classical
  simp only [elMultiplier, dite_eq_left hw]
  exact (Classical.choose_spec (existsUnique_elMultiplier hw)).1.2

lemma elMultiplier_unique {n : ℕ} {w : Fin n → ℝ} (hw : HasInteriorZero w) {lam : ℝ}
    (hden : ∀ i, 0 < 1 + lam * w i) (hscore : elScore w lam = 0) :
    lam = elMultiplier w := by
  classical
  simp only [elMultiplier, dite_eq_left hw]
  exact (Classical.choose_spec (existsUnique_elMultiplier hw)).2 lam ⟨hden, hscore⟩

/-- **Primal-dual empirical likelihood identity**: under `HasInteriorZero w`,
`elLogRatio w = 2 * ∑ i, Real.log (1 + elMultiplier w * w i)`. -/
theorem elLogRatio_eq_two_sum_log {n : ℕ} {w : Fin n → ℝ} (hw : HasInteriorZero w) :
    elLogRatio w = 2 * ∑ i, Real.log (1 + elMultiplier w * w i) := by
  have ⟨⟨i₀, _⟩, _⟩ := hw
  have hn_ne : n ≠ 0 := (Fin.pos i₀).ne'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn_ne)
  let lam := elMultiplier w
  have hden : ∀ i, 0 < 1 + lam * w i := elMultiplier_pos_denom hw
  have hscore := elScore_elMultiplier hw
  have hsum_w : ∑ i : Fin n, w i / (1 + lam * w i) = 0 := by
    rw [elScore_def] at hscore
    exact (mul_eq_zero.mp hscore).resolve_left (inv_ne_zero hn_pos.ne')
  let pStar : Fin n → ℝ := fun i ↦ ((n : ℝ) * (1 + lam * w i))⁻¹
  have hpStar_mem : pStar ∈ elFeasible w := by
    refine ⟨⟨fun i ↦ inv_nonneg.mpr (mul_nonneg hn_pos.le (hden i).le), ?_⟩, ?_⟩
    · have hid (i : Fin n) : ((n : ℝ) * (1 + lam * w i))⁻¹ =
          ((n : ℝ)⁻¹) * (1 - lam * (w i / (1 + lam * w i))) := by
        field_simp [hn_pos.ne', (hden i).ne']
        ring
      simp_rw [pStar, hid, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_w]
      ring_nf
      rw [mul_inv_cancel₀ hn_pos.ne']
    · have hid (i : Fin n) : pStar i * w i = ((n : ℝ)⁻¹) * (w i / (1 + lam * w i)) := by
        dsimp [pStar]; field_simp [hn_pos.ne', (hden i).ne']
      simp_rw [hid, ← Finset.mul_sum, hsum_w, mul_zero]
  have hval_pStar : ∏ i : Fin n, ((n : ℝ) * pStar i) =
      (∏ i : Fin n, (1 + lam * w i))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp [pStar]
    field_simp [hn_pos.ne', (hden i).ne']
  have hratio_eq : elRatio w = (∏ i : Fin n, (1 + lam * w i))⁻¹ := by
    rw [elRatio_def]
    refine le_antisymm ?_
      (le_csSup ⟨1, by rintro _ ⟨p, hp, rfl⟩; exact prod_scaled_le_one_of_mem_elFeasible hp⟩
        ⟨pStar, hpStar_mem, hval_pStar⟩)
    refine csSup_le ⟨_, ⟨pStar, hpStar_mem, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    have hprod_le : ∏ i : Fin n, ((n : ℝ) * p i * (1 + lam * w i)) ≤ 1 := by
      let q : Fin n → ℝ := fun i ↦ p i * (1 + lam * w i)
      have hq : q ∈ elSimplex n := by
        refine ⟨fun i ↦ mul_nonneg (hp.1.1 i) (hden i).le, ?_⟩
        have hsum_q : ∑ i : Fin n, q i =
            (∑ i : Fin n, p i) + lam * ∑ i : Fin n, p i * w i := by
          calc ∑ i : Fin n, q i
                = ∑ i : Fin n, (p i + lam * (p i * w i)) :=
                  Finset.sum_congr rfl fun i _ ↦ by dsimp [q]; ring
            _ = (∑ i : Fin n, p i) + ∑ i : Fin n, lam * (p i * w i) := Finset.sum_add_distrib
            _ = (∑ i : Fin n, p i) + lam * ∑ i : Fin n, p i * w i := by rw [← Finset.mul_sum]
        rw [hsum_q, hp.1.2, hp.2, mul_zero, add_zero]
      exact (prod_scaled_le_one_of_mem_elSimplex hq).trans_eq'
        (Finset.prod_congr rfl fun i _ ↦ by dsimp [q]; ring)
    rw [Finset.prod_mul_distrib] at hprod_le
    have hpos_prod : 0 < ∏ i : Fin n, (1 + lam * w i) := Finset.prod_pos fun i _ ↦ hden i
    calc ∏ i : Fin n, ((n : ℝ) * p i)
          = (∏ i : Fin n, ((n : ℝ) * p i)) * (∏ i : Fin n, (1 + lam * w i)) *
              (∏ i : Fin n, (1 + lam * w i))⁻¹ := by
            field_simp [hpos_prod.ne']
      _ ≤ 1 * (∏ i : Fin n, (1 + lam * w i))⁻¹ :=
            mul_le_mul_of_nonneg_right hprod_le (inv_nonneg.mpr hpos_prod.le)
      _ = (∏ i : Fin n, (1 + lam * w i))⁻¹ := one_mul _
  rw [elLogRatio_def, hratio_eq, Real.log_inv,
    Real.log_prod fun i _ ↦ (hden i).ne']
  dsimp [lam]
  ring

end PrimalDual

/-! ### 2. Asymptotic Wilks Expansion for Empirical Log-Likelihood Ratios -/

section AsymptoticWilks

private lemma inv_one_add_sub_one_sub {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |1 / (1 + u) - (1 - u)| ≤ 2 * u ^ 2 := by
  have h1 : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hid : 1 / (1 + u) - (1 - u) = u ^ 2 / (1 + u) := by
    field_simp [(by linarith : 1 + u ≠ 0)]
    ring
  rw [hid, abs_div, abs_sq, abs_of_pos (by linarith)]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [sq_nonneg u]

private lemma log_one_add_sub_quadratic {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 := by
  have h1 : 1 / 2 ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have hup : Real.log (1 + u) ≤ u - u ^ 2 / 2 + |u| ^ 3 := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      have hderiv : ∀ x ∈ Set.Icc 0 u,
          HasDerivAt (fun t ↦ (t - t ^ 2 / 2 + t ^ 3) - Real.log (1 + t))
            (x ^ 2 * (3 * x + 2) / (1 + x)) x := by
        intro x hx
        have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
        have hd := (((hasDerivAt_id x).sub (((hasDerivAt_pow 2 x).div_const 2))).add
          (hasDerivAt_pow 3 x)).sub
            ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1))
        refine hd.congr_deriv ?_
        push_cast; field_simp [hx1]; ring
      have hmono : MonotoneOn (fun t ↦ (t - t ^ 2 / 2 + t ^ 3) - Real.log (1 + t))
          (Set.Icc 0 u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
        · refine (by fun_prop : ContinuousOn (fun t : ℝ ↦ t - t ^ 2 / 2 + t ^ 3) (Set.Icc 0 u)).sub
            (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
              fun x hx ↦ ?_)
          exact (by linarith [hx.1] : 0 < 1 + x).ne'
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
          have hx1 : 0 < 1 + x := by linarith [hx.1]
          have hx2 : 0 ≤ 3 * x + 2 := by linarith [hx.1]
          exact div_nonneg (mul_nonneg (sq_nonneg x) hx2) hx1.le
      have hge := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
      simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div] at hge
      linarith
    · rw [abs_of_nonpos hu0]
      have hderiv : ∀ x ∈ Set.Icc u 0,
          HasDerivAt (fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 - t ^ 3))
            (x ^ 2 * (3 * x + 4) / (1 + x)) x := by
        intro x hx
        have hx1 : 1 + x ≠ 0 := by linarith [hx.1, (abs_le.mp hu).1]
        have hd := ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1)).sub
          (((hasDerivAt_id x).sub (((hasDerivAt_pow 2 x).div_const 2))).sub
            (hasDerivAt_pow 3 x))
        refine hd.congr_deriv ?_
        push_cast; field_simp [hx1]; ring
      have hmono : MonotoneOn (fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 - t ^ 3))
          (Set.Icc u 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc u 0) ?_ ?_ ?_
        · refine (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            fun x hx ↦ ?_).sub (by fun_prop)
          dsimp only [Pi.add_apply, id_eq]
          exact ne_of_gt (by linarith [hx.1, (abs_le.mp hu).1])
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
          have hx1 : 0 < 1 + x := by linarith [hx.1, (abs_le.mp hu).1]
          have hx2 : 0 ≤ 3 * x + 4 := by linarith [hx.1, (abs_le.mp hu).1]
          exact div_nonneg (mul_nonneg (sq_nonneg x) hx2) hx1.le
      have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
      simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div] at hle
      have hcube : (-u) ^ 3 = -u ^ 3 := by ring
      rw [hcube]
      linarith
  have hlow : u - u ^ 2 / 2 - |u| ^ 3 ≤ Real.log (1 + u) := by
    rcases le_total 0 u with hu0 | hu0
    · rw [abs_of_nonneg hu0]
      have hderiv : ∀ x ∈ Set.Icc 0 u,
          HasDerivAt (fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 - t ^ 3))
            (x ^ 2 * (3 * x + 4) / (1 + x)) x := by
        intro x hx
        have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
        have hd := ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1)).sub
          (((hasDerivAt_id x).sub (((hasDerivAt_pow 2 x).div_const 2))).sub
            (hasDerivAt_pow 3 x))
        refine hd.congr_deriv ?_
        push_cast; field_simp [hx1]; ring
      have hmono : MonotoneOn (fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2 - t ^ 3))
          (Set.Icc 0 u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) ?_ ?_ ?_
        · refine (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            fun x hx ↦ ?_).sub (by fun_prop)
          dsimp only [Pi.add_apply, id_eq]
          exact ne_of_gt (by linarith [hx.1])
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
          have hx1 : 0 < 1 + x := by linarith [hx.1]
          have hx2 : 0 ≤ 3 * x + 4 := by linarith [hx.1]
          exact div_nonneg (mul_nonneg (sq_nonneg x) hx2) hx1.le
      have hge := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
      simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div] at hge
      linarith
    · rw [abs_of_nonpos hu0]
      have hderiv : ∀ x ∈ Set.Icc u 0,
          HasDerivAt (fun t ↦ (t - t ^ 2 / 2 + t ^ 3) - Real.log (1 + t))
            (x ^ 2 * (3 * x + 2) / (1 + x)) x := by
        intro x hx
        have hx1 : 1 + x ≠ 0 := by linarith [hx.1, (abs_le.mp hu).1]
        have hd := (((hasDerivAt_id x).sub (((hasDerivAt_pow 2 x).div_const 2))).add
          (hasDerivAt_pow 3 x)).sub
            ((Real.hasDerivAt_log hx1).comp x ((hasDerivAt_id x).const_add 1))
        refine hd.congr_deriv ?_
        push_cast; field_simp [hx1]; ring
      have hmono : MonotoneOn (fun t ↦ (t - t ^ 2 / 2 + t ^ 3) - Real.log (1 + t))
          (Set.Icc u 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc u 0) ?_ ?_ ?_
        · refine (by fun_prop : ContinuousOn (fun t : ℝ ↦ t - t ^ 2 / 2 + t ^ 3) (Set.Icc u 0)).sub
            (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
              fun x hx ↦ ?_)
          have hx1 : 0 < 1 + x := by linarith [hx.1, (abs_le.mp hu).1]
          exact hx1.ne'
        · intro x hx
          rw [interior_Icc] at hx
          exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
          have hx1 : 0 < 1 + x := by linarith [hx.1, (abs_le.mp hu).1]
          have hx2 : 0 ≤ 3 * x + 2 := by linarith [hx.1, (abs_le.mp hu).1]
          exact div_nonneg (mul_nonneg (sq_nonneg x) hx2) hx1.le
      have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
      simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div] at hle
      have hcube : (-u) ^ 3 = -u ^ 3 := by ring
      rw [hcube]
      linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Deterministic Wilks quadratic approximation: if `n ≥ 1`, `v̄ = n⁻¹ ∑ w_i`,
`s² = n⁻¹ ∑ w_i² ≥ sMin > 0`, `|v̄| ≤ B / √n`, and `max_i |w_i| ≤ δ_max * √n` with small `δ, δ_max`,
then `HasInteriorZero w` holds and `|elLogRatio w - n * v̄^2 / s²|` is explicitly bounded. -/
theorem deterministic_wilks_bound {n : ℕ} (hn : 1 ≤ n) {w : Fin n → ℝ}
    {sMin B δ δ_max : ℝ} (hsMin : 0 < sMin) (hB : 0 ≤ B)
    (hδ_pos : 0 < δ) (hδ_max_pos : 0 < δ_max) (hδ_max_le : δ_max ≤ δ)
    (hs2 : sMin ≤ ((n : ℝ)⁻¹) * ∑ i, (w i) ^ 2)
    (hmean : |((n : ℝ)⁻¹) * ∑ i, w i| ≤ B / √(n : ℝ))
    (hmax : ∀ i, |w i| ≤ δ_max * √(n : ℝ))
    (hsmall : (B / sMin + δ) * δ ≤ 1 / 4)
    (hsmall2 : 2 * (B / sMin + δ) ^ 2 * δ_max < δ) :
    HasInteriorZero w ∧
      |elLogRatio w - (n : ℝ) * (((n : ℝ)⁻¹) * ∑ i, w i) ^ 2 /
        (((n : ℝ)⁻¹) * ∑ i, (w i) ^ 2)| ≤
        2 * (B / sMin + δ) ^ 3 * (((n : ℝ)⁻¹) * ∑ i, (w i) ^ 2) * δ +
          (((n : ℝ)⁻¹) * ∑ i, (w i) ^ 2) * δ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let vbar := ((n : ℝ)⁻¹) * ∑ i, w i
  let s2 := ((n : ℝ)⁻¹) * ∑ i, (w i) ^ 2
  have hs2_pos : 0 < s2 := hsMin.trans_le hs2
  have hscore_approx : ∀ lam : ℝ, (∀ i, |lam * w i| ≤ 1 / 2) →
      |elScore w lam - (vbar - lam * s2)| ≤ 2 * lam ^ 2 * (δ_max * √(n : ℝ)) * s2 := by
    intro lam hlam
    have hdiff : elScore w lam - (vbar - lam * s2) =
        ((n : ℝ)⁻¹) * ∑ i : Fin n, w i * (1 / (1 + lam * w i) - (1 - lam * w i)) := by
      simp only [elScore_def, vbar, s2]
      have hsub : ∑ i : Fin n, w i / (1 + lam * w i) -
          (∑ i : Fin n, w i - lam * ∑ i : Fin n, (w i) ^ 2) =
          ∑ i : Fin n, w i * (1 / (1 + lam * w i) - (1 - lam * w i)) := by
        calc ∑ i : Fin n, w i / (1 + lam * w i) -
              (∑ i : Fin n, w i - lam * ∑ i : Fin n, (w i) ^ 2)
            = ∑ i : Fin n, w i / (1 + lam * w i) -
                (∑ i : Fin n, w i - ∑ i : Fin n, lam * (w i) ^ 2) := by
              rw [← Finset.mul_sum]
          _ = ∑ i : Fin n, w i / (1 + lam * w i) -
                ∑ i : Fin n, (w i - lam * (w i) ^ 2) := by
              rw [← Finset.sum_sub_distrib]
          _ = ∑ i : Fin n, (w i / (1 + lam * w i) - (w i - lam * (w i) ^ 2)) := by
              rw [← Finset.sum_sub_distrib]
          _ = ∑ i : Fin n, w i * (1 / (1 + lam * w i) - (1 - lam * w i)) :=
              Finset.sum_congr rfl fun i _ ↦ by ring
      calc ((n : ℝ)⁻¹) * ∑ i : Fin n, w i / (1 + lam * w i) -
            (((n : ℝ)⁻¹) * ∑ i : Fin n, w i - lam * (((n : ℝ)⁻¹) * ∑ i : Fin n, (w i) ^ 2))
          = ((n : ℝ)⁻¹) * (∑ i : Fin n, w i / (1 + lam * w i) -
              (∑ i : Fin n, w i - lam * ∑ i : Fin n, (w i) ^ 2)) := by ring
        _ = ((n : ℝ)⁻¹) * ∑ i : Fin n, w i * (1 / (1 + lam * w i) - (1 - lam * w i)) := by
              rw [hsub]
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    calc ((n : ℝ)⁻¹) * |∑ i : Fin n, w i * (1 / (1 + lam * w i) - (1 - lam * w i))|
          ≤ ((n : ℝ)⁻¹) * ∑ i : Fin n, |w i * (1 / (1 + lam * w i) - (1 - lam * w i))| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hn_pos.le)
      _ ≤ ((n : ℝ)⁻¹) * ∑ i : Fin n, |w i| * (2 * (lam * w i) ^ 2) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left (inv_one_add_sub_one_sub (hlam i)) (abs_nonneg _)
      _ ≤ ((n : ℝ)⁻¹) * ∑ i : Fin n, (δ_max * √(n : ℝ)) * (2 * lam ^ 2 * (w i) ^ 2) := by
            refine mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hn_pos.le)
            have : 2 * (lam * w i) ^ 2 = 2 * lam ^ 2 * (w i) ^ 2 := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (hmax i) (by positivity)
      _ = 2 * lam ^ 2 * (δ_max * √(n : ℝ)) * s2 := by
            simp only [s2, ← Finset.mul_sum]; ring
  let lam0 := vbar / s2
  let eta := δ / √(n : ℝ)
  have heta_pos : 0 < eta := div_pos hδ_pos hsqn_pos
  have hlam0_abs : |lam0| ≤ (B / sMin) / √(n : ℝ) := by
    rw [abs_div, abs_of_pos hs2_pos]
    calc |vbar| / s2 ≤ (B / √(n : ℝ)) / sMin := div_le_div₀ (by positivity) hmean hsMin hs2
      _ = (B / sMin) / √(n : ℝ) := by ring
  have hlam_abs_near : ∀ lam : ℝ, |lam - lam0| ≤ eta → |lam| ≤ (B / sMin + δ) / √(n : ℝ) := by
    intro lam hlam
    have h1 : |lam| ≤ |lam0| + |lam - lam0| := by simpa using abs_add_le lam0 (lam - lam0)
    dsimp [eta] at hlam
    linarith [add_div (B / sMin) δ (√(n : ℝ))]
  have hbound_near : ∀ lam : ℝ, |lam - lam0| ≤ eta → ∀ i : Fin n, |lam * w i| ≤ 1 / 2 := by
    intro lam hlam i
    rw [abs_mul]
    calc |lam| * |w i| ≤ ((B / sMin + δ) / √(n : ℝ)) * (δ_max * √(n : ℝ)) :=
          mul_le_mul (hlam_abs_near lam hlam) (hmax i) (abs_nonneg _) (by positivity)
      _ = (B / sMin + δ) * δ_max := by field_simp [hsqn_pos.ne']
      _ ≤ (B / sMin + δ) * δ := mul_le_mul_of_nonneg_left hδ_max_le (by positivity)
      _ ≤ 1 / 4 := hsmall
      _ ≤ 1 / 2 := by norm_num
  have hrem_near : ∀ lam : ℝ, |lam - lam0| ≤ eta →
      2 * lam ^ 2 * (δ_max * √(n : ℝ)) * s2 < eta * s2 := by
    intro lam hlam
    have hlam_sq : lam ^ 2 ≤ ((B / sMin + δ) / √(n : ℝ)) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hlam_abs_near lam hlam) 2
    have hsq_n : √(n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
    calc 2 * lam ^ 2 * (δ_max * √(n : ℝ)) * s2
          ≤ 2 * (((B / sMin + δ) / √(n : ℝ)) ^ 2) * (δ_max * √(n : ℝ)) * s2 := by gcongr
      _ = (2 * (B / sMin + δ) ^ 2 * δ_max) * (1 / √(n : ℝ)) * s2 := by
            rw [div_pow, hsq_n]
            field_simp [hsqn_pos.ne', hn_pos.ne']
            exact hsq_n
      _ < δ * (1 / √(n : ℝ)) * s2 :=
            mul_lt_mul_of_pos_right
              (mul_lt_mul_of_pos_right hsmall2 (one_div_pos.mpr hsqn_pos)) hs2_pos
      _ = eta * s2 := by dsimp [eta]; ring
  let lamPlus := lam0 + eta
  let lamMinus := lam0 - eta
  have hplus_near : |lamPlus - lam0| ≤ eta := by
    simp [lamPlus, abs_of_pos heta_pos]
  have hminus_near : |lamMinus - lam0| ≤ eta := by
    simp [lamMinus, abs_neg, abs_of_pos heta_pos]
  have hscore_plus_neg : elScore w lamPlus < 0 := by
    have h1 := (abs_le.mp (hscore_approx lamPlus (hbound_near lamPlus hplus_near))).2
    have h2 := hrem_near lamPlus hplus_near
    have h3 : vbar - lamPlus * s2 = -eta * s2 := by
      dsimp [lamPlus, lam0]
      field_simp [hs2_pos.ne']
      ring
    linarith
  have hscore_minus_pos : 0 < elScore w lamMinus := by
    have h1 := (abs_le.mp (hscore_approx lamMinus (hbound_near lamMinus hminus_near))).1
    have h2 := hrem_near lamMinus hminus_near
    have h3 : vbar - lamMinus * s2 = eta * s2 := by
      dsimp [lamMinus, lam0]
      field_simp [hs2_pos.ne']
      ring
    linarith
  have hw_int : HasInteriorZero w := by
    refine ⟨?_, ?_⟩
    · by_contra! hnonneg
      have hge : 0 ≤ elScore w lamPlus := by
        simp only [elScore_def]
        refine mul_nonneg (inv_nonneg.mpr hn_pos.le) (Finset.sum_nonneg fun i _ ↦ ?_)
        have hd := hbound_near lamPlus hplus_near i
        exact div_nonneg (hnonneg i) (by linarith [(abs_le.mp hd).1])
      linarith
    · by_contra! hnonpos
      have hle : elScore w lamMinus ≤ 0 := by
        simp only [elScore_def]
        refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hn_pos.le)
          (Finset.sum_nonpos fun i _ ↦ ?_)
        have hd := hbound_near lamMinus hminus_near i
        exact div_nonpos_of_nonpos_of_nonneg (hnonpos i) (by linarith [(abs_le.mp hd).1])
      linarith
  have hcont : ContinuousOn (elScore w) (Set.Icc lamMinus lamPlus) := by
    refine continuousOn_const.mul ?_
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simp [continuousOn_const]
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      refine (continuousOn_const.div
        (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
        fun lam hlam ↦ ?_).add ih
      have hnear : |lam - lam0| ≤ eta :=
        abs_le.mpr ⟨by linarith [hlam.1], by linarith [hlam.2]⟩
      have hd := (abs_le.mp (hbound_near lam hnear i)).1
      intro h0
      dsimp only [Pi.add_apply, Pi.mul_apply, id_eq] at h0
      linarith
  obtain ⟨lamStar, hlamStar_icc, hlamStar_eq⟩ := intermediate_value_Icc'
    (by linarith : lamMinus ≤ lamPlus) hcont ⟨hscore_plus_neg.le, hscore_minus_pos.le⟩
  have hlamStar_near : |lamStar - lam0| ≤ eta :=
    abs_le.mpr ⟨by linarith [hlamStar_icc.1], by linarith [hlamStar_icc.2]⟩
  have hlamStar_uniq : lamStar = elMultiplier w :=
    elMultiplier_unique hw_int
      (fun i ↦ by linarith [(abs_le.mp (hbound_near lamStar hlamStar_near i)).1]) hlamStar_eq
  refine ⟨hw_int, ?_⟩
  rw [elLogRatio_eq_two_sum_log hw_int, ← hlamStar_uniq]
  have hquad_alg : 2 * n * lamStar * vbar - n * lamStar ^ 2 * s2 -
      (n : ℝ) * vbar ^ 2 / s2 = -((n : ℝ) * s2 * (lamStar - lam0) ^ 2) := by
    dsimp [lam0]
    field_simp [hs2_pos.ne']
    ring
  have hsplit_log : 2 * ∑ i : Fin n, Real.log (1 + lamStar * w i) -
      (n : ℝ) * vbar ^ 2 / s2 =
      2 * ∑ i : Fin n, (Real.log (1 + lamStar * w i) - (lamStar * w i - (lamStar * w i) ^ 2 / 2)) -
        (n : ℝ) * s2 * (lamStar - lam0) ^ 2 := by
    have hlin : 2 * ∑ i : Fin n, (lamStar * w i - (lamStar * w i) ^ 2 / 2) =
        2 * n * lamStar * vbar - n * lamStar ^ 2 * s2 := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, vbar, s2]
      have hsq_sum : ∑ i : Fin n, (lamStar * w i) ^ 2 / 2 =
          (lamStar ^ 2 / 2) * ∑ i : Fin n, (w i) ^ 2 := by
        simp_rw [mul_pow, div_eq_mul_inv, ← Finset.sum_mul, ← Finset.mul_sum]
        ring
      rw [hsq_sum]
      field_simp [hn_pos.ne']
    simp_rw [Finset.sum_sub_distrib] at hlin ⊢
    linarith [hquad_alg, hlin]
  rw [hsplit_log]
  have hlog_err : |2 * ∑ i : Fin n,
      (Real.log (1 + lamStar * w i) - (lamStar * w i - (lamStar * w i) ^ 2 / 2))| ≤
      2 * (B / sMin + δ) ^ 3 * s2 * δ := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hlam_abs := hlam_abs_near lamStar hlamStar_near
    have hlam_cube : |lamStar| ^ 3 ≤ ((B / sMin + δ) / √(n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hlam_abs 3
    calc 2 * |∑ i : Fin n, (Real.log (1 + lamStar * w i) -
            (lamStar * w i - (lamStar * w i) ^ 2 / 2))|
          ≤ 2 * ∑ i : Fin n, |Real.log (1 + lamStar * w i) -
            (lamStar * w i - (lamStar * w i) ^ 2 / 2)| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ i : Fin n, |lamStar * w i| ^ 3 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦
                log_one_add_sub_quadratic (hbound_near lamStar hlamStar_near i))
              (by norm_num)
      _ ≤ 2 * ∑ i : Fin n, |lamStar| ^ 3 * (δ_max * √(n : ℝ)) * (w i) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
            have : |lamStar * w i| ^ 3 = |lamStar| ^ 3 * |w i| * (w i) ^ 2 := by
              rw [abs_mul, mul_pow, show |w i| ^ 3 = |w i| * (w i) ^ 2 by rw [pow_succ', sq_abs]]
              ring
            rw [this]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hmax i) (pow_nonneg (abs_nonneg _) 3)) (sq_nonneg _)
      _ = 2 * |lamStar| ^ 3 * (δ_max * √(n : ℝ)) * (n : ℝ) * s2 := by
            simp only [s2, ← Finset.mul_sum]
            field_simp [hn_pos.ne']
      _ ≤ 2 * (((B / sMin + δ) / √(n : ℝ)) ^ 3) * (δ * √(n : ℝ)) * (n : ℝ) * s2 := by gcongr
      _ = 2 * (B / sMin + δ) ^ 3 * s2 * δ := by
            have hcube : (√(n : ℝ)) ^ 3 = (n : ℝ) * √(n : ℝ) := by
              rw [pow_succ, Real.sq_sqrt hn_pos.le]
            simp only [div_pow, hcube]
            field_simp [hsqn_pos.ne', hn_pos.ne']
  have hquad_err : |(n : ℝ) * s2 * (lamStar - lam0) ^ 2| ≤ s2 * δ ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hsq : (lamStar - lam0) ^ 2 ≤ eta ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hlamStar_near 2
    calc (n : ℝ) * s2 * (lamStar - lam0) ^ 2
          ≤ (n : ℝ) * s2 * eta ^ 2 := by gcongr
      _ = s2 * δ ^ 2 := by
            dsimp [eta]
            simp only [div_pow, Real.sq_sqrt hn_pos.le]
            field_simp [hn_pos.ne']
  exact (abs_sub _ _).trans (add_le_add hlog_err hquad_err)

/-- **Asymptotic Wilks theorem (scaled $\chi^2_1$ limit)**: if $W_n = (W_{n,1}, \dots, W_{n,n})$
satisfies $\sqrt{n}\,\overline{W}_n \xrightarrow{d} \mathcal{N}(0, \tau_1^2)$,
$n^{-1}\sum_{i=1}^n W_{n,i}^2 \xrightarrow{p} \tau_2^2$ ($\tau_1, \tau_2 > 0$), and
$n^{-1/2} \max_{1 \le i \le n} |W_{n,i}| \xrightarrow{p} 0$, then $-2 \log \mathcal{R}(W_n)$
converges in distribution to $(\tau_1^2 / \tau_2^2) \chi^2_1$. -/
theorem tendstoInDistribution_elLogRatio_scaled_chiSquared
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin n → ℝ}
    (hW_meas : ∀ n i, AEMeasurable (fun ω ↦ W n ω i) (P n))
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 < τ₁) (hτ₂ : 0 < τ₂)
    (hmean_clt :
      have : IsProbabilityMeasure (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) :=
        ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩
      TendstoInDistribution
        (fun (n : ℕ) (ω : Ω n) ↦ √(n : ℝ) * (((n : ℝ)⁻¹) * ∑ i, W n ω i))
        atTop (id : ℝ → ℝ) P ((gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) : Measure ℝ))
    (hvar_p : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (P n).real {ω | ε ≤ |((n : ℝ)⁻¹) * ∑ i, (W n ω i) ^ 2 - τ₂ ^ 2|}) atTop (𝓝 0))
    (hmax_p : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (P n).real {ω | ∃ i : Fin n, ε * √(n : ℝ) ≤ |W n ω i|}) atTop (𝓝 0)) :
    have : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution (fun n ω ↦ elLogRatio (W n ω))
      atTop (fun x : ℝ ↦ (τ₁ ^ 2 / τ₂ ^ 2) * x) P (chiSquaredMeasure 1) := by
  have : IsProbabilityMeasure (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩
  have : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have hlog_meas (n : ℕ) : AEMeasurable (fun ω ↦ elLogRatio (W n ω)) (P n) :=
    (measurable_elLogRatio n).comp_aemeasurable (aemeasurable_pi_iff.mpr (hW_meas n))
  let Z_n (n : ℕ) (ω : Ω n) : ℝ := √(n : ℝ) * (((n : ℝ)⁻¹) * ∑ i, W n ω i)
  let S2_n (n : ℕ) (ω : Ω n) : ℝ := ((n : ℝ)⁻¹) * ∑ i, (W n ω i) ^ 2
  have hZ_meas (n : ℕ) : AEMeasurable (Z_n n) (P n) :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hW_meas n i).const_mul _ |>.const_mul _
  have hS2_meas (n : ℕ) : AEMeasurable (S2_n n) (P n) :=
    (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hW_meas n i).pow_const 2).const_mul _
  have hsq_clt : TendstoInDistribution (fun n ω ↦ (Z_n n ω) ^ 2) atTop
      (fun x : ℝ ↦ x ^ 2) P (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) :=
    hmean_clt.continuous_comp (continuous_pow 2)
  have hratio_clt : TendstoInDistribution (fun n ω ↦ (Z_n n ω) ^ 2 / S2_n n ω) atTop
      (fun x : ℝ ↦ x ^ 2 / τ₂ ^ 2) P (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) :=
    hsq_clt.div_of_tendsto_measure_abs_sub_ge (sq_pos_of_pos hτ₂).ne' hS2_meas hvar_p
  have hlaw_eq : (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩).map (fun x : ℝ ↦ x ^ 2 / τ₂ ^ 2) =
      (chiSquaredMeasure 1).map (fun x : ℝ ↦ (τ₁ ^ 2 / τ₂ ^ 2) * x) := by
    have h1 : (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩).map (fun x : ℝ ↦ x ^ 2) =
        (chiSquaredMeasure 1).map (fun x : ℝ ↦ τ₁ ^ 2 * x) := by
      have hv : (NNReal.mk (τ₁ ^ 2) (sq_nonneg τ₁)) =
          NNReal.mk τ₁ hτ₁.le * NNReal.mk τ₁ hτ₁.le := by
        ext; simp; ring
      have hscale : (gaussianReal 0 1).map (fun x : ℝ ↦ τ₁ * x) =
          gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩ := by
        have h := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) τ₁
        rw [mul_zero, mul_one] at h
        exact (congrArg (gaussianReal 0) hv).symm ▸ h.map_eq
      rw [← hscale, Measure.map_map (by fun_prop) (by fun_prop), ← gaussianReal_map_sq,
        Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; funext x; simp only [Function.comp_apply]; ring
    have h2 : (fun x : ℝ ↦ x ^ 2 / τ₂ ^ 2) = (fun y : ℝ ↦ y / τ₂ ^ 2) ∘ (fun x : ℝ ↦ x ^ 2) := rfl
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop), h1,
      Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; funext x; simp only [Function.comp_apply]; ring
  have hpm_eq :
      (⟨(gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩).map (fun x : ℝ ↦ x ^ 2 / τ₂ ^ 2),
        by infer_instance⟩ : ProbabilityMeasure ℝ) =
      ⟨(chiSquaredMeasure 1).map (fun x : ℝ ↦ (τ₁ ^ 2 / τ₂ ^ 2) * x),
        by infer_instance⟩ :=
    Subtype.ext hlaw_eq
  have htarget : TendstoInDistribution (fun n ω ↦ (Z_n n ω) ^ 2 / S2_n n ω) atTop
      (fun x : ℝ ↦ (τ₁ ^ 2 / τ₂ ^ 2) * x) P (chiSquaredMeasure 1) :=
    ⟨hratio_clt.forall_aemeasurable, by fun_prop, hpm_eq ▸ hratio_clt.tendsto⟩
  refine tendstoInDistribution_of_tendsto_measure_dist_ge htarget hlog_meas fun ε hε ↦ ?_
  rw [Metric.tendsto_nhds]
  intro η hη
  let sMin := τ₂ ^ 2 / 2
  have hsMin : 0 < sMin := half_pos (sq_pos_of_pos hτ₂)
  have htight : ∃ B : ℝ, 0 < B ∧ ∀ᶠ n in atTop, (P n).real {ω | B < |Z_n n ω|} < η / 3 := by
    let G := cdf (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩)
    obtain ⟨B, hB_pos, hB_tail⟩ : ∃ B > 0,
        (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩).real (Set.Iic (-B)) +
          (1 - G B) < η / 6 := by
      have hbot := tendsto_cdf_atBot (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩)
      have htop := tendsto_cdf_atTop (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩)
      obtain ⟨u, hu⟩ := (hbot.eventually (gt_mem_nhds (by positivity : 0 < η / 18))).exists
      obtain ⟨v, hv⟩ := (htop.eventually (lt_mem_nhds (by linarith : 1 - η / 18 < 1))).exists
      let B := max (max (-u) v) 1
      refine ⟨B, by positivity, ?_⟩
      have h1 : (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩).real (Set.Iic (-B)) ≤ G u := by
        rw [← cdf_eq_real]
        exact monotone_cdf _ (by linarith [le_max_left (-u) v, le_max_left (max (-u) v) 1])
      have h2 : 1 - G B ≤ 1 - G v := by
        have := monotone_cdf (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩)
          (le_trans (le_max_right (-u) v) (le_max_left (max (-u) v) 1))
        linarith
      linarith
    refine ⟨B, hB_pos, ?_⟩
    have hv_ne : (⟨τ₁ ^ 2, sq_nonneg τ₁⟩ : ℝ≥0) ≠ 0 := by
      intro h; exact (sq_pos_of_pos hτ₁).ne' (congrArg NNReal.toReal h)
    have : IsProbabilityMeasure (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩
    have hcdf_conv := (tendstoInDistribution_iff_tendsto_sSup_abs_cdf_gaussianReal_sub
      hv_ne hZ_meas
      (HasLaw.id (μ := gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩))).mp hmean_clt
    filter_upwards [hcdf_conv.eventually (gt_mem_nhds (by positivity : 0 < η / 12))] with n hn
    have hbdd : BddAbove (Set.range fun x : ℝ ↦ |(P n).real {ω | Z_n n ω ≤ x} - G x|) := by
      refine ⟨2, ?_⟩
      rintro _ ⟨x, rfl⟩
      have h1 : 0 ≤ (P n).real {ω | Z_n n ω ≤ x} := measureReal_nonneg
      have h2 : (P n).real {ω | Z_n n ω ≤ x} ≤ 1 :=
        ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have h3 := cdf_nonneg (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) x
      have h4 := cdf_le_one (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩) x
      rw [abs_le]; constructor <;> linarith
    have hsup_lt : sSup (Set.range fun x : ℝ ↦
        |(P n).real {ω | Z_n n ω ≤ x} - G x|) < η / 12 := by
      have hnn : 0 ≤ sSup (Set.range fun x : ℝ ↦ |(P n).real {ω | Z_n n ω ≤ x} - G x|) :=
        Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg hnn] using hn
    have h_low : (P n).real {ω | Z_n n ω ≤ -B} ≤ G (-B) + η / 12 := by
      have h1 : (P n).real {ω | Z_n n ω ≤ -B} - G (-B) ≤
          sSup (Set.range fun x : ℝ ↦ |(P n).real {ω | Z_n n ω ≤ x} - G x|) :=
        (le_abs_self _).trans (le_csSup hbdd ⟨-B, rfl⟩)
      linarith
    have h_high : (P n).real {ω | B < Z_n n ω} ≤ 1 - G B + η / 12 := by
      have hcomp : {ω | B < Z_n n ω} = {ω | Z_n n ω ≤ B}ᶜ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le]
      have hmeas_le : NullMeasurableSet {ω | Z_n n ω ≤ B} (P n) :=
        nullMeasurableSet_le (hZ_meas n) aemeasurable_const
      have hsum_one : (P n).real {ω | Z_n n ω ≤ B} + (P n).real {ω | B < Z_n n ω} = 1 := by
        rw [hcomp, Measure.real, Measure.real, prob_compl_eq_one_sub₀ hmeas_le,
          ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
        ring
      have h1 : G B - (P n).real {ω | Z_n n ω ≤ B} ≤
          sSup (Set.range fun x : ℝ ↦ |(P n).real {ω | Z_n n ω ≤ x} - G x|) :=
        (neg_le_abs _).trans_eq' (by ring) |>.trans (le_csSup hbdd ⟨B, rfl⟩)
      linarith
    have hunion : {ω | B < |Z_n n ω|} ⊆ {ω | Z_n n ω ≤ -B} ∪ {ω | B < Z_n n ω} := by
      intro ω hω
      simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
      rcases lt_or_ge (Z_n n ω) 0 with hneg | hpos
      · left; rw [abs_of_neg hneg] at hω; linarith
      · right; rw [abs_of_nonneg hpos] at hω; exact hω
    have hG_neg : G (-B) = (gaussianReal 0 ⟨τ₁ ^ 2, sq_nonneg τ₁⟩).real (Set.Iic (-B)) :=
      cdf_eq_real _ _
    rw [hG_neg] at h_low
    calc (P n).real {ω | B < |Z_n n ω|}
          ≤ (P n).real ({ω | Z_n n ω ≤ -B} ∪ {ω | B < Z_n n ω}) := measureReal_mono hunion
      _ ≤ (P n).real {ω | Z_n n ω ≤ -B} + (P n).real {ω | B < Z_n n ω} :=
            measureReal_union_le _ _
      _ < η / 3 := by linarith
  obtain ⟨B, hB_pos, hB_ev⟩ := htight
  let sMax := τ₂ ^ 2 + sMin
  let C := B / sMin + 1
  have hC1 : 1 ≤ C := by dsimp [C]; linarith [div_nonneg hB_pos.le hsMin.le]
  let δ := min 1 (min (1 / (4 * C))
    (min (ε / (4 * C ^ 3 * sMax + 1)) (Real.sqrt (ε / (4 * sMax + 1)))))
  have hδ_pos : 0 < δ := by
    refine lt_min zero_lt_one (lt_min (by positivity)
      (lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))))
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hsmall : (B / sMin + δ) * δ ≤ 1 / 4 := by
    have h1 : B / sMin + δ ≤ C := by dsimp [C]; linarith
    have h2 : δ ≤ 1 / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
    calc (B / sMin + δ) * δ ≤ C * (1 / (4 * C)) :=
          mul_le_mul h1 h2 hδ_pos.le (by positivity)
      _ = 1 / 4 := by field_simp [(by positivity : C ≠ 0)]
  let δ_max := δ / (4 * C ^ 2)
  have hδ_max_pos : 0 < δ_max := by positivity
  have hδ_max_le : δ_max ≤ δ := div_le_self hδ_pos.le (by nlinarith [sq_nonneg C])
  have hsmall2 : 2 * (B / sMin + δ) ^ 2 * δ_max < δ := by
    have h1 : B / sMin + δ ≤ C := by dsimp [C]; linarith
    have hsq : (B / sMin + δ) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    calc 2 * (B / sMin + δ) ^ 2 * δ_max
          ≤ 2 * C ^ 2 * (δ / (4 * C ^ 2)) := by gcongr
      _ = δ / 2 := by field_simp [(by positivity : C ≠ 0)]; ring
      _ < δ := half_lt_self hδ_pos
  have hvar_ev := (hvar_p sMin hsMin).eventually (gt_mem_nhds (by positivity : 0 < η / 3))
  have hmax_ev := (hmax_p δ_max hδ_max_pos).eventually (gt_mem_nhds (by positivity : 0 < η / 3))
  filter_upwards [eventually_ge_atTop 1, hB_ev, hvar_ev, hmax_ev] with n hn hBn hvn hmn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hv_lt : (P n).real {ω | sMin ≤ |S2_n n ω - τ₂ ^ 2|} < η / 3 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hvn
  have hm_lt : (P n).real {ω | ∃ i : Fin n, δ_max * √(n : ℝ) ≤ |W n ω i|} < η / 3 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] using hmn
  have hsub : {ω | ε ≤ dist (elLogRatio (W n ω)) ((Z_n n ω) ^ 2 / S2_n n ω)} ⊆
      {ω | B < |Z_n n ω|} ∪ {ω | sMin ≤ |S2_n n ω - τ₂ ^ 2|} ∪
        {ω | ∃ i : Fin n, δ_max * √(n : ℝ) ≤ |W n ω i|} := by
    intro ω hω
    simp only [Set.mem_union, Set.mem_ofPred_eq] at hω ⊢
    by_contra! hnot
    obtain ⟨⟨hZ_le, hS_le⟩, hM_lt⟩ := hnot
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsqn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hs2_ge : sMin ≤ S2_n n ω := by
      have := (abs_lt.mp hS_le).1
      dsimp [sMin] at *; linarith
    have hs2_le : S2_n n ω ≤ sMax := by
      have := (abs_lt.mp hS_le).2
      dsimp [sMax] at *; linarith
    have hmean_le : |((n : ℝ)⁻¹) * ∑ i, W n ω i| ≤ B / √(n : ℝ) := by
      have hZ_eq : |Z_n n ω| = √(n : ℝ) * |((n : ℝ)⁻¹) * ∑ i, W n ω i| := by
        dsimp [Z_n]; rw [abs_mul, abs_of_pos hsqn_pos]
      rw [le_div_iff₀' hsqn_pos, ← hZ_eq]
      exact hZ_le
    obtain ⟨_, hbound⟩ := deterministic_wilks_bound hn hsMin hB_pos.le hδ_pos hδ_max_pos hδ_max_le
      hs2_ge hmean_le (fun i ↦ (hM_lt i).le) hsmall hsmall2
    have hZ_sq_eq : (Z_n n ω) ^ 2 / S2_n n ω =
        (n : ℝ) * (((n : ℝ)⁻¹) * ∑ i, W n ω i) ^ 2 / S2_n n ω := by
      dsimp [Z_n]; rw [mul_pow, Real.sq_sqrt hn_pos.le]
    have hterm1 : 2 * (B / sMin + δ) ^ 3 * S2_n n ω * δ < ε / 2 := by
      have h1 : B / sMin + δ ≤ C := by dsimp [C]; linarith
      have h2 : δ ≤ ε / (4 * C ^ 3 * sMax + 1) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
      have hs2_nn : 0 ≤ S2_n n ω := (hsMin.trans_le hs2_ge).le
      calc 2 * (B / sMin + δ) ^ 3 * S2_n n ω * δ
            ≤ 2 * C ^ 3 * sMax * (ε / (4 * C ^ 3 * sMax + 1)) := by gcongr
        _ < ε / 2 := by
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [sq_nonneg C, show 0 < C ^ 3 by positivity, show 0 < sMax by positivity]
    have hterm2 : S2_n n ω * δ ^ 2 < ε / 2 := by
      have h2 : δ ≤ Real.sqrt (ε / (4 * sMax + 1)) :=
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hsq : δ ^ 2 ≤ ε / (4 * sMax + 1) := by
        calc δ ^ 2 ≤ (Real.sqrt (ε / (4 * sMax + 1))) ^ 2 := pow_le_pow_left₀ hδ_pos.le h2 2
          _ = ε / (4 * sMax + 1) := Real.sq_sqrt (by positivity)
      have hs2_nn : 0 ≤ S2_n n ω := (hsMin.trans_le hs2_ge).le
      calc S2_n n ω * δ ^ 2 ≤ sMax * (ε / (4 * sMax + 1)) := by gcongr
        _ < ε / 2 := by
              rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [show 0 < sMax by positivity]
    rw [Real.dist_eq, hZ_sq_eq] at hω
    linarith
  calc (P n).real {ω | ε ≤ dist (elLogRatio (W n ω)) ((Z_n n ω) ^ 2 / S2_n n ω)}
        ≤ (P n).real ({ω | B < |Z_n n ω|} ∪ {ω | sMin ≤ |S2_n n ω - τ₂ ^ 2|} ∪
            {ω | ∃ i : Fin n, δ_max * √(n : ℝ) ≤ |W n ω i|}) := measureReal_mono hsub
    _ ≤ (P n).real ({ω | B < |Z_n n ω|} ∪ {ω | sMin ≤ |S2_n n ω - τ₂ ^ 2|}) +
          (P n).real {ω | ∃ i : Fin n, δ_max * √(n : ℝ) ≤ |W n ω i|} := measureReal_union_le _ _
    _ ≤ (P n).real {ω | B < |Z_n n ω|} + (P n).real {ω | sMin ≤ |S2_n n ω - τ₂ ^ 2|} +
          (P n).real {ω | ∃ i : Fin n, δ_max * √(n : ℝ) ≤ |W n ω i|} :=
          add_le_add_left (measureReal_union_le _ _) _
    _ < η := by linarith

/-- **Wilks' theorem ($\chi^2_1$ limit)** when $\tau_1 = \tau_2 > 0$. -/
theorem tendstoInDistribution_elLogRatio_chiSquared
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {W : (n : ℕ) → Ω n → Fin n → ℝ}
    (hW_meas : ∀ n i, AEMeasurable (fun ω ↦ W n ω i) (P n))
    {τ : ℝ} (hτ : 0 < τ)
    (hmean_clt :
      have : IsProbabilityMeasure (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) :=
        ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩
      TendstoInDistribution
        (fun (n : ℕ) (ω : Ω n) ↦ √(n : ℝ) * (((n : ℝ)⁻¹) * ∑ i, W n ω i))
        atTop (id : ℝ → ℝ) P ((gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) : Measure ℝ))
    (hvar_p : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (P n).real {ω | ε ≤ |((n : ℝ)⁻¹) * ∑ i, (W n ω i) ^ 2 - τ ^ 2|}) atTop (𝓝 0))
    (hmax_p : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦
      (P n).real {ω | ∃ i : Fin n, ε * √(n : ℝ) ≤ |W n ω i|}) atTop (𝓝 0)) :
    have : IsProbabilityMeasure (chiSquaredMeasure 1) :=
      TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
    TendstoInDistribution (fun n ω ↦ elLogRatio (W n ω))
      atTop (id : ℝ → ℝ) P (chiSquaredMeasure 1) := by
  have : IsProbabilityMeasure (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩
  have : IsProbabilityMeasure (chiSquaredMeasure 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure zero_le_one
  have h := tendstoInDistribution_elLogRatio_scaled_chiSquared
    hW_meas hτ hτ hmean_clt hvar_p hmax_p
  have hid : (fun x : ℝ ↦ (τ ^ 2 / τ ^ 2) * x) = id := by
    funext x; rw [div_self (sq_pos_of_pos hτ).ne', one_mul]; rfl
  rwa [hid] at h

end AsymptoticWilks

end Papers.arxiv_2603_17327
