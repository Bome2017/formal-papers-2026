module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joao Luiz de Oliveira Madeira, Marcel
   Ortgiese, Sarah Penington, "Can deleterious mutations surf deterministic population waves?",
   arXiv:2607.12864, https://arxiv.org/abs/2607.12864. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12864.SolutionDefs

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Spatial Muller's Ratchet: Transient Upper-Bound Error Sequence

The $\ell_1^+$-valued transient error sequence $\phi(T) = (\phi_k(T))_{k \in \mathbb{N}_0}$
entering the uniform upper bound on mutation proportions and tracer population decay: coordinate
formulas, $\ell_1$ summability, explicit exponential-polynomial decay bound, vanishing norm
$\Phi(T) = \|\phi(T)\|_{\ell_1} \to 0$, uniform boundedness on $[0, \infty)$, continuity, and
inductive convolution inequality (`arXiv:2607.12864`).

## Main declarations

* `upperErrorCoord`, `upperErrorSeq`: coordinatewise formula and $\ell_1$-valued sequence
  $\phi(T)$.
* `upperErrorSeq_norm_le`, `tendsto_norm_upperErrorSeq_zero`, `tendsto_upperErrorSeq_zero`,
  `exists_norm_upperErrorSeq_le`: exponential-polynomial decay, $\Phi(T) \to 0$, and uniform
  $\ell_1$ boundedness.
* `continuous_upperErrorCoord`, `upperErrorCoord_conv_step`: continuity and inductive convolution
  bound.

## Source correspondence

* `main.tex` (`arXiv:2607.12864`):
  * `\label{Paper02_evolution_proportions_upper_bound_characterisation}`,
    `\label{Paper02_evolution_proportion_time_upper_bound}`,
    `\label{Paper02_upper_bound_sum_theta_T}`, `\label{Paper02_vanishing_sum_error_term}`,
    `\label{Paper02_intermediate_step_upper_bound_prevalence_mutations_vii}`: `upperErrorCoord`,
    `upperErrorSeq`, `upperErrorSeq_norm_le`, `exists_norm_upperErrorSeq_le`,
    `iSup_ennreal_norm_upperErrorSeq_lt_top`, `tendsto_norm_upperErrorSeq_zero`,
    `tendsto_upperErrorSeq_zero`, `upperErrorCoord_conv_step`.

-/

public section

noncomputable section

namespace Papers.arxiv_2607_12864

open Filter MeasureTheory Real Set
open scoped ENNReal NNReal Topology lp Polynomial

/-- Coordinate $\phi_k(T)$ ($k \ge 0$, with $\phi_0 = \phi_1 = 0$) of the transient error term. -/
def upperErrorCoord (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (piHat : ℓ¹(ℕ, ℝ))
    (k : ℕ) (T : ℝ) : ℝ :=
  if k = 0 then 0
  else ∑ i ∈ Finset.Icc 1 (k - 1), ((μ * birthMax qPos * T) ^ (k - i) / (k - i).factorial) *
    (∏ j ∈ Finset.Icc i (k - 1), s j) * piHat i * exp (-T * birthMin qPos * (1 - s i) * (1 - μ))

@[simp] theorem upperErrorCoord_zero (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ)
    (piHat : ℓ¹(ℕ, ℝ)) (T : ℝ) : upperErrorCoord s qPos μ piHat 0 T = 0 := by
  simp [upperErrorCoord]

@[simp] theorem upperErrorCoord_one (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ)
    (piHat : ℓ¹(ℕ, ℝ)) (T : ℝ) : upperErrorCoord s qPos μ piHat 1 T = 0 := by
  simp [upperErrorCoord]

theorem upperErrorCoord_of_pos (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ)
    (piHat : ℓ¹(ℕ, ℝ)) {k : ℕ} (hk : 1 ≤ k) (T : ℝ) :
    upperErrorCoord s qPos μ piHat k T =
      ∑ i ∈ Finset.Icc 1 (k - 1),
        ((μ * birthMax qPos * T) ^ (k - i) / (k - i).factorial) *
          (∏ j ∈ Finset.Icc i (k - 1), s j) * piHat i *
          exp (-T * birthMin qPos * (1 - s i) * (1 - μ)) := by
  rw [upperErrorCoord, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

theorem upperErrorCoord_nonneg {s : ℕ → ℝ} (hs : IsFitnessSeq s) {qPos : Polynomial ℝ}
    (hq_nn : 0 ≤ birthMax qPos) {μ : ℝ} (hμ_nn : 0 ≤ μ) {piHat : ℓ¹(ℕ, ℝ)}
    (hpi : IsNonnegSeq piHat) (k : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ upperErrorCoord s qPos μ piHat k T := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  · rw [upperErrorCoord_of_pos s qPos μ piHat hk]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
      (div_nonneg (pow_nonneg (mul_nonneg (mul_nonneg hμ_nn hq_nn) hT) _) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun j _ ↦ hs.nonneg j)) (hpi i)) (exp_pos _).le

private lemma continuous_sum_fun {ι : Type*} (S : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ S, Continuous (g i)) : Continuous (fun t : ℝ ↦ ∑ i ∈ S, g i t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a S ha ih =>
    exact ((hg a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))).congr fun _ ↦ by
        simp [Finset.sum_insert ha]

/-- Continuity of $T \mapsto \phi_k(T)$ for every $k \in \mathbb{N}_0$. -/
theorem continuous_upperErrorCoord (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ)
    (piHat : ℓ¹(ℕ, ℝ)) (k : ℕ) : Continuous (upperErrorCoord s qPos μ piHat k) := by
  rcases k.eq_zero_or_pos with rfl | hk
  · exact continuous_const.congr fun _ ↦ (upperErrorCoord_zero _ _ _ _ _).symm
  · refine (continuous_sum_fun (Finset.Icc 1 (k - 1)) fun i _ ↦ ?_).congr fun T ↦
      (upperErrorCoord_of_pos s qPos μ piHat hk T).symm
    fun_prop

private lemma sum_comp_le_sum_of_injOn {S T : Finset ℕ} {e : ℕ → ℕ} {g : ℕ → ℝ}
    (hmap : ∀ x ∈ S, e x ∈ T) (hinj : ∀ x ∈ S, ∀ y ∈ S, e x = e y → x = y)
    (hg : ∀ y ∈ T, 0 ≤ g y) : (∑ x ∈ S, g (e x)) ≤ ∑ y ∈ T, g y := by
  rw [← Finset.sum_image fun x hx y hy h ↦ hinj x hx y hy h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmap)
    fun y hy _ ↦ hg y hy

private lemma sum_range_upperErrorCoord_eq {N : ℕ} (g : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.range N, if k = 0 then 0 else ∑ i ∈ Finset.Icc 1 (k - 1), g i k) =
      ∑ i ∈ Finset.Icc 1 N, ∑ k ∈ (Finset.range N).filter (fun k ↦ i + 1 ≤ k), g i k := by
  have hrow {k : ℕ} (hk : k ∈ Finset.range N) :
      (if k = 0 then 0 else ∑ i ∈ Finset.Icc 1 (k - 1), g i k) =
        ∑ i ∈ Finset.Icc 1 N, if i + 1 ≤ k then g i k else 0 := by
    rw [← Finset.sum_filter]; rcases k with _ | m
    · exact (Finset.sum_eq_zero fun i hi ↦ by simp at hi).symm
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range] at hk ⊢; omega
  rw [Finset.sum_congr rfl fun k hk ↦ hrow hk, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_filter _ _).symm

theorem memℓp_upperErrorCoord {s : ℕ → ℝ} (hs : IsFitnessSeq s) (qPos : Polynomial ℝ) (μ : ℝ)
    (piHat : ℓ¹(ℕ, ℝ)) (T : ℝ) :
    Memℓp (fun k : ℕ ↦ upperErrorCoord s qPos μ piHat k T) 1 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs]
  let A := |μ * birthMax qPos * T|; let b := |birthMin qPos * (1 - μ) * T|
  refine summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (c := exp A * exp b * ‖piHat‖) fun N ↦ ?_
  let term : ℕ → ℕ → ℝ := fun i k ↦ (A ^ (k - i) / (k - i).factorial) * |piHat i| * exp b
  have hcoord_le (k : ℕ) : |upperErrorCoord s qPos μ piHat k T| ≤
      if k = 0 then 0 else ∑ i ∈ Finset.Icc 1 (k - 1), term i k := by
    rcases k.eq_zero_or_pos with rfl | hk
    · simp
    · rw [upperErrorCoord_of_pos s qPos μ piHat hk, ite_eq_right_iff.mpr (absurd · hk.ne')]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_of_pos (exp_pos _)]
      have hfac_abs : |((k - i).factorial : ℝ)| = (k - i).factorial :=
        abs_of_nonneg (Nat.cast_nonneg _)
      rw [hfac_abs]
      have hprod : |∏ j ∈ Finset.Icc i (k - 1), s j| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hs.abs_le_one j
      have hexp : exp (-T * birthMin qPos * (1 - s i) * (1 - μ)) ≤ exp b := by
        refine exp_le_exp.mpr ((le_abs_self _).trans ?_)
        have h1s : |1 - s i| ≤ 1 := by
          rw [abs_of_nonneg (sub_nonneg.mpr (hs.le_one i))]; linarith [hs.nonneg i]
        rw [show -T * birthMin qPos * (1 - s i) * (1 - μ) =
          (birthMin qPos * (1 - μ) * T) * (-(1 - s i)) by ring, abs_mul, abs_neg]
        exact (mul_le_mul_of_nonneg_left h1s (abs_nonneg _)).trans_eq (mul_one b)
      have hpow_nn : 0 ≤ A ^ (k - i) / (k - i).factorial :=
        div_nonneg (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
      dsimp only [term, A]
      exact (mul_le_mul (mul_le_mul (mul_le_of_le_one_right hpow_nn hprod) le_rfl (abs_nonneg _)
        hpow_nn) hexp (exp_pos _).le (mul_nonneg hpow_nn (abs_nonneg _))).trans_eq (by ring)
  refine (Finset.sum_le_sum fun k _ ↦ hcoord_le k).trans ?_
  rw [sum_range_upperErrorCoord_eq]
  have hinner (i : ℕ) : (∑ k ∈ (Finset.range N).filter (fun k ↦ i + 1 ≤ k), term i k) ≤
      exp A * exp b * |piHat i| := by
    have hinj := sum_comp_le_sum_of_injOn (S := (Finset.range N).filter (fun k ↦ i + 1 ≤ k))
      (T := Finset.range N) (e := fun k ↦ k - i) (g := fun m ↦ A ^ m / m.factorial)
      (fun k hk ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
      (fun k₁ hk₁ k₂ hk₂ (heq : k₁ - i = k₂ - i) ↦ by
        simp only [Finset.mem_filter] at hk₁ hk₂; omega)
      (fun m _ ↦ div_nonneg (pow_nonneg (abs_nonneg _) m) (Nat.cast_nonneg _))
    have hfac : (∑ k ∈ (Finset.range N).filter (fun k ↦ i + 1 ≤ k), term i k) =
        (∑ k ∈ (Finset.range N).filter (fun k ↦ i + 1 ≤ k), A ^ (k - i) / (k - i).factorial) *
          (|piHat i| * exp b) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [term]; ring
    rw [hfac]
    exact (mul_le_mul_of_nonneg_right (hinj.trans (Real.sum_le_exp_of_nonneg (abs_nonneg _) N))
      (by positivity)).trans_eq (by ring)
  refine (Finset.sum_le_sum fun i _ ↦ hinner i).trans ?_
  rw [← Finset.mul_sum, norm_lp_one_eq_tsum_abs]
  exact mul_le_mul_of_nonneg_left
    ((summable_abs_lp_one piHat).sum_le_tsum (Finset.Icc 1 N) fun _ _ ↦ abs_nonneg _)
    (by positivity)

/-- The $\ell_1$-valued transient upper-bound error sequence $\phi(T)$. -/
def upperErrorSeq (s : ℕ → ℝ) (qPos : Polynomial ℝ) (μ : ℝ) (piHat : ℓ¹(ℕ, ℝ)) (T : ℝ) :
    ℓ¹(ℕ, ℝ) :=
  let := Classical.dec (Memℓp (fun k : ℕ ↦ upperErrorCoord s qPos μ piHat k T) 1)
  if h : Memℓp (fun k : ℕ ↦ upperErrorCoord s qPos μ piHat k T) 1 then ⟨_, h⟩ else 0

@[simp] theorem upperErrorSeq_apply {s : ℕ → ℝ} (hs : IsFitnessSeq s) (qPos : Polynomial ℝ)
    (μ : ℝ) (piHat : ℓ¹(ℕ, ℝ)) (T : ℝ) (k : ℕ) :
    upperErrorSeq s qPos μ piHat T k = upperErrorCoord s qPos μ piHat k T := by
  have hm := memℓp_upperErrorCoord hs qPos μ piHat T; classical simp [upperErrorSeq, hm]

theorem isNonnegSeq_upperErrorSeq {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    {T : ℝ} (hT : 0 ≤ T) : IsNonnegSeq (upperErrorSeq s qPos μ piHat T) := fun k ↦ by
  rw [upperErrorSeq_apply hmono.fitness]
  exact upperErrorCoord_nonneg hmono.fitness hmono.birthMax_pos.le hmono.mu_mem.1.le hpi k hT

/-- Explicit exponential-polynomial decay bound on $\Phi(T) = \|\phi(T)\|_{\ell_1}$. -/
theorem upperErrorSeq_norm_le {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat) :
    ∃ J : ℕ, 1 ≤ J ∧
      (∀ k ≥ J,
        0 < s k ∧
          s k < ((1 - s 1) * (1 - μ) / (2 * μ)) * (birthMin qPos / birthMax qPos)) ∧
      ∀ T : ℝ, 0 ≤ T →
        ‖upperErrorSeq s qPos μ piHat T‖ ≤
          exp (-(T * birthMin qPos * (1 - s 1) * (1 - μ)) / 2) * ‖piHat‖ *
            ((∑ k ∈ Finset.Icc 1 (J - 1), (μ * birthMax qPos * T) ^ k / k.factorial) +
              max 1 ((μ * birthMax qPos * T) ^ J)) := by
  have hs := hmono.fitness
  let δ := ((1 - s 1) * (1 - μ) / (2 * μ)) * (birthMin qPos / birthMax qPos)
  have hδ : 0 < δ := by
    have := hmono.one_sub_s_pos le_rfl; have := sub_pos.mpr hmono.mu_mem.2
    have := hmono.mu_mem.1; have := hmono.birthMin_pos; have := hmono.birthMax_pos
    dsimp [δ]; positivity
  obtain ⟨J₀, hJ₀⟩ := Metric.tendsto_atTop.mp hs.tendsto_zero δ hδ
  let J := max 1 J₀; have hJ1 : 1 ≤ J := le_max_left 1 J₀
  have hsJ : ∀ k ≥ J, 0 < s k ∧ s k < δ := fun k hk ↦ ⟨hmono.s_pos k, by
    have hd := hJ₀ k ((le_max_right 1 J₀).trans hk)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hs.nonneg k)] at hd⟩
  refine ⟨J, hJ1, hsJ, fun T hT ↦ ?_⟩
  rw [(isNonnegSeq_upperErrorSeq hmono hpi hT).norm_eq_tsum]
  let A := μ * birthMax qPos * T; let γ := T * birthMin qPos * (1 - s 1) * (1 - μ)
  have hA_nn : 0 ≤ A := mul_nonneg (mul_nonneg hmono.mu_mem.1.le hmono.birthMax_pos.le) hT
  have hγ_nn : 0 ≤ γ := mul_nonneg (mul_nonneg (mul_nonneg hT hmono.birthMin_pos.le)
    (hmono.one_sub_s_pos le_rfl).le) (sub_nonneg.mpr hmono.mu_mem.2.le)
  refine Real.tsum_le_of_sum_range_le
    (fun k ↦ isNonnegSeq_upperErrorSeq hmono hpi hT k) fun N ↦ ?_
  have hrew : (∑ k ∈ Finset.range N, upperErrorSeq s qPos μ piHat T k) =
      ∑ k ∈ Finset.range N, if k = 0 then 0 else ∑ i ∈ Finset.Icc 1 (k - 1),
        (A ^ (k - i) / (k - i).factorial) * (∏ j ∈ Finset.Icc i (k - 1), s j) * piHat i *
          exp (-T * birthMin qPos * (1 - s i) * (1 - μ)) :=
    Finset.sum_congr rfl fun k _ ↦ by rw [upperErrorSeq_apply hs, upperErrorCoord]
  rw [hrew, sum_range_upperErrorCoord_eq]
  let P₁ := ∑ k ∈ Finset.Icc 1 (J - 1), A ^ k / k.factorial; let P₂ := max 1 (A ^ J)
  have hP₁ : 0 ≤ P₁ := Finset.sum_nonneg fun m _ ↦
    div_nonneg (pow_nonneg hA_nn m) (Nat.cast_nonneg _)
  have hP₂ : 0 ≤ P₂ := zero_le_one.trans (le_max_left 1 _)
  have hinner (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
      (∑ k ∈ (Finset.range N).filter (fun k ↦ i + 1 ≤ k),
        (A ^ (k - i) / (k - i).factorial) * (∏ j ∈ Finset.Icc i (k - 1), s j)) ≤
        P₁ * exp (γ / 2) + P₂ * exp (γ / 2) := by
    simp only [Finset.mem_Icc] at hi
    let S := (Finset.range N).filter (fun k ↦ i + 1 ≤ k)
    rw [← Finset.sum_filter_add_sum_filter_not S (fun k ↦ k ≤ J)]
    refine add_le_add ?_ ?_
    · refine ((Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right
          (div_nonneg (pow_nonneg hA_nn _) (Nat.cast_nonneg _))
          (Finset.prod_le_one₀ (fun j _ ↦ hs.nonneg j) fun j _ ↦ hs.le_one j)).trans
        (sum_comp_le_sum_of_injOn (e := fun k ↦ k - i) (g := fun m ↦ A ^ m / m.factorial)
          (fun k hk ↦ by simp only [S, Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ (heq : k₁ - i = k₂ - i) ↦ by
            simp only [S, Finset.mem_filter] at hk₁ hk₂; omega)
          (fun m _ ↦ div_nonneg (pow_nonneg hA_nn m) (Nat.cast_nonneg _)))).trans
        (le_mul_of_one_le_right hP₁ (one_le_exp (by positivity)))
    · let M := max J i
      have hterm (k : ℕ) (hk : k ∈ S.filter (fun k ↦ ¬k ≤ J)) :
          (A ^ (k - i) / (k - i).factorial) * (∏ j ∈ Finset.Icc i (k - 1), s j) ≤
            P₂ * ((A * δ) ^ (k - M) / (k - M).factorial) := by
        simp only [S, Finset.mem_filter] at hk
        have hkM : M < k := by dsimp only [M]; omega
        have hiM : i ≤ M := le_max_right J i; have hJM : J ≤ M := le_max_left J i
        have hprod_le : (∏ j ∈ Finset.Icc i (k - 1), s j) ≤ δ ^ (k - M) := by
          rw [← Finset.prod_sdiff (Finset.Icc_subset_Icc_left hiM)]
          refine (mul_le_of_le_one_left (Finset.prod_nonneg fun j _ ↦ hs.nonneg j)
            (Finset.prod_le_one₀ (fun j _ ↦ hs.nonneg j) fun j _ ↦ hs.le_one j)).trans
            ((Finset.prod_le_prod₀ (fun j _ ↦ hs.nonneg j) fun j hj ↦
              (hsJ j (hJM.trans (Finset.mem_Icc.mp hj).1)).2.le).trans_eq ?_)
          rw [Finset.prod_const, Nat.card_Icc, show k - 1 + 1 - M = k - M by omega]
        have hAM_le : A ^ (M - i) ≤ P₂ := by
          by_cases hA1 : A ≤ 1
          · exact (pow_le_one₀ hA_nn hA1).trans (le_max_left 1 _)
          · push Not at hA1
            exact (pow_le_pow_right₀ hA1.le (by dsimp only [M]; omega)).trans (le_max_right 1 _)
        have hfact_div : A ^ (k - i) / (k - i).factorial ≤ A ^ (k - i) / (k - M).factorial :=
          div_le_div_of_nonneg_left (pow_nonneg hA_nn _)
            (Nat.cast_pos.mpr (Nat.factorial_pos _))
            (Nat.cast_le.mpr (Nat.factorial_le (Nat.sub_le_sub_left hiM k)))
        refine (mul_le_mul hfact_div hprod_le (Finset.prod_nonneg fun j _ ↦ hs.nonneg j)
          (div_nonneg (pow_nonneg hA_nn _) (Nat.cast_nonneg _))).trans ?_
        have halg : A ^ (M - i) * A ^ (k - M) / (k - M).factorial * δ ^ (k - M) =
            A ^ (M - i) * ((A * δ) ^ (k - M) / (k - M).factorial) := by
          rw [mul_pow A δ (k - M)]; ring
        rw [show k - i = (M - i) + (k - M) by omega, pow_add, halg]
        exact mul_le_mul_of_nonneg_right hAM_le
          (div_nonneg (pow_nonneg (mul_nonneg hA_nn hδ.le) _) (Nat.cast_nonneg _))
      have hAδ_eq : A * δ = γ / 2 := by
        dsimp only [A, δ, γ]; field_simp [hmono.mu_mem.1.ne', hmono.birthMax_pos.ne']
      refine (Finset.sum_le_sum hterm).trans ?_; rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left ((sum_comp_le_sum_of_injOn (e := fun k ↦ k - M)
        (g := fun m ↦ (A * δ) ^ m / m.factorial)
        (fun k hk ↦ by simp only [S, Finset.mem_filter, Finset.mem_range] at hk ⊢; omega)
        (fun k₁ hk₁ k₂ hk₂ (heq : k₁ - M = k₂ - M) ↦ by
          simp only [S, Finset.mem_filter] at hk₁ hk₂
          have : M < k₁ := by dsimp only [M]; omega
          have : M < k₂ := by dsimp only [M]; omega
          omega)
        (fun m _ ↦ div_nonneg (pow_nonneg (mul_nonneg hA_nn hδ.le) m) (Nat.cast_nonneg _))).trans
        (Real.sum_le_exp_of_nonneg (mul_nonneg hA_nn hδ.le) N)) hP₂).trans_eq (by rw [hAδ_eq])
  have hi_le (i : ℕ) (hi : i ∈ Finset.Icc 1 N) :
      (∑ k ∈ (Finset.range N).filter (fun k ↦ i + 1 ≤ k),
        (A ^ (k - i) / (k - i).factorial) * (∏ j ∈ Finset.Icc i (k - 1), s j) * piHat i *
          exp (-T * birthMin qPos * (1 - s i) * (1 - μ))) ≤
        exp (-γ / 2) * (P₁ + P₂) * piHat i := by
    have hexp_le : exp (-T * birthMin qPos * (1 - s i) * (1 - μ)) ≤ exp (-γ) := by
      refine exp_le_exp.mpr ?_; dsimp only [γ]
      have hs_le := sub_le_sub_left (hs.antitone (Finset.mem_Icc.mp hi).1) 1
      have hfac_nn := mul_nonneg (mul_nonneg hT hmono.birthMin_pos.le)
        (sub_nonneg.mpr hmono.mu_mem.2.le)
      nlinarith
    have hfac : (∑ k ∈ (Finset.range N).filter (fun k ↦ i + 1 ≤ k),
          (A ^ (k - i) / (k - i).factorial) * (∏ j ∈ Finset.Icc i (k - 1), s j) * piHat i *
            exp (-T * birthMin qPos * (1 - s i) * (1 - μ))) =
        (∑ k ∈ (Finset.range N).filter (fun k ↦ i + 1 ≤ k),
          (A ^ (k - i) / (k - i).factorial) * (∏ j ∈ Finset.Icc i (k - 1), s j)) *
          (piHat i * exp (-T * birthMin qPos * (1 - s i) * (1 - μ))) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfac]
    refine (mul_le_mul ((hinner i hi).trans_eq (show P₁ * exp (γ / 2) + P₂ * exp (γ / 2) =
        (P₁ + P₂) * exp (γ / 2) by ring))
      (mul_le_mul_of_nonneg_left hexp_le (hpi i)) (mul_nonneg (hpi i) (exp_pos _).le)
      (by positivity)).trans_eq ?_
    rw [show ((P₁ + P₂) * exp (γ / 2)) * (piHat i * exp (-γ)) =
      (exp (γ / 2) * exp (-γ)) * (P₁ + P₂) * piHat i by ring, ← exp_add]; congr 3; ring
  refine (Finset.sum_le_sum hi_le).trans ?_; rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (hpi.norm_eq_tsum ▸
    (summable_lp_one piHat).sum_le_tsum (Finset.Icc 1 N) fun i _ ↦ hpi i)
    (by positivity)).trans_eq (by ring)

/-- Vanishing of finite sums of functions each tending to `0` at `atTop`. -/
theorem tendsto_sum_zero {ι : Type*} (S : Finset ι) {g : ι → ℝ → ℝ}
    (hg : ∀ i ∈ S, Tendsto (g i) atTop (𝓝 0)) :
    Tendsto (fun T : ℝ ↦ ∑ i ∈ S, g i T) atTop (𝓝 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    simpa [Finset.sum_insert ha] using (hg a (Finset.mem_insert_self a S)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- Vanishing $\lim_{T \to \infty} \|\phi(T)\|_{\ell_1} = 0$. -/
theorem tendsto_norm_upperErrorSeq_zero {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat) :
    Tendsto (fun T : ℝ ↦ ‖upperErrorSeq s qPos μ piHat T‖) atTop (𝓝 0) := by
  obtain ⟨J, _, _, hbound⟩ := upperErrorSeq_norm_le hmono hpi
  let r := birthMin qPos * (1 - s 1) * (1 - μ) / 2; let c := μ * birthMax qPos
  have hr_pos : 0 < r := by
    have := hmono.birthMin_pos; have := hmono.one_sub_s_pos le_rfl
    have := sub_pos.mpr hmono.mu_mem.2; dsimp only [r]; positivity
  have hpow_exp (k : ℕ) : Tendsto (fun T : ℝ ↦ (c * T) ^ k * exp (-(r * T))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun T : ℝ ↦ (c / r) ^ k * ((r * T) ^ k * exp (-(r * T)))) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
        (Filter.tendsto_id.const_mul_atTop hr_pos))
    refine h2.congr fun T ↦ ?_
    rw [div_pow, mul_pow r T, mul_pow c T,
      show (c ^ k / r ^ k) * (r ^ k * T ^ k * exp (-(r * T))) =
        ((c ^ k / r ^ k) * r ^ k) * T ^ k * exp (-(r * T)) by ring,
      div_mul_cancel₀ _ (pow_ne_zero k hr_pos.ne')]
  have hexp0 : Tendsto (fun T : ℝ ↦ exp (-(r * T))) atTop (𝓝 0) := by simpa using hpow_exp 0
  have hsum := tendsto_sum_zero (Finset.Icc 1 (J - 1)) fun k _ ↦ by
    simpa [div_mul_eq_mul_div] using (hpow_exp k).div_const (k.factorial : ℝ)
  have hmaj : Tendsto (fun T : ℝ ↦ ‖piHat‖ * ((∑ k ∈ Finset.Icc 1 (J - 1),
      ((c * T) ^ k / k.factorial) * exp (-(r * T))) +
      (exp (-(r * T)) + (c * T) ^ J * exp (-(r * T))))) atTop (𝓝 0) := by
    have h0 := (tendsto_const_nhds (x := ‖piHat‖)).mul (hsum.add (hexp0.add (hpow_exp J)))
    rw [add_zero, add_zero, mul_zero] at h0
    exact h0.congr fun T ↦ by congr 2; refine Finset.sum_congr rfl fun k _ ↦ by ring
  refine squeeze_zero' (Eventually.of_forall fun T ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ (hbound T hT).trans ?_) hmaj
  have hct : 0 ≤ c * T := mul_nonneg (mul_nonneg hmono.mu_mem.1.le hmono.birthMax_pos.le) hT
  have hmax : max 1 ((c * T) ^ J) ≤ 1 + (c * T) ^ J :=
    max_le (by linarith [pow_nonneg hct J]) (by linarith)
  have hexp_eq : exp (-(T * birthMin qPos * (1 - s 1) * (1 - μ)) / 2) = exp (-(r * T)) := by
    congr 1; dsimp only [r]; ring
  rw [hexp_eq, show exp (-(r * T)) * ‖piHat‖ *
      ((∑ k ∈ Finset.Icc 1 (J - 1), (c * T) ^ k / k.factorial) + max 1 ((c * T) ^ J)) =
      ‖piHat‖ * ((∑ k ∈ Finset.Icc 1 (J - 1), ((c * T) ^ k / k.factorial) * exp (-(r * T))) +
        max 1 ((c * T) ^ J) * exp (-(r * T))) by rw [← Finset.sum_mul]; ring]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right hmax (exp_pos _).le).trans_eq (by ring))) (norm_nonneg _)

/-- Convergence $\lim_{T \to \infty} \phi(T) = 0$ in $\ell_1$. -/
theorem tendsto_upperErrorSeq_zero {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat) :
    Tendsto (upperErrorSeq s qPos μ piHat) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_norm_upperErrorSeq_zero hmono hpi)

/-- Uniform bound $\sup_{T \ge 0} \|\phi(T)\|_{\ell_1} \le B$. -/
theorem exists_norm_upperErrorSeq_le {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ T : ℝ, 0 ≤ T → ‖upperErrorSeq s qPos μ piHat T‖ ≤ B := by
  obtain ⟨J, _, _, hbound⟩ := upperErrorSeq_norm_le hmono hpi
  obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp
    (tendsto_norm_upperErrorSeq_zero hmono hpi) 1 zero_lt_one
  let M := max 0 T₀; let c := μ * birthMax qPos
  have hc_nn : 0 ≤ c := mul_nonneg hmono.mu_mem.1.le hmono.birthMax_pos.le
  let B₀ := ‖piHat‖ * ((∑ k ∈ Finset.Icc 1 (J - 1), (c * M) ^ k / k.factorial) +
    max 1 ((c * M) ^ J))
  refine ⟨max 1 B₀, zero_le_one.trans (le_max_left 1 B₀), fun T hT ↦ ?_⟩
  rcases le_or_gt T M with hTM | hMT
  · refine (hbound T hT).trans ((?_ : _ ≤ B₀).trans (le_max_right 1 B₀))
    have hexp1 : exp (-(T * birthMin qPos * (1 - s 1) * (1 - μ)) / 2) ≤ 1 :=
      exp_le_one_iff.mpr (by
        have := mul_nonneg (mul_nonneg (mul_nonneg hT hmono.birthMin_pos.le)
          (hmono.one_sub_s_pos le_rfl).le) (sub_nonneg.mpr hmono.mu_mem.2.le)
        linarith)
    have hcT_le : c * T ≤ c * M := mul_le_mul_of_nonneg_left hTM hc_nn
    have hcT_nn : 0 ≤ c * T := mul_nonneg hc_nn hT
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hexp1 (norm_nonneg _))
      (add_le_add (Finset.sum_le_sum fun k _ ↦ div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hcT_nn hcT_le k) (Nat.cast_nonneg _))
        (max_le_max le_rfl (pow_le_pow_left₀ hcT_nn hcT_le J)))
      (add_nonneg (Finset.sum_nonneg fun k _ ↦ div_nonneg (pow_nonneg hcT_nn k)
        (Nat.cast_nonneg _)) (zero_le_one.trans (le_max_left 1 _)))
      (mul_nonneg zero_le_one (norm_nonneg _))).trans_eq (by dsimp only [B₀]; ring)
  · have hd := hT₀ T ((le_max_right 0 T₀).trans hMT.le)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hd
    exact hd.le.trans (le_max_left 1 B₀)

theorem iSup_ennreal_norm_upperErrorSeq_lt_top {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ}
    {μ : ℝ} (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)}
    (hpi : IsNonnegSeq piHat) :
    (⨆ T ∈ Ici (0 : ℝ), ENNReal.ofReal ‖upperErrorSeq s qPos μ piHat T‖) < ⊤ := by
  obtain ⟨B, _, hB⟩ := exists_norm_upperErrorSeq_le hmono hpi
  exact lt_of_le_of_lt
    (iSup₂_le fun T hT ↦ ENNReal.ofReal_le_ofReal (hB T (mem_Ici.mp hT))) ENNReal.ofReal_lt_top

private lemma integral_Icc_pow_sub_eq {T : ℝ} (hT : 0 ≤ T) (n : ℕ) :
    ∫ t in Icc (0 : ℝ) T, (T - t) ^ n = T ^ (n + 1) / ((n : ℝ) + 1) := by
  have hrefl : (∫ t in Icc (0 : ℝ) T, (T - t) ^ n) = ∫ u in Icc (0 : ℝ) T, u ^ n := by
    rw [← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
      ← integral_sub_left_eq_self (fun u : ℝ ↦ (Icc (0 : ℝ) T).indicator (fun v ↦ v ^ n) u)
        volume T]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    have hm : T - t ∈ Icc (0 : ℝ) T ↔ t ∈ Icc (0 : ℝ) T :=
      ⟨fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩,
        fun h ↦ ⟨by linarith [h.2], by linarith [h.1]⟩⟩
    by_cases ht : t ∈ Icc (0 : ℝ) T <;> simp [ht, hm.mpr, mt hm.mp]
  rw [hrefl, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  have hderiv (u : ℝ) : HasDerivAt (fun v : ℝ ↦ v ^ (n + 1) / ((n : ℝ) + 1)) (u ^ n) u := by
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    exact ((hasDerivAt_pow (n + 1) u).div_const ((n : ℝ) + 1)).congr_deriv
      (by push_cast; field_simp [hn])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
    ((continuous_pow n).intervalIntegrable 0 T)]
  simp [zero_pow (Nat.succ_ne_zero n)]

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (S : Finset ι) {g : ι → α → ℝ} (hg : ∀ i ∈ S, Integrable (g i) ν) :
    ((∫ x, (∑ i ∈ S, g i x) ∂ν) = ∑ i ∈ S, ∫ x, g i x ∂ν) ∧
      Integrable (fun x ↦ ∑ i ∈ S, g i x) ν := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    obtain ⟨heq, hint⟩ := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have hga := hg a (Finset.mem_insert_self a S)
    have hsum : (fun x ↦ ∑ i ∈ insert a S, g i x) = fun x ↦ g a x + ∑ i ∈ S, g i x :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hsum]; exact ⟨by rw [integral_add hga hint, heq, Finset.sum_insert ha], hga.add hint⟩

/-- Inductive convolution bound relating $\phi_k$ on $[0, T]$ to $\phi_{k+1}(T)$ for $k \ge 1$. -/
theorem upperErrorCoord_conv_step {s : ℕ → ℝ} {qPos qNeg : Polynomial ℝ} {μ : ℝ}
    (hmono : IsMonostableReaction s qPos qNeg μ) {piHat : ℓ¹(ℕ, ℝ)} (hpi : IsNonnegSeq piHat)
    {k : ℕ} (hk : 1 ≤ k) {T : ℝ} (hT : 0 ≤ T) :
    μ * birthMax qPos * s k * piHat k *
        (∫ t in Icc (0 : ℝ) T,
          exp (-t * birthMin qPos * (1 - s (k + 1)) * (1 - μ) -
            (T - t) * birthMin qPos * (1 - s k) * (1 - μ))) +
      μ * birthMax qPos * s k *
        (∫ t in Icc (0 : ℝ) T,
          exp (-t * birthMin qPos * (1 - s (k + 1)) * (1 - μ)) *
            upperErrorCoord s qPos μ piHat k (T - t)) ≤
      upperErrorCoord s qPos μ piHat (k + 1) T := by
  have hs := hmono.fitness
  let B := μ * birthMax qPos; let r := fun i : ℕ ↦ birthMin qPos * (1 - s i) * (1 - μ)
  have hB_nn : 0 ≤ B := mul_nonneg hmono.mu_mem.1.le hmono.birthMax_pos.le
  have hr_mono {i : ℕ} (hi : i ≤ k) : r i ≤ r (k + 1) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left (hs.antitone (hi.trans (Nat.le_succ k))) 1) hmono.birthMin_pos.le)
      (sub_nonneg.mpr hmono.mu_mem.2.le)
  have hexp_bound {i : ℕ} (hi : i ≤ k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
      exp (-t * r (k + 1) - (T - t) * r i) ≤ exp (-T * r i) :=
    exp_le_exp.mpr (by nlinarith [ht.1, hr_mono hi])
  have hterm_k : B * s k * piHat k *
      (∫ t in Icc (0 : ℝ) T, exp (-t * r (k + 1) - (T - t) * r k)) ≤
      ((B * T) ^ 1 / (1 : ℕ).factorial * (∏ j ∈ Finset.Icc k k, s j)) * piHat k *
        exp (-T * r k) := by
    have hcont : Continuous (fun t : ℝ ↦ exp (-t * r (k + 1) - (T - t) * r k)) := by fun_prop
    have hint_le : (∫ t in Icc (0 : ℝ) T, exp (-t * r (k + 1) - (T - t) * r k)) ≤
        T * exp (-T * r k) :=
      (setIntegral_mono_on hcont.integrableOn_Icc
        (integrableOn_const isCompact_Icc.measure_lt_top.ne) measurableSet_Icc
        fun _ ht ↦ hexp_bound le_rfl ht).trans_eq
        (by rw [setIntegral_const, Real.volume_real_Icc_of_le hT, sub_zero, smul_eq_mul])
    exact (mul_le_mul_of_nonneg_left hint_le
      (mul_nonneg (mul_nonneg hB_nn (hs.nonneg k)) (hpi k))).trans_eq (by simp; ring)
  let summand : ℕ → ℝ → ℝ := fun i t ↦
    exp (-t * r (k + 1)) * (((B * (T - t)) ^ (k - i) / (k - i).factorial) *
      (∏ j ∈ Finset.Icc i (k - 1), s j) * piHat i * exp (-(T - t) * r i))
  have hcont_sum (i : ℕ) : Continuous (summand i) := by dsimp [summand]; fun_prop
  have hconv_eq : (∫ t in Icc (0 : ℝ) T, exp (-t * r (k + 1)) *
        upperErrorCoord s qPos μ piHat k (T - t)) =
      ∑ i ∈ Finset.Icc 1 (k - 1), ∫ t in Icc (0 : ℝ) T, summand i t := by
    rw [← (integral_finset_sum_fun _ fun i _ ↦ (hcont_sum i).integrableOn_Icc).1]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [upperErrorCoord_of_pos s qPos μ piHat hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [summand, B, r]
    have h1 : -t * (birthMin qPos * (1 - s (k + 1)) * (1 - μ)) =
        -t * birthMin qPos * (1 - s (k + 1)) * (1 - μ) := by ring
    have h2 : -(T - t) * (birthMin qPos * (1 - s i) * (1 - μ)) =
        -(T - t) * birthMin qPos * (1 - s i) * (1 - μ) := by ring
    rw [h1, h2]
  have hterm_i {i : ℕ} (hi : i ∈ Finset.Icc 1 (k - 1)) :
      B * s k * (∫ t in Icc (0 : ℝ) T, summand i t) ≤
        ((B * T) ^ (k + 1 - i) / (k + 1 - i).factorial) *
          (∏ j ∈ Finset.Icc i k, s j) * piHat i * exp (-T * r i) := by
    have hik : i ≤ k - 1 := (Finset.mem_Icc.mp hi).2; let n := k - i
    let C := (B ^ n / n.factorial) * (∏ j ∈ Finset.Icc i (k - 1), s j) * piHat i
    have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg
      (div_nonneg (pow_nonneg hB_nn _) (Nat.cast_nonneg _))
      (Finset.prod_nonneg fun j _ ↦ hs.nonneg j)) (hpi i)
    have hpt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
        summand i t ≤ C * exp (-T * r i) * (T - t) ^ n := by
      have hrew : summand i t = C * (T - t) ^ n * exp (-t * r (k + 1) - (T - t) * r i) := by
        dsimp only [summand, C, n]
        rw [mul_pow, show exp (-t * r (k + 1)) *
          ((B ^ (k - i) * (T - t) ^ (k - i) / (k - i).factorial *
              ∏ j ∈ Finset.Icc i (k - 1), s j) * piHat i * exp (-(T - t) * r i)) =
          ((B ^ (k - i) / (k - i).factorial * ∏ j ∈ Finset.Icc i (k - 1), s j) * piHat i *
              (T - t) ^ (k - i)) * (exp (-t * r (k + 1)) * exp (-(T - t) * r i)) by ring,
          ← exp_add]
        congr 2; ring
      rw [hrew]
      exact (mul_le_mul_of_nonneg_left (hexp_bound (hik.trans (Nat.sub_le k 1)) ht)
        (mul_nonneg hC_nn (pow_nonneg (sub_nonneg.mpr ht.2) _))).trans_eq (by ring)
    have hint_le : (∫ t in Icc (0 : ℝ) T, summand i t) ≤
        C * exp (-T * r i) * (T ^ (n + 1) / ((n : ℝ) + 1)) := by
      calc (∫ t in Icc (0 : ℝ) T, summand i t)
          ≤ ∫ t in Icc (0 : ℝ) T, C * exp (-T * r i) * (T - t) ^ n :=
            setIntegral_mono_on (hcont_sum i).integrableOn_Icc
              (by fun_prop : Continuous _).integrableOn_Icc
              measurableSet_Icc fun _ ht ↦ hpt ht
        _ = C * exp (-T * r i) * (T ^ (n + 1) / ((n : ℝ) + 1)) := by
            rw [integral_const_mul, integral_Icc_pow_sub_eq hT n]
    have hprod_eq : (∏ j ∈ Finset.Icc i (k - 1), s j) * s k = ∏ j ∈ Finset.Icc i k, s j := by
      have hIcc : Finset.Icc i k = insert k (Finset.Icc i (k - 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp; omega), mul_comm]
    refine (mul_le_mul_of_nonneg_left hint_le (mul_nonneg hB_nn (hs.nonneg k))).trans_eq ?_
    have hf0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn0 : ((n : ℝ) + 1) ≠ 0 := by positivity
    dsimp only [C]
    rw [show k + 1 - i = n + 1 by dsimp only [n]; omega, ← hprod_eq, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow B T, pow_succ B, pow_succ T]
    field_simp [hf0, hn0]
  have h1 : (∫ t in Icc (0 : ℝ) T, exp (-t * birthMin qPos * (1 - s (k + 1)) * (1 - μ) -
        (T - t) * birthMin qPos * (1 - s k) * (1 - μ))) =
      ∫ t in Icc (0 : ℝ) T, exp (-t * r (k + 1) - (T - t) * r k) :=
    setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by dsimp only [r]; congr 1; ring
  have h2 : (∫ t in Icc (0 : ℝ) T, exp (-t * birthMin qPos * (1 - s (k + 1)) * (1 - μ)) *
        upperErrorCoord s qPos μ piHat k (T - t)) =
      ∫ t in Icc (0 : ℝ) T, exp (-t * r (k + 1)) * upperErrorCoord s qPos μ piHat k (T - t) :=
    setIntegral_congr_fun measurableSet_Icc fun _ _ ↦ by dsimp only [r]; congr 2; ring
  rw [h1, h2, hconv_eq, Finset.mul_sum,
    upperErrorCoord_of_pos s qPos μ piHat (Nat.le_add_left 1 k), Nat.add_sub_cancel]
  have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.sum_insert (by simp; omega)]
  refine add_le_add ?_ (Finset.sum_le_sum fun i hi ↦ ?_)
  · refine hterm_k.trans_eq ?_
    rw [Nat.add_sub_cancel_left]; dsimp only [B, r]
    have hre : -T * (birthMin qPos * (1 - s k) * (1 - μ)) =
        -T * birthMin qPos * (1 - s k) * (1 - μ) := by ring
    rw [hre]
  · refine (hterm_i hi).trans_eq ?_
    dsimp only [B, r]
    have hre : -T * (birthMin qPos * (1 - s i) * (1 - μ)) =
        -T * birthMin qPos * (1 - s i) * (1 - μ) := by ring
    rw [hre]

end Papers.arxiv_2607_12864
