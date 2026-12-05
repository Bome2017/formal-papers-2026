module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander P. Mangerel, "On a conjecture of
   Goldmakher", arXiv:2605.29111, https://arxiv.org/abs/2605.29111. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2605_29111.Defs

import Papers.arxiv_2605_29111.WindowCounterexample

/-!
# Infinite-Scales Counterexample and Disproof of Goldmakher's Conjecture

Coherent inductive prime-patching construction of a single unimodular completely multiplicative
function $f \in \mathcal{F}$ whose logarithmic and averaged Dirichlet-convolution partial sums
violate Goldmakher's bound along an unbounded strictly increasing sequence of scales, disproving
Goldmakher's conjecture and its averaged convolution consequence from Section 1 and Section 5 of
Alexander P. Mangerel, *"On a conjecture of Goldmakher"* (`arXiv:2605.29111`):

* `Papers.arxiv_2605_29111.exists_infinite_scales_counterexample`: for any real sequence
  $(a_k)_{k \ge 0}$, there exist a unimodular $f \in \mathcal{F}$ and a strictly increasing
  unbounded sequence $(x_k^\ast)_{k \ge 0}$ with $x_k^\ast \ge 2$ along which $\tilde{M}_{1 \ast f}$
  and $L_f$ exceed $a_k (1 + \exp(\mathcal{R}_f(x_k^\ast)))$ and
  $a_k (1 + (\log x_k^\ast) \exp(-\mathbb{D}(f, 1; x_k^\ast)^2))$.
* `Papers.arxiv_2605_29111.exists_limsup_logPartialSum_ratio_eq_top`: existence of a unimodular
  $f \in \mathcal{F}$ for which the `EReal`-valued $\limsup_{x \to \infty}$ of
  $|L_f(x)| / (1 + (\log x) e^{-\mathbb{D}(f, 1; x)^2})$,
  $|L_f(x)| / (1 + e^{\mathcal{R}_f(x)})$, and
  $|\tilde{M}_{1 \ast f}(x)| / (1 + e^{\mathcal{R}_f(x)})$ all equal $\top$.
* `Papers.arxiv_2605_29111.not_altGoldmakherConjecture` and
  `Papers.arxiv_2605_29111.not_goldmakherConjecture`: formal refutations of
  `AltGoldmakherConjecture` and `GoldmakherConjecture`.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_29111.exists_infinite_scales_counterexample`
* `Papers.arxiv_2605_29111.exists_limsup_logPartialSum_ratio_eq_top`
* `Papers.arxiv_2605_29111.not_altGoldmakherConjecture`
* `Papers.arxiv_2605_29111.not_goldmakherConjecture`

## Source correspondence

Corresponds to Section 1 and Section 5 of `GoldConjV3.tex`:
* `sec:infScales`, `eq:Lfk`: `Papers.arxiv_2605_29111.exists_infinite_scales_counterexample`
* `thm:infScales`: `Papers.arxiv_2605_29111.exists_limsup_logPartialSum_ratio_eq_top`
* `conj:altGold` (disproof): `Papers.arxiv_2605_29111.not_altGoldmakherConjecture`
* `conj:Gold` (disproof): `Papers.arxiv_2605_29111.not_goldmakherConjecture`
-/

public section

namespace Papers.arxiv_2605_29111

open Complex Finset Filter
open scoped BigOperators

/-! ### Prime-Agreement Congruence for Partial Sums and Pretentious Distance -/

private lemma logPartialSum_eq_of_eq_on_primes {f₁ f₂ : ArithmeticFunction ℂ}
    (hf₁ : IsOneBoundedCompMult f₁) (hf₂ : IsOneBoundedCompMult f₂) {x : ℝ}
    (hprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → f₁ p = f₂ p) :
    logPartialSum f₁ x = logPartialSum f₂ x := by
  have hIcc := hf₁.eq_on_Icc_of_eq_on_primes hf₂ hprime
  rw [logPartialSum_def, logPartialSum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [hIcc n hn]

private lemma partialSum_zeta_mul_eq_of_eq_on_primes {f₁ f₂ : ArithmeticFunction ℂ}
    (hf₁ : IsOneBoundedCompMult f₁) (hf₂ : IsOneBoundedCompMult f₂) {x : ℝ}
    (hprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → f₁ p = f₂ p) :
    partialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f₁) n) x =
      partialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f₂) n) x := by
  have hIcc := hf₁.eq_on_Icc_of_eq_on_primes hf₂ hprime
  rw [partialSum_def, partialSum_def]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_apply]
  rcases Finset.mem_Icc.mp hn with ⟨hn1, hnx⟩
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hd_le_n : d ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
  exact hIcc d (Finset.mem_Icc.mpr ⟨by omega, hd_le_n.trans hnx⟩)

private lemma avgPartialSum_zeta_mul_eq_of_eq_on_primes {f₁ f₂ : ArithmeticFunction ℂ}
    (hf₁ : IsOneBoundedCompMult f₁) (hf₂ : IsOneBoundedCompMult f₂) {x : ℝ}
    (hprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → f₁ p = f₂ p) :
    avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f₁) n) x =
      avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f₂) n) x := by
  rw [avgPartialSum_def, avgPartialSum_def,
    partialSum_zeta_mul_eq_of_eq_on_primes hf₁ hf₂ hprime]

private lemma primeReSum_eq_of_eq_on_primes {f₁ f₂ : ℕ → ℂ} {x : ℝ}
    (hprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → f₁ p = f₂ p) :
    primeReSum f₁ x = primeReSum f₂ x := by
  rw [primeReSum_def, primeReSum_def]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Pretentious.mem_primesInRange.mp hp with ⟨hp_prime, _, hp_le⟩
  rw [hprime p hp_prime hp_le]

private lemma distance_eq_of_eq_on_primes {f₁ f₂ g : ℕ → ℂ} {x : ℝ}
    (hprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x → f₁ p = f₂ p) :
    Pretentious.distance f₁ g x = Pretentious.distance f₂ g x := by
  rw [Pretentious.distance_def, Pretentious.distance_def,
    Pretentious.distanceOn_def, Pretentious.distanceOn_def,
    Pretentious.distanceSqOn_def, Pretentious.distanceSqOn_def]
  congr 1
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Pretentious.mem_primesInRange.mp hp with ⟨hp_prime, _, hp_le⟩
  rw [hprime p hp_prime hp_le]

/-! ### Fixed Admissible Parameters and Perturbed Window Step -/

private noncomputable def patchDelta0 : ℝ :=
  Classical.choose exists_perturbed_window_counterexample

private lemma patchDelta0_pos : 0 < patchDelta0 :=
  (Classical.choose_spec exists_perturbed_window_counterexample).1

private noncomputable def patchDelta : ℝ :=
  Classical.choose (exists_admissible_counter_params patchDelta0_pos)

private lemma patchDelta_mem :
    patchDelta ∈ Set.Ioo (0 : ℝ) (min patchDelta0 (Real.pi / 12)) :=
  (Classical.choose_spec (exists_admissible_counter_params patchDelta0_pos)).1

private noncomputable def patchAlpha : ℝ :=
  Classical.choose (Classical.choose_spec (exists_admissible_counter_params patchDelta0_pos)).2

private lemma patchAlpha_spec :
    patchAlpha ∈ Set.Ioo (alpha0Param patchDelta) (1 / 3) ∧
      patchDelta ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧
      betaParam patchDelta patchAlpha ∈ Set.Ioo 0 patchAlpha :=
  Classical.choose_spec
    (Classical.choose_spec (exists_admissible_counter_params patchDelta0_pos)).2

private lemma patchAlpha_mem : patchAlpha ∈ Set.Ioo (alpha0Param patchDelta) (1 / 3) :=
  patchAlpha_spec.1

private lemma patchDelta_half : patchDelta ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  patchAlpha_spec.2.1

private lemma patchBeta_pos : 0 < betaParam patchDelta patchAlpha :=
  patchAlpha_spec.2.2.1

private lemma exists_perturbed_step {C : ℝ} (hC : 0 < C) :
    ∃ x₀ : ℝ, Real.exp (Real.exp 1) ≤ x₀ ∧
      ∀ {x P₀ : ℝ} {f : ArithmeticFunction ℂ},
        x₀ ≤ x → P₀ ≤ Real.log x → IsOneBoundedCompMult f →
        (∀ p : ℕ, p.Prime → P₀ < (p : ℝ) →
          f p = counterFunc ((Real.log x) ^ (-patchAlpha)) patchDelta p) →
        ∃ x_star : ℝ,
          Real.exp ((Real.log x) ^ ((1 + 2 * betaParam patchDelta patchAlpha) / 3)) < x_star ∧
          x_star ≤ x ^ (4 * Real.log (Real.log x)) ∧
          C * (1 + Real.exp (primeReSum f x_star)) ≤
            ‖avgPartialSum
              (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x_star‖ ∧
          C * (1 + Real.exp (primeReSum f x_star)) ≤ ‖logPartialSum f x_star‖ ∧
          C * (1 + Real.log x_star *
            Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x_star ^ 2)) ≤
            ‖logPartialSum f x_star‖ :=
  (Classical.choose_spec exists_perturbed_window_counterexample).2.2 patchDelta_mem
    patchAlpha_mem hC

/-! ### Coherent Inductive Prime-Patching Stages -/

private def stageConst (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  max ((k : ℝ) + 1) (max 1 (a k))

private lemma stageConst_pos (a : ℕ → ℝ) (k : ℕ) : 0 < stageConst a k :=
  lt_of_lt_of_le zero_lt_one ((le_max_left 1 (a k)).trans (le_max_right _ _))

private lemma le_stageConst_seq (a : ℕ → ℝ) (k : ℕ) : a k ≤ stageConst a k :=
  (le_max_right 1 (a k)).trans (le_max_right _ _)

private structure PatchStage (a : ℕ → ℝ) (k : ℕ) where
  f : ArithmeticFunction ℂ
  xStar : ℝ
  hf_comp : IsOneBoundedCompMult f
  hf_unimod : ∀ p : ℕ, p.Prime → ‖f p‖ = 1
  hx_ge : (k : ℝ) + 2 ≤ xStar
  havg_ge :
    stageConst a k * (1 + Real.exp (primeReSum f xStar)) ≤
      ‖avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) xStar‖
  hlog_re_ge :
    stageConst a k * (1 + Real.exp (primeReSum f xStar)) ≤ ‖logPartialSum f xStar‖
  hlog_dist_ge :
    stageConst a k * (1 + Real.log xStar *
      Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) xStar ^ 2)) ≤
      ‖logPartialSum f xStar‖

private lemma cube_rpow_one_third {u : ℝ} (hu : 0 ≤ u) :
    (u ^ 3) ^ ((1 : ℝ) / 3) = u := by
  rw [← Real.rpow_natCast u 3, ← Real.rpow_mul hu,
    show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one]

private noncomputable def baseStage (a : ℕ → ℝ) : PatchStage a 0 := by
  have hex₀ := exists_perturbed_step (stageConst_pos a 0)
  let x₀ : ℝ := Classical.choose hex₀
  have hx₀_spec := Classical.choose_spec hex₀
  let x : ℝ := max x₀ (Real.exp 8)
  have hx_ge_x₀ : x₀ ≤ x := le_max_left _ _
  have hlog_ge : (8 : ℝ) ≤ Real.log x := by
    rw [← Real.log_exp 8]
    exact Real.log_le_log (Real.exp_pos 8) (le_max_right _ _)
  let f₀ : ArithmeticFunction ℂ :=
    counterFunc ((Real.log x) ^ (-patchAlpha)) patchDelta
  have hf₀_comp : IsOneBoundedCompMult f₀ :=
    isOneBoundedCompMult_counterFunc ((Real.log x) ^ (-patchAlpha)) patchDelta_half
  have hf₀_unimod : ∀ p : ℕ, p.Prime → ‖f₀ p‖ = 1 := fun p hp ↦ by
    dsimp only [f₀]
    rw [counterFunc_prime _ _ hp]
    exact norm_counterPrimeVal_eq_one _ patchDelta_half p
  have hex_star := hx₀_spec.2 (P₀ := 1) (f := f₀) hx_ge_x₀ (by linarith) hf₀_comp
    (fun _ _ _ ↦ rfl)
  let xStar₀ : ℝ := Classical.choose hex_star
  have hxStar₀_spec := Classical.choose_spec hex_star
  have hexp_pos : 0 < (1 + 2 * betaParam patchDelta patchAlpha) / 3 := by
    linarith [patchBeta_pos]
  have hrpow_ge1 : 1 ≤ (Real.log x) ^ ((1 + 2 * betaParam patchDelta patchAlpha) / 3) :=
    Real.one_le_rpow (by linarith) hexp_pos.le
  have hx_ge2 : ((0 : ℕ) : ℝ) + 2 ≤ xStar₀ := by
    have he1 : Real.exp 1 ≤
        Real.exp ((Real.log x) ^ ((1 + 2 * betaParam patchDelta patchAlpha) / 3)) :=
      Real.exp_le_exp.mpr hrpow_ge1
    push_cast
    linarith [Real.add_one_le_exp (1 : ℝ), he1, hxStar₀_spec.1]
  exact
    { f := f₀
      xStar := xStar₀
      hf_comp := hf₀_comp
      hf_unimod := hf₀_unimod
      hx_ge := hx_ge2
      havg_ge := hxStar₀_spec.2.2.1
      hlog_re_ge := hxStar₀_spec.2.2.2.1
      hlog_dist_ge := hxStar₀_spec.2.2.2.2 }

private noncomputable def nextStageAux (a : ℕ → ℝ) {k : ℕ} (prev : PatchStage a k) :
    { next : PatchStage a (k + 1) //
      prev.xStar + 1 < next.xStar ∧
        ∀ p : ℕ, p.Prime → (p : ℝ) ≤ prev.xStar → next.f p = prev.f p } := by
  have hprev_ge2 : 2 ≤ prev.xStar := by linarith [prev.hx_ge, Nat.cast_nonneg (α := ℝ) k]
  have hex₀ := exists_perturbed_step (stageConst_pos a (k + 1))
  let X₀ : ℝ := Classical.choose hex₀
  have hX₀_spec := Classical.choose_spec hex₀
  let u : ℝ := prev.xStar + 1
  have h1_le_u : 1 ≤ u := by dsimp only [u]; linarith
  have h1_le_u3 : 1 ≤ u ^ 3 := one_le_pow₀ h1_le_u
  have hu_le_u3 : u ≤ u ^ 3 := le_self_pow₀ h1_le_u (by omega)
  let x : ℝ := max X₀ (Real.exp (u ^ 3))
  have hx_ge_X₀ : X₀ ≤ x := le_max_left _ _
  have hu3_le_logx : u ^ 3 ≤ Real.log x := by
    rw [← Real.log_exp (u ^ 3)]
    exact Real.log_le_log (Real.exp_pos _) (le_max_right _ _)
  have hP₀_le_logx : prev.xStar ≤ Real.log x :=
    (show prev.xStar ≤ u ^ 3 by dsimp only [u] at hu_le_u3; linarith).trans hu3_le_logx
  let g : ℕ → ℂ := fun p ↦
    if (p : ℝ) ≤ prev.xStar then prev.f p
    else counterFunc ((Real.log x) ^ (-patchAlpha)) patchDelta p
  have hg_norm : ∀ p : ℕ, p.Prime → ‖g p‖ = 1 := fun p hp ↦ by
    dsimp only [g]
    split_ifs with hple
    · exact prev.hf_unimod p hp
    · rw [counterFunc_prime _ _ hp]
      exact norm_counterPrimeVal_eq_one _ patchDelta_half p
  let fNext : ArithmeticFunction ℂ := ofPrimes g
  have hfNext_unimod : ∀ p : ℕ, p.Prime → ‖fNext p‖ = 1 := fun p hp ↦ by
    dsimp only [fNext]
    rw [ofPrimes_prime g hp]
    exact hg_norm p hp
  have hfNext_comp : IsOneBoundedCompMult fNext :=
    isOneBoundedCompMult_ofPrimes fun p hp ↦ (hg_norm p hp).le
  have hfNext_eq_le : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ prev.xStar → fNext p = prev.f p :=
    fun p hp hple ↦ by
      dsimp only [fNext, g]
      rw [ofPrimes_prime _ hp]
      exact ite_eq_left hple
  have hfNext_eq_gt :
      ∀ p : ℕ, p.Prime → prev.xStar < (p : ℝ) →
        fNext p = counterFunc ((Real.log x) ^ (-patchAlpha)) patchDelta p :=
    fun p hp hpgt ↦ by
      dsimp only [fNext, g]
      rw [ofPrimes_prime _ hp]
      exact ite_eq_right (not_le.mpr hpgt)
  have hex_star := hX₀_spec.2 hx_ge_X₀ hP₀_le_logx hfNext_comp hfNext_eq_gt
  let xStarNext : ℝ := Classical.choose hex_star
  have hxStar_spec := Classical.choose_spec hex_star
  have hu_le_rpow :
      u ≤ (Real.log x) ^ ((1 + 2 * betaParam patchDelta patchAlpha) / 3) := by
    have hu_nn : 0 ≤ u := by linarith
    calc
      u = (u ^ 3) ^ ((1 : ℝ) / 3) := (cube_rpow_one_third hu_nn).symm
      _ ≤ (Real.log x) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (by positivity) hu3_le_logx (by norm_num)
      _ ≤ (Real.log x) ^ ((1 + 2 * betaParam patchDelta patchAlpha) / 3) :=
          Real.rpow_le_rpow_of_exponent_le (h1_le_u3.trans hu3_le_logx)
            (by linarith [patchBeta_pos])
  have hx_gt : prev.xStar + 1 < xStarNext := by
    have hexp_gt := Real.add_one_le_exp
      ((Real.log x) ^ ((1 + 2 * betaParam patchDelta patchAlpha) / 3))
    dsimp only [u] at hu_le_rpow
    linarith [hu_le_rpow, hexp_gt, hxStar_spec.1]
  have hx_ge_succ : ((k + 1 : ℕ) : ℝ) + 2 ≤ xStarNext := by
    push_cast
    linarith [prev.hx_ge, hx_gt]
  exact
    ⟨{ f := fNext
       xStar := xStarNext
       hf_comp := hfNext_comp
       hf_unimod := hfNext_unimod
       hx_ge := hx_ge_succ
       havg_ge := hxStar_spec.2.2.1
       hlog_re_ge := hxStar_spec.2.2.2.1
       hlog_dist_ge := hxStar_spec.2.2.2.2 },
     hx_gt, hfNext_eq_le⟩

private noncomputable def nextStage (a : ℕ → ℝ) {k : ℕ} (prev : PatchStage a k) :
    PatchStage a (k + 1) :=
  (nextStageAux a prev).1

private lemma nextStage_xStar_gt (a : ℕ → ℝ) {k : ℕ} (prev : PatchStage a k) :
    prev.xStar + 1 < (nextStage a prev).xStar :=
  (nextStageAux a prev).2.1

private lemma nextStage_f_eq_of_le (a : ℕ → ℝ) {k : ℕ} (prev : PatchStage a k) {p : ℕ}
    (hp : p.Prime) (hple : (p : ℝ) ≤ prev.xStar) :
    (nextStage a prev).f p = prev.f p :=
  (nextStageAux a prev).2.2 p hp hple

private noncomputable def buildStage (a : ℕ → ℝ) : ∀ k : ℕ, PatchStage a k
  | 0 => baseStage a
  | k + 1 => nextStage a (buildStage a k)

private lemma buildStage_xStar_strictMono (a : ℕ → ℝ) :
    StrictMono fun k : ℕ ↦ (buildStage a k).xStar :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have hgt := nextStage_xStar_gt a (buildStage a k)
    change (buildStage a k).xStar + 1 < (buildStage a (k + 1)).xStar at hgt
    linarith

private lemma buildStage_xStar_tendsto (a : ℕ → ℝ) :
    Filter.Tendsto (fun k : ℕ ↦ (buildStage a k).xStar) Filter.atTop Filter.atTop :=
  tendsto_atTop_mono
    (fun k : ℕ ↦ (by linarith [(buildStage a k).hx_ge] : (k : ℝ) ≤ (buildStage a k).xStar))
    tendsto_natCast_atTop_atTop

private lemma buildStage_f_eq_of_le (a : ℕ → ℝ) {k m : ℕ} (hkm : k ≤ m) {p : ℕ}
    (hp : p.Prime) (hple : (p : ℝ) ≤ (buildStage a k).xStar) :
    (buildStage a m).f p = (buildStage a k).f p := by
  induction m, hkm using Nat.le_induction with
  | base => rfl
  | succ n hkn ih =>
    have hmono : (buildStage a k).xStar ≤ (buildStage a n).xStar :=
      (buildStage_xStar_strictMono a).monotone hkn
    have hstep : (buildStage a (n + 1)).f p = (buildStage a n).f p :=
      nextStage_f_eq_of_le a (buildStage a n) hp (hple.trans hmono)
    exact hstep.trans ih

/-! ### Diagonal Limit Function and Infinite-Scales Counterexample -/

private noncomputable def limitFunc (a : ℕ → ℝ) : ArithmeticFunction ℂ :=
  ofPrimes fun p ↦ (buildStage a p).f p

private lemma norm_limitFunc_prime (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    ‖limitFunc a p‖ = 1 := by
  dsimp only [limitFunc]
  rw [ofPrimes_prime _ hp]
  exact (buildStage a p).hf_unimod p hp

private lemma isOneBoundedCompMult_limitFunc (a : ℕ → ℝ) :
    IsOneBoundedCompMult (limitFunc a) :=
  isOneBoundedCompMult_ofPrimes fun _ hp ↦ ((buildStage a _).hf_unimod _ hp).le

private lemma limitFunc_prime_eq_buildStage (a : ℕ → ℝ) (k : ℕ) {p : ℕ} (hp : p.Prime)
    (hple : (p : ℝ) ≤ (buildStage a k).xStar) :
    limitFunc a p = (buildStage a k).f p := by
  dsimp only [limitFunc]
  rw [ofPrimes_prime _ hp]
  rcases le_total k p with hkp | hpk
  · exact buildStage_f_eq_of_le a hkp hp hple
  · have hp_le_xp : (p : ℝ) ≤ (buildStage a p).xStar := by
      linarith [(buildStage a p).hx_ge]
    exact (buildStage_f_eq_of_le a hpk hp hp_le_xp).symm

/-- For every sequence $a : \mathbb{N} \to \mathbb{R}$, there exist a $1$-bounded completely
multiplicative function $f$ of unit modulus at every prime and a strictly increasing unbounded
sequence of scales $x^\ast : \mathbb{N} \to \mathbb{R}$ with $x^\ast(k) \ge 2$ such that at every
scale $x^\ast(k)$, both $\tilde{M}_{1 \ast f}(x^\ast(k))$ and $L_f(x^\ast(k))$ exceed
$a(k) (1 + \exp(\mathcal{R}_f(x^\ast(k))))$, and $L_f(x^\ast(k))$ exceeds
$a(k) (1 + (\log x^\ast(k)) \exp(-\mathbb{D}(f, 1; x^\ast(k))^2))$. -/
theorem exists_infinite_scales_counterexample (a : ℕ → ℝ) :
    ∃ (f : ArithmeticFunction ℂ) (x_star : ℕ → ℝ),
      IsOneBoundedCompMult f ∧
      (∀ p : ℕ, p.Prime → ‖f p‖ = 1) ∧
      StrictMono x_star ∧
      Filter.Tendsto x_star Filter.atTop Filter.atTop ∧
      (∀ k : ℕ, 2 ≤ x_star k) ∧
      ∀ k : ℕ,
        a k * (1 + Real.exp (primeReSum f (x_star k))) ≤
          ‖avgPartialSum
            (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) (x_star k)‖ ∧
        a k * (1 + Real.exp (primeReSum f (x_star k))) ≤
          ‖logPartialSum f (x_star k)‖ ∧
        a k * (1 + Real.log (x_star k) *
          Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) (x_star k) ^ 2)) ≤
          ‖logPartialSum f (x_star k)‖ := by
  let f := limitFunc a
  let x_star : ℕ → ℝ := fun k ↦ (buildStage a k).xStar
  have hf_comp : IsOneBoundedCompMult f := isOneBoundedCompMult_limitFunc a
  refine ⟨f, x_star, hf_comp, fun _ hp ↦ norm_limitFunc_prime a hp,
    buildStage_xStar_strictMono a, buildStage_xStar_tendsto a,
    fun k ↦ by linarith [(buildStage a k).hx_ge, Nat.cast_nonneg (α := ℝ) k], fun k ↦ ?_⟩
  have hprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ x_star k → f p = (buildStage a k).f p :=
    fun _ hp hple ↦ limitFunc_prime_eq_buildStage a k hp hple
  have hfk_comp := (buildStage a k).hf_comp
  have hlog_eq : logPartialSum f (x_star k) = logPartialSum (buildStage a k).f (x_star k) :=
    logPartialSum_eq_of_eq_on_primes hf_comp hfk_comp hprime
  have havg_eq :
      avgPartialSum (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) (x_star k) =
        avgPartialSum
          (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * (buildStage a k).f) n)
          (x_star k) :=
    avgPartialSum_zeta_mul_eq_of_eq_on_primes hf_comp hfk_comp hprime
  have hre_eq : primeReSum f (x_star k) = primeReSum (buildStage a k).f (x_star k) :=
    primeReSum_eq_of_eq_on_primes hprime
  have hdist_eq :
      Pretentious.distance f (Pretentious.archTwist 0) (x_star k) =
        Pretentious.distance (buildStage a k).f (Pretentious.archTwist 0) (x_star k) :=
    distance_eq_of_eq_on_primes hprime
  have hx_ge2 : 2 ≤ x_star k := by
    linarith [(buildStage a k).hx_ge, Nat.cast_nonneg (α := ℝ) k]
  have hlog_nn : 0 ≤ Real.log (x_star k) := Real.log_nonneg (by linarith)
  have hB1_nn : 0 ≤ 1 + Real.exp (primeReSum f (x_star k)) := by positivity
  have hB2_nn :
      0 ≤ 1 + Real.log (x_star k) *
        Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) (x_star k) ^ 2) :=
    add_nonneg zero_le_one (mul_nonneg hlog_nn (Real.exp_pos _).le)
  have ha_le : a k ≤ stageConst a k := le_stageConst_seq a k
  refine ⟨?_, ?_, ?_⟩
  · calc
      a k * (1 + Real.exp (primeReSum f (x_star k)))
        ≤ stageConst a k * (1 + Real.exp (primeReSum f (x_star k))) :=
          mul_le_mul_of_nonneg_right ha_le hB1_nn
      _ = stageConst a k * (1 + Real.exp (primeReSum (buildStage a k).f (x_star k))) := by
          rw [hre_eq]
      _ ≤ ‖avgPartialSum
            (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * (buildStage a k).f) n)
            (x_star k)‖ := (buildStage a k).havg_ge
      _ = ‖avgPartialSum
            (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) (x_star k)‖ := by
          rw [havg_eq]
  · calc
      a k * (1 + Real.exp (primeReSum f (x_star k)))
        ≤ stageConst a k * (1 + Real.exp (primeReSum f (x_star k))) :=
          mul_le_mul_of_nonneg_right ha_le hB1_nn
      _ = stageConst a k * (1 + Real.exp (primeReSum (buildStage a k).f (x_star k))) := by
          rw [hre_eq]
      _ ≤ ‖logPartialSum (buildStage a k).f (x_star k)‖ := (buildStage a k).hlog_re_ge
      _ = ‖logPartialSum f (x_star k)‖ := by rw [hlog_eq]
  · calc
      a k * (1 + Real.log (x_star k) *
          Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) (x_star k) ^ 2))
        ≤ stageConst a k * (1 + Real.log (x_star k) *
            Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) (x_star k) ^ 2)) :=
          mul_le_mul_of_nonneg_right ha_le hB2_nn
      _ = stageConst a k * (1 + Real.log (x_star k) *
            Real.exp
              (-Pretentious.distance (buildStage a k).f (Pretentious.archTwist 0)
                (x_star k) ^ 2)) := by rw [hdist_eq]
      _ ≤ ‖logPartialSum (buildStage a k).f (x_star k)‖ := (buildStage a k).hlog_dist_ge
      _ = ‖logPartialSum f (x_star k)‖ := by rw [hlog_eq]

/-! ### Unbounded Limsup Ratios and Disproof of Goldmakher's Conjecture -/

private lemma limsup_ereal_eq_top_of_tendsto {u : ℝ → ℝ} {xStar : ℕ → ℝ}
    (htend : Filter.Tendsto xStar Filter.atTop Filter.atTop)
    (hub : ∀ k : ℕ, (k : ℝ) + 1 ≤ u (xStar k)) :
    Filter.limsup (fun x : ℝ ↦ (u x : EReal)) Filter.atTop = ⊤ := by
  have hge : ∀ r : ℝ, (r : EReal) ≤ Filter.limsup (fun x : ℝ ↦ (u x : EReal)) Filter.atTop := by
    intro r
    refine Filter.le_limsup_of_frequently_le ?_
    rw [Filter.frequently_atTop]
    intro B
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp htend B)
    let k : ℕ := max N₁ ⌈r⌉₊
    have hk_ge_r : r ≤ (k : ℝ) + 1 := by
      have hr_le : r ≤ (⌈r⌉₊ : ℝ) := Nat.le_ceil r
      have hceil_le : (⌈r⌉₊ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (le_max_right N₁ ⌈r⌉₊)
      linarith
    exact ⟨xStar k, hN₁ k (le_max_left N₁ ⌈r⌉₊),
      EReal.coe_le_coe_iff.mpr (hk_ge_r.trans (hub k))⟩
  generalize Filter.limsup (fun x : ℝ ↦ (u x : EReal)) Filter.atTop = y at hge
  induction y using EReal.rec with
  | bot =>
    exfalso
    exact absurd (hge 0) (by simp)
  | coe s =>
    exfalso
    have hs : s + 1 ≤ s := EReal.coe_le_coe_iff.mp (hge (s + 1))
    linarith
  | top => rfl

/-- There exists a $1$-bounded completely multiplicative arithmetic function $f$ of unit modulus at
every prime such that the `EReal`-valued upper limits as $x \to \infty$ of
$\|L_f(x)\| / (1 + (\log x) \exp(-\mathbb{D}(f, 1; x)^2))$,
$\|L_f(x)\| / (1 + \exp(\mathcal{R}_f(x)))$, and
$\|\tilde{M}_{1 \ast f}(x)\| / (1 + \exp(\mathcal{R}_f(x)))$ are all infinite. -/
theorem exists_limsup_logPartialSum_ratio_eq_top :
    ∃ f : ArithmeticFunction ℂ,
      IsOneBoundedCompMult f ∧
      (∀ p : ℕ, p.Prime → ‖f p‖ = 1) ∧
      Filter.limsup
        (fun x : ℝ ↦
          ((‖logPartialSum f x‖ /
            (1 + Real.log x *
              Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) x ^ 2)) : ℝ) : EReal))
        Filter.atTop = ⊤ ∧
      Filter.limsup
        (fun x : ℝ ↦
          ((‖logPartialSum f x‖ / (1 + Real.exp (primeReSum f x)) : ℝ) : EReal))
        Filter.atTop = ⊤ ∧
      Filter.limsup
        (fun x : ℝ ↦
          ((‖avgPartialSum
              (fun n ↦ ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * f) n) x‖ /
            (1 + Real.exp (primeReSum f x)) : ℝ) : EReal))
        Filter.atTop = ⊤ := by
  obtain ⟨f, x_star, hf_comp, hf_unimod, _, htend, hx_ge2, hbounds⟩ :=
    exists_infinite_scales_counterexample fun k : ℕ ↦ (k : ℝ) + 1
  refine ⟨f, hf_comp, hf_unimod, ?_, ?_, ?_⟩
  · refine limsup_ereal_eq_top_of_tendsto htend fun k ↦ ?_
    have hlog_nn : 0 ≤ Real.log (x_star k) := Real.log_nonneg (by linarith [hx_ge2 k])
    have hpos :
        0 < 1 + Real.log (x_star k) *
          Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) (x_star k) ^ 2) :=
      add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hlog_nn (Real.exp_pos _).le)
    exact (le_div_iff₀ hpos).mpr (hbounds k).2.2
  · refine limsup_ereal_eq_top_of_tendsto htend fun k ↦ ?_
    have hpos : 0 < 1 + Real.exp (primeReSum f (x_star k)) := by positivity
    exact (le_div_iff₀ hpos).mpr (hbounds k).2.1
  · refine limsup_ereal_eq_top_of_tendsto htend fun k ↦ ?_
    have hpos : 0 < 1 + Real.exp (primeReSum f (x_star k)) := by positivity
    exact (le_div_iff₀ hpos).mpr (hbounds k).1

/-- The $y = x$ averaged Dirichlet-convolution consequence of Goldmakher's conjecture is false:
there is no bound $\|\tilde{M}_{1 \ast f}(x)\| \ll_f 1 + \exp(\mathcal{R}_f(x))$ valid for every
$1$-bounded completely multiplicative function $f$ and all $x \ge 1$. -/
theorem not_altGoldmakherConjecture : ¬ AltGoldmakherConjecture := by
  intro hAlt
  rw [AltGoldmakherConjecture_def] at hAlt
  obtain ⟨f, x_star, hf_comp, _, _, _, hx_ge2, hbounds⟩ :=
    exists_infinite_scales_counterexample fun k : ℕ ↦ (k : ℝ) + 1
  obtain ⟨C, _, hC_bd⟩ := hAlt f hf_comp
  let k : ℕ := ⌈C⌉₊
  have hx1 : 1 ≤ x_star k := by linarith [hx_ge2 k]
  have hupper := hC_bd hx1
  have hlower := (hbounds k).1
  have hpos : 0 < 1 + Real.exp (primeReSum f (x_star k)) := by positivity
  have hC_lt : C < (k : ℝ) + 1 := by linarith [Nat.le_ceil C]
  have hstrict :
      C * (1 + Real.exp (primeReSum f (x_star k))) <
        ((k : ℝ) + 1) * (1 + Real.exp (primeReSum f (x_star k))) :=
    mul_lt_mul_of_pos_right hC_lt hpos
  linarith

/-- Goldmakher's conjecture is false: there exists a $1$-bounded completely multiplicative
function $f$ for which no constant $C > 0$ bounds the $y$-smooth logarithmic partial sums
$\|L_f(x, y)\|$ by $C (1 + (\log y) \exp(-\mathbb{D}(f, 1; y)^2))$ across all $1 \le y \le x$. -/
theorem not_goldmakherConjecture : ¬ GoldmakherConjecture := by
  intro hGold
  rw [GoldmakherConjecture_def] at hGold
  obtain ⟨f, x_star, hf_comp, _, _, _, hx_ge2, hbounds⟩ :=
    exists_infinite_scales_counterexample fun k : ℕ ↦ (k : ℝ) + 1
  obtain ⟨C, _, hC_bd⟩ := hGold f hf_comp
  let k : ℕ := ⌈C⌉₊
  have hx1 : 1 ≤ x_star k := by linarith [hx_ge2 k]
  have hupper := hC_bd hx1 le_rfl
  rw [smoothLogPartialSum_self_eq_logPartialSum f hx1] at hupper
  have hlower := (hbounds k).2.2
  have hlog_nn : 0 ≤ Real.log (x_star k) := Real.log_nonneg hx1
  have hpos :
      0 < 1 + Real.log (x_star k) *
        Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) (x_star k) ^ 2) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hlog_nn (Real.exp_pos _).le)
  have hC_lt : C < (k : ℝ) + 1 := by linarith [Nat.le_ceil C]
  have hstrict :
      C * (1 + Real.log (x_star k) *
          Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) (x_star k) ^ 2)) <
        ((k : ℝ) + 1) * (1 + Real.log (x_star k) *
          Real.exp (-Pretentious.distance f (Pretentious.archTwist 0) (x_star k) ^ 2)) :=
    mul_lt_mul_of_pos_right hC_lt hpos
  linarith

end Papers.arxiv_2605_29111
