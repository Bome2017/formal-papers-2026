module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rinaldo B. Schinazi, "How far from the edge
   need a population be to survive? A probability model", arXiv:2602.08712,
   https://arxiv.org/abs/2602.08712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_08712.Construction
public import Papers.arxiv_2602_08712.LiggettMatrix

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Non-Explosion, Genealogical Survival Equivalence, and Multi-Type Survival Dichotomy

This module establishes under standard Lean axioms the non-explosion of the continuous-time
branching random walk, the almost-sure equivalence between continuous-time population survival and
genealogical generation survival, monotonicity of the survival probability in the birth rate,
general extinction (`ρ ≤ 1`) and supercritical survival (`ρ > 1`) criteria via positive
eigenfunctions, and the complete survival dichotomies on `ℤ` and finite boxes `I_N = [-N, N] ∩ ℤ`
(including the Athreya–Ney spectral characterization) for `arXiv:2602.08712`.

## Main declarations

* `Papers.«arxiv-2602.08712».ae_finite_bornBefore`,
  `Papers.«arxiv-2602.08712».ae_finite_totalAliveParticles`,
  `Papers.«arxiv-2602.08712».ae_finite_aliveParticles`,
  `Papers.«arxiv-2602.08712».ae_finite_bornGenParticles`: almost-sure non-explosion and
  simultaneous finiteness of born/alive particle sets across all times and generations.
* `Papers.«arxiv-2602.08712».survivesOn_ae_eq_forall_one_le_popCount`,
  `Papers.«arxiv-2602.08712».survivesOn_boxSet_ae_eq_forall_one_le_boxPopCount`: guarded
  equivalence between survival and `1 ≤ popCount` / `1 ≤ boxPopCount`.
* `Papers.«arxiv-2602.08712».genSurvivesOn`,
  `Papers.«arxiv-2602.08712».survivesOn_ae_eq_genSurvivesOn`,
  `Papers.«arxiv-2602.08712».measure_survivesOn_mono_rate`: genealogical generation survival
  equivalence and birth-rate monotonicity of survival probability.
* `Papers.«arxiv-2602.08712».diesOutOn_of_subharmonic`,
  `Papers.«arxiv-2602.08712».survivesOn_pos_of_superharmonic`: unified extinction (`ρ ≤ 1`) and
  supercritical survival (`ρ > 1`) theorems for positive eigenfunctions.
* `Papers.«arxiv-2602.08712».survives_univ_pos_iff`,
  `Papers.«arxiv-2602.08712».diesOut_boxSet_of_le_criticalRateAlg`,
  `Papers.«arxiv-2602.08712».survives_boxSet_pos_iff_criticalRateAlg_lt`,
  `Papers.«arxiv-2602.08712».survives_boxSet_pos_iff_exists_pos_eigenvalue`: whole-line `1 / 2`
  dichotomy, finite-box `λ_c(N)` dichotomy (including critical extinction), and Athreya–Ney
  eigenvalue criterion.

## Source correspondence

* Section 4.2 (`main_15.tex`, lines 99–104): monotonicity of survival probability in `λ`.
* Section 4.3 (`main_15.tex`, lines 105–140): whole-line survival threshold `1 / 2`, box
  survival dichotomy at `λ_c(N)` including `λ = λ_c(N)`, and Athreya–Ney positive eigenvalue
  criterion for `A_N(λ)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_08712

/-! ### 1. Exponential Laplace Non-Explosion and Simultaneous Finiteness -/

private lemma measurePreserving_eval_clockStreamMeasure (k : ℕ) :
    MeasurePreserving (fun w : ℕ → ℝ ↦ w k)
      clockStreamMeasure (ProbabilityTheory.expMeasure 1) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  rw [clockStreamMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1) k

private lemma measurePreserving_eval_singleTreeMeasure (u : List BrwStep) :
    MeasurePreserving (fun ω : SingleTreeSample ↦ ω u) singleTreeMeasure nodeLocalMeasure := by
  rw [singleTreeMeasure_def]
  exact measurePreserving_eval_infinitePi (fun _ : List BrwStep ↦ nodeLocalMeasure) u

private lemma lintegral_exp_neg_mul_max_expMeasure {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp (-c * max x 0)) ∂(ProbabilityTheory.expMeasure 1) =
      ENNReal.ofReal (1 / (1 + c)) := by
  have hc1 : -c < 1 := by linarith
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-c * x)) (ProbabilityTheory.expMeasure 1) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr hc1
  have hae : (fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-c * max x 0)))
      =ᵐ[ProbabilityTheory.expMeasure 1]
      fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-c * x)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [max_eq_left hx.le]
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hmgf : ∫ x : ℝ, Real.exp (-c * x) ∂(ProbabilityTheory.expMeasure 1) =
      ProbabilityTheory.mgf id (ProbabilityTheory.expMeasure 1) (-c) := rfl
  rw [hmgf, TauCeti.Probability.mgf_id_expMeasure one_pos hc1]
  ring_nf

private lemma lintegral_exp_neg_partialInterarrivalSum {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ∫⁻ w : ℕ → ℝ, ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w))
      ∂clockStreamMeasure = (ENNReal.ofReal (1 / (1 + c))) ^ n := by
  induction n with
  | zero =>
    simp only [partialInterarrivalSum_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      lintegral_const, measure_univ, mul_one, pow_zero]
  | succ n ih =>
    have hsplit : (fun w : ℕ → ℝ ↦
          ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum (n + 1) w))) =
        (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w))) *
          (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * max (w n) 0))) := by
      ext w
      rw [Pi.mul_apply, partialInterarrivalSum_succ, mul_add, Real.exp_add,
        ENNReal.ofReal_mul (Real.exp_pos _).le]
    let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
    have hind_pref : IndepFun (fun w (i : Fin n) ↦ w i.1) (fun w : ℕ → ℝ ↦ w n)
        clockStreamMeasure := by
      rw [clockStreamMeasure_def]
      exact (TauCeti.Probability.iIndepFun_eval_infinitePi
        (fun _ : ℕ ↦ ProbabilityTheory.expMeasure 1)).indepFun_prefix
        (fun i ↦ measurable_pi_apply i) n
    have hφ : Measurable fun z : Fin n → ℝ ↦
        ENNReal.ofReal (Real.exp (-c * ∑ j : Fin n, max (z j) 0)) := by
      refine Measurable.ennreal_ofReal
        (Real.measurable_exp.comp (measurable_const_mul (-c) |>.comp ?_))
      exact Finset.measurable_fun_sum _ fun j _ ↦ (measurable_pi_apply j).max measurable_const
    have hψ : Measurable fun x : ℝ ↦ ENNReal.ofReal (Real.exp (-c * max x 0)) :=
      Measurable.ennreal_ofReal (Real.measurable_exp.comp
        (measurable_const_mul (-c) |>.comp (measurable_id.max measurable_const)))
    have hind_fn : IndepFun
        (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w)))
        (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * max (w n) 0))) clockStreamMeasure := by
      have hcomp : (fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w))) =
          (fun z : Fin n → ℝ ↦ ENNReal.ofReal (Real.exp (-c * ∑ j : Fin n, max (z j) 0))) ∘
            (fun w (i : Fin n) ↦ w i.1) := by
        ext w
        simp only [Function.comp_apply, partialInterarrivalSum_def]
        rw [Fin.sum_univ_eq_sum_range (fun j ↦ max (w j) 0) n]
      rw [hcomp]
      exact hind_pref.comp hφ hψ
    have hm1 : Measurable fun w : ℕ → ℝ ↦
        ENNReal.ofReal (Real.exp (-c * partialInterarrivalSum n w)) :=
      Measurable.ennreal_ofReal (Real.measurable_exp.comp
        (measurable_const_mul (-c) |>.comp (measurable_partialInterarrivalSum n)))
    have hm2 : Measurable fun w : ℕ → ℝ ↦ ENNReal.ofReal (Real.exp (-c * max (w n) 0)) :=
      hψ.comp (measurable_pi_apply n)
    rw [hsplit,
      ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun hm1 hm2 hind_fn,
      ih, (measurePreserving_eval_clockStreamMeasure n).lintegral_comp hψ,
      lintegral_exp_neg_mul_max_expMeasure hc, pow_succ]

private lemma lintegral_exp_neg_birthArrivalAge {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 ≤ θ)
    (dir : Bool) (k : ℕ) :
    ∫⁻ loc : NodeLocalSample, ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam loc dir k))
      ∂nodeLocalMeasure = (ENNReal.ofReal (lam / (lam + θ))) ^ (k + 1) := by
  have heq : (fun loc : NodeLocalSample ↦
      ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam loc dir k))) =
      fun loc : NodeLocalSample ↦ ENNReal.ofReal
        (Real.exp (-(θ / lam) * partialInterarrivalSum (k + 1) (dirStream loc dir))) := by
    ext loc
    rw [birthArrivalAge_def, ite_eq_left hlam]
    congr 2; field_simp [hlam.ne']
  have hm : Measurable fun w : ℕ → ℝ ↦
      ENNReal.ofReal (Real.exp (-(θ / lam) * partialInterarrivalSum (k + 1) w)) :=
    Measurable.ennreal_ofReal (Real.measurable_exp.comp
      (measurable_const_mul (-(θ / lam)) |>.comp (measurable_partialInterarrivalSum (k + 1))))
  rw [heq, (measurePreserving_dirStream dir).lintegral_comp hm,
    lintegral_exp_neg_partialInterarrivalSum (div_nonneg hθ hlam.le) (k + 1)]
  congr 2; field_simp [hlam.ne']

private lemma tsum_lintegral_exp_neg_birthArrivalAge {lam θ : ℝ} (hlam : 0 < lam) (hθ : 0 < θ) :
    ∑' s : BrwStep, ∫⁻ loc : NodeLocalSample,
      ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam loc s.1 s.2)) ∂nodeLocalMeasure =
      ENNReal.ofReal (2 * lam / θ) := by
  have hr_eq : 1 - ENNReal.ofReal (lam / (lam + θ)) = ENNReal.ofReal (θ / (lam + θ)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; field_simp; ring
  have hinner (dir : Bool) : ∑' k : ℕ, ∫⁻ loc : NodeLocalSample,
      ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam loc dir k)) ∂nodeLocalMeasure =
      ENNReal.ofReal (lam / θ) := by
    simp_rw [lintegral_exp_neg_birthArrivalAge hlam hθ.le dir, ENNReal.tsum_geometric_add_one,
      hr_eq, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < θ / (lam + θ)),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ lam / (lam + θ))]
    congr 1; field_simp
  rw [tsum_prod', show (fun a : Bool ↦ ∑' b : ℕ, ∫⁻ loc : NodeLocalSample,
      ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam loc a b)) ∂nodeLocalMeasure) =
      fun _ ↦ ENNReal.ofReal (lam / θ) from funext hinner, tsum_fintype, Fintype.sum_bool,
    ← two_mul, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private def listConsEquiv (n : ℕ) :
    {u : List BrwStep // u.length = n + 1} ≃ BrwStep × {v : List BrwStep // v.length = n} where
  toFun
    | ⟨[], hu⟩ => absurd hu (Nat.succ_ne_zero n).symm
    | ⟨s :: v, hu⟩ => (s, ⟨v, Nat.succ.inj hu⟩)
  invFun p := ⟨p.1 :: p.2.1, by simp [p.2.2]⟩
  left_inv
    | ⟨[], hu⟩ => absurd hu (Nat.succ_ne_zero n).symm
    | ⟨_ :: _, _⟩ => rfl
  right_inv
    | (_, ⟨_, _⟩) => rfl

private def listUnitEquiv : {u : List BrwStep // u.length = 0} ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨[], rfl⟩
  left_inv
    | ⟨[], _⟩ => rfl
    | ⟨_ :: _, hu⟩ => by simp at hu
  right_inv _ := rfl

private def genExpSum (S : Set ℤ) (lam θ : ℝ) (x₀ : ℤ) (n : ℕ) (ω : SingleTreeSample) : ℝ≥0∞ :=
  by
    classical
    exact ∑' u : {u : List BrwStep // u.length = n},
      if isBornTree S lam ω x₀ u.1 then ENNReal.ofReal (Real.exp (-θ * birthTimeTree lam ω u.1))
      else 0

private lemma measurable_genExpSum (S : Set ℤ) (lam θ : ℝ) (x₀ : ℤ) (n : ℕ) :
    Measurable (genExpSum S lam θ x₀ n) := by
  classical
  refine Measurable.tsum fun u ↦ Measurable.ite (measurableSet_isBornTree S lam x₀ u.1)
    (Measurable.ennreal_ofReal (Real.measurable_exp.comp
      (measurable_const_mul (-θ) |>.comp (measurable_birthTimeTree lam u.1)))) measurable_const

private lemma lintegral_genExpSum_le_half_pow {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (x₀ : ℤ) :
    ∫⁻ ω : SingleTreeSample, genExpSum Set.univ lam (4 * lam + 1) x₀ n ω ∂singleTreeMeasure ≤
      (1 / 2 : ℝ≥0∞) ^ n := by
  classical
  set θ : ℝ := 4 * lam + 1
  have hθ : 0 < θ := by positivity
  induction n generalizing x₀ with
  | zero =>
    have hconst : genExpSum Set.univ lam θ x₀ 0 = fun _ ↦ 1 := by
      ext ω
      rw [genExpSum, ← Equiv.tsum_eq listUnitEquiv.symm]
      simp [listUnitEquiv]
    rw [hconst, lintegral_const, measure_univ, mul_one, pow_zero]
  | succ n ih =>
    have hstep : ∀ ω : SingleTreeSample, genExpSum Set.univ lam θ x₀ (n + 1) ω ≤
        ∑' s : BrwStep, ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam (ω []) s.1 s.2)) *
          genExpSum Set.univ lam θ (x₀ + dirStep s.1) n (treeShift s ω) := by
      intro ω
      rw [genExpSum, ← Equiv.tsum_eq (listConsEquiv n).symm, tsum_prod']
      refine tsum_le_tsum fun s ↦ ?_
      dsimp only [genExpSum]
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun v ↦ ?_
      change (if isBornTree Set.univ lam ω x₀ (s :: v.1) then
          ENNReal.ofReal (Real.exp (-θ * birthTimeTree lam ω (s :: v.1))) else 0) ≤
        ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam (ω []) s.1 s.2)) *
          (if isBornTree Set.univ lam (treeShift s ω) (x₀ + dirStep s.1) v.1 then
            ENNReal.ofReal (Real.exp (-θ * birthTimeTree lam (treeShift s ω) v.1)) else 0)
      rw [isBornTree_cons, birthTimeTree_cons, ite_eq_left hlam]
      by_cases h1 : birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω [])
      · by_cases h2 : isBornTree Set.univ lam (treeShift s ω) (x₀ + dirStep s.1) v.1
        · simp only [Set.mem_univ, hlam, h1, h2, and_self, ↓reduceIte]
          rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        · simp [h2]
      · simp [h1]
    have hint_s (s : BrwStep) :
        ∫⁻ ω : SingleTreeSample,
          ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam (ω []) s.1 s.2)) *
            genExpSum Set.univ lam θ (x₀ + dirStep s.1) n (treeShift s ω) ∂singleTreeMeasure ≤
        (∫⁻ loc : NodeLocalSample,
          ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam loc s.1 s.2)) ∂nodeLocalMeasure) *
          (1 / 2 : ℝ≥0∞) ^ n := by
      have hm1 : Measurable fun loc : NodeLocalSample ↦
          ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam loc s.1 s.2)) :=
        Measurable.ennreal_ofReal (Real.measurable_exp.comp
          (measurable_const_mul (-θ) |>.comp (measurable_birthArrivalAge lam s.1 s.2)))
      have hm2 : Measurable fun sub : BrwStep → SingleTreeSample ↦
          genExpSum Set.univ lam θ (x₀ + dirStep s.1) n (sub s) :=
        (measurable_genExpSum Set.univ lam θ (x₀ + dirStep s.1) n).comp (measurable_pi_apply s)
      have hind : IndepFun
          (fun ω : SingleTreeSample ↦
            ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam (ω []) s.1 s.2)))
          (fun ω : SingleTreeSample ↦
            genExpSum Set.univ lam θ (x₀ + dirStep s.1) n (treeShift s ω))
          singleTreeMeasure :=
        indepFun_root_treeShift.comp hm1 hm2
      have hmul := ProbabilityTheory.lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
        (hm1.comp (measurable_pi_apply []))
        ((measurable_genExpSum _ _ _ _ _).comp (measurable_treeShift s)) hind
      dsimp only [Function.comp_def, Pi.mul_apply] at hmul
      rw [hmul, (measurePreserving_eval_singleTreeMeasure []).lintegral_comp hm1,
        (measurePreserving_treeShift s).lintegral_comp (measurable_genExpSum _ _ _ _ _)]
      gcongr
      exact ih (x₀ + dirStep s.1)
    have hm_sum (s : BrwStep) : Measurable fun ω : SingleTreeSample ↦
        ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam (ω []) s.1 s.2)) *
          genExpSum Set.univ lam θ (x₀ + dirStep s.1) n (treeShift s ω) :=
      (Measurable.ennreal_ofReal (Real.measurable_exp.comp (measurable_const_mul (-θ) |>.comp
        ((measurable_birthArrivalAge lam s.1 s.2).comp (measurable_pi_apply []))))).mul
        ((measurable_genExpSum Set.univ lam θ (x₀ + dirStep s.1) n).comp (measurable_treeShift s))
    calc
      ∫⁻ ω, genExpSum Set.univ lam θ x₀ (n + 1) ω ∂singleTreeMeasure
          ≤ ∫⁻ ω, ∑' s : BrwStep,
              ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam (ω []) s.1 s.2)) *
                genExpSum Set.univ lam θ (x₀ + dirStep s.1) n (treeShift s ω)
              ∂singleTreeMeasure := lintegral_mono hstep
      _ = ∑' s : BrwStep, ∫⁻ ω,
            ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam (ω []) s.1 s.2)) *
              genExpSum Set.univ lam θ (x₀ + dirStep s.1) n (treeShift s ω) ∂singleTreeMeasure :=
            lintegral_tsum fun s ↦ (hm_sum s).aemeasurable
      _ ≤ ∑' s : BrwStep,
            (∫⁻ loc, ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam loc s.1 s.2))
              ∂nodeLocalMeasure) * (1 / 2 : ℝ≥0∞) ^ n := tsum_le_tsum hint_s
      _ = (∑' s : BrwStep,
            ∫⁻ loc, ENNReal.ofReal (Real.exp (-θ * birthArrivalAge lam loc s.1 s.2))
              ∂nodeLocalMeasure) * (1 / 2 : ℝ≥0∞) ^ n := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (2 * lam / θ) * (1 / 2 : ℝ≥0∞) ^ n := by
            rw [tsum_lintegral_exp_neg_birthArrivalAge hlam hθ]
      _ ≤ (1 / 2 : ℝ≥0∞) * (1 / 2 : ℝ≥0∞) ^ n := by
            have hle : 2 * lam / θ ≤ 1 / 2 := by
              rw [div_le_div_iff₀ hθ two_pos]; dsimp [θ]; linarith
            rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
              rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]]
            exact mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _
      _ = (1 / 2 : ℝ≥0∞) ^ (n + 1) := by rw [pow_succ']

private lemma ae_finite_bornBefore_singleTree {lam : ℝ} (hlam : 0 < lam) (x₀ : ℤ) :
    ∀ᵐ ω ∂singleTreeMeasure, ∀ t : ℝ,
      {u : List BrwStep | isBornTree Set.univ lam ω x₀ u ∧ birthTimeTree lam ω u ≤ t}.Finite := by
  classical
  set θ : ℝ := 4 * lam + 1
  have hθ : 0 < θ := by positivity
  have htot : ∫⁻ ω : SingleTreeSample, (∑' n : ℕ, genExpSum Set.univ lam θ x₀ n ω)
      ∂singleTreeMeasure < ⊤ := by
    rw [lintegral_tsum fun n ↦ (measurable_genExpSum Set.univ lam θ x₀ n).aemeasurable]
    refine (tsum_le_tsum fun n ↦ lintegral_genExpSum_le_half_pow hlam n x₀).trans_lt ?_
    rw [show (1 / 2 : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) by norm_num, ENNReal.tsum_geometric_two]
    exact ENNReal.coe_lt_top
  have hae : ∀ᵐ ω ∂singleTreeMeasure, ∑' n : ℕ, genExpSum Set.univ lam θ x₀ n ω < ⊤ :=
    ae_lt_top (Measurable.tsum fun n ↦ measurable_genExpSum Set.univ lam θ x₀ n) htot.ne
  filter_upwards [hae] with ω hω t
  have hsigma : (∑' u : List BrwStep, if isBornTree Set.univ lam ω x₀ u then
      ENNReal.ofReal (Real.exp (-θ * birthTimeTree lam ω u)) else 0) =
      ∑' n : ℕ, genExpSum Set.univ lam θ x₀ n ω := by
    let e : (Σ n : ℕ, {u : List BrwStep // u.length = n}) ≃ List BrwStep :=
      ⟨fun p ↦ p.2.1, fun u ↦ ⟨u.length, ⟨u, rfl⟩⟩, fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [← Equiv.tsum_eq e]
    exact tsum_sigma' (β := fun n ↦ {u : List BrwStep // u.length = n})
      fun p ↦ if isBornTree Set.univ lam ω x₀ p.2.1 then
        ENNReal.ofReal (Real.exp (-θ * birthTimeTree lam ω p.2.1)) else 0
  by_contra hinf
  set S_tot := ∑' n : ℕ, genExpSum Set.univ lam θ x₀ n ω
  set c₀ := ENNReal.ofReal (Real.exp (-θ * t))
  have hc₀_pos : 0 < c₀ := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hc₀_ne : c₀ ≠ 0 := hc₀_pos.ne'
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt hc₀_ne hω.ne
  obtain ⟨s, hs_sub, hs_card⟩ := (Set.Infinite.exists_subset_card_eq hinf M)
  have hsum_le : (M : ℝ≥0∞) * c₀ ≤ S_tot := by
    calc
      (M : ℝ≥0∞) * c₀ = ∑ _u ∈ s, c₀ := by rw [Finset.sum_const, nsmul_eq_mul, hs_card]
      _ ≤ ∑ u ∈ s, (if isBornTree Set.univ lam ω x₀ u then
            ENNReal.ofReal (Real.exp (-θ * birthTimeTree lam ω u)) else 0) := by
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hu' := hs_sub hu
          rw [Set.mem_ofPred_eq] at hu'
          rw [ite_eq_left hu'.1]
          exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hu'.2]))
      _ ≤ S_tot := by rw [← hsigma]; exact sum_le_tsum s
  exact absurd (hM.trans_le hsum_le) (lt_irrefl _)

/-- Almost surely under `brwMeasure`, for every real time `t : ℝ`, only finitely many genealogical
particles across all initial ancestors are born on or before time `t`. -/
theorem ae_finite_bornBefore (η₀ : ℤ →₀ ℕ) (lam : ℝ) :
    ∀ᵐ ω ∂brwMeasure, ∀ t : ℝ,
      {q : InitParticle × List BrwStep | q.1.2 < η₀ q.1.1 ∧
        isBornTree Set.univ lam (ω q.1) q.1.1 q.2 ∧ birthTimeTree lam (ω q.1) q.2 ≤ t}.Finite := by
  by_cases hlam : 0 < lam
  · have hae : ∀ᵐ ω ∂brwMeasure, ∀ p ∈ (activeInitFinset η₀ : Set InitParticle), ∀ t : ℝ,
        {u : List BrwStep | isBornTree Set.univ lam (ω p) p.1 u ∧
          birthTimeTree lam (ω p) u ≤ t}.Finite := by
      rw [ae_ball_iff (activeInitFinset η₀).finite_toSet.countable]
      intro p _
      exact (measurePreserving_eval_brwMeasure p).quasiMeasurePreserving.ae
        (ae_finite_bornBefore_singleTree hlam p.1)
    filter_upwards [hae] with ω hω t
    have hsub : {q : InitParticle × List BrwStep | q.1.2 < η₀ q.1.1 ∧
        isBornTree Set.univ lam (ω q.1) q.1.1 q.2 ∧ birthTimeTree lam (ω q.1) q.2 ≤ t} ⊆
        ⋃ p ∈ activeInitFinset η₀, (fun u ↦ (p, u)) ''
          {u : List BrwStep | isBornTree Set.univ lam (ω p) p.1 u ∧
            birthTimeTree lam (ω p) u ≤ t} := by
      rintro ⟨p, u⟩ ⟨hp, hborn, hle⟩
      exact Set.mem_biUnion (mem_activeInitFinset_iff.mpr hp) ⟨u, ⟨hborn, hle⟩, rfl⟩
    exact ((activeInitFinset η₀).finite_toSet.biUnion fun p hp ↦
      (hω p (Finset.mem_coe.mpr hp) t).image _).subset hsub
  · filter_upwards with ω t
    have hsub : {q : InitParticle × List BrwStep | q.1.2 < η₀ q.1.1 ∧
        isBornTree Set.univ lam (ω q.1) q.1.1 q.2 ∧ birthTimeTree lam (ω q.1) q.2 ≤ t} ⊆
        (fun p : InitParticle ↦ (p, [])) '' (activeInitFinset η₀ : Set InitParticle) := by
      rintro ⟨p, _ | ⟨s, u⟩⟩ ⟨hp, hborn, _⟩
      · exact ⟨p, mem_activeInitFinset_iff.mpr hp, rfl⟩
      · rw [isBornTree_cons] at hborn; exact absurd hborn.2.1 hlam
    exact ((activeInitFinset η₀).finite_toSet.image _).subset hsub

/-- Almost surely under `brwMeasure`, simultaneously for all `t : ℝ`, the total alive population
`totalAliveParticles η₀ S lam t ω` is finite. -/
theorem ae_finite_totalAliveParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    ∀ᵐ ω ∂brwMeasure, ∀ t : ℝ, (totalAliveParticles η₀ S lam t ω).Finite := by
  filter_upwards [ae_finite_bornBefore η₀ lam] with ω hω t
  refine (hω t).subset fun q hq ↦ ?_
  rw [mem_totalAliveParticles_iff, isAliveTreeAt_def] at hq
  exact ⟨hq.1, isBornTree_mono_domain (Set.subset_univ S) hq.2.1, hq.2.2.1⟩

/-- Almost surely under `brwMeasure`, simultaneously for all `t : ℝ` and `x : ℤ`, the site alive
population `aliveParticles η₀ S lam t x ω` is finite. -/
theorem ae_finite_aliveParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    ∀ᵐ ω ∂brwMeasure, ∀ (t : ℝ) (x : ℤ), (aliveParticles η₀ S lam t x ω).Finite := by
  filter_upwards [ae_finite_totalAliveParticles η₀ S lam] with ω hω t x
  exact (hω t).subset (aliveParticles_subset_totalAliveParticles η₀ S lam t x ω)

private lemma ae_finite_children_nodeLocal (lam : ℝ) :
    ∀ᵐ loc ∂nodeLocalMeasure,
      {s : BrwStep | 0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc}.Finite := by
  by_cases hlam : 0 < lam
  · have hdir (dir : Bool) : ∀ᵐ loc ∂nodeLocalMeasure,
        {k : ℕ | birthArrivalAge lam loc dir k < nodeLifetime loc}.Finite := by
      have hae := (measurePreserving_dirStream dir).quasiMeasurePreserving.ae
        (ae_tendsto_arrival_clockStreamMeasure hlam)
      filter_upwards [hae] with loc hloc
      rw [Filter.tendsto_atTop_atTop] at hloc
      obtain ⟨N, hN⟩ := hloc ⟨max (nodeLifetime loc) 0, le_max_right _ _⟩
      refine (Finset.range (N + 1)).finite_toSet.subset fun k hk ↦ ?_
      rw [Finset.coe_range, Set.mem_Iio]
      rw [Set.mem_ofPred_eq] at hk
      by_contra hge
      push Not at hge
      have h1 : nodeLifetime loc ≤
          (TauCeti.Probability.arrival
            (fun j (u : ℕ → ℝ) ↦ Real.toNNReal (u j / lam)) (k + 1)
            (dirStream loc dir) : ℝ) :=
        (le_max_left _ _).trans (NNReal.coe_le_coe.mpr (hN (k + 1) (by omega)))
      have h2 : (TauCeti.Probability.arrival
            (fun j (u : ℕ → ℝ) ↦ Real.toNNReal (u j / lam)) (k + 1)
            (dirStream loc dir) : ℝ) =
          birthArrivalAge lam loc dir k := by
        rw [← coe_arrival_dirStream_eq_birthArrivalAge hlam loc dir k]
        simp only [TauCeti.Probability.arrival_def]
      linarith
    filter_upwards [hdir false, hdir true] with loc hf ht
    have hsub : {s : BrwStep | 0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc} ⊆
        (fun k ↦ (false, k)) '' {k : ℕ | birthArrivalAge lam loc false k < nodeLifetime loc} ∪
        (fun k ↦ (true, k)) '' {k : ℕ | birthArrivalAge lam loc true k < nodeLifetime loc} := by
      rintro ⟨_ | _, k⟩ ⟨_, hk⟩
      · exact Or.inl ⟨k, hk, rfl⟩
      · exact Or.inr ⟨k, hk, rfl⟩
    exact ((hf.image _).union (ht.image _)).subset hsub
  · filter_upwards with loc
    have heq :
        {s : BrwStep | 0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc} = ∅ := by
      ext s; simp [hlam]
    rw [heq]; exact Set.finite_empty

private lemma finite_bornGen_of_forall_finite_children {S : Set ℤ} {lam : ℝ} {ω : SingleTreeSample}
    (hω : ∀ v : List BrwStep,
      {s : BrwStep | 0 < lam ∧ birthArrivalAge lam (ω v) s.1 s.2 < nodeLifetime (ω v)}.Finite)
    (n : ℕ) (x₀ : ℤ) :
    {u : List BrwStep | u.length = n ∧ isBornTree S lam ω x₀ u}.Finite := by
  induction n generalizing ω x₀ with
  | zero =>
    refine (Set.finite_singleton []).subset fun u hu ↦ ?_
    simp [List.length_eq_zero_iff.mp hu.1]
  | succ n ih =>
    have hsub : {u : List BrwStep | u.length = n + 1 ∧ isBornTree S lam ω x₀ u} ⊆
        ⋃ s ∈ {s : BrwStep |
            0 < lam ∧ birthArrivalAge lam (ω []) s.1 s.2 < nodeLifetime (ω [])},
          (s :: ·) '' {v : List BrwStep |
            v.length = n ∧ isBornTree S lam (treeShift s ω) (x₀ + dirStep s.1) v} := by
      rintro (_ | ⟨s, v⟩) ⟨hlen, hborn⟩
      · simp at hlen
      · rw [isBornTree_cons] at hborn
        refine Set.mem_biUnion ⟨hborn.2.1, hborn.2.2.1⟩
          ⟨v, ⟨Nat.succ.inj (by simpa using hlen), hborn.2.2.2⟩, rfl⟩
    refine ((hω []).biUnion fun s _ ↦ ?_).subset hsub
    exact (ih (fun v ↦ hω (s :: v)) (x₀ + dirStep s.1)).image _

/-- Almost surely under `brwMeasure`, simultaneously for all generations `n : ℕ`, the set
`bornGenParticles η₀ S lam n ω` is finite. -/
theorem ae_finite_bornGenParticles (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    ∀ᵐ ω ∂brwMeasure, ∀ n : ℕ, (bornGenParticles η₀ S lam n ω).Finite := by
  have hae_tree : ∀ᵐ ω' ∂singleTreeMeasure, ∀ v : List BrwStep,
      {s : BrwStep | 0 < lam ∧ birthArrivalAge lam (ω' v) s.1 s.2 < nodeLifetime (ω' v)}.Finite :=
    ae_all_iff.mpr fun v ↦ (measurePreserving_eval_singleTreeMeasure v).quasiMeasurePreserving.ae
      (ae_finite_children_nodeLocal lam)
  have hae : ∀ᵐ ω ∂brwMeasure, ∀ p ∈ (activeInitFinset η₀ : Set InitParticle), ∀ v : List BrwStep,
      {s : BrwStep | 0 < lam ∧
        birthArrivalAge lam (ω p v) s.1 s.2 < nodeLifetime (ω p v)}.Finite := by
    rw [ae_ball_iff (activeInitFinset η₀).finite_toSet.countable]
    intro p _
    exact (measurePreserving_eval_brwMeasure p).quasiMeasurePreserving.ae hae_tree
  filter_upwards [hae] with ω hω n
  have hsub : bornGenParticles η₀ S lam n ω ⊆
      ⋃ p ∈ activeInitFinset η₀, (fun u ↦ (p, u)) ''
        {u : List BrwStep | u.length = n ∧ isBornTree S lam (ω p) p.1 u} := by
    rintro ⟨p, u⟩ hq
    rw [mem_bornGenParticles_iff] at hq
    exact Set.mem_biUnion (mem_activeInitFinset_iff.mpr hq.1) ⟨u, ⟨hq.2.1, hq.2.2⟩, rfl⟩
  exact ((activeInitFinset η₀).finite_toSet.biUnion fun p hp ↦
    (finite_bornGen_of_forall_finite_children (hω p (Finset.mem_coe.mpr hp)) n p.1).image _).subset
    hsub

/-- Almost surely, continuous-time survival on `S` coincides with having `1 ≤ popCount η₀ S lam t ω`
for all `t ≥ 0`. -/
theorem survivesOn_ae_eq_forall_one_le_popCount (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    survivesOn η₀ S lam =ᵐ[brwMeasure] {ω | ∀ t : ℝ, 0 ≤ t → 1 ≤ popCount η₀ S lam t ω} := by
  filter_upwards [ae_finite_totalAliveParticles η₀ S lam] with ω hω
  simp only [mem_survivesOn_iff, popCount_def]
  constructor
  · intro h t ht
    exact Nat.succ_le_iff.mpr ((Set.ncard_pos (hω t)).mpr (h t ht))
  · intro h t ht
    exact (Set.ncard_pos (hω t)).mp (Nat.succ_le_iff.mp (h t ht))

/-- Almost surely, continuous-time survival on `boxSet N` coincides with having
`1 ≤ boxPopCount η₀ N lam t ω` for all `t ≥ 0`. -/
theorem survivesOn_boxSet_ae_eq_forall_one_le_boxPopCount (η₀ : ℤ →₀ ℕ) (N : ℕ) (lam : ℝ) :
    survivesOn η₀ (boxSet N) lam =ᵐ[brwMeasure]
      {ω | ∀ t : ℝ, 0 ≤ t → 1 ≤ boxPopCount η₀ N lam t ω} := by
  simpa only [boxPopCount_def] using survivesOn_ae_eq_forall_one_le_popCount η₀ (boxSet N) lam

/-! ### 2. Genealogical Generation Survival Equivalence and Birth-Rate Monotonicity -/

private lemma x₀_mem_of_staysIn {S : Set ℤ} {x₀ : ℤ} {u : List BrwStep} (hu : staysIn S x₀ u) :
    x₀ ∈ S := by
  cases u with
  | nil => exact hu
  | cons _ _ => exact hu.1

private lemma x₀_mem_of_isBornTree {S : Set ℤ} {lam : ℝ} {ω : SingleTreeSample} {x₀ : ℤ}
    {u : List BrwStep} (hu : isBornTree S lam ω x₀ u) : x₀ ∈ S :=
  x₀_mem_of_staysIn (staysIn_of_isBornTree hu)

/-- If a genealogical lineage `u₁ ++ u₂` is born on `S`, its prefix `u₁` is also born on `S`. -/
theorem isBornTree_append_left {S : Set ℤ} {lam : ℝ} {ω : SingleTreeSample} {x₀ : ℤ}
    {u₁ u₂ : List BrwStep} (hu : isBornTree S lam ω x₀ (u₁ ++ u₂)) :
    isBornTree S lam ω x₀ u₁ := by
  induction u₁ generalizing ω x₀ with
  | nil => exact x₀_mem_of_isBornTree hu
  | cons s u₁ ih =>
    rw [List.cons_append, isBornTree_cons] at hu
    exact (isBornTree_cons S lam ω x₀ s u₁).mpr ⟨hu.1, hu.2.1, hu.2.2.1, ih hu.2.2.2⟩

/-- Any prefix `u.take m` of a born lineage `u` is also born on `S`. -/
theorem isBornTree_take {S : Set ℤ} {lam : ℝ} {ω : SingleTreeSample} {x₀ : ℤ} {u : List BrwStep}
    (m : ℕ) (hu : isBornTree S lam ω x₀ u) : isBornTree S lam ω x₀ (u.take m) := by
  rw [← List.take_append_drop m u] at hu
  exact isBornTree_append_left hu

/-- Event that the genealogical branching process starting from `η₀` produces at least one
born individual inside `S` in every generation `n : ℕ`. -/
def genSurvivesOn (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) : Set BrwSample :=
  {ω | ∀ n : ℕ, (bornGenParticles η₀ S lam n ω).Nonempty}

/-- Defining unfolding of `genSurvivesOn`. -/
theorem genSurvivesOn_def (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    genSurvivesOn η₀ S lam = {ω | ∀ n : ℕ, (bornGenParticles η₀ S lam n ω).Nonempty} := rfl

/-- Membership characterization for `genSurvivesOn`. -/
@[simp, grind =]
theorem mem_genSurvivesOn_iff {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam : ℝ} {ω : BrwSample} :
    ω ∈ genSurvivesOn η₀ S lam ↔ ∀ n : ℕ, (bornGenParticles η₀ S lam n ω).Nonempty := Iff.rfl

/-- `genSurvivesOn η₀ S lam` is Borel measurable in `BrwSample`. -/
theorem measurableSet_genSurvivesOn (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    MeasurableSet (genSurvivesOn η₀ S lam) := by
  have heq : genSurvivesOn η₀ S lam = ⋂ n : ℕ, ⋃ q : InitParticle × List BrwStep,
      {ω : BrwSample | q ∈ bornGenParticles η₀ S lam n ω} := by
    ext ω; rw [mem_genSurvivesOn_iff]; simp [Set.Nonempty]
  rw [heq]
  refine MeasurableSet.iInter fun n ↦ MeasurableSet.iUnion fun q ↦ ?_
  simp_rw [mem_bornGenParticles_iff]
  exact (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    ((measurableSet_isBornTree S lam q.1.1 q.2).preimage (measurable_pi_apply q.1)))

/-- Nonemptiness of `bornGenParticles` propagates backward in the generation index `m ≤ n`. -/
theorem bornGenParticles_nonempty_anti_gen {η₀ : ℤ →₀ ℕ} {S : Set ℤ} {lam : ℝ} {m n : ℕ}
    (hmn : m ≤ n) {ω : BrwSample} (hne : (bornGenParticles η₀ S lam n ω).Nonempty) :
    (bornGenParticles η₀ S lam m ω).Nonempty := by
  rcases hne with ⟨⟨p, u⟩, hp, hlen, hborn⟩
  exact ⟨(p, u.take m), hp, by simp [List.length_take, hlen, hmn], isBornTree_take m hborn⟩

private lemma exists_isAliveTreeAt_of_lt_birthTimeTree {S : Set ℤ} {lam t : ℝ} (ht : 0 ≤ t)
    {ω : SingleTreeSample} {x₀ : ℤ} {u : List BrwStep}
    (hborn : isBornTree S lam ω x₀ u) (hlt : t < birthTimeTree lam ω u) :
    ∃ v : List BrwStep, isAliveTreeAt S lam t ω x₀ v := by
  induction u generalizing ω x₀ t with
  | nil => rw [birthTimeTree_nil] at hlt; linarith
  | cons s u ih =>
    rw [isBornTree_cons] at hborn
    rcases hborn with ⟨hx₀, hlam, hage, hborn'⟩
    rw [birthTimeTree_cons, ite_eq_left hlam] at hlt
    by_cases hbefore : t < birthArrivalAge lam (ω []) s.1 s.2
    · exact ⟨[], (isAliveTreeAt_nil_iff S lam t ω x₀).mpr ⟨hx₀, ht, hbefore.trans hage⟩⟩
    · push Not at hbefore
      obtain ⟨v, hv⟩ := ih (sub_nonneg.mpr hbefore) hborn' (by linarith)
      exact ⟨s :: v, (isAliveTreeAt_cons_iff S lam t ω x₀ s v).mpr ⟨hx₀, hlam, hage, hv⟩⟩

/-- Almost surely under `brwMeasure`, continuous-time survival on `S` coincides with genealogical
generation survival `genSurvivesOn η₀ S lam`. -/
theorem survivesOn_ae_eq_genSurvivesOn (η₀ : ℤ →₀ ℕ) (S : Set ℤ) (lam : ℝ) :
    survivesOn η₀ S lam =ᵐ[brwMeasure] genSurvivesOn η₀ S lam := by
  filter_upwards [ae_finite_bornBefore η₀ lam, ae_finite_bornGenParticles η₀ S lam]
    with ω hbefore hgen
  rw [mem_survivesOn_iff, mem_genSurvivesOn_iff]
  constructor
  · intro hsurv n
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hall_empty : ∀ m, n ≤ m → bornGenParticles η₀ S lam m ω = ∅ := by
      intro m hm
      rw [← Set.not_nonempty_iff_eq_empty]
      intro hne
      exact absurd (bornGenParticles_nonempty_anti_gen hm hne) (by simp [hemp])
    have hB_eq : {q : InitParticle × List BrwStep |
          q.1.2 < η₀ q.1.1 ∧ isBornTree S lam (ω q.1) q.1.1 q.2} =
        ⋃ m ∈ Finset.range n, bornGenParticles η₀ S lam m ω := by
      ext q
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range, mem_bornGenParticles_iff]
      constructor
      · rintro ⟨hp, hborn⟩
        by_cases hlt : q.2.length < n
        · exact ⟨q.2.length, hlt, hp, rfl, hborn⟩
        · have hge : n ≤ q.2.length := not_lt.mp hlt
          have hmem : q ∈ bornGenParticles η₀ S lam q.2.length ω := ⟨hp, rfl, hborn⟩
          rw [hall_empty q.2.length hge] at hmem
          exact absurd hmem (Set.notMem_empty q)
      · rintro ⟨m, _, hp, _, hborn⟩; exact ⟨hp, hborn⟩
    have hB_fin : {q : InitParticle × List BrwStep |
        q.1.2 < η₀ q.1.1 ∧ isBornTree S lam (ω q.1) q.1.1 q.2}.Finite := by
      rw [hB_eq]
      exact (Finset.range n).finite_toSet.biUnion fun m _ ↦ hgen m
    let fB : InitParticle × List BrwStep → ℝ :=
      fun q ↦ birthTimeTree lam (ω q.1) q.2 + nodeLifetime (ω q.1 q.2)
    let T : ℝ := 1 + ∑ q ∈ hB_fin.toFinset, fB q
    have hT_pos : 0 < T := by
      have hsum : 0 ≤ ∑ q ∈ hB_fin.toFinset, fB q :=
        Finset.sum_nonneg fun q _ ↦ add_nonneg (birthTimeTree_nonneg _ _ _) (nodeLifetime_nonneg _)
      linarith
    obtain ⟨q, hq⟩ := hsurv T hT_pos.le
    rw [mem_totalAliveParticles_iff, isAliveTreeAt_def] at hq
    have hqB : q ∈ hB_fin.toFinset := hB_fin.mem_toFinset.mpr ⟨hq.1, hq.2.1⟩
    have hle : fB q ≤ ∑ q' ∈ hB_fin.toFinset, fB q' :=
      Finset.single_le_sum (f := fB) (fun q' _ ↦
        add_nonneg (birthTimeTree_nonneg _ _ _) (nodeLifetime_nonneg _)) hqB
    dsimp only [fB, T] at hle hT_pos
    linarith [hq.2.2.2]
  · intro hω t ht
    let A : Set (InitParticle × List BrwStep) := {q | q.1.2 < η₀ q.1.1 ∧
      isBornTree S lam (ω q.1) q.1.1 q.2 ∧ birthTimeTree lam (ω q.1) q.2 ≤ t}
    have hA_fin : A.Finite := (hbefore t).subset fun q hq ↦
      ⟨hq.1, isBornTree_mono_domain (Set.subset_univ S) hq.2.1, hq.2.2⟩
    let N : ℕ := hA_fin.toFinset.sup (fun q ↦ q.2.length) + 1
    obtain ⟨⟨p, u⟩, hp, hlen, hborn⟩ := hω N
    have hnotA : (p, u) ∉ A := by
      intro hmem
      have hle : u.length ≤ hA_fin.toFinset.sup (fun q ↦ q.2.length) :=
        Finset.le_sup (f := fun q : InitParticle × List BrwStep ↦ q.2.length)
          (hA_fin.mem_toFinset.mpr hmem)
      dsimp only [N] at hlen
      omega
    have hlt : t < birthTimeTree lam (ω p) u := by
      by_contra hle; push Not at hle; exact hnotA ⟨hp, hborn, hle⟩
    obtain ⟨v, hv⟩ := exists_isAliveTreeAt_of_lt_birthTimeTree ht hborn hlt
    exact ⟨(p, v), hp, hv⟩

/-- Monotonicity of the genealogical survival event `genSurvivesOn` in the birth rate `lam`. -/
theorem genSurvivesOn_mono_rate (η₀ : ℤ →₀ ℕ) (S : Set ℤ) {lam₁ lam₂ : ℝ} (h : lam₁ ≤ lam₂) :
    genSurvivesOn η₀ S lam₁ ⊆ genSurvivesOn η₀ S lam₂ := by
  intro ω hω n
  exact (hω n).mono (bornGenParticles_mono_rate h n ω)

/-- Survival probability under `brwMeasure` is monotone nondecreasing in the birth rate `lam`. -/
theorem measure_survivesOn_mono_rate (η₀ : ℤ →₀ ℕ) (S : Set ℤ) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) :
    brwMeasure (survivesOn η₀ S lam₁) ≤ brwMeasure (survivesOn η₀ S lam₂) := by
  rw [measure_congr (survivesOn_ae_eq_genSurvivesOn η₀ S lam₁),
    measure_congr (survivesOn_ae_eq_genSurvivesOn η₀ S lam₂)]
  exact measure_mono (genSurvivesOn_mono_rate η₀ S h)

/-- Real-valued survival probability `brwMeasure.real (survivesOn η₀ S lam)` is monotone
nondecreasing in the birth rate `lam`. -/
theorem measureReal_survivesOn_mono_rate (η₀ : ℤ →₀ ℕ) (S : Set ℤ) {lam₁ lam₂ : ℝ}
    (h : lam₁ ≤ lam₂) :
    brwMeasure.real (survivesOn η₀ S lam₁) ≤ brwMeasure.real (survivesOn η₀ S lam₂) :=
  ENNReal.toReal_mono (measure_ne_top _ _) (measure_survivesOn_mono_rate η₀ S h)

/-! ### 3. Offspring Moments, Harmonic Extinction, and Supercritical Survival -/

/-- Extended-nonnegative number of offspring born in direction `dir` during a node's lifetime. -/
def childCountDir (lam : ℝ) (loc : NodeLocalSample) (dir : Bool) : ℝ≥0∞ :=
  ∑' k : ℕ, if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0

/-- Defining unfolding of `childCountDir`. -/
theorem childCountDir_def (lam : ℝ) (loc : NodeLocalSample) (dir : Bool) :
    childCountDir lam loc dir =
      ∑' k : ℕ, if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0 :=
  rfl

/-- Natural-valued count of offspring born in direction `dir` during a node's lifetime. -/
def natChildCountDir (lam : ℝ) (loc : NodeLocalSample) (dir : Bool) : ℕ :=
  {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc}.ncard

/-- Defining unfolding of `natChildCountDir`. -/
theorem natChildCountDir_def (lam : ℝ) (loc : NodeLocalSample) (dir : Bool) :
    natChildCountDir lam loc dir =
      {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc}.ncard := rfl

private lemma measurable_childCountDir (lam : ℝ) (dir : Bool) :
    Measurable fun loc : NodeLocalSample ↦ childCountDir lam loc dir := by
  refine Measurable.tsum fun k ↦ Measurable.ite ?_ measurable_const measurable_const
  exact (MeasurableSet.const (0 < lam)).inter
    (measurableSet_lt (measurable_birthArrivalAge lam dir k) measurable_nodeLifetime)

private lemma childCountDir_eq_top_of_infinite {lam : ℝ} {loc : NodeLocalSample} {dir : Bool}
    (hinf : {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc}.Infinite) :
    childCountDir lam loc dir = ⊤ := by
  classical
  rw [childCountDir_def, eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hc.ne
  obtain ⟨s, hs_sub, hs_card⟩ := hinf.exists_subset_card_eq n
  refine hn.trans_le ?_
  calc
    (n : ℝ≥0∞) = ∑ _k ∈ s, (1 : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one, hs_card]
    _ ≤ ∑ k ∈ s, if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0 := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk' := hs_sub hk
        rw [Set.mem_ofPred_eq] at hk'
        rw [ite_eq_left hk']
    _ ≤ ∑' k : ℕ, if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0 :=
        sum_le_tsum s

private lemma natCast_natChildCountDir_of_finite {lam : ℝ} {loc : NodeLocalSample} {dir : Bool}
    (hfin : {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc}.Finite) :
    (natChildCountDir lam loc dir : ℝ≥0∞) = childCountDir lam loc dir := by
  classical
  rw [natChildCountDir_def, childCountDir_def, ← hfin.coe_toFinset]
  simp only [Set.ncard_coe_finset]
  rw [tsum_eq_sum (s := hfin.toFinset) fun k hk ↦ by
    have hk' : ¬(0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc) := by
      simpa [Set.Finite.mem_toFinset] using hk
    simp [hk']]
  have hcongr : ∑ k ∈ hfin.toFinset,
      (if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0) =
      ∑ _k ∈ hfin.toFinset, (1 : ℝ≥0∞) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk' : 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc := by
      simpa [Set.Finite.mem_toFinset] using hk
    simp [hk']
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma measurable_natChildCountDir (lam : ℝ) (dir : Bool) :
    Measurable fun loc : NodeLocalSample ↦ natChildCountDir lam loc dir := by
  have hfun : (fun loc : NodeLocalSample ↦ natChildCountDir lam loc dir) =
      fun loc ↦ Nat.floor (childCountDir lam loc dir).toReal := by
    ext loc
    by_cases hfin :
        {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc}.Finite
    · rw [← natCast_natChildCountDir_of_finite hfin, ENNReal.toReal_natCast, Nat.floor_natCast]
    · rw [natChildCountDir_def, Set.Infinite.ncard hfin,
        childCountDir_eq_top_of_infinite hfin, ENNReal.toReal_top, Nat.floor_zero]
  rw [hfun]
  have hfloor : Measurable (Nat.floor : ℝ → ℕ) := by
    refine measurable_to_countable' fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {0} = Set.Iio 1 := by
        ext x; simp
      rw [hpre]; exact measurableSet_Iio
    · have hpre : (Nat.floor : ℝ → ℕ) ⁻¹' {n} = Set.Ico (n : ℝ) ((n + 1 : ℕ) : ℝ) := by
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
        have hx0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        constructor
        · intro h
          have hpos : 0 ≤ x := by
            by_contra hneg; push Not at hneg
            exact hn (h ▸ Nat.floor_of_nonpos hneg.le)
          simpa using (Nat.floor_eq_iff hpos).mp h
        · intro ⟨h1, h2⟩
          exact (Nat.floor_eq_iff (hx0.trans h1)).mpr ⟨h1, by simpa using h2⟩
      rw [hpre]; exact measurableSet_Ico
  exact hfloor.comp (measurable_childCountDir lam dir).ennreal_toReal

private lemma measure_birthArrivalAge_lt_nodeLifetime {lam : ℝ} (hlam : 0 < lam)
    (dir : Bool) (k : ℕ) :
    nodeLocalMeasure {loc : NodeLocalSample | birthArrivalAge lam loc dir k < nodeLifetime loc} =
      (ENNReal.ofReal (lam / (lam + 1))) ^ (k + 1) := by
  let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  let pair : NodeLocalSample → ℝ × (ℕ → ℝ) := fun loc ↦ (nodeLifetime loc, dirStream loc dir)
  have hpair : HasLaw pair ((ProbabilityTheory.expMeasure 1).prod clockStreamMeasure)
      nodeLocalMeasure :=
    (indepFun_nodeLifetime_dirStream dir).hasLaw_prod hasLaw_nodeLifetime
      (measurePreserving_dirStream dir).hasLaw
  let E : Set (ℝ × (ℕ → ℝ)) :=
    {p | partialInterarrivalSum (k + 1) p.2 / lam < p.1}
  have hE_meas : MeasurableSet E := measurableSet_lt
    (((measurable_partialInterarrivalSum (k + 1)).comp measurable_snd).div_const lam)
    measurable_fst
  have hpre : {loc : NodeLocalSample | birthArrivalAge lam loc dir k < nodeLifetime loc} =
      pair ⁻¹' E := by
    ext loc
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, E, pair, birthArrivalAge_def, ite_eq_left hlam]
  rw [hpre, ← Measure.map_apply (measurable_nodeLifetime.prodMk (measurable_dirStream dir)) hE_meas,
    hpair.map_eq, Measure.prod_apply_symm hE_meas]
  have hslice (w : ℕ → ℝ) :
      (ProbabilityTheory.expMeasure 1) ((fun x ↦ (x, w)) ⁻¹' E) =
        ENNReal.ofReal (Real.exp (-(1 / lam) * partialInterarrivalSum (k + 1) w)) := by
    have hset : (fun x ↦ (x, w)) ⁻¹' E = Set.Ioi (partialInterarrivalSum (k + 1) w / lam) := by
      ext x; simp [E]
    have hnonneg : 0 ≤ partialInterarrivalSum (k + 1) w / lam :=
      div_nonneg (partialInterarrivalSum_nonneg _ _) hlam.le
    rw [hset, TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left hnonneg]
    congr 2; ring
  simp_rw [hslice]
  rw [lintegral_exp_neg_partialInterarrivalSum (div_nonneg zero_le_one hlam.le) (k + 1)]
  congr 2; field_simp [hlam.ne']

private lemma lintegral_childCountDir {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    ∫⁻ loc : NodeLocalSample, childCountDir lam loc dir ∂nodeLocalMeasure =
      ENNReal.ofReal lam := by
  have hm (k : ℕ) : Measurable fun loc : NodeLocalSample ↦
      if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0 :=
    Measurable.ite ((MeasurableSet.const (0 < lam)).inter
      (measurableSet_lt (measurable_birthArrivalAge lam dir k) measurable_nodeLifetime))
      measurable_const measurable_const
  simp_rw [childCountDir_def]
  rw [lintegral_tsum fun k ↦ (hm k).aemeasurable]
  have hterm (k : ℕ) :
      (∫⁻ loc : NodeLocalSample,
        if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0
        ∂nodeLocalMeasure) = (ENNReal.ofReal (lam / (lam + 1))) ^ (k + 1) := by
    have heq : (fun loc : NodeLocalSample ↦
        if 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0) =
        {loc : NodeLocalSample | birthArrivalAge lam loc dir k < nodeLifetime loc}.indicator 1 := by
      ext loc
      by_cases h : birthArrivalAge lam loc dir k < nodeLifetime loc <;> simp [hlam, h]
    rw [heq, lintegral_indicator_one (measurableSet_lt (measurable_birthArrivalAge lam dir k)
      measurable_nodeLifetime), measure_birthArrivalAge_lt_nodeLifetime hlam dir k]
  simp_rw [hterm, ENNReal.tsum_geometric_add_one]
  have hr_eq : 1 - ENNReal.ofReal (lam / (lam + 1)) = ENNReal.ofReal (1 / (lam + 1)) := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity)]
    congr 1; field_simp; ring
  rw [hr_eq, ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < 1 / (lam + 1)),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ lam / (lam + 1))]
  congr 1; field_simp

private lemma ae_finite_children_dir_nodeLocal (lam : ℝ) (dir : Bool) :
    ∀ᵐ loc ∂nodeLocalMeasure,
      {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc}.Finite := by
  filter_upwards [ae_finite_children_nodeLocal lam] with loc hloc
  exact (hloc.preimage (f := fun k : ℕ ↦ (dir, k))
    fun k₁ _ k₂ _ h ↦ (Prod.mk.inj h).2).subset fun k hk ↦ hk

private lemma ae_natChildCountDir_eq_childCountDir (lam : ℝ) (dir : Bool) :
    (fun loc : NodeLocalSample ↦ (natChildCountDir lam loc dir : ℝ≥0∞)) =ᵐ[nodeLocalMeasure]
      fun loc ↦ childCountDir lam loc dir := by
  filter_upwards [ae_finite_children_dir_nodeLocal lam dir] with loc hfin
  exact natCast_natChildCountDir_of_finite hfin

private lemma tsum_nat_add_one_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∑' k : ℕ, (k : ℝ) * r ^ k = r / (1 - r) ^ 2 := by
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have hs : Summable fun k : ℕ ↦ (k : ℝ) * r ^ k := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs1 : Summable fun k : ℕ ↦ r ^ k := summable_geometric_of_lt_one hr0 hr1
  have hs_shift : ∑' k : ℕ, (k : ℝ) * r ^ k =
      r * (∑' k : ℕ, (k : ℝ) * r ^ k) + r * (∑' k : ℕ, r ^ k) := by
    conv_lhs => rw [hs.tsum_eq_zero_add]
    have hterm : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * r ^ (k + 1)) =
        fun k : ℕ ↦ r * ((k : ℝ) * r ^ k) + r * r ^ k := by
      ext k; push_cast; rw [pow_succ']; ring
    rw [Nat.cast_zero, zero_mul, zero_add, hterm,
      Summable.tsum_add (hs.mul_left r) (hs1.mul_left r), tsum_mul_left, tsum_mul_left]
  have hgeom : ∑' k : ℕ, r ^ k = (1 - r)⁻¹ := tsum_geometric_of_lt_one hr0 hr1
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  rw [hgeom] at hs_shift
  field_simp [hne] at hs_shift ⊢
  linarith

private lemma lintegral_sq_natChildCountDir {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    ∫⁻ loc : NodeLocalSample, (natChildCountDir lam loc dir : ℝ≥0∞) ^ 2 ∂nodeLocalMeasure =
      ENNReal.ofReal (lam + 2 * lam ^ 2) := by
  have hae_sq : (fun loc : NodeLocalSample ↦ (natChildCountDir lam loc dir : ℝ≥0∞) ^ 2)
      =ᵐ[nodeLocalMeasure]
      fun loc ↦ ∑' k : ℕ, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        (if birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0) := by
    filter_upwards [ae_finite_children_dir_nodeLocal lam dir] with loc hfin
    let N : ℕ := natChildCountDir lam loc dir
    have hdown : ∀ a b : ℕ, a ≤ b →
        birthArrivalAge lam loc dir b < nodeLifetime loc →
        birthArrivalAge lam loc dir a < nodeLifetime loc := by
      intro a b hab hb
      have hmono : birthArrivalAge lam loc dir a ≤ birthArrivalAge lam loc dir b := by
        rw [birthArrivalAge_def, birthArrivalAge_def, ite_eq_left hlam, ite_eq_left hlam]
        exact div_le_div_of_nonneg_right
          (monotone_partialInterarrivalSum (dirStream loc dir) (Nat.succ_le_succ hab)) hlam.le
      exact hmono.trans_lt hb
    have hset_eq : {k : ℕ | 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc} =
        (Finset.range N : Set ℕ) := by
      have hcard_fin : hfin.toFinset.card = N := by
        change hfin.toFinset.card = natChildCountDir lam loc dir
        rw [← Set.ncard_coe_finset, hfin.coe_toFinset, natChildCountDir_def]
      have hmem_lt : ∀ k ∈ hfin.toFinset, k < N := by
        intro k hk
        have hsub : Finset.range (k + 1) ⊆ hfin.toFinset := by
          intro j hj
          rw [Finset.mem_range] at hj
          rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
          have hk' : 0 < lam ∧ birthArrivalAge lam loc dir k < nodeLifetime loc := by
            simpa [Set.Finite.mem_toFinset] using hk
          exact ⟨hlam, hdown j k (Nat.lt_succ_iff.mp hj) hk'.2⟩
        have hle := Finset.card_le_card hsub
        rw [Finset.card_range, hcard_fin] at hle
        omega
      have hsub_fin : hfin.toFinset ⊆ Finset.range N := fun k hk ↦
        Finset.mem_range.mpr (hmem_lt k hk)
      have hfin_eq : hfin.toFinset = Finset.range N :=
        Finset.eq_of_subset_of_card_le hsub_fin (by rw [Finset.card_range, hcard_fin])
      rw [← hfin_eq, hfin.coe_toFinset]
    have hiff (k : ℕ) : birthArrivalAge lam loc dir k < nodeLifetime loc ↔ k < N := by
      have hk := Set.ext_iff.mp hset_eq k
      simpa [hlam] using hk
    rw [tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
      have hk' : ¬(birthArrivalAge lam loc dir k < nodeLifetime loc) := by
        rw [hiff k]; simpa using hk
      simp [hk']]
    have hcongr : ∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        (if birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0) =
        ∑ k ∈ Finset.range N, ((2 * k + 1 : ℕ) : ℝ≥0∞) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk' : birthArrivalAge lam loc dir k < nodeLifetime loc :=
        (hiff k).mpr (Finset.mem_range.mp hk)
      simp [hk']
    rw [hcongr]
    have hnat_sq : ∀ m : ℕ, ∑ k ∈ Finset.range m, (2 * k + 1) = m ^ 2 := by
      intro m
      induction m with
      | zero => rfl
      | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
    norm_cast
    exact (hnat_sq N).symm
  have hm (k : ℕ) : Measurable fun loc : NodeLocalSample ↦
      ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        (if birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0) :=
    measurable_const.mul (Measurable.ite
      (measurableSet_lt (measurable_birthArrivalAge lam dir k) measurable_nodeLifetime)
      measurable_const measurable_const)
  rw [lintegral_congr_ae hae_sq, lintegral_tsum fun k ↦ (hm k).aemeasurable]
  have hterm (k : ℕ) :
      (∫⁻ loc : NodeLocalSample, ((2 * k + 1 : ℕ) : ℝ≥0∞) *
        (if birthArrivalAge lam loc dir k < nodeLifetime loc then 1 else 0) ∂nodeLocalMeasure) =
      ((2 * k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal (lam / (lam + 1))) ^ (k + 1) := by
    rw [lintegral_const_mul _ (Measurable.ite (measurableSet_lt
      (measurable_birthArrivalAge lam dir k) measurable_nodeLifetime)
      measurable_const measurable_const)]
    congr 1
    have heq : (fun loc : NodeLocalSample ↦
        if birthArrivalAge lam loc dir k < nodeLifetime loc then (1 : ℝ≥0∞) else 0) =
        {loc | birthArrivalAge lam loc dir k < nodeLifetime loc}.indicator 1 := by
      ext loc; by_cases h : birthArrivalAge lam loc dir k < nodeLifetime loc <;> simp [h]
    rw [heq, lintegral_indicator_one (measurableSet_lt (measurable_birthArrivalAge lam dir k)
      measurable_nodeLifetime), measure_birthArrivalAge_lt_nodeLifetime hlam dir k]
  simp_rw [hterm]
  set r : ℝ := lam / (lam + 1)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [div_lt_one (by positivity)]; linarith
  have hnorm : ‖r‖ < 1 := by simpa [Real.norm_of_nonneg hr0] using hr1
  have hterm_ofReal (k : ℕ) :
      ((2 * k + 1 : ℕ) : ℝ≥0∞) * (ENNReal.ofReal r) ^ (k + 1) =
        ENNReal.ofReal ((2 * (k : ℝ) + 1) * r ^ (k + 1)) := by
    rw [← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    push_cast; rfl
  simp_rw [hterm_ofReal]
  have hs_k_base : Summable fun k : ℕ ↦ (k : ℝ) * r ^ k := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have hs_k : Summable fun k : ℕ ↦ (2 * r) * ((k : ℝ) * r ^ k) := hs_k_base.mul_left (2 * r)
  have hs_g : Summable fun k : ℕ ↦ r * r ^ k :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left r
  have hsplit : (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * r ^ (k + 1)) =
      fun k : ℕ ↦ (2 * r) * ((k : ℝ) * r ^ k) + r * r ^ k := by
    ext k; rw [pow_succ']; ring
  have hs_real : Summable fun k : ℕ ↦ (2 * (k : ℝ) + 1) * r ^ (k + 1) := by
    rw [hsplit]; exact hs_k.add hs_g
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs_real]
  congr 1
  rw [hsplit, Summable.tsum_add hs_k hs_g, tsum_mul_left, tsum_mul_left,
    tsum_nat_add_one_geom hr0 hr1, tsum_geometric_of_lt_one hr0 hr1]
  have h1r : 1 - r = 1 / (lam + 1) := by dsimp [r]; field_simp; ring
  rw [h1r]
  dsimp [r]
  field_simp
  ring

private lemma integrable_natChildCountDir {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    Integrable (fun loc : NodeLocalSample ↦ (natChildCountDir lam loc dir : ℝ))
      nodeLocalMeasure := by
  have hm : Measurable fun loc : NodeLocalSample ↦ (natChildCountDir lam loc dir : ℝ) :=
    (measurable_of_countable (f := fun n : ℕ ↦ (n : ℝ))).comp (measurable_natChildCountDir lam dir)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hae : (fun loc : NodeLocalSample ↦ ‖(natChildCountDir lam loc dir : ℝ)‖ₑ)
      =ᵐ[nodeLocalMeasure] fun loc ↦ childCountDir lam loc dir := by
    filter_upwards [ae_natChildCountDir_eq_childCountDir lam dir] with loc hloc
    rw [Real.eNorm_of_nonneg (Nat.cast_nonneg _), ← hloc, ENNReal.ofReal_natCast]
  rw [lintegral_congr_ae hae, lintegral_childCountDir hlam dir]
  exact ENNReal.ofReal_lt_top

private lemma integrable_sq_natChildCountDir {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    Integrable (fun loc : NodeLocalSample ↦ (natChildCountDir lam loc dir : ℝ) ^ 2)
      nodeLocalMeasure := by
  have hm : Measurable fun loc : NodeLocalSample ↦ (natChildCountDir lam loc dir : ℝ) ^ 2 :=
    ((measurable_of_countable (f := fun n : ℕ ↦ (n : ℝ))).comp
      (measurable_natChildCountDir lam dir)).pow_const 2
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hae : (fun loc : NodeLocalSample ↦ ‖(natChildCountDir lam loc dir : ℝ) ^ 2‖ₑ)
      =ᵐ[nodeLocalMeasure] fun loc ↦ (natChildCountDir lam loc dir : ℝ≥0∞) ^ 2 := by
    filter_upwards with loc
    rw [Real.eNorm_of_nonneg (sq_nonneg _)]
    norm_cast
  rw [lintegral_congr_ae hae, lintegral_sq_natChildCountDir hlam dir]
  exact ENNReal.ofReal_lt_top

private lemma integral_natChildCountDir {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    ∫ loc : NodeLocalSample, (natChildCountDir lam loc dir : ℝ) ∂nodeLocalMeasure = lam := by
  have hint := integrable_natChildCountDir hlam dir
  have hofReal : ENNReal.ofReal
      (∫ loc : NodeLocalSample, (natChildCountDir lam loc dir : ℝ) ∂nodeLocalMeasure) =
      ENNReal.ofReal lam := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Nat.cast_nonneg _)]
    have hae : (fun loc : NodeLocalSample ↦ ENNReal.ofReal (natChildCountDir lam loc dir : ℝ))
        =ᵐ[nodeLocalMeasure] fun loc ↦ childCountDir lam loc dir := by
      filter_upwards [ae_natChildCountDir_eq_childCountDir lam dir] with loc hloc
      rw [ENNReal.ofReal_natCast, hloc]
    rw [lintegral_congr_ae hae, lintegral_childCountDir hlam dir]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ Nat.cast_nonneg _) hlam.le).mp hofReal

private lemma integral_sq_natChildCountDir {lam : ℝ} (hlam : 0 < lam) (dir : Bool) :
    ∫ loc : NodeLocalSample, (natChildCountDir lam loc dir : ℝ) ^ 2 ∂nodeLocalMeasure =
      lam + 2 * lam ^ 2 := by
  have hint := integrable_sq_natChildCountDir hlam dir
  have hofReal : ENNReal.ofReal
      (∫ loc : NodeLocalSample, (natChildCountDir lam loc dir : ℝ) ^ 2 ∂nodeLocalMeasure) =
      ENNReal.ofReal (lam + 2 * lam ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    have hae : (fun loc : NodeLocalSample ↦
        ENNReal.ofReal ((natChildCountDir lam loc dir : ℝ) ^ 2)) =
        fun loc ↦ (natChildCountDir lam loc dir : ℝ≥0∞) ^ 2 := by
      ext loc; norm_cast
    rw [hae, lintegral_sq_natChildCountDir hlam dir]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)).mp hofReal

private lemma measure_hasZeroChildren_pos {lam : ℝ} (hlam : 0 < lam) :
    0 < nodeLocalMeasure {loc : NodeLocalSample | ∀ s : BrwStep,
      ¬(0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc)} := by
  let E0 : Set NodeLocalSample := {loc | nodeLifetime loc ≤ 1}
  let E1 : Set NodeLocalSample := {loc | lam < dirStream loc false 0}
  let E2 : Set NodeLocalSample := {loc | lam < dirStream loc true 0}
  have hsub : E0 ∩ E1 ∩ E2 ⊆
      {loc : NodeLocalSample | ∀ s : BrwStep,
        ¬(0 < lam ∧ birthArrivalAge lam loc s.1 s.2 < nodeLifetime loc)} := by
    rintro loc ⟨⟨hL, hF⟩, hT⟩ ⟨dir, k⟩ ⟨_, hlt⟩
    have hle0 : birthArrivalAge lam loc dir 0 ≤ birthArrivalAge lam loc dir k := by
      rw [birthArrivalAge_def, birthArrivalAge_def, ite_eq_left hlam, ite_eq_left hlam]
      exact div_le_div_of_nonneg_right
        (monotone_partialInterarrivalSum (dirStream loc dir) (Nat.succ_le_succ (Nat.zero_le k)))
        hlam.le
    have h1lt : 1 < birthArrivalAge lam loc dir 0 := by
      rw [birthArrivalAge_def, ite_eq_left hlam, partialInterarrivalSum_succ,
        partialInterarrivalSum_zero, zero_add]
      have hdir : lam < dirStream loc dir 0 := by cases dir <;> assumption
      rw [one_lt_div hlam]
      exact hdir.trans_le (le_max_left _ _)
    have hL' : nodeLifetime loc ≤ 1 := hL
    have hlt' : birthArrivalAge lam loc dir k < nodeLifetime loc := hlt
    linarith
  let sets : (i : Option Bool) → Set (NodeLocalFactor i)
    | none => Set.Iic (1 : ℝ)
    | some _ => (fun w : ℕ → ℝ ↦ w 0) ⁻¹' Set.Ioi lam
  have hinter : E0 ∩ E1 ∩ E2 =
      ⋂ i ∈ ({none, some false, some true} : Finset (Option Bool)),
        nodeLocalComponent i ⁻¹' sets i := by
    ext loc; simp [E0, E1, E2, sets, and_assoc]
  have hmsets : ∀ i ∈ ({none, some false, some true} : Finset (Option Bool)),
      MeasurableSet (sets i) := by
    intro i _
    cases i with
    | none => exact measurableSet_Iic
    | some _ => exact measurableSet_Ioi.preimage (measurable_pi_apply 0)
  have hprod := iIndepFun_nodeLocalComponent.measure_inter_preimage_eq_mul
    ({none, some false, some true} : Finset (Option Bool)) hmsets
  rw [← hinter] at hprod
  have hpos0 : 0 < nodeLocalMeasure E0 := by
    rw [hasLaw_nodeLifetime.measure_eq measurableSet_Iic]
    change 0 < (ProbabilityTheory.expMeasure 1) (Set.Iic (1 : ℝ))
    have hcompl : (ProbabilityTheory.expMeasure 1) (Set.Iic (1 : ℝ)) =
        1 - (ProbabilityTheory.expMeasure 1) (Set.Ioi (1 : ℝ)) := by
      let _ := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
      rw [← Set.compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _), measure_univ]
    rw [hcompl, TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left zero_le_one]
    simp only [mul_one, tsub_pos_iff_lt]
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hpos_dir (dir : Bool) :
      0 < nodeLocalMeasure {loc : NodeLocalSample | lam < dirStream loc dir 0} := by
    have hlaw : HasLaw (fun loc : NodeLocalSample ↦ dirStream loc dir 0)
        (ProbabilityTheory.expMeasure 1) nodeLocalMeasure :=
      (measurePreserving_eval_clockStreamMeasure 0).hasLaw.comp
        (measurePreserving_dirStream dir).hasLaw
    rw [hlaw.measure_eq measurableSet_Ioi]
    change 0 < (ProbabilityTheory.expMeasure 1) (Set.Ioi lam)
    rw [TauCeti.Probability.measure_Ioi_expMeasure one_pos, ite_eq_left hlam.le]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  have hpos_inter : 0 < nodeLocalMeasure (E0 ∩ E1 ∩ E2) := by
    have hset0 : nodeLocalComponent none ⁻¹' sets none = E0 := by
      ext loc; simp [E0, sets]
    have hset_dir (dir : Bool) : nodeLocalComponent (some dir) ⁻¹' sets (some dir) =
        {loc : NodeLocalSample | lam < dirStream loc dir 0} := by
      ext loc; simp [sets]
    rw [hprod, Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_singleton, hset0, hset_dir false, hset_dir true]
    exact ENNReal.mul_pos hpos0.ne'
      (ENNReal.mul_pos (hpos_dir false).ne' (hpos_dir true).ne').ne'
  exact hpos_inter.trans_le (measure_mono hsub)

end Papers.arxiv_2602_08712
