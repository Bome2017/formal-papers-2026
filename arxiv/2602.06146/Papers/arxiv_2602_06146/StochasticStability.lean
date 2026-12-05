module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Mehta, Sean Meyn, "Optimistic
   Training and Convergence of Q-Learning -- Extended Version", arXiv:2602.06146 (v1),
   https://arxiv.org/abs/2602.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_06146.StochasticStabilityCore

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Almost-Sure Ultimate Boundedness for Tamed Q-Learning and MSBE-SGD

Sample-path almost-sure ultimate boundedness (`\eqref{e:UBQ}`) and combined Propositions
`t:Qtamed` and `t:Q-SGDtamed` of Prashant Mehta and Sean Meyn, *Optimistic Training and
Convergence of Q-Learning -- Extended Version* (`arXiv:2602.06146v1`), Sections 2.3 and 2.5,
under standard Lean axioms.

The proof uses only `ProbabilityTheory.IsRobbinsMonroStepSize`, `IsTamedQLearningProcess`, and
`[IsProbabilityMeasure μ]`, without assuming bounded step-size variation
$\sum_n |\alpha_{n+1} - \alpha_n| < \infty$ or initial-iterate integrability, via the
bounded-increment logarithmic Lyapunov function $V(\theta) = \log(1 + \|\theta\|^2)$ from
`StochasticStabilityCore`, multi-step conditional expectation Markov perturbation bounds,
uniform finite-lag Doeblin mixing, and martingale-difference noise convergence.

## Main declarations

* `Papers.arxiv_2602_06146.prop_Qtamed_ubq`, `Papers.arxiv_2602_06146.prop_Qtamed`: almost-sure
  ultimate boundedness `\eqref{e:UBQ}` and combined Proposition `t:Qtamed` for Q-learning with the
  PBE eligibility vector.
* `Papers.arxiv_2602_06146.prop_QSGDtamed_ubq`, `Papers.arxiv_2602_06146.prop_QSGDtamed`:
  almost-sure ultimate boundedness `\eqref{e:UBQ}` and combined Proposition `t:Q-SGDtamed` for
  MSBE-SGD under any greedy tie-breaking selector.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_06146

section Helpers

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h; have h1 := measure_univ (μ := μ)
  rw [Set.eq_empty_of_isEmpty (Set.univ : Set Ω), measure_empty] at h1; exact zero_ne_one h1

private lemma integrable_of_sm_bound {Ω : Type*} {m mΩ : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf_sm : StronglyMeasurable[m] f)
    (B : ℝ) (hf_bd : ∀ᵐ ω ∂μ, |f ω| ≤ B) : Integrable f μ :=
  (MemLp.of_bound (p := 1) ((hf_sm.mono hm).aestronglyMeasurable (μ := μ)) B
    (hf_bd.mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω)).integrable le_rfl

private lemma sum_indicator_pair_apply {Ω α β : Type*} [Fintype α] [Fintype β]
    (X : Ω → α) (U : Ω → β) (f : α × β → Ω → ℝ) (ω : Ω) :
    (∑ z : α × β, Set.indicator {ω' | X ω' = z.1 ∧ U ω' = z.2} (f z) ω) = f (X ω, U ω) ω := by
  classical
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  rw [Finset.sum_eq_single (X ω, U ω)]
  · simp
  · intro z _ hz; simp only [ite_eq_right_iff]
    exact fun h ↦ (hz (Prod.ext h.1.symm h.2.symm)).elim
  · exact fun hm ↦ (hm (Finset.mem_univ _)).elim

private lemma ae_tendsto_weightedNoiseSum_of_bounded_md {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ → Ω → ℝ}
    (hd_md : IsMartingaleDifference d ℱ μ) {B : ℝ} (hd_bd : ∀ k, ∀ᵐ ω ∂μ, |d k ω| ≤ B)
    {w : ℕ → ℝ} (hw : Summable (fun k ↦ w k ^ 2)) :
    ∀ᵐ ω ∂μ, ∃ s : ℝ, Tendsto (fun n ↦ weightedNoiseSum (fun k _ ↦ w k) d n ω) atTop (𝓝 s) := by
  have hd_L2 (k : ℕ) : MemLp (d k) 2 μ :=
    MemLp.of_bound (μ := μ)
      (((hd_md.stronglyMeasurable_succ k).mono (ℱ.le (k + 1))).aestronglyMeasurable (μ := μ))
      B ((hd_bd k).mono fun ω hω ↦ by rw [Real.norm_eq_abs]; exact hω)
  have hvar (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω ∧
      μ[fun ω' ↦ ‖d k ω'‖ ^ 2 | ℱ k] ω ≤ B ^ 2 := by
    have hnn := condExp_nonneg (m := ℱ k) (μ := μ) (ae_of_all μ fun ω' ↦ sq_nonneg ‖d k ω'‖)
    have hle := condExp_mono (m := ℱ k) ((hd_L2 k).integrable_sq) (integrable_const (B ^ 2))
      ((hd_bd k).mono fun ω' hω' ↦ sq_le_sq' (abs_le.mp hω').1 (abs_le.mp hω').2)
    rw [condExp_const (ℱ.le k)] at hle
    simp_rw [Real.norm_eq_abs, sq_abs] at hnn ⊢
    filter_upwards [hnn, hle] with ω h1 h2; exact ⟨h1, h2⟩
  filter_upwards [hd_md.ae_exists_tendsto_deterministic_weightedNoiseSum_on_event hd_L2 w,
    ae_all_iff.mpr hvar] with ω hconv hωv
  refine hconv (Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (sq_nonneg _) (hωv k).1)
    (fun k ↦ mul_le_mul_of_nonneg_left (hωv k).2 (sq_nonneg _)) ?_)
  simpa [mul_comm] using hw.mul_left (B ^ 2)

private lemma abs_tele_le_of_step_bound {g : ℕ → ℝ} {α : ℕ → ℝ} {L : ℝ}
    (hstep : ∀ j, |g (j + 1) - g j| ≤ L * α j) (k₀ t : ℕ) :
    |g (k₀ + t) - g k₀| ≤ L * ∑ j ∈ Finset.Ico k₀ (k₀ + t), α j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right k₀ t), mul_add]
    exact (abs_sub_le _ (g (k₀ + t)) _).trans
      ((add_le_add (hstep (k₀ + t)) ih).trans_eq (add_comm _ _))

private lemma abs_condExp_tamed_markov_step_le {Ω S A : Type*} {d : ℕ}
    {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype A] [DecidableEq A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) (ν : A → ℝ) (hν : IsProbDist ν)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    {M_e : ℝ} (hMe : ∀ θ x u, ‖elig θ x u‖ ≤ M_e)
    {α : ℕ → ℝ} (hα : ∀ n, 0 ≤ α n) {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → S} {U : ℕ → Ω → A}
    (hproc : IsTamedQLearningProcess P c γ ψ ν ε κ elig α ℱ μ θ X U) (k s : ℕ) :
    let Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
    let C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
    let C_step := (C_max + (|γ| + 1) * Mψ) * M_e
    let C_pol := 2 + 8 * |κ| * Mψ
    ∀ (F : EuclideanSpace ℝ (Fin d) → S × A → ℝ) (B_F : ℝ),
      0 ≤ B_F → (∀ z, Continuous fun θ' ↦ F θ' z) → (∀ θ' z, |F θ' z| ≤ B_F) →
      ∀ᵐ ω ∂μ,
        |μ[fun ω' ↦ F (θ k ω') (X (k + s) ω', U (k + s) ω') | ℱ k] ω -
          ((tamedJointMatrix P ψ ν ε κ (θ k ω) ^ s) *ᵥ F (θ k ω)) (X k ω, U k ω)| ≤
          (s : ℝ) * (Fintype.card A : ℝ) * B_F * C_pol * C_step *
            ∑ j ∈ Finset.Ico k (k + s), α j := by
  intro Mψ C_max C_step C_pol F B_F hBF hF_cont hF_bd
  induction s generalizing F with
  | zero =>
    have hm := stronglyMeasurable_pair_comp (hproc.theta_adapted k) (hproc.state_adapted k)
      (hproc.action_adapted k) hF_cont
    have hint := integrable_of_sm_bound (ℱ.le k) hm B_F (ae_of_all μ fun _ ↦ hF_bd _ _)
    filter_upwards [(condExp_of_stronglyMeasurable (ℱ.le k) hm hint).eventuallyEq] with ω hω
    simp [hω]
  | succ s ih =>
    have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
      (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
    have hC : 0 ≤ C_max := le_trans (abs_nonneg _)
      (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (Classical.arbitrary (S × A))))
    have hCstep : 0 ≤ C_step := mul_nonneg (add_nonneg hC (mul_nonneg (by positivity) hMψ))
      (le_trans (norm_nonneg _) (hMe 0 (Classical.arbitrary S) (Classical.arbitrary A)))
    have hCpol : 0 ≤ C_pol := by positivity
    let F₁ : EuclideanSpace ℝ (Fin d) → S × A → ℝ :=
      fun θ' ↦ (tamedJointMatrix P ψ ν ε κ θ') *ᵥ F θ'
    have hF₁_cont : ∀ z, Continuous fun θ' ↦ F₁ θ' z := fun z ↦ by
      simp only [F₁, Matrix.mulVec, dotProduct, tamedJointMatrix_apply]
      exact continuous_finsetSum _ fun z' _ ↦
        (continuous_const.mul ((continuous_tamedGibbsPolicy ψ ν ε κ).matrix_elem z'.1 z'.2)).mul
          (hF_cont z')
    have hF₁_bd : ∀ θ' z, |F₁ θ' z| ≤ B_F := fun θ' z ↦ by
      have hT := isStochasticMatrix_jointTransitionMatrix hP
        (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀ hε₁ κ θ')
      exact abs_sum_prob_mul_le (hT.nonneg z) (hT.row_sum z) (F θ') (hF_bd θ')
    have hih := ih F₁ hF₁_cont hF₁_bd
    have hk_le : k ≤ k + s := Nat.le_add_right k s
    have hmeas_ks : StronglyMeasurable[ℱ (k + s)] (θ k) :=
      (hproc.theta_adapted k).mono (ℱ.mono hk_le)
    have hF₁_int_ks := integrable_of_sm_bound (ℱ.le (k + s))
      (stronglyMeasurable_pair_comp hmeas_ks (hproc.state_adapted (k + s))
        (hproc.action_adapted (k + s)) hF₁_cont) B_F (ae_of_all μ fun _ ↦ hF₁_bd _ _)
    have hF_expand : (fun ω ↦ F (θ k ω) (X (k + s + 1) ω, U (k + s + 1) ω)) =
        fun ω ↦ ∑ z' : S × A,
          Set.indicator {ω' | X (k + s + 1) ω' = z'.1 ∧ U (k + s + 1) ω' = z'.2}
            (fun ω' ↦ F (θ k ω') z') ω := by
      ext ω; exact (sum_indicator_pair_apply (X (k + s + 1)) (U (k + s + 1))
        (fun z' ω' ↦ F (θ k ω') z') ω).symm
    have hcond_ks := condExp_sum_indicator_next_pair hproc (n := k + s)
      (f := fun z' ω ↦ F (θ k ω) z')
      (fun z' ↦ (hF_cont z').comp_stronglyMeasurable hmeas_ks) (fun z' ω ↦ hF_bd _ _)
    rw [← hF_expand] at hcond_ks
    have hpol_near {q θ₀ : EuclideanSpace ℝ (Fin d)} {α₀ : ℝ} (hα₀ : 0 ≤ α₀)
        (hq : ‖q - θ₀‖ ≤ C_step * α₀ * radialScale θ₀) (x' : S) (u' : A) :
        |tamedGibbsPolicy ψ ν ε κ q x' u' - tamedGibbsPolicy ψ ν ε κ θ₀ x' u'| ≤
          C_pol * C_step * α₀ := by
      have hsup_le : 2 + 8 * |κ| *
          (Finset.univ.sup' Finset.univ_nonempty fun u'' : A ↦ ‖ψ (x', u'')‖) ≤ C_pol := by
        have hle : (Finset.univ.sup' Finset.univ_nonempty fun u'' : A ↦ ‖ψ (x', u'')‖) ≤ Mψ :=
          Finset.sup'_le _ _ fun u'' _ ↦ Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (x', u''))
        simp only [C_pol]; nlinarith [abs_nonneg κ]
      have hden : radialScale θ₀ ≤ 1 + max ‖q‖ ‖θ₀‖ :=
        (radialScale_le_one_add_norm θ₀).trans (by linarith [le_max_right ‖q‖ ‖θ₀‖])
      calc |tamedGibbsPolicy ψ ν ε κ q x' u' - tamedGibbsPolicy ψ ν ε κ θ₀ x' u'|
          ≤ C_pol * ‖q - θ₀‖ / radialScale θ₀ :=
            (abs_tamedGibbsPolicy_sub_le ψ ν hε₀ hε₁ κ q θ₀ x' u').trans
              (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hsup_le (norm_nonneg _))
                (radialScale_pos _) hden)
        _ ≤ (C_pol * C_step * α₀ * radialScale θ₀) / radialScale θ₀ :=
            div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hq hCpol).trans_eq (by ring))
              (radialScale_pos _).le
        _ = C_pol * C_step * α₀ := mul_div_cancel_right₀ _ (radialScale_pos θ₀).ne'
    have hpol_q (ω : Ω) (x' : S) (u' : A) :
        |tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig (α (k + s))
            (θ (k + s) ω) (X (k + s) ω) (U (k + s) ω) x') x' u' -
          tamedGibbsPolicy ψ ν ε κ (θ k ω) x' u'| ≤
          C_pol * C_step * ∑ j ∈ Finset.Ico k (k + s + 1), α j := by
      have hq1 := hpol_near (hα (k + s))
        (norm_qLearningStep_sub_le c γ ψ elig hMe (hα (k + s)) (θ (k + s) ω)
          (X (k + s) ω) (U (k + s) ω) x') x' u'
      have htele := abs_tele_le_of_step_bound (g := fun j ↦ tamedGibbsPolicy ψ ν ε κ (θ j ω) x' u')
        (L := C_pol * C_step) (fun j ↦ hpol_near (hα j) (by
          rw [hproc.recursion j ω]
          exact norm_qLearningStep_sub_le c γ ψ elig hMe (hα j) (θ j ω)
            (X j ω) (U j ω) (X (j + 1) ω)) x' u') k s
      rw [Finset.sum_Ico_succ_top (Nat.le_add_right k s), mul_add]
      exact (abs_sub_le _ (tamedGibbsPolicy ψ ν ε κ (θ (k + s) ω) x' u') _).trans
        ((add_le_add hq1 htele).trans_eq (add_comm _ _))
    have hstep_ae : ∀ᵐ ω ∂μ,
        |μ[fun ω' ↦ F (θ k ω') (X (k + s + 1) ω', U (k + s + 1) ω') | ℱ (k + s)] ω -
          F₁ (θ k ω) (X (k + s) ω, U (k + s) ω)| ≤
          (Fintype.card A : ℝ) * B_F * C_pol * C_step *
            ∑ j ∈ Finset.Ico k (k + s + 1), α j := by
      filter_upwards [hcond_ks] with ω hω; rw [hω]
      set x0 := X (k + s) ω; set u0 := U (k + s) ω
      have hF1_eq : F₁ (θ k ω) (x0, u0) = ∑ z' : S × A, F (θ k ω) z' *
          (P x0 u0 z'.1 * tamedGibbsPolicy ψ ν ε κ (θ k ω) z'.1 z'.2) := by
        simp only [F₁, Matrix.mulVec, dotProduct, tamedJointMatrix_apply]
        exact Finset.sum_congr rfl fun z' _ ↦ by ring
      rw [hF1_eq, ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
      simp_rw [show ∀ x' : S, ∑ u' : A,
          (F (θ k ω) (x', u') * (P x0 u0 x' * tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig
              (α (k + s)) (θ (k + s) ω) x0 u0 x') x' u') -
            F (θ k ω) (x', u') * (P x0 u0 x' * tamedGibbsPolicy ψ ν ε κ (θ k ω) x' u')) =
          P x0 u0 x' * ∑ u' : A, F (θ k ω) (x', u') *
            (tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig
              (α (k + s)) (θ (k + s) ω) x0 u0 x') x' u' -
              tamedGibbsPolicy ψ ν ε κ (θ k ω) x' u') from fun x' ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u' _ ↦ by ring]
      refine abs_sum_prob_mul_le (hP.nonneg x0 u0) (hP.sum_eq_one x0 u0) _ fun x' ↦ ?_
      calc |∑ u' : A, F (θ k ω) (x', u') * _|
          ≤ ∑ u' : A, |F (θ k ω) (x', u') * _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u' : A, B_F * (C_pol * C_step * ∑ j ∈ Finset.Ico k (k + s + 1), α j) :=
            Finset.sum_le_sum fun u' _ ↦ by
              rw [abs_mul]; exact mul_le_mul (hF_bd _ _) (hpol_q ω x' u') (abs_nonneg _) hBF
        _ = (Fintype.card A : ℝ) * B_F * C_pol * C_step *
              ∑ j ∈ Finset.Ico k (k + s + 1), α j := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
    have hcond_step := abs_condExp_sub_le_of_ae_abs_le (ℱ.le k) integrable_condExp
      hF₁_int_ks hstep_ae
    have hsum_mono : ∑ j ∈ Finset.Ico k (k + s), α j ≤ ∑ j ∈ Finset.Ico k (k + s + 1), α j :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_right (Nat.le_succ (k + s)))
        fun j _ _ ↦ hα j
    filter_upwards [hih, hcond_step, ℱ.condExp_condExp
      (fun ω' ↦ F (θ k ω') (X (k + s + 1) ω', U (k + s + 1) ω')) hk_le] with ω h1 h2 htow
    rw [htow] at h2
    rw [show k + (s + 1) = k + s + 1 from (add_assoc k s 1).symm, pow_succ,
      ← Matrix.mulVec_mulVec]
    calc |μ[fun ω' ↦ F (θ k ω') (X (k + s + 1) ω', U (k + s + 1) ω') | ℱ k] ω -
            ((tamedJointMatrix P ψ ν ε κ (θ k ω) ^ s) *ᵥ F₁ (θ k ω)) (X k ω, U k ω)|
        ≤ |μ[fun ω' ↦ F (θ k ω') (X (k + s + 1) ω', U (k + s + 1) ω') | ℱ k] ω -
              μ[fun ω' ↦ F₁ (θ k ω') (X (k + s) ω', U (k + s) ω') | ℱ k] ω| +
            |μ[fun ω' ↦ F₁ (θ k ω') (X (k + s) ω', U (k + s) ω') | ℱ k] ω -
              ((tamedJointMatrix P ψ ν ε κ (θ k ω) ^ s) *ᵥ F₁ (θ k ω)) (X k ω, U k ω)| :=
          abs_sub_le _ _ _
      _ ≤ (Fintype.card A : ℝ) * B_F * C_pol * C_step * ∑ j ∈ Finset.Ico k (k + s + 1), α j +
            (s : ℝ) * (Fintype.card A : ℝ) * B_F * C_pol * C_step *
              ∑ j ∈ Finset.Ico k (k + s + 1), α j :=
          add_le_add h2 (h1.trans (mul_le_mul_of_nonneg_left hsum_mono (by positivity)))
      _ = ((s + 1 : ℕ) : ℝ) * (Fintype.card A : ℝ) * B_F * C_pol * C_step *
            ∑ j ∈ Finset.Ico k (k + s + 1), α j := by push_cast; ring

private lemma eventually_le_of_lyap_drift {V α E : ℕ → ℝ}
    (hα_nn : ∀ k, 0 ≤ α k) (hα_nsum : ¬ Summable α) (hα_lim : Tendsto α atTop (𝓝 0))
    (hE_cauchy : CauchySeq E) {N₀ : ℕ} {V_thr C_jump ε_drift : ℝ}
    (hε : 0 < ε_drift)
    (hjump : ∀ k ≥ N₀, V (k + 1) - V k ≤ C_jump * α k)
    (hdrift : ∀ k ≥ N₀, V_thr ≤ V k → V (k + 1) - V k ≤ -ε_drift * α k + (E (k + 1) - E k)) :
    ∀ᶠ n in atTop, V n ≤ V_thr + 1 := by
  have hClim : Tendsto (fun k ↦ C_jump * α k) atTop (𝓝 0) := by
    simpa [mul_zero] using hα_lim.const_mul C_jump
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hClim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.mp hE_cauchy (1 / 2) (by norm_num)
  set N := max N₀ (max N₁ N₂)
  have hN_N0 : N₀ ≤ N := le_max_left _ _
  have hN_N1 : N₁ ≤ N := le_trans (le_max_left _ _) (le_max_right _ _)
  have hN_N2 : N₂ ≤ N := le_trans (le_max_right _ _) (le_max_right _ _)
  have htele {a b : ℕ} (ha : N ≤ a) (hab : a ≤ b)
      (hge : ∀ k ∈ Finset.Ico a b, V_thr ≤ V k) :
      V b - V a ≤ -ε_drift * ∑ k ∈ Finset.Ico a b, α k + (E b - E a) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hk_mem : b ∈ Finset.Ico a (b + 1) := Finset.mem_Ico.mpr ⟨hab, Nat.lt_succ_self b⟩
      have ih' := ih fun k hk ↦ hge k (Finset.Ico_subset_Ico_right (Nat.le_succ b) hk)
      have hb_drift := hdrift b (le_trans hN_N0 (le_trans ha hab)) (hge b hk_mem)
      rw [Finset.sum_Ico_succ_top hab, mul_add]; linarith
  have hE_diff_lt {a b : ℕ} (ha : N ≤ a) (hb : N ≤ b) : E b - E a < 1 / 2 := by
    have hdist := hN₂ b (le_trans hN_N2 hb) a (le_trans hN_N2 ha)
    rw [Real.dist_eq] at hdist; exact (le_abs_self _).trans_lt hdist
  have hex : ∃ k₀ ≥ N, V k₀ < V_thr := by
    by_contra hno; push Not at hno
    have hsub : Tendsto (fun t : ℕ ↦ stepClock α (N + t) - stepClock α N) atTop atTop := by
      simpa only [← sub_eq_add_neg, add_comm _ N, Function.comp_apply] using
        Filter.tendsto_atTop_add_const_right atTop (-stepClock α N)
          (((tendsto_stepClock_atTop_iff_not_summable hα_nn).mpr hα_nsum).comp
            (tendsto_add_atTop_nat N))
    have hclk : Tendsto (fun t : ℕ ↦ ε_drift * (stepClock α (N + t) - stepClock α N))
        atTop atTop := Tendsto.const_mul_atTop hε hsub
    obtain ⟨t, ht⟩ := eventually_atTop.mp (hclk.eventually_gt_atTop (V N - V_thr + 1))
    have ht_le := htele le_rfl (Nat.le_add_right N t) fun k hk ↦ hno k (Finset.mem_Ico.mp hk).1
    rw [← stepClock_sub_of_le (Nat.le_add_right N t)] at ht_le
    linarith [ht t le_rfl, hno (N + t) (Nat.le_add_right N t),
      hE_diff_lt le_rfl (Nat.le_add_right N t)]
  obtain ⟨k₀, hk₀_ge, hk₀_lt⟩ := hex
  refine eventually_atTop.mpr ⟨k₀, fun n hn ↦ ?_⟩
  by_contra hgt; push Not at hgt
  let Sset := (Finset.Icc k₀ n).filter fun j ↦ V j < V_thr
  have hSne : Sset.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr hn, hk₀_lt⟩⟩
  set m := Sset.max' hSne
  have hm_mem := Finset.mem_filter.mp (Finset.max'_mem Sset hSne)
  have hk₀_le_m : k₀ ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
  have hm_le_n : m ≤ n := (Finset.mem_Icc.mp hm_mem.1).2
  have hm_lt : V m < V_thr := hm_mem.2
  have hm1_le_n : m + 1 ≤ n := lt_of_le_of_ne hm_le_n fun heq ↦ by rw [heq] at hm_lt; linarith
  have hm_jump : V (m + 1) - V m ≤ 1 / 2 :=
    (hjump m (le_trans hN_N0 (le_trans hk₀_ge hk₀_le_m))).trans
      (hN₁ m (le_trans hN_N1 (le_trans hk₀_ge hk₀_le_m))).le
  have htail_ge : ∀ k ∈ Finset.Ico (m + 1) n, V_thr ≤ V k := fun k hk ↦ by
    have hk_mem := Finset.mem_Ico.mp hk
    have hk_icc : k ∈ Finset.Icc k₀ n := Finset.mem_Icc.mpr ⟨by omega, le_of_lt hk_mem.2⟩
    by_contra hlt; push Not at hlt
    have hle_m : k ≤ m := Finset.le_max' Sset k (Finset.mem_filter.mpr ⟨hk_icc, hlt⟩)
    omega
  have htail_tele := htele (by omega) hm1_le_n htail_ge
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico (m + 1) n, α k := Finset.sum_nonneg fun k _ ↦ hα_nn k
  have hE_lt := hE_diff_lt (by omega : N ≤ m + 1) (le_trans hk₀_ge hn)
  nlinarith

private theorem tamedQLearning_ae_eventually_norm_le {Ω S A : Type*} {d : ℕ}
    {mΩ : MeasurableSpace Ω} [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P) (c : S → A → ℝ) (γ : ℝ)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) (κ : ℝ)
    (elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d))
    {M_e M_in L_in ε₀ b₀ : ℝ} (hMin : 0 ≤ M_in) (hLin : 0 ≤ L_in)
    (hε₀_pos : 0 < ε₀) (hb₀_pos : 0 < b₀)
    (hMe : ∀ θ x u, ‖elig θ x u‖ ≤ M_e)
    (h_cont : ∀ x u, Continuous fun θ ↦ ⟪θ, elig θ x u⟫_ℝ)
    (h_bd : ∀ θ x u, |⟪θ, elig θ x u⟫_ℝ / radialScale θ| ≤ M_in)
    (h_lip : ∀ θ₁ θ₂ x u,
      |⟪θ₁, elig θ₁ x u⟫_ℝ / radialScale θ₁ - ⟪θ₂, elig θ₂ x u⟫_ℝ / radialScale θ₂| ≤
        L_in * ‖θ₁ - θ₂‖ / radialScale θ₁)
    (h_lyap : ∀ θ : EuclideanSpace ℝ (Fin d), max b₀ 1 ≤ ‖θ‖ →
      tamedAvgDriftScalar P c γ ψ ν ε κ elig θ ≤ -(ε₀ / 2))
    {α : ℕ → ℝ} (hα : IsRobbinsMonroStepSize α)
    {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → S} {U : ℕ → Ω → A}
    (hproc : IsTamedQLearningProcess P c γ ψ ν ε κ elig α ℱ μ θ X U) :
    let B := Real.sqrt ((1 + max b₀ 1 ^ 2) * Real.exp 1)
    ∀ᵐ ω ∂μ, (∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) ∧ Filter.limsup (fun n ↦ ‖θ n ω‖) atTop ≤ B := by
  classical
  have := nonempty_of_isProbabilityMeasure μ
  have hS_ne : Nonempty S := ⟨X 0 (Classical.arbitrary Ω)⟩
  set Mψ := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖
  set C_max := Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ |c z.1 z.2|
  set C_step := (C_max + (|γ| + 1) * Mψ) * M_e
  set C_pol := 2 + 8 * |κ| * Mψ
  have hMψ : 0 ≤ Mψ := le_trans (norm_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
  have hC : 0 ≤ C_max := le_trans (abs_nonneg _)
    (Finset.le_sup' (fun z : S × A ↦ |c z.1 z.2|) (mem_univ (Classical.arbitrary (S × A))))
  have hCstep : 0 ≤ C_step := mul_nonneg (add_nonneg hC (mul_nonneg (by positivity) hMψ))
    (le_trans (norm_nonneg _) (hMe 0 (Classical.arbitrary S) (Classical.arbitrary A)))
  obtain ⟨M_h, hMh, L_h, hLh, L_hb, hLhb, h_bd_mean, h_lip_mean, hb_bd, hb_lip⟩ :=
    abs_tamedAvgDriftScalar_le_and_lip hP c γ ψ hν hApU hε₀ hε₁ κ elig hMin hLin h_bd h_lip
  obtain ⟨M, hM_pos, hdoeb⟩ := doeblin_tamedJointMatrix_lag_bound hP ψ hν hApU hε₀ hε₁
    (by positivity : 0 < ε₀ / 8) hMh
  set C_mix := (L_h + (M : ℝ) * (Fintype.card A : ℝ) * M_h * C_pol + L_hb) * C_step
  have hg_cont (x : S) (u : A) (x' : S) :
      Continuous fun θ' ↦ tamedDriftScalar c γ ψ elig θ' x u x' := by
    rw [show (fun θ' ↦ tamedDriftScalar c γ ψ elig θ' x u x') = fun θ' ↦
      ((c x u + γ * minQ ψ θ' x' - ⟪θ', ψ (x, u)⟫_ℝ) * ⟪θ', elig θ' x u⟫_ℝ) /
        (1 + ‖θ'‖ ^ 2) by
        ext θ'; rw [tamedDriftScalar_apply, real_inner_smul_right, ← linearQ_def ψ θ' x u]; rfl]
    exact (((continuous_const.add (continuous_const.mul (continuous_minQ ψ x'))).sub
      (continuous_id.inner continuous_const)).mul (h_cont x u)).div
      (continuous_const.add (continuous_norm.pow 2)) (fun _ ↦ by positivity)
  have hh_cont (z : S × A) : Continuous fun θ' ↦ tamedMeanDriftScalar P c γ ψ elig θ' z := by
    rw [show (fun θ' ↦ tamedMeanDriftScalar P c γ ψ elig θ' z) = fun θ' ↦
      (bellmanResidual P c γ ψ θ' z.1 z.2 * ⟪θ', elig θ' z.1 z.2⟫_ℝ) / (1 + ‖θ'‖ ^ 2) by
        ext θ'; rw [tamedMeanDriftScalar_apply]]
    exact ((continuous_bellmanResidual P c γ ψ z.1 z.2).mul (h_cont z.1 z.2)).div
      (continuous_const.add (continuous_norm.pow 2)) (fun _ ↦ by positivity)
  have hhb_cont : Continuous fun θ' ↦ tamedAvgDriftScalar P c γ ψ ν ε κ elig θ' := by
    rw [show (fun θ' ↦ tamedAvgDriftScalar P c γ ψ ν ε κ elig θ') = fun θ' ↦
      ∑ z : S × A, tamedJointStationary P ψ ν ε κ θ' z * tamedMeanDriftScalar P c γ ψ elig θ' z by
        ext θ'; rw [tamedAvgDriftScalar_apply]]
    exact continuous_finsetSum _ fun z _ ↦ ((continuous_apply z).comp
      (continuous_tamedJointStationary hP ψ hν hApU.isUnichain hε₀ hε₁.le κ)).mul (hh_cont z)
  let gProc (k : ℕ) (ω : Ω) : ℝ :=
    tamedDriftScalar c γ ψ elig (θ k ω) (X k ω) (U k ω) (X (k + 1) ω)
  let hProc (k : ℕ) (ω : Ω) : ℝ := tamedMeanDriftScalar P c γ ψ elig (θ k ω) (X k ω, U k ω)
  let hbProc (k : ℕ) (ω : Ω) : ℝ := tamedAvgDriftScalar P c γ ψ ν ε κ elig (θ k ω)
  let D_one (k : ℕ) (ω : Ω) : ℝ := gProc k ω - hProc k ω
  let ξ (k : ℕ) (ω : Ω) : ℝ := hProc k ω - hbProc k ω
  let D_lag (r m : ℕ) (ω : Ω) : ℝ := μ[ξ (m + r + 1) | ℱ (m + 1)] ω - μ[ξ (m + r + 1) | ℱ m] ω
  have hg_sm (k : ℕ) : StronglyMeasurable[ℱ (k + 1)] (gProc k) := by
    have heq : gProc k = ∑ p : (S × A) × S,
        Set.indicator {ω | (X k ω, U k ω) = p.1 ∧ X (k + 1) ω = p.2}
          (fun ω ↦ tamedDriftScalar c γ ψ elig (θ k ω) p.1.1 p.1.2 p.2) := by
      ext ω; dsimp only [gProc]
      rw [Finset.sum_apply, sum_indicator_pair_apply]
    rw [heq]; refine Finset.stronglyMeasurable_sum Finset.univ fun p _ ↦ ?_
    have hk1 : ℱ k ≤ ℱ (k + 1) := ℱ.mono (Nat.le_succ k)
    have hs : MeasurableSet[ℱ (k + 1)] {ω | (X k ω, U k ω) = p.1 ∧ X (k + 1) ω = p.2} := by
      rw [show {ω | (X k ω, U k ω) = p.1 ∧ X (k + 1) ω = p.2} =
        {ω | (X k ω = p.1.1 ∧ U k ω = p.1.2) ∧ X (k + 1) ω = p.2} by ext ω; simp [Prod.ext_iff]]
      exact ((hk1 _ (hproc.state_adapted k (measurableSet_singleton p.1.1))).inter
        (hk1 _ (hproc.action_adapted k (measurableSet_singleton p.1.2)))).inter
        (hproc.state_adapted (k + 1) (measurableSet_singleton p.2))
    exact ((hg_cont p.1.1 p.1.2 p.2).comp_stronglyMeasurable
      ((hproc.theta_adapted k).mono hk1)).indicator hs
  have hh_sm (k : ℕ) : StronglyMeasurable[ℱ k] (hProc k) :=
    stronglyMeasurable_pair_comp (hproc.theta_adapted k) (hproc.state_adapted k)
      (hproc.action_adapted k) hh_cont
  have hhb_sm (k : ℕ) : StronglyMeasurable[ℱ k] (hbProc k) :=
    hhb_cont.comp_stronglyMeasurable (hproc.theta_adapted k)
  have hξ_sm (k : ℕ) : StronglyMeasurable[ℱ k] (ξ k) := (hh_sm k).sub (hhb_sm k)
  have hξ_bd (k : ℕ) (ω : Ω) : |ξ k ω| ≤ 2 * M_h :=
    (abs_sub _ _).trans (by linarith [h_bd_mean (θ k ω) (X k ω, U k ω), hb_bd (θ k ω)])
  have hξ_int (k : ℕ) : Integrable (ξ k) μ :=
    integrable_of_sm_bound (ℱ.le k) (hξ_sm k) (2 * M_h) (ae_of_all μ (hξ_bd k))
  have hD1_bd (k : ℕ) (ω : Ω) : |D_one k ω| ≤ C_step + M_h :=
    (abs_sub _ _).trans
      (add_le_add (abs_tamedDriftScalar_le c γ ψ elig hMe _ _ _ _) (h_bd_mean _ _))
  have hD1_md : IsMartingaleDifference D_one ℱ μ := by
    refine isMartingaleDifference_iff.mpr
      ⟨fun k ↦ (hg_sm k).sub ((hh_sm k).mono (ℱ.mono (Nat.le_succ k))), fun k ↦ ?_, fun k ↦ ?_⟩
    · exact integrable_of_sm_bound (ℱ.le (k + 1))
        ((hg_sm k).sub ((hh_sm k).mono (ℱ.mono (Nat.le_succ k)))) (C_step + M_h)
        (ae_of_all μ (hD1_bd k))
    · have hh_int := integrable_of_sm_bound (ℱ.le k) (hh_sm k) M_h
        (ae_of_all μ fun _ ↦ h_bd_mean _ _)
      have hg_int := integrable_of_sm_bound (ℱ.le (k + 1)) (hg_sm k) C_step
        (ae_of_all μ fun _ ↦ abs_tamedDriftScalar_le c γ ψ elig hMe _ _ _ _)
      let fD (z' : S × A) (ω : Ω) : ℝ := tamedDriftScalar c γ ψ elig (θ k ω) (X k ω) (U k ω) z'.1
      have hfD_sm (z' : S × A) : StronglyMeasurable[ℱ k] (fD z') :=
        stronglyMeasurable_pair_comp (hproc.theta_adapted k) (hproc.state_adapted k)
          (hproc.action_adapted k) (F := fun θ' z ↦ tamedDriftScalar c γ ψ elig θ' z.1 z.2 z'.1)
          fun z ↦ hg_cont z.1 z.2 z'.1
      have hg_expand : gProc k = fun ω ↦ ∑ z' : S × A,
          Set.indicator {ω' | X (k + 1) ω' = z'.1 ∧ U (k + 1) ω' = z'.2} (fD z') ω := by
        ext ω; exact (sum_indicator_pair_apply (X (k + 1)) (U (k + 1)) fD ω).symm
      have hcond_g := condExp_sum_indicator_next_pair hproc (n := k) hfD_sm
        fun z' ω ↦ abs_tamedDriftScalar_le c γ ψ elig hMe _ _ _ _
      rw [← hg_expand] at hcond_g
      filter_upwards [condExp_sub hg_int hh_int (ℱ k), hcond_g,
        (condExp_of_stronglyMeasurable (ℱ.le k) (hh_sm k) hh_int).eventuallyEq] with ω hs hcg hch
      simp only [D_one, Pi.sub_apply, Pi.zero_apply] at hs hch ⊢
      change μ[gProc k - hProc k | ℱ k] ω = 0; rw [hs, hcg, hch]
      have hpol_eq : (∑ z' : S × A, fD z' ω * (P (X k ω) (U k ω) z'.1 *
          tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig (α k) (θ k ω) (X k ω) (U k ω) z'.1)
            z'.1 z'.2)) = hProc k ω := by
        rw [Fintype.sum_prod_type]
        have hrow (x' : S) : ∑ u' : A, fD (x', u') ω * (P (X k ω) (U k ω) x' *
            tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig (α k) (θ k ω) (X k ω) (U k ω) x')
              x' u') =
            P (X k ω) (U k ω) x' * tamedDriftScalar c γ ψ elig (θ k ω) (X k ω) (U k ω) x' := by
          simp_rw [show ∀ u' : A, fD (x', u') ω * (P (X k ω) (U k ω) x' *
              tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig (α k) (θ k ω) (X k ω) (U k ω) x')
                x' u') =
              (P (X k ω) (U k ω) x' * tamedDriftScalar c γ ψ elig (θ k ω) (X k ω) (U k ω) x') *
                tamedGibbsPolicy ψ ν ε κ (qLearningStep c γ ψ elig (α k) (θ k ω) (X k ω) (U k ω) x')
                  x' u' from fun u' ↦ by simp only [fD]; ring,
            ← Finset.mul_sum, (isStochasticMatrix_tamedGibbsPolicy ψ hν hε₀.le hε₁.le κ _).row_sum,
            mul_one]
        simp_rw [hrow]; exact sum_tamedDriftScalar_eq hP c γ ψ elig (θ k ω) (X k ω) (U k ω)
      rw [hpol_eq, sub_self]
  have hD1_conv := ae_tendsto_weightedNoiseSum_of_bounded_md hD1_md (fun k ↦ ae_of_all μ (hD1_bd k))
    hα.summable_sq
  have hDlag_bd (r m : ℕ) : ∀ᵐ ω ∂μ, |D_lag r m ω| ≤ 4 * M_h := by
    have hce (s : ℕ) : ∀ᵐ ω ∂μ, |μ[ξ (m + r + 1) | ℱ s] ω| ≤ 2 * M_h :=
      (abs_condExp_sub_le_of_ae_abs_le (ℱ.le s) (hξ_int _) (integrable_zero Ω ℝ μ)
        (ae_of_all μ fun ω ↦ by simpa using hξ_bd (m + r + 1) ω)).mono fun ω hω ↦ by
          simpa [condExp_zero] using hω
    filter_upwards [hce (m + 1), hce m] with ω h1 h2; exact (abs_sub _ _).trans (by linarith)
  have hDlag_md (r : ℕ) : IsMartingaleDifference (D_lag r) ℱ μ := by
    have hsm (m : ℕ) : StronglyMeasurable[ℱ (m + 1)] (D_lag r m) :=
      (stronglyMeasurable_condExp (f := ξ (m + r + 1))).sub
        ((stronglyMeasurable_condExp (m := ℱ m) (f := ξ (m + r + 1))).mono
          (ℱ.mono (Nat.le_succ m)))
    refine isMartingaleDifference_iff.mpr ⟨hsm, fun m ↦
      integrable_of_sm_bound (ℱ.le (m + 1)) (hsm m) (4 * M_h) (hDlag_bd r m), fun m ↦ ?_⟩
    change μ[μ[ξ (m + r + 1) | ℱ (m + 1)] - μ[ξ (m + r + 1) | ℱ m] | ℱ m] =ᵐ[μ] 0
    filter_upwards [condExp_sub (integrable_condExp (m := ℱ (m + 1)) (f := ξ (m + r + 1)))
      (integrable_condExp (m := ℱ m) (f := ξ (m + r + 1))) (ℱ m),
      ℱ.condExp_condExp (ξ (m + r + 1)) (Nat.le_succ m),
      (condExp_of_stronglyMeasurable (μ := μ) (ℱ.le m)
        (stronglyMeasurable_condExp (f := ξ (m + r + 1)))
        (integrable_condExp (f := ξ (m + r + 1)))).eventuallyEq]
      with ω hs ht hself
    simp only [Pi.sub_apply, Pi.zero_apply] at hs ht hself ⊢; rw [hs, ht, hself, sub_self]
  have hDlag_conv (r : ℕ) : ∀ᵐ ω ∂μ, ∃ s : ℝ,
      Tendsto (fun n ↦ weightedNoiseSum (fun m _ ↦ α (m + r + 1)) (D_lag r) n ω) atTop (𝓝 s) :=
    ae_tendsto_weightedNoiseSum_of_bounded_md (hDlag_md r) (hDlag_bd r)
      (by simpa [Nat.add_assoc] using (summable_nat_add_iff (r + 1)).mpr hα.summable_sq)
  have hstep_norm (j : ℕ) (ω : Ω) :
      ‖θ j ω - θ (j + 1) ω‖ ≤ C_step * α j * radialScale (θ j ω) := by
    rw [norm_sub_rev, hproc.recursion j ω]
    exact norm_qLearningStep_sub_le c γ ψ elig hMe (hα.nonneg j) (θ j ω) (X j ω) (U j ω)
      (X (j + 1) ω)
  have hstep_lip {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} (hL : 0 ≤ L)
      (hlip : ∀ θ₁ θ₂, |f θ₁ - f θ₂| ≤ L * ‖θ₁ - θ₂‖ / radialScale θ₁) (j : ℕ) (ω : Ω) :
      |f (θ (j + 1) ω) - f (θ j ω)| ≤ L * C_step * α j := by
    rw [abs_sub_comm]
    calc |f (θ j ω) - f (θ (j + 1) ω)|
        ≤ L * ‖θ j ω - θ (j + 1) ω‖ / radialScale (θ j ω) := hlip _ _
      _ ≤ (L * C_step * α j * radialScale (θ j ω)) / radialScale (θ j ω) :=
          div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (hstep_norm j ω) hL).trans_eq (by ring))
            (radialScale_pos _).le
      _ = L * C_step * α j := mul_div_cancel_right₀ _ (radialScale_pos (θ j ω)).ne'
  have hmix_k (k : ℕ) (hk : M ≤ k) : ∀ᵐ ω ∂μ,
      |μ[ξ k | ℱ (k - M)] ω| ≤ ε₀ / 8 + C_mix * ∑ j ∈ Finset.Ico (k - M) k, α j := by
    set k₀ := k - M; have hk_eq : k₀ + M = k := Nat.sub_add_cancel hk
    have hh_int (k' : ℕ) := integrable_of_sm_bound (ℱ.le k') (hh_sm k') M_h
      (ae_of_all μ fun _ ↦ h_bd_mean _ _)
    have hhb_int (k' : ℕ) := integrable_of_sm_bound (ℱ.le k') (hhb_sm k') M_h
      (ae_of_all μ fun _ ↦ hb_bd _)
    have hh0_int := integrable_of_sm_bound (ℱ.le k) (stronglyMeasurable_pair_comp
      ((hproc.theta_adapted k₀).mono (ℱ.mono (Nat.sub_le k M)))
      (hproc.state_adapted k) (hproc.action_adapted k) hh_cont) M_h
      (ae_of_all μ fun _ ↦ h_bd_mean _ _)
    have hp1 : ∀ᵐ ω ∂μ, |μ[hProc k | ℱ k₀] ω -
        μ[fun ω' ↦ tamedMeanDriftScalar P c γ ψ elig (θ k₀ ω') (X k ω', U k ω') | ℱ k₀] ω| ≤
        L_h * C_step * ∑ j ∈ Finset.Ico k₀ k, α j :=
      abs_condExp_sub_le_of_ae_abs_le (ℱ.le k₀) (hh_int k) hh0_int (ae_of_all μ fun ω ↦ by
        simpa only [hk_eq] using abs_tele_le_of_step_bound
          (g := fun j ↦ tamedMeanDriftScalar P c γ ψ elig (θ j ω) (X k ω, U k ω))
          (fun j ↦ hstep_lip hLh (fun θ₁ θ₂ ↦ h_lip_mean θ₁ θ₂ (X k ω, U k ω)) j ω) k₀ M)
    have hp2 : ∀ᵐ ω ∂μ,
        |μ[fun ω' ↦ tamedMeanDriftScalar P c γ ψ elig (θ k₀ ω') (X k ω', U k ω') | ℱ k₀] ω -
          ((tamedJointMatrix P ψ ν ε κ (θ k₀ ω) ^ M) *ᵥ
            (tamedMeanDriftScalar P c γ ψ elig (θ k₀ ω))) (X k₀ ω, U k₀ ω)| ≤
          (M : ℝ) * (Fintype.card A : ℝ) * M_h * C_pol * C_step * ∑ j ∈ Finset.Ico k₀ k, α j := by
      simpa only [hk_eq] using abs_condExp_tamed_markov_step_le hP c γ ψ ν hν hε₀.le hε₁.le κ elig
        hMe hα.nonneg hproc k₀ M (tamedMeanDriftScalar P c γ ψ elig) M_h hMh hh_cont h_bd_mean
    have hp3 (ω : Ω) : |((tamedJointMatrix P ψ ν ε κ (θ k₀ ω) ^ M) *ᵥ
          (tamedMeanDriftScalar P c γ ψ elig (θ k₀ ω))) (X k₀ ω, U k₀ ω) - hbProc k₀ ω| ≤
        ε₀ / 8 := by
      simpa [hbProc, tamedAvgDriftScalar_apply] using
        hdoeb κ (θ k₀ ω) (tamedMeanDriftScalar P c γ ψ elig (θ k₀ ω)) (h_bd_mean _) (X k₀ ω, U k₀ ω)
    have hp4 : ∀ᵐ ω ∂μ,
        |hbProc k₀ ω - μ[hbProc k | ℱ k₀] ω| ≤ L_hb * C_step * ∑ j ∈ Finset.Ico k₀ k, α j := by
      have hsub := abs_condExp_sub_le_of_ae_abs_le (ℱ.le k₀) (hhb_int k₀) (hhb_int k)
        (ae_of_all μ fun ω ↦ by
          rw [abs_sub_comm]; simpa only [hk_eq] using abs_tele_le_of_step_bound
            (g := fun j ↦ tamedAvgDriftScalar P c γ ψ ν ε κ elig (θ j ω))
            (fun j ↦ hstep_lip hLhb hb_lip j ω) k₀ M)
      filter_upwards [hsub, (condExp_of_stronglyMeasurable (ℱ.le k₀) (hhb_sm k₀)
        (hhb_int k₀)).eventuallyEq] with ω h1 h2; simpa [h2] using h1
    filter_upwards [condExp_sub (hh_int k) (hhb_int k) (ℱ k₀), hp1, hp2, hp4] with ω hs h1 h2 h4
    simp only [ξ, Pi.sub_apply] at hs ⊢; change |μ[hProc k - hbProc k | ℱ k₀] ω| ≤ _; rw [hs]
    set A1 := μ[fun ω' ↦ tamedMeanDriftScalar P c γ ψ elig (θ k₀ ω') (X k ω', U k ω') | ℱ k₀] ω
    set A2 := ((tamedJointMatrix P ψ ν ε κ (θ k₀ ω) ^ M) *ᵥ
      (tamedMeanDriftScalar P c γ ψ elig (θ k₀ ω))) (X k₀ ω, U k₀ ω)
    calc |μ[hProc k | ℱ k₀] ω - μ[hbProc k | ℱ k₀] ω|
        ≤ |μ[hProc k | ℱ k₀] ω - A1| + (|A1 - A2| + (|A2 - hbProc k₀ ω| +
            |hbProc k₀ ω - μ[hbProc k | ℱ k₀] ω|)) :=
          (abs_sub_le _ A1 _).trans (add_le_add le_rfl
            ((abs_sub_le _ A2 _).trans (add_le_add le_rfl (abs_sub_le _ (hbProc k₀ ω) _))))
      _ ≤ L_h * C_step * ∑ j ∈ Finset.Ico k₀ k, α j +
            ((M : ℝ) * (Fintype.card A : ℝ) * M_h * C_pol * C_step *
              ∑ j ∈ Finset.Ico k₀ k, α j + (ε₀ / 8 + L_hb * C_step * ∑ j ∈ Finset.Ico k₀ k, α j)) :=
          add_le_add h1 (add_le_add h2 (add_le_add (hp3 ω) h4))
      _ = ε₀ / 8 + C_mix * ∑ j ∈ Finset.Ico k₀ k, α j := by simp only [C_mix]; ring
  have hmix_all : ∀ᵐ ω ∂μ, ∀ k : ℕ, M ≤ k →
      |μ[ξ k | ℱ (k - M)] ω| ≤ ε₀ / 8 + C_mix * ∑ j ∈ Finset.Ico (k - M) k, α j :=
    ae_all_iff.mpr fun k ↦ if hk : M ≤ k then (hmix_k k hk).mono fun ω hω _ ↦ hω
      else ae_of_all μ fun _ hk' ↦ (hk hk').elim
  have hcond_self : ∀ᵐ ω ∂μ, ∀ k : ℕ, μ[ξ k | ℱ k] ω = ξ k ω :=
    ae_all_iff.mpr fun k ↦
      (condExp_of_stronglyMeasurable (ℱ.le k) (hξ_sm k) (hξ_int k)).eventuallyEq
  have htele_sum (f : ℕ → ℝ) (n : ℕ) : ∑ r ∈ Finset.range n, (f r - f (r + 1)) = f 0 - f n := by
    induction n with | zero => simp | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hIco_tendsto : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.Ico (k - M) k, α j) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hM_pos' : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hα.tendsto_zero (δ / (2 * (M : ℝ))) (by positivity)
    refine ⟨K + M, fun k hk ↦ ?_⟩
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico (k - M) k, α j := Finset.sum_nonneg fun j _ ↦ hα.nonneg j
    have hsum_le : ∑ j ∈ Finset.Ico (k - M) k, α j ≤ δ / 2 := calc
      ∑ j ∈ Finset.Ico (k - M) k, α j ≤ ∑ _j ∈ Finset.Ico (k - M) k, δ / (2 * (M : ℝ)) :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj_lt := hK j (by have := (Finset.mem_Ico.mp hj).1; omega)
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (hα.nonneg j)] at hj_lt; exact hj_lt.le
      _ ≤ (M : ℝ) * (δ / (2 * (M : ℝ))) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (by rw [Nat.card_Ico]; omega : (Finset.Ico (k - M) k).card ≤ M)
      _ = δ / 2 := by rw [mul_div_assoc', mul_comm (M : ℝ) δ, mul_div_mul_right _ _ hM_pos'.ne']
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hsum_nn]; linarith
  have htail_lim : Tendsto (fun k : ℕ ↦
      2 * C_mix * (∑ j ∈ Finset.Ico (k - M) k, α j) + C_step ^ 2 * α k) atTop (𝓝 0) := by
    simpa using ((hIco_tendsto.const_mul (2 * C_mix)).add (hα.tendsto_zero.const_mul (C_step ^ 2)))
  obtain ⟨N₀_raw, hN₀_raw⟩ := eventually_atTop.mp
    (htail_lim.eventually (gt_mem_nhds (by positivity : 0 < ε₀ / 4)))
  set N₀ := max M N₀_raw; set V_thr := Real.log (1 + max b₀ 1 ^ 2)
  set B := Real.sqrt ((1 + max b₀ 1 ^ 2) * Real.exp 1)
  filter_upwards [hD1_conv, ae_all_iff.mpr hDlag_conv, hcond_self, hmix_all]
    with ω ⟨s1, hs1⟩ hdl hself hmix
  choose sLag hsLag using hdl
  let E : ℕ → ℝ := fun k ↦ 2 * weightedNoiseSum (fun j _ ↦ α j) D_one k ω +
    2 * ∑ r ∈ Finset.range M,
      weightedNoiseSum (fun m _ ↦ α (m + r + 1)) (D_lag r) (k - (r + 1)) ω
  have hE_lim : Tendsto E atTop (𝓝 (2 * s1 + 2 * ∑ r ∈ Finset.range M, sLag r)) :=
    (hs1.const_mul 2).add ((tendsto_finsetSum _ fun r _ ↦ (hsLag r).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b + (r + 1), fun k hk ↦ by omega⟩)).const_mul 2)
  have hstep_v (k : ℕ) : ‖θ (k + 1) ω - θ k ω‖ ≤ C_step * α k * radialScale (θ k ω) := by
    rw [hproc.recursion k ω]
    exact norm_qLearningStep_sub_le c γ ψ elig hMe (hα.nonneg k) (θ k ω) (X k ω) (U k ω)
      (X (k + 1) ω)
  have hjump (k : ℕ) (_hk : N₀ ≤ k) :
      logLyap (θ (k + 1) ω) - logLyap (θ k ω) ≤ (2 * C_step) * α k := by
    rw [(add_sub_cancel (θ k ω) (θ (k + 1) ω)).symm]
    calc logLyap (θ k ω + (θ (k + 1) ω - θ k ω)) - logLyap (θ k ω)
        ≤ 2 * ‖θ (k + 1) ω - θ k ω‖ / radialScale (θ k ω) :=
          logLyap_add_sub_le_two_div (θ k ω) _
      _ ≤ (2 * C_step * α k * radialScale (θ k ω)) / radialScale (θ k ω) :=
          div_le_div_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (hstep_v k) zero_le_two).trans_eq (by ring))
            (radialScale_pos _).le
      _ = (2 * C_step) * α k := mul_div_cancel_right₀ _ (radialScale_pos (θ k ω)).ne'
  have hdrift (k : ℕ) (hk : N₀ ≤ k) (hV : V_thr ≤ logLyap (θ k ω)) :
      logLyap (θ (k + 1) ω) - logLyap (θ k ω) ≤ -(ε₀ / 2) * α k + (E (k + 1) - E k) := by
    have hnorm_ge : max b₀ 1 ≤ ‖θ k ω‖ := by
      have hexp := Real.exp_le_exp.mpr hV
      rw [logLyap_apply, Real.exp_log (by positivity), Real.exp_log (by positivity)] at hexp
      nlinarith [norm_nonneg (θ k ω), show 0 ≤ max b₀ 1 by positivity]
    set v := θ (k + 1) ω - θ k ω
    have hquad_v : logLyap (θ (k + 1) ω) - logLyap (θ k ω) ≤
        2 * α k * gProc k ω + C_step ^ 2 * α k ^ 2 := by
      have hv_inner : ⟪θ k ω, v⟫_ℝ / (1 + ‖θ k ω‖ ^ 2) = α k * gProc k ω := by
        have hv_eq : v = α k • (tdError c γ ψ (θ k ω) (X k ω) (U k ω) (X (k + 1) ω) •
            elig (θ k ω) (X k ω) (U k ω)) := by
          dsimp only [v]; rw [hproc.recursion k ω]; exact add_sub_cancel_left (θ k ω) _
        rw [hv_eq]; simp only [gProc, real_inner_smul_right, tamedDriftScalar_apply]; ring
      have hv_sq : ‖v‖ ^ 2 / (1 + ‖θ k ω‖ ^ 2) ≤ C_step ^ 2 * α k ^ 2 := by
        rw [div_le_iff₀ (by positivity : 0 < 1 + ‖θ k ω‖ ^ 2), ← radialScale_sq (θ k ω)]
        exact (pow_le_pow_left₀ (norm_nonneg v) (hstep_v k) 2).trans_eq (by ring)
      rw [show θ (k + 1) ω = θ k ω + v by simp [v]]
      calc logLyap (θ k ω + v) - logLyap (θ k ω)
          ≤ (2 * ⟪θ k ω, v⟫_ℝ + ‖v‖ ^ 2) / (1 + ‖θ k ω‖ ^ 2) := logLyap_add_sub_le (θ k ω) v
        _ = 2 * (⟪θ k ω, v⟫_ℝ / (1 + ‖θ k ω‖ ^ 2)) + ‖v‖ ^ 2 / (1 + ‖θ k ω‖ ^ 2) := by ring
        _ ≤ 2 * α k * gProc k ω + C_step ^ 2 * α k ^ 2 := by rw [hv_inner]; linarith
    have hxi_tele : ξ k ω = μ[ξ k | ℱ (k - M)] ω +
        ∑ r ∈ Finset.range M, D_lag r (k - (r + 1)) ω := by
      have hterm : ∑ r ∈ Finset.range M, D_lag r (k - (r + 1)) ω =
          ∑ r ∈ Finset.range M, (μ[ξ k | ℱ (k - r)] ω - μ[ξ k | ℱ (k - (r + 1))] ω) :=
        Finset.sum_congr rfl fun r hr ↦ by
          have hrM : r < M := Finset.mem_range.mp hr
          simp only [D_lag, show (k - (r + 1)) + r + 1 = k by omega,
            show (k - (r + 1)) + 1 = k - r by omega]
      rw [hterm, htele_sum (fun r ↦ μ[ξ k | ℱ (k - r)] ω) M, Nat.sub_zero, hself k]; ring
    have hE_diff : E (k + 1) - E k = 2 * α k * D_one k ω +
        2 * α k * ∑ r ∈ Finset.range M, D_lag r (k - (r + 1)) ω := by
      have h2 : ∑ r ∈ Finset.range M,
          (weightedNoiseSum (fun m _ ↦ α (m + r + 1)) (D_lag r) (k + 1 - (r + 1)) ω -
            weightedNoiseSum (fun m _ ↦ α (m + r + 1)) (D_lag r) (k - (r + 1)) ω) =
          α k * ∑ r ∈ Finset.range M, D_lag r (k - (r + 1)) ω := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
        have hrM : r < M := Finset.mem_range.mp hr
        rw [show k + 1 - (r + 1) = (k - (r + 1)) + 1 by omega, weightedNoiseSum_succ,
          add_sub_cancel_left, smul_eq_mul, show (k - (r + 1)) + r + 1 = k by omega]
      simp only [E]; rw [add_sub_add_comm, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
        weightedNoiseSum_succ, add_sub_cancel_left, smul_eq_mul, h2]; ring
    have hg_split : gProc k ω = hbProc k ω + μ[ξ k | ℱ (k - M)] ω +
        (D_one k ω + ∑ r ∈ Finset.range M, D_lag r (k - (r + 1)) ω) := by
      rw [show gProc k ω = hbProc k ω + ξ k ω + D_one k ω by dsimp only [D_one, ξ]; ring,
        hxi_tele]; ring
    have hdrift_core :
        2 * (hbProc k ω + μ[ξ k | ℱ (k - M)] ω) + C_step ^ 2 * α k ≤ -(ε₀ / 2) := by
      linarith [h_lyap (θ k ω) hnorm_ge,
        (le_abs_self (μ[ξ k | ℱ (k - M)] ω)).trans (hmix k (le_trans (le_max_left _ _) hk)),
        (hN₀_raw k (le_trans (le_max_right _ _) hk)).le]
    calc logLyap (θ (k + 1) ω) - logLyap (θ k ω)
        ≤ 2 * α k * (hbProc k ω + μ[ξ k | ℱ (k - M)] ω +
            (D_one k ω + ∑ r ∈ Finset.range M, D_lag r (k - (r + 1)) ω)) +
            C_step ^ 2 * α k ^ 2 := by rw [← hg_split]; exact hquad_v
      _ = α k * (2 * (hbProc k ω + μ[ξ k | ℱ (k - M)] ω) + C_step ^ 2 * α k) +
            (E (k + 1) - E k) := by rw [hE_diff]; ring
      _ ≤ α k * -(ε₀ / 2) + (E (k + 1) - E k) :=
            add_le_add (mul_le_mul_of_nonneg_left hdrift_core (hα.nonneg k)) le_rfl
      _ = -(ε₀ / 2) * α k + (E (k + 1) - E k) := by ring
  have hev_V := eventually_le_of_lyap_drift hα.nonneg hα.not_summable hα.tendsto_zero
    hE_lim.cauchySeq (by positivity) hjump hdrift
  have hev_norm : ∀ᶠ n in atTop, ‖θ n ω‖ ≤ B := by
    filter_upwards [hev_V] with n hn
    have hadd : Real.log (1 + ‖θ n ω‖ ^ 2) ≤ Real.log ((1 + max b₀ 1 ^ 2) * Real.exp 1) := by
      rw [Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
      simpa [logLyap_apply, V_thr] using hn
    have hexp := Real.exp_le_exp.mpr hadd
    rw [Real.exp_log (by positivity), Real.exp_log (by positivity),
      ← Real.sq_sqrt (by positivity : 0 ≤ (1 + max b₀ 1 ^ 2) * Real.exp 1)] at hexp
    nlinarith [norm_nonneg (θ n ω), Real.sqrt_nonneg ((1 + max b₀ 1 ^ 2) * Real.exp 1)]
  exact ⟨hev_norm, Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop fun n ↦ norm_nonneg (θ n ω)) hev_norm⟩

end Helpers

private lemma tamedAvgDriftScalar_le_of_inner_le {S A : Type*} {d : ℕ}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    {P : S → A → S → ℝ} {c : S → A → ℝ} {γ : ℝ}
    {ψ : S × A → EuclideanSpace ℝ (Fin d)} {ν : A → ℝ} {ε κ : ℝ}
    {elig : EuclideanSpace ℝ (Fin d) → S → A → EuclideanSpace ℝ (Fin d)}
    {ε₀ b₀ : ℝ} (hε₀ : 0 ≤ ε₀) {θ' f : EuclideanSpace ℝ (Fin d)} (hθ' : max b₀ 1 ≤ ‖θ'‖)
    (hmean : tamedAvgDriftScalar P c γ ψ ν ε κ elig θ' = ⟪θ', f⟫_ℝ / (1 + ‖θ'‖ ^ 2))
    (hdrift : b₀ ≤ ‖θ'‖ → ⟪θ', f⟫_ℝ ≤ -ε₀ * ‖θ'‖ ^ 2) :
    tamedAvgDriftScalar P c γ ψ ν ε κ elig θ' ≤ -(ε₀ / 2) := by
  have h1 : 1 ≤ ‖θ'‖ ^ 2 := by have := le_trans (le_max_right b₀ 1) hθ'; nlinarith
  have hinner := hdrift (le_trans (le_max_left b₀ 1) hθ')
  rw [hmean, div_le_iff₀ (by positivity : 0 < 1 + ‖θ'‖ ^ 2)]; nlinarith

/-! ### 1. Almost-Sure Ultimate Boundedness for PBE Q-Learning (Proposition `t:Qtamed`) -/

section QtamedStochastic

/-- **Equation `\eqref{e:UBQ}` for Tamed PBE Q-Learning**: under the oblivious
aperiodic-unichain and positive-definite autocorrelation assumptions, for any
$\varepsilon \in (0, \varepsilon_\gamma)$, $\kappa \ge \kappa_{\varepsilon,\gamma}$, and any
Robbins–Monro step-size sequence, the PBE Q-learning iterates satisfy
$\limsup_{n\to\infty} \|\theta_n\| \le B_{\varepsilon,\kappa} < \infty$ almost surely, with no
bounded-variation step-size assumption or initial integrability requirement. -/
theorem prop_Qtamed_ubq {Ω S A : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∃ B > (0 : ℝ),
          ∀ {α : ℕ → ℝ}, IsRobbinsMonroStepSize α →
          ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
            {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → S} {U : ℕ → Ω → A},
            IsTamedQLearningProcess P c γ ψ ν ε κ (fun _ x u ↦ ψ (x, u)) α ℱ μ θ X U →
            ∀ᵐ ω ∂μ,
              (∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) ∧ Filter.limsup (fun n ↦ ‖θ n ω‖) atTop ≤ B := by
  classical
  have : Nonempty S := hApU.isUnichain.nonempty
  obtain ⟨ε_γ, hε_γ0, hε_γ1, hlyap⟩ := prop_Qtamed_quadLyap hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hlyap ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ_ge ↦ ?_⟩
  obtain ⟨ε₀, hε₀, b₀, hb₀, hdrift⟩ := hκ κ hκ_ge
  refine ⟨Real.sqrt ((1 + max b₀ 1 ^ 2) * Real.exp 1), by positivity,
    fun {α} hα {ℱ μ} _ {θ X U} hproc ↦ ?_⟩
  have hprops := pbe_inner_elig_props ψ
  have hMψ : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖ :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
  refine tamedQLearning_ae_eventually_norm_le hP c γ ψ hν hApU hε.1
    (by linarith [hε.2, hε_γ1]) κ (fun _ x u ↦ ψ (x, u)) hMψ (mul_nonneg zero_le_two hMψ)
    hε₀ hb₀
    (fun _ x u ↦ hprops.1 x u) hprops.2.1 hprops.2.2.1 hprops.2.2.2 (fun θ' hθ' ↦
      tamedAvgDriftScalar_le_of_inner_le hε₀.le hθ' (by
        rw [tamedPbeMeanFlow_def, pbeMeanFlow_def, inner_sum, tamedAvgDriftScalar_apply,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [real_inner_smul_right, tamedMeanDriftScalar_apply]; ring) (hdrift θ')) hα hproc

/-- **Combined Proposition `t:Qtamed`**: under the oblivious aperiodic-unichain and
positive-definite autocorrelation assumptions, for $\varepsilon \in (0, \varepsilon_\gamma)$ and
$\kappa \ge \kappa_{\varepsilon,\gamma}$:
1. the PBE mean flow satisfies the quadratic Lyapunov drift bound `\eqref{e:QuadLyapQ}`;
2. for every Robbins–Monro step size and filtered Markovian PBE Q-learning process, the iterates
   satisfy `\eqref{e:UBQ}` almost surely; and
3. there exists a solution $\theta^*$ to $\bar{f}(\theta^*) = 0$. -/
theorem prop_Qtamed {Ω S A : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        (∃ ε₀ > (0 : ℝ), ∃ b₀ > (0 : ℝ), ∀ θ : EuclideanSpace ℝ (Fin d),
          b₀ ≤ ‖θ‖ → ⟪θ, tamedPbeMeanFlow P c γ ψ ν ε κ θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2) ∧
        (∃ B > (0 : ℝ),
          ∀ {α : ℕ → ℝ}, IsRobbinsMonroStepSize α →
          ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
            {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → S} {U : ℕ → Ω → A},
            IsTamedQLearningProcess P c γ ψ ν ε κ (fun _ x u ↦ ψ (x, u)) α ℱ μ θ X U →
            ∀ᵐ ω ∂μ,
              (∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) ∧ Filter.limsup (fun n ↦ ‖θ n ω‖) atTop ≤ B) ∧
        (∃ θStar : EuclideanSpace ℝ (Fin d), tamedPbeMeanFlow P c γ ψ ν ε κ θStar = 0) := by
  obtain ⟨ε₁, hε₁0, hε₁1, hdet⟩ := prop_Qtamed_deterministic hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  obtain ⟨ε₂, hε₂0, hε₂1, hubq⟩ := prop_Qtamed_ubq (Ω := Ω) (mΩ := mΩ)
    hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨min ε₁ ε₂, lt_min hε₁0 hε₂0, lt_of_le_of_lt (min_le_left _ _) hε₁1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₁, hκ₁, hκ_det⟩ := hdet ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  obtain ⟨κ₂, hκ₂, hκ_ubq⟩ := hubq ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  refine ⟨max κ₁ κ₂, lt_of_lt_of_le hκ₁ (le_max_left _ _), fun κ hκ ↦ ?_⟩
  have h1 := hκ_det κ (le_trans (le_max_left _ _) hκ)
  exact ⟨h1.1, hκ_ubq κ (le_trans (le_max_right _ _) hκ), h1.2⟩

end QtamedStochastic

/-! ### 2. Almost-Sure Ultimate Boundedness for MSBE-SGD (Proposition `t:Q-SGDtamed`) -/

section QSGDtamedStochastic

/-- **Equation `\eqref{e:UBQ}` for Tamed MSBE-SGD**: under the oblivious aperiodic-unichain
and positive-definite autocorrelation assumptions, for any $\varepsilon \in (0, \varepsilon_\gamma)$
and $\kappa \ge \kappa_{\varepsilon,\gamma}$, there is a deterministic constant
$B_{\varepsilon,\kappa} > 0$ (independent of greedy tie-breaking rule `φRule`, step-size schedule
`α`, and initial iterate $\theta_0$) such that the MSBE-SGD iterates satisfy
$\limsup_{n\to\infty} \|\theta_n\| \le B_{\varepsilon,\kappa}$ almost surely. -/
theorem prop_QSGDtamed_ubq {Ω S A : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        ∃ B > (0 : ℝ),
          ∀ (φRule : EuclideanSpace ℝ (Fin d) → S → A),
            (∀ θ', IsGreedyPolicy ψ θ' (φRule θ')) →
            ∀ {α : ℕ → ℝ}, IsRobbinsMonroStepSize α →
            ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
              {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → S} {U : ℕ → Ω → A},
              IsTamedQLearningProcess P c γ ψ ν ε κ
                (fun θ' x u ↦ msbeElig P γ ψ (φRule θ') x u) α ℱ μ θ X U →
              ∀ᵐ ω ∂μ,
                (∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) ∧ Filter.limsup (fun n ↦ ‖θ n ω‖) atTop ≤ B := by
  classical
  have : Nonempty S := hApU.isUnichain.nonempty
  obtain ⟨ε_γ, hε_γ0, hε_γ1, hlyap⟩ := prop_QSGDtamed_quadLyap hP c hγ₀ hγ₁ ψ hν hApU hPosDef
    (greedyPolicyChoice ψ) (isGreedyPolicy_greedyPolicyChoice ψ)
  refine ⟨ε_γ, hε_γ0, hε_γ1, fun ε hε ↦ ?_⟩
  obtain ⟨κ₀, hκ₀, hκ⟩ := hlyap ε hε
  refine ⟨κ₀, hκ₀, fun κ hκ_ge ↦ ?_⟩
  obtain ⟨ε₀, hε₀, b₀, hb₀, hdrift⟩ := hκ κ hκ_ge
  refine ⟨Real.sqrt ((1 + max b₀ 1 ^ 2) * Real.exp 1), by positivity,
    fun φRule hφ {α} hα {ℱ μ} _ {θ X U} hproc ↦ ?_⟩
  have hprops := msbe_inner_elig_props hP γ ψ φRule hφ
  have hMψ : 0 ≤ Finset.univ.sup' Finset.univ_nonempty fun z : S × A ↦ ‖ψ z‖ :=
    le_trans (norm_nonneg _)
      (Finset.le_sup' (fun z : S × A ↦ ‖ψ z‖) (mem_univ (Classical.arbitrary (S × A))))
  refine tamedQLearning_ae_eventually_norm_le hP c γ ψ hν hApU hε.1
    (by linarith [hε.2, hε_γ1]) κ (fun θ' x u ↦ msbeElig P γ ψ (φRule θ') x u)
    (mul_nonneg (by positivity) hMψ) (mul_nonneg (mul_nonneg zero_le_two (by positivity)) hMψ)
    hε₀ hb₀
    hprops.1 hprops.2.1 hprops.2.2.1 hprops.2.2.2 (fun θ' hθ' ↦
      tamedAvgDriftScalar_le_of_inner_le hε₀.le hθ' (by
        rw [tamedMsbeMeanFlow_def, msbeMeanFlow_def, inner_sum, tamedAvgDriftScalar_apply,
          Finset.sum_div]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        rw [real_inner_smul_right, tamedMeanDriftScalar_apply,
          inner_msbeElig_of_isGreedyPolicy P γ ψ (hφ θ') z.1 z.2,
          inner_msbeElig_of_isGreedyPolicy P γ ψ (isGreedyPolicy_greedyPolicyChoice ψ θ') z.1 z.2]
        ring) (hdrift θ')) hα hproc

/-- **Combined Repaired Proposition `t:Q-SGDtamed`**: under the oblivious aperiodic-unichain and
positive-definite autocorrelation assumptions, for $\varepsilon \in (0, \varepsilon_\gamma)$ and
$\kappa \ge \kappa_{\varepsilon,\gamma}$:
1. the MSBE-SGD mean flow satisfies the uniform quadratic Lyapunov drift `\eqref{e:QuadLyapQ}` and
   the MSBE-SGD iterates satisfy `\eqref{e:UBQ}` almost surely for any greedy selector and any
   Robbins–Monro step-size sequence; and
2. `tamedMsbeLoss` attains a global minimum (with $\nabla \Gamma(\theta^*) = 0$ on
   $\mathcal{C}^\Theta$) and the Filippov set-valued MSBE mean flow admits an equilibrium
   $0 \in \mathrm{msbeFilippovSet}(\theta^*)$ (repaired Part (ii) per
   `README.md#formalization-notes`). -/
theorem prop_QSGDtamed {Ω S A : Type*} {d : ℕ} {mΩ : MeasurableSpace Ω}
    [Fintype S] [DecidableEq S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : S → A → S → ℝ} (hP : IsMDPTransitionKernel P)
    (c : S → A → ℝ) {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1)
    (ψ : S × A → EuclideanSpace ℝ (Fin d)) {ν : A → ℝ} (hν : IsProbDist ν)
    (hApU : IsAperiodicUnichain (mdpPolicyTransitionMatrix P (obliviousPolicyMatrix ν)))
    (hPosDef : (autocorrelationMatrix ψ
      (jointStationaryOfState hApU.isUnichain.stationary (obliviousPolicyMatrix ν))).PosDef) :
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
      ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        (∃ ε₀ > (0 : ℝ), ∃ b₀ > (0 : ℝ), ∀ (φRule : EuclideanSpace ℝ (Fin d) → S → A),
          (∀ θ', IsGreedyPolicy ψ θ' (φRule θ')) →
          ∀ θ : EuclideanSpace ℝ (Fin d), b₀ ≤ ‖θ‖ →
            ⟪θ, tamedMsbeMeanFlow P c γ ψ ν ε κ φRule θ⟫_ℝ ≤ -ε₀ * ‖θ‖ ^ 2) ∧
        (∃ B > (0 : ℝ),
          ∀ (φRule : EuclideanSpace ℝ (Fin d) → S → A),
            (∀ θ', IsGreedyPolicy ψ θ' (φRule θ')) →
            ∀ {α : ℕ → ℝ}, IsRobbinsMonroStepSize α →
            ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
              {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {X : ℕ → Ω → S} {U : ℕ → Ω → A},
              IsTamedQLearningProcess P c γ ψ ν ε κ
                (fun θ' x u ↦ msbeElig P γ ψ (φRule θ') x u) α ℱ μ θ X U →
              ∀ᵐ ω ∂μ,
                (∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) ∧ Filter.limsup (fun n ↦ ‖θ n ω‖) atTop ≤ B) ∧
        ((∃ θStar : EuclideanSpace ℝ (Fin d),
          (∀ θ : EuclideanSpace ℝ (Fin d),
            tamedMsbeLoss P c γ ψ ν ε κ θStar ≤ tamedMsbeLoss P c γ ψ ν ε κ θ) ∧
          (θStar ∈ policyContinuityRegion ψ →
            HasFDerivAt (tamedMsbeLoss P c γ ψ ν ε κ)
              (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) θStar)) ∧
        (∃ θStar : EuclideanSpace ℝ (Fin d), 0 ∈ msbeFilippovSet P c γ ψ ν ε κ θStar)) := by
  obtain ⟨ε₁, hε₁0, hε₁1, hlyap⟩ := prop_QSGDtamed_quadLyap hP c hγ₀ hγ₁ ψ hν hApU hPosDef
    (greedyPolicyChoice ψ) (isGreedyPolicy_greedyPolicyChoice ψ)
  obtain ⟨ε₂, hε₂0, hε₂1, hubq⟩ := prop_QSGDtamed_ubq (Ω := Ω) (mΩ := mΩ)
    hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  obtain ⟨ε₃, hε₃0, hε₃1, hmin⟩ := prop_QSGDtamed_exists_globalMin hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  obtain ⟨ε₄, hε₄0, hε₄1, hfil⟩ :=
    prop_QSGDtamed_exists_filippov_zero hP c hγ₀ hγ₁ ψ hν hApU hPosDef
  refine ⟨min ε₁ (min ε₂ (min ε₃ ε₄)), lt_min hε₁0 (lt_min hε₂0 (lt_min hε₃0 hε₄0)),
    lt_of_le_of_lt (min_le_left _ _) hε₁1, fun ε ⟨hε0, hε_lt⟩ ↦ ?_⟩
  simp only [lt_min_iff] at hε_lt
  obtain ⟨κ₁, hκ₁, hκ_lyap⟩ := hlyap ε ⟨hε0, hε_lt.1⟩
  obtain ⟨κ₂, hκ₂, hκ_ubq⟩ := hubq ε ⟨hε0, hε_lt.2.1⟩
  obtain ⟨κ₃, hκ₃, hκ_min⟩ := hmin ε ⟨hε0, hε_lt.2.2.1⟩
  obtain ⟨κ₄, hκ₄, hκ_fil⟩ := hfil ε ⟨hε0, hε_lt.2.2.2⟩
  refine ⟨max κ₁ (max κ₂ (max κ₃ κ₄)), lt_of_lt_of_le hκ₁ (le_max_left _ _), fun κ hκ ↦ ?_⟩
  simp only [max_le_iff] at hκ
  obtain ⟨ε₀, hε₀, b₀, hb₀, hdrift⟩ := hκ_lyap κ hκ.1
  refine ⟨⟨ε₀, hε₀, b₀, hb₀, fun φRule hφ θ hθ ↦ ?_⟩,
    hκ_ubq κ hκ.2.1, hκ_min κ hκ.2.2.1, hκ_fil κ hκ.2.2.2⟩
  have heq : ⟪θ, tamedMsbeMeanFlow P c γ ψ ν ε κ φRule θ⟫_ℝ =
      ⟪θ, tamedMsbeMeanFlow P c γ ψ ν ε κ (greedyPolicyChoice ψ) θ⟫_ℝ := by
    simp only [tamedMsbeMeanFlow_def, msbeMeanFlow_def, inner_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [real_inner_smul_right, real_inner_smul_right,
      inner_msbeElig_of_isGreedyPolicy P γ ψ (hφ θ) z.1 z.2,
      inner_msbeElig_of_isGreedyPolicy P γ ψ (isGreedyPolicy_greedyPolicyChoice ψ θ) z.1 z.2]
  rw [heq]; exact hdrift θ hθ

end QSGDtamedStochastic

end Papers.arxiv_2602_06146
