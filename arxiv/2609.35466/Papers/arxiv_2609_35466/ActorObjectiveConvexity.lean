module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis Zorba, Michal Valko, "An analysis of
   Mirror-Descent Soft Actor-Critic", arXiv:2609.35466 (v1), https://arxiv.org/abs/2609.35466.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_35466.ActorObjectiveHessian
public import Papers.arxiv_2609_35466.FourierCriticAndConvexity

/-!
# Strong Convexity, Smoothness, and Cocoercivity of the Actor Objective (Theorem 2)

Formalization of Theorem 2 for
*An analysis of Mirror-Descent Soft Actor-Critic* (`arXiv:2609.35466v1`):

* `contDiff_actorObjective_mirrorTarget_measure` and
  `contDiff_actorObjective_gibbsTarget_measure`: $C^2$ regularity of the actor objective along
  mirror-descent and Gibbs targets for all $n \in \mathbb{N}$.
* `strongConvexOn_actorObjective_mirrorTarget`, `hasLipschitzGrad_actorObjective_mirrorTarget`,
  `cocoerciveOn_actorObjective_mirrorTarget` (and Gibbs counterparts `_gibbsTarget`):
  **Theorem 2** for all $n \in \mathbb{N}$
  along the exact replay sequence `replayIter` / `gibbsReplayIter`.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2609.35466v1`):
  * Section 8 (`\label{thm:strong_convexity_L_smoothness_objective}`, Eq. (436)–(446)).
  * Appendix D (Eq. (1164)–(1278)).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_35466

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

/-! ### Target-potential Hessian bridges for `mirrorTarget` and `gibbsTarget` -/

private lemma integrable_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (hf j (Finset.mem_insert_self j s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      rw [integral_add (hf j (Finset.mem_insert_self j s))
        (integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
      rw [ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma geom_sum_weight_le_inv {tau lam : ℝ} (htau : 0 < tau) (hlam_pos : 0 < tau * lam)
    (hlam_lt : tau * lam < 1) (n : ℕ) :
    lam * ∑ k ∈ Finset.range (n + 1), (1 - tau * lam) ^ (n - k) ≤ tau⁻¹ := by
  have hlam : 0 < lam := (mul_pos_iff_of_pos_left htau).mp hlam_pos
  set r : ℝ := 1 - tau * lam
  have hr0 : 0 ≤ r := by linarith
  have hr1 : r < 1 := by linarith
  have hrev : ∑ k ∈ Finset.range (n + 1), r ^ (n - k) = ∑ j ∈ Finset.range (n + 1), r ^ j := by
    rw [← Finset.sum_range_reflect (fun j ↦ r ^ j) (n + 1)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp
  rw [hrev, geom_sum_eq hr1.ne]
  have h1r : 1 - r = tau * lam := by simp [r]
  have hrpow : 0 ≤ r ^ (n + 1) := pow_nonneg hr0 _
  rw [show (r ^ (n + 1) - 1) / (r - 1) = (1 - r ^ (n + 1)) / (1 - r) by
    field_simp [sub_ne_zero.mpr hr1.ne]; ring]
  rw [h1r]
  calc lam * ((1 - r ^ (n + 1)) / (tau * lam))
      = (1 - r ^ (n + 1)) / tau := by field_simp [htau.ne', hlam.ne']
    _ ≤ 1 / tau := by gcongr; linarith
    _ = tau⁻¹ := one_div tau

private def PotentialHessianProp {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ)
    (g : BoundedBorelMap (S × ActionSpace M) ℝ) : Prop :=
  (∀ s : S, ContDiff ℝ 2 fun u : EuclideanSpace ℝ (Fin M) ↦ g (s, vecTanh u)) ∧
    (∀ (s : S) (u y : EuclideanSpace ℝ (Fin M)),
      |fderiv ℝ (fderiv ℝ (fun u' ↦ g (s, vecTanh u'))) u y y| ≤
        (criticCurvatureSup QHat / mdp.tau) * ‖y‖ ^ 2) ∧
    (∀ (s : S) (u y : EuclideanSpace ℝ (Fin M)),
      (2 - criticCurvatureSup QHat / mdp.tau) *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun u' ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u'))) u y y ∧
      fderiv ℝ (fderiv ℝ (fun u' ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u'))) u y y ≤
        (2 + criticCurvatureSup QHat / mdp.tau) *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2)

private lemma potential_zero_hessian_bridge {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hbdd : HasBoundedCriticCurvature QHat) :
    PotentialHessianProp mdp QHat (0 : BoundedBorelMap (S × ActionSpace M) ℝ) := by
  refine ⟨fun _ ↦ by simpa using contDiff_const, fun s u y ↦ ?_, fun s u y ↦ ?_⟩
  · have : Nonempty S := ⟨s⟩
    have hnn : 0 ≤ (criticCurvatureSup QHat / mdp.tau) * ‖y‖ ^ 2 :=
      mul_nonneg (div_nonneg (criticCurvatureSup_nonneg hbdd) mdp.tau_pos.le) (sq_nonneg _)
    simpa using hnn
  · have htot : ContDiff ℝ 2 (fun u' : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) +
          (0 : BoundedBorelMap (S × ActionSpace M) ℝ) (s, vecTanh u')) :=
      (contDiff_two_sum_log_cosh M).add (by simpa using contDiff_const)
    have hzero : (fun u' : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) +
          (0 : BoundedBorelMap (S × ActionSpace M) ℝ) (s, vecTanh u')) =
        fun u' : EuclideanSpace ℝ (Fin M) ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) := by
      ext u'; simp
    have : Nonempty S := ⟨s⟩
    rw [← fderiv_apply_eq_fderiv_fderiv htot y y, hzero]
    exact potentialHessian_bounds_zero mdp hbdd u y

private lemma potential_mirror_hessian_bridge {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {lam : ℝ} (hlam_pos : 0 < mdp.tau * lam)
    (hlam_lt : mdp.tau * lam < 1) {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (n : ℕ) :
    PotentialHessianProp mdp QHat (match n with
      | 0 => 0
      | k + 1 => mirrorCumPot mdp lam QHat k) := by
  have hlam : 0 < lam := (mul_pos_iff_of_pos_left mdp.tau_pos).mp hlam_pos
  cases n with
  | zero => exact potential_zero_hessian_bridge mdp hbdd
  | succ k =>
      have hg_C2 : ∀ s : S,
          ContDiff ℝ 2 fun u' : EuclideanSpace ℝ (Fin M) ↦
            mirrorCumPot mdp lam QHat k (s, vecTanh u') := by
        intro s
        have heq : (fun u' : EuclideanSpace ℝ (Fin M) ↦
            mirrorCumPot mdp lam QHat k (s, vecTanh u')) =
            fun u' ↦ lam * ∑ j ∈ Finset.range (k + 1),
              (1 - mdp.tau * lam) ^ (k - j) * QHat j (s, vecTanh u') := by
          ext u'; exact mirrorCumPot_apply mdp lam QHat k (s, vecTanh u')
        rw [heq]
        exact contDiff_const.mul (ContDiff.sum fun j _ ↦
          contDiff_const.mul (contDiff_comp_vecTanh (hC2 j s)))
      refine ⟨hg_C2, fun s u y ↦ ?_, fun s u y ↦ ?_⟩
      · have hψ : ∀ j, ContDiff ℝ 2 fun u' : EuclideanSpace ℝ (Fin M) ↦ QHat j (s, vecTanh u') :=
          fun j ↦ contDiff_comp_vecTanh (hC2 j s)
        have heq : (fun u' : EuclideanSpace ℝ (Fin M) ↦
            mirrorCumPot mdp lam QHat k (s, vecTanh u')) =
            fun u' ↦ lam * ∑ j ∈ Finset.range (k + 1),
              (1 - mdp.tau * lam) ^ (k - j) * QHat j (s, vecTanh u') := by
          ext u'; exact mirrorCumPot_apply mdp lam QHat k (s, vecTanh u')
        have hfd1 : fderiv ℝ (fun u' ↦ mirrorCumPot mdp lam QHat k (s, vecTanh u')) =
            fun v ↦ lam • ∑ j ∈ Finset.range (k + 1), ((1 - mdp.tau * lam) ^ (k - j)) •
              fderiv ℝ (fun u' ↦ QHat j (s, vecTanh u')) v := by
          funext v
          rw [heq]
          have hsum := HasFDerivAt.fun_sum (u := Finset.range (k + 1)) fun j _ ↦
            ((hψ j).differentiable two_ne_zero v).hasFDerivAt.const_mul
              ((1 - mdp.tau * lam) ^ (k - j))
          exact (hsum.const_mul lam).fderiv
        have hfd2 : fderiv ℝ (fderiv ℝ (fun u' ↦ mirrorCumPot mdp lam QHat k (s, vecTanh u'))) u =
            lam • ∑ j ∈ Finset.range (k + 1), ((1 - mdp.tau * lam) ^ (k - j)) •
              fderiv ℝ (fderiv ℝ (fun u' ↦ QHat j (s, vecTanh u'))) u := by
          rw [hfd1]
          have hsum := HasFDerivAt.fun_sum (u := Finset.range (k + 1)) fun j _ ↦
            (((hψ j).fderiv_right (m := 1) le_rfl).differentiable one_ne_zero u).hasFDerivAt
              |>.const_smul ((1 - mdp.tau * lam) ^ (k - j))
          exact (hsum.const_smul lam).fderiv
        have heval : fderiv ℝ (fderiv ℝ (fun u' ↦
            mirrorCumPot mdp lam QHat k (s, vecTanh u'))) u y y =
            lam * ∑ j ∈ Finset.range (k + 1), (1 - mdp.tau * lam) ^ (k - j) *
              fderiv ℝ (fderiv ℝ (fun u' ↦ QHat j (s, vecTanh u'))) u y y := by
          rw [hfd2]
          simp only [smul_apply, sum_apply, smul_eq_mul]
        have hweight_nn : ∀ j, 0 ≤ (1 - mdp.tau * lam) ^ (k - j) :=
          fun j ↦ pow_nonneg (by linarith) _
        have : Nonempty S := ⟨s⟩
        have hR_nn : 0 ≤ criticCurvatureSup QHat := criticCurvatureSup_nonneg hbdd
        rw [heval, abs_mul, abs_of_pos hlam]
        calc lam * |∑ j ∈ Finset.range (k + 1), (1 - mdp.tau * lam) ^ (k - j) *
                fderiv ℝ (fderiv ℝ (fun u' ↦ QHat j (s, vecTanh u'))) u y y|
            ≤ lam * ∑ j ∈ Finset.range (k + 1), |(1 - mdp.tau * lam) ^ (k - j) *
                fderiv ℝ (fderiv ℝ (fun u' ↦ QHat j (s, vecTanh u'))) u y y| :=
              mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hlam.le
          _ ≤ lam * ∑ j ∈ Finset.range (k + 1),
                (1 - mdp.tau * lam) ^ (k - j) * (criticCurvatureSup QHat * ‖y‖ ^ 2) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hlam.le
              rw [abs_mul, abs_of_nonneg (hweight_nn j)]
              exact mul_le_mul_of_nonneg_left
                (abs_sndFDeriv_comp_vecTanh_le_of_bdd QHat hC2 hbdd j s u y) (hweight_nn j)
          _ = (lam * ∑ j ∈ Finset.range (k + 1), (1 - mdp.tau * lam) ^ (k - j)) *
                (criticCurvatureSup QHat * ‖y‖ ^ 2) := by
              rw [← Finset.sum_mul, mul_assoc]
          _ ≤ mdp.tau⁻¹ * (criticCurvatureSup QHat * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_right
                (geom_sum_weight_le_inv mdp.tau_pos hlam_pos hlam_lt k)
                (mul_nonneg hR_nn (sq_nonneg _))
          _ = (criticCurvatureSup QHat / mdp.tau) * ‖y‖ ^ 2 := by ring
      · have htot : ContDiff ℝ 2 (fun u' : EuclideanSpace ℝ (Fin M) ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) +
              mirrorCumPot mdp lam QHat k (s, vecTanh u')) :=
          (contDiff_two_sum_log_cosh M).add (hg_C2 s)
        rw [← fderiv_apply_eq_fderiv_fderiv htot y y]
        exact potentialHessian_bounds_mirror mdp hlam_pos hlam_lt hC2 hbdd k s u y

private lemma potential_gibbs_hessian_bridge {S : Type*} [MeasurableSpace S] {M : ℕ}
    (mdp : EntropyRegMDP S M) {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (n : ℕ) :
    PotentialHessianProp mdp QHat (match n with
      | 0 => 0
      | k + 1 => mdp.tau⁻¹ • QHat k) := by
  cases n with
  | zero => exact potential_zero_hessian_bridge mdp hbdd
  | succ k =>
      have hg_C2 : ∀ s : S,
          ContDiff ℝ 2 fun u' : EuclideanSpace ℝ (Fin M) ↦
            (mdp.tau⁻¹ • QHat k) (s, vecTanh u') := fun s ↦
        contDiff_const.mul (contDiff_comp_vecTanh (hC2 k s))
      refine ⟨hg_C2, fun s u y ↦ ?_, fun s u y ↦ ?_⟩
      · have hψ : ContDiff ℝ 2 fun u' : EuclideanSpace ℝ (Fin M) ↦ QHat k (s, vecTanh u') :=
          contDiff_comp_vecTanh (hC2 k s)
        have heq : (fun u' : EuclideanSpace ℝ (Fin M) ↦
            (mdp.tau⁻¹ • QHat k) (s, vecTanh u')) =
            fun u' ↦ mdp.tau⁻¹ * QHat k (s, vecTanh u') := rfl
        have hfd1 : fderiv ℝ (fun u' ↦ (mdp.tau⁻¹ • QHat k) (s, vecTanh u')) =
            fun v ↦ mdp.tau⁻¹ • fderiv ℝ (fun u' ↦ QHat k (s, vecTanh u')) v := by
          funext v; rw [heq]
          exact ((hψ.differentiable two_ne_zero v).hasFDerivAt.const_mul mdp.tau⁻¹).fderiv
        have hfd2 : fderiv ℝ (fderiv ℝ (fun u' ↦ (mdp.tau⁻¹ • QHat k) (s, vecTanh u'))) u =
            mdp.tau⁻¹ • fderiv ℝ (fderiv ℝ (fun u' ↦ QHat k (s, vecTanh u'))) u := by
          rw [hfd1]
          exact ((((hψ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero
            u).hasFDerivAt.const_smul mdp.tau⁻¹)).fderiv
        have heval : fderiv ℝ (fderiv ℝ (fun u' ↦
            (mdp.tau⁻¹ • QHat k) (s, vecTanh u'))) u y y =
            mdp.tau⁻¹ * fderiv ℝ (fderiv ℝ (fun u' ↦ QHat k (s, vecTanh u'))) u y y := by
          rw [hfd2]; simp [smul_eq_mul]
        rw [heval, abs_mul, abs_of_pos (inv_pos.mpr mdp.tau_pos)]
        calc mdp.tau⁻¹ * |fderiv ℝ (fderiv ℝ (fun u' ↦ QHat k (s, vecTanh u'))) u y y|
            ≤ mdp.tau⁻¹ * (criticCurvatureSup QHat * ‖y‖ ^ 2) :=
              mul_le_mul_of_nonneg_left
                (abs_sndFDeriv_comp_vecTanh_le_of_bdd QHat hC2 hbdd k s u y)
                (inv_nonneg.mpr mdp.tau_pos.le)
          _ = (criticCurvatureSup QHat / mdp.tau) * ‖y‖ ^ 2 := by ring
      · have htot : ContDiff ℝ 2 (fun u' : EuclideanSpace ℝ (Fin M) ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) +
              (mdp.tau⁻¹ • QHat k) (s, vecTanh u')) :=
          (contDiff_two_sum_log_cosh M).add (hg_C2 s)
        rw [← fderiv_apply_eq_fderiv_fderiv htot y y]
        exact potentialHessian_bounds_gibbs mdp hC2 hbdd k s u y

private lemma pointwise_pot_hessian_norm_le {S : Type*} [MeasurableSpace S] {M d : ℕ}
    (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ)
    (hbdd : HasBoundedCriticCurvature QHat) (htau_curv : 0 ≤ 2 - criticCurvatureSup QHat / mdp.tau)
    (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (hpot_sand : ∀ (s : S) (u y : EuclideanSpace ℝ (Fin M)),
      (2 - criticCurvatureSup QHat / mdp.tau) *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun u' ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u'))) u y y ∧
      fderiv ℝ (fderiv ℝ (fun u' ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u'))) u y y ≤
        (2 + criticCurvatureSup QHat / mdp.tau) *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2)
    (v : EuclideanSpace ℝ (Fin d)) (s : S) (u : EuclideanSpace ℝ (Fin M)) :
    ‖fderiv ℝ (fderiv ℝ (fun u' ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
      u (actorMean x v s) (actorMean x v s)‖ ≤ actorSmoothConst mdp QHat * ‖v‖ ^ 2 := by
  have hS : Nonempty S := ⟨s⟩
  have hL_nn : 0 ≤ actorSmoothConst mdp QHat := (actorSmoothConst_pos mdp hbdd).le
  have hb := hpot_sand s u (actorMean x v s)
  have hS_nn : 0 ≤ ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) *
      ((actorMean x v s).ofLp i) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦
      mul_nonneg (by rw [Real.one_sub_tanh_sq]; positivity) (sq_nonneg _)
  have hΦ_nn : 0 ≤ fderiv ℝ (fderiv ℝ (fun u' ↦
      2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
      u (actorMean x v s) (actorMean x v s) :=
    (mul_nonneg htau_curv hS_nn).trans hb.1
  have hS_le : ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) *
      ((actorMean x v s).ofLp i) ^ 2 ≤ ‖v‖ ^ 2 := by
    calc ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * ((actorMean x v s).ofLp i) ^ 2
        ≤ ∑ i : Fin M, ((actorMean x v s).ofLp i) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_of_le_one_left (sq_nonneg _) (by linarith [sq_nonneg (Real.tanh (u.ofLp i))])
      _ = ‖actorMean x v s‖ ^ 2 := (EuclideanSpace.real_norm_sq_eq _).symm
      _ ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_actorMean_le hx v s) 2
  rw [Real.norm_of_nonneg hΦ_nn]
  exact hb.2.trans (by
    rw [actorSmoothConst_def]
    exact mul_le_mul_of_nonneg_left hS_le (by rw [← actorSmoothConst_def]; exact hL_nn))

private lemma actorObjective_hessian_sandwich {S : Type*} [MeasurableSpace S] {M d : ℕ}
    [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ENNReal.ofReal (1 - mdp.discount) • ρ ≤ μ)
    (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ)
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (g : BoundedBorelMap (S × ActionSpace M) ℝ)
    (hgC2 : ∀ s : S, ContDiff ℝ 2 fun u : EuclideanSpace ℝ (Fin M) ↦ g (s, vecTanh u))
    (hg_quad : ∀ (s : S) (u y : EuclideanSpace ℝ (Fin M)),
      |fderiv ℝ (fderiv ℝ (fun u' ↦ g (s, vecTanh u'))) u y y| ≤
        (criticCurvatureSup QHat / mdp.tau) * ‖y‖ ^ 2)
    (hpot_sand : ∀ (s : S) (u y : EuclideanSpace ℝ (Fin M)),
      (2 - criticCurvatureSup QHat / mdp.tau) *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2 ≤
        fderiv ℝ (fderiv ℝ (fun u' ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u'))) u y y ∧
      fderiv ℝ (fderiv ℝ (fun u' ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u'))) u y y ≤
        (2 + criticCurvatureSup QHat / mdp.tau) *
          ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * (y.ofLp i) ^ 2) :
    ContDiff ℝ 2 (fun w ↦
        actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w (gibbsKernel g)) ∧
      (∀ w ∈ paramBall d R, ∀ v : EuclideanSpace ℝ (Fin d),
        actorStrongConvexConst mdp x ρ σ R QHat * ‖v‖ ^ 2 ≤
          fderiv ℝ (fderiv ℝ (fun w' ↦
            actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g))) w v v) ∧
      (∀ (w v : EuclideanSpace ℝ (Fin d)),
        0 ≤ fderiv ℝ (fderiv ℝ (fun w' ↦
            actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g))) w v v ∧
          fderiv ℝ (fderiv ℝ (fun w' ↦
            actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w' (gibbsKernel g))) w v v ≤
            actorSmoothConst mdp QHat * ‖v‖ ^ 2) := by
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have hS : Nonempty S := nonempty_of_isProbabilityMeasure ρ
  have hBg : 0 ≤ criticCurvatureSup QHat / mdp.tau :=
    div_nonneg (criticCurvatureSup_nonneg hbdd) mdp.tau_pos.le
  obtain ⟨hC2_obj, hsnd, hmeas_int⟩ :=
    contDiff_actorObjective_gibbsKernel_and_sndFDeriv hx hσ μ g hgC2 hBg hg_quad
  have htau_curv : 0 < 2 - criticCurvatureSup QHat / mdp.tau := by
    have hlt : criticCurvatureSup QHat / mdp.tau < 2 := (div_lt_iff₀ mdp.tau_pos).mpr (by linarith)
    linarith
  have hL_nn : 0 ≤ actorSmoothConst mdp QHat := (actorSmoothConst_pos mdp hbdd).le
  have hcoord_int : ∀ (w : EuclideanSpace ℝ (Fin d)) (s : S) (i : Fin M),
      Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦ 1 - Real.tanh (u.ofLp i) ^ 2)
        (actorGaussianKernel x hx_meas σ w s) := fun w s i ↦ by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun u ↦ ?_)
    · exact (continuous_const.sub ((Real.continuous_tanh.comp
        (PiLp.continuous_apply 2 (fun _ : Fin M ↦ ℝ) i)).pow 2)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by rw [Real.one_sub_tanh_sq]; positivity)]
      linarith [sq_nonneg (Real.tanh (u.ofLp i))]
  have hΦ_int : ∀ (w v : EuclideanSpace ℝ (Fin d)) (s : S),
      Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fderiv ℝ (fun u' ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
          u (actorMean x v s) (actorMean x v s)) (actorGaussianKernel x hx_meas σ w s) := by
    intro w v s
    have hφ2 : ContDiff ℝ 2 (fun u' : EuclideanSpace ℝ (Fin M) ↦
        2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')) :=
      (contDiff_two_sum_log_cosh M).add (hgC2 s)
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin M) ↦
        fderiv ℝ (fderiv ℝ (fun u' ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
          u (actorMean x v s) (actorMean x v s) :=
      (ContinuousLinearMap.apply ℝ ℝ (actorMean x v s)).continuous.comp
        ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin M) →L[ℝ] ℝ)
          (actorMean x v s)).continuous.comp
            ((hφ2.fderiv_right (m := 1) le_rfl).continuous_fderiv one_ne_zero))
    exact Integrable.of_bound hcont.aestronglyMeasurable (actorSmoothConst mdp QHat * ‖v‖ ^ 2)
      (Eventually.of_forall (pointwise_pot_hessian_norm_le mdp hx QHat hbdd htau_curv.le g
        hpot_sand v s))
  have hm_sq_meas : ∀ v : EuclideanSpace ℝ (Fin d),
      Measurable fun s : S ↦ ‖actorMean x v s‖ ^ 2 := fun v ↦
    ((continuous_pow 2).comp continuous_norm).measurable.comp (measurable_actorMean hx_meas v)
  have hm_sq_int : ∀ (v : EuclideanSpace ℝ (Fin d)) (ν : Measure S),
      IsFiniteMeasure ν → Integrable (fun s : S ↦ ‖actorMean x v s‖ ^ 2) ν := fun v ν _ ↦
    Integrable.of_bound (hm_sq_meas v).aestronglyMeasurable (‖v‖ ^ 2)
      (Eventually.of_forall fun s ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_actorMean_le hx v s) 2)
  refine ⟨hC2_obj, fun w hw v ↦ ?_, fun w v ↦ ?_⟩
  · rw [hsnd w v]
    have hw_norm : ‖w‖ ≤ R := mem_closedBall_zero_iff.mp hw
    have hstate_lo : ∀ s : S,
        (2 - criticCurvatureSup QHat / mdp.tau) * gaussianSquashConst σ R *
            ‖actorMean x v s‖ ^ 2 ≤
          ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
              2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
            u (actorMean x v s) (actorMean x v s) ∂(actorGaussianKernel x hx_meas σ w s) := by
      intro s
      have hlin_int : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
          (2 - criticCurvatureSup QHat / mdp.tau) *
            ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * ((actorMean x v s).ofLp i) ^ 2)
          (actorGaussianKernel x hx_meas σ w s) :=
        (integrable_finset_sum_fun Finset.univ fun i _ ↦
          (hcoord_int w s i).mul_const _).const_mul _
      have hm_le : ‖actorMean x w s‖ ≤ R := (norm_actorMean_le hx w s).trans hw_norm
      calc (2 - criticCurvatureSup QHat / mdp.tau) * gaussianSquashConst σ R *
              ‖actorMean x v s‖ ^ 2
          = (2 - criticCurvatureSup QHat / mdp.tau) *
              ∑ i : Fin M, gaussianSquashConst σ R * ((actorMean x v s).ofLp i) ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq, ← Finset.mul_sum]; ring
        _ ≤ (2 - criticCurvatureSup QHat / mdp.tau) *
              ∑ i : Fin M, (∫ u, (1 - Real.tanh (u.ofLp i) ^ 2)
                ∂(actorGaussianKernel x hx_meas σ w s)) * ((actorMean x v s).ofLp i) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) htau_curv.le
            rw [actorGaussianKernel_apply]
            exact mul_le_mul_of_nonneg_right
              (gaussianSquashConst_le_integral_one_sub_tanh_sq hm_le hσ i) (sq_nonneg _)
        _ = ∫ u, (2 - criticCurvatureSup QHat / mdp.tau) *
              ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * ((actorMean x v s).ofLp i) ^ 2
              ∂(actorGaussianKernel x hx_meas σ w s) := by
            rw [integral_const_mul,
              integral_finset_sum_fun Finset.univ fun i _ ↦ (hcoord_int w s i).mul_const _]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [integral_mul_const]
        _ ≤ ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
              2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
              u (actorMean x v s) (actorMean x v s)
              ∂(actorGaussianKernel x hx_meas σ w s) :=
            integral_mono hlin_int (hΦ_int w v s) fun u ↦ (hpot_sand s u (actorMean x v s)).1
    have hobj_int : Integrable (fun s ↦
        ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
          u (actorMean x v s) (actorMean x v s) ∂(actorGaussianKernel x hx_meas σ w s)) μ := by
      refine Integrable.of_bound (hmeas_int w v) (actorSmoothConst mdp QHat * ‖v‖ ^ 2)
        (Eventually.of_forall fun s ↦ ?_)
      have hstate_nn : 0 ≤ ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
          2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
          u (actorMean x v s) (actorMean x v s) ∂(actorGaussianKernel x hx_meas σ w s) :=
        (mul_nonneg (mul_nonneg htau_curv.le (gaussianSquashConst_pos σ R).le)
          (sq_nonneg _)).trans (hstate_lo s)
      have hle := norm_integral_le_of_norm_le_const (μ := actorGaussianKernel x hx_meas σ w s)
        (C := actorSmoothConst mdp QHat * ‖v‖ ^ 2)
        (Eventually.of_forall (pointwise_pot_hessian_norm_le mdp hx QHat hbdd htau_curv.le g
          hpot_sand v s))
      simpa [Real.norm_of_nonneg hstate_nn, probReal_univ, mul_one] using hle
    have hconst_nn : 0 ≤ (2 - criticCurvatureSup QHat / mdp.tau) * gaussianSquashConst σ R :=
      mul_nonneg htau_curv.le (gaussianSquashConst_pos σ R).le
    have hγ0 : 0 ≤ 1 - mdp.discount := sub_nonneg.mpr mdp.discount_lt_one.le
    calc actorStrongConvexConst mdp x ρ σ R QHat * ‖v‖ ^ 2
        = (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau) *
            gaussianSquashConst σ R * (featureMinEigenvalue x ρ * ‖v‖ ^ 2) := by
          rw [actorStrongConvexConst_def]; ring
      _ ≤ (1 - mdp.discount) * (2 - criticCurvatureSup QHat / mdp.tau) *
            gaussianSquashConst σ R * ⟪v, Matrix.toEuclideanLin (featureCovMatrix x ρ) v⟫ := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (mul_nonneg hγ0 htau_curv.le) (gaussianSquashConst_pos σ R).le)
          rw [featureMinEigenvalue_def]
          exact symmMinEigenvalue_mul_norm_sq_le_inner _ _ v
      _ = ((2 - criticCurvatureSup QHat / mdp.tau) * gaussianSquashConst σ R) *
            ((1 - mdp.discount) * ∫ s, ‖actorMean x v s‖ ^ 2 ∂ρ) := by
          rw [inner_featureCovMatrix_eq_integral hx ρ v]; ring
      _ = ((2 - criticCurvatureSup QHat / mdp.tau) * gaussianSquashConst σ R) *
            ∫ s, ‖actorMean x v s‖ ^ 2 ∂(ENNReal.ofReal (1 - mdp.discount) • ρ) := by
          rw [integral_smul_measure, ENNReal.toReal_ofReal hγ0, smul_eq_mul]
      _ ≤ ((2 - criticCurvatureSup QHat / mdp.tau) * gaussianSquashConst σ R) *
            ∫ s, ‖actorMean x v s‖ ^ 2 ∂μ :=
          mul_le_mul_of_nonneg_left
            (integral_mono_measure hμ (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (hm_sq_int v μ inferInstance)) hconst_nn
      _ = ∫ s, (2 - criticCurvatureSup QHat / mdp.tau) * gaussianSquashConst σ R *
            ‖actorMean x v s‖ ^ 2 ∂μ := by rw [← integral_const_mul]
      _ ≤ ∫ s, ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
            u (actorMean x v s) (actorMean x v s) ∂(actorGaussianKernel x hx_meas σ w s) ∂μ :=
          integral_mono ((hm_sq_int v μ inferInstance).const_mul _) hobj_int hstate_lo
  · rw [hsnd w v]
    have hstate_bounds : ∀ s : S,
        0 ≤ ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
          u (actorMean x v s) (actorMean x v s) ∂(actorGaussianKernel x hx_meas σ w s) ∧
        ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
          u (actorMean x v s) (actorMean x v s) ∂(actorGaussianKernel x hx_meas σ w s) ≤
          actorSmoothConst mdp QHat * ‖v‖ ^ 2 := by
      intro s
      refine ⟨integral_nonneg fun u ↦ ?_, ?_⟩
      · have hS_nn : 0 ≤ ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) *
            ((actorMean x v s).ofLp i) ^ 2 :=
          Finset.sum_nonneg fun i _ ↦
            mul_nonneg (by rw [Real.one_sub_tanh_sq]; positivity) (sq_nonneg _)
        exact (mul_nonneg htau_curv.le hS_nn).trans (hpot_sand s u (actorMean x v s)).1
      · have hlin_int : Integrable (fun u : EuclideanSpace ℝ (Fin M) ↦
            (2 + criticCurvatureSup QHat / mdp.tau) *
              ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * ((actorMean x v s).ofLp i) ^ 2)
            (actorGaussianKernel x hx_meas σ w s) :=
          (integrable_finset_sum_fun Finset.univ fun i _ ↦
            (hcoord_int w s i).mul_const _).const_mul _
        calc ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
                2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
                u (actorMean x v s) (actorMean x v s) ∂(actorGaussianKernel x hx_meas σ w s)
            ≤ ∫ u, (2 + criticCurvatureSup QHat / mdp.tau) *
                ∑ i : Fin M, (1 - Real.tanh (u.ofLp i) ^ 2) * ((actorMean x v s).ofLp i) ^ 2
                ∂(actorGaussianKernel x hx_meas σ w s) :=
              integral_mono (hΦ_int w v s) hlin_int fun u ↦ (hpot_sand s u (actorMean x v s)).2
          _ = actorSmoothConst mdp QHat *
                ∑ i : Fin M, (∫ u, (1 - Real.tanh (u.ofLp i) ^ 2)
                  ∂(actorGaussianKernel x hx_meas σ w s)) * ((actorMean x v s).ofLp i) ^ 2 := by
              rw [actorSmoothConst_def, integral_const_mul,
                integral_finset_sum_fun Finset.univ fun i _ ↦ (hcoord_int w s i).mul_const _]
              congr 1
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [integral_mul_const]
          _ ≤ actorSmoothConst mdp QHat *
                ∑ i : Fin M, (1 : ℝ) * ((actorMean x v s).ofLp i) ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hL_nn
              rw [actorGaussianKernel_apply]
              exact mul_le_mul_of_nonneg_right (integral_one_sub_tanh_sq_le_one _ σ i) (sq_nonneg _)
          _ = actorSmoothConst mdp QHat * ‖actorMean x v s‖ ^ 2 := by
              simp [EuclideanSpace.real_norm_sq_eq]
          _ ≤ actorSmoothConst mdp QHat * ‖v‖ ^ 2 :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (norm_nonneg _) (norm_actorMean_le hx v s) 2) hL_nn
    have hobj_int : Integrable (fun s ↦
        ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
            2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
          u (actorMean x v s) (actorMean x v s) ∂(actorGaussianKernel x hx_meas σ w s)) μ := by
      refine Integrable.of_bound (hmeas_int w v) (actorSmoothConst mdp QHat * ‖v‖ ^ 2)
        (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (hstate_bounds s).1]
      exact (hstate_bounds s).2
    refine ⟨integral_nonneg fun s ↦ (hstate_bounds s).1, ?_⟩
    calc ∫ s, ∫ u, fderiv ℝ (fderiv ℝ (fun u' ↦
              2 * ∑ i : Fin M, Real.log (Real.cosh (u'.ofLp i)) + g (s, vecTanh u')))
            u (actorMean x v s) (actorMean x v s) ∂(actorGaussianKernel x hx_meas σ w s) ∂μ
        ≤ ∫ _ : S, actorSmoothConst mdp QHat * ‖v‖ ^ 2 ∂μ :=
          integral_mono hobj_int (integrable_const _) fun s ↦ (hstate_bounds s).2
      _ = actorSmoothConst mdp QHat * ‖v‖ ^ 2 := by simp

/-! ### Theorem 2: $C^2$, Strong Convexity, $L$-Smoothness, and Cocoercivity -/

theorem contDiff_actorObjective_mirrorTarget_measure {S : Type*} [MeasurableSpace S]
    {M d : ℕ} (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    (μ : Measure S) [IsFiniteMeasure μ]
    {lam : ℝ} (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (n : ℕ) :
    ContDiff ℝ 2 (fun w ↦
      actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
        (mirrorTarget mdp lam QHat n)) := by
  rw [mirrorTarget_eq_gibbsKernel]
  obtain ⟨hgC2, hg_quad, _⟩ := potential_mirror_hessian_bridge mdp hlam_pos hlam_lt hC2 hbdd n
  have hBg : 0 ≤ criticCurvatureSup QHat / mdp.tau := by
    by_cases hS : Nonempty S
    · exact div_nonneg (criticCurvatureSup_nonneg hbdd) mdp.tau_pos.le
    · have : IsEmpty S := not_nonempty_iff.mp hS
      rw [criticCurvatureSup_def]; simp
  exact (contDiff_actorObjective_gibbsKernel_and_sndFDeriv hx hσ μ _ hgC2 hBg hg_quad).1

theorem contDiff_actorObjective_gibbsTarget_measure {S : Type*} [MeasurableSpace S]
    {M d : ℕ} (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i)
    (μ : Measure S) [IsFiniteMeasure μ]
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (n : ℕ) :
    ContDiff ℝ 2 (fun w ↦
      actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w (gibbsTarget mdp QHat n)) := by
  rw [gibbsTarget_eq_gibbsKernel]
  obtain ⟨hgC2, hg_quad, _⟩ := potential_gibbs_hessian_bridge mdp hC2 hbdd n
  have hBg : 0 ≤ criticCurvatureSup QHat / mdp.tau := by
    by_cases hS : Nonempty S
    · exact div_nonneg (criticCurvatureSup_nonneg hbdd) mdp.tau_pos.le
    · have : IsEmpty S := not_nonempty_iff.mp hS
      rw [criticCurvatureSup_def]; simp
  exact (contDiff_actorObjective_gibbsKernel_and_sndFDeriv hx hσ μ _ hgC2 hBg hg_quad).1

theorem strongConvexOn_actorObjective_mirrorTarget_measure {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ENNReal.ofReal (1 - mdp.discount) • ρ ≤ μ)
    {lam : ℝ} (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    StrongConvexOn (paramBall d R) (actorStrongConvexConst mdp x ρ σ R QHat)
      (fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
        (mirrorTarget mdp lam QHat n)) := by
  rw [mirrorTarget_eq_gibbsKernel]
  obtain ⟨hgC2, hg_quad, hpot_sand⟩ :=
    potential_mirror_hessian_bridge mdp hlam_pos hlam_lt hC2 hbdd n
  obtain ⟨hC2_obj, hlo, _⟩ :=
    actorObjective_hessian_sandwich mdp hx hσ R ρ μ hμ QHat hbdd hcurv _ hgC2 hg_quad hpot_sand
  exact strongConvexOn_of_hessian_lower_bound (convex_closedBall 0 R) hC2_obj hlo

theorem hasLipschitzGrad_actorObjective_mirrorTarget_measure {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ENNReal.ofReal (1 - mdp.discount) • ρ ≤ μ)
    {lam : ℝ} (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    TauCeti.HasLipschitzGrad (actorSmoothConst mdp QHat)
      (fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
        (mirrorTarget mdp lam QHat n))
      (gradient fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
        (mirrorTarget mdp lam QHat n)) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure ρ
  rw [mirrorTarget_eq_gibbsKernel]
  obtain ⟨hgC2, hg_quad, hpot_sand⟩ :=
    potential_mirror_hessian_bridge mdp hlam_pos hlam_lt hC2 hbdd n
  obtain ⟨hC2_obj, _, hup⟩ :=
    actorObjective_hessian_sandwich mdp hx hσ R ρ μ hμ QHat hbdd hcurv _ hgC2 hg_quad hpot_sand
  exact hasLipschitzGrad_of_hessian_bounds (actorSmoothConst_pos mdp hbdd).le hC2_obj
    (fun w v ↦ (hup w v).1) (fun w v ↦ (hup w v).2)

theorem cocoerciveOn_actorObjective_mirrorTarget_measure {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ENNReal.ofReal (1 - mdp.discount) • ρ ≤ μ)
    (hpos : HasPosFeatureEigenvalue x ρ)
    {lam : ℝ} (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ paramBall d R)
    (hw₂ : w₂ ∈ paramBall d R) :
    let κ := actorStrongConvexConst mdp x ρ σ R QHat
    let L := actorSmoothConst mdp QHat
    let f := fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
      (mirrorTarget mdp lam QHat n)
    (κ * L / (κ + L)) * ‖w₁ - w₂‖ ^ 2 +
        (1 / (κ + L)) * ‖gradient f w₁ - gradient f w₂‖ ^ 2 ≤
      ⟪gradient f w₁ - gradient f w₂, w₁ - w₂⟫ := by
  dsimp only
  rw [show (fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
      (mirrorTarget mdp lam QHat n)) = fun w ↦
    actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w (gibbsKernel _) from by
      ext w; rw [mirrorTarget_eq_gibbsKernel]]
  obtain ⟨hgC2, hg_quad, hpot_sand⟩ :=
    potential_mirror_hessian_bridge mdp hlam_pos hlam_lt hC2 hbdd n
  obtain ⟨hC2_obj, hlo, hup⟩ :=
    actorObjective_hessian_sandwich mdp hx hσ R ρ μ hμ QHat hbdd hcurv _ hgC2 hg_quad hpot_sand
  exact cocoercive_on_convex_of_hessian_bounds (convex_closedBall 0 R)
    (actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos)
    (actorStrongConvexConst_le_actorSmoothConst mdp hx ρ σ R hbdd hcurv)
    hC2_obj hlo (fun w _ v ↦ (hup w v).2) hw₁ hw₂

theorem strongConvexOn_actorObjective_gibbsTarget_measure {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ENNReal.ofReal (1 - mdp.discount) • ρ ≤ μ)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    StrongConvexOn (paramBall d R) (actorStrongConvexConst mdp x ρ σ R QHat)
      (fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
        (gibbsTarget mdp QHat n)) := by
  rw [gibbsTarget_eq_gibbsKernel]
  obtain ⟨hgC2, hg_quad, hpot_sand⟩ := potential_gibbs_hessian_bridge mdp hC2 hbdd n
  obtain ⟨hC2_obj, hlo, _⟩ :=
    actorObjective_hessian_sandwich mdp hx hσ R ρ μ hμ QHat hbdd hcurv _ hgC2 hg_quad hpot_sand
  exact strongConvexOn_of_hessian_lower_bound (convex_closedBall 0 R) hC2_obj hlo

theorem hasLipschitzGrad_actorObjective_gibbsTarget_measure {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ENNReal.ofReal (1 - mdp.discount) • ρ ≤ μ)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    TauCeti.HasLipschitzGrad (actorSmoothConst mdp QHat)
      (fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
        (gibbsTarget mdp QHat n))
      (gradient fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
        (gibbsTarget mdp QHat n)) := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure ρ
  rw [gibbsTarget_eq_gibbsKernel]
  obtain ⟨hgC2, hg_quad, hpot_sand⟩ := potential_gibbs_hessian_bridge mdp hC2 hbdd n
  obtain ⟨hC2_obj, _, hup⟩ :=
    actorObjective_hessian_sandwich mdp hx hσ R ρ μ hμ QHat hbdd hcurv _ hgC2 hg_quad hpot_sand
  exact hasLipschitzGrad_of_hessian_bounds (actorSmoothConst_pos mdp hbdd).le hC2_obj
    (fun w v ↦ (hup w v).1) (fun w v ↦ (hup w v).2)

theorem cocoerciveOn_actorObjective_gibbsTarget_measure {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (μ : Measure S) [IsProbabilityMeasure μ]
    (hμ : ENNReal.ofReal (1 - mdp.discount) • ρ ≤ μ)
    (hpos : HasPosFeatureEigenvalue x ρ)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ paramBall d R)
    (hw₂ : w₂ ∈ paramBall d R) :
    let κ := actorStrongConvexConst mdp x ρ σ R QHat
    let L := actorSmoothConst mdp QHat
    let f := fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
      (gibbsTarget mdp QHat n)
    (κ * L / (κ + L)) * ‖w₁ - w₂‖ ^ 2 +
        (1 / (κ + L)) * ‖gradient f w₁ - gradient f w₂‖ ^ 2 ≤
      ⟪gradient f w₁ - gradient f w₂, w₁ - w₂⟫ := by
  dsimp only
  rw [show (fun w ↦ actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w
      (gibbsTarget mdp QHat n)) = fun w ↦
    actorObjective x (isBoundedFeatureMap_iff.mp hx).1 σ μ w (gibbsKernel _) from by
      ext w; rw [gibbsTarget_eq_gibbsKernel]]
  obtain ⟨hgC2, hg_quad, hpot_sand⟩ := potential_gibbs_hessian_bridge mdp hC2 hbdd n
  obtain ⟨hC2_obj, hlo, hup⟩ :=
    actorObjective_hessian_sandwich mdp hx hσ R ρ μ hμ QHat hbdd hcurv _ hgC2 hg_quad hpot_sand
  exact cocoercive_on_convex_of_hessian_bounds (convex_closedBall 0 R)
    (actorStrongConvexConst_pos mdp ρ σ R QHat hcurv hpos)
    (actorStrongConvexConst_le_actorSmoothConst mdp hx ρ σ R hbdd hcurv)
    hC2_obj hlo (fun w _ v ↦ (hup w v).2) hw₁ hw₂

/-! #### Exact Algorithm 1 Theorem 2 statements (`replayIter` and `gibbsReplayIter`) -/

private lemma replayIter_ge_one_sub_discount {S : Type*} [MeasurableSpace S]
    {M d : ℕ} (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx_meas : Measurable x) (σ : Fin M → ℝ) (R : ℝ) {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam)
    (hχ₁ : χ * lam ≤ 1) (h : ℝ) (ρ : Measure S)
    (w₀ : EuclideanSpace ℝ (Fin d)) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    ENNReal.ofReal (1 - mdp.discount) • ρ ≤
      replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n := by
  rw [replayIter_def, projectedSACState_snd_eq_emaReplaySeq]
  exact emaReplaySeq_ge_one_sub_discount_smul mdp ρ hχ₀ hχ₁ _ n

private lemma gibbsReplayIter_ge_one_sub_discount {S : Type*} [MeasurableSpace S]
    {M d : ℕ} (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx_meas : Measurable x) (σ : Fin M → ℝ) (R : ℝ) {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam)
    (hχ₁ : χ * lam ≤ 1) (h : ℝ) (ρ : Measure S)
    (w₀ : EuclideanSpace ℝ (Fin d)) (QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ) (n : ℕ) :
    ENNReal.ofReal (1 - mdp.discount) • ρ ≤
      gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n := by
  rw [gibbsReplayIter_def, projectedSACState_snd_eq_emaReplaySeq]
  exact emaReplaySeq_ge_one_sub_discount_smul mdp ρ hχ₀ hχ₁ _ n

/-- **Theorem 2, mirror-descent strong
convexity**: for every $n \in \mathbb{N}$, $w \mapsto J_n(w, \pi^n)$ is $\kappa$-strongly convex
on $\mathfrak{B}(\mathrm{R})$. -/
theorem strongConvexOn_actorObjective_mirrorTarget {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let ρn := replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    StrongConvexOn (paramBall d R) (actorStrongConvexConst mdp x ρ σ R QHat)
      (fun w ↦ actorObjective x hx_meas σ ρn w (mirrorTarget mdp lam QHat n)) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have : IsProbabilityMeasure (replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) :=
    isProbabilityMeasure_replayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  exact strongConvexOn_actorObjective_mirrorTarget_measure mdp hx hσ R ρ _
    (replayIter_ge_one_sub_discount mdp hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n)
    hlam_pos hlam_lt hC2 hbdd hcurv n

/-- **Theorem 2, mirror-descent
$L$-smoothness**: for every $n \in \mathbb{N}$, $w \mapsto J_n(w, \pi^n)$ is $L$-smooth on
$\mathbb{R}^d$ (hence on $\mathfrak{B}(\mathrm{R})$). -/
theorem hasLipschitzGrad_actorObjective_mirrorTarget {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let ρn := replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    TauCeti.HasLipschitzGrad (actorSmoothConst mdp QHat)
      (fun w ↦ actorObjective x hx_meas σ ρn w (mirrorTarget mdp lam QHat n))
      (gradient fun w ↦ actorObjective x hx_meas σ ρn w (mirrorTarget mdp lam QHat n)) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have : IsProbabilityMeasure (replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) :=
    isProbabilityMeasure_replayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  exact hasLipschitzGrad_actorObjective_mirrorTarget_measure mdp hx hσ R ρ _
    (replayIter_ge_one_sub_discount mdp hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n)
    hlam_pos hlam_lt hC2 hbdd hcurv n

/-- **Theorem 2, mirror-descent
cocoercivity**. -/
theorem cocoerciveOn_actorObjective_mirrorTarget {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (hpos : HasPosFeatureEigenvalue x ρ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    (hlam_pos : 0 < mdp.tau * lam) (hlam_lt : mdp.tau * lam < 1)
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ paramBall d R)
    (hw₂ : w₂ ∈ paramBall d R) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let ρn := replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    let κ := actorStrongConvexConst mdp x ρ σ R QHat
    let L := actorSmoothConst mdp QHat
    let f := fun w ↦ actorObjective x hx_meas σ ρn w (mirrorTarget mdp lam QHat n)
    (κ * L / (κ + L)) * ‖w₁ - w₂‖ ^ 2 +
        (1 / (κ + L)) * ‖gradient f w₁ - gradient f w₂‖ ^ 2 ≤
      ⟪gradient f w₁ - gradient f w₂, w₁ - w₂⟫ := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have : IsProbabilityMeasure (replayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) :=
    isProbabilityMeasure_replayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  exact cocoerciveOn_actorObjective_mirrorTarget_measure mdp hx hσ R ρ _
    (replayIter_ge_one_sub_discount mdp hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n)
    hpos hlam_pos hlam_lt hC2 hbdd hcurv n hw₁ hw₂

/-- **Theorem 2, Gibbs strong
convexity**: for every $n \in \mathbb{N}$, $w \mapsto J_n(w, \pi_{\mathrm{G}}^n)$ is
$\kappa$-strongly convex on $\mathfrak{B}(\mathrm{R})$. -/
theorem strongConvexOn_actorObjective_gibbsTarget {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let ρn := gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    StrongConvexOn (paramBall d R) (actorStrongConvexConst mdp x ρ σ R QHat)
      (fun w ↦ actorObjective x hx_meas σ ρn w (gibbsTarget mdp QHat n)) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have : IsProbabilityMeasure (gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) :=
    isProbabilityMeasure_gibbsReplayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  exact strongConvexOn_actorObjective_gibbsTarget_measure mdp hx hσ R ρ _
    (gibbsReplayIter_ge_one_sub_discount mdp hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n)
    hC2 hbdd hcurv n

/-- **Theorem 2, Gibbs $L$-smoothness**.
-/
theorem hasLipschitzGrad_actorObjective_gibbsTarget {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (w₀ : EuclideanSpace ℝ (Fin d))
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let ρn := gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    TauCeti.HasLipschitzGrad (actorSmoothConst mdp QHat)
      (fun w ↦ actorObjective x hx_meas σ ρn w (gibbsTarget mdp QHat n))
      (gradient fun w ↦ actorObjective x hx_meas σ ρn w (gibbsTarget mdp QHat n)) := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have : IsProbabilityMeasure (gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) :=
    isProbabilityMeasure_gibbsReplayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  exact hasLipschitzGrad_actorObjective_gibbsTarget_measure mdp hx hσ R ρ _
    (gibbsReplayIter_ge_one_sub_discount mdp hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n)
    hC2 hbdd hcurv n

/-- **Theorem 2, Gibbs cocoercivity**.
-/
theorem cocoerciveOn_actorObjective_gibbsTarget {S : Type*} [MeasurableSpace S]
    {M d : ℕ} [NeZero d] (mdp : EntropyRegMDP S M) {x : S → Matrix (Fin d) (Fin M) ℝ}
    (hx : IsBoundedFeatureMap x) {σ : Fin M → ℝ} (hσ : ∀ i, 0 < σ i) (R : ℝ)
    {χ lam : ℝ} (hχ₀ : 0 ≤ χ * lam) (hχ₁ : χ * lam ≤ 1) (h : ℝ)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (hpos : HasPosFeatureEigenvalue x ρ)
    (w₀ : EuclideanSpace ℝ (Fin d))
    {QHat : ℕ → BoundedBorelMap (S × ActionSpace M) ℝ}
    (hC2 : ∀ k s, IsC2OnAction (fun a ↦ QHat k (s, a)))
    (hbdd : HasBoundedCriticCurvature QHat) (hcurv : criticCurvatureSup QHat / 2 < mdp.tau)
    (n : ℕ) {w₁ w₂ : EuclideanSpace ℝ (Fin d)} (hw₁ : w₁ ∈ paramBall d R)
    (hw₂ : w₂ ∈ paramBall d R) :
    let hx_meas := (isBoundedFeatureMap_iff.mp hx).1
    let ρn := gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n
    let κ := actorStrongConvexConst mdp x ρ σ R QHat
    let L := actorSmoothConst mdp QHat
    let f := fun w ↦ actorObjective x hx_meas σ ρn w (gibbsTarget mdp QHat n)
    (κ * L / (κ + L)) * ‖w₁ - w₂‖ ^ 2 +
        (1 / (κ + L)) * ‖gradient f w₁ - gradient f w₂‖ ^ 2 ≤
      ⟪gradient f w₁ - gradient f w₂, w₁ - w₂⟫ := by
  dsimp only
  have hx_meas := (isBoundedFeatureMap_iff.mp hx).1
  have : IsProbabilityMeasure (gibbsReplayIter mdp x hx_meas σ R χ lam h ρ w₀ QHat n) :=
    isProbabilityMeasure_gibbsReplayIter mdp x hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n
  exact cocoerciveOn_actorObjective_gibbsTarget_measure mdp hx hσ R ρ _
    (gibbsReplayIter_ge_one_sub_discount mdp hx_meas σ R hχ₀ hχ₁ h ρ w₀ QHat n)
    hpos hC2 hbdd hcurv n hw₁ hw₂

end Papers.arxiv_2609_35466
