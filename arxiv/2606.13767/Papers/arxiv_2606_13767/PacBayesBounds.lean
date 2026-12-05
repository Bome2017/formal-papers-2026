module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elijah Cadenhead, Cristian McGee, Xin Li,
   El Houcine Bergou, Aritra Dutta, "Beyond LoRA: Is Sparsity-Induced Adaptation Better?",
   arXiv:2606.13767 (v1), https://arxiv.org/abs/2606.13767. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13767.Defs
public import Papers.arxiv_2606_13767.GeneralizationBounds
public import Mathlib.MeasureTheory.Constructions.Pi
import Papers.arxiv_2606_13767.PacBayesPosterior
import PaperLib.Probability.PacBayes.Basic
import PaperLib.Probability.EmpiricalProcess.Generalization
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Matrix.Frobenius

/-!
# PAC-Bayes and PAC-Extension Generalization Bounds for Fine-Tuned Networks

Formalization of the PAC-Bayes fine-tuning generalization bound (`\label{theorem:PAC-Bayes}`) and
its nonlinear perturbation extension (`\label{theorem:PAC-Extension}`) from `arXiv:2606.13767v1`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with literal
counterexamples isolating the omitted bounded-loss lower threshold `1 ≤ C₂` and `1`-Lipschitz
zero-preserving activation hypotheses, and a joint non-vacuity witness.

## Main declarations

* `Papers.«arxiv-2606.13767».pac_bayes_generalization_bound`: repaired uniform PAC-Bayes
  generalization bound over weight perturbations `‖ΔW i‖ ≤ Q i` via centered Gaussian priors and
  shifted-truncated posteriors.
* `Papers.«arxiv-2606.13767».pac_extension_bound`: repaired `theorem:PAC-Extension` combining
  Hoeffding concentration at `W₀` with `abs_generalizationError_sub_le` for general Lipschitz
  constants `L_L` and `L_σ`.
* `Papers.«arxiv-2606.13767».pacBayes_literal_counterexample`: refutation of the literal
  `theorem:PAC-Bayes` statement when `4 * L * V * C₂ < 1` (`C₂ = 1 / 8`).
* `Papers.«arxiv-2606.13767».pacBayes_unbounded_lipschitz_counterexample`: refutation of the
  literal `theorem:PAC-Bayes` statement when the `1`-Lipschitz activation assumption is omitted.
* `Papers.«arxiv-2606.13767».pac_bayes_nonvacuous`: concrete `L = 2` nonlinear ReLU network
  witnessing joint non-vacuity of `pac_bayes_generalization_bound` and `pac_extension_bound`.

## Source correspondence

* `Sections/3-Theoretical_Insights.tex` (`\S 3.2`, bounding `\mathcal{G}(\mathbf{W}_0)`).
* `Sections/6-Appendix.tex` (`\label{theorem:PAC-Bayes}`, `\label{theorem:PAC-Extension}`),
  adapting Li & Zhang (2021, Thm. 4.1).

## Formalization notes

Literal `theorem:PAC-Bayes` omits the `1 ≤ C₂` (or `4 L V C₂ ≥ 1`) and `1`-Lipschitz
zero-preserving activation hypotheses; both omissions are witnessed below alongside the repaired
theorems.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators Matrix ENNReal NNReal Matrix.Norms.Frobenius

namespace Papers.arxiv_2606_13767

/-! ### 1. Measurability, Network Perturbation, and Algebraic Helpers -/

section Helpers

private theorem measurable_ffnEvalUpTo {L : ℕ} {d : Fin (L + 1) → ℕ} {L_σ : Fin L → ℝ}
    {σ : LayerActivations L d} (hσ : AreActivationsLipschitz L_σ σ) :
    ∀ (k : ℕ) (hk : k ≤ L),
      Measurable (fun q : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦
        ffnEvalUpTo L d q.1 σ k hk q.2)
  | 0, _ => by
      simp only [ffnEvalUpTo_zero]
      exact measurable_snd
  | k + 1, hk => by
      have ih := measurable_ffnEvalUpTo hσ k (Nat.le_of_lt hk)
      have hlin : Measurable (fun q : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦
          (q.1 ⟨k, hk⟩).toEuclideanLin (ffnEvalUpTo L d q.1 σ k (Nat.le_of_lt hk) q.2)) := by
        have hcomp :
            (fun q : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦
              (q.1 ⟨k, hk⟩).toEuclideanLin (ffnEvalUpTo L d q.1 σ k (Nat.le_of_lt hk) q.2)) =
            (WithLp.toLp 2 : (Fin (d (⟨k, hk⟩ : Fin L).succ) → ℝ) →
              EuclideanSpace ℝ (Fin (d (⟨k, hk⟩ : Fin L).succ))) ∘
              (fun q r ↦ ∑ c : Fin (d (⟨k, hk⟩ : Fin L).castSucc),
                q.1 ⟨k, hk⟩ r c * (ffnEvalUpTo L d q.1 σ k (Nat.le_of_lt hk) q.2).ofLp c) := by
          funext q; ext r; rfl
        rw [hcomp]
        refine ((PiLp.continuous_toLp 2
          (fun _ : Fin (d (⟨k, hk⟩ : Fin L).succ) ↦ ℝ)).measurable).comp
            (measurable_pi_iff.mpr fun r ↦ ?_)
        refine Finset.measurable_sum _ fun c _ ↦ Measurable.mul ?_ ?_
        · exact (measurable_pi_apply c).comp ((measurable_pi_apply r).comp
            ((measurable_pi_apply (⟨k, hk⟩ : Fin L)).comp measurable_fst))
        · exact ((EuclideanSpace.proj c).continuous.measurable).comp ih
      simp only [ffnEvalUpTo_succ]
      exact (hσ.continuous ⟨k, hk⟩).measurable.comp hlin

private theorem measurable_ffnEval {L : ℕ} {d : Fin (L + 1) → ℕ} {L_σ : Fin L → ℝ}
    {σ : LayerActivations L d} (hσ : AreActivationsLipschitz L_σ σ) :
    Measurable (fun q : LayerWeights L d × EuclideanSpace ℝ (Fin (d 0)) ↦
      ffnEval L d q.1 σ q.2) := by
  simpa only [ffnEval_def] using measurable_ffnEvalUpTo hσ L le_rfl

private theorem ffnEvalUpTo_zero_weights {L : ℕ} {d : Fin (L + 1) → ℕ}
    {σ : LayerActivations L d} (hσ0 : ∀ i, σ i 0 = 0)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    ∀ (k : ℕ) (hk : k ≤ L), 0 < k → ffnEvalUpTo L d 0 σ k hk x = 0
  | 0, _, hkpos => by omega
  | k + 1, hk, _ => by
      rw [ffnEvalUpTo_succ]
      have hlin : ((0 : LayerWeights L d) ⟨k, hk⟩).toEuclideanLin
          (ffnEvalUpTo L d 0 σ k (Nat.le_of_lt hk) x) = 0 := by
        ext r
        change ∑ c : Fin _, (0 : Matrix _ _ ℝ) r c * _ = 0
        simp
      rw [hlin, hσ0 ⟨k, hk⟩]

private theorem ffnEval_zero_weights {L : ℕ} (hL : 0 < L) {d : Fin (L + 1) → ℕ}
    {σ : LayerActivations L d} (hσ0 : ∀ i, σ i 0 = 0)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    ffnEval L d 0 σ x = 0 := by
  rw [ffnEval_def]
  exact ffnEvalUpTo_zero_weights hσ0 x L le_rfl hL

private theorem norm_ffnEvalUpTo_le_aux {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : LayerWeights L d) {σ : LayerActivations L d}
    (hσ : AreActivationsLipschitz (fun _ ↦ 1) σ) (hσ0 : ∀ i, σ i 0 = 0)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    ∀ (k : ℕ) (hk : k ≤ L),
      ‖ffnEvalUpTo L d W σ k hk x‖ ≤
        ‖x‖ * ∏ r ∈ Finset.range k,
          (if hr : r < L then Matrix.spectralNorm (W ⟨r, hr⟩) else 0)
  | 0, _ => by
      simp only [ffnEvalUpTo_zero, Finset.range_zero, Finset.prod_empty, mul_one]
      exact le_rfl
  | k + 1, hk => by
      have hif : (if hr : k < L then Matrix.spectralNorm (W ⟨k, hr⟩) else 0) =
          Matrix.spectralNorm (W ⟨k, hk⟩) := by
        split_ifs with hlt
        · rfl
        · exact False.elim (hlt hk)
      rw [ffnEvalUpTo_succ, Finset.prod_range_succ, hif]
      have ih := norm_ffnEvalUpTo_le_aux W hσ hσ0 x k (Nat.le_of_lt hk)
      have hact := ((areActivationsLipschitz_iff _ _).mp hσ ⟨k, hk⟩).2
        ((W ⟨k, hk⟩).toEuclideanLin (ffnEvalUpTo L d W σ k (Nat.le_of_lt hk) x)) 0
      rw [hσ0 ⟨k, hk⟩, sub_zero, sub_zero, one_mul] at hact
      have hlin := Matrix.norm_toEuclideanLin_le_spectralNorm (W ⟨k, hk⟩)
        (ffnEvalUpTo L d W σ k (Nat.le_of_lt hk) x)
      calc ‖σ ⟨k, hk⟩ ((W ⟨k, hk⟩).toEuclideanLin _)‖
          ≤ ‖(W ⟨k, hk⟩).toEuclideanLin _‖ := hact
        _ ≤ Matrix.spectralNorm (W ⟨k, hk⟩) * ‖ffnEvalUpTo L d W σ k (Nat.le_of_lt hk) x‖ := hlin
        _ ≤ Matrix.spectralNorm (W ⟨k, hk⟩) *
              (‖x‖ * ∏ r ∈ Finset.range k,
                (if hr : r < L then Matrix.spectralNorm (W ⟨r, hr⟩) else 0)) :=
            mul_le_mul_of_nonneg_left ih (Matrix.spectralNorm_nonneg _)
        _ = ‖x‖ * ((∏ r ∈ Finset.range k,
              (if hr : r < L then Matrix.spectralNorm (W ⟨r, hr⟩) else 0)) *
              Matrix.spectralNorm (W ⟨k, hk⟩)) := by ring

private theorem norm_ffnEval_le_spectralProd {L : ℕ} {d : Fin (L + 1) → ℕ}
    (W : LayerWeights L d) {σ : LayerActivations L d}
    (hσ : AreActivationsLipschitz (fun _ ↦ 1) σ) (hσ0 : ∀ i, σ i 0 = 0)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    ‖ffnEval L d W σ x‖ ≤ ‖x‖ * ∏ i : Fin L, Matrix.spectralNorm (W i) := by
  rw [ffnEval_def]
  refine (norm_ffnEvalUpTo_le_aux W hσ hσ0 x L le_rfl).trans_eq ?_
  congr 1
  rw [← Fin.prod_univ_eq_prod_range
    (fun r ↦ if hr : r < L then Matrix.spectralNorm (W ⟨r, hr⟩) else 0)]
  exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]

private theorem norm_ffnEvalUpTo_sub_le_aux {L : ℕ} {d : Fin (L + 1) → ℕ}
    (U W : LayerWeights L d) {σ : LayerActivations L d}
    (hσ : AreActivationsLipschitz (fun _ ↦ 1) σ) (hσ0 : ∀ i, σ i 0 = 0)
    {M : Fin L → ℝ} (hM : ∀ i, 0 ≤ M i ∧ Matrix.spectralNorm (W i) ≤ M i)
    {t : ℝ} (ht : 0 ≤ t) (ht_bd : ∀ i, Matrix.spectralNorm (U i - W i) ≤ t)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    ∀ (k : ℕ) (hk : k ≤ L),
      ‖ffnEvalUpTo L d U σ k hk x - ffnEvalUpTo L d W σ k hk x‖ ≤
        ‖x‖ *
          (∏ r ∈ Finset.range k, (if hr : r < L then M ⟨r, hr⟩ + t else 0) -
           ∏ r ∈ Finset.range k, (if hr : r < L then M ⟨r, hr⟩ else 0))
  | 0, hk => by
      have hzx : ffnEvalUpTo L d U σ 0 hk x = ffnEvalUpTo L d W σ 0 hk x :=
        (ffnEvalUpTo_zero _ _ _ _ hk x).trans (ffnEvalUpTo_zero _ _ _ _ hk x).symm
      rw [hzx, sub_self, norm_zero]
      simp only [Finset.range_zero, Finset.prod_empty, sub_self, mul_zero, le_rfl]
  | k + 1, hk => by
      let idx : Fin L := ⟨k, hk⟩
      let yU := ffnEvalUpTo L d U σ k (Nat.le_of_lt hk) x
      let yW := ffnEvalUpTo L d W σ k (Nat.le_of_lt hk) x
      let P' := ∏ r ∈ Finset.range k, (if hr : r < L then M ⟨r, hr⟩ + t else 0)
      let P := ∏ r ∈ Finset.range k, (if hr : r < L then M ⟨r, hr⟩ else 0)
      have ih := norm_ffnEvalUpTo_sub_le_aux U W hσ hσ0 hM ht ht_bd x k (Nat.le_of_lt hk)
      have hyW_aux := norm_ffnEvalUpTo_le_aux W hσ hσ0 x k (Nat.le_of_lt hk)
      have hP_mono : ∏ r ∈ Finset.range k,
          (if hr : r < L then Matrix.spectralNorm (W ⟨r, hr⟩) else 0) ≤ P := by
        refine Finset.prod_le_prod₀
          (fun r _ ↦ by
            split_ifs
            · exact Matrix.spectralNorm_nonneg _
            · exact le_rfl)
          (fun r _ ↦ by
            split_ifs with hr
            · exact (hM ⟨r, hr⟩).2
            · exact le_rfl)
      have hyW : ‖yW‖ ≤ ‖x‖ * P :=
        hyW_aux.trans (mul_le_mul_of_nonneg_left hP_mono (norm_nonneg x))
      have hU_spec : Matrix.spectralNorm (U idx) ≤ M idx + t := by
        have htri := Matrix.spectralNorm_add_le (W idx) (U idx - W idx)
        rw [add_sub_cancel] at htri
        exact htri.trans (add_le_add (hM idx).2 (ht_bd idx))
      have hact := ((areActivationsLipschitz_iff _ _).mp hσ idx).2
        ((U idx).toEuclideanLin yU) ((W idx).toEuclideanLin yW)
      rw [one_mul] at hact
      have hsplit : (U idx).toEuclideanLin yU - (W idx).toEuclideanLin yW =
          (U idx).toEuclideanLin (yU - yW) + (U idx - W idx).toEuclideanLin yW := by
        ext r
        change (∑ c, U idx r c * yU.ofLp c) - (∑ c, W idx r c * yW.ofLp c) =
          (∑ c, U idx r c * (yU.ofLp c - yW.ofLp c)) + ∑ c, (U idx r c - W idx r c) * yW.ofLp c
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        ring
      have h1 : ‖(U idx).toEuclideanLin (yU - yW)‖ ≤ (M idx + t) * ‖yU - yW‖ :=
        (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
          (mul_le_mul_of_nonneg_right hU_spec (norm_nonneg _))
      have h2 : ‖(U idx - W idx).toEuclideanLin yW‖ ≤ t * ‖yW‖ :=
        (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
          (mul_le_mul_of_nonneg_right (ht_bd idx) (norm_nonneg _))
      have h1' : (M idx + t) * ‖yU - yW‖ ≤ (M idx + t) * (‖x‖ * (P' - P)) :=
        mul_le_mul_of_nonneg_left ih (add_nonneg (hM idx).1 ht)
      have h2' : t * ‖yW‖ ≤ t * (‖x‖ * P) := mul_le_mul_of_nonneg_left hyW ht
      have hif1 : (if hr : k < L then M ⟨k, hr⟩ + t else 0) = M ⟨k, hk⟩ + t := by
        split_ifs with hlt
        · rfl
        · exact False.elim (hlt hk)
      have hif2 : (if hr : k < L then M ⟨k, hr⟩ else 0) = M ⟨k, hk⟩ := by
        split_ifs with hlt
        · rfl
        · exact False.elim (hlt hk)
      rw [ffnEvalUpTo_succ, ffnEvalUpTo_succ, Finset.prod_range_succ, Finset.prod_range_succ,
        hif1, hif2]
      calc ‖σ idx ((U idx).toEuclideanLin yU) - σ idx ((W idx).toEuclideanLin yW)‖
          ≤ ‖(U idx).toEuclideanLin yU - (W idx).toEuclideanLin yW‖ := hact
        _ = ‖(U idx).toEuclideanLin (yU - yW) + (U idx - W idx).toEuclideanLin yW‖ := by
            rw [hsplit]
        _ ≤ ‖(U idx).toEuclideanLin (yU - yW)‖ + ‖(U idx - W idx).toEuclideanLin yW‖ :=
            norm_add_le _ _
        _ ≤ (M idx + t) * ‖yU - yW‖ + t * ‖yW‖ := add_le_add h1 h2
        _ ≤ (M idx + t) * (‖x‖ * (P' - P)) + t * (‖x‖ * P) := add_le_add h1' h2'
        _ = ‖x‖ * (P' * (M idx + t) - P * M idx) := by ring

private theorem norm_ffnEval_sub_le_prod {L : ℕ} {d : Fin (L + 1) → ℕ}
    (U W : LayerWeights L d) {σ : LayerActivations L d}
    (hσ : AreActivationsLipschitz (fun _ ↦ 1) σ) (hσ0 : ∀ i, σ i 0 = 0)
    {M : Fin L → ℝ} (hM : ∀ i, 0 ≤ M i ∧ Matrix.spectralNorm (W i) ≤ M i)
    {t : ℝ} (ht : 0 ≤ t) (ht_bd : ∀ i, Matrix.spectralNorm (U i - W i) ≤ t)
    (x : EuclideanSpace ℝ (Fin (d 0))) :
    ‖ffnEval L d U σ x - ffnEval L d W σ x‖ ≤
      ‖x‖ * (∏ i : Fin L, (M i + t) - ∏ i : Fin L, M i) := by
  rw [ffnEval_def, ffnEval_def]
  refine (norm_ffnEvalUpTo_sub_le_aux U W hσ hσ0 hM ht ht_bd x L le_rfl).trans_eq ?_
  congr 2
  · rw [← Fin.prod_univ_eq_prod_range (fun r ↦ if hr : r < L then M ⟨r, hr⟩ + t else 0)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]
  · rw [← Fin.prod_univ_eq_prod_range (fun r ↦ if hr : r < L then M ⟨r, hr⟩ else 0)]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [i.isLt]

private theorem prod_one_add_sub_one_le {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) :
    ∏ i : ι, (1 + a i) - 1 ≤ (∑ i : ι, a i) * Real.exp (∑ i : ι, a i) := by
  have hprod : ∏ i : ι, (1 + a i) ≤ Real.exp (∑ i : ι, a i) := by
    rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun i _ ↦ by linarith [ha i]) fun i _ ↦ ?_
    simpa only [add_comm] using Real.add_one_le_exp (a i)
  have hexp : Real.exp (∑ i : ι, a i) - 1 ≤ (∑ i : ι, a i) * Real.exp (∑ i : ι, a i) := by
    have h1 := Real.add_one_le_exp (-(∑ i : ι, a i))
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (∑ i : ι, a i)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
    linarith
  linarith

private theorem exp_eight_fifteenths_le : Real.exp (8 / 15 : ℝ) ≤ 15 / 8 := by
  have h1 : (1 - (4 / 15 : ℝ)) ≤ Real.exp (-(4 / 15 : ℝ)) := by
    simpa only [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(4 / 15 : ℝ))
  have h2 : Real.exp (4 / 15 : ℝ) ≤ (15 / 11 : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (4 / 15 : ℝ)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith
  have hsq : Real.exp (8 / 15 : ℝ) = (Real.exp (4 / 15 : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    norm_num
  rw [hsq]
  have h2sq : (Real.exp (4 / 15 : ℝ)) ^ 2 ≤ (15 / 11 : ℝ) ^ 2 := by
    nlinarith [Real.exp_pos (4 / 15 : ℝ)]
  linarith

private theorem abs_generalizationError_sub_le_of_pointwise
    {d_in d_out n : ℕ} (hn : 0 < n)
    {𝒳 : Set (EuclideanSpace ℝ (Fin d_in))}
    {ℓ : EuclideanSpace ℝ (Fin d_out) → EuclideanSpace ℝ (Fin d_out) → ℝ}
    {f₁ f₂ : EuclideanSpace ℝ (Fin d_in) → EuclideanSpace ℝ (Fin d_out)}
    {ν : Measure (EuclideanSpace ℝ (Fin d_in) × EuclideanSpace ℝ (Fin d_out))}
    [IsProbabilityMeasure ν]
    {N : Fin n → EuclideanSpace ℝ (Fin d_in) × EuclideanSpace ℝ (Fin d_out)}
    {η : ℝ} (hpt : ∀ x ∈ 𝒳, ∀ y, |ℓ (f₁ x) y - ℓ (f₂ x) y| ≤ η)
    (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) (hN𝒳 : ∀ i : Fin n, (N i).1 ∈ 𝒳)
    (hInt₁ : Integrable (fun p ↦ ℓ (f₁ p.1) p.2) ν)
    (hInt₂ : Integrable (fun p ↦ ℓ (f₂ p.1) p.2) ν) :
    |generalizationError ℓ f₁ ν N - generalizationError ℓ f₂ ν N| ≤ 2 * η := by
  have htrue : |trueRisk ℓ f₁ ν - trueRisk ℓ f₂ ν| ≤ η := by
    rw [trueRisk_def, trueRisk_def, ← integral_sub hInt₁ hInt₂]
    have hae : (fun p ↦ ‖ℓ (f₁ p.1) p.2 - ℓ (f₂ p.1) p.2‖) ≤ᵐ[ν] fun _ ↦ η := by
      filter_upwards [hν𝒳] with p hp
      rw [Real.norm_eq_abs]
      exact hpt p.1 hp p.2
    have hmono : (∫ p, ‖ℓ (f₁ p.1) p.2 - ℓ (f₂ p.1) p.2‖ ∂ν) ≤ η := by
      refine (integral_mono_ae (hInt₁.sub hInt₂).norm (integrable_const η) hae).trans ?_
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm _).trans hmono
  have hemp : |empiricalRisk ℓ f₁ N - empiricalRisk ℓ f₂ N| ≤ η := by
    rw [empiricalRisk_def, empiricalRisk_def, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), ← Finset.sum_sub_distrib]
    have hsum : |∑ i : Fin n, (ℓ (f₁ (N i).1) (N i).2 - ℓ (f₂ (N i).1) (N i).2)| ≤
        (n : ℝ) * η := by
      calc |∑ i : Fin n, (ℓ (f₁ (N i).1) (N i).2 - ℓ (f₂ (N i).1) (N i).2)|
          ≤ ∑ i : Fin n, |ℓ (f₁ (N i).1) (N i).2 - ℓ (f₂ (N i).1) (N i).2| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, η := Finset.sum_le_sum fun i _ ↦ hpt (N i).1 (hN𝒳 i) (N i).2
        _ = (n : ℝ) * η := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    calc (n : ℝ)⁻¹ * |∑ i : Fin n, _|
        ≤ (n : ℝ)⁻¹ * ((n : ℝ) * η) :=
          mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = η := by rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  rw [generalizationError_def, generalizationError_def]
  have hrew : (trueRisk ℓ f₁ ν - empiricalRisk ℓ f₁ N) -
      (trueRisk ℓ f₂ ν - empiricalRisk ℓ f₂ N) =
      (trueRisk ℓ f₁ ν - trueRisk ℓ f₂ ν) -
      (empiricalRisk ℓ f₁ N - empiricalRisk ℓ f₂ N) := by ring
  rw [hrew]
  exact (abs_sub _ _).trans (by linarith)

private theorem pi_forall_mem_compl_null {d_in d_out n : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d_in))}
    {ν : Measure (EuclideanSpace ℝ (Fin d_in) × EuclideanSpace ℝ (Fin d_out))}
    [IsProbabilityMeasure ν] (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) :
    (Measure.pi fun _ : Fin n ↦ ν)
      {N : Fin n → EuclideanSpace ℝ (Fin d_in) × EuclideanSpace ℝ (Fin d_out) |
        ∀ i : Fin n, (N i).1 ∈ 𝒳}ᶜ = 0 := by
  have hae : ∀ᵐ N ∂(Measure.pi fun _ : Fin n ↦ ν), ∀ i : Fin n, (N i).1 ∈ 𝒳 := by
    refine ae_all_iff.mpr fun i ↦ ?_
    exact ae_of_ae_map (measurable_pi_apply i).aemeasurable
      ((measurePreserving_eval (fun _ : Fin n ↦ ν) i).map_eq.symm ▸ hν𝒳)
  have hset : {N : Fin n → EuclideanSpace ℝ (Fin d_in) × EuclideanSpace ℝ (Fin d_out) |
      ∀ i : Fin n, (N i).1 ∈ 𝒳}ᶜ = {N | ¬∀ i : Fin n, (N i).1 ∈ 𝒳} := rfl
  rw [hset, ← ae_iff]
  exact hae

private theorem measureReal_inter_ge_of_compl_null {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {E F : Set Ω} (hF : μ Fᶜ = 0) :
    μ.real E ≤ μ.real (E ∩ F) := by
  have hsub : E ⊆ (E ∩ F) ∪ Fᶜ := fun x hx ↦ by
    by_cases h : x ∈ F
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have hF_real : μ.real Fᶜ = 0 := by simp [measureReal_def, hF]
  have hle := (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_union_le (E ∩ F) Fᶜ)
  linarith

private theorem integrable_loss_ffnEval {L : ℕ} {d : Fin (L + 1) → ℕ}
    {L_σ : Fin L → ℝ} {σ : LayerActivations L d} (hσ : AreActivationsLipschitz L_σ σ)
    {ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) → EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) {C₂ : ℝ} (hℓb : IsLossNonnegBounded C₂ ℓ)
    {ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L))))}
    [IsProbabilityMeasure ν] (W : LayerWeights L d) :
    Integrable (fun p ↦ ℓ (ffnEval L d W σ p.1) p.2) ν :=
  Integrable.of_mem_Icc 0 C₂
    (hℓm.comp (((measurable_ffnEval hσ).comp
      (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)).aemeasurable
    (ae_of_all ν fun _ ↦ ((isLossNonnegBounded_iff C₂ ℓ).mp hℓb).2 _ _)

private theorem log_two_div_le_bound {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : 0 < δ ∧ δ < 1 / 2) :
    Real.log (2 / δ) / (2 * (n : ℝ)) ≤ (3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ) ∧
      (Real.log 2 + Real.log (2 / δ)) / 2 ≤ 3 * Real.log ((n : ℝ) / δ) + 8 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hδ0 : 0 < δ := hδ.1
  have h1δ_pos : 0 < 1 / δ := div_pos zero_lt_one hδ0
  have hnδ_ge : 1 / δ ≤ (n : ℝ) / δ := div_le_div_of_nonneg_right hn1 hδ0.le
  have hlog_1δ_le : Real.log (1 / δ) ≤ Real.log ((n : ℝ) / δ) :=
    Real.log_le_log h1δ_pos hnδ_ge
  have hlog_nδ_pos : 0 < Real.log ((n : ℝ) / δ) := by
    refine Real.log_pos ?_
    rw [lt_div_iff₀ hδ0]
    linarith [hδ.2]
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_2δ : Real.log (2 / δ) = Real.log 2 + Real.log (1 / δ) := by
    rw [show (2 : ℝ) / δ = 2 * (1 / δ) by ring, Real.log_mul two_ne_zero h1δ_pos.ne']
  have h2 : (Real.log 2 + Real.log (2 / δ)) / 2 ≤ 3 * Real.log ((n : ℝ) / δ) + 8 := by
    rw [hlog_2δ]
    linarith
  have h1 : Real.log (2 / δ) / (2 * (n : ℝ)) ≤ (3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ) := by
    rw [hlog_2δ]
    have hnum : (Real.log 2 + Real.log (1 / δ)) / 2 ≤ 3 * Real.log ((n : ℝ) / δ) + 8 := by
      linarith
    calc (Real.log 2 + Real.log (1 / δ)) / (2 * (n : ℝ))
        = ((Real.log 2 + Real.log (1 / δ)) / 2) / (n : ℝ) := by ring
      _ ≤ (3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ) :=
          div_le_div_of_nonneg_right hnum (Nat.cast_nonneg n)
  exact ⟨h1, h2⟩

private theorem hoeffding_generalizationError_of_ffnEval {L n : ℕ} (hn : 0 < n)
    {d : Fin (L + 1) → ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))} {C₂ δ : ℝ}
    (hδ : 0 < δ ∧ δ < 1 / 2) {L_σ : Fin L → ℝ} {σ : LayerActivations L d}
    (hσ : AreActivationsLipschitz L_σ σ)
    {ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) → EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓb : IsLossNonnegBounded C₂ ℓ)
    {ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L))))}
    [IsProbabilityMeasure ν] (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) (W : LayerWeights L d) :
    1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ ν).real
      {N | (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
        generalizationError ℓ (ffnEval L d W σ) ν N ≤
          C₂ * Real.sqrt ((3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ))} := by
  let f : EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ :=
    fun p ↦ ℓ (ffnEval L d W σ p.1) p.2
  have hf : Measurable f := hℓm.comp (((measurable_ffnEval hσ).comp
    (measurable_const.prodMk measurable_fst)).prodMk measurable_snd)
  have hℓ_bdd := (isLossNonnegBounded_iff C₂ ℓ).mp hℓb
  have hhoef := ProbabilityTheory.measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding
    hn hf hℓ_bdd.1 (ae_of_all ν fun _ ↦ hℓ_bdd.2 _ _) hδ.1 (by linarith [hδ.2])
  rw [sub_zero] at hhoef
  have hE := measureReal_inter_ge_of_compl_null (pi_forall_mem_compl_null hν𝒳 (n := n))
    (E := {N | |empiricalExpectation N f - ∫ p, f p ∂ν| ≤
      C₂ * Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))})
  have hsub : {N | |empiricalExpectation N f - ∫ p, f p ∂ν| ≤
      C₂ * Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))} ∩
      {N | ∀ i : Fin n, (N i).1 ∈ 𝒳} ⊆
      {N | (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
        generalizationError ℓ (ffnEval L d W σ) ν N ≤
          C₂ * Real.sqrt ((3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ))} := by
    rintro N ⟨hN_bd, hN_F⟩
    refine ⟨hN_F, ?_⟩
    rw [generalizationError_def, trueRisk_def, empiricalRisk_def,
      show (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (ffnEval L d W σ (N i).1) (N i).2 =
        empiricalExpectation N f by rw [empiricalExpectation_def, Fintype.card_fin]]
    have hN_bd' : |∫ p, f p ∂ν - empiricalExpectation N f| ≤
        C₂ * Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ))) := by
      rw [abs_sub_comm]; exact hN_bd
    exact (le_abs_self _).trans (hN_bd'.trans (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (log_two_div_le_bound hn hδ).1) hℓ_bdd.1))
  exact (by linarith [hδ.1] : 1 - 2 * δ ≤ 1 - δ).trans
    (hhoef.trans (hE.trans (measureReal_mono hsub)))

private theorem pacBayes_conc_width_le {L V d1 d2 : ℕ} (hL : 0 < L)
    (hd1 : d1 ≤ V) (hd2 : d2 ≤ V) (hV1 : 1 ≤ V) {C₂ : ℝ} (hC₂ : 1 ≤ C₂) :
    Real.sqrt (d1 : ℝ) + Real.sqrt (d2 : ℝ) + Real.sqrt (2 * Real.log (2 * (L : ℝ))) ≤
      (9 / 4) * Real.sqrt (2 * (V : ℝ) * Real.log (4 * (L : ℝ) * (V : ℝ) * C₂)) := by
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV1
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLVC_ge1 : (1 : ℝ) ≤ (L : ℝ) * (V : ℝ) * C₂ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hL_ge1 hV_ge1) hC₂
  have hlog4_pos : 0 < Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) := Real.log_pos (by linarith)
  have hlog4_ge : (4 / 3 : ℝ) ≤ Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) := by
    have hle := Real.log_le_log (by norm_num) (by linarith : 4 ≤ 4 * (L : ℝ) * (V : ℝ) * C₂)
    rw [Real.log_four_eq] at hle
    linarith [Real.log_two_gt_d9]
  have hlog_le : Real.log (2 * (L : ℝ)) ≤ Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) :=
    Real.log_le_log (by linarith) (by nlinarith [one_le_mul_of_one_le_of_one_le hV_ge1 hC₂])
  let u_conc : ℝ := Real.sqrt (2 * Real.log (2 * (L : ℝ)))
  let s_our : ℝ := (9 / 4) * Real.sqrt (2 * (V : ℝ) * Real.log (4 * (L : ℝ) * (V : ℝ) * C₂))
  have hs_pos : 0 < s_our := by positivity
  have hsqrt1 : Real.sqrt (d1 : ℝ) ≤ Real.sqrt (V : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hd1)
  have hsqrt2 : Real.sqrt (d2 : ℝ) ≤ Real.sqrt (V : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hd2)
  have hsq1 : (Real.sqrt (d1 : ℝ) + Real.sqrt (d2 : ℝ) + u_conc) ^ 2 ≤
      (2 * Real.sqrt (V : ℝ) + u_conc) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have hsq2 : (2 * Real.sqrt (V : ℝ) + u_conc) ^ 2 ≤ 8 * (V : ℝ) + 4 * Real.log (2 * (L : ℝ)) := by
    have h2ab : (2 * Real.sqrt (V : ℝ) + u_conc) ^ 2 ≤
        2 * (2 * Real.sqrt (V : ℝ)) ^ 2 + 2 * u_conc ^ 2 := by
      nlinarith [sq_nonneg (2 * Real.sqrt (V : ℝ) - u_conc)]
    have hu_sq : u_conc ^ 2 = 2 * Real.log (2 * (L : ℝ)) :=
      Real.sq_sqrt (mul_nonneg zero_le_two (Real.log_nonneg (by linarith)))
    rw [mul_pow, Real.sq_sqrt (by linarith), hu_sq] at h2ab
    linarith
  have hterm1 : 8 * (V : ℝ) ≤ 6 * (V : ℝ) * Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) := by nlinarith
  have hterm2 : 4 * Real.log (2 * (L : ℝ)) ≤
      (33 / 8) * (V : ℝ) * Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) := by
    have : 4 * Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) ≤
        4 * (V : ℝ) * Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) := by nlinarith
    linarith
  have hs_sq : s_our ^ 2 = (81 / 8) * (V : ℝ) * Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) := by
    dsimp only [s_our]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hsq_tot : (Real.sqrt (d1 : ℝ) + Real.sqrt (d2 : ℝ) + u_conc) ^ 2 ≤ s_our ^ 2 := by
    linarith
  exact le_of_sq_le_sq hsq_tot hs_pos.le

end Helpers

/-! ### 2. Repaired Uniform PAC-Bayes Generalization Bound -/

section PacBayesBound

/-- Repaired uniform PAC-Bayes generalization bound for fine-tuning (`\label{theorem:PAC-Bayes}`),
adapting Li & Zhang (2021, Thm. 4.1) to `LayerWeights L d` under the standing hypotheses
`1 ≤ C`, `1 ≤ C₂`, `1`-Lipschitz `σ` with `σ i 0 = 0`, `1`-Lipschitz nonnegative `[0, C₂]`-bounded
measurable loss `ℓ`, and `1 < A i`. -/
theorem pac_bayes_generalization_bound {L n : ℕ} (hL : 0 < L) (hn : 0 < n)
    {d : Fin (L + 1) → ℕ} (hd : ∀ i, 0 < d i)
    {𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))} {C C₂ ε δ : ℝ}
    (hC : 1 ≤ C) (hC₂ : 1 ≤ C₂) (hε : 0 < ε) (hδ : 0 < δ ∧ δ < 1 / 2)
    {σ : LayerActivations L d} (hσ : AreActivationsLipschitz (fun _ ↦ 1) σ)
    (hσ0 : ∀ i, σ i 0 = 0)
    {ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) → EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ1 : IsLossLipschitz 1 ℓ)
    (hℓb : IsLossNonnegBounded C₂ ℓ)
    {ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L))))}
    [IsProbabilityMeasure ν] (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) (h𝒳 : IsInputBounded C 𝒳)
    {W₀ : LayerWeights L d} {A Q : Fin L → ℝ}
    (hA : ∀ i, 1 < A i ∧ Matrix.spectralNorm (W₀ i) ≤ A i) (hQ : ∀ i, 0 ≤ Q i) :
    1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ ν).real
      {N | (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
        ∀ ΔW : LayerWeights L d, (∀ i, ‖ΔW i‖ ≤ Q i) →
          generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N ≤
            ε + C₂ * Real.sqrt
                (((36 / ε ^ 2) * C ^ 2 * ((Finset.univ.sup d : ℕ) : ℝ) *
                  Real.log (4 * (L : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * C₂) *
                  (∑ i : Fin L, (∏ j : Fin L, (A j + Q j)) / (A i + Q i)) ^ 2 *
                  (∑ i : Fin L, Q i ^ 2) +
                3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ))} := by
  let V : ℕ := Finset.univ.sup d
  let Pn : Measure (Fin n →
      EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))) :=
    Measure.pi fun _ : Fin n ↦ ν
  let M : Fin L → ℝ := fun i ↦ A i + Q i
  let P_prod : ℝ := ∏ j : Fin L, M j
  let S_prod : ℝ := ∑ i : Fin L, P_prod / M i
  let Q_sq : ℝ := ∑ i : Fin L, Q i ^ 2
  let K_paper : ℝ := (36 / ε ^ 2) * C ^ 2 * (V : ℝ) *
    Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) * S_prod ^ 2 * Q_sq
  let rhs : ℝ := ε + C₂ * Real.sqrt ((K_paper + 3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ))
  let F_set : Set (Fin n →
      EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))) :=
    {N | ∀ i : Fin n, (N i).1 ∈ 𝒳}
  have hF_null : Pn F_setᶜ = 0 := pi_forall_mem_compl_null hν𝒳
  have hV_ge1 : (1 : ℝ) ≤ (V : ℝ) := by
    have h0le : d 0 ≤ V := Finset.le_sup (Finset.mem_univ 0)
    have hd0 : 1 ≤ d 0 := hd 0
    exact_mod_cast hd0.trans h0le
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlog4_ge : 4 ≤ 4 * (L : ℝ) * (V : ℝ) * C₂ := by
    have h1 : (1 : ℝ) ≤ (L : ℝ) * (V : ℝ) := by nlinarith
    have h2 : (1 : ℝ) ≤ (L : ℝ) * (V : ℝ) * C₂ := by nlinarith
    linarith
  have hlog4_pos : 0 < Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) :=
    Real.log_pos (by linarith)
  have hM_gt1 : ∀ i : Fin L, 1 < M i := fun i ↦ by linarith [(hA i).1, hQ i]
  have hM_pos : ∀ i : Fin L, 0 < M i := fun i ↦ zero_lt_one.trans (hM_gt1 i)
  have hP_gt1 : 1 < P_prod := by
    have i0 : Fin L := ⟨0, hL⟩
    have hprod_ge : 1 ≤ ∏ j ∈ Finset.univ.erase i0, M j :=
      Finset.one_le_prod₀ fun j _ ↦ (hM_gt1 j).le
    dsimp only [P_prod]
    rw [← Finset.mul_prod_erase Finset.univ M (Finset.mem_univ i0)]
    nlinarith [hM_gt1 i0]
  have hS_pos : 0 < S_prod := by
    have i0 : Fin L := ⟨0, hL⟩
    exact Finset.sum_pos' (fun i _ ↦ div_nonneg (by linarith) (hM_pos i).le)
      ⟨i0, Finset.mem_univ i0, div_pos (by linarith) (hM_pos i0)⟩
  have hQ_sq_nn : 0 ≤ Q_sq := Finset.sum_nonneg fun i _ ↦ sq_nonneg (Q i)
  have hK_nn : 0 ≤ K_paper := by positivity
  have hlog_bounds := log_two_div_le_bound hn hδ
  have hℓ_bdd : ∀ z y, ℓ z y ∈ Set.Icc 0 C₂ := (isLossNonnegBounded_iff C₂ ℓ).mp hℓb |>.2
  have hℓ_lip := (isLossLipschitz_iff 1 ℓ).mp hℓ1 |>.2
  have hx𝒳 := (isInputBounded_iff C 𝒳).mp h𝒳 |>.2
  by_cases hε_large : 2 * C * P_prod ≤ ε
  · refine (hoeffding_generalizationError_of_ffnEval hn hδ hσ hℓm hℓb hν𝒳 0).trans
      (measureReal_mono ?_)
    rintro N ⟨hN_F, hN_bd⟩
    refine ⟨hN_F, fun ΔW hΔW ↦ ?_⟩
    have hW_norm : ∀ i : Fin L, Matrix.spectralNorm ((W₀ + ΔW) i) ≤ M i := fun i ↦
      (Matrix.spectralNorm_add_le (W₀ i) (ΔW i)).trans (add_le_add (hA i).2
        ((Matrix.spectralNorm_le_frobenius_norm (ΔW i)).trans (hΔW i)))
    have hpt : ∀ x ∈ 𝒳, ∀ y, |ℓ (ffnEval L d (W₀ + ΔW) σ x) y - ℓ (ffnEval L d 0 σ x) y| ≤
        ε / 2 := by
      intro x hx y
      rw [ffnEval_zero_weights hL hσ0 x]
      have hdiff := hℓ_lip (ffnEval L d (W₀ + ΔW) σ x) 0 y
      rw [one_mul, sub_zero] at hdiff
      have hprod : ∏ i : Fin L, Matrix.spectralNorm ((W₀ + ΔW) i) ≤ P_prod :=
        Finset.prod_le_prod₀ (fun i _ ↦ Matrix.spectralNorm_nonneg _) fun i _ ↦ hW_norm i
      have hnorm : ‖ffnEval L d (W₀ + ΔW) σ x‖ ≤ C * P_prod :=
        (norm_ffnEval_le_spectralProd (W₀ + ΔW) hσ hσ0 x).trans
          (mul_le_mul (hx𝒳 x hx) hprod (Finset.prod_nonneg fun _ _ ↦
            Matrix.spectralNorm_nonneg _) (by linarith))
      exact hdiff.trans (hnorm.trans (by linarith))
    have hgen := abs_generalizationError_sub_le_of_pointwise hn hpt hν𝒳 hN_F
      (integrable_loss_ffnEval hσ hℓm hℓb (W₀ + ΔW)) (integrable_loss_ffnEval hσ hℓm hℓb 0)
    have hsqrt_le : Real.sqrt ((3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ)) ≤
        Real.sqrt ((K_paper + 3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
    have hC2_mul := mul_le_mul_of_nonneg_left hsqrt_le (by linarith : (0 : ℝ) ≤ C₂)
    linarith [(abs_sub_le_iff.mp hgen).1]
  · push Not at hε_large
    by_cases hQ_zero : Q_sq = 0
    · have hQ_each : ∀ i : Fin L, Q i = 0 := fun i ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (Q j)).mp hQ_zero i
          (Finset.mem_univ i))
      refine (hoeffding_generalizationError_of_ffnEval hn hδ hσ hℓm hℓb hν𝒳 W₀).trans
        (measureReal_mono ?_)
      rintro N ⟨hN_F, hN_bd⟩
      refine ⟨hN_F, fun ΔW hΔW ↦ ?_⟩
      have hΔW_zero : ΔW = 0 := by
        ext i r c
        rw [norm_eq_zero.mp (le_antisymm ((hΔW i).trans (hQ_each i).le) (norm_nonneg _))]; rfl
      have hsqrt_le : Real.sqrt ((3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ)) ≤
          Real.sqrt ((K_paper + 3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ)) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hn_pos.le)
      have hC2_mul := mul_le_mul_of_nonneg_left hsqrt_le (by linarith : (0 : ℝ) ≤ C₂)
      rw [hΔW_zero, add_zero]
      linarith
    · have hQ_pos : 0 < Q_sq := lt_of_le_of_ne hQ_sq_nn (Ne.symm hQ_zero)
      let t_our : ℝ := (4 / 15) * ε / (C * S_prod)
      let s_our : ℝ := (9 / 4) * Real.sqrt (2 * (V : ℝ) * Real.log (4 * (L : ℝ) * (V : ℝ) * C₂))
      let ω : ℝ := t_our / s_our
      let u_conc : ℝ := Real.sqrt (2 * Real.log (2 * (L : ℝ)))
      have ht_pos : 0 < t_our := by positivity
      have hs_pos : 0 < s_our := by positivity
      have hω_pos : 0 < ω := div_pos ht_pos hs_pos
      have hu_nn : 0 ≤ u_conc := Real.sqrt_nonneg _
      have h2L_ge2 : (2 : ℝ) ≤ 2 * (L : ℝ) := by linarith
      have hlog2L_pos : 0 < Real.log (2 * (L : ℝ)) := Real.log_pos (by linarith)
      have hexp_u : Real.exp (-u_conc ^ 2 / 2) ≤ (2 * (L : ℝ))⁻¹ := by
        dsimp only [u_conc]
        rw [Real.sq_sqrt (by linarith)]
        have hrew : -(2 * Real.log (2 * (L : ℝ))) / 2 = -Real.log (2 * (L : ℝ)) := by ring
        rw [hrew, Real.exp_neg, Real.exp_log (by linarith)]
      have hconc_le : ∀ i : Fin L,
          ω * (Real.sqrt (d i.castSucc : ℝ) + Real.sqrt (d i.succ : ℝ) + u_conc) ≤ t_our := by
        intro i
        have h_le_s : Real.sqrt (d i.castSucc : ℝ) + Real.sqrt (d i.succ : ℝ) + u_conc ≤ s_our :=
          pacBayes_conc_width_le hL
            (Finset.le_sup (Finset.mem_univ i.castSucc))
            (Finset.le_sup (Finset.mem_univ i.succ))
            (Nat.one_le_iff_ne_zero.mpr (by
              have hd0 : 1 ≤ d 0 := hd 0
              have h0le : d 0 ≤ V := Finset.le_sup (Finset.mem_univ 0)
              omega))
            hC₂
        calc ω * (Real.sqrt (d i.castSucc : ℝ) + Real.sqrt (d i.succ : ℝ) + u_conc)
            = (t_our / s_our) * (Real.sqrt (d i.castSucc : ℝ) +
                Real.sqrt (d i.succ : ℝ) + u_conc) := rfl
          _ ≤ (t_our / s_our) * s_our :=
              mul_le_mul_of_nonneg_left h_le_s (div_nonneg ht_pos.le hs_pos.le)
          _ = t_our := div_mul_cancel₀ t_our hs_pos.ne'
      let P₀ := gaussianWeightsPrior L d ω
      let B_ball : Set (LayerWeights L d) :=
        {U : LayerWeights L d | ∀ i : Fin L, Matrix.spectralNorm (U i) ≤ t_our}
      have hP₀_ball : 1 / 2 ≤ P₀.real B_ball :=
        gaussianWeightsPrior_spectralNorm_ball_ge hL d hω_pos hu_nn hconc_le hexp_u
      have hP₀_ball_pos : 0 < P₀.real B_ball := by linarith
      have h_pert_eps : C * (∏ i : Fin L, (M i + t_our) - ∏ i : Fin L, M i) ≤ ε / 2 := by
        let a : Fin L → ℝ := fun i ↦ t_our / M i
        have ha_nn : ∀ i, 0 ≤ a i := fun i ↦ div_nonneg ht_pos.le (hM_pos i).le
        have hprod_eq : ∏ i : Fin L, (M i + t_our) = P_prod * ∏ i : Fin L, (1 + a i) := by
          dsimp only [P_prod]
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          dsimp only [a]
          field_simp [(hM_pos i).ne']
        have hsum_a : ∑ i : Fin L, a i = t_our * S_prod / P_prod := by
          dsimp only [a, S_prod]
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          field_simp [P_prod, (hM_pos i).ne', (by linarith : P_prod ≠ 0)]
        have hsum_lt : ∑ i : Fin L, a i ≤ 8 / 15 := by
          rw [hsum_a]
          dsimp only [t_our]
          have hrew : ((4 / 15) * ε / (C * S_prod)) * S_prod / P_prod =
              (4 / 15) * ε / (C * P_prod) := by
            field_simp [hS_pos.ne', (by linarith : C ≠ 0), (by linarith : P_prod ≠ 0)]
          rw [hrew, div_le_iff₀ (by positivity)]
          linarith
        have hexp_le : Real.exp (∑ i : Fin L, a i) ≤ 15 / 8 :=
          (Real.exp_le_exp.mpr hsum_lt).trans exp_eight_fifteenths_le
        have hsub_le := prod_one_add_sub_one_le a ha_nn
        have hsum_nn : 0 ≤ ∑ i : Fin L, a i := Finset.sum_nonneg fun i _ ↦ ha_nn i
        have h1 : ∏ i : Fin L, (1 + a i) - 1 ≤ (∑ i : Fin L, a i) * (15 / 8) :=
          hsub_le.trans (mul_le_mul_of_nonneg_left hexp_le hsum_nn)
        calc C * (∏ i : Fin L, (M i + t_our) - ∏ i : Fin L, M i)
            = C * P_prod * (∏ i : Fin L, (1 + a i) - 1) := by
              rw [hprod_eq]; dsimp only [P_prod]; ring
          _ ≤ C * P_prod * ((∑ i : Fin L, a i) * (15 / 8)) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = ε / 2 := by
              rw [hsum_a]
              dsimp only [t_our]
              field_simp [hS_pos.ne', (by linarith : C ≠ 0), (by linarith : P_prod ≠ 0)]
              ring
      let L_loss : LayerWeights L d →
          (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))) → ℝ :=
        fun U p ↦ ℓ (ffnEval L d (W₀ + U) σ p.1) p.2
      have hL_meas : Measurable (Function.uncurry L_loss) := by
        change Measurable ((Function.uncurry ℓ) ∘ (fun q : LayerWeights L d ×
            (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))) ↦
            (ffnEval L d (W₀ + q.1) σ q.2.1, q.2.2)))
        refine hℓm.comp (Measurable.prodMk ?_ (measurable_snd.comp measurable_snd))
        refine (measurable_ffnEval hσ).comp (Measurable.prodMk ?_
          (measurable_fst.comp measurable_snd))
        refine measurable_pi_iff.mpr fun i ↦ Measurable.of_eval_matrix _ fun r c ↦ ?_
        exact measurable_const.add ((measurable_pi_apply c).comp
          ((measurable_pi_apply r).comp ((measurable_pi_apply i).comp measurable_fst)))
      have hL_bdd : ∀ U p, L_loss U p ∈ Set.Icc 0 C₂ := fun U p ↦ hℓ_bdd _ _
      let B_kl : ℝ := 2 * K_paper + Real.log 2 + Real.log (2 / δ)
      have hB_kl_pos : 0 < B_kl := by
        have h1 : 0 < Real.log (2 / δ) := Real.log_pos (by
          rw [lt_div_iff₀ hδ.1]; linarith [hδ.2])
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      let lam : ℝ := Real.sqrt (8 * (n : ℝ) * B_kl) / C₂
      have hlam_pos : 0 < lam := by positivity
      obtain ⟨E_pb, _hE_meas, hE_prob, hE_bd⟩ :=
        ProbabilityTheory.pacBayes_hoeffding_abs_fixed_temp P₀ ν hn hL_meas hL_bdd hlam_pos
          (by linarith [hδ.1] : 0 < 2 * δ)
      have hE_ge : 1 - 2 * δ ≤ Pn.real (E_pb ∩ F_set) :=
        hE_prob.trans (measureReal_inter_ge_of_compl_null hF_null)
      refine hE_ge.trans (measureReal_mono ?_)
      rintro N ⟨hN_E, hN_F⟩
      refine ⟨hN_F, fun ΔW hΔW ↦ ?_⟩
      let Q_post := shiftedTruncatedPosterior L d ω t_our ΔW
      have hQ_prob : IsProbabilityMeasure Q_post :=
        isProbabilityMeasure_shiftedTruncatedPosterior d hω_pos hP₀_ball_pos ΔW
      have hkl_eq := klDiv_shiftedTruncatedPosterior_eq d hω_pos hP₀_ball_pos ΔW
      have hkl_ne_top : klDiv Q_post P₀ ≠ ∞ := by rw [hkl_eq]; exact ENNReal.ofReal_lt_top.ne
      have hW_norm : ∀ i : Fin L, Matrix.spectralNorm ((W₀ + ΔW) i) ≤ M i := fun i ↦
        (Matrix.spectralNorm_add_le (W₀ i) (ΔW i)).trans (add_le_add (hA i).2
          ((Matrix.spectralNorm_le_frobenius_norm (ΔW i)).trans (hΔW i)))
      have hkl_bound : (klDiv Q_post P₀).toReal ≤ 2 * K_paper + Real.log 2 := by
        rw [hkl_eq]
        have h_frob_le : ∑ i : Fin L, ‖ΔW i‖ ^ 2 ≤ Q_sq :=
          Finset.sum_le_sum fun i _ ↦ by have hi := hΔW i; nlinarith [norm_nonneg (ΔW i)]
        have h_omega_sq : (∑ i : Fin L, ‖ΔW i‖ ^ 2) / (2 * ω ^ 2) ≤ 2 * K_paper := by
          have h_inv_ω : 1 / (2 * ω ^ 2) =
              (18225 / 256) * (1 / ε ^ 2) * C ^ 2 * (V : ℝ) *
                Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) * S_prod ^ 2 := by
            dsimp only [ω, t_our, s_our]
            rw [div_pow, ← mul_div_assoc, one_div_div, div_pow, mul_pow,
              Real.sq_sqrt (by positivity)]
            field_simp [hS_pos.ne', (by linarith : C ≠ 0), hε.ne']; ring
          have h_step : 1 / (2 * ω ^ 2) ≤ 72 * (1 / ε ^ 2) * C ^ 2 * (V : ℝ) *
              Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) * S_prod ^ 2 := by
            rw [h_inv_ω]
            have hmul := mul_le_mul_of_nonneg_right (by norm_num : (18225 / 256 : ℝ) ≤ 72)
              (by positivity : 0 ≤ (1 / ε ^ 2) * C ^ 2 * (V : ℝ) *
                Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) * S_prod ^ 2)
            linarith
          calc (∑ i : Fin L, ‖ΔW i‖ ^ 2) / (2 * ω ^ 2)
              = (∑ i : Fin L, ‖ΔW i‖ ^ 2) * (1 / (2 * ω ^ 2)) := by ring
            _ ≤ Q_sq * (72 * (1 / ε ^ 2) * C ^ 2 * (V : ℝ) *
                  Real.log (4 * (L : ℝ) * (V : ℝ) * C₂) * S_prod ^ 2) :=
                mul_le_mul h_frob_le h_step (by positivity) hQ_sq_nn
            _ = 2 * K_paper := by dsimp only [K_paper]; ring
        have h_log_le : -Real.log (P₀.real B_ball) ≤ Real.log 2 := by
          have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (P₀.real B_ball) :=
            Real.log_le_log (by norm_num) hP₀_ball
          rw [one_div, Real.log_inv] at h1; linarith
        have harg_le : (∑ i : Fin L, ‖ΔW i‖ ^ 2) / (2 * ω ^ 2) - Real.log (P₀.real B_ball) ≤
            2 * K_paper + Real.log 2 := by linarith
        rw [ENNReal.toReal_ofReal']
        exact max_le harg_le (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
      have hpb := hE_bd N hN_E Q_post hkl_ne_top
      have hpb_num : ((klDiv Q_post P₀).toReal + Real.log (2 / (2 * δ))) / lam +
          lam * (C₂ - 0) ^ 2 / (8 * (n : ℝ)) ≤
          C₂ * Real.sqrt ((K_paper + 3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ)) := by
        have hlog_eq : Real.log (2 / (2 * δ)) = -Real.log δ := by
          rw [show (2 : ℝ) / (2 * δ) = δ⁻¹ by field_simp, Real.log_inv]
        have hlog_le : Real.log (2 / (2 * δ)) ≤ Real.log (2 / δ) := Real.log_le_log
          (div_pos zero_lt_two (by linarith [hδ.1]))
          (div_le_div_of_nonneg_left zero_le_two hδ.1 (by linarith [hδ.1]))
        have h1 : ((klDiv Q_post P₀).toReal + Real.log (2 / (2 * δ))) / lam ≤ B_kl / lam :=
          div_le_div_of_nonneg_right (by linarith) hlam_pos.le
        have hlam_eval : B_kl / lam + lam * (C₂ - 0) ^ 2 / (8 * (n : ℝ)) =
            C₂ * Real.sqrt (B_kl / (2 * (n : ℝ))) := by
          dsimp only [lam]
          have hne : Real.sqrt (8 * (n : ℝ) * B_kl) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
          have hmul : B_kl / (Real.sqrt (8 * (n : ℝ) * B_kl) / C₂) +
              (Real.sqrt (8 * (n : ℝ) * B_kl) / C₂) * (C₂ - 0) ^ 2 / (8 * (n : ℝ)) =
              C₂ * (2 * B_kl / Real.sqrt (8 * (n : ℝ) * B_kl)) := by
            field_simp [hne, (by positivity : (0 : ℝ) < 8 * (n : ℝ)), (by linarith : C₂ ≠ 0)]
            rw [Real.sq_sqrt (by positivity)]; ring
          rw [hmul]; congr 1
          rw [Real.sqrt_div (by linarith),
            eq_div_iff (Real.sqrt_ne_zero'.mpr (by positivity))]
          have hpos : 0 ≤ 2 * B_kl / Real.sqrt (8 * (n : ℝ) * B_kl) * Real.sqrt (2 * (n : ℝ)) := by
            positivity
          rw [← Real.sqrt_sq hpos]; congr 1
          rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [(by positivity : (0 : ℝ) < 8 * (n : ℝ)), hB_kl_pos.ne']; ring
        have hB_kl_div : B_kl / (2 * (n : ℝ)) ≤
            (K_paper + 3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ) := by
          dsimp only [B_kl]
          calc (2 * K_paper + Real.log 2 + Real.log (2 / δ)) / (2 * (n : ℝ))
              = (K_paper + (Real.log 2 + Real.log (2 / δ)) / 2) / (n : ℝ) := by ring
            _ ≤ (K_paper + 3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ) :=
                div_le_div_of_nonneg_right (by linarith [hlog_bounds.2]) hn_pos.le
        have hsqrt_mono := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hB_kl_div)
          (by linarith : (0 : ℝ) ≤ C₂)
        linarith [h1, hlam_eval, hsqrt_mono]
      have hae_ball : ∀ᵐ U ∂Q_post, ∀ i : Fin L, Matrix.spectralNorm (U i - ΔW i) ≤ t_our :=
        ae_mem_ball_shiftedTruncatedPosterior d ω t_our ΔW
      have hgen_diff_ae : ∀ᵐ U ∂Q_post,
          |generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N -
            generalizationError ℓ (ffnEval L d (W₀ + U) σ) ν N| ≤ ε := by
        filter_upwards [hae_ball] with U hU
        have hpt : ∀ x ∈ 𝒳, ∀ y,
            |ℓ (ffnEval L d (W₀ + ΔW) σ x) y - ℓ (ffnEval L d (W₀ + U) σ x) y| ≤ ε / 2 := by
          intro x hx y
          have hdiff := hℓ_lip (ffnEval L d (W₀ + ΔW) σ x) (ffnEval L d (W₀ + U) σ x) y
          rw [one_mul] at hdiff
          have hU_sub : ∀ i : Fin L,
              Matrix.spectralNorm ((W₀ + U) i - (W₀ + ΔW) i) ≤ t_our := fun i ↦ by
            have hrew : (W₀ + U) i - (W₀ + ΔW) i = U i - ΔW i := by simp
            rw [hrew]; exact hU i
          have hnet := norm_ffnEval_sub_le_prod (W₀ + U) (W₀ + ΔW) hσ hσ0
            (fun i ↦ ⟨(hM_pos i).le, hW_norm i⟩) ht_pos.le hU_sub x
          rw [norm_sub_rev] at hnet
          have hnet_C : ‖ffnEval L d (W₀ + ΔW) σ x - ffnEval L d (W₀ + U) σ x‖ ≤
              C * (∏ i : Fin L, (M i + t_our) - ∏ i : Fin L, M i) := by
            refine hnet.trans (mul_le_mul_of_nonneg_right (hx𝒳 x hx) ?_)
            rw [sub_nonneg]
            exact Finset.prod_le_prod₀ (fun i _ ↦ (hM_pos i).le) fun i _ ↦ by linarith
          exact hdiff.trans (hnet_C.trans h_pert_eps)
        have hg := abs_generalizationError_sub_le_of_pointwise hn hpt hν𝒳 hN_F
          (integrable_loss_ffnEval hσ hℓm hℓb (W₀ + ΔW))
          (integrable_loss_ffnEval hσ hℓm hℓb (W₀ + U))
        linarith
      have htrue_int_L : Integrable (fun U ↦ ∫ p, L_loss U p ∂ν) Q_post := by
        have hsm : StronglyMeasurable (fun U ↦ ∫ p, L_loss U p ∂ν) :=
          StronglyMeasurable.integral_prod_left (f := fun p U ↦ L_loss U p)
            (hL_meas.comp measurable_swap).stronglyMeasurable
        refine Integrable.of_mem_Icc 0 C₂ hsm.measurable.aemeasurable
          (ae_of_all Q_post fun U ↦ ⟨integral_nonneg fun p ↦ (hL_bdd U p).1, ?_⟩)
        have hint : Integrable (L_loss U) ν := Integrable.of_mem_Icc 0 C₂
          (hL_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable
          (ae_of_all ν fun p ↦ hL_bdd U p)
        refine (integral_mono hint (integrable_const C₂) fun p ↦ (hL_bdd U p).2).trans ?_
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hemp_eq_L : ∀ U, empiricalRisk ℓ (ffnEval L d (W₀ + U) σ) N =
          empiricalExpectation N (L_loss U) := fun U ↦ by
        rw [empiricalRisk_def, empiricalExpectation_def, Fintype.card_fin]
      have hemp_int_L : Integrable (fun U ↦ empiricalExpectation N (L_loss U)) Q_post := by
        have hm : Measurable (fun U ↦ empiricalExpectation N (L_loss U)) := by
          simp_rw [empiricalExpectation_def, Fintype.card_fin]
          refine Measurable.const_mul (Finset.measurable_sum _ fun i _ ↦ ?_) _
          exact hL_meas.comp (measurable_id.prodMk measurable_const)
        refine Integrable.of_mem_Icc 0 C₂ hm.aemeasurable (ae_of_all Q_post fun U ↦ ?_)
        rw [empiricalExpectation_def, Fintype.card_fin]
        refine ⟨mul_nonneg (inv_nonneg.mpr hn_pos.le)
          (Finset.sum_nonneg fun i _ ↦ (hL_bdd U (N i)).1), ?_⟩
        calc (n : ℝ)⁻¹ * ∑ i : Fin n, L_loss U (N i)
            ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C₂ :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hL_bdd U (N i)).2)
                (inv_nonneg.mpr hn_pos.le)
          _ = C₂ := by rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hn_pos.ne', one_mul]
      have hgen_int : Integrable (fun U ↦ generalizationError ℓ (ffnEval L d (W₀ + U) σ) ν N)
          Q_post := by
        simp_rw [generalizationError_def, trueRisk_def, hemp_eq_L]
        exact htrue_int_L.sub hemp_int_L
      have hdiff_int : |generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N -
          ∫ U, generalizationError ℓ (ffnEval L d (W₀ + U) σ) ν N ∂Q_post| ≤ ε := by
        have hconst : generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N =
            ∫ _U, generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N ∂Q_post := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [hconst, ← integral_sub (integrable_const _) hgen_int]
        have hmono : (∫ U, ‖generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N -
            generalizationError ℓ (ffnEval L d (W₀ + U) σ) ν N‖ ∂Q_post) ≤ ε := by
          refine (integral_mono_ae ((integrable_const _).sub hgen_int).norm
            (integrable_const ε) (hgen_diff_ae.mono fun U hU ↦ ?_)).trans ?_
          · dsimp only; rw [Pi.sub_apply, Real.norm_eq_abs]; exact hU
          · rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans hmono
      have hsplit_int : ∫ U, generalizationError ℓ (ffnEval L d (W₀ + U) σ) ν N ∂Q_post =
          (∫ U, ∫ p, L_loss U p ∂ν ∂Q_post) -
            ∫ U, empiricalExpectation N (L_loss U) ∂Q_post := by
        simp_rw [generalizationError_def, trueRisk_def, hemp_eq_L]
        exact integral_sub htrue_int_L hemp_int_L
      rw [hsplit_int] at hdiff_int
      have hdiff_upper := (abs_sub_le_iff.mp hdiff_int).1
      have hle_abs := le_abs_self ((∫ U, ∫ p, L_loss U p ∂ν ∂Q_post) -
        ∫ U, empiricalExpectation N (L_loss U) ∂Q_post)
      linarith [hpb, hpb_num, hdiff_upper, hle_abs]

end PacBayesBound

/-! ### 3. Repaired PAC-Extension Bound -/

section PacExtensionBound

/-- Repaired PAC-Extension bound (`\label{theorem:PAC-Extension}`): combining Hoeffding
concentration around the pretrained weights `W₀` with the recursive perturbation bound
`abs_generalizationError_sub_le` yields a high-probability bound for arbitrary loss and
activation Lipschitz constants `L_L` and `L_σ` (without requiring `σ i 0 = 0` or `L_σ = 1`). -/
theorem pac_extension_bound {L n : ℕ} (hn : 0 < n) {d : Fin (L + 1) → ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))} {C C₂ L_L ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ ∧ δ < 1 / 2)
    {W₀ ΔW : LayerWeights L d} {L_σ : Fin L → ℝ} {σ : LayerActivations L d}
    (hσ : AreActivationsLipschitz L_σ σ)
    {ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) → EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ}
    (hℓm : Measurable (Function.uncurry ℓ)) (hℓ : IsLossLipschitz L_L ℓ)
    (hℓb : IsLossNonnegBounded C₂ ℓ)
    {ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L))))}
    [IsProbabilityMeasure ν] (hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳) (h𝒳 : IsInputBounded C 𝒳) :
    1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ ν).real
      {N | (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
        generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N ≤
          ε + C₂ * Real.sqrt ((3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ)) +
            phiDeltaW C L_L W₀ ΔW L_σ σ} := by
  refine (hoeffding_generalizationError_of_ffnEval hn hδ hσ hℓm hℓb hν𝒳 W₀).trans
    (measureReal_mono ?_)
  rintro N ⟨hN_F, hN_bd⟩
  have hpert := abs_generalizationError_sub_le hn h𝒳 hℓ hσ hν𝒳 hN_F
    (integrable_loss_ffnEval hσ hℓm hℓb (W₀ + ΔW)) (integrable_loss_ffnEval hσ hℓm hℓb W₀)
  exact ⟨hN_F, by linarith [(abs_sub_le_iff.mp hpert).1, hε]⟩

end PacExtensionBound

/-! ### 4. Literal PAC-Bayes Counterexamples and Joint Non-Vacuity Witness -/

section LiteralCounterexamplesAndNonVacuity

private theorem fin1_norm_eq (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x.ofLp 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private theorem fin1_toEuclideanLin_apply (A : Matrix (Fin 1) (Fin 1) ℝ)
    (x : EuclideanSpace ℝ (Fin 1)) :
    A.toEuclideanLin x = WithLp.toLp 2 (fun _ ↦ A 0 0 * x.ofLp 0) := by
  ext i
  rw [Subsingleton.elim i 0]
  change ∑ j : Fin 1, A 0 j * x.ofLp j = A 0 0 * x.ofLp 0
  simp

private theorem fin1_frobeniusNorm_one :
    ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  rw [Matrix.frobenius_norm_def]
  simp

private theorem fin1_spectralNorm_two :
    Matrix.spectralNorm ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ≤ 2 := by
  rw [Matrix.spectralNorm_le_iff (by norm_num)]
  intro x
  rw [fin1_toEuclideanLin_apply, fin1_norm_eq, fin1_norm_eq, WithLp.ofLp_toLp]
  simp [abs_mul]

private theorem abs_min_sub_min_le (c a b : ℝ) : |min c a - min c b| ≤ |a - b| := by
  by_cases h1 : c ≤ a <;> by_cases h2 : c ≤ b
  · simp [min_eq_left h1, min_eq_left h2]
  · rw [min_eq_left h1, min_eq_right (le_of_not_ge h2), abs_sub_le_iff]
    exact ⟨by linarith [le_abs_self (a - b)], by linarith [abs_nonneg (a - b)]⟩
  · rw [min_eq_right (le_of_not_ge h1), min_eq_left h2, abs_sub_le_iff]
    exact ⟨by linarith [abs_nonneg (a - b)], by linarith [neg_le_abs (a - b)]⟩
  · simp [min_eq_right (le_of_not_ge h1), min_eq_right (le_of_not_ge h2)]

private theorem isLossLipschitz_min_norm {E : Type*} [SeminormedAddCommGroup E] {c : ℝ} :
    IsLossLipschitz 1 (fun z y : E ↦ min c ‖z - y‖) := by
  rw [isLossLipschitz_iff]
  refine ⟨by norm_num, fun z₁ z₂ y ↦ ?_⟩
  rw [one_mul]
  exact (abs_min_sub_min_le c ‖z₁ - y‖ ‖z₂ - y‖).trans
    (by simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (z₁ - y) (z₂ - y))

private theorem isLossBounded_min_norm {E : Type*} [SeminormedAddCommGroup E]
    {c : ℝ} (hc : 0 ≤ c) :
    IsLossBounded c (fun z y : E ↦ min c ‖z - y‖) :=
  (isLossBounded_iff c _).mpr ⟨hc, fun z y ↦ abs_le.mpr
    ⟨by linarith [le_min hc (norm_nonneg (z - y))], min_le_left _ _⟩⟩

private theorem isLossNonnegBounded_min_norm {E : Type*} [SeminormedAddCommGroup E]
    {c : ℝ} (hc : 0 ≤ c) :
    IsLossNonnegBounded c (fun z y : E ↦ min c ‖z - y‖) :=
  (isLossNonnegBounded_iff c _).mpr
    ⟨hc, fun z y ↦ ⟨le_min hc (norm_nonneg (z - y)), min_le_left _ _⟩⟩

private theorem measurable_min_norm {E : Type*} [SeminormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {c : ℝ} :
    Measurable (Function.uncurry (fun z y : E ↦ min c ‖z - y‖)) :=
  (continuous_const.min (continuous_fst.sub continuous_snd).norm).measurable

private theorem isInputBounded_unitBall {m : ℕ} :
    IsInputBounded 1 (Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1) :=
  (isInputBounded_iff 1 _).mpr
    ⟨by norm_num, fun _ hx ↦ by simpa [Metric.mem_closedBall, dist_zero_right] using hx⟩

/-- Counterexample to the literal `theorem:PAC-Bayes` (`Sections/6-Appendix.tex:1321-1325`)
showing the `1 ≤ C₂` (or `4 * L * V * C₂ ≥ 1`) requirement is essential, with a strictly
positive radicand under `Real.sqrt`: with `L = 1`, `d = ![1, 1]`, `C = 1`, `C₂ = 1 / 8`
(so `4 * L * V * C₂ = 1 / 2 < 1`), `σ = id`, `ℓ z y = min (1 / 8) ‖z - y‖`, `W₀ = ![2]`,
`ΔW = ![1 / 1324]`, `A 0 = 2`, `Q 0 = 1 / 1324`, `ε = 1 / 1000`, `δ = 1 / 8`, `n = 1`, we have
`0 < radicand < 1 / 100`, making the literal bound `< 27 / 2000` while `G = 1 / 16` on `(x₁, y₃)`
with probability `1 / 2 > 2 * δ` (`1 - 2 * δ = 3 / 4`). -/
theorem pacBayes_literal_counterexample :
    ∃ (L n : ℕ) (d : Fin (L + 1) → ℕ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))) (C C₂ ε δ : ℝ)
      (σ : LayerActivations L d)
      (ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) →
        EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))))
      (W₀ ΔW : LayerWeights L d) (A Q : Fin L → ℝ),
      0 < L ∧ 0 < n ∧ (∀ i, 0 < d i) ∧
      1 ≤ C ∧ 0 < C₂ ∧ 4 * (L : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * C₂ < 1 ∧
      0 < ε ∧ 0 < δ ∧ δ < 1 / 2 ∧
      IsInputBounded C 𝒳 ∧ AreActivationsLipschitz (fun _ ↦ 1) σ ∧ (∀ i, σ i 0 = 0) ∧
      Measurable (Function.uncurry ℓ) ∧ IsLossLipschitz 1 ℓ ∧
      IsLossBounded C₂ ℓ ∧ IsLossNonnegBounded C₂ ℓ ∧
      IsProbabilityMeasure ν ∧ (∀ᵐ p ∂ν, p.1 ∈ 𝒳) ∧
      (∀ i, 1 < A i ∧ Matrix.spectralNorm (W₀ i) ≤ A i) ∧
      (∀ i, 0 ≤ Q i ∧ Matrix.spectralNorm (ΔW i) ≤ Q i ∧ ‖ΔW i‖ ≤ Q i) ∧
      0 < (((36 / ε ^ 2) * C ^ 2 * ((Finset.univ.sup d : ℕ) : ℝ) *
          Real.log (4 * (L : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * C₂) *
          (∑ i : Fin L, (∏ j : Fin L, (A j + Q j)) / (A i + Q i)) ^ 2 *
          (∑ i : Fin L, Q i ^ 2) +
        3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ)) ∧
      (Measure.pi fun _ : Fin n ↦ ν).real
        {N | (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
          generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N ≤
            ε + C₂ * Real.sqrt
              (((36 / ε ^ 2) * C ^ 2 * ((Finset.univ.sup d : ℕ) : ℝ) *
                  Real.log (4 * (L : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * C₂) *
                  (∑ i : Fin L, (∏ j : Fin L, (A j + Q j)) / (A i + Q i)) ^ 2 *
                  (∑ i : Fin L, Q i ^ 2) +
                3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ))} < 1 - 2 * δ := by
  let d : Fin 2 → ℕ := fun _ ↦ 1
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let σ : LayerActivations 1 d := fun _ u ↦ u
  let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun z y ↦ min (1 / 8) ‖z - y‖
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let y₃ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (2649 / 1324 : ℝ))
  let y₀ : EuclideanSpace ℝ (Fin 1) := 0
  let ν : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac (x₁, y₃) + (1 / 2 : ℝ≥0∞) • Measure.dirac (x₁, y₀)
  let W₀ : LayerWeights 1 d := fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let ΔW : LayerWeights 1 d := fun _ ↦ (1 / 1324 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let A : Fin 1 → ℝ := fun _ ↦ 2
  let Q : Fin 1 → ℝ := fun _ ↦ 1 / 1324
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1⟩
  have hx₁ : x₁ ∈ 𝒳 := by simp [𝒳, Metric.mem_closedBall, dist_zero_right, fin1_norm_eq, x₁]
  have hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳 := by
    rw [ae_iff]
    have hm : MeasurableSet {p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) | p.1 ∉ 𝒳} :=
      (measurableSet_closedBall.preimage measurable_fst).compl
    simp [ν, Measure.dirac_apply' _ hm, hx₁]
  have hsup : (Finset.univ.sup d : ℕ) = 1 := Finset.sup_const Finset.univ_nonempty 1
  have heval : ffnEval 1 d (W₀ + ΔW) σ x₁ = y₃ := by
    rw [ffnEval_def, ffnEvalUpTo_succ, ffnEvalUpTo_zero]
    dsimp only [σ]
    rw [fin1_toEuclideanLin_apply]
    ext i
    simp only [Pi.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, x₁, y₃, W₀, ΔW]
    norm_num
  have htrue : trueRisk ℓ (ffnEval 1 d (W₀ + ΔW) σ) ν = 1 / 16 := by
    let g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun p ↦ ℓ (ffnEval 1 d (W₀ + ΔW) σ p.1) p.2
    have h12 : (1 / 2 : ℝ≥0∞) ≠ ∞ := by norm_num
    have hy3 : ‖y₃ - y₀‖ = 2649 / 1324 := by
      rw [sub_zero, fin1_norm_eq]; simp [y₃]; norm_num
    rw [trueRisk_def]
    change ∫ p, g p ∂ν = 1 / 16
    rw [integral_add_measure ((integrable_dirac (by simp)).smul_measure h12)
      ((integrable_dirac (by simp)).smul_measure h12),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp [g, ℓ, heval, hy3]; norm_num
  let rad : ℝ :=
    ((36 / (1 / 1000 : ℝ) ^ 2) * 1 ^ 2 * ((Finset.univ.sup d : ℕ) : ℝ) *
        Real.log (4 * (1 : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * (1 / 8)) *
        (∑ i : Fin 1, (∏ j : Fin 1, (A j + Q j)) / (A i + Q i)) ^ 2 *
        (∑ i : Fin 1, Q i ^ 2) +
      3 * Real.log ((1 : ℝ) / (1 / 8)) + 8) / (1 : ℝ)
  have hrad_eq : rad = (-36000000 / 1324 ^ 2 + 9) * Real.log 2 + 8 := by
    have hS : (∑ i : Fin 1, (∏ j : Fin 1, (A j + Q j)) / (A i + Q i)) = 1 := by
      simp [A, Q]; norm_num
    have hQsq : (∑ i : Fin 1, Q i ^ 2) = (1 / 1324 : ℝ) ^ 2 := by simp [Q]
    have hlog_half : Real.log (4 * (1 : ℝ) * 1 * (1 / 8)) = -Real.log 2 := by
      rw [show (4 : ℝ) * 1 * 1 * (1 / 8) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
    have hlog8 : Real.log ((1 : ℝ) / (1 / 8)) = 3 * Real.log 2 := by
      rw [show (1 : ℝ) / (1 / 8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, Real.log_pow]; ring
    dsimp only [rad]
    rw [hsup, Nat.cast_one, hlog_half, hlog8, hS, hQsq]
    ring
  have hrad_pos : 0 < rad := by rw [hrad_eq]; linarith only [Real.log_two_lt_d9]
  have hrhs_lt : (1 / 1000 : ℝ) + (1 / 8) * Real.sqrt rad < 27 / 2000 := by
    have hrad_lt : rad < (1 / 10 : ℝ) ^ 2 := by
      rw [hrad_eq]; linarith only [Real.log_two_gt_d9]
    have hsqrt := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 10)).mpr hrad_lt
    linarith only [hsqrt]
  have hΔW_sp : Matrix.spectralNorm (ΔW 0) ≤ Q 0 := by
    rw [Matrix.spectralNorm_le_iff (by norm_num [Q])]
    intro x
    rw [fin1_toEuclideanLin_apply, fin1_norm_eq, fin1_norm_eq, WithLp.ofLp_toLp]
    simp [ΔW, Q, abs_mul]
  have hΔW_fr : ‖ΔW 0‖ ≤ Q 0 := by
    rw [Matrix.frobenius_norm_def]
    simp [ΔW, Q]
    norm_num
  refine ⟨1, 1, d, 𝒳, 1, 1 / 8, 1 / 1000, 1 / 8, σ, ℓ, ν, W₀, ΔW, A, Q,
    by omega, by omega, fun _ ↦ by norm_num [d], by norm_num, by norm_num,
    by rw [hsup]; norm_num, by norm_num, by norm_num, by norm_num, isInputBounded_unitBall,
    (areActivationsLipschitz_iff _ _).mpr fun _ ↦ ⟨by norm_num, fun u v ↦ by simp [σ]⟩,
    fun _ ↦ rfl, measurable_min_norm, isLossLipschitz_min_norm,
    isLossBounded_min_norm (by norm_num), isLossNonnegBounded_min_norm (by norm_num),
    hν_prob, hν𝒳, fun _ ↦ ⟨by norm_num, fin1_spectralNorm_two⟩,
    fun i ↦ ⟨by norm_num [Q], by obtain rfl := Subsingleton.elim i 0; exact hΔW_sp,
      by obtain rfl := Subsingleton.elim i 0; exact hΔW_fr⟩,
    by simpa only [Nat.cast_one] using hrad_pos, ?_⟩
  have hsub : {N : Fin 1 → EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) |
      (∀ i : Fin 1, (N i).1 ∈ 𝒳) ∧
        generalizationError ℓ (ffnEval 1 d (W₀ + ΔW) σ) ν N ≤
          (1 / 1000 : ℝ) + (1 / 8) * Real.sqrt rad} ⊆
      {N | N 0 ≠ (x₁, y₃)} := by
    intro N hN hN0
    have hemp : empiricalRisk ℓ (ffnEval 1 d (W₀ + ΔW) σ) N = 0 := by
      rw [empiricalRisk_def]; simp [hN0, ℓ, heval]
    have hge := hN.2
    rw [generalizationError_def, htrue, hemp, sub_zero] at hge
    linarith only [hge, hrhs_lt]
  have hpi_compl : (Measure.pi fun _ : Fin 1 ↦ ν).real {N | N 0 ≠ (x₁, y₃)} =
      ν.real {(x₁, y₃)}ᶜ := by
    change (Measure.pi fun _ : Fin 1 ↦ ν).real ((Function.eval 0) ⁻¹' {(x₁, y₃)}ᶜ) = _
    rw [measureReal_def, (measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0).measure_preimage
      (measurableSet_singleton (x₁, y₃)).compl.nullMeasurableSet, ← measureReal_def]
  have hν_pt : 1 / 2 ≤ ν.real {(x₁, y₃)} := by
    have hle : (1 / 2 : ℝ≥0∞) ≤ ν {(x₁, y₃)} := by
      simp [ν, Measure.dirac_apply' _ (measurableSet_singleton _)]
    simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top _ _) hle
  have hν_compl : ν.real {(x₁, y₃)}ᶜ ≤ 1 / 2 := by
    rw [measureReal_compl (measurableSet_singleton _), probReal_univ]; linarith only [hν_pt]
  simpa only [Nat.cast_one] using
    ((measureReal_mono hsub).trans_eq hpi_compl).trans_lt (hν_compl.trans_lt (by norm_num))

/-- Counterexample to the literal `theorem:PAC-Bayes` (`Sections/6-Appendix.tex:1321-1325`)
when `L_σ = 1` is omitted, even with `1 ≤ C`, `1 ≤ C₂`, `4 * L * V * C₂ ≥ 1`,
`IsLossNonnegBounded C₂ ℓ`, `σ i 0 = 0`, and `AreActivationsLipschitz L_σ σ`: with `L = 1`,
`n = 100`, `d = ![1000, 1]`, `L_σ 0 = 10 ^ 6`, `σ 0 u = min 1 (10 ^ 6 * |u 0|)`,
`Q 0 = 10 ^ (-5)`, and `ν` uniform on `(e j, y₁)` (`j : Fin 1000`), almost every sample `N`
admits a perturbation `ΔW` with `‖ΔW 0‖ ≤ Q 0` achieving `empiricalRisk = 0` and
`trueRisk ≥ 9 / 10`, whereas the literal bound is `< 7 / 10`. -/
theorem pacBayes_unbounded_lipschitz_counterexample :
    ∃ (L n : ℕ) (d : Fin (L + 1) → ℕ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))) (C C₂ ε δ : ℝ)
      (L_σ : Fin L → ℝ) (σ : LayerActivations L d)
      (ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) →
        EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))))
      (W₀ : LayerWeights L d) (A Q : Fin L → ℝ),
      0 < L ∧ 0 < n ∧ (∀ i, 0 < d i) ∧
      1 ≤ C ∧ 1 ≤ C₂ ∧ 1 ≤ 4 * (L : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * C₂ ∧
      0 < ε ∧ 0 < δ ∧ δ < 1 / 2 ∧
      IsInputBounded C 𝒳 ∧ AreActivationsLipschitz L_σ σ ∧ (∀ i, σ i 0 = 0) ∧
      Measurable (Function.uncurry ℓ) ∧ IsLossLipschitz 1 ℓ ∧
      IsLossBounded C₂ ℓ ∧ IsLossNonnegBounded C₂ ℓ ∧
      IsProbabilityMeasure ν ∧ (∀ᵐ p ∂ν, p.1 ∈ 𝒳) ∧
      (∀ i, 1 < A i ∧ Matrix.spectralNorm (W₀ i) ≤ A i) ∧ (∀ i, 0 ≤ Q i) ∧
      (Measure.pi fun _ : Fin n ↦ ν).real
        {N | (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
          ∀ ΔW : LayerWeights L d, (∀ i, ‖ΔW i‖ ≤ Q i) →
            generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N ≤
              ε + C₂ * Real.sqrt
                (((36 / ε ^ 2) * C ^ 2 * ((Finset.univ.sup d : ℕ) : ℝ) *
                    Real.log (4 * (L : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * C₂) *
                    (∑ i : Fin L, (∏ j : Fin L, (A j + Q j)) / (A i + Q i)) ^ 2 *
                    (∑ i : Fin L, Q i ^ 2) +
                  3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ))} < 1 - 2 * δ := by
  let d : Fin 2 → ℕ := fun i ↦ if i = 0 then 1000 else 1
  have hd : ∀ i : Fin 2, 0 < d i := fun i ↦ by dsimp only [d]; split_ifs <;> omega
  have hsup : (Finset.univ.sup d : ℕ) = 1000 := le_antisymm
    (Finset.sup_le fun i _ ↦ by dsimp only [d]; split_ifs <;> omega)
    (Finset.le_sup (f := d) (Finset.mem_univ 0))
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1000)) := Metric.closedBall 0 1
  let L_σ : Fin 1 → ℝ := fun _ ↦ 10 ^ 6
  let σ : LayerActivations 1 d := fun i u ↦
    WithLp.toLp 2 (fun _ ↦ min 1 (10 ^ 6 * |u.ofLp ⟨0, hd i.succ⟩|))
  let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun z y ↦ min 1 ‖z - y‖
  let e : Fin 1000 → EuclideanSpace ℝ (Fin 1000) := fun j ↦
    WithLp.toLp 2 (fun k ↦ if k = j then (1 : ℝ) else 0)
  let y₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let ν : Measure (EuclideanSpace ℝ (Fin 1000) × EuclideanSpace ℝ (Fin 1)) :=
    (1000 : ℝ≥0∞)⁻¹ • Measure.sum (fun j : Fin 1000 ↦ Measure.dirac (e j, y₁))
  let W₀ : LayerWeights 1 d := 0
  let A : Fin 1 → ℝ := fun _ ↦ 2
  let Q : Fin 1 → ℝ := fun _ ↦ 1 / 10 ^ 5
  have hσ_lip : AreActivationsLipschitz L_σ σ := by
    rw [areActivationsLipschitz_iff]
    intro i
    obtain rfl := Subsingleton.elim i 0
    refine ⟨by norm_num [L_σ], fun u v ↦ ?_⟩
    rw [fin1_norm_eq]
    simp only [L_σ, σ, PiLp.sub_apply]
    calc |min (1 : ℝ) (10 ^ 6 * (|u.ofLp ⟨0, hd _⟩|)) -
            min 1 (10 ^ 6 * (|v.ofLp ⟨0, hd _⟩|))|
        ≤ |10 ^ 6 * (|u.ofLp ⟨0, hd _⟩|) - 10 ^ 6 * (|v.ofLp ⟨0, hd _⟩|)| :=
          abs_min_sub_min_le 1 _ _
      _ = 10 ^ 6 * |(|u.ofLp ⟨0, hd _⟩|) - (|v.ofLp ⟨0, hd _⟩|)| := by
          rw [← mul_sub, abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 10 ^ 6 * |u.ofLp ⟨0, hd _⟩ - v.ofLp ⟨0, hd _⟩| :=
          mul_le_mul_of_nonneg_left (abs_abs_sub_abs_le_abs_sub _ _) (by norm_num)
      _ ≤ 10 ^ 6 * ‖u - v‖ :=
          mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (u - v) ⟨0, hd _⟩) (by norm_num)
  have hσ0 : ∀ i, σ i 0 = 0 := fun i ↦ by
    obtain rfl := Subsingleton.elim i 0; ext r; simp [σ]
  have he_norm : ∀ j : Fin 1000, ‖e j‖ = 1 := fun j ↦ by
    rw [EuclideanSpace.norm_eq]; simp [e, Finset.sum_ite_eq']
  have he_mem : ∀ j : Fin 1000, e j ∈ 𝒳 := fun j ↦ by
    simp [𝒳, Metric.mem_closedBall, dist_zero_right, he_norm j]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    dsimp only [ν]
    rw [smul_apply, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    simp [ENNReal.inv_mul_cancel]⟩
  have hν_range : ∀ᵐ p ∂ν, p ∈ Set.range fun j : Fin 1000 ↦ (e j, y₁) := by
    rw [ae_iff]
    change ν (Set.range fun j : Fin 1000 ↦ (e j, y₁))ᶜ = 0
    dsimp only [ν]
    rw [smul_apply, Measure.sum_apply _ (Set.finite_range _).measurableSet.compl, tsum_fintype]
    have hzero : ∀ j : Fin 1000,
        Measure.dirac (e j, y₁) (Set.range fun j : Fin 1000 ↦ (e j, y₁))ᶜ = 0 := fun j ↦ by
      rw [Measure.dirac_apply' _ (Set.finite_range _).measurableSet.compl, Set.indicator_of_notMem]
      simp
    simp [hzero]
  have hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳 := hν_range.mono fun p ⟨j, hj⟩ ↦ hj ▸ he_mem j
  let Pn := Measure.pi fun _ : Fin 100 ↦ ν
  have hN_ae : ∀ᵐ N ∂Pn, ∀ i : Fin 100, N i ∈ Set.range fun j : Fin 1000 ↦ (e j, y₁) := by
    refine ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable ?_
    rwa [(measurePreserving_eval (fun _ : Fin 100 ↦ ν) i).map_eq]
  let rhs : ℝ := (1 / 10 : ℝ) + 1 * Real.sqrt
    (((36 / (1 / 10 : ℝ) ^ 2) * 1 ^ 2 * ((Finset.univ.sup d : ℕ) : ℝ) *
        Real.log (4 * (1 : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * 1) *
        (∑ i : Fin 1, (∏ j : Fin 1, (A j + Q j)) / (A i + Q i)) ^ 2 *
        (∑ i : Fin 1, Q i ^ 2) +
      3 * Real.log ((100 : ℝ) / (1 / 10)) + 8) / (100 : ℝ))
  have hrhs_lt : rhs < 7 / 10 := by
    have hS : (∑ i : Fin 1, (∏ j : Fin 1, (A j + Q j)) / (A i + Q i)) = 1 := by
      simp [A, Q]; norm_num
    have hQsq : (∑ i : Fin 1, Q i ^ 2) = 1 / 10 ^ 10 := by simp [Q]; norm_num
    have hlog4000 : Real.log (4000 : ℝ) ≤ 12 * Real.log 2 := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 4000) (by norm_num : (4000 : ℝ) ≤ 2 ^ 12)
      rwa [Real.log_pow] at h
    have hlog1000 : Real.log (1000 : ℝ) ≤ 10 * Real.log 2 := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1000) (by norm_num : (1000 : ℝ) ≤ 2 ^ 10)
      rwa [Real.log_pow] at h
    have h2lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have hrad_lt : ((36 / (1 / 10 : ℝ) ^ 2) * 1 ^ 2 * ((Finset.univ.sup d : ℕ) : ℝ) *
        Real.log (4 * (1 : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * 1) *
        (∑ i : Fin 1, (∏ j : Fin 1, (A j + Q j)) / (A i + Q i)) ^ 2 *
        (∑ i : Fin 1, Q i ^ 2) + 3 * Real.log ((100 : ℝ) / (1 / 10)) + 8) / (100 : ℝ) <
        (6 / 10 : ℝ) ^ 2 := by
      rw [hsup, hS, hQsq]; norm_num; linarith only [hlog4000, hlog1000, h2lt]
    have hsqrt_lt := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 6 / 10)).mpr hrad_lt
    dsimp only [rhs]; linarith only [hsqrt_lt]
  refine ⟨1, 100, d, 𝒳, 1, 1, 1 / 10, 1 / 10, L_σ, σ, ℓ, ν, W₀, A, Q,
    by omega, by omega, hd, by norm_num, by norm_num, by rw [hsup]; norm_num,
    by norm_num, by norm_num, by norm_num, isInputBounded_unitBall, hσ_lip, hσ0,
    measurable_min_norm, isLossLipschitz_min_norm, isLossBounded_min_norm (by norm_num),
    isLossNonnegBounded_min_norm (by norm_num), hν_prob, hν𝒳,
    fun _ ↦ ⟨by norm_num [A], by simp [W₀, Matrix.spectralNorm_zero, A]⟩,
    fun _ ↦ by norm_num [Q], ?_⟩
  let E_good : Set (Fin 100 → EuclideanSpace ℝ (Fin 1000) × EuclideanSpace ℝ (Fin 1)) :=
    {N | (∀ i : Fin 100, (N i).1 ∈ 𝒳) ∧
      ∀ ΔW : LayerWeights 1 d, (∀ i, ‖ΔW i‖ ≤ Q i) →
        generalizationError ℓ (ffnEval 1 d (W₀ + ΔW) σ) ν N ≤ rhs}
  have hE_sub : E_good ⊆ {N | ¬∀ i : Fin 100, N i ∈ Set.range fun j : Fin 1000 ↦ (e j, y₁)} := by
    intro N hN hN_range
    choose j hj using hN_range
    let S : Finset (Fin 1000) := Finset.univ.image j
    let S_nat : Finset ℕ := S.image Fin.val
    have hS_card : S.card ≤ 100 := Finset.card_image_le.trans (by simp)
    have hmem_nat : ∀ k : Fin 1000, (k : ℕ) ∈ S_nat ↔ k ∈ S := fun k ↦
      ⟨fun h ↦ by obtain ⟨a, ha, hval⟩ := Finset.mem_image.mp h; rwa [Fin.ext hval] at ha,
       fun h ↦ Finset.mem_image_of_mem Fin.val h⟩
    let ΔW : LayerWeights 1 d := fun _ ↦
      Matrix.of fun _ k ↦ if (k : ℕ) ∈ S_nat then (1 / 10 ^ 6 : ℝ) else 0
    have h1000 : d (0 : Fin 1).castSucc = 1000 := by
      dsimp only [d]; exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hΔW_0 : ‖ΔW 0‖ ≤ Q 0 := by
      rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by norm_num [Q]))
      have h1 : d (0 : Fin 1).succ = 1 := by
        dsimp only [d]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.succ_ne_zero 0)
      let r0 : Fin (d (0 : Fin 1).succ) := ⟨0, hd _⟩
      rw [Finset.sum_eq_single r0
        (fun r _ hr ↦ False.elim (hr (Fin.ext (by
          have hlt : (r : ℕ) < 1 := lt_of_lt_of_eq r.isLt h1; dsimp only [r0]; omega))))
        (fun h ↦ False.elim (h (Finset.mem_univ _)))]
      simp only [ΔW, Matrix.of_apply, Real.rpow_two]
      have hnorm : ∀ c : Fin (d (0 : Fin 1).castSucc),
          ‖if (c : ℕ) ∈ S_nat then (1 / 10 ^ 6 : ℝ) else 0‖ ^ 2 =
            if (c : ℕ) ∈ S_nat then (1 / 10 ^ 6 : ℝ) ^ 2 else 0 := fun c ↦ by
        split_ifs
        · rw [Real.norm_of_nonneg (by positivity)]
        · simp
      simp_rw [hnorm]
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hT_card : (Finset.univ.filter (fun c : Fin (d (0 : Fin 1).castSucc) ↦
          (c : ℕ) ∈ S_nat)).card ≤ 100 :=
        (Finset.card_le_card_of_injOn Fin.val (fun c hc ↦ (Finset.mem_filter.mp hc).2)
          Fin.val_injective.injOn).trans (Finset.card_image_le.trans hS_card)
      have hsc : ((Finset.univ.filter (fun c : Fin (d (0 : Fin 1).castSucc) ↦
          (c : ℕ) ∈ S_nat)).card : ℝ) ≤ 100 := by exact_mod_cast hT_card
      dsimp only [Q]
      exact (mul_le_mul_of_nonneg_right hsc (by positivity)).trans_eq (by norm_num)
    have hΔW_bd : ∀ i : Fin 1, ‖ΔW i‖ ≤ Q i := fun i ↦ by
      obtain rfl := Subsingleton.elim i 0
      exact hΔW_0
    have hlin_e : ∀ k : Fin 1000, ((W₀ + ΔW) 0).toEuclideanLin (e k) =
        WithLp.toLp 2 (fun _ ↦ if k ∈ S then (1 / 10 ^ 6 : ℝ) else 0) := by
      intro k; ext r
      rw [Matrix.toLpLin_apply]
      dsimp only [WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      let k' : Fin (d (0 : Fin 1).castSucc) := ⟨k.1, by rw [h1000]; exact k.isLt⟩
      rw [Finset.sum_eq_single k']
      · simp only [Pi.add_apply, Matrix.add_apply, W₀, ΔW, Matrix.of_apply, Pi.zero_apply,
          Matrix.zero_apply, zero_add]
        have hek : (e k).ofLp k' = 1 := by
          dsimp only [e, WithLp.ofLp_toLp]
          split_ifs with h
          · rfl
          · exact False.elim (h (Fin.ext rfl))
        rw [hek, mul_one]
        split_ifs with h1 h2 h2
        · rfl
        · exact False.elim (h2 ((hmem_nat k).mp h1))
        · exact False.elim (h1 ((hmem_nat k).mpr h2))
        · rfl
      · intro c _ hc
        have hec : (e k).ofLp c = 0 := by
          dsimp only [e, WithLp.ofLp_toLp]
          split_ifs with h
          · exact False.elim (hc (Fin.ext (congrArg Fin.val h)))
          · rfl
        rw [hec, mul_zero]
      · intro hk'; exact (hk' (Finset.mem_univ _)).elim
    have heval : ∀ k : Fin 1000, ffnEval 1 d (W₀ + ΔW) σ (e k) = if k ∈ S then y₁ else 0 := by
      intro k
      rw [ffnEval_def, ffnEvalUpTo_succ, ffnEvalUpTo_zero]
      change σ 0 (((W₀ + ΔW) 0).toEuclideanLin (e k)) = _
      rw [hlin_e k]
      split_ifs <;> ext r <;> simp [σ, y₁]
    have hloss_e : ∀ k : Fin 1000,
        ℓ (ffnEval 1 d (W₀ + ΔW) σ (e k)) y₁ = if k ∈ S then 0 else 1 := fun k ↦ by
      rw [heval k]
      split_ifs with hk
      · simp [ℓ]
      · have hy1 : ‖y₁‖ = 1 := by rw [fin1_norm_eq]; simp [y₁]
        simp [ℓ, hy1]
    have hemp : empiricalRisk ℓ (ffnEval 1 d (W₀ + ΔW) σ) N = 0 := by
      rw [empiricalRisk_def]
      have hsum : ∑ i : Fin 100, ℓ (ffnEval 1 d (W₀ + ΔW) σ (N i).1) (N i).2 = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by simp [← hj i, hloss_e (j i), S]
      rw [hsum, mul_zero]
    have htrue : 9 / 10 ≤ trueRisk ℓ (ffnEval 1 d (W₀ + ΔW) σ) ν := by
      rw [trueRisk_def]; dsimp only [ν]
      rw [integral_smul_measure, integral_sum_measure (integrable_sum_measure
          (fun _ ↦ integrable_dirac (by simp)) Summable.of_finite), tsum_fintype]
      simp_rw [integral_dirac, hloss_e]
      have hsum_eq : (∑ k : Fin 1000, if k ∈ S then (0 : ℝ) else 1) =
          ((Finset.univ \ S).card : ℝ) := by
        have hfilt : Finset.univ.filter (fun k : Fin 1000 ↦ k ∉ S) = Finset.univ \ S := by
          ext x; simp
        rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, hfilt,
          nsmul_eq_mul, mul_one]
      have hcard_ge : (900 : ℝ) ≤ ((Finset.univ \ S).card : ℝ) := by
        have hcd : 900 ≤ (Finset.univ \ S).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_fin]; omega
        exact_mod_cast hcd
      have htoReal : ((1000 : ℝ≥0∞)⁻¹).toReal = (1000 : ℝ)⁻¹ := by norm_num
      rw [smul_eq_mul, htoReal, hsum_eq]; linarith only [hcard_ge]
    have hge := hN.2 ΔW hΔW_bd
    rw [generalizationError_def, hemp, sub_zero] at hge
    linarith only [hge, htrue, hrhs_lt]
  have hE_zero : Pn.real E_good = 0 := by
    rw [measureReal_def, measure_mono_null hE_sub (ae_iff.mp hN_ae), ENNReal.toReal_zero]
  simp only [Nat.cast_ofNat, Nat.cast_one]
  change Pn.real E_good < 1 - 2 * (1 / 10)
  rw [hE_zero]; norm_num

/-- Joint non-vacuity of `pac_bayes_generalization_bound` and `pac_extension_bound` on an `L = 2`
nonlinear ReLU network (`σ _ u = WithLp.toLp 2 (fun j ↦ max 0 (u.ofLp j))`) with nonzero weights
`W₀ = ![2, 2]` and nonzero updates `ΔW = ![1, 1]`. -/
theorem pac_bayes_nonvacuous :
    ∃ (L n : ℕ) (d : Fin (L + 1) → ℕ)
      (𝒳 : Set (EuclideanSpace ℝ (Fin (d 0)))) (C C₂ L_L ε δ : ℝ)
      (σ : LayerActivations L d) (L_σ : Fin L → ℝ)
      (ℓ : EuclideanSpace ℝ (Fin (d (Fin.last L))) →
        EuclideanSpace ℝ (Fin (d (Fin.last L))) → ℝ)
      (ν : Measure (EuclideanSpace ℝ (Fin (d 0)) × EuclideanSpace ℝ (Fin (d (Fin.last L)))))
      (W₀ ΔW : LayerWeights L d) (A Q : Fin L → ℝ),
      L = 2 ∧ 0 < n ∧ (∀ i, 0 < d i) ∧ 1 ≤ C ∧ 1 ≤ C₂ ∧ 0 < ε ∧ 0 < δ ∧ δ < 1 / 2 ∧
      IsInputBounded C 𝒳 ∧ AreActivationsLipschitz L_σ σ ∧ L_σ = (fun _ ↦ 1) ∧
      (∀ i, σ i 0 = 0) ∧ (∀ i, ∃ u v, σ i (u + v) ≠ σ i u + σ i v) ∧
      (∀ i, W₀ i ≠ 0) ∧ (∀ i, ΔW i ≠ 0) ∧
      Measurable (Function.uncurry ℓ) ∧ IsLossLipschitz L_L ℓ ∧ L_L = 1 ∧
      IsLossBounded C₂ ℓ ∧ IsLossNonnegBounded C₂ ℓ ∧
      IsProbabilityMeasure ν ∧ (∀ᵐ p ∂ν, p.1 ∈ 𝒳) ∧
      (∀ i, 1 < A i ∧ Matrix.spectralNorm (W₀ i) ≤ A i) ∧
      (∀ i, 0 ≤ Q i ∧ ‖ΔW i‖ ≤ Q i) ∧
      (1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ ν).real
        {N | (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
          ∀ ΔW' : LayerWeights L d, (∀ i, ‖ΔW' i‖ ≤ Q i) →
            generalizationError ℓ (ffnEval L d (W₀ + ΔW') σ) ν N ≤
              ε + C₂ * Real.sqrt
                (((36 / ε ^ 2) * C ^ 2 * ((Finset.univ.sup d : ℕ) : ℝ) *
                    Real.log (4 * (L : ℝ) * ((Finset.univ.sup d : ℕ) : ℝ) * C₂) *
                    (∑ i : Fin L, (∏ j : Fin L, (A j + Q j)) / (A i + Q i)) ^ 2 *
                    (∑ i : Fin L, Q i ^ 2) +
                  3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ))}) ∧
      (1 - 2 * δ ≤ (Measure.pi fun _ : Fin n ↦ ν).real
        {N | (∀ i : Fin n, (N i).1 ∈ 𝒳) ∧
          generalizationError ℓ (ffnEval L d (W₀ + ΔW) σ) ν N ≤
            ε + C₂ * Real.sqrt ((3 * Real.log ((n : ℝ) / δ) + 8) / (n : ℝ)) +
              phiDeltaW C L_L W₀ ΔW L_σ σ}) := by
  let d : Fin 3 → ℕ := fun _ ↦ 1
  let 𝒳 : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let σ : LayerActivations 2 d := fun _ u ↦ WithLp.toLp 2 (fun j ↦ max 0 (u.ofLp j))
  let L_σ : Fin 2 → ℝ := fun _ ↦ 1
  let ℓ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun z y ↦ min 1 ‖z - y‖
  let x₁ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  let ν : Measure (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := Measure.dirac (x₁, 0)
  let W₀ : LayerWeights 2 d := fun _ ↦ (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let ΔW : LayerWeights 2 d := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let A : Fin 2 → ℝ := fun _ ↦ 2
  let Q : Fin 2 → ℝ := fun _ ↦ 1
  have hσ_lip : AreActivationsLipschitz L_σ σ := by
    rw [areActivationsLipschitz_iff]
    refine fun i ↦ ⟨by norm_num [L_σ], fun u v ↦ ?_⟩
    rw [fin1_norm_eq, fin1_norm_eq]
    simpa [L_σ, σ, max_comm] using abs_max_sub_max_le_abs (u.ofLp 0) (v.ofLp 0) (0 : ℝ)
  have hσ_nl : ∀ i : Fin 2, ∃ u v, σ i (u + v) ≠ σ i u + σ i v := fun i ↦ by
    refine ⟨x₁, -x₁, fun h ↦ ?_⟩
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w.ofLp 0) h
    simp [σ, x₁] at h0
  have hx₁ : x₁ ∈ 𝒳 := by simp [𝒳, Metric.mem_closedBall, dist_zero_right, fin1_norm_eq, x₁]
  have hν𝒳 : ∀ᵐ p ∂ν, p.1 ∈ 𝒳 := by rw [ae_dirac_eq, Filter.eventually_pure]; exact hx₁
  have hW₀_ne : ∀ i : Fin 2, W₀ i ≠ 0 := fun i h ↦ by
    have := congrArg (· 0 0) h; norm_num [W₀] at this
  have hΔW_ne : ∀ i : Fin 2, ΔW i ≠ 0 := fun i h ↦ by
    have := congrArg (· 0 0) h; norm_num [ΔW] at this
  have hA : ∀ i : Fin 2, 1 < A i ∧ Matrix.spectralNorm (W₀ i) ≤ A i :=
    fun _ ↦ ⟨by norm_num, fin1_spectralNorm_two⟩
  have hQ : ∀ i : Fin 2, 0 ≤ Q i := fun _ ↦ by norm_num [Q]
  refine ⟨2, 1, d, 𝒳, 1, 1, 1, 1 / 2, 1 / 4, σ, L_σ, ℓ, ν, W₀, ΔW, A, Q,
    rfl, by omega, fun _ ↦ by norm_num [d], by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, isInputBounded_unitBall, hσ_lip, rfl, fun _ ↦ by ext j; simp [σ], hσ_nl,
    hW₀_ne, hΔW_ne, measurable_min_norm, isLossLipschitz_min_norm, rfl,
    isLossBounded_min_norm (by norm_num), isLossNonnegBounded_min_norm (by norm_num),
    inferInstance, hν𝒳, hA,
    fun _ ↦ ⟨by norm_num [Q], by dsimp only [ΔW, Q]; exact fin1_frobeniusNorm_one.le⟩,
    ?_, ?_⟩
  · exact pac_bayes_generalization_bound (by omega) (by omega) (fun _ ↦ by norm_num [d])
      (by norm_num) (by norm_num) (by norm_num) ⟨by norm_num, by norm_num⟩ hσ_lip
      (fun _ ↦ by ext j; simp [σ]) measurable_min_norm isLossLipschitz_min_norm
      (isLossNonnegBounded_min_norm (by norm_num)) hν𝒳 isInputBounded_unitBall hA hQ
  · exact pac_extension_bound (by omega) (by norm_num) ⟨by norm_num, by norm_num⟩ hσ_lip
      measurable_min_norm isLossLipschitz_min_norm
      (isLossNonnegBounded_min_norm (by norm_num)) hν𝒳 isInputBounded_unitBall

end LiteralCounterexamplesAndNonVacuity

end Papers.arxiv_2606_13767
