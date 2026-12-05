module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassine Maziane, Ammar Mahran, Artavazd
   Maranjyan, Peter Richtárik, "LOSCAR-SGD: Local SGD with Communication-Computation Overlap and
   Delay-Corrected Sparse Model Averaging", arXiv:2605.20866 (v1),
   https://arxiv.org/abs/2605.20866. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_20866.WithinRound
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Independence.CondExp

/-!
# Expected Disagreement Recursion and Accumulated Disagreement Bound for LOSCAR-SGD

Formalizes the disagreement recursion constants (`disagreementDecay`, `preCommCoeff`,
`overlapCoeff`), the one-round expected disagreement recursion, and the
accumulated disagreement bound under constant stepsizes and synchronized initialization for
LOSCAR-SGD (`arXiv:2605.20866v1`, Appendix A.5).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Disagreement coefficients**: `disagreementDecay`, `preCommCoeff`, `overlapCoeff`, along with
  `_def` identities and nonnegativity/positivity lemmas.
- **Disagreement recursion (`lem:edr`)**: `xRound_succ_sub_xAvg_succ_eq`,
  `condExp_disagreementX_succ_yzRoundSigma_eq`, `condExp_disagreementX_succ_xyzRoundSigma_eq`,
  `complement_disagreementZ_add_sparsity_disagreementV_le`, `condExp_disagreementX_succ_le`,
  `integral_disagreementX_succ_le`.
- **Accumulated disagreement (`cor:sum_disagreement`)**: `integral_disagreementX_zero`,
  `integral_disagreementX_le_geometric`, `integral_disagreementX_le`,
  `sum_integral_disagreementX_le`.

## Source correspondence

Anchored to `draft.tex` (`arXiv:2605.20866v1`, Appendix A.5):
- `\label{lem:edr}`, `\label{eq:delay-corrected-disagreement-recursion}`.
- `\label{cor:sum_disagreement}`,
  `\label{eq:sum_disagreement_corrected_delay}`.

## Formalization Notes

None in this module (see `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_20866

/-! ### Disagreement recursion constants -/

section Constants

/-- Contraction factor $c = q (1 + \alpha) (1 + \beta)$ in the disagreement recursion. -/
def disagreementDecay (d K : ℕ) (α β : ℝ) : ℝ :=
  complementFraction d K * (1 + α) * (1 + β)

theorem disagreementDecay_def (d K : ℕ) (α β : ℝ) :
    disagreementDecay d K α β = complementFraction d K * (1 + α) * (1 + β) := by
  rw [disagreementDecay]

/-- Coefficient $B = q (1 + \beta) (1 + \alpha^{-1})$ multiplying $S_N$ in the disagreement
recursion. -/
def preCommCoeff (d K : ℕ) (α β : ℝ) : ℝ :=
  complementFraction d K * (1 + β) * (1 + α⁻¹)

theorem preCommCoeff_def (d K : ℕ) (α β : ℝ) :
    preCommCoeff d K α β = complementFraction d K * (1 + β) * (1 + α⁻¹) := by
  rw [preCommCoeff]

/-- Coefficient $D = 1 + q / \beta$ multiplying $S_Q$ in the disagreement recursion. -/
def overlapCoeff (d K : ℕ) (β : ℝ) : ℝ :=
  1 + complementFraction d K / β

theorem overlapCoeff_def (d K : ℕ) (β : ℝ) :
    overlapCoeff d K β = 1 + complementFraction d K / β := by
  rw [overlapCoeff]

theorem disagreementDecay_nonneg {d K : ℕ} {α β : ℝ} (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (hα : 0 < α) (hβ : 0 < β) : 0 ≤ disagreementDecay d K α β := by
  rw [disagreementDecay_def]
  have hq := complementFraction_nonneg hK_pos hKd
  positivity

theorem preCommCoeff_nonneg {d K : ℕ} {α β : ℝ} (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (hα : 0 < α) (hβ : 0 < β) : 0 ≤ preCommCoeff d K α β := by
  rw [preCommCoeff_def]
  have hq := complementFraction_nonneg hK_pos hKd
  positivity

theorem overlapCoeff_pos {d K : ℕ} {β : ℝ} (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hβ : 0 < β) :
    0 < overlapCoeff d K β := by
  rw [overlapCoeff_def]
  have hq := complementFraction_nonneg hK_pos hKd
  positivity

theorem overlapCoeff_nonneg {d K : ℕ} {β : ℝ} (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hβ : 0 < β) :
    0 ≤ overlapCoeff d K β :=
  (overlapCoeff_pos hK_pos hKd hβ).le

end Constants

/-! ### Private algebraic and measurability helpers -/

section Helpers

private lemma maskProj_neg {d : ℕ} (S : Finset (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    maskProj S (-x) = -maskProj S x := by
  simpa only [neg_one_smul] using maskProj_smul S (-1) x

private lemma two_inner_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (a b : E) :
    2 * ⟪a, b⟫ ≤ ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2 := by
  have hsq : 0 ≤ ‖ε • a - b‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hε.le, real_inner_smul_left] at hsq
  have hprod : 0 ≤ ε * (ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2 - 2 * ⟪a, b⟫) := by
    have hε_ne : ε ≠ 0 := hε.ne'
    calc
      0 ≤ (ε * ‖a‖) ^ 2 - 2 * (ε * ⟪a, b⟫) + ‖b‖ ^ 2 := hsq
      _ = ε * (ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2 - 2 * ⟪a, b⟫) := by
        field_simp [hε_ne]
        ring
  have hnonneg : 0 ≤ ε * ‖a‖ ^ 2 + ε⁻¹ * ‖b‖ ^ 2 - 2 * ⟪a, b⟫ :=
    nonneg_of_mul_nonneg_right hprod hε
  linarith

private lemma norm_add_sq_le_young {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ε : ℝ} (hε : 0 < ε) (a b : E) :
    ‖a + b‖ ^ 2 ≤ (1 + ε) * ‖a‖ ^ 2 + (1 + ε⁻¹) * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]
  linarith [two_inner_le_young hε a b]

private lemma measurable_workerAvg {n d : ℕ} :
    Measurable (workerAvg (n := n) (d := d)) := by
  rw [show (workerAvg (n := n) (d := d)) = fun v ↦ ((n : ℝ))⁻¹ • ∑ i : Fin n, v i from
    funext fun v ↦ workerAvg_def v]
  exact (Finset.measurable_sum (Finset.univ : Finset (Fin n))
    fun i _ ↦ (measurable_pi_apply i :
      Measurable fun v : Fin n → EuclideanSpace ℝ (Fin d) ↦ v i)).const_smul (((n : ℝ))⁻¹)

private def maskMergeDisagreement (n d : ℕ) :
    ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
      Finset (Fin d) → ℝ :=
  fun p ↦ ∑ i : Fin n,
    ‖((p.1.1 i - workerAvg p.1.1) - maskProj p.2 (p.1.1 i - workerAvg p.1.1)) +
      ((p.1.2 i - p.1.1 i) - workerAvg (fun j ↦ p.1.2 j - p.1.1 j))‖ ^ 2

private lemma stronglyMeasurable_maskMergeDisagreement (n d : ℕ) :
    StronglyMeasurable (maskMergeDisagreement n d) := by
  have hy : Measurable (fun p :
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
        Finset (Fin d) ↦ p.1.1) := measurable_fst.comp measurable_fst
  have hz : Measurable (fun p :
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
        Finset (Fin d) ↦ p.1.2) := measurable_snd.comp measurable_fst
  have hmask : Measurable (fun p :
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
        Finset (Fin d) ↦ p.2) := measurable_snd
  have hyAvg := measurable_workerAvg.comp hy
  have hdiff : Measurable (fun p :
      ((Fin n → EuclideanSpace ℝ (Fin d)) × (Fin n → EuclideanSpace ℝ (Fin d))) ×
        Finset (Fin d) ↦ fun j : Fin n ↦ p.1.2 j - p.1.1 j) :=
    measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp hz).sub ((measurable_pi_apply j).comp hy)
  have hvAvg := measurable_workerAvg.comp hdiff
  refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).stronglyMeasurable
  have ha := ((measurable_pi_apply i).comp hy).sub hyAvg
  have hb := ((measurable_pi_apply i).comp hdiff).sub hvAvg
  have hproj := (measurable_uncurry_maskProj d).comp (hmask.prodMk ha)
  exact (((ha.sub hproj).add hb).norm.pow_const 2)

private lemma integral_maskMergeDisagreement {n d K : ℕ} (hK_pos : 1 ≤ K) (hKd : K ≤ d)
    (y z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∫ mask, maskMergeDisagreement n d ((y, z), mask)
        ∂(Optimization.randKMeasure (Fin d) (k := K) (by simpa using hKd)) =
      complementFraction d K * disagreementVec z +
        sparsityFraction d K * disagreementVec (fun j ↦ z j - y j) := by
  set μ := Optimization.randKMeasure (Fin d) (k := K) (by simpa using hKd)
  have hsum :
      ∫ mask, maskMergeDisagreement n d ((y, z), mask) ∂μ =
        ∑ i : Fin n, ∫ mask,
          ‖((y i - workerAvg y) - maskProj mask (y i - workerAvg y)) +
            ((z i - y i) - workerAvg (fun j ↦ z j - y j))‖ ^ 2 ∂μ := by
    simp only [maskMergeDisagreement]
    exact MeasureTheory.integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
  rw [hsum]
  have hterm : ∀ i : Fin n,
      (∫ mask,
        ‖((y i - workerAvg y) - maskProj mask (y i - workerAvg y)) +
          ((z i - y i) - workerAvg (fun j ↦ z j - y j))‖ ^ 2 ∂μ) =
        complementFraction d K * ‖z i - workerAvg z‖ ^ 2 +
          sparsityFraction d K * ‖(z i - y i) - workerAvg (fun j ↦ z j - y j)‖ ^ 2 := by
    intro i
    set a := y i - workerAvg y
    set b := (z i - y i) - workerAvg (fun j ↦ z j - y j)
    rw [integral_norm_sub_maskProj_add_sq hK_pos hKd a b]
    have hab : a + b = z i - workerAvg z := by
      dsimp only [a, b]
      rw [workerAvg_sub]
      abel
    have hnorm_ab : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2 := norm_add_sq_real a b
    have hpq : sparsityFraction d K + complementFraction d K = 1 :=
      sparsityFraction_add_complementFraction d K
    rw [← hab, hnorm_ab]
    calc
      complementFraction d K * ‖a‖ ^ 2 + 2 * complementFraction d K * ⟪a, b⟫ + ‖b‖ ^ 2
          = complementFraction d K * ‖a‖ ^ 2 + 2 * complementFraction d K * ⟪a, b⟫ +
              (sparsityFraction d K + complementFraction d K) * ‖b‖ ^ 2 := by
        rw [hpq, one_mul]
      _ = complementFraction d K * (‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2) +
            sparsityFraction d K * ‖b‖ ^ 2 := by
        ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← disagreementVec_def]

end Helpers

/-! ### Disagreement recursion -/

section DisagreementRecursion

/-- Exact coordinate decomposition of the post-merge centering error:
$x_i^{r+1} - \bar x^{r+1} = (I - \mathrm{Proj}_{S_r})(y_i^r - \bar y^r) + (v_i^r - \bar v^r)$. -/
theorem xRound_succ_sub_xAvg_succ_eq {Ω Ξ : Type*} {n d : ℕ} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) (i : Fin n) :
    xRound τWorker M ζ g ξ S η xInit (r + 1) ω i -
        xAvg τWorker M ζ g ξ S η xInit (r + 1) ω =
      ((yRound τWorker M ζ g ξ S η xInit r ω i - yAvg τWorker M ζ g ξ S η xInit r ω) -
        maskProj (S r ω)
          (yRound τWorker M ζ g ξ S η xInit r ω i - yAvg τWorker M ζ g ξ S η xInit r ω)) +
        (vDrift τWorker M ζ g ξ S η xInit r ω i - vAvg τWorker M ζ g ξ S η xInit r ω) := by
  rw [xRound_succ, xAvg_succ_eq_zAvg, delayCorrectedMerge_serverMessage_eq, ← yAvg_def]
  have hv_avg :
      vAvg τWorker M ζ g ξ S η xInit r ω =
        zAvg τWorker M ζ g ξ S η xInit r ω - yAvg τWorker M ζ g ξ S η xInit r ω := by
    rw [vAvg_def, zAvg_def, yAvg_def, ← workerAvg_sub]
    congr 1
    funext j
    exact vDrift_apply _ _ _ _ _ _ _ _ _ _ j
  have hv_i :
      vDrift τWorker M ζ g ξ S η xInit r ω i =
        zRound τWorker M ζ g ξ S η xInit r ω i - yRound τWorker M ζ g ξ S η xInit r ω i :=
    vDrift_apply _ _ _ _ _ _ _ _ _ _ i
  have hmask :
      maskProj (S r ω)
          (yAvg τWorker M ζ g ξ S η xInit r ω - yRound τWorker M ζ g ξ S η xInit r ω i) =
        -maskProj (S r ω)
          (yRound τWorker M ζ g ξ S η xInit r ω i - yAvg τWorker M ζ g ξ S η xInit r ω) := by
    rw [← neg_sub (yRound τWorker M ζ g ξ S η xInit r ω i) (yAvg τWorker M ζ g ξ S η xInit r ω),
      maskProj_neg]
  rw [hv_avg, hv_i, hmask]
  abel

private lemma condExp_disagreementX_succ_eq_of_indep {Ω Ξ : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ] {n d K : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hmask : IsRandKMaskSeq P hKd S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ)
    (hm : m ≤ mΩ) (hyz : yzRoundSigma τWorker M ζ g ξ S η xInit r ≤ m)
    (hind : Indep (MeasurableSpace.comap (S r) inferInstance) m P) :
    P[disagreementX τWorker M ζ g ξ S η xInit (r + 1) | m] =ᵐ[P]
      fun ω ↦ complementFraction d K * disagreementZ τWorker M ζ g ξ S η xInit r ω +
        sparsityFraction d K * disagreementV τWorker M ζ g ξ S η xInit r ω := by
  have heq :
      disagreementX τWorker M ζ g ξ S η xInit (r + 1) =
        fun ω ↦ maskMergeDisagreement n d
          ((yRound τWorker M ζ g ξ S η xInit r ω, zRound τWorker M ζ g ξ S η xInit r ω),
            S r ω) := by
    funext ω
    rw [disagreementX_def, disagreementVec_def, ← xAvg_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [xRound_succ_sub_xAvg_succ_eq]
    simp only [yAvg_def, vAvg_def]
    have hv : (fun j ↦ zRound τWorker M ζ g ξ S η xInit r ω j -
        yRound τWorker M ζ g ξ S η xInit r ω j) = vDrift τWorker M ζ g ξ S η xInit r ω := by
      funext j
      exact (vDrift_apply _ _ _ _ _ _ _ _ _ _ j).symm
    rw [hv, vDrift_apply]
  have hyz_meas :
      Measurable[m] (fun ω ↦
        (yRound τWorker M ζ g ξ S η xInit r ω, zRound τWorker M ζ g ξ S η xInit r ω)) := by
    refine Measurable.mono ?_ hyz le_rfl
    rw [yzRoundSigma_def, measurable_iff_comap_le]
  have hS_meas : Measurable (S r) := (areSamplesAndMasksIndep_iff.mp hindep).2.1 r
  have hint :
      Integrable (fun ω ↦ maskMergeDisagreement n d
        ((yRound τWorker M ζ g ξ S η xInit r ω, zRound τWorker M ζ g ξ S η xInit r ω),
          S r ω)) P := by
    rw [← heq]
    exact integrable_disagreementX hindep hbdd τWorker M ζ η xInit (r + 1)
  rw [heq]
  have hcond := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hm hyz_meas hS_meas hind (stronglyMeasurable_maskMergeDisagreement n d) hint
  refine hcond.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [(isRandKMaskSeq_iff.mp hmask).2 r, integral_maskMergeDisagreement hK_pos hKd,
    disagreementZ_def, disagreementV_def]
  have hv : (fun j ↦ zRound τWorker M ζ g ξ S η xInit r ω j -
      yRound τWorker M ζ g ξ S η xInit r ω j) = vDrift τWorker M ζ g ξ S η xInit r ω :=
    funext fun j ↦ (vDrift_apply _ _ _ _ _ _ _ _ _ _ j).symm
  rw [hv]

/-- Exact conditional expectation of post-merge disagreement given round-$r$ pre-communication
and post-overlap models:
$\mathbb{E}[X^{r+1} \mid \{y_i^r, z_i^r\}_{i=1}^n] = q Z^r + p V^r$ almost surely. -/
theorem condExp_disagreementX_succ_yzRoundSigma_eq {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hmask : IsRandKMaskSeq P hKd S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[disagreementX τWorker M ζ g ξ S η xInit (r + 1) |
        yzRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
      fun ω ↦ complementFraction d K * disagreementZ τWorker M ζ g ξ S η xInit r ω +
        sparsityFraction d K * disagreementV τWorker M ζ g ξ S η xInit r ω := by
  have hg_m := (hasBoundedSecondMoment_iff.mp hbdd).2.1
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  exact condExp_disagreementX_succ_eq_of_indep hK_pos hKd hindep hmask hbdd τWorker M ζ η xInit r
    (yzRoundSigma_le τWorker M ζ hg_m hξ_m hS_m η xInit r) le_rfl
    (indep_mask_yzRoundSigma hg_m hindep τWorker M ζ η xInit r)

/-- Exact conditional expectation of post-merge disagreement given the joint round-$r$
$\sigma$-algebra $\sigma(\{x_i^r, y_i^r, z_i^r\}_{i=1}^n)$:
$\mathbb{E}[X^{r+1} \mid \{x_i^r, y_i^r, z_i^r\}_{i=1}^n] = q Z^r + p V^r$ almost surely. -/
theorem condExp_disagreementX_succ_xyzRoundSigma_eq {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G : ℝ}
    (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hmask : IsRandKMaskSeq P hKd S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[disagreementX τWorker M ζ g ξ S η xInit (r + 1) |
        xyzRoundSigma τWorker M ζ g ξ S η xInit r] =ᵐ[P]
      fun ω ↦ complementFraction d K * disagreementZ τWorker M ζ g ξ S η xInit r ω +
        sparsityFraction d K * disagreementV τWorker M ζ g ξ S η xInit r ω := by
  have hg_m := (hasBoundedSecondMoment_iff.mp hbdd).2.1
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  exact condExp_disagreementX_succ_eq_of_indep hK_pos hKd hindep hmask hbdd τWorker M ζ η xInit r
    (xyzRoundSigma_le τWorker M ζ hg_m hξ_m hS_m η xInit r)
    (yzRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r)
    (indep_mask_xyzRoundSigma hg_m hindep τWorker M ζ η xInit r)

/-- Pointwise Young inequality bounding $q Z^r + p V^r$ in terms of $X^r$, $U^r$, and $V^r$. -/
theorem complement_disagreementZ_add_sparsity_disagreementV_le {Ω Ξ : Type*} {n d K : ℕ}
    {α β : ℝ} (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) (ω : Ω) :
    complementFraction d K * disagreementZ τWorker M ζ g ξ S η xInit r ω +
        sparsityFraction d K * disagreementV τWorker M ζ g ξ S η xInit r ω ≤
      disagreementDecay d K α β * disagreementX τWorker M ζ g ξ S η xInit r ω +
        preCommCoeff d K α β * disagreementU τWorker M ζ g ξ S η xInit r ω +
        overlapCoeff d K β * disagreementV τWorker M ζ g ξ S η xInit r ω := by
  have hq : 0 ≤ complementFraction d K := complementFraction_nonneg hK_pos hKd
  have hpq : sparsityFraction d K + complementFraction d K = 1 :=
    sparsityFraction_add_complementFraction d K
  have hZV_term : ∀ i : Fin n,
      complementFraction d K * ‖zRound τWorker M ζ g ξ S η xInit r ω i -
          zAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 +
        sparsityFraction d K * ‖vDrift τWorker M ζ g ξ S η xInit r ω i -
          vAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 ≤
      complementFraction d K * (1 + β) * ‖yRound τWorker M ζ g ξ S η xInit r ω i -
          yAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 +
        overlapCoeff d K β * ‖vDrift τWorker M ζ g ξ S η xInit r ω i -
          vAvg τWorker M ζ g ξ S η xInit r ω‖ ^ 2 := by
    intro i
    set a := yRound τWorker M ζ g ξ S η xInit r ω i - yAvg τWorker M ζ g ξ S η xInit r ω
    set b := vDrift τWorker M ζ g ξ S η xInit r ω i - vAvg τWorker M ζ g ξ S η xInit r ω
    have hz_eq :
        zRound τWorker M ζ g ξ S η xInit r ω i - zAvg τWorker M ζ g ξ S η xInit r ω = a + b := by
      dsimp only [a, b]
      have hv_eq : vDrift τWorker M ζ g ξ S η xInit r ω =
          fun j ↦ zRound τWorker M ζ g ξ S η xInit r ω j -
            yRound τWorker M ζ g ξ S η xInit r ω j :=
        funext fun j ↦ vDrift_apply _ _ _ _ _ _ _ _ _ _ j
      rw [vDrift_apply, vAvg_def, hv_eq, workerAvg_sub, zAvg_def, yAvg_def]
      abel
    rw [hz_eq, norm_add_sq_real a b]
    have hyoung := mul_le_mul_of_nonneg_left (two_inner_le_young hβ a b) hq
    have hcoeff : complementFraction d K * β⁻¹ = complementFraction d K / β := div_eq_mul_inv _ _
    rw [overlapCoeff_def]
    linarith [mul_add (complementFraction d K) (β * ‖a‖ ^ 2) (β⁻¹ * ‖b‖ ^ 2),
      show complementFraction d K * ‖a‖ ^ 2 + 2 * complementFraction d K * ⟪a, b⟫ +
          (complementFraction d K + sparsityFraction d K) * ‖b‖ ^ 2 =
          complementFraction d K * (‖a‖ ^ 2 + 2 * ⟪a, b⟫ + ‖b‖ ^ 2) +
            sparsityFraction d K * ‖b‖ ^ 2 by ring,
      show (complementFraction d K + sparsityFraction d K) * ‖b‖ ^ 2 = 1 * ‖b‖ ^ 2 by
        rw [add_comm, hpq],
      show complementFraction d K * (β * ‖a‖ ^ 2 + β⁻¹ * ‖b‖ ^ 2) =
          complementFraction d K * β * ‖a‖ ^ 2 + complementFraction d K / β * ‖b‖ ^ 2 by
        rw [mul_add, ← mul_assoc, ← mul_assoc, hcoeff]]
  have hZV :
      complementFraction d K * disagreementZ τWorker M ζ g ξ S η xInit r ω +
          sparsityFraction d K * disagreementV τWorker M ζ g ξ S η xInit r ω ≤
        complementFraction d K * (1 + β) * disagreementY τWorker M ζ g ξ S η xInit r ω +
          overlapCoeff d K β * disagreementV τWorker M ζ g ξ S η xInit r ω := by
    rw [disagreementZ_def, disagreementV_def, disagreementY_def, disagreementVec_def,
      disagreementVec_def, disagreementVec_def, ← zAvg_def, ← vAvg_def, ← yAvg_def,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hZV_term i
  have hY :
      disagreementY τWorker M ζ g ξ S η xInit r ω ≤
        (1 + α) * disagreementX τWorker M ζ g ξ S η xInit r ω +
          (1 + α⁻¹) * disagreementU τWorker M ζ g ξ S η xInit r ω := by
    rw [disagreementY_def, disagreementX_def, disagreementU_def, disagreementVec_def,
      disagreementVec_def, disagreementVec_def, ← yAvg_def, ← xAvg_def, ← uAvg_def,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hy_eq :
        yRound τWorker M ζ g ξ S η xInit r ω i - yAvg τWorker M ζ g ξ S η xInit r ω =
          (xRound τWorker M ζ g ξ S η xInit r ω i - xAvg τWorker M ζ g ξ S η xInit r ω) +
            (uDrift τWorker M ζ g ξ S η xInit r ω i - uAvg τWorker M ζ g ξ S η xInit r ω) := by
      have hu_eq : uDrift τWorker M ζ g ξ S η xInit r ω =
          fun j ↦ yRound τWorker M ζ g ξ S η xInit r ω j -
            xRound τWorker M ζ g ξ S η xInit r ω j :=
        funext fun j ↦ uDrift_apply _ _ _ _ _ _ _ _ _ _ j
      rw [uDrift_apply, uAvg_def, hu_eq, workerAvg_sub, yAvg_def, xAvg_def]
      abel
    rw [hy_eq]
    exact norm_add_sq_le_young hα _ _
  have hqb_nn : 0 ≤ complementFraction d K * (1 + β) := mul_nonneg hq (by linarith)
  have hscaled := mul_le_mul_of_nonneg_left hY hqb_nn
  rw [disagreementDecay_def, preCommCoeff_def]
  linarith

/-- One-round conditional expected disagreement recursion given round-start models
$\{x_i^r\}_{i=1}^n$:
$\mathbb{E}[X^{r+1} \mid \{x_i^r\}_{i=1}^n] \le c X^r + \eta_r^2 G^2 (B S_N + D S_Q)$
almost surely. -/
theorem condExp_disagreementX_succ_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G α β : ℝ}
    (hn : 1 ≤ n) (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (hindep : AreSamplesAndMasksIndep P ξ S) (hmask : IsRandKMaskSeq P hKd S)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    P[disagreementX τWorker M ζ g ξ S η xInit (r + 1) |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
      fun ω ↦ disagreementDecay d K α β * disagreementX τWorker M ζ g ξ S η xInit r ω +
        (η r) ^ 2 * G ^ 2 *
          (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
            overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) := by
  have hg_m := (hasBoundedSecondMoment_iff.mp hbdd).2.1
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  have h𝒳_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ hg_m hξ_m hS_m η xInit r
  have h𝒵_le : xyzRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xyzRoundSigma_le τWorker M ζ hg_m hξ_m hS_m η xInit r
  let c := disagreementDecay d K α β
  let B := preCommCoeff d K α β
  let D := overlapCoeff d K β
  let Xr := disagreementX τWorker M ζ g ξ S η xInit r
  let Ur := disagreementU τWorker M ζ g ξ S η xInit r
  let Vr := disagreementV τWorker M ζ g ξ S η xInit r
  have hX_int : Integrable Xr P := integrable_disagreementX hindep hbdd τWorker M ζ η xInit r
  have hU_int : Integrable Ur P := integrable_disagreementU hindep hbdd τWorker M ζ η xInit r
  have hV_int : Integrable Vr P := integrable_disagreementV hindep hbdd τWorker M ζ η xInit r
  have hrhs_int : Integrable ((c • Xr + B • Ur) + D • Vr) P :=
    ((hX_int.smul c).add (hU_int.smul B)).add (hV_int.smul D)
  have hxyz_le :
      P[disagreementX τWorker M ζ g ξ S η xInit (r + 1) |
          xyzRoundSigma τWorker M ζ g ξ S η xInit r] ≤ᵐ[P]
        (c • Xr + B • Ur) + D • Vr := by
    refine (condExp_disagreementX_succ_xyzRoundSigma_eq hK_pos hKd hindep hmask hbdd
      τWorker M ζ η xInit r).le.trans (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact complement_disagreementZ_add_sparsity_disagreementV_le hK_pos hKd hα hβ
      τWorker M ζ g ξ S η xInit r ω
  have htower := condExp_condExp_of_le (μ := P)
    (f := disagreementX τWorker M ζ g ξ S η xInit (r + 1))
    (xRoundSigma_le_xyzRoundSigma τWorker M ζ g ξ S η xInit r) h𝒵_le
  have hmono := condExp_mono (m := xRoundSigma τWorker M ζ g ξ S η xInit r)
    integrable_condExp hrhs_int hxyz_le
  have hce_add1 := condExp_add ((hX_int.smul c).add (hU_int.smul B))
    (hV_int.smul D) (xRoundSigma τWorker M ζ g ξ S η xInit r)
  have hce_add2 := condExp_add (hX_int.smul c) (hU_int.smul B)
    (xRoundSigma τWorker M ζ g ξ S η xInit r)
  have hce_c := condExp_smul (m₀ := mΩ) (μ := P) c Xr (xRoundSigma τWorker M ζ g ξ S η xInit r)
  have hce_B := condExp_smul (m₀ := mΩ) (μ := P) B Ur (xRoundSigma τWorker M ζ g ξ S η xInit r)
  have hce_D := condExp_smul (m₀ := mΩ) (μ := P) D Vr (xRoundSigma τWorker M ζ g ξ S η xInit r)
  have hce_X : P[Xr | xRoundSigma τWorker M ζ g ξ S η xInit r] = Xr :=
    condExp_of_stronglyMeasurable h𝒳_le
      (stronglyMeasurable_disagreementX_xRoundSigma τWorker M ζ g ξ S η xInit r) hX_int
  have hU_le := condExp_disagreementU_le hn hindep hbdd τWorker M ζ η xInit r
  have hV_le := condExp_disagreementV_le hn hindep hbdd τWorker M ζ η xInit r
  have hB_nn : 0 ≤ B := preCommCoeff_nonneg hK_pos hKd hα hβ
  have hD_nn : 0 ≤ D := overlapCoeff_nonneg hK_pos hKd hβ
  filter_upwards [htower, hmono, hce_add1, hce_add2, hce_c, hce_B, hce_D, hU_le, hV_le] with
    ω ht hm ha1 ha2 hc_eq hB_eq hD_eq hU hV
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha1 ha2 hc_eq hB_eq hD_eq ⊢
  rw [← ht]
  have hlin :
      P[(c • Xr + B • Ur) + D • Vr |
          xRoundSigma τWorker M ζ g ξ S η xInit r] ω =
        c * Xr ω + B * P[Ur | xRoundSigma τWorker M ζ g ξ S η xInit r] ω +
          D * P[Vr | xRoundSigma τWorker M ζ g ξ S η xInit r] ω := by
    rw [ha1, ha2, hc_eq, hB_eq, hD_eq, hce_X]
  calc
    P[P[disagreementX τWorker M ζ g ξ S η xInit (r + 1) |
          xyzRoundSigma τWorker M ζ g ξ S η xInit r] |
        xRoundSigma τWorker M ζ g ξ S η xInit r] ω
        ≤ P[(c • Xr + B • Ur) + D • Vr |
            xRoundSigma τWorker M ζ g ξ S η xInit r] ω := hm
    _ = c * Xr ω + B * P[Ur | xRoundSigma τWorker M ζ g ξ S η xInit r] ω +
          D * P[Vr | xRoundSigma τWorker M ζ g ξ S η xInit r] ω := hlin
    _ ≤ c * Xr ω + B * ((η r) ^ 2 * G ^ 2 * sumSqSteps (preCommSteps τWorker M)) +
          D * ((η r) ^ 2 * G ^ 2 * sumSqSteps (overlapSteps τWorker ζ)) := by
      gcongr
    _ = c * Xr ω + (η r) ^ 2 * G ^ 2 *
          (B * sumSqSteps (preCommSteps τWorker M) +
            D * sumSqSteps (overlapSteps τWorker ζ)) := by
      ring

/-- Full expectation recursion for round-start disagreement:
$\mathbb{E}[X^{r+1}] \le c \mathbb{E}[X^r] + \eta_r^2 G^2 (B S_N + D S_Q)$. -/
theorem integral_disagreementX_succ_le {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G α β : ℝ}
    (hn : 1 ≤ n) (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (hindep : AreSamplesAndMasksIndep P ξ S) (hmask : IsRandKMaskSeq P hKd S)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ) (η : ℕ → ℝ)
    (xInit : Fin n → EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ∫ ω, disagreementX τWorker M ζ g ξ S η xInit (r + 1) ω ∂P ≤
      disagreementDecay d K α β * ∫ ω, disagreementX τWorker M ζ g ξ S η xInit r ω ∂P +
        (η r) ^ 2 * G ^ 2 *
          (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
            overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) := by
  have hg_m := (hasBoundedSecondMoment_iff.mp hbdd).2.1
  have hξ_m := (areSamplesAndMasksIndep_iff.mp hindep).1
  have hS_m := (areSamplesAndMasksIndep_iff.mp hindep).2.1
  have h𝒳_le : xRoundSigma τWorker M ζ g ξ S η xInit r ≤ mΩ :=
    xRoundSigma_le τWorker M ζ hg_m hξ_m hS_m η xInit r
  let C := (η r) ^ 2 * G ^ 2 *
    (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
      overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ))
  have hX_int : Integrable (disagreementX τWorker M ζ g ξ S η xInit r) P :=
    integrable_disagreementX hindep hbdd τWorker M ζ η xInit r
  have hrhs_int : Integrable
      (fun ω ↦ disagreementDecay d K α β * disagreementX τWorker M ζ g ξ S η xInit r ω + C) P :=
    (hX_int.const_mul _).add (integrable_const C)
  have hmono := integral_mono_ae integrable_condExp hrhs_int
    (condExp_disagreementX_succ_le hn hK_pos hKd hα hβ hindep hmask hbdd τWorker M ζ η xInit r)
  rw [integral_condExp h𝒳_le,
    integral_add (hX_int.const_mul _) (integrable_const C),
    integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul] at hmono
  exact hmono

end DisagreementRecursion

/-! ### Accumulated disagreement bound -/

section AccumulatedDisagreement

/-- With synchronized initialization $x_i^0 = x^0$, initial expected disagreement vanishes:
$\mathbb{E}[X^0] = 0$. -/
theorem integral_disagreementX_zero {Ω Ξ : Type*} [MeasurableSpace Ω] {n d : ℕ}
    {P : Measure Ω} (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Fin n → ℕ → Ω → Ξ) (S : ℕ → Ω → Finset (Fin d)) (η : ℕ → ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, disagreementX τWorker M ζ g ξ S η (fun _ ↦ x0) 0 ω ∂P = 0 := by
  have hzero : ∀ ω, disagreementX τWorker M ζ g ξ S η (fun _ ↦ x0) 0 ω = 0 := by
    intro ω
    rw [disagreementX_def, xRound_zero]
    by_cases hn : 1 ≤ n
    · exact disagreementVec_const hn x0
    · have hn0 : n = 0 := by omega
      subst hn0
      simp [disagreementVec_def]
  simp_rw [hzero, integral_zero]

/-- Geometric-sum upper bound on expected round-$r$ disagreement under constant stepsize and
synchronized initialization:
$\mathbb{E}[X^r] \le \eta^2 G^2 (B S_N + D S_Q) \sum_{j=0}^{r-1} c^j$. -/
theorem integral_disagreementX_le_geometric {Ω Ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ξ] {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G α β : ℝ}
    (hn : 1 ≤ n) (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (hindep : AreSamplesAndMasksIndep P ξ S) (hmask : IsRandKMaskSeq P hKd S)
    (hbdd : HasBoundedSecondMoment P g ξ G) (τWorker : Fin n → ℕ) (M ζ : ℕ)
    (ηConst : ℝ) (x0 : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P ≤
      (ηConst ^ 2 * G ^ 2 *
        (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
          overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ))) *
        ∑ j ∈ Finset.range r, disagreementDecay d K α β ^ j := by
  set c := disagreementDecay d K α β
  set C := ηConst ^ 2 * G ^ 2 *
    (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
      overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ))
  have hc_nn : 0 ≤ c := disagreementDecay_nonneg hK_pos hKd hα hβ
  induction r with
  | zero =>
    rw [integral_disagreementX_zero, Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ r ih =>
    have hrec := integral_disagreementX_succ_le hn hK_pos hKd hα hβ hindep hmask hbdd
      τWorker M ζ (fun _ ↦ ηConst) (fun _ ↦ x0) r
    have hstep :
        c * ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P + C ≤
          c * (C * ∑ j ∈ Finset.range r, c ^ j) + C := by
      gcongr
    have hgeom : c * (C * ∑ j ∈ Finset.range r, c ^ j) + C =
        C * ∑ j ∈ Finset.range (r + 1), c ^ j := by
      rw [Finset.sum_range_succ', pow_zero]
      have hpow : ∀ j ∈ Finset.range r, c ^ (j + 1) = c * c ^ j := fun j _ ↦ pow_succ' c j
      rw [Finset.sum_congr rfl hpow, ← Finset.mul_sum]
      ring
    exact hrec.trans (hstep.trans_eq hgeom)

/-- Uniform bound on expected round-$r$ disagreement when $c < 1$:
$\mathbb{E}[X^r] \le \frac{\eta^2 G^2 (B S_N + D S_Q)}{1 - c}$. -/
theorem integral_disagreementX_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G α β : ℝ}
    (hn : 1 ≤ n) (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (hc : disagreementDecay d K α β < 1) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hmask : IsRandKMaskSeq P hKd S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (ηConst : ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P ≤
      ηConst ^ 2 * G ^ 2 *
        (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
          overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
        (1 - disagreementDecay d K α β) := by
  set c := disagreementDecay d K α β
  set C := ηConst ^ 2 * G ^ 2 *
    (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
      overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ))
  have hc_nn : 0 ≤ c := disagreementDecay_nonneg hK_pos hKd hα hβ
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc
  have hC_nn : 0 ≤ C := by
    have hB := preCommCoeff_nonneg hK_pos hKd hα hβ
    have hD := overlapCoeff_nonneg hK_pos hKd hβ
    have hSN := sumSqSteps_nonneg (preCommSteps τWorker M)
    have hSQ := sumSqSteps_nonneg (overlapSteps τWorker ζ)
    positivity
  have hgeom_sum : ∑ j ∈ Finset.range r, c ^ j ≤ 1 / (1 - c) := by
    rw [le_div_iff₀' h1c_pos]
    have hmul : (1 - c) * ∑ j ∈ Finset.range r, c ^ j = 1 - c ^ r := by
      rw [sub_mul, one_mul, Finset.mul_sum]
      have hpow : ∀ j ∈ Finset.range r, c * c ^ j = c ^ (j + 1) := fun j _ ↦ (pow_succ' c j).symm
      rw [Finset.sum_congr rfl hpow, ← Finset.sum_sub_distrib,
        Finset.sum_range_sub' (fun j ↦ c ^ j) r, pow_zero]
    rw [hmul]
    linarith [pow_nonneg hc_nn r]
  have hbase := integral_disagreementX_le_geometric hn hK_pos hKd hα hβ hindep hmask hbdd
    τWorker M ζ ηConst x0 r
  calc
    ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P
        ≤ C * ∑ j ∈ Finset.range r, c ^ j := hbase
    _ ≤ C * (1 / (1 - c)) := mul_le_mul_of_nonneg_left hgeom_sum hC_nn
    _ = C / (1 - c) := mul_one_div C (1 - c)

/-- Accumulated disagreement bound:
for every $R \in \mathbb{N}$,
$\sum_{r=0}^{R-1} \mathbb{E}[X^r] \le R \frac{\eta^2 G^2 (B S_N + D S_Q)}{1 - c}$. -/
theorem sum_integral_disagreementX_le {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {n d K : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {g : Fin n → EuclideanSpace ℝ (Fin d) → Ξ → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Fin n → ℕ → Ω → Ξ} {S : ℕ → Ω → Finset (Fin d)} {G α β : ℝ}
    (hn : 1 ≤ n) (hK_pos : 1 ≤ K) (hKd : K ≤ d) (hα : 0 < α) (hβ : 0 < β)
    (hc : disagreementDecay d K α β < 1) (hindep : AreSamplesAndMasksIndep P ξ S)
    (hmask : IsRandKMaskSeq P hKd S) (hbdd : HasBoundedSecondMoment P g ξ G)
    (τWorker : Fin n → ℕ) (M ζ : ℕ) (ηConst : ℝ)
    (x0 : EuclideanSpace ℝ (Fin d)) (R : ℕ) :
    ∑ r ∈ Finset.range R,
        ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P ≤
      (R : ℝ) *
        (ηConst ^ 2 * G ^ 2 *
          (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
            overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
          (1 - disagreementDecay d K α β)) := by
  calc
    ∑ r ∈ Finset.range R,
        ∫ ω, disagreementX τWorker M ζ g ξ S (fun _ ↦ ηConst) (fun _ ↦ x0) r ω ∂P
        ≤ ∑ _r ∈ Finset.range R,
            (ηConst ^ 2 * G ^ 2 *
              (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
                overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
              (1 - disagreementDecay d K α β)) :=
      Finset.sum_le_sum fun r _ ↦
        integral_disagreementX_le hn hK_pos hKd hα hβ hc hindep hmask hbdd
          τWorker M ζ ηConst x0 r
    _ = (R : ℝ) *
          (ηConst ^ 2 * G ^ 2 *
            (preCommCoeff d K α β * sumSqSteps (preCommSteps τWorker M) +
              overlapCoeff d K β * sumSqSteps (overlapSteps τWorker ζ)) /
            (1 - disagreementDecay d K α β)) := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end AccumulatedDisagreement

end Papers.arxiv_2605_20866
