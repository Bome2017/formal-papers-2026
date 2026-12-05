module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deniz Sezer, Shanukie Vithana, Sara
   Hastings-Simon, Souren Iwazian, "A Static Mean Field Game for Optimal Renewable Energy
   Investment", arXiv:2607.03976, https://arxiv.org/abs/2607.03976. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2607_03976.Defs
public import Papers.arxiv_2607_03976.FarkasLifting
public import Papers.arxiv_2607_03976.VariationalIneq

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Basic

/-!
# Potential Game Formulation, Quadratic Program Bridge, and Policy Monotonicity

Potential game structure (Section 2.2, `StaticMFG.tex:401-493, 516-527`) and policy-restriction
monotonicity (Section 7, `StaticMFG.tex:1139-1164`) for `arXiv:2607.03976`:
- `feasibleJointDistSet`, `convex_feasibleJointDistSet`: polytope $\mathcal{P}^{C_{\max}}$.
- `potentialG`, `reducedPotential`, `potentialG_eq_reducedPotential`,
  `reducedPotential_eq_neg_qpObj`: $G(m)$, $\tilde{G}(w)$, and QP objective bridge.
- `reducedPotential_sub_eq`, `hasFDerivAt_reducedPotential`, `hasDerivAt_reducedPotential_line`,
  `hasFDerivAt_potentialG`, `hasGradientAt_potentialG`, `hasDerivAt_potentialG_coord`:
  Taylor increment, derivatives, and $\nabla G(m) = F(\cdot, m)$.
- `concaveOn_reducedPotential`, `strictConcaveOn_reducedPotential`: concavity of $\tilde{G}$.
- `isMaxOn_reducedPotential_of_isMFGSolution`, `eq_of_isMaxOn_reducedPotential_of_posDef`,
  `existsUnique_isMaxOn_reducedPotential_of_isMFGSolution`,
  `isMaxOn_reducedPotential_iff_eq_tildeMu_of_isMFGSolution`,
  `isMaxOn_potentialG_of_isMFGSolution`: Theorem 3.
- `boxSumMatrix`, `boxSumRhs`, `isQPFeasible_boxSum_iff`,
  `isQPPrimalOpt_boxSum_iff_isMaxOn_reducedPotential`,
  `existsUnique_isQPPrimalOpt_boxSum_of_posDef`, `isMaxOn_reducedPotential_iff_exists_isQPKKT`,
  `isVariationalInequalitySol_feasibleSiteCapacitySet_of_isMFGSolution`: `PaperLib` bridges.
- `isMFGSolution_of_isMaxOn_reducedPotential_of_sum_eq_cMaxCap`,
  `isMFGSolution_iff_isMaxOn_reducedPotential_of_const_cap`,
  `unique_tildeMu_isMFGSolution_of_const_cap_posDef`, `policyRestricted_reducedPotential_le`,
  `exists_nondegenerate_mfg_potential_witness`: QP-to-MFG lifts, Section 7 monotonicity, witness.
-/

public section

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2607_03976

section PotentialDefs

variable {ιC ιX Ω : Type*}

/-- Feasible joint distribution polytope $\mathcal{P}^{C_{\max}}$ (`StaticMFG.tex:401-407`). -/
def feasibleJointDistSet (ιC ιX : Type*) [Fintype ιC] [Fintype ιX]
    (cap : ιC → ℝ) (cMax : ℝ) : Set (ιC × ιX → ℝ) :=
  {m | IsProbDist m ∧ IsFeasibleDensity cap cMax m}

lemma feasibleJointDistSet_def (ιC ιX : Type*) [Fintype ιC] [Fintype ιX]
    (cap : ιC → ℝ) (cMax : ℝ) : feasibleJointDistSet ιC ιX cap cMax =
      {m | IsProbDist m ∧ IsFeasibleDensity cap cMax m} := by rfl

@[simp] lemma mem_feasibleJointDistSet_iff [Fintype ιC] [Fintype ιX] {cap : ιC → ℝ}
    {cMax : ℝ} {m : ιC × ιX → ℝ} :
    m ∈ feasibleJointDistSet ιC ιX cap cMax ↔ IsProbDist m ∧ IsFeasibleDensity cap cMax m :=
  Iff.rfl

/-- The feasible distribution polytope $\mathcal{P}^{C_{\max}}$ is convex. -/
theorem convex_feasibleJointDistSet [Fintype ιC] [Fintype ιX] (cap : ιC → ℝ) (cMax : ℝ) :
    Convex ℝ (feasibleJointDistSet ιC ιX cap cMax) := by
  rw [convex_iff_forall_pos]; rintro m₁ hm₁ m₂ hm₂ a b ha hb hab
  rw [mem_feasibleJointDistSet_iff] at hm₁ hm₂ ⊢
  refine ⟨isProbDist_iff.mpr ⟨fun p ↦ add_nonneg (mul_nonneg ha.le (hm₁.1.nonneg p))
    (mul_nonneg hb.le (hm₂.1.nonneg p)), ?_⟩, isFeasibleDensity_iff.mpr fun x ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hm₁.1.sum_eq_one, hm₂.1.sum_eq_one]; linarith
  · have hlin : tildeMu cap (a • m₁ + b • m₂) x =
        a * tildeMu cap m₁ x + b * tildeMu cap m₂ x := by
      simp only [tildeMu_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hlin, ← one_mul cMax, ← hab, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (isFeasibleDensity_iff.mp hm₁.2 x) ha.le)
      (mul_le_mul_of_nonneg_left (isFeasibleDensity_iff.mp hm₂.2 x) hb.le)

/-- Full potential function $G(m)$ (`StaticMFG.tex:415-419`). -/
noncomputable def potentialG [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig : ℝ) (m : ιC × ιX → ℝ) : ℝ :=
  lam * ∑ i, cap i * ∑ j, expectedCF P W j * m (i, j) - (sig / 2) * ∑ i, (cap i) ^ 2 *
    ∑ j, windCovMatrix P W j j * m (i, j) * m (i, j) - (sig / 2) * ∑ i, (cap i) ^ 2 *
    ∑ j, ∑ l ∈ Finset.univ.erase j, windCovMatrix P W j l * m (i, j) * m (i, l) -
    (sig / 2) * ∑ i, ∑ p ∈ Finset.univ.erase i, cap i * cap p *
      ∑ j, ∑ l, windCovMatrix P W j l * m (i, j) * m (p, l)

lemma potentialG_def [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ) :
    potentialG P W cap lam sig = fun m ↦
      lam * ∑ i, cap i * ∑ j, expectedCF P W j * m (i, j) - (sig / 2) * ∑ i, (cap i) ^ 2 *
        ∑ j, windCovMatrix P W j j * m (i, j) * m (i, j) - (sig / 2) * ∑ i, (cap i) ^ 2 *
        ∑ j, ∑ l ∈ Finset.univ.erase j, windCovMatrix P W j l * m (i, j) * m (i, l) -
        (sig / 2) * ∑ i, ∑ p ∈ Finset.univ.erase i, cap i * cap p *
          ∑ j, ∑ l, windCovMatrix P W j l * m (i, j) * m (p, l) := by rfl

lemma potentialG_apply [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig : ℝ) (m : ιC × ιX → ℝ) :
    potentialG P W cap lam sig m =
      lam * ∑ i, cap i * ∑ j, expectedCF P W j * m (i, j) - (sig / 2) * ∑ i, (cap i) ^ 2 *
        ∑ j, windCovMatrix P W j j * m (i, j) * m (i, j) - (sig / 2) * ∑ i, (cap i) ^ 2 *
        ∑ j, ∑ l ∈ Finset.univ.erase j, windCovMatrix P W j l * m (i, j) * m (i, l) -
        (sig / 2) * ∑ i, ∑ p ∈ Finset.univ.erase i, cap i * cap p *
          ∑ j, ∑ l, windCovMatrix P W j l * m (i, j) * m (p, l) := by rfl

/-- Reduced site-capacity potential $\tilde{G}(w) = -\frac{1}{2} \sigma w^\top \mathbf{C} w +
\lambda \mathbb{E}[W]^\top w$ (`StaticMFG.tex:438-441`, eq. `eq:potentialproblemweight`). -/
noncomputable def reducedPotential [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (w : ιX → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * sig * (w ⬝ᵥ (windCovMatrix P W *ᵥ w)) + lam * (expectedCF P W ⬝ᵥ w)

lemma reducedPotential_def [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) : reducedPotential P W lam sig = fun w ↦
      -(1 / 2 : ℝ) * sig * (w ⬝ᵥ (windCovMatrix P W *ᵥ w)) +
        lam * (expectedCF P W ⬝ᵥ w) := by rfl

@[simp] lemma reducedPotential_apply [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (w : ιX → ℝ) : reducedPotential P W lam sig w =
      -(1 / 2 : ℝ) * sig * (w ⬝ᵥ (windCovMatrix P W *ᵥ w)) +
        lam * (expectedCF P W ⬝ᵥ w) := by rfl

/-- Factorization $G(m) = \tilde{G}(\tilde{m})$ (`StaticMFG.tex:439`). -/
theorem potentialG_eq_reducedPotential [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig : ℝ) (m : ιC × ιX → ℝ) :
    potentialG P W cap lam sig m = reducedPotential P W lam sig (tildeMu cap m) := by
  rw [potentialG_apply, reducedPotential_apply]
  let Cmat := windCovMatrix P W
  have hlin : (∑ i : ιC, cap i * ∑ j : ιX, expectedCF P W j * m (i, j)) =
      expectedCF P W ⬝ᵥ tildeMu cap m := by
    simp only [dotProduct, tildeMu_apply, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have h12 : (∑ i : ιC, (cap i) ^ 2 * ∑ j : ιX, Cmat j j * m (i, j) * m (i, j)) +
      (∑ i : ιC, (cap i) ^ 2 * ∑ j : ιX,
        ∑ l ∈ Finset.univ.erase j, Cmat j l * m (i, j) * m (i, l)) =
      ∑ i : ιC, cap i * cap i * ∑ j : ιX, ∑ l : ιX, Cmat j l * m (i, j) * m (i, l) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← mul_add, ← Finset.sum_add_distrib, sq]; congr 1
    exact Finset.sum_congr rfl fun j _ ↦ Finset.add_sum_erase Finset.univ
      (fun l ↦ Cmat j l * m (i, j) * m (i, l)) (Finset.mem_univ j)
  have hquad : (∑ i : ιC, (cap i) ^ 2 * ∑ j : ιX, Cmat j j * m (i, j) * m (i, j)) +
      (∑ i : ιC, (cap i) ^ 2 * ∑ j : ιX,
        ∑ l ∈ Finset.univ.erase j, Cmat j l * m (i, j) * m (i, l)) +
      (∑ i : ιC, ∑ p ∈ Finset.univ.erase i, cap i * cap p *
        ∑ j : ιX, ∑ l : ιX, Cmat j l * m (i, j) * m (p, l)) =
      tildeMu cap m ⬝ᵥ (Cmat *ᵥ tildeMu cap m) := by
    rw [h12, ← Finset.sum_add_distrib, Finset.sum_congr rfl fun i _ ↦ Finset.add_sum_erase _
      (fun p ↦ cap i * cap p * ∑ j, ∑ l, Cmat j l * m (i, j) * m (p, l)) (Finset.mem_univ i)]
    simp only [dotProduct, Matrix.mulVec, tildeMu_apply, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ιC)) (t := (Finset.univ : Finset ιX))]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, show ∀ a b c d : ℝ, a - (sig / 2) * b - (sig / 2) * c - (sig / 2) * d =
      a - (sig / 2) * (b + c + d) from fun _ _ _ _ ↦ by ring, hquad]; ring

/-- Bridge equating $\tilde{G}(w)$ to negated `Optimization.qpObj` (`StaticMFG.tex:520-527`). -/
theorem reducedPotential_eq_neg_qpObj [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (w : ιX → ℝ) : reducedPotential P W lam sig w =
      -Optimization.qpObj (sig • windCovMatrix P W) (-(lam • expectedCF P W)) w := by
  rw [reducedPotential_apply, Optimization.qpObj_def]
  simp only [neg_dotProduct, smul_dotProduct, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- The reduced potential $\tilde{G}$ is continuous on `ιX → ℝ`. -/
theorem continuous_reducedPotential [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) : Continuous (reducedPotential P W lam sig) := by
  rw [show reducedPotential P W lam sig = fun w ↦
    -Optimization.qpObj (sig • windCovMatrix P W) (-(lam • expectedCF P W)) w from
    funext (reducedPotential_eq_neg_qpObj P W lam sig)]
  exact (Optimization.continuous_qpObj _ _).neg

/-- The full potential $G$ is continuous on `ιC × ιX → ℝ`. -/
theorem continuous_potentialG [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ) (lam sig : ℝ) :
    Continuous (potentialG P W cap lam sig) := by
  rw [show potentialG P W cap lam sig = fun m ↦ reducedPotential P W lam sig (tildeMu cap m) from
    funext (potentialG_eq_reducedPotential P W cap lam sig)]
  exact (continuous_reducedPotential P W lam sig).comp (continuous_tildeMu cap)

end PotentialDefs

section GradientAndConcavity

variable {ιC ιX Ω : Type*}

private lemma posSemidef_smul {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (c • M).PosSemidef := by
  let := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j; simpa [Matrix.conjTranspose] using congr_arg (c * ·)
      (congr_fun (congr_fun hM.isHermitian.eq i) j)
  · simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      mul_nonneg hc (by simpa using hM.dotProduct_mulVec_nonneg x)

private lemma posDef_smul {ι : Type*} [Finite ι] {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {c : ℝ} (hc : 0 < c) : (c • M).PosDef := by
  let := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; simpa [Matrix.conjTranspose] using congr_arg (c * ·)
      (congr_fun (congr_fun hM.isHermitian.eq i) j)
  · simpa [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] using
      mul_pos hc (by simpa using hM.dotProduct_mulVec_pos hx)

/-- Exact second-order Taylor increment identity for `reducedPotential` around `w₀`. -/
theorem reducedPotential_sub_eq [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (w w₀ : ιX → ℝ) :
    reducedPotential P W lam sig w - reducedPotential P W lam sig w₀ =
      (∑ x : ιX, tildeF P W lam sig w₀ x * (w x - w₀ x)) -
        (1 / 2 : ℝ) * sig * ((w - w₀) ⬝ᵥ (windCovMatrix P W *ᵥ (w - w₀))) := by
  have hsub := Optimization.qpObj_sub_eq ((windCovMatrix_isSymm P W).smul sig)
    (-(lam • expectedCF P W)) w₀ w
  have hlin : -((-(lam • expectedCF P W) + (sig • windCovMatrix P W) *ᵥ w₀) ⬝ᵥ (w - w₀)) =
      ∑ x : ιX, tildeF P W lam sig w₀ x * (w x - w₀ x) := by
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      Matrix.smul_mulVec, smul_eq_mul, Pi.sub_apply, tildeF_apply, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [reducedPotential_eq_neg_qpObj, reducedPotential_eq_neg_qpObj]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← mul_assoc] at hsub hlin; linarith

/-- Fréchet derivative of `reducedPotential` on `ιX → ℝ`. -/
theorem hasFDerivAt_reducedPotential [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (w : ιX → ℝ) :
    HasFDerivAt (reducedPotential P W lam sig)
      (∑ x : ιX, tildeF P W lam sig w x •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιX ↦ ℝ) x) w := by
  let L : (ιX → ℝ) →L[ℝ] ℝ := ∑ x : ιX, tildeF P W lam sig w x •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιX ↦ ℝ) x
  change HasFDerivAt (reducedPotential P W lam sig) L w
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]; intro ε hε
  let C : ℝ := (1 / 2 : ℝ) * |sig| * ∑ x : ιX, ∑ y : ιX, |windCovMatrix P W x y|
  have hC1 : 0 < C + 1 := by positivity
  refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ιX → ℝ) (div_pos hε hC1)) fun h hh ↦ ?_
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hadd := reducedPotential_sub_eq P W lam sig (w + h) w
  simp only [add_sub_cancel_left, Pi.add_apply] at hadd
  have hrem : reducedPotential P W lam sig (w + h) - reducedPotential P W lam sig w - L h =
      -((1 / 2 : ℝ) * sig * (h ⬝ᵥ (windCovMatrix P W *ᵥ h))) := by
    simp only [L, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hadd]; ring
  have hbound : |h ⬝ᵥ (windCovMatrix P W *ᵥ h)| ≤
      (∑ x : ιX, ∑ y : ιX, |windCovMatrix P W x y|) * ‖h‖ ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_))
    have hc (z : ιX) : |h z| ≤ ‖h‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm h z
    rw [abs_mul, abs_mul, sq, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hc x) (hc y) (abs_nonneg _) (norm_nonneg h))
      (abs_nonneg _)
  change ‖reducedPotential P W lam sig (w + h) - reducedPotential P W lam sig w - L h‖ ≤ ε * ‖h‖
  rw [hrem, norm_neg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num)]
  calc (1 / 2 : ℝ) * |sig| * |h ⬝ᵥ (windCovMatrix P W *ᵥ h)| ≤ C * ‖h‖ ^ 2 := by
        simpa [C, mul_assoc] using mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ C * (ε / (C + 1)) * ‖h‖ := by
        rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hh.le (by positivity)) (norm_nonneg h)
    _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right
        (by rw [← mul_div_assoc, div_le_iff₀ hC1]; nlinarith) (norm_nonneg h)

private lemma hasDerivAt_add_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x v : E} (hf : HasFDerivAt f f' x) :
    HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (f' v) 0 := by
  have hγ : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  exact ((by simp : x + (0 : ℝ) • v = x) ▸ hf).comp_hasDerivAt 0 hγ

/-- Directional derivative along `w + ε • (v - w)` at `ε = 0` (`StaticMFG.tex:475`). -/
theorem hasDerivAt_reducedPotential_line [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (w v : ιX → ℝ) :
    HasDerivAt (fun ε : ℝ ↦ reducedPotential P W lam sig (w + ε • (v - w)))
      (∑ x : ιX, tildeF P W lam sig w x * (v x - w x)) 0 := by
  simpa only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.sub_apply]
    using hasDerivAt_add_smul (v := v - w) (hasFDerivAt_reducedPotential P W lam sig w)

private noncomputable def tildeMuCLM (ιC ιX : Type*) [Fintype ιC] (cap : ιC → ℝ) :
    (ιC × ιX → ℝ) →L[ℝ] (ιX → ℝ) :=
  { toFun := tildeMu cap
    map_add' := fun _ _ ↦ funext fun _ ↦ by
      simp only [tildeMu_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    map_smul' := fun _ _ ↦ funext fun _ ↦ by
      simp only [tildeMu_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    cont := continuous_tildeMu cap }

/-- Fréchet derivative of $G$ at `m` (`StaticMFG.tex:409, 422-428`). -/
theorem hasFDerivAt_potentialG [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig : ℝ) (m : ιC × ιX → ℝ) :
    HasFDerivAt (potentialG P W cap lam sig)
      (∑ p : ιC × ιX, payoffF P W cap lam sig p m •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιC × ιX ↦ ℝ) p) m := by
  have hcomp := (hasFDerivAt_reducedPotential P W lam sig (tildeMu cap m)).comp m
    (tildeMuCLM ιC ιX cap).hasFDerivAt
  have hf' : (∑ x : ιX, tildeF P W lam sig (tildeMu cap m) x • ContinuousLinearMap.proj
        (R := ℝ) (φ := fun _ : ιX ↦ ℝ) x).comp (tildeMuCLM ιC ιX cap) =
      ∑ p : ιC × ιX, payoffF P W cap lam sig p m •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιC × ιX ↦ ℝ) p := by
    ext h; simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    exact (sum_payoffF_mul_eq_sum_tildeF_mul P W cap lam sig m h).symm
  rwa [show reducedPotential P W lam sig ∘ tildeMu cap = potentialG P W cap lam sig from
    funext fun n ↦ (potentialG_eq_reducedPotential P W cap lam sig n).symm, hf'] at hcomp

/-- Gradient identity $\nabla G(m) = (F((c^i, X^j), m))_{i,j}$ (`StaticMFG.tex:409, 422-428`). -/
theorem hasGradientAt_potentialG [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig : ℝ) (m : ιC × ιX → ℝ) :
    HasGradientAt (fun x : EuclideanSpace ℝ (ιC × ιX) ↦ potentialG P W cap lam sig x.ofLp)
      (WithLp.toLp 2 fun p ↦ payoffF P W cap lam sig p m) (WithLp.toLp 2 m) := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (ιC × ιX) →L[ℝ] (ιC × ιX → ℝ) :=
    (EuclideanSpace.equiv (ιC × ιX) ℝ).toContinuousLinearMap
  have hcomp := (hasFDerivAt_potentialG P W cap lam sig m).comp (WithLp.toLp 2 m) L.hasFDerivAt
  have hdual : (∑ p : ιC × ιX, payoffF P W cap lam sig p m •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ιC × ιX ↦ ℝ) p).comp L =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (ιC × ιX))
        (WithLp.toLp 2 fun p ↦ payoffF P W cap lam sig p m) := by
    ext h; simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply]
    exact Finset.sum_congr rfl fun p _ ↦ by
      change payoffF P W cap lam sig p m * h.ofLp p = h.ofLp p * payoffF P W cap lam sig p m; ring
  change HasFDerivAt (potentialG P W cap lam sig ∘ L) _ _ at hcomp; rwa [hdual] at hcomp

/-- Coordinate derivative of $G$ along `Pi.single p 1` equals `payoffF P W cap lam sig p m`
(`StaticMFG.tex:422-428`). -/
theorem hasDerivAt_potentialG_coord [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (cap : ιC → ℝ)
    (lam sig : ℝ) (m : ιC × ιX → ℝ) (p : ιC × ιX) :
    HasDerivAt (fun t : ℝ ↦ potentialG P W cap lam sig (m + t • Pi.single p 1))
      (payoffF P W cap lam sig p m) 0 := by
  refine (hasDerivAt_add_smul (v := Pi.single p 1)
    (hasFDerivAt_potentialG P W cap lam sig m)).congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact (Finset.sum_eq_single p (fun q _ h ↦ by simp [Pi.single_eq_of_ne h])
    (fun hp ↦ absurd (Finset.mem_univ p) hp)).trans (by simp)

/-- Concavity of $\tilde{G}$ for $L^2(P)$ wind field and $\sigma \ge 0$ (`StaticMFG.tex:492`). -/
theorem concaveOn_reducedPotential [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) [IsFiniteMeasure P] (hW : ∀ x, MemLp (W x) 2 P)
    (hsig : 0 ≤ sig) : ConcaveOn ℝ Set.univ (reducedPotential P W lam sig) := by
  rw [show reducedPotential P W lam sig =
    -Optimization.qpObj (sig • windCovMatrix P W) (-(lam • expectedCF P W)) from
    funext (reducedPotential_eq_neg_qpObj P W lam sig)]
  exact (Optimization.convexOn_qpObj_of_posSemidef
    (posSemidef_smul (windCovMatrix_posSemidef P hW) hsig) _).neg

/-- Strict concavity of $\tilde{G}$ when $\sigma > 0$ and $\mathbf{C}$ is positive definite. -/
theorem strictConcaveOn_reducedPotential [Fintype ιX] [MeasurableSpace Ω] (P : Measure Ω)
    (W : ιX → Ω → ℝ) (lam sig : ℝ) (hsig : 0 < sig) (hcov : (windCovMatrix P W).PosDef) :
    StrictConcaveOn ℝ Set.univ (reducedPotential P W lam sig) := by
  rw [show reducedPotential P W lam sig =
    -Optimization.qpObj (sig • windCovMatrix P W) (-(lam • expectedCF P W)) from
    funext (reducedPotential_eq_neg_qpObj P W lam sig)]
  exact (Optimization.strictConvexOn_qpObj_of_posDef (posDef_smul hcov hsig) _).neg

end GradientAndConcavity

section PotentialOptimalityAndBridges

variable {ιC ιX Ω : Type*}

private lemma tildeMu_mem_feasible [Fintype ιC] [Fintype ιX] {cap : ιC → ℝ} {cMax C : ℝ}
    {m : ιC × ιX → ℝ} (hcap : ∀ i, 0 ≤ cap i) (hm : IsProbDist m)
    (hfeas : IsFeasibleDensity cap cMax m) (hsum : ∑ x, tildeMu cap m x = C) :
    tildeMu cap m ∈ feasibleSiteCapacitySet ιX cMax C := by
  rw [mem_feasibleSiteCapacitySet_iff]
  refine ⟨fun x ↦ ⟨?_, isFeasibleDensity_iff.mp hfeas x⟩, hsum⟩
  rw [tildeMu_apply]; exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hcap i) (hm.nonneg (i, x))

private lemma variationalIneq_tildeF_of_isMFGSolution_feasible [Fintype ιC] [Fintype ιX]
    [MeasurableSpace Ω] {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ}
    {lam sig cMax cMin cMaxCap C : ℝ} {μ : ιC × ιX → ℝ} (hcMin_pos : 0 < cMin)
    (hcMin_mem : cMin ∈ Set.range cap) (hcMax_mem : cMaxCap ∈ Set.range cap)
    (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap) (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hsum : ∑ x, tildeMu cap μ x = C) (hC : C ∈ Set.Icc cMin cMaxCap)
    {w : ιX → ℝ} (hw : w ∈ feasibleSiteCapacitySet ιX cMax C) :
    ∑ x : ιX, tildeF P W lam sig (tildeMu cap μ) x * w x ≤
      ∑ x : ιX, tildeF P W lam sig (tildeMu cap μ) x * tildeMu cap μ x := by
  rw [mem_feasibleSiteCapacitySet_iff] at hw
  obtain ⟨m, hm_prob, hm_tilde⟩ := exists_probDist_tildeMu_eq hcMin_pos hcMin_mem hcMax_mem hcap
    (fun x ↦ (hw.1 x).1) (hw.2 ▸ hC.1) (hw.2 ▸ hC.2)
  have hVI := variationalIneq_tildeF_of_isMFGSolution (fun i ↦ lt_of_lt_of_le hcMin_pos
    (hcap i).1) hμ hm_prob (by rw [isFeasibleDensity_iff, hm_tilde]; exact fun x ↦ (hw.1 x).2)
    (by rw [hm_tilde, hw.2, hsum])
  rwa [hm_tilde] at hVI

private lemma reducedPotential_le_of_vi_posSemidef [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {lam sig : ℝ} (hcov : (windCovMatrix P W).PosSemidef)
    (hsig : 0 ≤ sig) {w w₀ : ιX → ℝ} (hVI : ∑ x : ιX, tildeF P W lam sig w₀ x * w x ≤
      ∑ x : ιX, tildeF P W lam sig w₀ x * w₀ x) :
    reducedPotential P W lam sig w ≤ reducedPotential P W lam sig w₀ := by
  have hlin : ∑ x : ιX, tildeF P W lam sig w₀ x * (w x - w₀ x) ≤ 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  have hquad : 0 ≤ (w - w₀) ⬝ᵥ (windCovMatrix P W *ᵥ (w - w₀)) := by
    simpa using hcov.dotProduct_mulVec_nonneg (w - w₀)
  linarith [reducedPotential_sub_eq P W lam sig w w₀,
    mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hsig) hquad]

private lemma isMaxOn_reducedPotential_of_isMFGSolution_of_posSemidef
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax cMin cMaxCap : ℝ}
    {μ : ιC × ιX → ℝ} (hcov : (windCovMatrix P W).PosSemidef) (hsig : 0 ≤ sig)
    (hcMin_pos : 0 < cMin) (hcMin_mem : cMin ∈ Set.range cap)
    (hcMax_mem : cMaxCap ∈ Set.range cap) (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hsum : ∑ x, tildeMu cap μ x ∈ Set.Icc cMin cMaxCap) :
    tildeMu cap μ ∈ feasibleSiteCapacitySet ιX cMax (∑ x, tildeMu cap μ x) ∧
      IsMaxOn (reducedPotential P W lam sig)
        (feasibleSiteCapacitySet ιX cMax (∑ x, tildeMu cap μ x)) (tildeMu cap μ) := by
  obtain ⟨hμ_prob, hμ_feas, _, _⟩ := (isMFGSolution_def P W cap lam sig cMax μ).mp hμ
  exact ⟨tildeMu_mem_feasible (fun i ↦ (lt_of_lt_of_le hcMin_pos (hcap i).1).le) hμ_prob hμ_feas
    rfl, fun _ hw ↦ reducedPotential_le_of_vi_posSemidef hcov hsig
    (variationalIneq_tildeF_of_isMFGSolution_feasible hcMin_pos hcMin_mem hcMax_mem hcap hμ rfl
      hsum hw)⟩

/-- **Theorem 3** (`\label{thm:potential}`, `StaticMFG.tex:444-455`): $\tilde{\mu}$ maximizes
$\tilde{G}$ over `feasibleSiteCapacitySet`, without needing $\tilde{F}(x, \tilde{\mu}) \ge 0$ on
saturated sites. -/
theorem isMaxOn_reducedPotential_of_isMFGSolution
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax cMin cMaxCap : ℝ}
    {μ : ιC × ιX → ℝ} [IsFiniteMeasure P] (hW : ∀ x, MemLp (W x) 2 P) (hsig : 0 ≤ sig)
    (hcMin_pos : 0 < cMin) (hcMin_mem : cMin ∈ Set.range cap)
    (hcMax_mem : cMaxCap ∈ Set.range cap) (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hsum : ∑ x, tildeMu cap μ x ∈ Set.Icc cMin cMaxCap) :
    tildeMu cap μ ∈ feasibleSiteCapacitySet ιX cMax (∑ x, tildeMu cap μ x) ∧
      IsMaxOn (reducedPotential P W lam sig)
        (feasibleSiteCapacitySet ιX cMax (∑ x, tildeMu cap μ x)) (tildeMu cap μ) :=
  isMaxOn_reducedPotential_of_isMFGSolution_of_posSemidef (windCovMatrix_posSemidef P hW) hsig
    hcMin_pos hcMin_mem hcMax_mem hcap hμ hsum

/-- Uniqueness of the maximizer of `reducedPotential` on `feasibleSiteCapacitySet` when
$\sigma > 0$ and $\mathbf{C}$ is positive definite. -/
theorem eq_of_isMaxOn_reducedPotential_of_posDef [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {lam sig cMax C : ℝ} {w₁ w₂ : ιX → ℝ}
    (hsig : 0 < sig) (hcov : (windCovMatrix P W).PosDef)
    (hw₁_mem : w₁ ∈ feasibleSiteCapacitySet ιX cMax C)
    (hw₁_max : IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet ιX cMax C) w₁)
    (hw₂_mem : w₂ ∈ feasibleSiteCapacitySet ιX cMax C)
    (hw₂_max : IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet ιX cMax C) w₂) :
    w₁ = w₂ := by
  by_contra hne
  have hmid : (1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂ ∈ feasibleSiteCapacitySet ιX cMax C :=
    convex_feasibleSiteCapacitySet cMax C hw₁_mem hw₂_mem
      (by norm_num) (by norm_num) (by norm_num)
  have hstrict := (strictConcaveOn_reducedPotential P W lam sig hsig hcov).2 (Set.mem_univ w₁)
    (Set.mem_univ w₂) hne (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  simp only [smul_eq_mul] at hstrict
  have h1 : reducedPotential P W lam sig w₂ ≤ reducedPotential P W lam sig w₁ := hw₁_max hw₂_mem
  have h2 : reducedPotential P W lam sig w₁ ≤ reducedPotential P W lam sig w₂ := hw₂_max hw₁_mem
  have hm : reducedPotential P W lam sig ((1 / 2 : ℝ) • w₁ + (1 / 2 : ℝ) • w₂) ≤
      reducedPotential P W lam sig w₁ := hw₁_max hmid
  linarith

/-- Theorem 3 (`\label{thm:potential}`, `StaticMFG.tex:444-455`): `tildeMu cap μ` is the unique
maximizer of `reducedPotential` on `feasibleSiteCapacitySet ιX cMax C` when $\sigma > 0$ and
$\mathbf{C}$ is positive definite. -/
theorem existsUnique_isMaxOn_reducedPotential_of_isMFGSolution
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax cMin cMaxCap C : ℝ}
    {μ : ιC × ιX → ℝ} (hsig : 0 < sig) (hcov : (windCovMatrix P W).PosDef)
    (hcMin_pos : 0 < cMin) (hcMin_mem : cMin ∈ Set.range cap)
    (hcMax_mem : cMaxCap ∈ Set.range cap) (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hsum : ∑ x, tildeMu cap μ x = C) (hC : C ∈ Set.Icc cMin cMaxCap) :
    (tildeMu cap μ ∈ feasibleSiteCapacitySet ιX cMax C ∧
      IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet ιX cMax C)
        (tildeMu cap μ)) ∧
      ∀ w : ιX → ℝ, w ∈ feasibleSiteCapacitySet ιX cMax C →
        IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet ιX cMax C) w →
        w = tildeMu cap μ := by
  have hopt := isMaxOn_reducedPotential_of_isMFGSolution_of_posSemidef hcov.posSemidef hsig.le
    hcMin_pos hcMin_mem hcMax_mem hcap hμ (hsum.symm ▸ hC)
  rw [hsum] at hopt
  exact ⟨hopt, fun w hw_mem hw_max ↦
    eq_of_isMaxOn_reducedPotential_of_posDef hsig hcov hw_mem hw_max hopt.1 hopt.2⟩

/-- Equivalence characterization of Theorem 3 (`\label{thm:potential}`, `StaticMFG.tex:444-455`):
a feasible vector `w ∈ feasibleSiteCapacitySet ιX cMax C` maximizes `reducedPotential` if and
only if `w = tildeMu cap μ`. -/
theorem isMaxOn_reducedPotential_iff_eq_tildeMu_of_isMFGSolution
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax cMin cMaxCap C : ℝ}
    {μ : ιC × ιX → ℝ} (hsig : 0 < sig) (hcov : (windCovMatrix P W).PosDef)
    (hcMin_pos : 0 < cMin) (hcMin_mem : cMin ∈ Set.range cap)
    (hcMax_mem : cMaxCap ∈ Set.range cap) (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hsum : ∑ x, tildeMu cap μ x = C) (hC : C ∈ Set.Icc cMin cMaxCap) (w : ιX → ℝ) :
    (w ∈ feasibleSiteCapacitySet ιX cMax C ∧
      IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet ιX cMax C) w) ↔
      w = tildeMu cap μ := by
  obtain ⟨hopt, huniq⟩ := existsUnique_isMaxOn_reducedPotential_of_isMFGSolution hsig hcov hcMin_pos
    hcMin_mem hcMax_mem hcap hμ hsum hC
  exact ⟨fun ⟨hw_mem, hw_max⟩ ↦ huniq w hw_mem hw_max, fun hw ↦ hw ▸ hopt⟩

/-- Global optimality of $\mu$ for $G(m)$ over density-feasible distributions with total $C$. -/
theorem isMaxOn_potentialG_of_isMFGSolution
    [Fintype ιC] [Fintype ιX] [DecidableEq ιC] [DecidableEq ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax C : ℝ} {μ : ιC × ιX → ℝ}
    [IsFiniteMeasure P] (hW : ∀ x, MemLp (W x) 2 P) (hsig : 0 ≤ sig)
    (hcap : ∀ i, 0 < cap i) (hμ : IsMFGSolution P W cap lam sig cMax μ)
    (hsum : ∑ x, tildeMu cap μ x = C) :
    IsMaxOn (potentialG P W cap lam sig)
      {m | IsProbDist m ∧ IsFeasibleDensity cap cMax m ∧ ∑ x, tildeMu cap m x = C} μ := by
  rintro m ⟨hm_prob, hm_feas, hm_sum⟩
  change potentialG P W cap lam sig m ≤ potentialG P W cap lam sig μ
  rw [potentialG_eq_reducedPotential, potentialG_eq_reducedPotential]
  exact reducedPotential_le_of_vi_posSemidef (windCovMatrix_posSemidef P hW) hsig
    (variationalIneq_tildeF_of_isMFGSolution hcap hμ hm_prob hm_feas (hm_sum.trans hsum.symm))

/-- Constraint matrix encoding `0 ≤ w x ≤ cMax` and `∑ x, w x = C` as $A w \le b$. -/
def boxSumMatrix (ιX : Type*) [DecidableEq ιX] : Matrix ((ιX ⊕ ιX) ⊕ Bool) ιX ℝ :=
  Matrix.of fun r y ↦ match r with
    | .inl (.inl x) => if y = x then 1 else 0 | .inl (.inr x) => if y = x then -1 else 0
    | .inr true => 1 | .inr false => -1

lemma boxSumMatrix_def (ιX : Type*) [DecidableEq ιX] :
    boxSumMatrix ιX = Matrix.of (fun r (y : ιX) ↦ match r with
      | .inl (.inl x) => if y = x then 1 else 0 | .inl (.inr x) => if y = x then -1 else 0
      | .inr true => 1 | .inr false => -1) := by rfl

@[simp] lemma boxSumMatrix_apply_inl_inl [DecidableEq ιX] (x y : ιX) :
    boxSumMatrix ιX (.inl (.inl x)) y = if y = x then 1 else 0 := by rfl
@[simp] lemma boxSumMatrix_apply_inl_inr [DecidableEq ιX] (x y : ιX) :
    boxSumMatrix ιX (.inl (.inr x)) y = if y = x then -1 else 0 := by rfl
@[simp] lemma boxSumMatrix_apply_inr_true [DecidableEq ιX] (y : ιX) :
    boxSumMatrix ιX (.inr true) y = 1 := by rfl
@[simp] lemma boxSumMatrix_apply_inr_false [DecidableEq ιX] (y : ιX) :
    boxSumMatrix ιX (.inr false) y = -1 := by rfl

/-- Right-hand side vector for `boxSumMatrix ιX *ᵥ w ≤ b`. -/
def boxSumRhs {ιX : Type*} (cMax C : ℝ) : (ιX ⊕ ιX) ⊕ Bool → ℝ
  | .inl (.inl _) => cMax | .inl (.inr _) => 0 | .inr true => C | .inr false => -C

lemma boxSumRhs_def {ιX : Type*} (cMax C : ℝ) :
    (boxSumRhs cMax C : (ιX ⊕ ιX) ⊕ Bool → ℝ) = fun r ↦ match r with
      | .inl (.inl _) => cMax | .inl (.inr _) => 0 | .inr true => C | .inr false => -C := by rfl

@[simp] lemma boxSumRhs_inl_inl {ιX : Type*} (cMax C : ℝ) (x : ιX) :
    boxSumRhs cMax C (.inl (.inl x)) = cMax := by rfl
@[simp] lemma boxSumRhs_inl_inr {ιX : Type*} (cMax C : ℝ) (x : ιX) :
    boxSumRhs cMax C (.inl (.inr x)) = 0 := by rfl
@[simp] lemma boxSumRhs_inr_true {ιX : Type*} (cMax C : ℝ) :
    (boxSumRhs (ιX := ιX) cMax C) (.inr true) = C := by rfl
@[simp] lemma boxSumRhs_inr_false {ιX : Type*} (cMax C : ℝ) :
    (boxSumRhs (ιX := ιX) cMax C) (.inr false) = -C := by rfl

/-- QP feasibility `Optimization.IsQPFeasible` matches `feasibleSiteCapacitySet ιX cMax C`. -/
theorem isQPFeasible_boxSum_iff [Fintype ιX] [DecidableEq ιX] (cMax C : ℝ) (w : ιX → ℝ) :
    Optimization.IsQPFeasible (boxSumMatrix ιX) (boxSumRhs cMax C) w ↔
      w ∈ feasibleSiteCapacitySet ιX cMax C := by
  have h1 (x : ιX) : (boxSumMatrix ιX *ᵥ w) (.inl (.inl x)) = w x := by
    simp [Matrix.mulVec, dotProduct, ite_mul]
  have h2 (x : ιX) : (boxSumMatrix ιX *ᵥ w) (.inl (.inr x)) = -w x := by
    simp [Matrix.mulVec, dotProduct, ite_mul]
  have h3 : (boxSumMatrix ιX *ᵥ w) (.inr true) = ∑ y : ιX, w y := by
    simp [Matrix.mulVec, dotProduct]
  have h4 : (boxSumMatrix ιX *ᵥ w) (.inr false) = -∑ y : ιX, w y := by
    simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib]
  rw [Optimization.isQPFeasible_iff, mem_feasibleSiteCapacitySet_iff]
  refine ⟨fun h ↦ ⟨fun x ↦ ⟨neg_nonpos.mp (by simpa [h2] using h (.inl (.inr x))),
      by simpa [h1] using h (.inl (.inl x))⟩, le_antisymm (by simpa [h3] using h (.inr true))
      (neg_le_neg_iff.mp (by simpa [h4] using h (.inr false)))⟩, fun ⟨hb, hs⟩ r ↦ ?_⟩
  rcases r with ((x | x) | b)
  · simpa [h1] using (hb x).2
  · rw [h2, boxSumRhs_inl_inr]; linarith [(hb x).1]
  · cases b <;> simp [h3, h4, hs]

/-- Equivalence between `Optimization.IsQPPrimalOpt` and maximization of `reducedPotential` on
`feasibleSiteCapacitySet` (`StaticMFG.tex:520-527`). -/
theorem isQPPrimalOpt_boxSum_iff_isMaxOn_reducedPotential [Fintype ιX] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (lam sig cMax C : ℝ) (w : ιX → ℝ) :
    Optimization.IsQPPrimalOpt (sig • windCovMatrix P W) (-(lam • expectedCF P W))
        (boxSumMatrix ιX) (boxSumRhs cMax C) w ↔
      w ∈ feasibleSiteCapacitySet ιX cMax C ∧
        IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet ιX cMax C) w := by
  rw [Optimization.isQPPrimalOpt_iff, isQPFeasible_boxSum_iff]
  refine and_congr_right fun _ ↦ ⟨fun h q hq ↦ ?_, fun h q hq ↦ ?_⟩
  · change reducedPotential P W lam sig q ≤ reducedPotential P W lam sig w
    have hq' := h q ((isQPFeasible_boxSum_iff cMax C q).mpr hq)
    rw [reducedPotential_eq_neg_qpObj, reducedPotential_eq_neg_qpObj]; exact neg_le_neg hq'
  · have hq' : reducedPotential P W lam sig q ≤ reducedPotential P W lam sig w :=
      h ((isQPFeasible_boxSum_iff cMax C q).mp hq)
    rwa [reducedPotential_eq_neg_qpObj, reducedPotential_eq_neg_qpObj, neg_le_neg_iff] at hq'

/-- Existence and uniqueness of the QP primal solution when $\sigma > 0$, $\mathbf{C}$ is
positive definite, and `feasibleSiteCapacitySet ιX cMax C` is nonempty. -/
theorem existsUnique_isQPPrimalOpt_boxSum_of_posDef [Fintype ιX] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (lam sig cMax C : ℝ)
    (hsig : 0 < sig) (hcov : (windCovMatrix P W).PosDef)
    (hfeas : ∃ w₀ : ιX → ℝ, w₀ ∈ feasibleSiteCapacitySet ιX cMax C) :
    ∃! w : ιX → ℝ, Optimization.IsQPPrimalOpt (sig • windCovMatrix P W)
      (-(lam • expectedCF P W)) (boxSumMatrix ιX) (boxSumRhs cMax C) w :=
  let ⟨w₀, hw₀⟩ := hfeas
  Optimization.existsUnique_isQPPrimalOpt_of_posDef (posDef_smul hcov hsig)
    (-(lam • expectedCF P W)) (boxSumMatrix ιX) (boxSumRhs cMax C)
    ⟨w₀, (isQPFeasible_boxSum_iff cMax C w₀).mpr hw₀⟩

/-- KKT characterization of global optimality for `reducedPotential`. -/
theorem isMaxOn_reducedPotential_iff_exists_isQPKKT [Fintype ιX] [DecidableEq ιX]
    [MeasurableSpace Ω] (P : Measure Ω) (W : ιX → Ω → ℝ) (lam sig cMax C : ℝ) (w : ιX → ℝ)
    [IsFiniteMeasure P] (hW : ∀ x, MemLp (W x) 2 P) (hsig : 0 ≤ sig) :
    (w ∈ feasibleSiteCapacitySet ιX cMax C ∧
        IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet ιX cMax C) w) ↔
      ∃ mult : (ιX ⊕ ιX) ⊕ Bool → ℝ,
        Optimization.IsQPKKT (sig • windCovMatrix P W) (-(lam • expectedCF P W))
          (boxSumMatrix ιX) (boxSumRhs cMax C) w mult := by
  rw [← isQPPrimalOpt_boxSum_iff_isMaxOn_reducedPotential]
  exact Optimization.isQPPrimalOpt_iff_exists_isQPKKT
    (posSemidef_smul (windCovMatrix_posSemidef P hW) hsig) _ _ _ _

/-- Any MFG solution yields `GameTheory.IsVariationalInequalitySol` on the feasible polytope
in `EuclideanSpace ℝ ιX`. -/
theorem isVariationalInequalitySol_feasibleSiteCapacitySet_of_isMFGSolution
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax cMin cMaxCap C : ℝ}
    {μ : ιC × ιX → ℝ} (hcMin_pos : 0 < cMin) (hcMin_mem : cMin ∈ Set.range cap)
    (hcMax_mem : cMaxCap ∈ Set.range cap) (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    (hμ : IsMFGSolution P W cap lam sig cMax μ) (hsum : ∑ x, tildeMu cap μ x = C) :
    GameTheory.IsVariationalInequalitySol
      {v : EuclideanSpace ℝ ιX | v.ofLp ∈ feasibleSiteCapacitySet ιX cMax C}
      (fun v ↦ WithLp.toLp 2 fun x ↦ -tildeF P W lam sig v.ofLp x)
      (WithLp.toLp 2 (tildeMu cap μ)) := by
  obtain ⟨hμ_prob, hμ_feas, _, _⟩ := (isMFGSolution_def P W cap lam sig cMax μ).mp hμ
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨tildeMu_mem_feasible (fun i ↦ (lt_of_lt_of_le hcMin_pos (hcap i).1).le) hμ_prob
    hμ_feas hsum, fun y hy ↦ ?_⟩
  have hVI := variationalIneq_tildeF_of_isMFGSolution_feasible hcMin_pos hcMin_mem hcMax_mem
    hcap hμ hsum (hsum ▸ sum_tildeMu_mem_Icc hcap hμ_prob) hy
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hlin : (∑ x : ιX, (y - WithLp.toLp 2 (tildeMu cap μ)).ofLp x * (WithLp.toLp 2 fun x ↦
        -tildeF P W lam sig (WithLp.toLp 2 (tildeMu cap μ)).ofLp x).ofLp x) =
      (∑ x, tildeF P W lam sig (tildeMu cap μ) x * tildeMu cap μ x) -
        ∑ x, tildeF P W lam sig (tildeMu cap μ) x * y.ofLp x := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by
      change (y.ofLp x - tildeMu cap μ x) * (-tildeF P W lam sig (tildeMu cap μ) x) = _; ring
  linarith

end PotentialOptimalityAndBridges

section QPToMFGAndPolicyMonotonicity

variable {ιC ιX Ω : Type*}

/-- First-order variational inequality satisfied by any global maximizer of `reducedPotential` on
`feasibleSiteCapacitySet ιX cMax C` (valid for arbitrary `sig : ℝ`). -/
theorem variationalIneq_tildeF_of_isMaxOn_reducedPotential [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {lam sig cMax C : ℝ} {wStar : ιX → ℝ}
    (hwStar_mem : wStar ∈ feasibleSiteCapacitySet ιX cMax C)
    (hwStar_max : IsMaxOn (reducedPotential P W lam sig)
      (feasibleSiteCapacitySet ιX cMax C) wStar)
    {w : ιX → ℝ} (hw : w ∈ feasibleSiteCapacitySet ιX cMax C) :
    ∑ x : ιX, tildeF P W lam sig wStar x * w x ≤
      ∑ x : ιX, tildeF P W lam sig wStar x * wStar x := by
  let A := ∑ x : ιX, tildeF P W lam sig wStar x * (w x - wStar x)
  let B := (1 / 2 : ℝ) * sig * ((w - wStar) ⬝ᵥ (windCovMatrix P W *ᵥ (w - wStar)))
  suffices hA : A ≤ 0 by simp only [A, mul_sub, Finset.sum_sub_distrib] at hA; linarith
  by_contra! hA_pos
  let M : ℝ := |B| + 1; let ε : ℝ := min (1 : ℝ) (A / (2 * M))
  have hε_pos : 0 < ε := lt_min one_pos (div_pos hA_pos (by positivity))
  let wε : ιX → ℝ := (1 - ε) • wStar + ε • w
  have hwε_le : reducedPotential P W lam sig wε ≤ reducedPotential P W lam sig wStar :=
    hwStar_max (convex_feasibleSiteCapacitySet cMax C hwStar_mem hw
      (sub_nonneg.mpr (min_le_left _ _)) hε_pos.le (sub_add_cancel 1 ε))
  have hsub (x : ιX) : wε x - wStar x = ε * (w x - wStar x) := by
    simp only [wε, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hdiff := reducedPotential_sub_eq P W lam sig wε wStar
  rw [show (∑ x, tildeF P W lam sig wStar x * (wε x - wStar x)) = ε * A from by
    simp only [A, hsub, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (1 / 2 : ℝ) * sig * ((wε - wStar) ⬝ᵥ (windCovMatrix P W *ᵥ (wε - wStar))) = ε ^ 2 * B
      from by rw [show wε - wStar = ε • (w - wStar) from funext hsub]; simp only [B,
        Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring] at hdiff
  have hεB : ε * B ≤ A / 2 := calc
    ε * B ≤ ε * M := mul_le_mul_of_nonneg_left (by linarith [le_abs_self B]) hε_pos.le
    _ ≤ (A / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ = A / 2 := by have hM : M ≠ 0 := (by positivity); field_simp
  have h2 : ε ^ 2 * B ≤ ε * (A / 2) := by
    rw [sq, mul_assoc]; exact mul_le_mul_of_nonneg_left hεB hε_pos.le
  nlinarith [mul_pos hε_pos hA_pos]

/-- Any feasible joint probability lift $\mu$ of a global maximizer `wStar` on
`feasibleSiteCapacitySet ιX cMax cMaxCap` with `0 ≤ tildeF ... wStar x` on `0 < wStar x`
is an MFG solution (`StaticMFG.tex:516, 1164`). -/
theorem isMFGSolution_of_isMaxOn_reducedPotential_of_lift
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ}
    {lam sig cMax cMin cMaxCap : ℝ} {wStar : ιX → ℝ} {μ : ιC × ιX → ℝ}
    (hcMin : 0 < cMin) (hc : cMin < cMaxCap) (hcMin_mem : cMin ∈ Set.range cap)
    (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    (hwStar_mem : wStar ∈ feasibleSiteCapacitySet ιX cMax cMaxCap)
    (hwStar_max : IsMaxOn (reducedPotential P W lam sig)
      (feasibleSiteCapacitySet ιX cMax cMaxCap) wStar)
    (hF_nonneg : ∀ x : ιX, 0 < wStar x → 0 ≤ tildeF P W lam sig wStar x)
    (hμ_prob : IsProbDist μ) (hμ_tilde : tildeMu cap μ = wStar) :
    IsMFGSolution P W cap lam sig cMax μ := by
  have hsum : ∑ x : ιX, tildeMu cap μ x = cMaxCap := by
    rw [hμ_tilde]; exact (mem_feasibleSiteCapacitySet_iff.mp hwStar_mem).2
  rw [isMFGSolution_iff_variationalIneq_of_sum_eq_cMaxCap hcMin hc hcMin_mem hcap hsum hμ_prob]
  refine ⟨by rw [isFeasibleDensity_iff, hμ_tilde]; exact fun x ↦
      ((mem_feasibleSiteCapacitySet_iff.mp hwStar_mem).1 x).2, fun m hm_prob hm_feas hm_sum ↦ ?_,
    by rwa [hμ_tilde]⟩
  rw [sum_payoffF_mul_eq_sum_tildeF_mul, sum_payoffF_mul_eq_sum_tildeF_mul, hμ_tilde]
  exact variationalIneq_tildeF_of_isMaxOn_reducedPotential hwStar_mem hwStar_max
    (tildeMu_mem_feasible (fun i ↦ (lt_of_lt_of_le hcMin (hcap i).1).le) hm_prob hm_feas hm_sum)

/-- QP-to-MFG lifting sufficiency at total capacity $C = \tilde{C}$ (`StaticMFG.tex:516`). -/
theorem isMFGSolution_of_isMaxOn_reducedPotential_of_sum_eq_cMaxCap
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ}
    {lam sig cMax cMin cMaxCap : ℝ} {wStar : ιX → ℝ}
    (hcMin : 0 < cMin) (hc : cMin < cMaxCap) (hcMin_mem : cMin ∈ Set.range cap)
    (hcMax_mem : cMaxCap ∈ Set.range cap) (hcap : ∀ i, cap i ∈ Set.Icc cMin cMaxCap)
    (hwStar_mem : wStar ∈ feasibleSiteCapacitySet ιX cMax cMaxCap)
    (hwStar_max : IsMaxOn (reducedPotential P W lam sig)
      (feasibleSiteCapacitySet ιX cMax cMaxCap) wStar)
    (hF_nonneg : ∀ x : ιX, 0 < wStar x → 0 ≤ tildeF P W lam sig wStar x) :
    ∃ μ : ιC × ιX → ℝ, IsMFGSolution P W cap lam sig cMax μ ∧ tildeMu cap μ = wStar := by
  have hw_prop := mem_feasibleSiteCapacitySet_iff.mp hwStar_mem
  obtain ⟨μ, hμ_prob, hμ_tilde⟩ := exists_probDist_tildeMu_eq hcMin hcMin_mem hcMax_mem hcap
    (fun x ↦ (hw_prop.1 x).1) (hw_prop.2 ▸ hc.le) (hw_prop.2 ▸ le_rfl)
  exact ⟨μ, isMFGSolution_of_isMaxOn_reducedPotential_of_lift hcMin hc hcMin_mem hcap hwStar_mem
    hwStar_max hF_nonneg hμ_prob hμ_tilde, hμ_tilde⟩

private lemma isMFGSolution_iff_isMaxOn_reducedPotential_of_const_cap_of_posSemidef
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax c₀ : ℝ}
    (hcov : (windCovMatrix P W).PosSemidef) (hsig : 0 ≤ sig)
    (hc₀ : 0 < c₀) (hcap : ∀ i, cap i = c₀) (μ : ιC × ιX → ℝ) :
    IsMFGSolution P W cap lam sig cMax μ ↔ IsProbDist μ ∧
      tildeMu cap μ ∈ feasibleSiteCapacitySet ιX cMax c₀ ∧
      IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet ιX cMax c₀)
        (tildeMu cap μ) := by
  have hcap_Icc : ∀ i, cap i ∈ Set.Icc c₀ c₀ := fun i ↦ by rw [hcap i]; exact ⟨le_rfl, le_rfl⟩
  constructor
  · intro hMFG
    have hμ_prob := ((isMFGSolution_def P W cap lam sig cMax μ).mp hMFG).1
    obtain ⟨p₀, _⟩ := hμ_prob.exists_pos; have hsum := sum_tildeMu_mem_Icc hcap_Icc hμ_prob
    have hopt := isMaxOn_reducedPotential_of_isMFGSolution_of_posSemidef hcov hsig hc₀
      ⟨p₀.1, hcap p₀.1⟩ ⟨p₀.1, hcap p₀.1⟩ hcap_Icc hMFG hsum
    rw [le_antisymm hsum.2 hsum.1] at hopt; exact ⟨hμ_prob, hopt.1, hopt.2⟩
  · rintro ⟨hμ_prob, hw_mem, hw_max⟩
    rw [isMFGSolution_iff_variationalIneq_of_const_cap hc₀ hcap]
    refine ⟨hμ_prob, isFeasibleDensity_iff.mpr fun x ↦
        ((mem_feasibleSiteCapacitySet_iff.mp hw_mem).1 x).2, fun m hm_prob hm_feas ↦ ?_⟩
    rw [sum_payoffF_mul_eq_sum_tildeF_mul, sum_payoffF_mul_eq_sum_tildeF_mul]
    have hm_sum := sum_tildeMu_mem_Icc hcap_Icc hm_prob
    exact variationalIneq_tildeF_of_isMaxOn_reducedPotential hw_mem hw_max
      (tildeMu_mem_feasible (fun i ↦ by rw [hcap i]; exact hc₀.le) hm_prob hm_feas
        (le_antisymm hm_sum.2 hm_sum.1))

/-- Equivalence between MFG solutions and maximizers of `reducedPotential` in the
constant-capacity regime `∀ i, cap i = c₀` (`StaticMFG.tex:516`). -/
theorem isMFGSolution_iff_isMaxOn_reducedPotential_of_const_cap
    [Fintype ιC] [Fintype ιX] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax c₀ : ℝ}
    [IsFiniteMeasure P] (hW : ∀ x, MemLp (W x) 2 P) (hsig : 0 ≤ sig)
    (hc₀ : 0 < c₀) (hcap : ∀ i, cap i = c₀) (μ : ιC × ιX → ℝ) :
    IsMFGSolution P W cap lam sig cMax μ ↔ IsProbDist μ ∧
      tildeMu cap μ ∈ feasibleSiteCapacitySet ιX cMax c₀ ∧
      IsMaxOn (reducedPotential P W lam sig) (feasibleSiteCapacitySet ιX cMax c₀)
        (tildeMu cap μ) :=
  isMFGSolution_iff_isMaxOn_reducedPotential_of_const_cap_of_posSemidef
    (windCovMatrix_posSemidef P hW) hsig hc₀ hcap μ

/-- Unique aggregated site capacity $\tilde{\mu}$ in the constant-capacity positive-definite
regime (`StaticMFG.tex:516`). -/
theorem unique_tildeMu_isMFGSolution_of_const_cap_posDef
    [Fintype ιC] [Fintype ιX] [Nonempty ιC] [MeasurableSpace Ω]
    {P : Measure Ω} {W : ιX → Ω → ℝ} {cap : ιC → ℝ} {lam sig cMax c₀ : ℝ}
    (hsig : 0 < sig) (hcov : (windCovMatrix P W).PosDef) (hc₀ : 0 < c₀)
    (hcap : ∀ i, cap i = c₀) (hfeas : ∃ w₀ : ιX → ℝ, w₀ ∈ feasibleSiteCapacitySet ιX cMax c₀) :
    ∃! w : ιX → ℝ, ∃ μ : ιC × ιX → ℝ,
      IsMFGSolution P W cap lam sig cMax μ ∧ tildeMu cap μ = w := by
  classical
  obtain ⟨wStar, hwStar_qp, _⟩ :=
    existsUnique_isQPPrimalOpt_boxSum_of_posDef P W lam sig cMax c₀ hsig hcov hfeas
  have hwStar_opt := (isQPPrimalOpt_boxSum_iff_isMaxOn_reducedPotential P W lam sig cMax c₀
    wStar).mp hwStar_qp
  let i₀ : ιC := Classical.arbitrary ιC
  have hcap_Icc : ∀ i, cap i ∈ Set.Icc c₀ c₀ := fun i ↦ by rw [hcap i]; exact ⟨le_rfl, le_rfl⟩
  have hwStar_prop := mem_feasibleSiteCapacitySet_iff.mp hwStar_opt.1
  obtain ⟨μ₀, hμ₀_prob, hμ₀_tilde⟩ := exists_probDist_tildeMu_eq hc₀ ⟨i₀, hcap i₀⟩
    ⟨i₀, hcap i₀⟩ hcap_Icc (fun x ↦ (hwStar_prop.1 x).1) hwStar_prop.2.ge hwStar_prop.2.le
  have hMFG₀ := (isMFGSolution_iff_isMaxOn_reducedPotential_of_const_cap_of_posSemidef
    hcov.posSemidef hsig.le hc₀ hcap μ₀).mpr ⟨hμ₀_prob, hμ₀_tilde ▸ hwStar_opt.1,
      hμ₀_tilde ▸ hwStar_opt.2⟩
  refine ⟨wStar, ⟨μ₀, hMFG₀, hμ₀_tilde⟩, ?_⟩
  rintro w ⟨μ, hMFG, rfl⟩
  have hopt := (isMFGSolution_iff_isMaxOn_reducedPotential_of_const_cap_of_posSemidef
    hcov.posSemidef hsig.le hc₀ hcap μ).mp hMFG
  exact eq_of_isMaxOn_reducedPotential_of_posDef hsig hcov hopt.2.1 hopt.2.2
    hwStar_opt.1 hwStar_opt.2

/-- **Section 7 Policy-Restriction Monotonicity** (`StaticMFG.tex:1139-1164`). -/
theorem policyRestricted_reducedPotential_le [MeasurableSpace Ω]
    (P : Measure Ω) (W : ιX → Ω → ℝ) (lam sig cMax C : ℝ) (hcMax : 0 ≤ cMax)
    {S S' : Finset ιX} (hsub : S' ⊆ S) {w' : {x // x ∈ S'} → ℝ}
    (hw' : w' ∈ feasibleSiteCapacitySet {x // x ∈ S'} cMax C) :
    reducedPotential P (fun x : {x // x ∈ S'} ↦ W x.1) lam sig w' ≤
      sSup (reducedPotential P (fun x : {x // x ∈ S} ↦ W x.1) lam sig ''
        feasibleSiteCapacitySet {x // x ∈ S} cMax C) := by
  classical
  let wExt : {x // x ∈ S} → ℝ := fun x ↦ if hx : x.1 ∈ S' then w' ⟨x.1, hx⟩ else 0
  have hsum (f : ιX → ℝ) : (∑ x : {x // x ∈ S}, f x.1 * wExt x) =
      ∑ x : {x // x ∈ S'}, f x.1 * w' x :=
    (Finset.sum_of_injOn (fun x : {x // x ∈ S'} ↦ (⟨x.1, hsub x.2⟩ : {x // x ∈ S}))
      (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun y _ hy ↦ by simp [wExt, show y.1 ∉ S' from fun h ↦ hy ⟨⟨y.1, h⟩, by simp⟩])
      (fun x _ ↦ by simp [wExt, x.2])).symm
  have hmem : wExt ∈ feasibleSiteCapacitySet {x // x ∈ S} cMax C := by
    rw [mem_feasibleSiteCapacitySet_iff] at hw' ⊢
    have h1 := hsum (fun _ ↦ 1); simp only [one_mul] at h1
    refine ⟨fun x ↦ ?_, h1.trans hw'.2⟩
    by_cases hx : x.1 ∈ S' <;> simp only [wExt, hx, ↓reduceDIte]
    · exact hw'.1 ⟨x.1, hx⟩
    · exact ⟨le_rfl, hcMax⟩
  have heq : reducedPotential P (fun x : {x // x ∈ S} ↦ W x.1) lam sig wExt =
      reducedPotential P (fun x : {x // x ∈ S'} ↦ W x.1) lam sig w' := by
    rw [reducedPotential_apply, reducedPotential_apply]
    have hdot : (expectedCF P (fun x : {x // x ∈ S} ↦ W x.1) ⬝ᵥ wExt) =
        expectedCF P (fun x : {x // x ∈ S'} ↦ W x.1) ⬝ᵥ w' := by
      simpa [dotProduct, expectedCF_def] using hsum (expectedCF P W)
    have hquad : (wExt ⬝ᵥ (windCovMatrix P (fun x : {x // x ∈ S} ↦ W x.1) *ᵥ wExt)) =
        w' ⬝ᵥ (windCovMatrix P (fun x : {x // x ∈ S'} ↦ W x.1) *ᵥ w') := by
      simp only [dotProduct, Matrix.mulVec, windCovMatrix_apply]
      simp_rw [fun z : {x // x ∈ S} ↦ hsum (fun y ↦ covariance (W z.1) (W y) P)]
      simpa [mul_comm] using hsum (fun z ↦ ∑ y : {x // x ∈ S'}, covariance (W z) (W y.1) P * w' y)
    rw [hdot, hquad]
  have hbdd := ((isCompact_feasibleSiteCapacitySet cMax C).image
    (continuous_reducedPotential P (fun x : {x // x ∈ S} ↦ W x.1) lam sig)).bddAbove
  rw [← heq]; exact le_csSup hbdd ⟨wExt, hmem, rfl⟩

/-- Non-degenerate positive-definite witness on `Ω = Fin 3` with uniform probability,
heterogeneous capacities `cap = ![1, 2]`, `lam = 10`, `sig = 1`, `cMax = 3 / 2`, and `C = 2`,
exhibiting both a saturated site (`x = 0`) and an unsaturated positive site (`x = 1`),
`tildeF > 0`, and unique `Optimization.IsQPPrimalOpt`. -/
theorem exists_nondegenerate_mfg_potential_witness :
    ∃ (P : Measure (Fin 3))
      (W : Fin 2 → Fin 3 → ℝ) (cap : Fin 2 → ℝ) (lam sig cMax cMin cMaxCap C : ℝ)
      (μ : Fin 2 × Fin 2 → ℝ),
      IsProbabilityMeasure P ∧
      (∀ ω : Fin 3, MeasurableSet ({ω} : Set (Fin 3)) ∧ P {ω} = (3 : ℝ≥0∞)⁻¹) ∧
      (∀ x, MemLp (W x) 2 P) ∧
      0 < sig ∧ 0 < cMin ∧ cMin < cMaxCap ∧
      cMin ∈ Set.range cap ∧ cMaxCap ∈ Set.range cap ∧
      (∀ i, cap i ∈ Set.Icc cMin cMaxCap) ∧
      ∑ x, tildeMu cap μ x = C ∧ C ∈ Set.Icc cMin cMaxCap ∧
      (windCovMatrix P W).PosDef ∧
      IsMFGSolution P W cap lam sig cMax μ ∧
      tildeMu cap μ 0 = cMax ∧
      (0 < tildeMu cap μ 1 ∧ tildeMu cap μ 1 < cMax) ∧
      (∀ x, 0 < tildeF P W lam sig (tildeMu cap μ) x) ∧
      (∀ w, Optimization.IsQPPrimalOpt (sig • windCovMatrix P W) (-(lam • expectedCF P W))
        (boxSumMatrix (Fin 2)) (boxSumRhs cMax C) w ↔ w = tildeMu cap μ) := by
  let P : Measure (Fin 3) := (3 : ℝ≥0∞)⁻¹ • ∑ ω : Fin 3, Measure.dirac ω
  have hP_eval (s : Set (Fin 3)) :
      P s = (3 : ℝ≥0∞)⁻¹ * (Measure.dirac 0 s + Measure.dirac 1 s + Measure.dirac 2 s) := by
    simp only [P, smul_apply, smul_eq_mul, Fin.sum_univ_three, add_apply]
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [hP_eval]; simp only [Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply,
      show (1 : ℝ≥0∞) + 1 + 1 = 3 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  have hP_single (ω : Fin 3) : MeasurableSet ({ω} : Set (Fin 3)) ∧ P {ω} = (3 : ℝ≥0∞)⁻¹ :=
    ⟨measurableSet_singleton ω, by
      rw [hP_eval]; fin_cases ω <;> simp [Measure.dirac_apply' _ (measurableSet_singleton _)]⟩
  let W : Fin 2 → Fin 3 → ℝ := fun x ↦ if x = 0 then ![3, 0, 0] else ![0, 1, 0]
  let cap : Fin 2 → ℝ := ![1, 2]; let lam : ℝ := 10; let sig : ℝ := 1
  let cMax : ℝ := 3 / 2; let cMin : ℝ := 1; let cMaxCap : ℝ := 2; let C : ℝ := 2
  let μ : Fin 2 × Fin 2 → ℝ :=
    fun p ↦ if p = (1, 0) then 3 / 4 else if p = (1, 1) then 1 / 4 else 0
  have hint (f : Fin 3 → ℝ) : ∫ ω, f ω ∂P = (3 : ℝ)⁻¹ * ∑ ω : Fin 3, f ω := by
    have hi (ω : Fin 3) : Integrable f (Measure.dirac ω) := integrable_dirac (by simp)
    simp only [P, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul,
      Fin.sum_univ_three]
    rw [integral_add_measure ((hi 0).add_measure (hi 1)) (hi 2),
      integral_add_measure (hi 0) (hi 1)]; simp [add_assoc]
  have hmemLp : ∀ x, MemLp (W x) 2 P := fun x ↦
    MemLp.of_bound (Measurable.of_discrete (f := W x)).aestronglyMeasurable 3
      (Filter.Eventually.of_forall fun ω ↦ by fin_cases x <;> fin_cases ω <;> simp [W])
  have hE0 : expectedCF P W 0 = 1 := by rw [expectedCF_def, hint]; simp [W, Fin.sum_univ_three]
  have hE1 : expectedCF P W 1 = 1 / 3 := by
    rw [expectedCF_def, hint]; simp [W, Fin.sum_univ_three]
  have hC (x y : Fin 2) : windCovMatrix P W x y = (3 : ℝ)⁻¹ * (∑ ω : Fin 3, W x ω * W y ω) -
      ((3 : ℝ)⁻¹ * ∑ ω, W x ω) * ((3 : ℝ)⁻¹ * ∑ ω, W y ω) := by
    rw [windCovMatrix_apply, covariance_eq_sub (hmemLp x) (hmemLp y), hint, hint, hint]
    simp only [Pi.mul_apply]
  have hC00 : windCovMatrix P W 0 0 = 2 := by rw [hC]; simp [W, Fin.sum_univ_three]; norm_num
  have hC01 : windCovMatrix P W 0 1 = -1 / 3 := by rw [hC]; simp [W, Fin.sum_univ_three]; norm_num
  have hC10 : windCovMatrix P W 1 0 = -1 / 3 :=
    ((windCovMatrix_isSymm P W).apply 1 0).symm.trans hC01
  have hC11 : windCovMatrix P W 1 1 = 2 / 9 := by rw [hC]; simp [W, Fin.sum_univ_three]; norm_num
  have hC_pd : (windCovMatrix P W).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos (windCovMatrix_isSymm P W) fun v hv ↦ by
      rw [show star v ⬝ᵥ (windCovMatrix P W *ᵥ v) = ((6 * v 0 - v 1) ^ 2 + 3 * v 1 ^ 2) / 18 by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial,
          hC00, hC01, hC10, hC11]; ring]
      by_cases hv1 : v 1 = 0
      · rw [hv1]; nlinarith [sq_pos_of_ne_zero (fun h0 : v 0 = 0 ↦ hv (funext fun i ↦ by
          fin_cases i <;> simp [h0, hv1]))]
      · nlinarith [sq_nonneg (6 * v 0 - v 1), sq_pos_of_ne_zero hv1]
  have hμ_prob : IsProbDist μ := isProbDist_iff.mpr ⟨fun ⟨i, x⟩ ↦ by
    fin_cases i <;> fin_cases x <;> simp [μ]; norm_num,
    by simp [Fintype.sum_prod_type, Fin.sum_univ_two, μ]; norm_num⟩
  have hw0 : tildeMu cap μ 0 = 3 / 2 := by simp [tildeMu_apply, cap, μ]; norm_num
  have hw1 : tildeMu cap μ 1 = 1 / 2 := by simp [tildeMu_apply, cap, μ]; norm_num
  have hF0 : tildeF P W lam sig (tildeMu cap μ) 0 = 43 / 6 := by
    simp only [tildeF_apply, Fin.sum_univ_two, hE0, hC00, hC01, hw0, hw1, lam, sig]; norm_num
  have hF1 : tildeF P W lam sig (tildeMu cap μ) 1 = 67 / 18 := by
    simp only [tildeF_apply, Fin.sum_univ_two, hE1, hC10, hC11, hw0, hw1, lam, sig]; norm_num
  have hμ_pos {i x : Fin 2} (h : 0 < μ (i, x)) : i = 1 := by
    revert i h; rw [Fin.forall_fin_two]; exact ⟨fun h ↦ by simp [μ] at h, fun _ ↦ rfl⟩
  have hsat {x : Fin 2} (h : tildeMu cap μ x = cMax) : x = 0 := by
    revert x h; rw [Fin.forall_fin_two, hw0, hw1]; exact ⟨fun _ ↦ rfl, fun h ↦ by linarith⟩
  have hunsat {y : Fin 2} (h : tildeMu cap μ y < cMax) : y = 1 := by
    revert y h; rw [Fin.forall_fin_two, hw0, hw1]; exact ⟨fun h ↦ by linarith, fun _ ↦ rfl⟩
  have hMFG : IsMFGSolution P W cap lam sig cMax μ := by
    rw [isMFGSolution_iff]
    refine ⟨hμ_prob, by rw [Fin.forall_fin_two, hw0, hw1]; constructor <;> norm_num [cMax],
      fun x hx i hi ↦ ⟨fun j y hy ↦ ?_, fun j _ ↦ ?_⟩, fun x hx i hi j y hy ↦ ?_⟩
    · obtain rfl := hsat hx; obtain rfl := hμ_pos hi; obtain rfl := hunsat hy; revert j
      rw [Fin.forall_fin_two]; simp only [payoffF_apply, hF0, hF1, cap]; constructor <;> norm_num
    · obtain rfl := hsat hx; obtain rfl := hμ_pos hi; revert j
      rw [Fin.forall_fin_two]; simp only [payoffF_apply, hF0, cap]
      constructor <;> intro _ <;> norm_num
    · obtain rfl := hunsat hx; obtain rfl := hμ_pos hi; obtain rfl := hunsat hy; revert j
      rw [Fin.forall_fin_two]; simp only [payoffF_apply, hF1, cap]; constructor <;> norm_num
  have hsum_eq : ∑ x : Fin 2, tildeMu cap μ x = C := by
    simp only [Fin.sum_univ_two, hw0, hw1, C]; norm_num
  have hcap_Icc : ∀ i : Fin 2, cap i ∈ Set.Icc cMin cMaxCap := fun i ↦ by
    fin_cases i <;> simp [cap, cMin, cMaxCap]
  have hopt := isMaxOn_reducedPotential_of_isMFGSolution (cMin := cMin) (cMaxCap := cMaxCap)
    hmemLp (by norm_num [sig]) (by norm_num [cMin]) ⟨0, rfl⟩ ⟨1, rfl⟩ hcap_Icc hMFG
    (hsum_eq ▸ ⟨by norm_num [cMin, C], by norm_num [cMaxCap, C]⟩)
  rw [hsum_eq] at hopt
  have hqp := (isQPPrimalOpt_boxSum_iff_isMaxOn_reducedPotential P W lam sig cMax C
    (tildeMu cap μ)).mpr hopt
  refine ⟨P, W, cap, lam, sig, cMax, cMin, cMaxCap, C, μ, hP_prob, hP_single, hmemLp,
    by norm_num [sig], by norm_num [cMin], by norm_num [cMin, cMaxCap], ⟨0, rfl⟩, ⟨1, rfl⟩,
    hcap_Icc, hsum_eq, ⟨by norm_num [cMin, C], by norm_num [cMaxCap, C]⟩, hC_pd, hMFG, hw0,
    ⟨by rw [hw1]; norm_num, by rw [hw1]; norm_num [cMax]⟩,
    by rw [Fin.forall_fin_two, hF0, hF1]; norm_num,
    fun w ↦ ⟨fun hw ↦ Optimization.eq_of_isQPPrimalOpt_of_posDef
      (posDef_smul hC_pd (by norm_num [sig])) hw hqp, fun hw ↦ hw ▸ hqp⟩⟩

end QPToMFGAndPolicyMonotonicity

end Papers.arxiv_2607_03976
