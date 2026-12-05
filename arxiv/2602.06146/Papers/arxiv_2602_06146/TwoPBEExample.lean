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

public import Papers.arxiv_2602_06146.TwoPBE

import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Numerical Two-State Example and Section 3.2 Erratum Witness

Formalization under standard Lean axioms of the Section 3.2 two-state, two-action,
$\gamma = 3 / 4$ numerical MDP from Prashant Mehta and Sean Meyn, *Optimistic Training and
Convergence of Q-Learning -- Extended Version* (`arXiv:2602.06146v1`, lines 3430--3478): exact
rational fixed points `exampleQStarExact` and `exampleQgExact`, joint verification of all
hypotheses of `prop_twoPBE`, `prop_twoPBE_epsGreedy`, and `prop_twoPBE_msbe`, and Erratum 3 on
$Q^\blacklozenge(0, 0)$.

## Main declarations

* `Papers.arxiv_2602_06146.exampleP`, `Papers.arxiv_2602_06146.exampleC`,
  `Papers.arxiv_2602_06146.exampleCg`, `Papers.arxiv_2602_06146.exampleGamma`,
  `Papers.arxiv_2602_06146.exampleNu`, `Papers.arxiv_2602_06146.examplePhiStar`,
  `Papers.arxiv_2602_06146.examplePhiG`, `Papers.arxiv_2602_06146.exampleQStarExact`,
  `Papers.arxiv_2602_06146.exampleQgExact`.
* `Papers.arxiv_2602_06146.mdpOptimalQValue_exampleC_eq`,
  `Papers.arxiv_2602_06146.mdpOptimalQValue_exampleCg_eq`,
  `Papers.arxiv_2602_06146.erratum_twoPBE_example_Qg_entry`.
* `Papers.arxiv_2602_06146.twoPBE_example_witness`,
  `Papers.arxiv_2602_06146.twoPBE_epsGreedy_example_witness`,
  `Papers.arxiv_2602_06146.twoPBE_msbe_example_witness`.

## Source correspondence & errata

Corresponds to Section 3.2 (`\label{s:numPBE}`, lines 3430--3478) and Section 3.3 (line 3538) of
`WhyQ_Feb5_arxiv.tex` (`arXiv:2602.06146v1`). Line 3471 prints
$Q^\blacklozenge(0, 0) = 3.5603$, a leading-digit typo for $6.5603$ ($175890583 / 26811250$),
verified in `erratum_twoPBE_example_Qg_entry`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Topology
open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2602_06146

/-! ### 1. Concrete Two-State, Two-Action Example Data and Exact Fixed Points -/

section TwoPBEExampleData

/-- Transition kernel $P$ on `Fin 2 × Fin 2 → Fin 2 → ℝ` from Section 3.2. -/
noncomputable def exampleP (x u x' : Fin 2) : ℝ :=
  if u = 0 then ![![2164 / 10000, 7836 / 10000], ![8437 / 10000, 1563 / 10000]] x x'
  else ![![6077 / 10000, 3923 / 10000], ![3130 / 10000, 6870 / 10000]] x x'

/-- Definitional formula for `exampleP`. -/
lemma exampleP_def : exampleP = fun x u x' : Fin 2 ↦
    if u = 0 then ![![2164 / 10000, 7836 / 10000], ![8437 / 10000, 1563 / 10000]] x x'
    else ![![6077 / 10000, 3923 / 10000], ![3130 / 10000, 6870 / 10000]] x x' := by rfl

/-- Pointwise evaluation of `exampleP`. -/
@[simp] lemma exampleP_apply (x u x' : Fin 2) : exampleP x u x' =
    if u = 0 then ![![2164 / 10000, 7836 / 10000], ![8437 / 10000, 1563 / 10000]] x x'
    else ![![6077 / 10000, 3923 / 10000], ![3130 / 10000, 6870 / 10000]] x x' := by rfl

/-- Primary one-step cost function $c$ from Section 3.2. -/
noncomputable def exampleC : Fin 2 → Fin 2 → ℝ :=
  ![![33346 / 10000, 10275 / 10000], ![23374 / 10000, 2424 / 10000]]

/-- Definitional formula for `exampleC`. -/
lemma exampleC_def :
    exampleC = ![![33346 / 10000, 10275 / 10000], ![23374 / 10000, 2424 / 10000]] := by rfl

/-- Pointwise evaluation of `exampleC`. -/
@[simp] lemma exampleC_apply (x u : Fin 2) : exampleC x u =
    ![![33346 / 10000, 10275 / 10000], ![23374 / 10000, 2424 / 10000]] x u := by rfl

/-- Auxiliary one-step cost function $c_g$ from Section 3.2. -/
noncomputable def exampleCg : Fin 2 → Fin 2 → ℝ :=
  ![![33346 / 10000, 44942 / 10000], ![8280 / 10000, 2424 / 10000]]

/-- Definitional formula for `exampleCg`. -/
lemma exampleCg_def :
    exampleCg = ![![33346 / 10000, 44942 / 10000], ![8280 / 10000, 2424 / 10000]] := by rfl

/-- Pointwise evaluation of `exampleCg`. -/
@[simp] lemma exampleCg_apply (x u : Fin 2) : exampleCg x u =
    ![![33346 / 10000, 44942 / 10000], ![8280 / 10000, 2424 / 10000]] x u := by rfl

/-- Discount factor $\gamma = 3 / 4 = 0.75$ from Section 3.2. -/
noncomputable def exampleGamma : ℝ := 3 / 4

/-- Definitional formula for `exampleGamma`. -/
lemma exampleGamma_def : exampleGamma = 3 / 4 := by rfl

/-- Uniform exploration distribution $\nu = (1 / 2, 1 / 2)$ on `Fin 2`. -/
noncomputable def exampleNu : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Definitional formula for `exampleNu`. -/
lemma exampleNu_def : exampleNu = fun _ ↦ 1 / 2 := by rfl

/-- Pointwise evaluation of `exampleNu`. -/
@[simp] lemma exampleNu_apply (u : Fin 2) : exampleNu u = 1 / 2 := by rfl

/-- Optimal greedy policy $\phi^\star(x) \equiv 1$ for `exampleC`. -/
def examplePhiStar : Fin 2 → Fin 2 := fun _ ↦ 1

/-- Definitional formula for `examplePhiStar`. -/
lemma examplePhiStar_def : examplePhiStar = fun _ ↦ 1 := by rfl

/-- Pointwise evaluation of `examplePhiStar`. -/
@[simp] lemma examplePhiStar_apply (x : Fin 2) : examplePhiStar x = 1 := by rfl

/-- Spurious greedy policy $\phi^\blacklozenge(x) = x$ for `exampleCg`. -/
def examplePhiG : Fin 2 → Fin 2 := id

/-- Definitional formula for `examplePhiG`. -/
lemma examplePhiG_def : examplePhiG = id := by rfl

/-- Pointwise evaluation of `examplePhiG`. -/
@[simp] lemma examplePhiG_apply (x : Fin 2) : examplePhiG x = x := by rfl

/-- Exact rational optimal $Q^\star$-function for `(exampleP, exampleC, exampleGamma)`. -/
noncomputable def exampleQStarExact (z : Fin 2 × Fin 2) : ℝ :=
  ![![192218453 / 38948750, 113880153 / 38948750],
    ![274955609 / 62318000, 74625153 / 38948750]] z.1 z.2

/-- Definitional formula for `exampleQStarExact`. -/
lemma exampleQStarExact_def : exampleQStarExact = fun z : Fin 2 × Fin 2 ↦
    ![![192218453 / 38948750, 113880153 / 38948750],
      ![274955609 / 62318000, 74625153 / 38948750]] z.1 z.2 := by rfl

/-- Pointwise evaluation of `exampleQStarExact`. -/
@[simp] lemma exampleQStarExact_apply (z : Fin 2 × Fin 2) : exampleQStarExact z =
    ![![192218453 / 38948750, 113880153 / 38948750],
      ![274955609 / 62318000, 74625153 / 38948750]] z.1 z.2 := by rfl

/-- Exact rational optimal $Q^\blacklozenge$-function for `(exampleP, exampleCg, exampleGamma)`.
-/
noncomputable def exampleQgExact (z : Fin 2 × Fin 2) : ℝ :=
  ![![175890583 / 26811250, 1837343947 / 214490000],
    ![1160444589 / 214490000, 98585583 / 26811250]] z.1 z.2

/-- Definitional formula for `exampleQgExact`. -/
lemma exampleQgExact_def : exampleQgExact = fun z : Fin 2 × Fin 2 ↦
    ![![175890583 / 26811250, 1837343947 / 214490000],
      ![1160444589 / 214490000, 98585583 / 26811250]] z.1 z.2 := by rfl

/-- Pointwise evaluation of `exampleQgExact`. -/
@[simp] lemma exampleQgExact_apply (z : Fin 2 × Fin 2) : exampleQgExact z =
    ![![175890583 / 26811250, 1837343947 / 214490000],
      ![1160444589 / 214490000, 98585583 / 26811250]] z.1 z.2 := by rfl

/-- `exampleP` is a valid MDP transition kernel on `Fin 2`. -/
theorem exampleP_isMDPTransitionKernel : IsMDPTransitionKernel exampleP := by
  rw [isMDPTransitionKernel_iff]; intro u
  exact ⟨fun x x' ↦ by fin_cases u <;> fin_cases x <;> fin_cases x' <;> norm_num,
    fun x ↦ by fin_cases u <;> fin_cases x <;> norm_num [Fin.sum_univ_two]⟩

/-- `exampleNu` is a probability distribution on `Fin 2`. -/
theorem exampleNu_isProbDist : IsProbDist exampleNu :=
  ⟨fun u ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩

/-- Positivity of `exampleGamma`. -/
lemma exampleGamma_pos : 0 < exampleGamma := by norm_num [exampleGamma_def]

/-- Strict contraction `exampleGamma < 1`. -/
lemma exampleGamma_lt_one : exampleGamma < 1 := by norm_num [exampleGamma_def]

private lemma inf'_fin2 (f : Fin 2 → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty f = min (f 0) (f 1) :=
  le_antisymm
    (le_min (Finset.inf'_le _ (Finset.mem_univ 0)) (Finset.inf'_le _ (Finset.mem_univ 1)))
    ((Finset.le_inf'_iff _ _).mpr fun b _ ↦ by
      fin_cases b <;> [exact min_le_left _ _; exact min_le_right _ _])

/-- Exact Bellman fixed-point verification for `exampleQStarExact`. -/
theorem mdpBellmanQOp_exampleQStarExact :
    mdpBellmanQOp exampleP exampleC exampleGamma exampleQStarExact = exampleQStarExact := by
  ext ⟨x, u⟩
  rw [mdpBellmanQOp_apply, Fin.sum_univ_two, inf'_fin2, inf'_fin2, exampleGamma_def]
  have hmin0 : min (exampleQStarExact (0, 0)) (exampleQStarExact (0, 1)) =
      113880153 / 38948750 := by simp only [exampleQStarExact_apply]; norm_num
  have hmin1 : min (exampleQStarExact (1, 0)) (exampleQStarExact (1, 1)) =
      74625153 / 38948750 := by simp only [exampleQStarExact_apply]; norm_num
  rw [hmin0, hmin1]; fin_cases x <;> fin_cases u <;> norm_num

/-- `mdpOptimalQValue exampleP exampleC exampleGamma` equals `exampleQStarExact`. -/
theorem mdpOptimalQValue_exampleC_eq :
    mdpOptimalQValue exampleP exampleC exampleGamma = exampleQStarExact :=
  (eq_mdpOptimalQValue_of_fixedPt exampleP_isMDPTransitionKernel exampleC
    exampleGamma_pos.le exampleGamma_lt_one mdpBellmanQOp_exampleQStarExact).symm

/-- Exact Bellman fixed-point verification for `exampleQgExact`. -/
theorem mdpBellmanQOp_exampleQgExact :
    mdpBellmanQOp exampleP exampleCg exampleGamma exampleQgExact = exampleQgExact := by
  ext ⟨x, u⟩
  rw [mdpBellmanQOp_apply, Fin.sum_univ_two, inf'_fin2, inf'_fin2, exampleGamma_def]
  have hmin0 : min (exampleQgExact (0, 0)) (exampleQgExact (0, 1)) =
      175890583 / 26811250 := by simp only [exampleQgExact_apply]; norm_num
  have hmin1 : min (exampleQgExact (1, 0)) (exampleQgExact (1, 1)) =
      98585583 / 26811250 := by simp only [exampleQgExact_apply]; norm_num
  rw [hmin0, hmin1]; fin_cases x <;> fin_cases u <;> norm_num

/-- `mdpOptimalQValue exampleP exampleCg exampleGamma` equals `exampleQgExact`. -/
theorem mdpOptimalQValue_exampleCg_eq :
    mdpOptimalQValue exampleP exampleCg exampleGamma = exampleQgExact :=
  (eq_mdpOptimalQValue_of_fixedPt exampleP_isMDPTransitionKernel exampleCg
    exampleGamma_pos.le exampleGamma_lt_one mdpBellmanQOp_exampleQgExact).symm

/-- **Erratum 3 (`arXiv:2602.06146v1`, line 3471)**: the printed entry
$Q^\blacklozenge(0, 0) = 3.5603$ has a leading-digit typo; the exact optimal $Q$-value satisfies
$6.5603 < Q^\blacklozenge(0, 0) < 6.5604$ and $Q^\blacklozenge(0, 0) \neq 3.5603$. -/
theorem erratum_twoPBE_example_Qg_entry :
    (65603 / 10000 : ℝ) < mdpOptimalQValue exampleP exampleCg (3 / 4) (0, 0) ∧
    mdpOptimalQValue exampleP exampleCg (3 / 4) (0, 0) < (65604 / 10000 : ℝ) ∧
    mdpOptimalQValue exampleP exampleCg (3 / 4) (0, 0) ≠ (35603 / 10000 : ℝ) := by
  rw [← exampleGamma_def, mdpOptimalQValue_exampleCg_eq]
  simp only [exampleQgExact_apply]; norm_num

end TwoPBEExampleData

/-! ### 2. Verification of All Proposition Hypotheses -/

section TwoPBEExampleHypotheses

/-- `examplePhiStar` is greedy for `twoBasis` at `thetaStar2`. -/
theorem examplePhiStar_isGreedy :
    IsGreedyPolicy (twoBasis exampleP exampleC exampleCg exampleGamma)
      thetaStar2 examplePhiStar := by
  rw [isGreedyPolicy_iff_le]; intro x u
  simp only [linearQ_thetaStar2, mdpOptimalQValue_exampleC_eq]
  fin_cases x <;> fin_cases u <;> norm_num

/-- `examplePhiG` is greedy for `twoBasis` at `thetaDiamond2 1`. -/
theorem examplePhiG_isGreedy :
    IsGreedyPolicy (twoBasis exampleP exampleC exampleCg exampleGamma)
      (thetaDiamond2 1) examplePhiG := by
  rw [isGreedyPolicy_iff_le]; intro x u
  simp only [linearQ_thetaDiamond2, one_mul, mdpOptimalQValue_exampleCg_eq]
  fin_cases x <;> fin_cases u <;> norm_num

/-- `thetaStar2` lies in the policy-continuity region of `twoBasis`. -/
theorem thetaStar2_mem_policyContinuityRegion :
    thetaStar2 ∈ policyContinuityRegion (twoBasis exampleP exampleC exampleCg exampleGamma) := by
  rw [mem_policyContinuityRegion_iff]; intro x
  refine ⟨examplePhiStar x, fun u hu ↦ ?_⟩
  simp only [linearQ_thetaStar2, mdpOptimalQValue_exampleC_eq]
  fin_cases x <;> fin_cases u <;> first | exact absurd rfl hu | norm_num

/-- `thetaDiamond2 1` lies in the policy-continuity region of `twoBasis`. -/
theorem thetaDiamond2_one_mem_policyContinuityRegion :
    thetaDiamond2 1 ∈
      policyContinuityRegion (twoBasis exampleP exampleC exampleCg exampleGamma) := by
  rw [mem_policyContinuityRegion_iff]; intro x
  refine ⟨examplePhiG x, fun u hu ↦ ?_⟩
  simp only [linearQ_thetaDiamond2, one_mul, mdpOptimalQValue_exampleCg_eq]
  fin_cases x <;> fin_cases u <;> first | exact absurd rfl hu | norm_num

private lemma exampleP_pos (x u x' : Fin 2) : 0 < exampleP x u x' := by
  fin_cases u <;> fin_cases x <;> fin_cases x' <;> norm_num

private lemma pow_pos_of_pos {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {M : Matrix S S ℝ} (hpos : ∀ i j, 0 < M i j) :
    ∀ k : ℕ, 1 ≤ k → ∀ i j, 0 < (M ^ k) i j
  | 0, hk, _, _ => by omega
  | 1, _, i, j => by simpa using hpos i j
  | k + 2, _, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_pos
      (fun m _ ↦ mul_pos (pow_pos_of_pos hpos (k + 1) (by omega) i m) (hpos m j))
      Finset.univ_nonempty

private lemma isUnichain_of_pos {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (hpos : ∀ i j, 0 < M i j) :
    M.IsUnichain := by
  obtain ⟨y₀⟩ := ‹Nonempty S›
  exact (Matrix.isUnichain_iff_exists_forall_pow_pos hM).mpr
    ⟨y₀, fun x ↦ ⟨1, pow_pos_of_pos hpos 1 le_rfl x y₀⟩⟩

private lemma isAperiodicUnichain_of_pos {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {M : Matrix S S ℝ} (hM : IsStochasticMatrix M) (hpos : ∀ i j, 0 < M i j) :
    IsAperiodicUnichain M :=
  ⟨isUnichain_of_pos hM hpos, fun x _ ↦ ⟨1, fun k hk ↦ pow_pos_of_pos hpos k hk x x⟩⟩

private noncomputable def stat2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Fin 2 → ℝ :=
  fun j ↦ if j = 0 then M 1 0 / (M 0 1 + M 1 0) else M 0 1 / (M 0 1 + M 1 0)

private lemma stationary_eq_stat2_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : M.IsUnichain) (hpos : ∀ i j, 0 < M i j) :
    hU.stationary = stat2 M := by
  have hd_pos : 0 < M 0 1 + M 1 0 := add_pos (hpos 0 1) (hpos 1 0)
  have hprob : IsProbDist (stat2 M) :=
    ⟨fun j ↦ by simp only [stat2]; split_ifs <;> exact div_nonneg (hpos _ _).le hd_pos.le, by
      rw [Fin.sum_univ_two]; simp only [stat2, Fin.isValue, ↓reduceIte, one_ne_zero]
      field_simp [hd_pos.ne']; ring⟩
  have hstat : IsStationaryMeasure M (stat2 M) := by
    rw [isStationaryMeasure_iff]; funext j
    have hrow0 : M 0 0 + M 0 1 = 1 := by
      simpa [Fin.sum_univ_two] using hU.isStochasticMatrix.row_sum 0
    have hrow1 : M 1 0 + M 1 1 = 1 := by
      simpa [Fin.sum_univ_two] using hU.isStochasticMatrix.row_sum 1
    rw [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    fin_cases j
    · change stat2 M 0 * M 0 0 + stat2 M 1 * M 1 0 = stat2 M 0
      have hM00 : M 0 0 = 1 - M 0 1 := by linarith
      simp only [stat2, Fin.isValue, ↓reduceIte, one_ne_zero]
      rw [hM00]; field_simp [hd_pos.ne']; ring
    · change stat2 M 0 * M 0 1 + stat2 M 1 * M 1 1 = stat2 M 1
      have hM11 : M 1 1 = 1 - M 1 0 := by linarith
      simp only [stat2, Fin.isValue, one_ne_zero, ↓reduceIte]
      rw [hM11]; field_simp [hd_pos.ne']; ring
  exact (hU.eq_stationary hprob hstat).symm

private lemma stationary_pos_of_pos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hU : M.IsUnichain) (hpos : ∀ i j, 0 < M i j) (j : Fin 2) :
    0 < hU.stationary j := by
  rw [stationary_eq_stat2_of_pos hU hpos]
  have hd_pos : 0 < M 0 1 + M 1 0 := add_pos (hpos 0 1) (hpos 1 0)
  simp only [stat2]; split_ifs <;> exact div_pos (hpos _ _) hd_pos

private lemma posDef_autocorrelationMatrix_of_two_pos {S A : Type*} [Fintype S] [Fintype A]
    {ψ : S × A → EuclideanSpace ℝ (Fin 2)} {ϖ : S × A → ℝ}
    (hϖ_nn : ∀ z, 0 ≤ ϖ z) {z₁ z₂ : S × A} (hz₁ : 0 < ϖ z₁) (hz₂ : 0 < ϖ z₂)
    (hdet : ψ z₁ 0 * ψ z₂ 1 - ψ z₂ 0 * ψ z₁ 1 ≠ 0) :
    (autocorrelationMatrix ψ ϖ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_autocorrelationMatrix ψ ϖ, fun y hy ↦ ?_⟩
  let ŷ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 y
  have hq : y ⬝ᵥ (autocorrelationMatrix ψ ϖ *ᵥ y) = ∑ z : S × A, ϖ z * ⟪ŷ, ψ z⟫_ℝ ^ 2 :=
    dotProduct_autocorrelationMatrix_mulVec ψ ϖ ŷ
  simp only [star_trivial]; rw [hq]
  have hnn : ∀ z ∈ (Finset.univ : Finset (S × A)), 0 ≤ ϖ z * ⟪ŷ, ψ z⟫_ℝ ^ 2 :=
    fun z _ ↦ mul_nonneg (hϖ_nn z) (sq_nonneg _)
  refine lt_of_le_of_ne (Finset.sum_nonneg hnn) (fun h0 ↦ ?_)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0.symm
  have h1 : ⟪ŷ, ψ z₁⟫_ℝ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall z₁ (Finset.mem_univ z₁))).resolve_left hz₁.ne')
  have h2 : ⟪ŷ, ψ z₂⟫_ℝ = 0 :=
    sq_eq_zero_iff.mp ((mul_eq_zero.mp (hall z₂ (Finset.mem_univ z₂))).resolve_left hz₂.ne')
  rw [PiLp.inner_apply, Fin.sum_univ_two] at h1 h2
  simp only [ŷ, RCLike.inner_apply, conj_trivial] at h1 h2
  have hy0 : y 0 * (ψ z₁ 0 * ψ z₂ 1 - ψ z₂ 0 * ψ z₁ 1) = 0 := by
    linear_combination ψ z₂ 1 * h1 - ψ z₁ 1 * h2
  have hy1 : y 1 * (ψ z₁ 0 * ψ z₂ 1 - ψ z₂ 0 * ψ z₁ 1) = 0 := by
    linear_combination -ψ z₂ 0 * h1 + ψ z₁ 0 * h2
  have h00 : y 0 = 0 := (mul_eq_zero.mp hy0).resolve_right hdet
  have h01 : y 1 = 0 := (mul_eq_zero.mp hy1).resolve_right hdet
  exact hy (by ext i; fin_cases i <;> assumption)

private lemma exampleW_pos (i j : Fin 2) :
    0 < mdpPolicyTransitionMatrix exampleP (obliviousPolicyMatrix exampleNu) i j := by
  rw [mdpPolicyTransitionMatrix_apply, Fin.sum_univ_two]
  simp only [obliviousPolicyMatrix_apply, exampleNu_apply]
  exact add_pos (mul_pos (exampleP_pos i 0 j) (by norm_num))
    (mul_pos (exampleP_pos i 1 j) (by norm_num))

/-- The oblivious transition matrix under `exampleNu` is an aperiodic unichain. -/
theorem exampleW_isAperiodicUnichain :
    IsAperiodicUnichain (mdpPolicyTransitionMatrix exampleP (obliviousPolicyMatrix exampleNu)) :=
  isAperiodicUnichain_of_pos
    (isStochasticMatrix_mdpPolicyTransitionMatrix exampleP_isMDPTransitionKernel
      (isStochasticMatrix_obliviousPolicyMatrix exampleNu_isProbDist)) exampleW_pos

/-- Every deterministic policy induced by `exampleP` is unichain (all entries are positive). -/
theorem example_isUnichain_all :
    ∀ θ φ, IsGreedyPolicy (twoBasis exampleP exampleC exampleCg exampleGamma) θ φ →
      (mdpPolicyTransitionMatrix exampleP (deterministicPolicyMatrix φ)).IsUnichain :=
  fun _ φ _ ↦ isUnichain_of_pos
    (isStochasticMatrix_mdpPolicyTransitionMatrix exampleP_isMDPTransitionKernel
      (isStochasticMatrix_deterministicPolicyMatrix φ))
    fun i j ↦ by
      rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
      exact exampleP_pos i (φ i) j

private lemma twoBasis_det_00_11 :
    twoBasis exampleP exampleC exampleCg exampleGamma (0, 0) 0 *
        twoBasis exampleP exampleC exampleCg exampleGamma (1, 1) 1 -
      twoBasis exampleP exampleC exampleCg exampleGamma (1, 1) 0 *
        twoBasis exampleP exampleC exampleCg exampleGamma (0, 0) 1 ≠ 0 := by
  simp only [twoBasis_apply_zero, twoBasis_apply_one, mdpOptimalQValue_exampleC_eq,
    mdpOptimalQValue_exampleCg_eq, exampleQStarExact_apply, exampleQgExact_apply]
  norm_num

private lemma twoBasis_det_01_11 :
    twoBasis exampleP exampleC exampleCg exampleGamma (0, 1) 0 *
        twoBasis exampleP exampleC exampleCg exampleGamma (1, 1) 1 -
      twoBasis exampleP exampleC exampleCg exampleGamma (1, 1) 0 *
        twoBasis exampleP exampleC exampleCg exampleGamma (0, 1) 1 ≠ 0 := by
  simp only [twoBasis_apply_zero, twoBasis_apply_one, mdpOptimalQValue_exampleC_eq,
    mdpOptimalQValue_exampleCg_eq, exampleQStarExact_apply, exampleQgExact_apply]
  norm_num

/-- Positive definiteness of the oblivious autocorrelation matrix $R_{\mathcal{W}}$. -/
theorem exampleW_autocorrelation_posDef :
    (autocorrelationMatrix (twoBasis exampleP exampleC exampleCg exampleGamma)
      (jointStationaryOfState exampleW_isAperiodicUnichain.isUnichain.stationary
        (obliviousPolicyMatrix exampleNu))).PosDef := by
  have hstat_pos : ∀ j, 0 < exampleW_isAperiodicUnichain.isUnichain.stationary j :=
    stationary_pos_of_pos exampleW_isAperiodicUnichain.isUnichain exampleW_pos
  have hϖ_pos : ∀ z : Fin 2 × Fin 2, 0 < jointStationaryOfState
      exampleW_isAperiodicUnichain.isUnichain.stationary (obliviousPolicyMatrix exampleNu) z :=
    fun z ↦ by
      rw [jointStationaryOfState_apply, obliviousPolicyMatrix_apply, exampleNu_apply]
      exact mul_pos (hstat_pos z.1) (by norm_num)
  exact posDef_autocorrelationMatrix_of_two_pos (fun z ↦ (hϖ_pos z).le)
    (hϖ_pos (0, 0)) (hϖ_pos (1, 1)) twoBasis_det_00_11

private lemma det_autocorrelation_posDef {φ : Fin 2 → Fin 2}
    (hU : (mdpPolicyTransitionMatrix exampleP (deterministicPolicyMatrix φ)).IsUnichain)
    (hdet : twoBasis exampleP exampleC exampleCg exampleGamma (0, φ 0) 0 *
        twoBasis exampleP exampleC exampleCg exampleGamma (1, φ 1) 1 -
      twoBasis exampleP exampleC exampleCg exampleGamma (1, φ 1) 0 *
        twoBasis exampleP exampleC exampleCg exampleGamma (0, φ 0) 1 ≠ 0) :
    (autocorrelationMatrix (twoBasis exampleP exampleC exampleCg exampleGamma)
      (jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ))).PosDef := by
  have hMpos : ∀ i j,
      0 < mdpPolicyTransitionMatrix exampleP (deterministicPolicyMatrix φ) i j := fun i j ↦ by
    rw [mdpPolicyTransitionMatrix_deterministicPolicyMatrix]
    exact exampleP_pos i (φ i) j
  have hstat_pos : ∀ j, 0 < hU.stationary j := stationary_pos_of_pos hU hMpos
  have hϖ_nn : ∀ z : Fin 2 × Fin 2,
      0 ≤ jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ) z := fun z ↦
    mul_nonneg (hU.isProbDist_stationary.nonneg z.1)
      ((isStochasticMatrix_deterministicPolicyMatrix φ).nonneg z.1 z.2)
  have hz (x : Fin 2) :
      0 < jointStationaryOfState hU.stationary (deterministicPolicyMatrix φ) (x, φ x) := by
    rw [jointStationaryOfState_apply, deterministicPolicyMatrix_apply_self, mul_one]
    exact hstat_pos x
  exact posDef_autocorrelationMatrix_of_two_pos hϖ_nn (hz 0) (hz 1) hdet

/-- Positive definiteness of the on-policy autocorrelation matrix $R_\star$ at $\theta^\star$. -/
theorem exampleStar_autocorrelation_posDef :
    (autocorrelationMatrix (twoBasis exampleP exampleC exampleCg exampleGamma)
      (jointStationaryOfState
        (example_isUnichain_all thetaStar2 examplePhiStar examplePhiStar_isGreedy).stationary
        (deterministicPolicyMatrix examplePhiStar))).PosDef :=
  det_autocorrelation_posDef
    (example_isUnichain_all thetaStar2 examplePhiStar examplePhiStar_isGreedy) twoBasis_det_01_11

/-- Positive definiteness of the on-policy autocorrelation matrix $R_g$ at $\theta^\blacklozenge$.
-/
theorem exampleG_autocorrelation_posDef :
    (autocorrelationMatrix (twoBasis exampleP exampleC exampleCg exampleGamma)
      (jointStationaryOfState
        (example_isUnichain_all (thetaDiamond2 1) examplePhiG examplePhiG_isGreedy).stationary
        (deterministicPolicyMatrix examplePhiG))).PosDef :=
  det_autocorrelation_posDef
    (example_isUnichain_all (thetaDiamond2 1) examplePhiG examplePhiG_isGreedy) twoBasis_det_00_11

private lemma example_onPolicy_term_eq_zero
    (πs : Fin 2 → ℝ) (z : Fin 2 × Fin 2) :
    jointStationaryOfState πs (deterministicPolicyMatrix examplePhiG) z *
      bellmanResidual exampleP exampleC exampleGamma
        (twoBasis exampleP exampleC exampleCg exampleGamma) (thetaDiamond2 1) z.1 z.2 = 0 := by
  rw [bellmanResidual_thetaDiamond2_eq exampleP_isMDPTransitionKernel exampleC exampleCg
    exampleGamma_pos.le exampleGamma_lt_one (by norm_num : (0 : ℝ) ≤ 1)]
  rcases z with ⟨x, u⟩
  rw [jointStationaryOfState_apply, deterministicPolicyMatrix_apply, examplePhiG_apply]
  fin_cases x <;> fin_cases u <;> simp

/-- Exact vanishing of the on-policy PBE mean flow at $\theta^\blacklozenge(1) = (0, 1)$. -/
theorem example_pbeMeanFlow_thetaDiamond2_eq_zero :
    pbeMeanFlow exampleP exampleC exampleGamma
      (twoBasis exampleP exampleC exampleCg exampleGamma)
      (jointStationaryOfState
        (example_isUnichain_all (thetaDiamond2 1) examplePhiG examplePhiG_isGreedy).stationary
        (deterministicPolicyMatrix examplePhiG)) (thetaDiamond2 1) = 0 := by
  rw [pbeMeanFlow_def]
  exact Finset.sum_eq_zero fun z _ ↦ by
    rw [example_onPolicy_term_eq_zero, zero_smul]

/-- Exact vanishing of the on-policy MSBE mean flow at $\theta^\blacklozenge(1) = (0, 1)$. -/
theorem example_msbeMeanFlow_thetaDiamond2_eq_zero :
    msbeMeanFlow exampleP exampleC exampleGamma
      (twoBasis exampleP exampleC exampleCg exampleGamma)
      (jointStationaryOfState
        (example_isUnichain_all (thetaDiamond2 1) examplePhiG examplePhiG_isGreedy).stationary
        (deterministicPolicyMatrix examplePhiG)) examplePhiG (thetaDiamond2 1) = 0 := by
  change ∑ z : Fin 2 × Fin 2, _ = 0
  exact Finset.sum_eq_zero fun z _ ↦ by
    rw [example_onPolicy_term_eq_zero, zero_smul]

end TwoPBEExampleHypotheses

/-! ### 3. Joint Satisfiability Witnesses for `prop_twoPBE`, `prop_twoPBE_epsGreedy`,
and `prop_twoPBE_msbe` -/

section TwoPBEExampleWitnesses

/-- **Joint satisfiability witness for Proposition `t:TwoPBE` (`prop_twoPBE`)**: all hypotheses
hold simultaneously on `(exampleP, exampleC, exampleCg, exampleGamma, exampleNu)` with
$\beta_g = 1$, $\phi^\star \equiv 1$, and $\phi^\blacklozenge = \mathrm{id}$. -/
theorem twoPBE_example_witness {Ω : Type*} {mΩ : MeasurableSpace Ω} :
    let ψ := twoBasis exampleP exampleC exampleCg exampleGamma
    let ϖ_g := jointStationaryOfState
      (example_isUnichain_all (thetaDiamond2 1) examplePhiG examplePhiG_isGreedy).stationary
      (deterministicPolicyMatrix examplePhiG)
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∃ b₀ > (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ, ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        (∃ ε₀ > (0 : ℝ), ∃ b₁ > (0 : ℝ), ∀ θ : EuclideanSpace ℝ (Fin 2),
          b₁ ≤ ‖θ‖ →
            ⟪θ, tamedPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ θ⟫_ℝ ≤
              -ε₀ * ‖θ‖ ^ 2) ∧
        (∃ B > (0 : ℝ),
          ∀ {α : ℕ → ℝ}, IsRobbinsMonroStepSize α →
          ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
            {θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {X : ℕ → Ω → Fin 2}
            {U : ℕ → Ω → Fin 2},
            IsTamedQLearningProcess exampleP exampleC exampleGamma ψ exampleNu ε κ
              (fun _ x u ↦ ψ (x, u)) α ℱ μ θ X U →
            ∀ᵐ ω ∂μ,
              (∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) ∧ Filter.limsup (fun n ↦ ‖θ n ω‖) atTop ≤ B) ∧
        ∃ θ_t : EuclideanSpace ℝ (Fin 2),
          ‖θ_t - thetaDiamond2 1‖ ≤ b₀ * (ε + 1 / κ) ∧
          tamedPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ θ_t = 0 ∧
          (∑ z : Fin 2 × Fin 2,
            (ϖ_g z * (exampleC z.1 z.2 - 1 * exampleCg z.1 z.2)) • ψ z) = 0 ∧
          θ_t ≠ thetaStar2 ∧
          ∃ A_star A_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
            HasFDerivAt (tamedPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ)
              A_star thetaStar2 ∧
            A_star.IsHurwitzStable ∧
            HasFDerivAt (tamedPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ)
              A_g θ_t ∧
            A_g.IsHurwitzStable ∧
            IsLocallyExpStableEq (tamedPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ)
              thetaStar2 ∧
            IsLocallyExpStableEq (tamedPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ)
              θ_t :=
  prop_twoPBE exampleP_isMDPTransitionKernel exampleC exampleCg exampleGamma_pos
    exampleGamma_lt_one exampleNu_isProbDist exampleW_isAperiodicUnichain
    exampleW_autocorrelation_posDef example_isUnichain_all examplePhiStar_isGreedy one_pos
    examplePhiG_isGreedy exampleStar_autocorrelation_posDef exampleG_autocorrelation_posDef
    example_pbeMeanFlow_thetaDiamond2_eq_zero thetaStar2_mem_policyContinuityRegion
    thetaDiamond2_one_mem_policyContinuityRegion

/-- **Joint satisfiability witness for Proposition `t:TwoPBE` ($\varepsilon$-greedy extension,
`prop_twoPBE_epsGreedy`)** on the Section 3.2 two-state MDP. -/
theorem twoPBE_epsGreedy_example_witness :
    let ψ := twoBasis exampleP exampleC exampleCg exampleGamma
    let ϖ_g := jointStationaryOfState
      (example_isUnichain_all (thetaDiamond2 1) examplePhiG examplePhiG_isGreedy).stationary
      (deterministicPolicyMatrix examplePhiG)
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∃ b₀ > (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ,
        ∃ θ_t : EuclideanSpace ℝ (Fin 2),
          ‖θ_t - thetaDiamond2 1‖ ≤ b₀ * ε ∧
          epsGreedyPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε θ_t = 0 ∧
          (∑ z : Fin 2 × Fin 2,
            (ϖ_g z * (exampleC z.1 z.2 - 1 * exampleCg z.1 z.2)) • ψ z) = 0 ∧
          θ_t ≠ thetaStar2 ∧
          ∃ A_star A_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
            HasFDerivAt (epsGreedyPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε)
              A_star thetaStar2 ∧
            A_star.IsHurwitzStable ∧
            HasFDerivAt (epsGreedyPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε)
              A_g θ_t ∧
            A_g.IsHurwitzStable ∧
            IsLocallyExpStableEq
              (epsGreedyPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε) thetaStar2 ∧
            IsLocallyExpStableEq
              (epsGreedyPbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε) θ_t :=
  prop_twoPBE_epsGreedy exampleP_isMDPTransitionKernel exampleC exampleCg exampleGamma_pos
    exampleGamma_lt_one exampleNu_isProbDist
    example_isUnichain_all examplePhiStar_isGreedy one_pos examplePhiG_isGreedy
    exampleStar_autocorrelation_posDef exampleG_autocorrelation_posDef
    example_pbeMeanFlow_thetaDiamond2_eq_zero thetaStar2_mem_policyContinuityRegion
    thetaDiamond2_one_mem_policyContinuityRegion

/-- **Joint satisfiability witness for Proposition `t:TwoPBE` (MSBE-SGD analog,
`prop_twoPBE_msbe`)** on the Section 3.2 two-state MDP using `greedyPolicyChoice`. -/
theorem twoPBE_msbe_example_witness {Ω : Type*} {mΩ : MeasurableSpace Ω} :
    let ψ := twoBasis exampleP exampleC exampleCg exampleGamma
    let φRule := greedyPolicyChoice ψ
    let ϖ_g := jointStationaryOfState
      (example_isUnichain_all (thetaDiamond2 1) examplePhiG examplePhiG_isGreedy).stationary
      (deterministicPolicyMatrix examplePhiG)
    ∃ ε_γ > (0 : ℝ), ε_γ < 1 ∧ ∃ b₀ > (0 : ℝ),
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε_γ, ∃ κ₀ > (0 : ℝ), ∀ κ ≥ κ₀,
        (∃ ε₀ > (0 : ℝ), ∃ b₁ > (0 : ℝ), ∀ (φRule' : EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2),
          (∀ θ', IsGreedyPolicy ψ θ' (φRule' θ')) →
          ∀ θ : EuclideanSpace ℝ (Fin 2), b₁ ≤ ‖θ‖ →
            ⟪θ, tamedMsbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ φRule' θ⟫_ℝ ≤
              -ε₀ * ‖θ‖ ^ 2) ∧
        (∃ B > (0 : ℝ),
          ∀ (φRule' : EuclideanSpace ℝ (Fin 2) → Fin 2 → Fin 2),
            (∀ θ', IsGreedyPolicy ψ θ' (φRule' θ')) →
            ∀ {α : ℕ → ℝ}, IsRobbinsMonroStepSize α →
            ∀ {ℱ : Filtration ℕ mΩ} {μ : Measure Ω} [IsProbabilityMeasure μ]
              {θ : ℕ → Ω → EuclideanSpace ℝ (Fin 2)} {X : ℕ → Ω → Fin 2}
              {U : ℕ → Ω → Fin 2},
              IsTamedQLearningProcess exampleP exampleC exampleGamma ψ exampleNu ε κ
                (fun θ' x u ↦ msbeElig exampleP exampleGamma ψ (φRule' θ') x u) α ℱ μ θ X U →
              ∀ᵐ ω ∂μ,
                (∀ᶠ n in atTop, ‖θ n ω‖ ≤ B) ∧ Filter.limsup (fun n ↦ ‖θ n ω‖) atTop ≤ B) ∧
        ∃ θ_t : EuclideanSpace ℝ (Fin 2),
          ‖θ_t - thetaDiamond2 1‖ ≤ b₀ * (ε + 1 / κ) ∧
          tamedMsbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ φRule θ_t = 0 ∧
          (∑ z : Fin 2 × Fin 2,
            (ϖ_g z * (exampleC z.1 z.2 - 1 * exampleCg z.1 z.2)) •
              msbeElig exampleP exampleGamma ψ examplePhiG z.1 z.2) = 0 ∧
          θ_t ≠ thetaStar2 ∧
          ∃ A_star A_g : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2),
            HasFDerivAt (tamedMsbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ φRule)
              A_star thetaStar2 ∧
            A_star.IsHurwitzStable ∧
            HasFDerivAt (tamedMsbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ φRule)
              A_g θ_t ∧
            A_g.IsHurwitzStable ∧
            IsLocallyExpStableEq
              (tamedMsbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ φRule)
              thetaStar2 ∧
            IsLocallyExpStableEq
              (tamedMsbeMeanFlow exampleP exampleC exampleGamma ψ exampleNu ε κ φRule) θ_t :=
  prop_twoPBE_msbe exampleP_isMDPTransitionKernel exampleC exampleCg exampleGamma_pos
    exampleGamma_lt_one exampleNu_isProbDist exampleW_isAperiodicUnichain
    exampleW_autocorrelation_posDef example_isUnichain_all examplePhiStar_isGreedy one_pos
    examplePhiG_isGreedy exampleStar_autocorrelation_posDef exampleG_autocorrelation_posDef
    example_msbeMeanFlow_thetaDiamond2_eq_zero thetaStar2_mem_policyContinuityRegion
    thetaDiamond2_one_mem_policyContinuityRegion
    (greedyPolicyChoice (twoBasis exampleP exampleC exampleCg exampleGamma))
    (isGreedyPolicy_greedyPolicyChoice (twoBasis exampleP exampleC exampleCg exampleGamma))

end TwoPBEExampleWitnesses

end Papers.arxiv_2602_06146
