module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Zhou, Pascal O. Vontobel,
   "Complex-Valued-Matrix Permanents: SPA-based Approximations and Double-Cover Analysis",
   arXiv:2601.18232 (v1), https://arxiv.org/abs/2601.18232. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_18232.BetheAndSPA

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# First Variation and Lagrangian Stationarity of Bethe Free Energy (`arXiv:2601.18232v1`)

This module formalizes the first-variation and Lagrangian-multiplier half of Appendix C,
Theorem 12 (`thm:stationary:fixedpoint`, `main_long.tex:1207-1272`) of Zhou and Vontobel
(`arXiv:2601.18232v1`) using only standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Interior, slit-plane, and SPA-message predicates**:
   `IsInteriorBelief`, `MatrixInSlitPlane`, `BeliefInSlitPlane`, `IsNonDiagonalSPAMessages`,
   `IsHermitianSPAMessages`, `IsPosDefSPAMessages`, `SPAMessagesInSlitPlane`, and
   `SPAMessagesNonzeroDenom`, together with their definitional `_def` equivalences.
2. **First variation (`betheFirstVariation`, `hasDerivAt_betheFreeEnergy`)**:
   Exact directional derivative of $F_{\mathrm{B}}(\boldsymbol{\beta} + t \boldsymbol{\delta})$
   at $t = 0$ whenever $\boldsymbol{\theta}$ and $\boldsymbol{\beta}$ avoid the principal
   logarithm branch cut $\mathbb{R}_{\le 0}$ (`Complex.slitPlane`).
3. **Lagrangian stationarity (`IsLagrangianStationary`, `isLagrangianStationary_bE_eq_exp`,
   `isBetheStationaryPoint_iff_isLagrangianStationary`)**:
   Equivalence between stationarity of $F_{\mathrm{B}}$ along all Hermitian tangent directions
   `IsBetheTangent` and the existence of real normalization multipliers and Hermitian $2 \times 2$
   marginal multipliers satisfying the exact stationarity equations.

The SPA fixed-point equivalence, $2 \times 2$ branch-cut/phase-wrapping counterexamples, and
repaired biconditional live in the companion module `StationarityFixedPoint.lean`.
-/

namespace Papers.arxiv_2601_18232

public section

open scoped BigOperators Matrix ComplexConjugate ComplexOrder

private lemma matrix_fin2_ext {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext x y; fin_cases x <;> fin_cases y <;> assumption

/-! ### Section 1: Interior, Slit-Plane, and Non-Diagonal Message Predicates -/

/-- A pseudo-belief $\boldsymbol{\beta}$ lies in the relative interior of $\mathcal{B}$ when it
belongs to $\mathcal{B}$ and every belief matrix is strictly positive definite. -/
def IsInteriorBelief {n : ℕ} (β : PseudoBelief n) : Prop :=
  β ∈ beliefPolytope n ∧
  (∀ i, (β.bL i).PosDef) ∧
  (∀ j, (β.bR j).PosDef) ∧
  (∀ i j, (β.bE i j).PosDef)

lemma isInteriorBelief_def {n : ℕ} (β : PseudoBelief n) :
    IsInteriorBelief β ↔
      β ∈ beliefPolytope n ∧
      (∀ i, (β.bL i).PosDef) ∧
      (∀ j, (β.bR j).PosDef) ∧
      (∀ i j, (β.bE i j).PosDef) := by rfl

/-- Every entry of the complex matrix $\boldsymbol{\theta}$ avoids the principal logarithm branch
cut $\mathbb{R}_{\le 0}$ (`Complex.slitPlane`). -/
def MatrixInSlitPlane {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ i j, θ i j ∈ Complex.slitPlane

lemma matrixInSlitPlane_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) :
    MatrixInSlitPlane θ ↔ ∀ i j, θ i j ∈ Complex.slitPlane := by rfl

/-- Every entry of the pseudo-belief $\boldsymbol{\beta}$ avoids the principal logarithm branch
cut $\mathbb{R}_{\le 0}$ (`Complex.slitPlane`). -/
def BeliefInSlitPlane {n : ℕ} (β : PseudoBelief n) : Prop :=
  (∀ i l k, β.bL i l k ∈ Complex.slitPlane) ∧
  (∀ j l k, β.bR j l k ∈ Complex.slitPlane) ∧
  (∀ i j x x', β.bE i j x x' ∈ Complex.slitPlane)

lemma beliefInSlitPlane_def {n : ℕ} (β : PseudoBelief n) :
    BeliefInSlitPlane β ↔
      (∀ i l k, β.bL i l k ∈ Complex.slitPlane) ∧
      (∀ j l k, β.bR j l k ∈ Complex.slitPlane) ∧
      (∀ i j x x', β.bE i j x x' ∈ Complex.slitPlane) := by rfl

/-- All four SPA message families are non-diagonal (both off-diagonal entries are nonzero on every
edge). -/
def IsNonDiagonalSPAMessages {n : ℕ} (m : SPAMessages n) : Prop :=
  ∀ i j,
    m.muLeftL i j 0 1 ≠ 0 ∧ m.muLeftL i j 1 0 ≠ 0 ∧
    m.muRightR i j 0 1 ≠ 0 ∧ m.muRightR i j 1 0 ≠ 0 ∧
    m.muRightL i j 0 1 ≠ 0 ∧ m.muRightL i j 1 0 ≠ 0 ∧
    m.muLeftR i j 0 1 ≠ 0 ∧ m.muLeftR i j 1 0 ≠ 0

lemma isNonDiagonalSPAMessages_def {n : ℕ} (m : SPAMessages n) :
    IsNonDiagonalSPAMessages m ↔
      ∀ i j,
        m.muLeftL i j 0 1 ≠ 0 ∧ m.muLeftL i j 1 0 ≠ 0 ∧
        m.muRightR i j 0 1 ≠ 0 ∧ m.muRightR i j 1 0 ≠ 0 ∧
        m.muRightL i j 0 1 ≠ 0 ∧ m.muRightL i j 1 0 ≠ 0 ∧
        m.muLeftR i j 0 1 ≠ 0 ∧ m.muLeftR i j 1 0 ≠ 0 := by rfl

/-- Every $2 \times 2$ SPA message matrix is Hermitian. -/
def IsHermitianSPAMessages {n : ℕ} (m : SPAMessages n) : Prop :=
  ∀ i j,
    (m.muLeftL i j).IsHermitian ∧ (m.muRightR i j).IsHermitian ∧
    (m.muRightL i j).IsHermitian ∧ (m.muLeftR i j).IsHermitian

lemma isHermitianSPAMessages_def {n : ℕ} (m : SPAMessages n) :
    IsHermitianSPAMessages m ↔
      ∀ i j,
        (m.muLeftL i j).IsHermitian ∧ (m.muRightR i j).IsHermitian ∧
        (m.muRightL i j).IsHermitian ∧ (m.muLeftR i j).IsHermitian := by rfl

/-- Every $2 \times 2$ SPA message matrix is strictly positive definite. -/
def IsPosDefSPAMessages {n : ℕ} (m : SPAMessages n) : Prop :=
  ∀ i j,
    (m.muLeftL i j).PosDef ∧ (m.muRightR i j).PosDef ∧
    (m.muRightL i j).PosDef ∧ (m.muLeftR i j).PosDef

lemma isPosDefSPAMessages_def {n : ℕ} (m : SPAMessages n) :
    IsPosDefSPAMessages m ↔
      ∀ i j,
        (m.muLeftL i j).PosDef ∧ (m.muRightR i j).PosDef ∧
        (m.muRightL i j).PosDef ∧ (m.muLeftR i j).PosDef := by rfl

/-- Every entry of every $2 \times 2$ SPA message matrix lies in `Complex.slitPlane`. -/
def SPAMessagesInSlitPlane {n : ℕ} (m : SPAMessages n) : Prop :=
  ∀ i j x x',
    m.muLeftL i j x x' ∈ Complex.slitPlane ∧
    m.muRightR i j x x' ∈ Complex.slitPlane ∧
    m.muRightL i j x x' ∈ Complex.slitPlane ∧
    m.muLeftR i j x x' ∈ Complex.slitPlane

lemma spaMessagesInSlitPlane_def {n : ℕ} (m : SPAMessages n) :
    SPAMessagesInSlitPlane m ↔
      ∀ i j x x',
        m.muLeftL i j x x' ∈ Complex.slitPlane ∧
        m.muRightR i j x x' ∈ Complex.slitPlane ∧
        m.muRightL i j x x' ∈ Complex.slitPlane ∧
        m.muLeftR i j x x' ∈ Complex.slitPlane := by rfl

/-- All unnormalized SPA belief entry sums are nonzero. -/
def SPAMessagesNonzeroDenom {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (m : SPAMessages n) : Prop :=
  (∀ i, entrySum (spaUnnormLeftBelief m i) ≠ 0) ∧
  (∀ j, entrySum (spaUnnormRightBelief m j) ≠ 0) ∧
  (∀ i j, entrySum (spaUnnormEdgeBelief θ 0 m i j) ≠ 0)

lemma spaMessagesNonzeroDenom_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (m : SPAMessages n) :
    SPAMessagesNonzeroDenom θ m ↔
      (∀ i, entrySum (spaUnnormLeftBelief m i) ≠ 0) ∧
      (∀ j, entrySum (spaUnnormRightBelief m j) ≠ 0) ∧
      (∀ i j, entrySum (spaUnnormEdgeBelief θ 0 m i j) ≠ 0) := by rfl

private lemma slitPlane_not_negReal {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ¬(z.re < 0 ∧ z.im = 0) := by
  rw [Complex.slitPlane_eq_union] at hz
  rcases hz with hre | him
  · exact fun h => not_lt_of_gt hre h.1
  · exact fun h => him h.2

private lemma star_mem_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    star z ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union] at hz ⊢
  rcases hz with hre | him
  · left; simpa using hre
  · right; simpa using him

private lemma posReal_mem_slitPlane {r : ℝ} (hr : 0 < r) : (r : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.slitPlane_eq_union]
  left; simpa using hr

private lemma log_conj_of_slitPlane {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    Complex.log (star z) = star (Complex.log z) := by
  have hz0 : z ≠ 0 := Complex.slitPlane_ne_zero hz
  have hstar0 : star z ≠ 0 := star_ne_zero.mpr hz0
  rw [← cLog_of_ne_zero hstar0, ← cLog_of_ne_zero hz0]
  exact cLog_conj (slitPlane_not_negReal hz)

private lemma deEdgeWeightMat_isHermitian (θ : ℂ) (ε : ℝ) :
    (deEdgeWeightMat θ ε).IsHermitian := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.conjTranspose_apply, mul_comm]

private lemma deEdgeWeightMat_zero_mem_slitPlane {θ : ℂ} (hθ : θ ∈ Complex.slitPlane)
    (x x' : Fin 2) : deEdgeWeightMat θ 0 x x' ∈ Complex.slitPlane := by
  fin_cases x <;> fin_cases x'
  · simp
  · simpa [Complex.star_def] using star_mem_slitPlane hθ
  · simpa using hθ
  · change deEdgeWeightMat θ 0 1 1 ∈ Complex.slitPlane
    rw [deEdgeWeightMat_one_one_normSq, add_zero]
    exact posReal_mem_slitPlane (sq_pos_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero hθ)))

/-! ### Section 2: First Variation of Bethe Free Energy & Lagrangian Stationarity -/

/-- Directional derivative of $F_{\mathrm{B}}(\boldsymbol{\beta} + t \boldsymbol{\delta})$ at
$t = 0$ when $\boldsymbol{\theta}$ and $\boldsymbol{\beta}$ lie in `Complex.slitPlane`. -/
noncomputable def betheFirstVariation {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (β δ : PseudoBelief n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
      δ.bE i j x x' * (-Complex.log (deEdgeWeightMat (θ i j) 0 x x') -
        Complex.log (β.bE i j x x') - 1)).re +
  (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
      δ.bL i l k * (Complex.log (β.bL i l k) + 1)).re +
  (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
      δ.bR j l k * (Complex.log (β.bR j l k) + 1)).re

lemma betheFirstVariation_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (β δ : PseudoBelief n) :
    betheFirstVariation θ β δ =
      (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
          δ.bE i j x x' * (-Complex.log (deEdgeWeightMat (θ i j) 0 x x') -
            Complex.log (β.bE i j x x') - 1)).re +
      (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          δ.bL i l k * (Complex.log (β.bL i l k) + 1)).re +
      (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          δ.bR j l k * (Complex.log (β.bR j l k) + 1)).re := by rfl

private lemma hasDerivAt_affine_complex (a b : ℂ) :
    HasDerivAt (fun t : ℝ => a + (t : ℂ) * b) b 0 := by
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  simpa using (h0.mul_const b).const_add a

private lemma hasDerivAt_mul_cLog_const {a b w : ℂ} (hw : w ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => (a + (t : ℂ) * b) * cLog w) (b * Complex.log w) 0 := by
  have hw0 : w ≠ 0 := Complex.slitPlane_ne_zero hw
  simp only [cLog_of_ne_zero hw0]
  simpa using (hasDerivAt_affine_complex a b).mul_const (Complex.log w)

private lemma hasDerivAt_mul_cLog_self {a b : ℂ} (ha : a ∈ Complex.slitPlane) :
    HasDerivAt (fun t : ℝ => (a + (t : ℂ) * b) * cLog (a + (t : ℂ) * b))
      (b * (Complex.log a + 1)) 0 := by
  have ha0 : a ≠ 0 := Complex.slitPlane_ne_zero ha
  have hh : HasDerivAt (fun t : ℝ => a + (t : ℂ) * b) b 0 := hasDerivAt_affine_complex a b
  have hlog : HasDerivAt (fun t : ℝ => Complex.log (a + (t : ℂ) * b)) (b / a) 0 := by
    have h1 := (Complex.hasDerivAt_log (by simpa using ha)).scomp (0 : ℝ) hh
    simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using h1
  have hcomp : HasDerivAt (fun t : ℝ => (a + (t : ℂ) * b) * Complex.log (a + (t : ℂ) * b))
      (b * (Complex.log a + 1)) 0 := by
    have hmul := hh.mul hlog
    convert hmul using 1
    simp [mul_div_cancel₀ _ ha0]; ring
  have hcont : ContinuousAt (fun t : ℝ => a + (t : ℂ) * b) 0 := hh.continuousAt
  have hev : ∀ᶠ t : ℝ in nhds 0,
      (a + (t : ℂ) * b) * cLog (a + (t : ℂ) * b) =
        (a + (t : ℂ) * b) * Complex.log (a + (t : ℂ) * b) := by
    have hmem : Complex.slitPlane ∈ nhds (a + ((0 : ℝ) : ℂ) * b) :=
      Complex.isOpen_slitPlane.mem_nhds (by simpa using ha)
    filter_upwards [hcont.eventually_mem hmem] with t ht
    rw [cLog_of_ne_zero (Complex.slitPlane_ne_zero ht)]
  exact hcomp.congr_of_eventuallyEq hev

private lemma hasDerivAt_sum_fin {ι : Type*} [Fintype ι] {f : ι → ℝ → ℂ} {d : ι → ℂ} {t₀ : ℝ}
    (h : ∀ i, HasDerivAt (f i) (d i) t₀) :
    HasDerivAt (fun t => ∑ i : ι, f i t) (∑ i : ι, d i) t₀ := by
  simpa using HasDerivAt.fun_sum fun i _ => h i

/-- First-variation formula for the Bethe free energy $F_{\mathrm{B}}$ at any point off
`Complex.slitPlane` complement. -/
theorem hasDerivAt_betheFreeEnergy {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℂ}
    {β δ : PseudoBelief n} (hθ : MatrixInSlitPlane θ) (hβ : BeliefInSlitPlane β) :
    HasDerivAt (fun t : ℝ => betheFreeEnergy θ (pseudoBeliefAddSmul β t δ))
      (betheFirstVariation θ β δ) 0 := by
  have hU : HasDerivAt (fun t : ℝ => betheAvgEnergy θ (pseudoBeliefAddSmul β t δ))
      (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
        -(δ.bE i j x x' * Complex.log (deEdgeWeightMat (θ i j) 0 x x'))) 0 := by
    simp only [betheAvgEnergy_def, betheEdgeEnergy_def, pseudoBeliefAddSmul_bE, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine hasDerivAt_sum_fin fun i => hasDerivAt_sum_fin fun j =>
      hasDerivAt_sum_fin fun x => hasDerivAt_sum_fin fun x' => ?_
    exact (hasDerivAt_mul_cLog_const (deEdgeWeightMat_zero_mem_slitPlane (hθ i j) x x')).neg
  have hHL : HasDerivAt (fun t : ℝ => ∑ i : Fin n,
    betheLeftEntropy ((pseudoBeliefAddSmul β t δ).bL i))
      (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
        -(δ.bL i l k * (Complex.log (β.bL i l k) + 1))) 0 := by
    simp only [betheLeftEntropy_def, pseudoBeliefAddSmul_bL, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ← Finset.sum_neg_distrib]
    refine hasDerivAt_sum_fin fun i => hasDerivAt_sum_fin fun l => hasDerivAt_sum_fin fun k => ?_
    exact (hasDerivAt_mul_cLog_self (hβ.1 i l k)).neg
  have hHR : HasDerivAt (fun t : ℝ => ∑ j : Fin n,
    betheRightEntropy ((pseudoBeliefAddSmul β t δ).bR j))
      (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
        -(δ.bR j l k * (Complex.log (β.bR j l k) + 1))) 0 := by
    simp only [betheRightEntropy_def, pseudoBeliefAddSmul_bR, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ← Finset.sum_neg_distrib]
    refine hasDerivAt_sum_fin fun j => hasDerivAt_sum_fin fun l => hasDerivAt_sum_fin fun k => ?_
    exact (hasDerivAt_mul_cLog_self (hβ.2.1 j l k)).neg
  have hHE : HasDerivAt
      (fun t : ℝ => ∑ i : Fin n, ∑ j : Fin n, betheEdgeEntropy ((pseudoBeliefAddSmul β t δ).bE i j))
      (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
        -(δ.bE i j x x' * (Complex.log (β.bE i j x x') + 1))) 0 := by
    simp only [betheEdgeEntropy_def, pseudoBeliefAddSmul_bE, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, ← Finset.sum_neg_distrib]
    refine hasDerivAt_sum_fin fun i => hasDerivAt_sum_fin fun j =>
      hasDerivAt_sum_fin fun x => hasDerivAt_sum_fin fun x' => ?_
    exact (hasDerivAt_mul_cLog_self (hβ.2.2 i j x x')).neg
  have hC : HasDerivAt (fun t : ℝ => betheFreeEnergyComplex θ (pseudoBeliefAddSmul β t δ))
      ((∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
          δ.bE i j x x' * (-Complex.log (deEdgeWeightMat (θ i j) 0 x x') -
            Complex.log (β.bE i j x x') - 1)) +
        (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          δ.bL i l k * (Complex.log (β.bL i l k) + 1)) +
        (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          δ.bR j l k * (Complex.log (β.bR j l k) + 1))) 0 := by
    have hsub := hU.sub ((hHL.add hHR).sub hHE)
    have hfn : (fun t : ℝ => betheFreeEnergyComplex θ (pseudoBeliefAddSmul β t δ)) =
        fun t : ℝ => betheAvgEnergy θ (pseudoBeliefAddSmul β t δ) -
          (((∑ i : Fin n, betheLeftEntropy ((pseudoBeliefAddSmul β t δ).bL i)) +
            (∑ j : Fin n, betheRightEntropy ((pseudoBeliefAddSmul β t δ).bR j))) -
            ∑ i : Fin n, ∑ j : Fin n, betheEdgeEntropy ((pseudoBeliefAddSmul β t δ).bE i j)) := by
      funext t
      rw [betheFreeEnergyComplex_def, betheEntropy_def]
    rw [hfn]
    convert hsub using 1
    have hEdge :
        (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
          δ.bE i j x x' * (-Complex.log (deEdgeWeightMat (θ i j) 0 x x') -
            Complex.log (β.bE i j x x') - 1)) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
          -(δ.bE i j x x' * Complex.log (deEdgeWeightMat (θ i j) 0 x x'))) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
          -(δ.bE i j x x' * (Complex.log (β.bE i j x x') + 1))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
      ring
    have hL :
        (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          δ.bL i l k * (Complex.log (β.bL i l k) + 1)) =
        -(∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          -(δ.bL i l k * (Complex.log (β.bL i l k) + 1))) := by
      simp only [← Finset.sum_neg_distrib, neg_neg]
    have hR :
        (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          δ.bR j l k * (Complex.log (β.bR j l k) + 1)) =
        -(∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
          -(δ.bR j l k * (Complex.log (β.bR j l k) + 1))) := by
      simp only [← Finset.sum_neg_distrib, neg_neg]
    rw [hEdge, hL, hR]
    ring
  have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hC
  have hfn : (fun t : ℝ => betheFreeEnergy θ (pseudoBeliefAddSmul β t δ)) =
      Complex.reCLM ∘ fun t : ℝ => betheFreeEnergyComplex θ (pseudoBeliefAddSmul β t δ) := by
    funext t
    exact betheFreeEnergy_def θ (pseudoBeliefAddSmul β t δ)
  rw [hfn]
  simpa [betheFirstVariation_def, Complex.add_re] using hRe

/-- Lagrangian stationarity conditions (`main_long.tex:1238-1255`) for a pseudo-belief
$\boldsymbol{\beta}$ with entries in `Complex.slitPlane`: existence of real normalization
multipliers $\gamma^{\mathrm{L}}_i, \gamma^{\mathrm{R}}_j, \gamma_{i,j}$ and Hermitian $2 \times 2$
marginal multipliers $\boldsymbol{\lambda}^{\mathrm{L}}_{i,j},
  \boldsymbol{\lambda}^{\mathrm{R}}_{i,j}$. -/
def IsLagrangianStationary {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ)
    (β : PseudoBelief n) : Prop :=
  ∃ (γL : Fin n → ℝ) (γR : Fin n → ℝ) (γE : Fin n → Fin n → ℝ)
    (lL lR : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i j, (lL i j).IsHermitian ∧ (lR i j).IsHermitian) ∧
    (∀ i j x x',
      Complex.log (β.bE i j x x') =
        -Complex.log (deEdgeWeightMat (θ i j) 0 x x') +
          lL i j x x' + lR i j x x' - 1 + (γE i j : ℂ)) ∧
    (∀ i l k,
      Complex.log (β.bL i l k) =
        (∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0)) -
          1 - (γL i : ℂ)) ∧
    (∀ j l k,
      Complex.log (β.bR j l k) =
        (∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0)) -
          1 - (γR j : ℂ))

lemma isLagrangianStationary_def {n : ℕ} (θ : Matrix (Fin n) (Fin n) ℂ) (β : PseudoBelief n) :
    IsLagrangianStationary θ β ↔
      ∃ (γL : Fin n → ℝ) (γR : Fin n → ℝ) (γE : Fin n → Fin n → ℝ)
        (lL lR : Fin n → Fin n → Matrix (Fin 2) (Fin 2) ℂ),
        (∀ i j, (lL i j).IsHermitian ∧ (lR i j).IsHermitian) ∧
        (∀ i j x x',
          Complex.log (β.bE i j x x') =
            -Complex.log (deEdgeWeightMat (θ i j) 0 x x') +
              lL i j x x' + lR i j x x' - 1 + (γE i j : ℂ)) ∧
        (∀ i l k,
          Complex.log (β.bL i l k) =
            (∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0)) -
              1 - (γL i : ℂ)) ∧
        (∀ j l k,
          Complex.log (β.bR j l k) =
            (∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0)) -
              1 - (γR j : ℂ)) := by rfl

/-- Exponential form of the edge stationarity condition in `IsLagrangianStationary`. -/
lemma isLagrangianStationary_bE_eq_exp {n : ℕ} {θ : Matrix (Fin n) (Fin n) ℂ}
    {β : PseudoBelief n} (hθ : MatrixInSlitPlane θ) (hβ : BeliefInSlitPlane β)
    {lL lR : Matrix (Fin 2) (Fin 2) ℂ} {γE : ℝ} {i j : Fin n} {x x' : Fin 2}
    (hlog : Complex.log (β.bE i j x x') =
      -Complex.log (deEdgeWeightMat (θ i j) 0 x x') + lL x x' + lR x x' - 1 + (γE : ℂ)) :
    β.bE i j x x' =
      (deEdgeWeightMat (θ i j) 0 x x')⁻¹ *
        Complex.exp (lL x x' + lR x x' - 1 + (γE : ℂ)) := by
  have hbE0 : β.bE i j x x' ≠ 0 := Complex.slitPlane_ne_zero (hβ.2.2 i j x x')
  have hW0 : deEdgeWeightMat (θ i j) 0 x x' ≠ 0 :=
    Complex.slitPlane_ne_zero (deEdgeWeightMat_zero_mem_slitPlane (hθ i j) x x')
  calc β.bE i j x x'
      = Complex.exp (Complex.log (β.bE i j x x')) := (Complex.exp_log hbE0).symm
    _ = Complex.exp (-Complex.log (deEdgeWeightMat (θ i j) 0 x x') +
          (lL x x' + lR x x' - 1 + (γE : ℂ))) := by
        rw [hlog]; ring_nf
    _ = (Complex.exp (Complex.log (deEdgeWeightMat (θ i j) 0 x x')))⁻¹ *
          Complex.exp (lL x x' + lR x x' - 1 + (γE : ℂ)) := by
        rw [Complex.exp_add, Complex.exp_neg]
    _ = (deEdgeWeightMat (θ i j) 0 x x')⁻¹ *
          Complex.exp (lL x x' + lR x x' - 1 + (γE : ℂ)) := by
        rw [Complex.exp_log hW0]

private lemma marginalMat_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) (idx : Fin n) : (marginalMat M idx).IsHermitian := by
  rw [← marginalProjMat_mul_mul_transpose, ← marginalProjMat_conjTranspose_eq_transpose]
  change (marginalProjMat idx * M * (marginalProjMat idx)ᴴ)ᴴ =
    marginalProjMat idx * M * (marginalProjMat idx)ᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hM.eq, Matrix.mul_assoc]

private lemma entrySum_im_eq_zero_of_isHermitian {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) : (entrySum M).im = 0 := by
  have hstar : star (entrySum M) = entrySum M := by
    calc star (entrySum M)
        = ∑ l : Fin m, ∑ k : Fin m, star (M l k) := by
          rw [entrySum_eq_sum]; simp only [star_sum]
      _ = ∑ l : Fin m, ∑ k : Fin m, M k l :=
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM k) l
      _ = ∑ k : Fin m, ∑ l : Fin m, M k l := Finset.sum_comm
      _ = entrySum M := (entrySum_eq_sum M).symm
  have him : -(entrySum M).im = (entrySum M).im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hstar
  linarith

private lemma marginalMat_mul_sum_eq {n : ℕ}
    (Λ : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    (∑ x : Fin 2, ∑ x' : Fin 2, Λ x x' * marginalMat M idx x x') =
      ∑ l : Fin n, ∑ k : Fin n,
        M l k * Λ (if idx = l then 1 else 0) (if idx = k then 1 else 0) := by
  have hsplit : ∀ f : Fin n → ℂ,
      (∑ k : Fin n, f k) = f idx + ∑ k ∈ Finset.univ.erase idx, f k := fun f =>
    (Finset.add_sum_erase Finset.univ f (Finset.mem_univ idx)).symm
  rw [Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, marginalMat_zero_zero, marginalMat_zero_one,
    marginalMat_one_zero, marginalMat_one_one, Finset.mul_sum]
  conv_rhs =>
    rw [hsplit]
    arg 1
    rw [hsplit]
  have hinner :
      (∑ l ∈ Finset.univ.erase idx, ∑ k : Fin n,
        M l k * Λ (if idx = l then 1 else 0) (if idx = k then 1 else 0)) =
      (∑ l ∈ Finset.univ.erase idx, Λ 0 1 * M l idx) +
        ∑ l ∈ Finset.univ.erase idx, ∑ k ∈ Finset.univ.erase idx, Λ 0 0 * M l k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [hsplit]
    have hl' : idx ≠ l := (Finset.ne_of_mem_erase hl).symm
    simp only [↓reduceIte, hl']
    rw [mul_comm (M l idx)]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [(Finset.ne_of_mem_erase hk).symm, ↓reduceIte, mul_comm]
  rw [hinner]
  have hrow :
      (∑ k ∈ Finset.univ.erase idx,
        M idx k * Λ (if idx = idx then 1 else 0) (if idx = k then 1 else 0)) =
      ∑ k ∈ Finset.univ.erase idx, Λ 1 0 * M idx k :=
    Finset.sum_congr rfl fun k hk => by
      simp only [(Finset.ne_of_mem_erase hk).symm, ↓reduceIte, mul_comm]
  rw [hrow]
  simp only [↓reduceIte]
  ring

@[ext]
private structure HermMat (m : ℕ) where
  mat : Matrix (Fin m) (Fin m) ℂ
  herm : mat.IsHermitian

private instance (m : ℕ) : Zero (HermMat m) := ⟨⟨0, Matrix.isHermitian_zero⟩⟩
private instance (m : ℕ) : Add (HermMat m) := ⟨fun A B => ⟨A.mat + B.mat, A.herm.add B.herm⟩⟩
private instance (m : ℕ) : Neg (HermMat m) := ⟨fun A => ⟨-A.mat, A.herm.neg⟩⟩
private instance (m : ℕ) : Sub (HermMat m) := ⟨fun A B => ⟨A.mat - B.mat, A.herm.sub B.herm⟩⟩

private instance (m : ℕ) : SMul ℝ (HermMat m) where
  smul r A := ⟨(r : ℂ) • A.mat, by
    ext l k; simp [Matrix.conjTranspose_apply, A.herm.apply]⟩

@[simp]
private lemma hermMat_zero_mat (m : ℕ) : (0 : HermMat m).mat = 0 := rfl

@[simp]
private lemma hermMat_add_mat {m : ℕ} (A B : HermMat m) : (A + B).mat = A.mat + B.mat := rfl

@[simp]
private lemma hermMat_sub_mat {m : ℕ} (A B : HermMat m) : (A - B).mat = A.mat - B.mat := rfl

@[simp]
private lemma hermMat_neg_mat {m : ℕ} (A : HermMat m) : (-A).mat = -A.mat := rfl

@[simp]
private lemma hermMat_smul_mat {m : ℕ} (r : ℝ) (A : HermMat m) :
    (r • A).mat = (r : ℂ) • A.mat := rfl

private instance (m : ℕ) : AddCommGroup (HermMat m) where
  add_assoc A B C := by apply HermMat.ext; exact add_assoc A.mat B.mat C.mat
  zero_add A := by apply HermMat.ext; exact zero_add A.mat
  add_zero A := by apply HermMat.ext; exact add_zero A.mat
  sub_eq_add_neg A B := by apply HermMat.ext; exact sub_eq_add_neg A.mat B.mat
  neg_add_cancel A := by apply HermMat.ext; exact neg_add_cancel A.mat
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm A B := by apply HermMat.ext; exact add_comm A.mat B.mat

private instance (m : ℕ) : Module ℝ (HermMat m) where
  one_smul A := by apply HermMat.ext; simp
  mul_smul r s A := by apply HermMat.ext; simp [mul_smul]
  smul_zero r := by apply HermMat.ext; simp
  smul_add r A B := by apply HermMat.ext; simp [smul_add]
  add_smul r s A := by apply HermMat.ext; simp [add_smul]
  zero_smul A := by apply HermMat.ext; simp

private def hBasis00 : HermMat 2 :=
  ⟨![![1, 0], ![0, 0]], by
    ext x y; fin_cases x <;> fin_cases y <;> simp [Matrix.conjTranspose, Matrix.transpose]⟩

private def hBasis11 : HermMat 2 :=
  ⟨![![0, 0], ![0, 1]], by
    ext x y; fin_cases x <;> fin_cases y <;> simp [Matrix.conjTranspose, Matrix.transpose]⟩

private def hBasis01Re : HermMat 2 :=
  ⟨![![0, 1], ![1, 0]], by
    ext x y; fin_cases x <;> fin_cases y <;> simp [Matrix.conjTranspose, Matrix.transpose]⟩

private def hBasis01Im : HermMat 2 :=
  ⟨![![0, Complex.I], ![-Complex.I, 0]], by
    ext x y; fin_cases x <;> fin_cases y <;> simp [Matrix.conjTranspose, Matrix.transpose]⟩

private lemma hermMat2_decomp (M : HermMat 2) :
    M = (M.mat 0 0).re • hBasis00 + (M.mat 1 1).re • hBasis11 +
      (M.mat 0 1).re • hBasis01Re + (M.mat 0 1).im • hBasis01Im := by
  have h00im : (M.mat 0 0).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun M.herm 0) 0)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h11im : (M.mat 1 1).im = 0 := by
    have h := congrArg Complex.im (congrFun (congrFun M.herm 1) 1)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have h10 : M.mat 1 0 = star (M.mat 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun M.herm 1) 0).symm
  apply HermMat.ext
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp only [hermMat_add_mat, hermMat_smul_mat, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  · apply Complex.ext <;> simp [hBasis00, hBasis11, hBasis01Re, hBasis01Im, h00im]
  · apply Complex.ext <;> simp [hBasis00, hBasis11, hBasis01Re, hBasis01Im]
  · apply Complex.ext <;> simp [hBasis00, hBasis11, hBasis01Re, hBasis01Im, h10]
  · apply Complex.ext <;> simp [hBasis00, hBasis11, hBasis01Re, hBasis01Im, h11im]

private lemma hermMat2_dual_repr (f : HermMat 2 →ₗ[ℝ] ℝ) :
    ∃ Λ : Matrix (Fin 2) (Fin 2) ℂ, Λ.IsHermitian ∧
      ∀ M : HermMat 2,
        (∑ x : Fin 2, ∑ x' : Fin 2, Λ x x' * M.mat x x').re = f M := by
  let a : ℝ := f hBasis00
  let d : ℝ := f hBasis11
  let u : ℝ := (1 / 2 : ℝ) * f hBasis01Re
  let v : ℝ := (1 / 2 : ℝ) * f hBasis01Im
  let Λ : Matrix (Fin 2) (Fin 2) ℂ :=
    ![![(a : ℂ), (u : ℂ) - (v : ℂ) * Complex.I],
      ![(u : ℂ) + (v : ℂ) * Complex.I, (d : ℂ)]]
  have hΛ : Λ.IsHermitian := by
    ext x y; fin_cases x <;> fin_cases y <;>
      simp [Λ, Matrix.conjTranspose, Matrix.transpose]; ring
  refine ⟨Λ, hΛ, fun M => ?_⟩
  have h10 : M.mat 1 0 = star (M.mat 0 1) := by
    simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun M.herm 1) 0).symm
  have hfM : f M = (M.mat 0 0).re * a + (M.mat 1 1).re * d +
      (M.mat 0 1).re * f hBasis01Re + (M.mat 0 1).im * f hBasis01Im := by
    conv_lhs => rw [hermMat2_decomp M]
    simp only [map_add, map_smul, smul_eq_mul, a, d]
  rw [hfM, Fin.sum_univ_two]
  simp only [Fin.sum_univ_two, Λ, h10, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, u, v]
  ring

private lemma hermMat_eq_zero_of_pairing_eq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian)
    (hpair : ∀ M : Matrix (Fin m) (Fin m) ℂ, M.IsHermitian →
      (∑ l : Fin m, ∑ k : Fin m, A l k * M l k).re = 0) :
    A = 0 := by
  ext p q
  simp only [Matrix.zero_apply]
  apply Complex.ext <;> simp only [Complex.zero_re, Complex.zero_im]
  · by_cases hpq : p = q
    · subst hpq
      let E : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun l k => if l = p ∧ k = p then 1 else 0
      have hE : E.IsHermitian := by
        ext l k; simp [E, Matrix.conjTranspose_apply, and_comm]
      have h0 := hpair E hE
      have hsum : (∑ l : Fin m, ∑ k : Fin m, A l k * E l k) = A p p := by
        rw [Finset.sum_eq_single p (fun l _ hl => Finset.sum_eq_zero fun k _ => by simp [E, hl])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [Finset.sum_eq_single p (fun k _ hk => by simp [E, hk])
          (fun h => absurd (Finset.mem_univ _) h)]
        simp [E]
      rw [hsum] at h0
      exact h0
    · let E : Matrix (Fin m) (Fin m) ℂ :=
        Matrix.of fun l k => if (l = p ∧ k = q) ∨ (l = q ∧ k = p) then 1 else 0
      have hE : E.IsHermitian := by
        ext l k
        simp only [E, Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases h : (k = p ∧ l = q) ∨ (k = q ∧ l = p)
        · have h' : (l = p ∧ k = q) ∨ (l = q ∧ k = p) := by tauto
          simp [h, h']
        · have h' : ¬((l = p ∧ k = q) ∨ (l = q ∧ k = p)) := by tauto
          simp [h, h']
      have h0 := hpair E hE
      have hsum : (∑ l : Fin m, ∑ k : Fin m, A l k * E l k) = A p q + A q p := by
        have hrow : ∀ l : Fin m, (∑ k : Fin m, A l k * E l k) =
            (if l = p then A p q else 0) + (if l = q then A q p else 0) := by
          intro l
          by_cases hlp : l = p
          · subst hlp
            rw [Finset.sum_eq_single q
              (fun k _ hk => by simp [E, hk, hpq])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp [E, hpq]
          · by_cases hlq : l = q
            · subst hlq
              rw [Finset.sum_eq_single p
                (fun k _ hk => by simp [E, hk, Ne.symm hpq])
                (fun h => absurd (Finset.mem_univ _) h)]
              simp [E, Ne.symm hpq]
            · simp [E, hlp, hlq]
        simp_rw [hrow, Finset.sum_add_distrib]
        simp
      have hqp : A q p = star (A p q) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA q) p).symm
      rw [hsum, hqp] at h0
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re] at h0
      linarith
  · by_cases hpq : p = q
    · subst hpq
      have h := congrArg Complex.im (congrFun (congrFun hA p) p)
      simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
      linarith
    · let E : Matrix (Fin m) (Fin m) ℂ :=
        Matrix.of fun l k => if l = p ∧ k = q then Complex.I
          else if l = q ∧ k = p then -Complex.I else 0
      have hE : E.IsHermitian := by
        ext l k
        simp only [E, Matrix.conjTranspose_apply, Matrix.of_apply]
        split_ifs <;> simp_all
      have h0 := hpair E hE
      have hsum : (∑ l : Fin m, ∑ k : Fin m, A l k * E l k) =
          A p q * Complex.I + A q p * (-Complex.I) := by
        have hrow : ∀ l : Fin m, (∑ k : Fin m, A l k * E l k) =
            (if l = p then A p q * Complex.I else 0) +
            (if l = q then A q p * (-Complex.I) else 0) := by
          intro l
          by_cases hlp : l = p
          · subst hlp
            rw [Finset.sum_eq_single q
              (fun k _ hk => by simp [E, hk, hpq])
              (fun h => absurd (Finset.mem_univ _) h)]
            simp [E, hpq]
          · by_cases hlq : l = q
            · subst hlq
              rw [Finset.sum_eq_single p
                (fun k _ hk => by simp [E, hk, Ne.symm hpq])
                (fun h => absurd (Finset.mem_univ _) h)]
              simp [E, Ne.symm hpq]
            · simp [E, hlp, hlq]
        simp_rw [hrow, Finset.sum_add_distrib]
        simp
      have hqp : A q p = star (A p q) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hA q) p).symm
      rw [hsum, hqp] at h0
      simp only [Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h0
      linarith

private lemma entrySum_add {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    entrySum (A + B) = entrySum A + entrySum B := by
  simp only [entrySum_eq_sum, Matrix.add_apply, Finset.sum_add_distrib]

private lemma marginalMat_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (idx : Fin n) :
    marginalMat (A + B) idx = marginalMat A idx + marginalMat B idx := by
  refine matrix_fin2_ext ?_ ?_ ?_ ?_ <;>
    simp [marginalMat_zero_zero, marginalMat_zero_one, marginalMat_one_zero,
      marginalMat_one_one, Finset.sum_add_distrib]

private def single1 {n : ℕ} {α : Type*} [Zero α] (i : Fin n) (x : α) : Fin n → α :=
  fun i' => if i' = i then x else 0

private lemma single1_add {n : ℕ} {α : Type*} [AddCommMonoid α] (i : Fin n) (x y : α) :
    single1 i (x + y) = single1 i x + single1 i y := by
  ext i'; by_cases h : i' = i <;> simp [single1, h]

private lemma single1_smul {n : ℕ} {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (i : Fin n) (r : ℝ) (x : α) :
    single1 i (r • x) = r • single1 i x := by
  ext i'; by_cases h : i' = i <;> simp [single1, h]

private lemma sum_single1 {n : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin n → α) :
    (∑ i : Fin n, single1 i (f i)) = f := by
  ext i; simp [single1]

private def single2 {n : ℕ} {α : Type*} [Zero α] (i j : Fin n) (x : α) : Fin n → Fin n → α :=
  fun i' j' => if i' = i ∧ j' = j then x else 0

private lemma single2_add {n : ℕ} {α : Type*} [AddCommMonoid α] (i j : Fin n) (x y : α) :
    single2 i j (x + y) = single2 i j x + single2 i j y := by
  ext i' j'; by_cases h : i' = i ∧ j' = j <;> simp [single2, h]

private lemma single2_smul {n : ℕ} {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (i j : Fin n) (r : ℝ) (x : α) :
    single2 i j (r • x) = r • single2 i j x := by
  ext i' j'; by_cases h : i' = i ∧ j' = j <;> simp [single2, h]

private lemma sum_single2 {n : ℕ} {α : Type*} [AddCommMonoid α] (f : Fin n → Fin n → α) :
    (∑ i : Fin n, ∑ j : Fin n, single2 i j (f i j)) = f := by
  ext i j
  simp only [Finset.sum_apply, single2]
  rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun j' _ => by simp [hi.symm])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single j (fun j' _ hj => by simp [hj.symm])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp

private abbrev TangentSpace (n : ℕ) :=
  (Fin n → HermMat n) × (Fin n → HermMat n) × (Fin n → Fin n → HermMat 2)

private abbrev ConstraintSpace (n : ℕ) :=
  (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ) ×
    (Fin n → Fin n → HermMat 2) × (Fin n → Fin n → HermMat 2)

private def toPseudoBelief {n : ℕ} (δ : TangentSpace n) : PseudoBelief n where
  bL := fun i => (δ.1 i).mat
  bR := fun j => (δ.2.1 j).mat
  bE := fun i j => (δ.2.2 i j).mat

private def constraintMap (n : ℕ) : TangentSpace n →ₗ[ℝ] ConstraintSpace n where
  toFun δ :=
    (fun i => (entrySum (δ.1 i).mat).re,
     fun j => (entrySum (δ.2.1 j).mat).re,
     fun i j => (entrySum (δ.2.2 i j).mat).re,
     fun i j => ⟨(δ.2.2 i j).mat - marginalMat (δ.1 i).mat j,
       (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.1 i).herm j)⟩,
     fun i j => ⟨(δ.2.2 i j).mat - marginalMat (δ.2.1 j).mat i,
       (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.2.1 j).herm i)⟩)
  map_add' δ₁ δ₂ := by
    ext <;> simp [entrySum_add, marginalMat_add] <;> ring
  map_smul' r δ := by
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun j => ?_)
      (Prod.ext (funext fun i => funext fun j => ?_)
      (Prod.ext (funext fun i => funext fun j => HermMat.ext ?_)
        (funext fun i => funext fun j => HermMat.ext ?_))))
    · simp only [Prod.smul_fst, Pi.smul_apply, hermMat_smul_mat, entrySum_smul, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul, RingHom.id_apply]
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, hermMat_smul_mat, entrySum_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul,
        RingHom.id_apply]
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, hermMat_smul_mat, entrySum_smul,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, smul_eq_mul,
        RingHom.id_apply]
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, hermMat_smul_mat, marginalMat_smul,
        smul_sub, RingHom.id_apply]
    · simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, hermMat_smul_mat, marginalMat_smul,
        smul_sub, RingHom.id_apply]

private lemma mem_ker_constraintMap_iff {n : ℕ} (δ : TangentSpace n) :
    δ ∈ LinearMap.ker (constraintMap n) ↔ IsBetheTangent (toPseudoBelief δ) := by
  rw [LinearMap.mem_ker, isBetheTangent_def]
  simp only [constraintMap, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, toPseudoBelief]
  have hsum0 : ∀ {m : ℕ} (M : HermMat m),
      (entrySum M.mat).re = 0 ↔ entrySum M.mat = 0 := fun M =>
    ⟨fun h => Complex.ext h (entrySum_im_eq_zero_of_isHermitian M.herm),
     fun h => by rw [h]; simp⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨fun i => ⟨(hsum0 (δ.1 i)).mp (congrFun h1 i), (δ.1 i).herm⟩,
      fun j => ⟨(hsum0 (δ.2.1 j)).mp (congrFun h2 j), (δ.2.1 j).herm⟩,
      fun i j => ⟨(hsum0 (δ.2.2 i j)).mp (congrFun (congrFun h3 i) j), (δ.2.2 i j).herm⟩,
      fun i j => ?_, fun i j => ?_⟩
    · exact sub_eq_zero.mp (congrArg HermMat.mat (congrFun (congrFun h4 i) j))
    · exact sub_eq_zero.mp (congrArg HermMat.mat (congrFun (congrFun h5 i) j))
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨funext fun i => (hsum0 (δ.1 i)).mpr (h1 i).1,
      funext fun j => (hsum0 (δ.2.1 j)).mpr (h2 j).1,
      funext fun i => funext fun j => (hsum0 (δ.2.2 i j)).mpr (h3 i j).1,
      funext fun i => funext fun j => HermMat.ext (sub_eq_zero.mpr (h4 i j)),
      funext fun i => funext fun j => HermMat.ext (sub_eq_zero.mpr (h5 i j))⟩

private lemma log_mat_isHermitian {m : ℕ} {M : Matrix (Fin m) (Fin m) ℂ}
    (hM : M.IsHermitian) (hcut : ∀ l k, M l k ∈ Complex.slitPlane) :
    (Matrix.of fun l k => Complex.log (M l k)).IsHermitian := by
  ext l k
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply, ← log_conj_of_slitPlane (hcut k l)]
  congr 1
  simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hM l) k

private lemma constraintSpace_decomp {n : ℕ} (v : ConstraintSpace n) :
    v =
      (∑ i : Fin n, (v.1 i) • (single1 i 1, 0, 0, 0, 0)) +
      (∑ j : Fin n, (v.2.1 j) • (0, single1 j 1, 0, 0, 0)) +
      (∑ i : Fin n, ∑ j : Fin n, (v.2.2.1 i j) • (0, 0, single2 i j 1, 0, 0)) +
      (∑ i : Fin n, ∑ j : Fin n, (0, 0, 0, single2 i j (v.2.2.2.1 i j), 0)) +
      (∑ i : Fin n, ∑ j : Fin n, (0, 0, 0, 0, single2 i j (v.2.2.2.2 i j))) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero,
      add_zero]
    ext i; simp [single1]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd,
      Prod.smul_fst, smul_zero, Finset.sum_const_zero, zero_add, add_zero]
    ext j; simp [single1]
  · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd,
      Prod.smul_fst, smul_zero, Finset.sum_const_zero, zero_add, add_zero]
    ext i j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, single2]
    rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun j' _ => by simp [hi.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [Finset.sum_eq_single j (fun j' _ hj => by simp [hj.symm])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp
  · simp only [Prod.snd_add, Prod.fst_add, Prod.snd_sum, Prod.fst_sum, Prod.smul_snd,
      Prod.smul_fst, smul_zero, Finset.sum_const_zero, zero_add, add_zero]
    exact (sum_single2 v.2.2.2.1).symm
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero,
      zero_add]
    exact (sum_single2 v.2.2.2.2).symm

private lemma hermMat_entry_eq_of_pairing {m : ℕ} {A B : Matrix (Fin m) (Fin m) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hpair : ∀ M : Matrix (Fin m) (Fin m) ℂ, M.IsHermitian →
      (∑ l : Fin m, ∑ k : Fin m, A l k * M l k).re =
        (∑ l : Fin m, ∑ k : Fin m, B l k * M l k).re) (p q : Fin m) :
    A p q = B p q := by
  have h0 : A - B = 0 := hermMat_eq_zero_of_pairing_eq_zero (hA.sub hB) fun M hM => by
    simp only [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]
    linarith [hpair M hM]
  exact sub_eq_zero.mp (congrFun (congrFun h0 p) q)

/-- Equivalence between Bethe free energy stationarity and Lagrangian stationarity
(`main_long.tex:1238-1255`) for pseudo-beliefs in $\mathcal{B}$ whose entries and
$\boldsymbol{\theta}$ lie in `Complex.slitPlane`. -/
theorem isBetheStationaryPoint_iff_isLagrangianStationary {n : ℕ}
    {θ : Matrix (Fin n) (Fin n) ℂ} {β : PseudoBelief n}
    (hβ : β ∈ beliefPolytope n) (hθ : MatrixInSlitPlane θ) (hβcut : BeliefInSlitPlane β) :
    IsBetheStationaryPoint θ β ↔ IsLagrangianStationary θ β := by
  rw [mem_beliefPolytope_iff] at hβ
  constructor
  · intro hstat
    rw [isBetheStationaryPoint_def] at hstat
    let φ : Module.Dual ℝ (TangentSpace n) :=
      { toFun := fun δ => betheFirstVariation θ β (toPseudoBelief δ)
        map_add' := fun δ₁ δ₂ => by
          simp only [betheFirstVariation_def, toPseudoBelief, Prod.fst_add, Prod.snd_add,
            Pi.add_apply, hermMat_add_mat, Matrix.add_apply, add_mul, Finset.sum_add_distrib,
            Complex.add_re]
          ring
        map_smul' := fun r δ => by
          simp only [betheFirstVariation_def, toPseudoBelief, Prod.smul_fst, Prod.smul_snd,
            Pi.smul_apply, hermMat_smul_mat, Matrix.smul_apply, smul_eq_mul]
          have hmul : ∀ z : ℂ, ((r : ℂ) * z).re = r * z.re := fun z => by simp
          simp only [mul_assoc, ← Finset.mul_sum, hmul, RingHom.id_apply]
          ring }
    have hker : φ ∈ (LinearMap.ker (constraintMap n)).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro δ hδ
      rw [mem_ker_constraintMap_iff] at hδ
      exact (hasDerivAt_betheFreeEnergy hθ hβcut).unique (hstat.2 (toPseudoBelief δ) hδ)
    rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hker
    obtain ⟨ψ, hψ⟩ := hker
    let γL : Fin n → ℝ := fun i => -ψ (single1 i 1, 0, 0, 0, 0)
    let γR : Fin n → ℝ := fun j => -ψ (0, single1 j 1, 0, 0, 0)
    let γE : Fin n → Fin n → ℝ := fun i j => -ψ (0, 0, single2 i j 1, 0, 0)
    have hLrepr : ∀ i j, ∃ Λ : Matrix (Fin 2) (Fin 2) ℂ, Λ.IsHermitian ∧
        ∀ M : HermMat 2,
          (∑ x : Fin 2, ∑ x' : Fin 2, Λ x x' * M.mat x x').re =
            -ψ (0, 0, 0, single2 i j M, 0) := fun i j =>
      hermMat2_dual_repr
        { toFun := fun M => -ψ (0, 0, 0, single2 i j M, 0)
          map_add' := fun M₁ M₂ => by
            have h : ((0, 0, 0, single2 i j (M₁ + M₂), 0) : ConstraintSpace n) =
                (0, 0, 0, single2 i j M₁, 0) + (0, 0, 0, single2 i j M₂, 0) :=
              Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
                (Prod.ext (single2_add i j M₁ M₂) (by simp))))
            rw [h, map_add]; ring
          map_smul' := fun r M => by
            have h : ((0, 0, 0, single2 i j (r • M), 0) : ConstraintSpace n) =
                r • (0, 0, 0, single2 i j M, 0) :=
              Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
                (Prod.ext (single2_smul i j r M) (by simp))))
            rw [h, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    have hRrepr : ∀ i j, ∃ Λ : Matrix (Fin 2) (Fin 2) ℂ, Λ.IsHermitian ∧
        ∀ M : HermMat 2,
          (∑ x : Fin 2, ∑ x' : Fin 2, Λ x x' * M.mat x x').re =
            -ψ (0, 0, 0, 0, single2 i j M) := fun i j =>
      hermMat2_dual_repr
        { toFun := fun M => -ψ (0, 0, 0, 0, single2 i j M)
          map_add' := fun M₁ M₂ => by
            have h : ((0, 0, 0, 0, single2 i j (M₁ + M₂)) : ConstraintSpace n) =
                (0, 0, 0, 0, single2 i j M₁) + (0, 0, 0, 0, single2 i j M₂) :=
              Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
                (Prod.ext (by simp) (single2_add i j M₁ M₂))))
            rw [h, map_add]; ring
          map_smul' := fun r M => by
            have h : ((0, 0, 0, 0, single2 i j (r • M)) : ConstraintSpace n) =
                r • (0, 0, 0, 0, single2 i j M) :=
              Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp)
                (Prod.ext (by simp) (single2_smul i j r M))))
            rw [h, map_smul, smul_eq_mul, RingHom.id_apply]; ring }
    choose lL hlLherm hlL using hLrepr
    choose lR hlRherm hlR using hRrepr
    have hpsi : ∀ δ : TangentSpace n,
        ψ (constraintMap n δ) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            (δ.2.2 i j).mat x x' * (-lL i j x x' - lR i j x x' - (γE i j : ℂ))).re +
          (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (δ.1 i).mat l k *
              ((∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0)) -
                (γL i : ℂ))).re +
          (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (δ.2.1 j).mat l k *
              ((∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0)) -
                (γR j : ℂ))).re := by
      intro δ
      conv_lhs => rw [constraintSpace_decomp (constraintMap n δ)]
      simp only [map_add, map_sum, map_smul, smul_eq_mul, constraintMap, LinearMap.coe_mk,
        AddHom.coe_mk]
      have h1 : (∑ i : Fin n, (entrySum (δ.1 i).mat).re * ψ (single1 i 1, 0, 0, 0, 0)) =
          (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, (δ.1 i).mat l k * (-(γL i : ℂ))).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hγ : ψ (single1 i 1, 0, 0, 0, 0) = -γL i := by simp [γL]
        rw [hγ, entrySum_eq_sum]
        simp only [Complex.re_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp
      have h2 : (∑ j : Fin n, (entrySum (δ.2.1 j).mat).re * ψ (0, single1 j 1, 0, 0, 0)) =
          (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n, (δ.2.1 j).mat l k * (-(γR j : ℂ))).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hγ : ψ (0, single1 j 1, 0, 0, 0) = -γR j := by simp [γR]
        rw [hγ, entrySum_eq_sum]
        simp only [Complex.re_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by simp
      have h3 : (∑ i : Fin n, ∑ j : Fin n,
            (entrySum (δ.2.2 i j).mat).re * ψ (0, 0, single2 i j 1, 0, 0)) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            (δ.2.2 i j).mat x x' * (-(γE i j : ℂ))).re := by
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.re_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hγ : ψ (0, 0, single2 i j 1, 0, 0) = -γE i j := by simp [γE]
        rw [hγ, entrySum_eq_sum]
        simp only [Complex.re_sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x' _ => by simp
      have h4 : (∑ i : Fin n, ∑ j : Fin n,
            ψ (0, 0, 0, single2 i j
              ⟨(δ.2.2 i j).mat - marginalMat (δ.1 i).mat j,
                (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.1 i).herm j)⟩, 0)) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            (δ.2.2 i j).mat x x' * (-lL i j x x')).re +
          (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (δ.1 i).mat l k *
              (∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0))).re := by
        have hterm : ∀ i j,
            ψ (0, 0, 0, single2 i j
              ⟨(δ.2.2 i j).mat - marginalMat (δ.1 i).mat j,
                (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.1 i).herm j)⟩, 0) =
            (∑ x : Fin 2, ∑ x' : Fin 2, (δ.2.2 i j).mat x x' * (-lL i j x x')).re +
            (∑ l : Fin n, ∑ k : Fin n, (δ.1 i).mat l k *
              lL i j (if j = l then 1 else 0) (if j = k then 1 else 0)).re := by
          intro i j
          have h := hlL i j ⟨(δ.2.2 i j).mat - marginalMat (δ.1 i).mat j,
            (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.1 i).herm j)⟩
          dsimp only at h
          simp only [Matrix.sub_apply] at h
          have hneg : ψ (0, 0, 0, single2 i j
              ⟨(δ.2.2 i j).mat - marginalMat (δ.1 i).mat j,
                (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.1 i).herm j)⟩, 0) =
              -(∑ x : Fin 2, ∑ x' : Fin 2,
                lL i j x x' * ((δ.2.2 i j).mat x x' - marginalMat (δ.1 i).mat j x x')).re := by
            linarith
          rw [hneg]
          simp only [mul_sub, Finset.sum_sub_distrib, Complex.sub_re]
          rw [marginalMat_mul_sum_eq]
          have hsw : (∑ x : Fin 2, ∑ x' : Fin 2, lL i j x x' * (δ.2.2 i j).mat x x') =
              ∑ x : Fin 2, ∑ x' : Fin 2, (δ.2.2 i j).mat x x' * lL i j x x' :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => mul_comm _ _
          rw [hsw]
          simp only [mul_neg, Finset.sum_neg_distrib, Complex.neg_re]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · simp only [Complex.re_sum]
        · simp_rw [← Complex.re_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
      have h5 : (∑ i : Fin n, ∑ j : Fin n,
            ψ (0, 0, 0, 0, single2 i j
              ⟨(δ.2.2 i j).mat - marginalMat (δ.2.1 j).mat i,
                (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.2.1 j).herm i)⟩)) =
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            (δ.2.2 i j).mat x x' * (-lR i j x x')).re +
          (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (δ.2.1 j).mat l k *
              (∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0))).re := by
        have hterm : ∀ i j,
            ψ (0, 0, 0, 0, single2 i j
              ⟨(δ.2.2 i j).mat - marginalMat (δ.2.1 j).mat i,
                (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.2.1 j).herm i)⟩) =
            (∑ x : Fin 2, ∑ x' : Fin 2, (δ.2.2 i j).mat x x' * (-lR i j x x')).re +
            (∑ l : Fin n, ∑ k : Fin n, (δ.2.1 j).mat l k *
              lR i j (if i = l then 1 else 0) (if i = k then 1 else 0)).re := by
          intro i j
          have h := hlR i j ⟨(δ.2.2 i j).mat - marginalMat (δ.2.1 j).mat i,
            (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.2.1 j).herm i)⟩
          dsimp only at h
          simp only [Matrix.sub_apply] at h
          have hneg : ψ (0, 0, 0, 0, single2 i j
              ⟨(δ.2.2 i j).mat - marginalMat (δ.2.1 j).mat i,
                (δ.2.2 i j).herm.sub (marginalMat_isHermitian (δ.2.1 j).herm i)⟩) =
              -(∑ x : Fin 2, ∑ x' : Fin 2,
                lR i j x x' * ((δ.2.2 i j).mat x x' - marginalMat (δ.2.1 j).mat i x x')).re := by
            linarith
          rw [hneg]
          simp only [mul_sub, Finset.sum_sub_distrib, Complex.sub_re]
          rw [marginalMat_mul_sum_eq]
          have hsw : (∑ x : Fin 2, ∑ x' : Fin 2, lR i j x x' * (δ.2.2 i j).mat x x') =
              ∑ x : Fin 2, ∑ x' : Fin 2, (δ.2.2 i j).mat x x' * lR i j x x' :=
            Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => mul_comm _ _
          rw [hsw]
          simp only [mul_neg, Finset.sum_neg_distrib, Complex.neg_re]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        · simp only [Complex.re_sum]
        · simp_rw [← Complex.re_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => by rw [← Finset.mul_sum]
      have hEcomb :
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            (δ.2.2 i j).mat x x' * (-(γE i j : ℂ))).re +
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            (δ.2.2 i j).mat x x' * (-lL i j x x')).re +
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            (δ.2.2 i j).mat x x' * (-lR i j x x')).re =
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            (δ.2.2 i j).mat x x' * (-lL i j x x' - lR i j x x' - (γE i j : ℂ))).re := by
        rw [← Complex.add_re, ← Complex.add_re]
        congr 1
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        ring
      have hLcom :
          (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n, (δ.1 i).mat l k * (-(γL i : ℂ))).re +
          (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (δ.1 i).mat l k *
              (∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0))).re =
          (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (δ.1 i).mat l k *
              ((∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0)) -
                (γL i : ℂ))).re := by
        rw [← Complex.add_re]
        congr 1
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun k _ => ?_
        ring
      have hRcom :
          (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n, (δ.2.1 j).mat l k * (-(γR j : ℂ))).re +
          (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (δ.2.1 j).mat l k *
              (∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0))).re =
          (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            (δ.2.1 j).mat l k *
              ((∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0)) -
                (γR j : ℂ))).re := by
        rw [← Complex.add_re]
        congr 1
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
          Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [h1, h2, h3, h4, h5]
      linarith [hEcomb, hLcom, hRcom]
    refine ⟨γL, γR, γE, lL, lR, fun i j => ⟨hlLherm i j, hlRherm i j⟩, ?_, ?_, ?_⟩
    · intro i j x x'
      let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun y y' =>
        -Complex.log (deEdgeWeightMat (θ i j) 0 y y') - Complex.log (β.bE i j y y') - 1
      let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun y y' =>
        -lL i j y y' - lR i j y y' - (γE i j : ℂ)
      have hAherm : A.IsHermitian := by
        have hW := log_mat_isHermitian (deEdgeWeightMat_isHermitian (θ i j) 0)
          (deEdgeWeightMat_zero_mem_slitPlane (hθ i j))
        have hbE := log_mat_isHermitian (hβ.2.2.1 i j).2.isHermitian (hβcut.2.2 i j)
        ext y y'
        simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_neg, star_one]
        have hW' : star (Complex.log (deEdgeWeightMat (θ i j) 0 y' y)) =
            Complex.log (deEdgeWeightMat (θ i j) 0 y y') := by
          simpa [Matrix.of_apply] using hW.apply y y'
        have hbE' : star (Complex.log (β.bE i j y' y)) = Complex.log (β.bE i j y y') := by
          simpa [Matrix.of_apply] using hbE.apply y y'
        rw [hW', hbE']
      have hBherm : B.IsHermitian := by
        ext y y'
        simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_neg]
        have hγ : star (γE i j : ℂ) = (γE i j : ℂ) := by simp
        rw [(hlLherm i j).apply y y', (hlRherm i j).apply y y', hγ]
      have heq : A x x' = B x x' := hermMat_entry_eq_of_pairing hAherm hBherm (fun M hM => by
        let δ : TangentSpace n := (0, 0, single2 i j ⟨M, hM⟩)
        have hδ : ψ (constraintMap n δ) = φ δ :=
          congrFun (congrArg DFunLike.coe hψ) δ
        have hφ : φ δ = (∑ y : Fin 2, ∑ y' : Fin 2, A y y' * M y y').re := by
          change betheFirstVariation θ β (toPseudoBelief δ) = _
          dsimp only [toPseudoBelief, δ]
          rw [betheFirstVariation_def]
          have hL0 : (∑ i' : Fin n, ∑ l : Fin n, ∑ k : Fin n,
              ((0 : Fin n → HermMat n) i').mat l k * (Complex.log (β.bL i' l k) + 1)).re = 0 := by
            simp
          have hR0 : (∑ j' : Fin n, ∑ l : Fin n, ∑ k : Fin n,
              ((0 : Fin n → HermMat n) j').mat l k * (Complex.log (β.bR j' l k) + 1)).re = 0 := by
            simp
          rw [hL0, hR0, add_zero, add_zero]
          congr 1
          rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun j' _ => by
              simp [single2, hi]) (fun h => absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single j (fun j' _ hj => by simp [single2, hj])
            (fun h => absurd (Finset.mem_univ _) h)]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          simp only [single2, and_self, ↓reduceIte, A, Matrix.of_apply]; ring
        have hψδ : ψ (constraintMap n δ) = (∑ y : Fin 2, ∑ y' : Fin 2, B y y' * M y y').re := by
          rw [hpsi δ]
          dsimp only [δ]
          have hL0 : (∑ i' : Fin n, ∑ l : Fin n, ∑ k : Fin n,
              ((0 : Fin n → HermMat n) i').mat l k *
                ((∑ j' : Fin n, lL i' j' (if j' = l then 1 else 0) (if j' = k then 1 else 0)) -
                  (γL i' : ℂ))).re = 0 := by simp
          have hR0 : (∑ j' : Fin n, ∑ l : Fin n, ∑ k : Fin n,
              ((0 : Fin n → HermMat n) j').mat l k *
                ((∑ i' : Fin n, lR i' j' (if i' = l then 1 else 0) (if i' = k then 1 else 0)) -
                  (γR j' : ℂ))).re = 0 := by simp
          rw [hL0, hR0, add_zero, add_zero]
          congr 1
          rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun j' _ => by
              simp [single2, hi]) (fun h => absurd (Finset.mem_univ _) h)]
          rw [Finset.sum_eq_single j (fun j' _ hj => by simp [single2, hj])
            (fun h => absurd (Finset.mem_univ _) h)]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
          simp only [single2, and_self, ↓reduceIte, B, Matrix.of_apply]; ring
        linarith) x x'
      simp only [A, B, Matrix.of_apply] at heq
      linear_combination -heq
    · intro i l k
      let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun p q => Complex.log (β.bL i p q) + 1
      let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun p q =>
        (∑ j : Fin n, lL i j (if j = p then 1 else 0) (if j = q then 1 else 0)) - (γL i : ℂ)
      have hAherm : A.IsHermitian := by
        have hbL := log_mat_isHermitian (hβ.1 i).2.isHermitian (hβcut.1 i)
        ext p q
        simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_add, star_one]
        have hbL' : star (Complex.log (β.bL i q p)) = Complex.log (β.bL i p q) := by
          simpa [Matrix.of_apply] using hbL.apply p q
        rw [hbL']
      have hBherm : B.IsHermitian := by
        ext p q
        simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_sum]
        have hγ : star (γL i : ℂ) = (γL i : ℂ) := by simp
        rw [hγ]
        congr 1
        refine Finset.sum_congr rfl fun j _ => (hlLherm i j).apply _ _
      have heq : A l k = B l k := hermMat_entry_eq_of_pairing hAherm hBherm (fun M hM => by
        let δ : TangentSpace n := (single1 i ⟨M, hM⟩, 0, 0)
        have hδ : ψ (constraintMap n δ) = φ δ :=
          congrFun (congrArg DFunLike.coe hψ) δ
        have hφ : φ δ = (∑ p : Fin n, ∑ q : Fin n, A p q * M p q).re := by
          change betheFirstVariation θ β (toPseudoBelief δ) = _
          dsimp only [toPseudoBelief, δ]
          rw [betheFirstVariation_def]
          have hE0 : (∑ i' : Fin n, ∑ j' : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
              ((0 : Fin n → Fin n → HermMat 2) i' j').mat x x' *
                (-Complex.log (deEdgeWeightMat (θ i' j') 0 x x') -
                  Complex.log (β.bE i' j' x x') - 1)).re = 0 := by simp
          have hR0 : (∑ j' : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              ((0 : Fin n → HermMat n) j').mat p q * (Complex.log (β.bR j' p q) + 1)).re = 0 := by
            simp
          rw [hE0, hR0, zero_add, add_zero]
          congr 1
          rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun p _ =>
              Finset.sum_eq_zero fun q _ => by simp [single1, hi])
            (fun h => absurd (Finset.mem_univ _) h)]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp only [single1, ↓reduceIte, A, Matrix.of_apply]; ring
        have hψδ : ψ (constraintMap n δ) = (∑ p : Fin n, ∑ q : Fin n, B p q * M p q).re := by
          rw [hpsi δ]
          dsimp only [δ]
          have hE0 : (∑ i' : Fin n, ∑ j' : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
              ((0 : Fin n → Fin n → HermMat 2) i' j').mat x x' *
                (-lL i' j' x x' - lR i' j' x x' - (γE i' j' : ℂ))).re = 0 := by simp
          have hR0 : (∑ j' : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              ((0 : Fin n → HermMat n) j').mat p q *
                ((∑ i' : Fin n, lR i' j' (if i' = p then 1 else 0) (if i' = q then 1 else 0)) -
                  (γR j' : ℂ))).re = 0 := by simp
          rw [hE0, hR0, zero_add, add_zero]
          congr 1
          rw [Finset.sum_eq_single i (fun i' _ hi => Finset.sum_eq_zero fun p _ =>
              Finset.sum_eq_zero fun q _ => by simp [single1, hi])
            (fun h => absurd (Finset.mem_univ _) h)]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp only [single1, ↓reduceIte, B, Matrix.of_apply]; ring
        linarith) l k
      simp only [A, B, Matrix.of_apply] at heq
      linear_combination heq
    · intro j l k
      let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun p q => Complex.log (β.bR j p q) + 1
      let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun p q =>
        (∑ i : Fin n, lR i j (if i = p then 1 else 0) (if i = q then 1 else 0)) - (γR j : ℂ)
      have hAherm : A.IsHermitian := by
        have hbR := log_mat_isHermitian (hβ.2.1 j).2.isHermitian (hβcut.2.1 j)
        ext p q
        simp only [A, Matrix.conjTranspose_apply, Matrix.of_apply, star_add, star_one]
        have hbR' : star (Complex.log (β.bR j q p)) = Complex.log (β.bR j p q) := by
          simpa [Matrix.of_apply] using hbR.apply p q
        rw [hbR']
      have hBherm : B.IsHermitian := by
        ext p q
        simp only [B, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_sum]
        have hγ : star (γR j : ℂ) = (γR j : ℂ) := by simp
        rw [hγ]
        congr 1
        refine Finset.sum_congr rfl fun i _ => (hlRherm i j).apply _ _
      have heq : A l k = B l k := hermMat_entry_eq_of_pairing hAherm hBherm (fun M hM => by
        let δ : TangentSpace n := (0, single1 j ⟨M, hM⟩, 0)
        have hδ : ψ (constraintMap n δ) = φ δ :=
          congrFun (congrArg DFunLike.coe hψ) δ
        have hφ : φ δ = (∑ p : Fin n, ∑ q : Fin n, A p q * M p q).re := by
          change betheFirstVariation θ β (toPseudoBelief δ) = _
          dsimp only [toPseudoBelief, δ]
          rw [betheFirstVariation_def]
          have hE0 : (∑ i' : Fin n, ∑ j' : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
              ((0 : Fin n → Fin n → HermMat 2) i' j').mat x x' *
                (-Complex.log (deEdgeWeightMat (θ i' j') 0 x x') -
                  Complex.log (β.bE i' j' x x') - 1)).re = 0 := by simp
          have hL0 : (∑ i' : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              ((0 : Fin n → HermMat n) i').mat p q * (Complex.log (β.bL i' p q) + 1)).re = 0 := by
            simp
          rw [hE0, hL0, zero_add, zero_add]
          congr 1
          rw [Finset.sum_eq_single j (fun j' _ hj => Finset.sum_eq_zero fun p _ =>
              Finset.sum_eq_zero fun q _ => by simp [single1, hj])
            (fun h => absurd (Finset.mem_univ _) h)]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp only [single1, ↓reduceIte, A, Matrix.of_apply]; ring
        have hψδ : ψ (constraintMap n δ) = (∑ p : Fin n, ∑ q : Fin n, B p q * M p q).re := by
          rw [hpsi δ]
          dsimp only [δ]
          have hE0 : (∑ i' : Fin n, ∑ j' : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
              ((0 : Fin n → Fin n → HermMat 2) i' j').mat x x' *
                (-lL i' j' x x' - lR i' j' x x' - (γE i' j' : ℂ))).re = 0 := by simp
          have hL0 : (∑ i' : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              ((0 : Fin n → HermMat n) i').mat p q *
                ((∑ j' : Fin n, lL i' j' (if j' = p then 1 else 0) (if j' = q then 1 else 0)) -
                  (γL i' : ℂ))).re = 0 := by simp
          rw [hE0, hL0, zero_add, zero_add]
          congr 1
          rw [Finset.sum_eq_single j (fun j' _ hj => Finset.sum_eq_zero fun p _ =>
              Finset.sum_eq_zero fun q _ => by simp [single1, hj])
            (fun h => absurd (Finset.mem_univ _) h)]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          simp only [single1, ↓reduceIte, B, Matrix.of_apply]; ring
        linarith) l k
      simp only [A, B, Matrix.of_apply] at heq
      linear_combination heq
  · rintro ⟨γL, γR, γE, lL, lR, _, hbE, hbL, hbR⟩
    rw [isBetheStationaryPoint_def]
    refine ⟨(mem_beliefPolytope_iff β).mpr hβ, fun δ hδ => ?_⟩
    rw [isBetheTangent_def] at hδ
    have hderiv := hasDerivAt_betheFreeEnergy (δ := δ) hθ hβcut
    have hzero : betheFirstVariation θ β δ = 0 := by
      rw [betheFirstVariation_def]
      have h1 : (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            δ.bE i j x x' * (-Complex.log (deEdgeWeightMat (θ i j) 0 x x') -
              Complex.log (β.bE i j x x') - 1)) =
          (∑ i : Fin n, ∑ j : Fin n, -(γE i j : ℂ) * entrySum (δ.bE i j)) -
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2, lL i j x x' * δ.bE i j x x') -
          (∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2, lR i j x x' * δ.bE i j x x') := by
        simp only [entrySum_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        rw [hbE i j x x']
        ring
      have h2 : (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            δ.bL i l k * (Complex.log (β.bL i l k) + 1)) =
          (∑ i : Fin n, -(γL i : ℂ) * entrySum (δ.bL i)) +
          ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            lL i j x x' * marginalMat (δ.bL i) j x x' := by
        have hterm : ∀ i : Fin n,
            (∑ l : Fin n, ∑ k : Fin n, δ.bL i l k * (Complex.log (β.bL i l k) + 1)) =
            -(γL i : ℂ) * entrySum (δ.bL i) +
              ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
                lL i j x x' * marginalMat (δ.bL i) j x x' := by
          intro i
          simp_rw [marginalMat_mul_sum_eq]
          have hswap :
              (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
                δ.bL i l k * lL i j (if j = l then 1 else 0) (if j = k then 1 else 0)) =
              ∑ l : Fin n, ∑ k : Fin n, ∑ j : Fin n,
                δ.bL i l k * lL i j (if j = l then 1 else 0) (if j = k then 1 else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
          rw [hswap]
          simp only [entrySum_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hbL i l k]
          have hring : δ.bL i l k *
              ((∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0)) -
                1 - (γL i : ℂ) + 1) =
              -(γL i : ℂ) * δ.bL i l k +
                δ.bL i l k *
                  ∑ j : Fin n, lL i j (if j = l then 1 else 0) (if j = k then 1 else 0) := by
            ring
          rw [hring, Finset.mul_sum]
        simp_rw [hterm, Finset.sum_add_distrib]
      have h3 : (∑ j : Fin n, ∑ l : Fin n, ∑ k : Fin n,
            δ.bR j l k * (Complex.log (β.bR j l k) + 1)) =
          (∑ j : Fin n, -(γR j : ℂ) * entrySum (δ.bR j)) +
          ∑ i : Fin n, ∑ j : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
            lR i j x x' * marginalMat (δ.bR j) i x x' := by
        have hterm : ∀ j : Fin n,
            (∑ l : Fin n, ∑ k : Fin n, δ.bR j l k * (Complex.log (β.bR j l k) + 1)) =
            -(γR j : ℂ) * entrySum (δ.bR j) +
              ∑ i : Fin n, ∑ x : Fin 2, ∑ x' : Fin 2,
                lR i j x x' * marginalMat (δ.bR j) i x x' := by
          intro j
          simp_rw [marginalMat_mul_sum_eq]
          have hswap :
              (∑ i : Fin n, ∑ l : Fin n, ∑ k : Fin n,
                δ.bR j l k * lR i j (if i = l then 1 else 0) (if i = k then 1 else 0)) =
              ∑ l : Fin n, ∑ k : Fin n, ∑ i : Fin n,
                δ.bR j l k * lR i j (if i = l then 1 else 0) (if i = k then 1 else 0) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_comm
          rw [hswap]
          simp only [entrySum_eq_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hbR j l k]
          have hring : δ.bR j l k *
              ((∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0)) -
                1 - (γR j : ℂ) + 1) =
              -(γR j : ℂ) * δ.bR j l k +
                δ.bR j l k *
                  ∑ i : Fin n, lR i j (if i = l then 1 else 0) (if i = k then 1 else 0) := by
            ring
          rw [hring, Finset.mul_sum]
        simp_rw [hterm, Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
      rw [h1, h2, h3]
      simp only [hδ.1, hδ.2.1, (hδ.2.2.1 _ _).1, ← hδ.2.2.2.1, ← hδ.2.2.2.2,
        mul_zero, Finset.sum_const_zero, zero_sub, zero_add]
      simp only [Complex.sub_re, Complex.neg_re]
      ring
    rwa [hzero] at hderiv

end

end Papers.arxiv_2601_18232
