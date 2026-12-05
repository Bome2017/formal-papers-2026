module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreyhaan Sarkar, "Degree-Four
   Vector-Coordinate SoS Cannot Detect the MUB Upper Bound", arXiv:2606.13903,
   https://arxiv.org/abs/2606.13903. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_13903.AffineMultiplier
public import Papers.arxiv_2606_13903.HaarMoments
public import Papers.arxiv_2606_13903.ProjectorSeparation
public import Papers.arxiv_2606_13903.PseudoExpectation
public import Papers.arxiv_2606_13903.VectorSystem

import Mathlib.Tactic

/-!
# Degree-Four Vector-Coordinate SoS Lower Bounds and Separation

This module establishes the main degree-four Sum-of-Squares (SoS) lower bounds for the two
vector-coordinate formulations of mutually unbiased bases (MUBs), the separation from
projector-coordinate degree four, the dimension-six corollaries, and a concrete genuine MUB
witness in `ℂ^2`.

1. **Quartic equality lower bound**: the Haar pseudoexpectation witnesses that `quarticMUBEqSet m d`
   has a valid degree-four pseudoexpectation and admits no degree-four SoS equality refutation
   for every `d ≥ 2` and `m ≥ 1`.
2. **Hermitian LMI lower bound**: the cross-pair LMI family `lmiFamily m d` is Hermitian of entry
   degree at most `2`, is satisfied by `haarPseudoExpectation m d` via the affine Haar multiplier
   bound and AM-GM, and admits no degree-four mixed equality/LMI SoS refutation for `d ≥ 2`,
   `m ≥ 1`.
3. **Formulation separation and dimension-six consequences**: for `d ≥ 2` and `m > d + 1`,
   both vector-coordinate degree-four formulations admit no refutation whereas the centered
   projector-coordinate Gram system `centeredGramEqSet m d` is refuted at degree four
   (instantiated at `(d, m) = (2, 4)` and `(6, 8)`); moreover, neither vector-coordinate
   formulation refutes seven MUBs in `ℂ^6`.
4. **Intended-domain sanity witness**: an explicit pair of mutually unbiased bases
   `mubWitnessTwoTwo` in `ℂ^2` satisfying `IsMUBSystem`, the quartic polynomial constraints,
   the `2 × 2` Hermitian LMI positivity conditions, and the centered projector Gram equations.

## Main declarations

- `Papers.arxiv_2606_13903.quartic_mub_exists_pseudoExpectation`,
  `Papers.arxiv_2606_13903.quartic_mub_no_degree4_refutation`.
- `Papers.arxiv_2606_13903.CrossPairIdx`, `Papers.arxiv_2606_13903.lmiFamily`,
  `Papers.arxiv_2606_13903.isHermitianPolyMatrix_lmiMatrixPoly`,
  `Papers.arxiv_2606_13903.totalDegree_lmiFamily_le`,
  `Papers.arxiv_2606_13903.haarPseudoExpectation_satisfies_lmi`,
  `Papers.arxiv_2606_13903.lmi_mub_exists_pseudoExpectation`,
  `Papers.arxiv_2606_13903.lmi_mub_no_degree4_refutation`.
- `Papers.arxiv_2606_13903.formulation_separation`,
  `Papers.arxiv_2606_13903.formulation_separation_two_four`,
  `Papers.arxiv_2606_13903.formulation_separation_six_eight`.
- `Papers.arxiv_2606_13903.quartic_mub_no_degree4_refutation_six_seven`,
  `Papers.arxiv_2606_13903.lmi_mub_no_degree4_refutation_six_seven`.
- `Papers.arxiv_2606_13903.mubWitnessTwoTwo`,
  `Papers.arxiv_2606_13903.mubWitnessTwoTwo_def`,
  `Papers.arxiv_2606_13903.isMUBSystem_mubWitnessTwoTwo`,
  `Papers.arxiv_2606_13903.mubWitnessTwoTwo_eval_quarticMUBEqSet`,
  `Papers.arxiv_2606_13903.mubWitnessTwoTwo_eval_lmi_posSemidef`,
  `Papers.arxiv_2606_13903.mubWitnessTwoTwo_eval_centeredGramEqSet`.

## Source correspondence

Formalizes Sections 5, 7, 8 (the separation corollary and remark), and 9 of Shreyhaan Sarkar,
"Degree-Four Vector-Coordinate SoS Cannot Detect the MUB Upper Bound" (`arXiv:2606.13903`),
`mub_degree4_sos_lower_bound_arxiv_final.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2606_13903

open scoped ComplexOrder

/-! ### Quartic vector-coordinate SoS lower bound -/

/-- For every `d ≥ 2` and `m ≥ 1`, the quartic MUB equality formulation admits a degree-four
pseudoexpectation satisfying all equality constraints to degree four. -/
theorem quartic_mub_exists_pseudoExpectation {d m : ℕ} :
    2 ≤ d → 1 ≤ m →
      ∃ L : MvPolynomial.restrictTotalDegree (CoordIdx m d) ℝ 4 →ₗ[ℝ] ℝ,
        IsDegreeFourPseudoExpectation L ∧ SatisfiesDegreeFourEq L (quarticMUBEqSet m d) :=
  fun _ _ ↦
    ⟨haarPseudoExpectation m d, haarPseudoExpectation_isDegreeFourPseudoExpectation m d,
      haarPseudoExpectation_satisfies_quarticMUBEqSet m d⟩

/-- For every `d ≥ 2` and `m ≥ 1`, the quartic MUB equality formulation has no degree-four SoS
equality refutation. -/
theorem quartic_mub_no_degree4_refutation {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    ¬ HasDegreeFourEqRefutation (quarticMUBEqSet m d) := by
  obtain ⟨L, hL, hQ⟩ := quartic_mub_exists_pseudoExpectation hd hm
  exact not_hasDegreeFourEqRefutation_of_pseudoExpectation hL hQ

/-! ### Hermitian `2 × 2` LMI family and mixed SoS lower bound -/

/-- Index type for distinct-basis pairs of vector indices `((k, i), (ℓ, j))` with `k ≠ ℓ`. -/
abbrev CrossPairIdx (m d : ℕ) : Type :=
  {p : (Fin m × Fin d) × (Fin m × Fin d) // p.1.1 ≠ p.2.1}

/-- The family of `2 × 2` Hermitian cross-coherence LMI matrix polynomials indexed by distinct-basis
pairs `CrossPairIdx m d`. -/
def lmiFamily (m d : ℕ) (idx : CrossPairIdx m d) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (CoordIdx m d) ℂ) :=
  lmiMatrixPoly d idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2

/-- Definitional unfolding of `lmiFamily`. -/
theorem lmiFamily_def (m d : ℕ) (idx : CrossPairIdx m d) :
    lmiFamily m d idx = lmiMatrixPoly d idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2 := rfl

/-- Entrywise characterization of `lmiFamily`. -/
@[simp, grind =]
theorem lmiFamily_apply (m d : ℕ) (idx : CrossPairIdx m d) (r s : Fin 2) :
    lmiFamily m d idx r s = lmiMatrixPoly d idx.1.1.1 idx.1.1.2 idx.1.2.1 idx.1.2.2 r s := rfl

private lemma conjPoly_C {σ : Type*} (c : ℂ) :
    conjPoly (MvPolynomial.C c : MvPolynomial σ ℂ) = MvPolynomial.C (starRingEnd ℂ c) := by
  classical
  ext s
  rw [coeff_conjPoly, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

/-- Coefficientwise conjugation sends `coordPolyℂ` to `conjCoordPolyℂ`. -/
@[simp]
theorem conjPoly_coordPolyℂ {m d : ℕ} (k : Fin m) (i r : Fin d) :
    conjPoly (coordPolyℂ k i r) = conjCoordPolyℂ k i r := by
  rw [coordPolyℂ_def, conjCoordPolyℂ_def, ← ofRealPoly_def, map_add, map_mul,
    conjPoly_ofRealPoly, conjPoly_ofRealPoly, conjPoly_C, Complex.conj_I, map_neg]
  ring

/-- Coefficientwise conjugation sends `conjCoordPolyℂ` to `coordPolyℂ`. -/
@[simp]
theorem conjPoly_conjCoordPolyℂ {m d : ℕ} (k : Fin m) (i r : Fin d) :
    conjPoly (conjCoordPolyℂ k i r) = coordPolyℂ k i r := by
  rw [← conjPoly_coordPolyℂ, conjPoly_conjPoly]

/-- Coefficientwise conjugation reverses the arguments of `innerPolyℂ`. -/
@[simp]
theorem conjPoly_innerPolyℂ {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m) (j : Fin d) :
    conjPoly (innerPolyℂ k i ℓ j) = innerPolyℂ ℓ j k i := by
  rw [innerPolyℂ_def, innerPolyℂ_def, map_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [map_mul, conjPoly_conjCoordPolyℂ, conjPoly_coordPolyℂ, mul_comm]

/-- Each cross-coherence matrix polynomial `lmiMatrixPoly d k i ℓ j` is Hermitian. -/
theorem isHermitianPolyMatrix_lmiMatrixPoly {m d : ℕ} (k : Fin m) (i : Fin d) (ℓ : Fin m)
    (j : Fin d) : IsHermitianPolyMatrix (lmiMatrixPoly d k i ℓ j) := by
  intro r s
  fin_cases r <;> fin_cases s <;>
    simp [lmiMatrixPoly_apply, conjPoly_C, conjPoly_innerPolyℂ]

/-- Every member of `lmiFamily m d` is a Hermitian matrix polynomial. -/
theorem isHermitianPolyMatrix_lmiFamily {m d : ℕ} (t : CrossPairIdx m d) :
    IsHermitianPolyMatrix (lmiFamily m d t) :=
  isHermitianPolyMatrix_lmiMatrixPoly t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2

/-- Every entry of `lmiFamily m d t` has total degree at most `2`. -/
theorem totalDegree_lmiFamily_le (m d : ℕ) (t : CrossPairIdx m d) (r s : Fin 2) :
    (lmiFamily m d t r s).totalDegree ≤ 2 :=
  totalDegree_lmiMatrixPoly_le d t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2 r s

private lemma rePoly_C_ofReal_mul {σ : Type*} (c : ℝ) (w : MvPolynomial σ ℂ) :
    rePoly (MvPolynomial.C (c : ℂ) * w) = c • rePoly w := by
  ext s
  simp [MvPolynomial.coeff_C_mul]

private lemma rePoly_add_conjPoly {σ : Type*} (w : MvPolynomial σ ℂ) :
    rePoly (w + conjPoly w) = (2 : ℝ) • rePoly w := by
  rw [map_add, rePoly_conjPoly, two_smul]

private lemma rePoly_hermQuadForm_lmiMatrixPoly {m d : ℕ} (k : Fin m) (i : Fin d)
    (ℓ : Fin m) (j : Fin d) (g : Fin 2 → MvPolynomial (CoordIdx m d) ℂ) :
    rePoly (hermQuadForm (lmiMatrixPoly d k i ℓ j) g) =
      (1 / Real.sqrt d) • rePoly (conjPoly (g 0) * g 0) +
        (1 / Real.sqrt d) • rePoly (conjPoly (g 1) * g 1) +
        (2 : ℝ) • rePoly (conjPoly (g 0) * innerPolyℂ k i ℓ j * g 1) := by
  let p := g 0
  let q := g 1
  let c : ℝ := 1 / Real.sqrt d
  let z := innerPolyℂ k i ℓ j
  have hc : (1 / (Real.sqrt d : ℂ)) = (c : ℂ) := by
    simp [c]
  have hquad :
      hermQuadForm (lmiMatrixPoly d k i ℓ j) g =
        MvPolynomial.C (c : ℂ) * (conjPoly p * p) +
          MvPolynomial.C (c : ℂ) * (conjPoly q * q) +
          (conjPoly p * z * q + conjPoly (conjPoly p * z * q)) := by
    rw [hermQuadForm_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [lmiMatrixPoly_apply, hc]
    have h10 : innerPolyℂ ℓ j k i = conjPoly z := (conjPoly_innerPolyℂ k i ℓ j).symm
    have hconj : conjPoly (conjPoly p * z * q) = conjPoly q * conjPoly z * p := by
      simp only [map_mul, conjPoly_conjPoly]
      ring
    dsimp [p, q, z]
    rw [h10, hconj]
    ring
  rw [hquad, map_add, map_add, rePoly_C_ofReal_mul, rePoly_C_ofReal_mul, rePoly_add_conjPoly]

/-- For `d ≥ 2` and distinct bases `k ≠ ℓ`, `haarPseudoExpectation m d` satisfies the degree-four
localizing LMI condition for `lmiMatrixPoly d k i ℓ j`. -/
theorem haarPseudoExpectation_satisfies_lmi {m d : ℕ} (hd : 2 ≤ d) {k ℓ : Fin m} (hkℓ : k ≠ ℓ)
    (i j : Fin d) :
    SatisfiesDegreeFourLMI (haarPseudoExpectation m d) (lmiMatrixPoly d k i ℓ j)
      (totalDegree_lmiMatrixPoly_le d k i ℓ j) := by
  intro g hg
  let p := g 0
  let q := g 1
  let c : ℝ := 1 / Real.sqrt d
  let z := innerPolyℂ k i ℓ j
  let A : ℝ := haarExpectation (rePoly (conjPoly p * p))
  let B : ℝ := haarExpectation (rePoly (conjPoly q * q))
  have hA : 0 ≤ A := haarExpectation_rePoly_conj_mul_self_nonneg p
  have hB : 0 ≤ B := haarExpectation_rePoly_conj_mul_self_nonneg q
  rw [peApply_haarPseudoExpectation, rePoly_hermQuadForm_lmiMatrixPoly, haarExpectation_add,
    haarExpectation_add, haarExpectation_smul, haarExpectation_smul, haarExpectation_smul]
  have hmult : ‖haarExpectationℂ (conjPoly p * z * q)‖ ≤ (1 / (d : ℝ)) * Real.sqrt (A * B) :=
    affine_haar_multiplier_bound hkℓ i j (hg 0) (hg 1)
  have hre_eq :
      haarExpectation (rePoly (conjPoly p * z * q)) =
        (haarExpectationℂ (conjPoly p * z * q)).re :=
    (haarExpectationℂ_rePoly _).symm
  have hre_lb :
      -((1 / (d : ℝ)) * Real.sqrt (A * B)) ≤ haarExpectation (rePoly (conjPoly p * z * q)) := by
    rw [hre_eq]
    have h1 : -(haarExpectationℂ (conjPoly p * z * q)).re ≤
        ‖haarExpectationℂ (conjPoly p * z * q)‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    linarith
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_le : Real.sqrt d ≤ d := by
    refine Real.sqrt_le_iff.mpr ⟨by linarith, ?_⟩
    nlinarith
  have hc_ge : 1 / (d : ℝ) ≤ c := one_div_le_one_div_of_le hsqrt_pos hsqrt_le
  have hc_nonneg : 0 ≤ c := by positivity
  have hamgm : 2 * Real.sqrt (A * B) ≤ A + B := by
    have hsq : 0 ≤ (Real.sqrt A - Real.sqrt B) ^ 2 := sq_nonneg _
    have hmul : Real.sqrt A * Real.sqrt B = Real.sqrt (A * B) := (Real.sqrt_mul hA B).symm
    linarith [Real.sq_sqrt hA, Real.sq_sqrt hB]
  have h1 : (1 / (d : ℝ)) * Real.sqrt (A * B) ≤ c * Real.sqrt (A * B) :=
    mul_le_mul_of_nonneg_right hc_ge (Real.sqrt_nonneg _)
  have h2 : 2 * (c * Real.sqrt (A * B)) ≤ c * (A + B) := by
    calc
      2 * (c * Real.sqrt (A * B)) = c * (2 * Real.sqrt (A * B)) := by ring
      _ ≤ c * (A + B) := mul_le_mul_of_nonneg_left hamgm hc_nonneg
  change 0 ≤ c * A + c * B + 2 * haarExpectation (rePoly (conjPoly p * z * q))
  linarith

/-- For every `d ≥ 2` and `m ≥ 1`, `haarPseudoExpectation m d` is a degree-four pseudoexpectation
satisfying the same-basis equalities and every cross-pair `2 × 2` Hermitian LMI condition. -/
theorem lmi_mub_exists_pseudoExpectation {d m : ℕ} (hd : 2 ≤ d) :
    1 ≤ m →
      ∃ L : MvPolynomial.restrictTotalDegree (CoordIdx m d) ℝ 4 →ₗ[ℝ] ℝ,
        IsDegreeFourPseudoExpectation L ∧ SatisfiesDegreeFourEq L (sameBasisEqSet m d) ∧
          ∀ t : CrossPairIdx m d, SatisfiesDegreeFourLMI L (lmiFamily m d t)
            (totalDegree_lmiFamily_le m d t) :=
  fun _ ↦
    ⟨haarPseudoExpectation m d, haarPseudoExpectation_isDegreeFourPseudoExpectation m d,
      haarPseudoExpectation_satisfies_sameBasis m d,
      fun t ↦ haarPseudoExpectation_satisfies_lmi hd t.2 t.1.1.2 t.1.2.2⟩

/-- For every `d ≥ 2` and `m ≥ 1`, the `2 × 2` Hermitian LMI vector-coordinate formulation of `m`
MUBs in `ℂ^d` has no degree-four mixed equality/LMI SoS refutation. -/
theorem lmi_mub_no_degree4_refutation {d m : ℕ} (hd : 2 ≤ d) (hm : 1 ≤ m) :
    ¬ HasDegreeFourMixedRefutation (sameBasisEqSet m d) (lmiFamily m d) := by
  obtain ⟨L, hL, hQ, hM⟩ := lmi_mub_exists_pseudoExpectation hd hm
  exact not_hasDegreeFourMixedRefutation_of_pseudoExpectation
    (totalDegree_lmiFamily_le m d) hL hQ hM

/-! ### Formulation separation and dimension-six consequences -/

/-- Whenever `d ≥ 2` and `m > d + 1`, neither degree-four vector-coordinate SoS formulation can
refute `m` mutually unbiased bases in `ℂ^d`, whereas the centered projector-coordinate Gram system
admits a degree-four SoS refutation. -/
theorem formulation_separation {d m : ℕ} (hd : 2 ≤ d) (hm : d + 1 < m) :
    (¬ HasDegreeFourEqRefutation (quarticMUBEqSet m d)) ∧
      (¬ HasDegreeFourMixedRefutation (sameBasisEqSet m d) (lmiFamily m d)) ∧
      HasDegreeFourEqRefutation (centeredGramEqSet m d) :=
  ⟨quartic_mub_no_degree4_refutation hd (by omega),
    lmi_mub_no_degree4_refutation hd (by omega),
    projector_degree4_sos_refutation hd hm⟩

/-- Concrete formulation separation for `d = 2` and `m = 4`. -/
theorem formulation_separation_two_four :
    (¬ HasDegreeFourEqRefutation (quarticMUBEqSet 4 2)) ∧
      (¬ HasDegreeFourMixedRefutation (sameBasisEqSet 4 2) (lmiFamily 4 2)) ∧
      HasDegreeFourEqRefutation (centeredGramEqSet 4 2) :=
  formulation_separation (by decide) (by decide)

/-- Concrete formulation separation for `d = 6` and `m = 8`. -/
theorem formulation_separation_six_eight :
    (¬ HasDegreeFourEqRefutation (quarticMUBEqSet 8 6)) ∧
      (¬ HasDegreeFourMixedRefutation (sameBasisEqSet 8 6) (lmiFamily 8 6)) ∧
      HasDegreeFourEqRefutation (centeredGramEqSet 8 6) :=
  formulation_separation (by decide) (by decide)

/-- In dimension `d = 6`, the quartic vector-coordinate equality formulation admits no degree-four
SoS refutation for `m = 7` mutually unbiased bases. -/
theorem quartic_mub_no_degree4_refutation_six_seven :
    ¬ HasDegreeFourEqRefutation (quarticMUBEqSet 7 6) :=
  quartic_mub_no_degree4_refutation (by decide) (by decide)

/-- In dimension `d = 6`, the `2 × 2` Hermitian LMI vector-coordinate formulation admits no
degree-four mixed SoS refutation for `m = 7` mutually unbiased bases. -/
theorem lmi_mub_no_degree4_refutation_six_seven :
    ¬ HasDegreeFourMixedRefutation (sameBasisEqSet 7 6) (lmiFamily 7 6) :=
  lmi_mub_no_degree4_refutation (by decide) (by decide)

/-! ### Non-degenerate intended-domain sanity witness (`d = 2, m = 2`) -/

/-- Explicit pair of mutually unbiased bases in `ℂ^2`: basis `0` is the computational basis
`e₀, e₁` and basis `1` is the Hadamard basis `(e₀ + e₁) / √2, (e₀ - e₁) / √2`. -/
def mubWitnessTwoTwo (k i r : Fin 2) : ℂ :=
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  if k = 0 then (if i = r then 1 else 0)
  else if i = 1 ∧ r = 1 then -c else c

/-- Definitional unfolding of `mubWitnessTwoTwo`. -/
theorem mubWitnessTwoTwo_def (k i r : Fin 2) :
    mubWitnessTwoTwo k i r =
      let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      if k = 0 then (if i = r then 1 else 0)
      else if i = 1 ∧ r = 1 then -c else c := rfl

/-- The computational and Hadamard basis pair `mubWitnessTwoTwo` is a genuine system of two
mutually unbiased bases in `ℂ^2`. -/
theorem isMUBSystem_mubWitnessTwoTwo : IsMUBSystem mubWitnessTwoTwo := by
  have hnormSq : Complex.normSq ((Real.sqrt 2 : ℂ)⁻¹) = 1 / 2 := by
    rw [← Complex.ofReal_inv, Complex.normSq_ofReal, ← sq, inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hinv_c : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  constructor
  · intro k i j
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [dotProduct, Fin.sum_univ_two, mubWitnessTwoTwo]
    all_goals ring_nf
    all_goals rw [hinv_c]
    all_goals norm_num
  · intro k ℓ hkℓ i j
    fin_cases k <;> fin_cases ℓ
    · exact (hkℓ rfl).elim
    · fin_cases i <;> fin_cases j <;>
        simp [dotProduct, Fin.sum_univ_two, mubWitnessTwoTwo, hnormSq]
    · fin_cases i <;> fin_cases j <;>
        simp [dotProduct, mubWitnessTwoTwo, hnormSq]
    · exact (hkℓ rfl).elim

/-- The witness `mubWitnessTwoTwo` satisfies every polynomial constraint in `quarticMUBEqSet 2 2`.
-/
theorem mubWitnessTwoTwo_eval_quarticMUBEqSet :
    ∀ p ∈ quarticMUBEqSet 2 2, MvPolynomial.eval (vecCoords mubWitnessTwoTwo) p = 0 :=
  (isMUBSystem_iff_eval_quarticMUBEqSet mubWitnessTwoTwo).mp isMUBSystem_mubWitnessTwoTwo

/-- The witness `mubWitnessTwoTwo` satisfies same-basis orthonormality and all `2 × 2` Hermitian
LMI positivity constraints. -/
theorem mubWitnessTwoTwo_eval_lmi_posSemidef :
    IsOrthonormalBasisSystem mubWitnessTwoTwo ∧
      ∀ t : CrossPairIdx 2 2,
        (evalLmiMatrix 2 mubWitnessTwoTwo t.1.1.1 t.1.1.2 t.1.2.1 t.1.2.2).PosSemidef := by
  have h := (isMUBSystem_iff_eval_lmi_posSemidef mubWitnessTwoTwo).mp isMUBSystem_mubWitnessTwoTwo
  exact ⟨h.1, fun t ↦ h.2 t.1.1.1 t.1.2.1 t.2 t.1.1.2 t.1.2.2⟩

/-- The centered projector coordinates of `mubWitnessTwoTwo` satisfy every polynomial constraint in
`centeredGramEqSet 2 2`. -/
theorem mubWitnessTwoTwo_eval_centeredGramEqSet :
    ∀ p ∈ centeredGramEqSet 2 2,
      MvPolynomial.eval
        (projCoords (mubCenteredGramCoords (by decide) mubWitnessTwoTwo)) p = 0 :=
  fun _ hp ↦
    eval_centeredGramEqSet_mubCenteredGramCoords (by decide) isMUBSystem_mubWitnessTwoTwo hp

end Papers.arxiv_2606_13903
