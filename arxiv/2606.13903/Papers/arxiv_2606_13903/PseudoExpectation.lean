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

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.MvPolynomial.Basic

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# Degree-Four Pseudoexpectations and Refutations over Real and Complex Polynomials

This module formalizes the general degree-four pseudoexpectation, equality-satisfaction,
Hermitian matrix polynomial localizing, and Sum-of-Squares (SoS) refutation framework for
multivariate polynomials over `ℝ` (and complexified polynomial expressions over `ℂ`) with an
arbitrary variable index type `σ`.

1. **Bounded-degree membership and `peApply`**: characterizations `mem_restrictTotalDegree_iff`,
   `totalDegree_sq_le_four`, and `sq_mem_restrictTotalDegree`, together with the evaluation helper
   `peApply` on `MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ` and its linearity API.
2. **Complexification and Hermitian polynomial matrices**: the `ℝ`-linear real-part and
   imaginary-part projections `rePoly`, `imPoly`, conjugation `conjPoly`, real embedding
   `ofRealPoly`, Hermitian matrix polynomials `IsHermitianPolyMatrix`, and Hermitian quadratic
   forms `hermQuadForm` with reality and degree bounds.
3. **Degree-four pseudoexpectations and refutations**: `IsDegreeFourPseudoExpectation`,
   `SatisfiesDegreeFourEq`, `SatisfiesDegreeFourLMI`, complexified pseudoexpectation `complexPE`,
   real restriction of complex LMI positivity, and the equality and mixed equality/LMI refutation
   predicates `HasDegreeFourEqRefutation` and `HasDegreeFourMixedRefutation`.
4. **Soundness and quartic multiplier rigidity**: impossibility of equality and mixed refutations
   in the presence of a satisfying degree-four pseudoexpectation, and automatic vanishing of all
   degree-at-most-four polynomial multiples of a degree-four constraint with vanishing
   pseudoexpectation.

## Main declarations

- `Papers.arxiv_2606_13903.mem_restrictTotalDegree_iff`,
  `Papers.arxiv_2606_13903.totalDegree_sq_le_four`,
  `Papers.arxiv_2606_13903.sq_mem_restrictTotalDegree`,
  `Papers.arxiv_2606_13903.peApply`.
- `Papers.arxiv_2606_13903.rePoly`, `Papers.arxiv_2606_13903.imPoly`,
  `Papers.arxiv_2606_13903.conjPoly`, `Papers.arxiv_2606_13903.ofRealPoly`,
  `Papers.arxiv_2606_13903.IsHermitianPolyMatrix`,
  `Papers.arxiv_2606_13903.hermQuadForm`.
- `Papers.arxiv_2606_13903.IsDegreeFourPseudoExpectation`,
  `Papers.arxiv_2606_13903.SatisfiesDegreeFourEq`,
  `Papers.arxiv_2606_13903.SatisfiesDegreeFourLMI`,
  `Papers.arxiv_2606_13903.complexPE`,
  `Papers.arxiv_2606_13903.HasDegreeFourEqRefutation`,
  `Papers.arxiv_2606_13903.HasDegreeFourMixedRefutation`.
- `Papers.arxiv_2606_13903.not_hasDegreeFourEqRefutation_of_pseudoExpectation`,
  `Papers.arxiv_2606_13903.not_hasDegreeFourMixedRefutation_of_pseudoExpectation`,
  `Papers.arxiv_2606_13903.satisfiesDegreeFourEq_of_totalDegree_four`.

## Source correspondence

Formalizes Section 4 ("Degree-four pseudoexpectations and refutations") of Shreyhaan Sarkar,
"Degree-Four Vector-Coordinate SoS Cannot Detect the MUB Upper Bound" (`arXiv:2606.13903`),
together with the degree-four constant-multiplier observation used for quartic cross-unbiasedness
constraints.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_13903

open MvPolynomial

section BoundedDegree

variable {σ : Type*}

/-- Membership in `MvPolynomial.restrictTotalDegree σ ℝ d` is equivalent to `totalDegree ≤ d`. -/
@[simp]
theorem mem_restrictTotalDegree_iff (d : ℕ) (p : MvPolynomial σ ℝ) :
    p ∈ MvPolynomial.restrictTotalDegree σ ℝ d ↔ p.totalDegree ≤ d :=
  MvPolynomial.mem_restrictTotalDegree σ d p

/-- If `f` has total degree at most `2`, then `f ^ 2` has total degree at most `4`. -/
theorem totalDegree_sq_le_four {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2) :
    (f ^ 2).totalDegree ≤ 4 :=
  (MvPolynomial.totalDegree_pow f 2).trans (by omega)

/-- If `f` has total degree at most `2`, then `f ^ 2` belongs to
`MvPolynomial.restrictTotalDegree σ ℝ 4`. -/
theorem sq_mem_restrictTotalDegree {f : MvPolynomial σ ℝ} (hf : f.totalDegree ≤ 2) :
    f ^ 2 ∈ MvPolynomial.restrictTotalDegree σ ℝ 4 :=
  (mem_restrictTotalDegree_iff 4 (f ^ 2)).mpr (totalDegree_sq_le_four hf)

/-- Apply a linear functional on polynomials of total degree at most `4` to a polynomial `p`
together with its degree bound `hp : p.totalDegree ≤ 4`. -/
noncomputable def peApply (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 4) : ℝ :=
  L ⟨p, (MvPolynomial.mem_restrictTotalDegree σ 4 p).mpr hp⟩

/-- Definitional unfolding of `peApply`. -/
theorem peApply_def (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 4) :
    peApply L p hp = L ⟨p, (MvPolynomial.mem_restrictTotalDegree σ 4 p).mpr hp⟩ := rfl

/-- `peApply` is independent of the proof of `p.totalDegree ≤ 4`, and depends only on `p`. -/
theorem peApply_congr (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    {p q : MvPolynomial σ ℝ} (hpq : p = q) (hp : p.totalDegree ≤ 4) (hq : q.totalDegree ≤ 4) :
    peApply L p hp = peApply L q hq := by
  subst hpq
  rfl

/-- `peApply L` vanishes on `0`. -/
@[simp]
theorem peApply_zero (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (h0 : (0 : MvPolynomial σ ℝ).totalDegree ≤ 4 := by simp) :
    peApply L 0 h0 = 0 := by
  change L 0 = 0
  exact L.map_zero

/-- `peApply L` evaluates constant polynomials via scaling `peApply L 1`. -/
@[simp]
theorem peApply_C (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ) (c : ℝ)
    (hc : (C c : MvPolynomial σ ℝ).totalDegree ≤ 4 := by simp) :
    peApply L (C c) hc = c * peApply L 1 (by simp) := by
  have hsub : (⟨C c, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hc⟩ :
      MvPolynomial.restrictTotalDegree σ ℝ 4) =
      c • ⟨1, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr (by simp)⟩ := by
    ext1
    simp [MvPolynomial.C_eq_smul_one]
  rw [peApply_def, hsub, L.map_smul, smul_eq_mul, peApply_def]

/-- `peApply L` on `1` with an arbitrary degree proof equals `peApply L 1 (by simp)`. -/
theorem peApply_one (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (h1 : (1 : MvPolynomial σ ℝ).totalDegree ≤ 4 := by simp) :
    peApply L 1 h1 = L ⟨1, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr (by simp)⟩ := rfl

/-- `peApply L` preserves negation. -/
@[simp]
theorem peApply_neg (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 4)
    (hnp : (-p).totalDegree ≤ 4 := by simpa using hp) :
    peApply L (-p) hnp = -peApply L p hp := by
  have hsub : (⟨-p, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hnp⟩ :
      MvPolynomial.restrictTotalDegree σ ℝ 4) =
      -⟨p, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hp⟩ := rfl
  rw [peApply_def, hsub, L.map_neg, peApply_def]

/-- `peApply L` preserves real scalar multiplication. -/
@[simp]
theorem peApply_smul (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (c : ℝ) (p : MvPolynomial σ ℝ) (hp : p.totalDegree ≤ 4)
    (hcp : (c • p).totalDegree ≤ 4 := (MvPolynomial.totalDegree_smul_le c p).trans hp) :
    peApply L (c • p) hcp = c * peApply L p hp := by
  have hsub : (⟨c • p, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hcp⟩ :
      MvPolynomial.restrictTotalDegree σ ℝ 4) =
      c • ⟨p, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hp⟩ := rfl
  rw [peApply_def, hsub, L.map_smul, smul_eq_mul, peApply_def]

/-- `peApply L` preserves addition. -/
@[simp]
theorem peApply_add (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    {p q : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 4) (hq : q.totalDegree ≤ 4)
    (hpq : (p + q).totalDegree ≤ 4 := (MvPolynomial.totalDegree_add p q).trans (max_le hp hq)) :
    peApply L (p + q) hpq = peApply L p hp + peApply L q hq := by
  have hsub : (⟨p + q, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hpq⟩ :
      MvPolynomial.restrictTotalDegree σ ℝ 4) =
      ⟨p, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hp⟩ +
        ⟨q, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hq⟩ := rfl
  rw [peApply_def, hsub, L.map_add, peApply_def, peApply_def]

/-- `peApply L` preserves subtraction. -/
@[simp]
theorem peApply_sub (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    {p q : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ 4) (hq : q.totalDegree ≤ 4)
    (hpq : (p - q).totalDegree ≤ 4 := by
      rw [sub_eq_add_neg]
      exact (MvPolynomial.totalDegree_add p (-q)).trans (max_le hp (by simpa using hq))) :
    peApply L (p - q) hpq = peApply L p hp - peApply L q hq := by
  have hneg : (-q).totalDegree ≤ 4 := by simpa using hq
  rw [peApply_congr L (sub_eq_add_neg p q) hpq
    ((MvPolynomial.totalDegree_add p (-q)).trans (max_le hp hneg))]
  rw [peApply_add L hp hneg, peApply_neg L q hq hneg, sub_eq_add_neg]

/-- `peApply L` distributes over finite sums of polynomials of total degree at most `4`. -/
theorem peApply_sum {κ : Type*} (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (s : Finset κ) (f : κ → MvPolynomial σ ℝ) (hf : ∀ i, (f i).totalDegree ≤ 4)
    (hsum : (∑ i ∈ s, f i).totalDegree ≤ 4 :=
      MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ hf i) :
    peApply L (∑ i ∈ s, f i) hsum = ∑ i ∈ s, peApply L (f i) (hf i) := by
  have hsub : (⟨∑ i ∈ s, f i, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hsum⟩ :
      MvPolynomial.restrictTotalDegree σ ℝ 4) =
      ∑ i ∈ s, ⟨f i, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr (hf i)⟩ := by
    ext1
    simp
  rw [peApply_def, hsub, map_sum]
  rfl

/-- `peApply L` distributes over finite sums whose summands have total degree at most `4` on `s`. -/
theorem peApply_sum_mem {κ : Type*} (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (s : Finset κ) (f : κ → MvPolynomial σ ℝ) (hf : ∀ i ∈ s, (f i).totalDegree ≤ 4)
    (hsum : (∑ i ∈ s, f i).totalDegree ≤ 4 := MvPolynomial.totalDegree_finsetSum_le hf) :
    peApply L (∑ i ∈ s, f i) hsum = ∑ i ∈ s.attach, peApply L (f i.1) (hf i.1 i.2) := by
  have hsub : (⟨∑ i ∈ s, f i, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr hsum⟩ :
      MvPolynomial.restrictTotalDegree σ ℝ 4) =
      ∑ i ∈ s.attach, ⟨f i.1, (MvPolynomial.mem_restrictTotalDegree σ 4 _).mpr (hf i.1 i.2)⟩ := by
    ext1
    simp [Finset.sum_attach]
  rw [peApply_def, hsub, map_sum]
  rfl

end BoundedDegree

section Complexification

variable {σ : Type*}

/-- Real part of a complex multivariate polynomial, defined coefficientwise as an `ℝ`-linear map. -/
noncomputable def rePoly : MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun p := .ofCoeff (Finsupp.mapRange Complex.re Complex.zero_re p.coeff)
  map_add' p q := by
    ext m
    change (Finsupp.mapRange Complex.re Complex.zero_re (p.coeff + q.coeff)) m =
      (Finsupp.mapRange Complex.re Complex.zero_re p.coeff) m +
        (Finsupp.mapRange Complex.re Complex.zero_re q.coeff) m
    simp
  map_smul' c p := by
    ext m
    change (Finsupp.mapRange Complex.re Complex.zero_re (c • p).coeff) m =
      c • (Finsupp.mapRange Complex.re Complex.zero_re p.coeff) m
    simp

/-- Imaginary part of a complex multivariate polynomial, defined coefficientwise as an `ℝ`-linear
map. -/
noncomputable def imPoly : MvPolynomial σ ℂ →ₗ[ℝ] MvPolynomial σ ℝ where
  toFun p := .ofCoeff (Finsupp.mapRange Complex.im Complex.zero_im p.coeff)
  map_add' p q := by
    ext m
    change (Finsupp.mapRange Complex.im Complex.zero_im (p.coeff + q.coeff)) m =
      (Finsupp.mapRange Complex.im Complex.zero_im p.coeff) m +
        (Finsupp.mapRange Complex.im Complex.zero_im q.coeff) m
    simp
  map_smul' c p := by
    ext m
    change (Finsupp.mapRange Complex.im Complex.zero_im (c • p).coeff) m =
      c • (Finsupp.mapRange Complex.im Complex.zero_im p.coeff) m
    simp

/-- Coefficientwise complex conjugation on `MvPolynomial σ ℂ`. -/
noncomputable def conjPoly : MvPolynomial σ ℂ →+* MvPolynomial σ ℂ :=
  MvPolynomial.map (starRingEnd ℂ)

/-- Canonical ring embedding `MvPolynomial σ ℝ →+* MvPolynomial σ ℂ`. -/
noncomputable def ofRealPoly : MvPolynomial σ ℝ →+* MvPolynomial σ ℂ :=
  MvPolynomial.map Complex.ofRealHom

/-- Definitional unfolding of `ofRealPoly`. -/
theorem ofRealPoly_def :
    (ofRealPoly : MvPolynomial σ ℝ →+* MvPolynomial σ ℂ) =
      MvPolynomial.map Complex.ofRealHom := rfl

/-- Coefficients of `rePoly p` are the real parts of coefficients of `p`. -/
@[simp]
theorem coeff_rePoly (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (rePoly p).coeff m = (p.coeff m).re := rfl

/-- Coefficients of `imPoly p` are the imaginary parts of coefficients of `p`. -/
@[simp]
theorem coeff_imPoly (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (imPoly p).coeff m = (p.coeff m).im := rfl

/-- Coefficients of `conjPoly p` are the complex conjugates of coefficients of `p`. -/
@[simp]
theorem coeff_conjPoly (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (conjPoly p).coeff m = starRingEnd ℂ (p.coeff m) :=
  MvPolynomial.coeff_map (starRingEnd ℂ) p m

/-- Coefficients of `ofRealPoly p` are the real coefficients of `p` embedded in `ℂ`. -/
@[simp]
theorem coeff_ofRealPoly (p : MvPolynomial σ ℝ) (m : σ →₀ ℕ) :
    (ofRealPoly p).coeff m = (p.coeff m : ℂ) :=
  MvPolynomial.coeff_map Complex.ofRealHom p m

private theorem support_rePoly_subset (p : MvPolynomial σ ℂ) :
    (rePoly p).support ⊆ p.support :=
  Finsupp.support_mapRange (f := Complex.re) (hf := Complex.zero_re)

private theorem support_imPoly_subset (p : MvPolynomial σ ℂ) :
    (imPoly p).support ⊆ p.support :=
  Finsupp.support_mapRange (f := Complex.im) (hf := Complex.zero_im)

/-- Taking the real part of coefficients does not increase `totalDegree`. -/
theorem totalDegree_rePoly_le (p : MvPolynomial σ ℂ) :
    (rePoly p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun s hs ↦ ?_
  exact MvPolynomial.le_totalDegree (support_rePoly_subset p hs)

/-- Taking the imaginary part of coefficients does not increase `totalDegree`. -/
theorem totalDegree_imPoly_le (p : MvPolynomial σ ℂ) :
    (imPoly p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_le fun s hs ↦ ?_
  exact MvPolynomial.le_totalDegree (support_imPoly_subset p hs)

/-- Coefficientwise complex conjugation preserves (and in particular does not increase)
`totalDegree`. -/
theorem totalDegree_conjPoly_le (p : MvPolynomial σ ℂ) :
    (conjPoly p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_le_of_support_subset (MvPolynomial.support_map_subset _ p)

/-- Embedding a real polynomial into `MvPolynomial σ ℂ` preserves `totalDegree`. -/
@[simp]
theorem totalDegree_ofRealPoly (p : MvPolynomial σ ℝ) :
    (ofRealPoly p).totalDegree = p.totalDegree := by
  have hsup : (ofRealPoly p).support = p.support :=
    MvPolynomial.support_map_of_injective p Complex.ofReal_injective
  simp [MvPolynomial.totalDegree, hsup]

/-- `rePoly` is a left inverse to `ofRealPoly`. -/
@[simp]
theorem rePoly_ofRealPoly (p : MvPolynomial σ ℝ) : rePoly (ofRealPoly p) = p := by
  ext m
  simp

/-- `imPoly` vanishes on `ofRealPoly p`. -/
@[simp]
theorem imPoly_ofRealPoly (p : MvPolynomial σ ℝ) : imPoly (ofRealPoly p) = 0 := by
  ext m
  simp

/-- `conjPoly` fixes every polynomial in the image of `ofRealPoly`. -/
@[simp]
theorem conjPoly_ofRealPoly (p : MvPolynomial σ ℝ) :
    conjPoly (ofRealPoly p) = ofRealPoly p := by
  ext m
  simp

/-- `conjPoly` is an involution. -/
@[simp]
theorem conjPoly_conjPoly (p : MvPolynomial σ ℂ) : conjPoly (conjPoly p) = p := by
  ext m
  simp

/-- Every complex multivariate polynomial decomposes as `rePoly p + I * imPoly p`. -/
theorem ofRealPoly_rePoly_add_I_mul_imPoly (p : MvPolynomial σ ℂ) :
    ofRealPoly (rePoly p) + C Complex.I * ofRealPoly (imPoly p) = p := by
  ext m
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_ofRealPoly, coeff_rePoly,
    MvPolynomial.coeff_C_mul, coeff_imPoly]
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- `rePoly` is invariant under `conjPoly`. -/
@[simp]
theorem rePoly_conjPoly (p : MvPolynomial σ ℂ) : rePoly (conjPoly p) = rePoly p := by
  ext m
  simp

/-- `imPoly` negates under `conjPoly`. -/
@[simp]
theorem imPoly_conjPoly (p : MvPolynomial σ ℂ) : imPoly (conjPoly p) = -imPoly p := by
  ext m
  simp

/-- Evaluating `rePoly p` at a real point `x` equals the real part of evaluating `p` at
`Complex.ofReal ∘ x`. -/
theorem eval_rePoly_of_real (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (rePoly p) = (MvPolynomial.eval (Complex.ofReal ∘ x) p).re := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have hre : rePoly (monomial u a) = monomial u a.re := by
      ext m
      classical
      simp [MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    rw [hre, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hprod : (u.prod fun n e ↦ (Complex.ofReal ∘ x) n ^ e) =
        ((u.prod fun n e ↦ x n ^ e : ℝ) : ℂ) := by
      change (∏ i ∈ u.support, ((x i : ℂ) ^ u i)) =
        ((∏ i ∈ u.support, x i ^ u i : ℝ) : ℂ)
      push_cast
      rfl
    rw [hprod, Complex.re_mul_ofReal]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.eval_add, MvPolynomial.eval_add, Complex.add_re, hp, hq]

/-- Evaluating `imPoly p` at a real point `x` equals the imaginary part of evaluating `p` at
`Complex.ofReal ∘ x`. -/
theorem eval_imPoly_of_real (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval x (imPoly p) = (MvPolynomial.eval (Complex.ofReal ∘ x) p).im := by
  induction p using MvPolynomial.induction_on' with
  | monomial u a =>
    have him : imPoly (monomial u a) = monomial u a.im := by
      ext m
      classical
      simp [MvPolynomial.coeff_monomial]
      split_ifs <;> simp
    rw [him, MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
    have hprod : (u.prod fun n e ↦ (Complex.ofReal ∘ x) n ^ e) =
        ((u.prod fun n e ↦ x n ^ e : ℝ) : ℂ) := by
      change (∏ i ∈ u.support, ((x i : ℂ) ^ u i)) =
        ((∏ i ∈ u.support, x i ^ u i : ℝ) : ℂ)
      push_cast
      rfl
    rw [hprod, Complex.im_mul_ofReal]
  | add p q hp hq =>
    rw [map_add, MvPolynomial.eval_add, MvPolynomial.eval_add, Complex.add_im, hp, hq]

/-- Evaluating `conjPoly p` at a real point `x` conjugates the evaluation of `p` at
`Complex.ofReal ∘ x`. -/
theorem eval_conjPoly_of_real (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    MvPolynomial.eval (Complex.ofReal ∘ x) (conjPoly p) =
      starRingEnd ℂ (MvPolynomial.eval (Complex.ofReal ∘ x) p) := by
  rw [conjPoly, MvPolynomial.eval_map]
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

/-- A matrix `M` of complex multivariate polynomials is Hermitian if `M j i = conjPoly (M i j)`
for all indices `i, j`. -/
def IsHermitianPolyMatrix {n : Type*} (M : Matrix n n (MvPolynomial σ ℂ)) : Prop :=
  ∀ i j, M j i = conjPoly (M i j)

/-- Definitional unfolding of `IsHermitianPolyMatrix`. -/
theorem isHermitianPolyMatrix_def {n : Type*} (M : Matrix n n (MvPolynomial σ ℂ)) :
    IsHermitianPolyMatrix M = (∀ i j, M j i = conjPoly (M i j)) := rfl

/-- Characterization of `IsHermitianPolyMatrix`. -/
@[simp, grind =]
theorem isHermitianPolyMatrix_iff {n : Type*} (M : Matrix n n (MvPolynomial σ ℂ)) :
    IsHermitianPolyMatrix M ↔ ∀ i j, M j i = conjPoly (M i j) := Iff.rfl

/-- The Hermitian quadratic form `g^* M g = ∑ i, ∑ j, conjPoly (g i) * M i j * g j`. -/
noncomputable def hermQuadForm {n : Type*} [Fintype n]
    (M : Matrix n n (MvPolynomial σ ℂ)) (g : n → MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  ∑ i, ∑ j, conjPoly (g i) * M i j * g j

/-- Definitional unfolding of `hermQuadForm`. -/
theorem hermQuadForm_def {n : Type*} [Fintype n]
    (M : Matrix n n (MvPolynomial σ ℂ)) (g : n → MvPolynomial σ ℂ) :
    hermQuadForm M g = ∑ i, ∑ j, conjPoly (g i) * M i j * g j := rfl

/-- If `M` is a Hermitian polynomial matrix, then `hermQuadForm M g` is fixed by `conjPoly`. -/
theorem conjPoly_hermQuadForm {n : Type*} [Fintype n]
    {M : Matrix n n (MvPolynomial σ ℂ)} (hM : IsHermitianPolyMatrix M)
    (g : n → MvPolynomial σ ℂ) :
    conjPoly (hermQuadForm M g) = hermQuadForm M g := by
  rw [hermQuadForm_def, map_sum]
  simp_rw [map_sum, map_mul, conjPoly_conjPoly]
  have hterm : ∀ i j : n,
      g i * conjPoly (M i j) * conjPoly (g j) = conjPoly (g j) * M j i * g i := by
    intro i j
    rw [hM i j]
    ring
  simp_rw [hterm]
  exact Finset.sum_comm

/-- If `M` is a Hermitian polynomial matrix, then the imaginary part of `hermQuadForm M g` is
zero. -/
theorem imPoly_hermQuadForm_eq_zero {n : Type*} [Fintype n]
    {M : Matrix n n (MvPolynomial σ ℂ)} (hM : IsHermitianPolyMatrix M)
    (g : n → MvPolynomial σ ℂ) :
    imPoly (hermQuadForm M g) = 0 := by
  have hconj : imPoly (conjPoly (hermQuadForm M g)) = imPoly (hermQuadForm M g) :=
    congrArg imPoly (conjPoly_hermQuadForm hM g)
  rw [imPoly_conjPoly] at hconj
  ext m
  have hm : -(imPoly (hermQuadForm M g)).coeff m = (imPoly (hermQuadForm M g)).coeff m := by
    simpa using congrArg (fun p : MvPolynomial σ ℝ ↦ p.coeff m) hconj
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  linarith

/-- If `M` is a Hermitian polynomial matrix, then `hermQuadForm M g` equals the real embedding of
its real part `rePoly (hermQuadForm M g)`. -/
theorem ofRealPoly_rePoly_hermQuadForm {n : Type*} [Fintype n]
    {M : Matrix n n (MvPolynomial σ ℂ)} (hM : IsHermitianPolyMatrix M)
    (g : n → MvPolynomial σ ℂ) :
    ofRealPoly (rePoly (hermQuadForm M g)) = hermQuadForm M g := by
  have hdecomp := ofRealPoly_rePoly_add_I_mul_imPoly (hermQuadForm M g)
  rw [imPoly_hermQuadForm_eq_zero hM g, map_zero, mul_zero, add_zero] at hdecomp
  exact hdecomp

/-- If every entry of `M` has total degree at most `2` and every entry of `g` has total degree at
most `1`, then `hermQuadForm M g` has total degree at most `4`. -/
theorem totalDegree_hermQuadForm_le {n : Type*} [Fintype n]
    {M : Matrix n n (MvPolynomial σ ℂ)} (hM_deg : ∀ i j, (M i j).totalDegree ≤ 2)
    {g : n → MvPolynomial σ ℂ} (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (hermQuadForm M g).totalDegree ≤ 4 := by
  rw [hermQuadForm_def]
  refine MvPolynomial.totalDegree_finsetSum_le fun i _ ↦ ?_
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ ↦ ?_
  have h1 : (conjPoly (g i) * M i j * g j).totalDegree ≤
      (conjPoly (g i) * M i j).totalDegree + (g j).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h2 : (conjPoly (g i) * M i j).totalDegree ≤
      (conjPoly (g i)).totalDegree + (M i j).totalDegree :=
    MvPolynomial.totalDegree_mul _ _
  have h3 : (conjPoly (g i)).totalDegree ≤ (g i).totalDegree :=
    totalDegree_conjPoly_le (g i)
  have hi := hg i
  have hj := hg j
  have hij := hM_deg i j
  omega

/-- If every entry of `M` has total degree at most `2` and every entry of `g` has total degree at
most `1`, then `rePoly (hermQuadForm M g)` has total degree at most `4`. -/
theorem totalDegree_rePoly_hermQuadForm_le {n : Type*} [Fintype n]
    {M : Matrix n n (MvPolynomial σ ℂ)} (hM_deg : ∀ i j, (M i j).totalDegree ≤ 2)
    {g : n → MvPolynomial σ ℂ} (hg : ∀ i, (g i).totalDegree ≤ 1) :
    (rePoly (hermQuadForm M g)).totalDegree ≤ 4 :=
  (totalDegree_rePoly_le (hermQuadForm M g)).trans (totalDegree_hermQuadForm_le hM_deg hg)

end Complexification

section PseudoExpectationAndRefutations

variable {σ : Type*}

/-- A real linear functional on polynomials of total degree at most `4` is a *degree-four
pseudoexpectation* if it maps `1` to `1` and maps every square `f ^ 2` with `f.totalDegree ≤ 2`
to a nonnegative real number. -/
def IsDegreeFourPseudoExpectation
    (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ) : Prop :=
  peApply L 1 (by simp) = 1 ∧
    ∀ (f : MvPolynomial σ ℝ) (hf : f.totalDegree ≤ 2),
      0 ≤ peApply L (f ^ 2) (totalDegree_sq_le_four hf)

/-- Definitional unfolding of `IsDegreeFourPseudoExpectation`. -/
theorem isDegreeFourPseudoExpectation_def
    (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ) :
    IsDegreeFourPseudoExpectation L =
      (peApply L 1 (by simp) = 1 ∧
        ∀ (f : MvPolynomial σ ℝ) (hf : f.totalDegree ≤ 2),
          0 ≤ peApply L (f ^ 2) (totalDegree_sq_le_four hf)) := rfl

/-- Characterization of `IsDegreeFourPseudoExpectation`. -/
@[simp, grind =]
theorem isDegreeFourPseudoExpectation_iff
    (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ) :
    IsDegreeFourPseudoExpectation L ↔
      peApply L 1 (by simp) = 1 ∧
        ∀ (f : MvPolynomial σ ℝ) (hf : f.totalDegree ≤ 2),
          0 ≤ peApply L (f ^ 2) (totalDegree_sq_le_four hf) := Iff.rfl

/-- A degree-four linear functional `L` *satisfies equality constraints* `Q` to degree four if
`L (h * q) = 0` for every `q ∈ Q` and every multiplier `h` with `(h * q).totalDegree ≤ 4`. -/
def SatisfiesDegreeFourEq (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (Q : Set (MvPolynomial σ ℝ)) : Prop :=
  ∀ q ∈ Q, ∀ h : MvPolynomial σ ℝ, ∀ hhq : (h * q).totalDegree ≤ 4, peApply L (h * q) hhq = 0

/-- Definitional unfolding of `SatisfiesDegreeFourEq`. -/
theorem satisfiesDegreeFourEq_def (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (Q : Set (MvPolynomial σ ℝ)) :
    SatisfiesDegreeFourEq L Q =
      (∀ q ∈ Q, ∀ h : MvPolynomial σ ℝ, ∀ hhq : (h * q).totalDegree ≤ 4,
        peApply L (h * q) hhq = 0) := rfl

/-- Characterization of `SatisfiesDegreeFourEq`. -/
@[simp, grind =]
theorem satisfiesDegreeFourEq_iff (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (Q : Set (MvPolynomial σ ℝ)) :
    SatisfiesDegreeFourEq L Q ↔
      ∀ q ∈ Q, ∀ h : MvPolynomial σ ℝ, ∀ hhq : (h * q).totalDegree ≤ 4,
        peApply L (h * q) hhq = 0 := Iff.rfl

/-- A degree-four linear functional `L` satisfies the *degree-four localizing condition* for a
matrix polynomial `M` of degree at most `2` if `L (Re (g^* M g)) ≥ 0` for every affine-linear
complex vector polynomial `g`. -/
def SatisfiesDegreeFourLMI (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    {n : Type*} [Fintype n] (M : Matrix n n (MvPolynomial σ ℂ))
    (hM_deg : ∀ i j, (M i j).totalDegree ≤ 2) : Prop :=
  ∀ (g : n → MvPolynomial σ ℂ) (hg : ∀ i, (g i).totalDegree ≤ 1),
    0 ≤ peApply L (rePoly (hermQuadForm M g)) (totalDegree_rePoly_hermQuadForm_le hM_deg hg)

/-- Definitional unfolding of `SatisfiesDegreeFourLMI`. -/
theorem satisfiesDegreeFourLMI_def (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    {n : Type*} [Fintype n] (M : Matrix n n (MvPolynomial σ ℂ))
    (hM_deg : ∀ i j, (M i j).totalDegree ≤ 2) :
    SatisfiesDegreeFourLMI L M hM_deg =
      (∀ (g : n → MvPolynomial σ ℂ) (hg : ∀ i, (g i).totalDegree ≤ 1),
        0 ≤ peApply L (rePoly (hermQuadForm M g))
          (totalDegree_rePoly_hermQuadForm_le hM_deg hg)) := rfl

/-- Characterization of `SatisfiesDegreeFourLMI`. -/
@[simp, grind =]
theorem satisfiesDegreeFourLMI_iff (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    {n : Type*} [Fintype n] (M : Matrix n n (MvPolynomial σ ℂ))
    (hM_deg : ∀ i j, (M i j).totalDegree ≤ 2) :
    SatisfiesDegreeFourLMI L M hM_deg ↔
      ∀ (g : n → MvPolynomial σ ℂ) (hg : ∀ i, (g i).totalDegree ≤ 1),
        0 ≤ peApply L (rePoly (hermQuadForm M g))
          (totalDegree_rePoly_hermQuadForm_le hM_deg hg) := Iff.rfl

/-- Complexified extension of a degree-four real functional `L` to complex polynomials of total
degree at most `4`. -/
noncomputable def complexPE (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (p : MvPolynomial σ ℂ) (hp : p.totalDegree ≤ 4) : ℂ :=
  peApply L (rePoly p) ((totalDegree_rePoly_le p).trans hp) +
    Complex.I * peApply L (imPoly p) ((totalDegree_imPoly_le p).trans hp)

/-- Definitional unfolding of `complexPE`. -/
theorem complexPE_def (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    (p : MvPolynomial σ ℂ) (hp : p.totalDegree ≤ 4) :
    complexPE L p hp =
      peApply L (rePoly p) ((totalDegree_rePoly_le p).trans hp) +
        Complex.I * peApply L (imPoly p) ((totalDegree_imPoly_le p).trans hp) := rfl

/-- When `M` is a Hermitian polynomial matrix of degree at most `2`, the complexified functional
`complexPE L` on `hermQuadForm M g` equals the real value `peApply L (rePoly (hermQuadForm M g))`.
-/
theorem complexPE_hermQuadForm_eq_re (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    {n : Type*} [Fintype n] {M : Matrix n n (MvPolynomial σ ℂ)} (hM : IsHermitianPolyMatrix M)
    (hM_deg : ∀ i j, (M i j).totalDegree ≤ 2)
    (g : n → MvPolynomial σ ℂ) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    complexPE L (hermQuadForm M g) (totalDegree_hermQuadForm_le hM_deg hg) =
      peApply L (rePoly (hermQuadForm M g)) (totalDegree_rePoly_hermQuadForm_le hM_deg hg) := by
  rw [complexPE_def]
  have him : peApply L (imPoly (hermQuadForm M g))
      ((totalDegree_imPoly_le (hermQuadForm M g)).trans (totalDegree_hermQuadForm_le hM_deg hg)) =
      0 := by
    rw [peApply_congr L (imPoly_hermQuadForm_eq_zero hM g) _ (by simp), peApply_zero]
  rw [him, Complex.ofReal_zero, mul_zero, add_zero]

/-- Complex degree-four LMI localizing positivity restricts to real affine-linear vector
polynomials `g : n → MvPolynomial σ ℝ` embedded via `ofRealPoly ∘ g`. -/
theorem satisfiesDegreeFourLMI_real_of_complex
    (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    {n : Type*} [Fintype n] {M : Matrix n n (MvPolynomial σ ℂ)}
    (hM_deg : ∀ i j, (M i j).totalDegree ≤ 2)
    (hLMI : SatisfiesDegreeFourLMI L M hM_deg)
    (g : n → MvPolynomial σ ℝ) (hg : ∀ i, (g i).totalDegree ≤ 1) :
    0 ≤ peApply L (rePoly (hermQuadForm M (ofRealPoly ∘ g)))
      (totalDegree_rePoly_hermQuadForm_le hM_deg fun i ↦ by
        simpa [Function.comp_apply, totalDegree_ofRealPoly] using hg i) :=
  hLMI (ofRealPoly ∘ g) fun i ↦ by
    simpa [Function.comp_apply, totalDegree_ofRealPoly] using hg i

/-- A *degree-four SoS equality refutation* of `Q` expresses `-1` as a sum of squares of degree at
most `2` plus a sum of products `h s * q s` of degree at most `4` with `q s ∈ Q`. -/
def HasDegreeFourEqRefutation (Q : Set (MvPolynomial σ ℝ)) : Prop :=
  ∃ (k : ℕ) (f : Fin k → MvPolynomial σ ℝ) (l : ℕ) (q h : Fin l → MvPolynomial σ ℝ),
    (∀ r, (f r).totalDegree ≤ 2) ∧ (∀ s, q s ∈ Q) ∧ (∀ s, (h s * q s).totalDegree ≤ 4) ∧
      (-1 : MvPolynomial σ ℝ) = (∑ r, f r ^ 2) + ∑ s, h s * q s

/-- Definitional unfolding of `HasDegreeFourEqRefutation`. -/
theorem hasDegreeFourEqRefutation_def (Q : Set (MvPolynomial σ ℝ)) :
    HasDegreeFourEqRefutation Q =
      (∃ (k : ℕ) (f : Fin k → MvPolynomial σ ℝ) (l : ℕ) (q h : Fin l → MvPolynomial σ ℝ),
        (∀ r, (f r).totalDegree ≤ 2) ∧ (∀ s, q s ∈ Q) ∧ (∀ s, (h s * q s).totalDegree ≤ 4) ∧
          (-1 : MvPolynomial σ ℝ) = (∑ r, f r ^ 2) + ∑ s, h s * q s) := rfl

/-- Characterization of `HasDegreeFourEqRefutation`. -/
@[simp, grind =]
theorem hasDegreeFourEqRefutation_iff (Q : Set (MvPolynomial σ ℝ)) :
    HasDegreeFourEqRefutation Q ↔
      ∃ (k : ℕ) (f : Fin k → MvPolynomial σ ℝ) (l : ℕ) (q h : Fin l → MvPolynomial σ ℝ),
        (∀ r, (f r).totalDegree ≤ 2) ∧ (∀ s, q s ∈ Q) ∧ (∀ s, (h s * q s).totalDegree ≤ 4) ∧
          (-1 : MvPolynomial σ ℝ) = (∑ r, f r ^ 2) + ∑ s, h s * q s := Iff.rfl

/-- A *degree-four mixed equality and LMI SoS refutation* of `(Q, M)` expresses `-1` as a sum of
squares of degree at most `2`, equality multiplier terms of degree at most `4`, and real parts of
affine-linear Hermitian localizing forms `Re (g t^* M (idx t) g t)`. -/
def HasDegreeFourMixedRefutation (Q : Set (MvPolynomial σ ℝ))
    {ι : Type*} {n : ι → Type*} [∀ t, Fintype (n t)]
    (M : ∀ t, Matrix (n t) (n t) (MvPolynomial σ ℂ)) : Prop :=
  ∃ (k : ℕ) (f : Fin k → MvPolynomial σ ℝ) (l : ℕ) (q h : Fin l → MvPolynomial σ ℝ)
    (u : ℕ) (idx : Fin u → ι) (g : ∀ t : Fin u, n (idx t) → MvPolynomial σ ℂ),
    (∀ r, (f r).totalDegree ≤ 2) ∧ (∀ s, q s ∈ Q) ∧ (∀ s, (h s * q s).totalDegree ≤ 4) ∧
      (∀ t i, (g t i).totalDegree ≤ 1) ∧
      (-1 : MvPolynomial σ ℝ) =
        (∑ r, f r ^ 2) + (∑ s, h s * q s) + ∑ t, rePoly (hermQuadForm (M (idx t)) (g t))

/-- Definitional unfolding of `HasDegreeFourMixedRefutation`. -/
theorem hasDegreeFourMixedRefutation_def (Q : Set (MvPolynomial σ ℝ))
    {ι : Type*} {n : ι → Type*} [∀ t, Fintype (n t)]
    (M : ∀ t, Matrix (n t) (n t) (MvPolynomial σ ℂ)) :
    HasDegreeFourMixedRefutation Q M =
      (∃ (k : ℕ) (f : Fin k → MvPolynomial σ ℝ) (l : ℕ) (q h : Fin l → MvPolynomial σ ℝ)
        (u : ℕ) (idx : Fin u → ι) (g : ∀ t : Fin u, n (idx t) → MvPolynomial σ ℂ),
        (∀ r, (f r).totalDegree ≤ 2) ∧ (∀ s, q s ∈ Q) ∧ (∀ s, (h s * q s).totalDegree ≤ 4) ∧
          (∀ t i, (g t i).totalDegree ≤ 1) ∧
          (-1 : MvPolynomial σ ℝ) =
            (∑ r, f r ^ 2) + (∑ s, h s * q s) + ∑ t, rePoly (hermQuadForm (M (idx t)) (g t))) :=
  rfl

/-- Characterization of `HasDegreeFourMixedRefutation`. -/
@[simp, grind =]
theorem hasDegreeFourMixedRefutation_iff (Q : Set (MvPolynomial σ ℝ))
    {ι : Type*} {n : ι → Type*} [∀ t, Fintype (n t)]
    (M : ∀ t, Matrix (n t) (n t) (MvPolynomial σ ℂ)) :
    HasDegreeFourMixedRefutation Q M ↔
      ∃ (k : ℕ) (f : Fin k → MvPolynomial σ ℝ) (l : ℕ) (q h : Fin l → MvPolynomial σ ℝ)
        (u : ℕ) (idx : Fin u → ι) (g : ∀ t : Fin u, n (idx t) → MvPolynomial σ ℂ),
        (∀ r, (f r).totalDegree ≤ 2) ∧ (∀ s, q s ∈ Q) ∧ (∀ s, (h s * q s).totalDegree ≤ 4) ∧
          (∀ t i, (g t i).totalDegree ≤ 1) ∧
          (-1 : MvPolynomial σ ℝ) =
            (∑ r, f r ^ 2) + (∑ s, h s * q s) + ∑ t, rePoly (hermQuadForm (M (idx t)) (g t)) :=
  Iff.rfl

end PseudoExpectationAndRefutations

section SoundnessAndMultipliers

variable {σ : Type*}

/-- Soundness of degree-four pseudoexpectations against degree-four equality SoS refutations: if
`L` is a degree-four pseudoexpectation satisfying `Q`, then `Q` has no degree-four equality
refutation. -/
theorem not_hasDegreeFourEqRefutation_of_pseudoExpectation
    {L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ} {Q : Set (MvPolynomial σ ℝ)}
    (hL : IsDegreeFourPseudoExpectation L) (hQ : SatisfiesDegreeFourEq L Q) :
    ¬ HasDegreeFourEqRefutation Q := by
  rintro ⟨k, f, l, q, h, hf_deg, hq_mem, hhq_deg, hid⟩
  have hsq_deg : ∀ r : Fin k, (f r ^ 2).totalDegree ≤ 4 := fun r ↦
    totalDegree_sq_le_four (hf_deg r)
  have hsum_sq_deg : (∑ r : Fin k, f r ^ 2).totalDegree ≤ 4 :=
    MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ hsq_deg r
  have hsum_eq_deg : (∑ s : Fin l, h s * q s).totalDegree ≤ 4 :=
    MvPolynomial.totalDegree_finsetSum_le fun s _ ↦ hhq_deg s
  have hrhs_deg : ((∑ r : Fin k, f r ^ 2) + ∑ s : Fin l, h s * q s).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hsum_sq_deg hsum_eq_deg)
  have hlhs_deg : (-1 : MvPolynomial σ ℝ).totalDegree ≤ 4 := by simp
  have hpe_eq : peApply L (-1) hlhs_deg =
      peApply L ((∑ r : Fin k, f r ^ 2) + ∑ s : Fin l, h s * q s) hrhs_deg :=
    peApply_congr L hid hlhs_deg hrhs_deg
  rw [peApply_neg L 1 (by simp) hlhs_deg, hL.1] at hpe_eq
  rw [peApply_add L hsum_sq_deg hsum_eq_deg hrhs_deg] at hpe_eq
  rw [peApply_sum L Finset.univ (fun r ↦ f r ^ 2) hsq_deg hsum_sq_deg,
    peApply_sum L Finset.univ (fun s ↦ h s * q s) hhq_deg hsum_eq_deg] at hpe_eq
  have hsum_sq : 0 ≤ ∑ r : Fin k, peApply L (f r ^ 2) (hsq_deg r) :=
    Finset.sum_nonneg fun r _ ↦ hL.2 (f r) (hf_deg r)
  have hsum_eq : (∑ s : Fin l, peApply L (h s * q s) (hhq_deg s)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ hQ (q s) (hq_mem s) (h s) (hhq_deg s)
  linarith

/-- Soundness of degree-four pseudoexpectations against mixed equality and LMI SoS refutations: if
`L` is a degree-four pseudoexpectation satisfying the equalities `Q` and the localizing LMI
conditions for every `M t`, then `(Q, M)` has no degree-four mixed refutation. -/
theorem not_hasDegreeFourMixedRefutation_of_pseudoExpectation
    {L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ} {Q : Set (MvPolynomial σ ℝ)}
    {ι : Type*} {n : ι → Type*} [∀ t, Fintype (n t)]
    {M : ∀ t, Matrix (n t) (n t) (MvPolynomial σ ℂ)}
    (hM_deg : ∀ t i j, (M t i j).totalDegree ≤ 2)
    (hL : IsDegreeFourPseudoExpectation L) (hQ : SatisfiesDegreeFourEq L Q)
    (hM : ∀ t, SatisfiesDegreeFourLMI L (M t) (hM_deg t)) :
    ¬ HasDegreeFourMixedRefutation Q M := by
  rintro ⟨k, f, l, q, h, u, idx, g, hf_deg, hq_mem, hhq_deg, hg_deg, hid⟩
  have hsq_deg : ∀ r : Fin k, (f r ^ 2).totalDegree ≤ 4 := fun r ↦
    totalDegree_sq_le_four (hf_deg r)
  have hlmi_deg : ∀ t : Fin u, (rePoly (hermQuadForm (M (idx t)) (g t))).totalDegree ≤ 4 :=
    fun t ↦ totalDegree_rePoly_hermQuadForm_le (hM_deg (idx t)) (hg_deg t)
  have hsum_sq_deg : (∑ r : Fin k, f r ^ 2).totalDegree ≤ 4 :=
    MvPolynomial.totalDegree_finsetSum_le fun r _ ↦ hsq_deg r
  have hsum_eq_deg : (∑ s : Fin l, h s * q s).totalDegree ≤ 4 :=
    MvPolynomial.totalDegree_finsetSum_le fun s _ ↦ hhq_deg s
  have hsum_lmi_deg : (∑ t : Fin u, rePoly (hermQuadForm (M (idx t)) (g t))).totalDegree ≤ 4 :=
    MvPolynomial.totalDegree_finsetSum_le fun t _ ↦ hlmi_deg t
  have hsum_eq_add_deg : ((∑ r : Fin k, f r ^ 2) + ∑ s : Fin l, h s * q s).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hsum_sq_deg hsum_eq_deg)
  have hrhs_deg :
      ((∑ r : Fin k, f r ^ 2) + (∑ s : Fin l, h s * q s) +
        ∑ t : Fin u, rePoly (hermQuadForm (M (idx t)) (g t))).totalDegree ≤ 4 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le hsum_eq_add_deg hsum_lmi_deg)
  have hlhs_deg : (-1 : MvPolynomial σ ℝ).totalDegree ≤ 4 := by simp
  have hpe_eq : peApply L (-1) hlhs_deg =
      peApply L ((∑ r : Fin k, f r ^ 2) + (∑ s : Fin l, h s * q s) +
        ∑ t : Fin u, rePoly (hermQuadForm (M (idx t)) (g t))) hrhs_deg :=
    peApply_congr L hid hlhs_deg hrhs_deg
  rw [peApply_neg L 1 (by simp) hlhs_deg, hL.1] at hpe_eq
  rw [peApply_add L hsum_eq_add_deg hsum_lmi_deg hrhs_deg,
    peApply_add L hsum_sq_deg hsum_eq_deg hsum_eq_add_deg] at hpe_eq
  rw [peApply_sum L Finset.univ (fun r ↦ f r ^ 2) hsq_deg hsum_sq_deg,
    peApply_sum L Finset.univ (fun s ↦ h s * q s) hhq_deg hsum_eq_deg,
    peApply_sum L Finset.univ (fun t ↦ rePoly (hermQuadForm (M (idx t)) (g t)))
      hlmi_deg hsum_lmi_deg] at hpe_eq
  have hsum_sq : 0 ≤ ∑ r : Fin k, peApply L (f r ^ 2) (hsq_deg r) :=
    Finset.sum_nonneg fun r _ ↦ hL.2 (f r) (hf_deg r)
  have hsum_eq : (∑ s : Fin l, peApply L (h s * q s) (hhq_deg s)) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ hQ (q s) (hq_mem s) (h s) (hhq_deg s)
  have hsum_lmi : 0 ≤ ∑ t : Fin u,
      peApply L (rePoly (hermQuadForm (M (idx t)) (g t))) (hlmi_deg t) :=
    Finset.sum_nonneg fun t _ ↦ hM (idx t) (g t) (hg_deg t)
  linarith

/-- Quartic constraint multiplier rigidity: if `q` has total degree `4` and `peApply L q hq = 0`,
then every multiple `h * q` of total degree at most `4` has `h` constant and hence satisfies
`peApply L (h * q) hhq = 0`. -/
theorem satisfiesDegreeFourEq_of_totalDegree_four
    (L : MvPolynomial.restrictTotalDegree σ ℝ 4 →ₗ[ℝ] ℝ)
    {q : MvPolynomial σ ℝ} (hq_deg : q.totalDegree = 4)
    (hq : q.totalDegree ≤ 4) (hLq : peApply L q hq = 0)
    (h : MvPolynomial σ ℝ) (hhq : (h * q).totalDegree ≤ 4) :
    peApply L (h * q) hhq = 0 := by
  by_cases hh : h = 0
  · subst hh
    rw [peApply_congr L (zero_mul q) hhq (by simp), peApply_zero]
  · have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, MvPolynomial.totalDegree_zero] at hq_deg
      omega
    have hmul_deg : (h * q).totalDegree = h.totalDegree + q.totalDegree :=
      MvPolynomial.totalDegree_mul_of_isDomain hh hq_ne
    have hh_deg : h.totalDegree = 0 := by omega
    have hh_C : h = C (h.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hh_deg
    have hmul_smul : h * q = h.coeff 0 • q := by
      conv_lhs => rw [hh_C, MvPolynomial.C_mul']
    rw [peApply_congr L hmul_smul hhq ((MvPolynomial.totalDegree_smul_le _ q).trans hq),
      peApply_smul L (h.coeff 0) q hq, hLq, mul_zero]

end SoundnessAndMultipliers

end Papers.arxiv_2606_13903
