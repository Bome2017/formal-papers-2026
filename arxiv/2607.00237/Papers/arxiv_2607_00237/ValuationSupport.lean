module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Valencia-Negrete, Cristhian
   Garay-Lopez, Marco Favela-Rodriguez, Alonso Andapia-Viveros, "Tropical Geometry as a
   Restricted Architecture for Physics-Informed Neural Networks: Applications in Nonlinear
   Fluid-Structure Examples", arXiv:2607.00237, https://arxiv.org/abs/2607.00237v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Carla Valencia-Negrete, Cristhian Garay-Lopez,
Marco Favela-Rodriguez, and Alonso Andapia-Viveros, "Tropical Geometry as a Restricted
Architecture for Physics-Informed Neural Networks: Applications in Nonlinear Fluid-Structure
Examples", arXiv:2607.00237 (v1), https://arxiv.org/abs/2607.00237v1. Original paper copyright (c)
2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2607_00237/README.md.
-/

public import PaperLib.RingTheory.Derivation.TropicalSolution

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Theoretical Framework and Valuation–Support Equivalence

Formalizes Section 2 and Theorem 1 (`\label{thm:valuation_support}`,
Valuation–Support Equivalence) of Carla Valencia-Negrete, Cristhian Garay-Lopez, Marco
Favela-Rodriguez, and Alonso Andapia-Viveros, *Tropical Geometry as a Restricted Architecture for
Physics-Informed Neural Networks: Applications in Nonlinear Fluid-Structure Examples*
(`arXiv:2607.00237v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2607_00237.classicalAnsatzExponent`: classical lowest-degree exponent
  `e_k = ∑_{i=0}^r m_{i,k} (p - i)` obtained by evaluating a differential monomial `E_k` on the
  truncated power-series ansatz `Φ_0 = c_0 t^p`.
* `Papers.arxiv_2607_00237.order_diffEval_monomial_ansatz`: exact agreement between the
  `t`-adic order of `PowerSeries.diffEval (PowerSeries.monomial p c₀) (MvPolynomial.monomial d a)`
  and `classicalAnsatzExponent d r p` when `c₀ ≠ 0`, `a ≠ 0`, and `i ≤ r ≤ p`.
* `Papers.arxiv_2607_00237.IsClassicalDominantBalance`,
  `Papers.arxiv_2607_00237.isClassicalDominantBalance_iff_isTropDiffSol_singleton`: Part (i) of
  the Valuation–Support Equivalence, proving that classical dominant balance on `Φ_0 = c_0 t^p`
  (`c₀ ≠ 0`) is strictly equivalent to `{p} ∈ (MvPolynomial.tropPoly F).tropDiffSolSet`.
* `Papers.arxiv_2607_00237.valuationSupport_unique_dominant_notMem_tropDiffSolSet`,
  `Papers.arxiv_2607_00237.valuationSupport_piecewise_shift_pair`,
  `Papers.arxiv_2607_00237.valuationSupport_resonance_balance`: Part (ii) of the
  Valuation–Support Equivalence, proving failure of `{p}` under a unique dominant monomial, the
  piecewise valuation shift on `φ_1 = {p, a_1}` (`p < a_1`), and restoration of tropical
  solvability at resonance gap `r_res = a_1 - p`.
* `Papers.arxiv_2607_00237.complex_diffIdeal_suppSet_subset`,
  `Papers.arxiv_2607_00237.complex_jetSpan_suppSet_subset`: Kapranov's necessary tropicalization
  inclusions for differential ideals and recursive finite-order jet ideals `J_k(F)` in `ℂ{y}`.

## Source correspondence

* `elsarticle-template-harv.tex` (`arXiv:2607.00237v1`):
  * Section 2 (`\label{sec:theory}`, lines 155–183):
    `complex_diffIdeal_suppSet_subset`, `complex_jetSpan_suppSet_subset`.
  * Section 2.1, Theorem 1 (`\label{thm:valuation_support}`, lines 184–228):
    `classicalAnsatzExponent`, `order_diffEval_monomial_ansatz`,
    `classicalAnsatzExponent_eq_tropDiffMonomialEval`, `IsClassicalDominantBalance`,
    `isClassicalDominantBalance_iff_isTropDiffSol_singleton`,
    `valuationSupport_unique_dominant_notMem_tropDiffSolSet`,
    `valuationSupport_piecewise_shift_pair`, `valuationSupport_resonance_balance`.

## Formalization Notes

None for Section 2 (`arXiv:2607.00237v1`).
-/

@[expose] public section

namespace Papers.arxiv_2607_00237

section ComplexTropicalization

/-- Kapranov's necessary tropicalization inclusion for differential ideals `G` in
`ℂ{y} = MvPolynomial ℕ ℂ`: every formal power series solution support lies in the common
tropical differential solution set of `G`. -/
theorem complex_diffIdeal_suppSet_subset (G : Ideal (MvPolynomial ℕ ℂ)) :
    PowerSeries.suppSet '' PowerSeries.diffIdealSolSet (G : Set (MvPolynomial ℕ ℂ)) ⊆
      ⋂ F ∈ (G : Set (MvPolynomial ℕ ℂ)), (MvPolynomial.tropPoly F).tropDiffSolSet :=
  MvPolynomial.suppSet_image_diffIdealSolSet_subset (G : Set (MvPolynomial ℕ ℂ))

/-- Recursive generalized jet-ideal necessary inclusion for a single differential polynomial
`F ∈ ℂ{y}` over `J_k(F) = span {d^i(F) | 0 ≤ i ≤ k}`: every formal power series solution
support of `F` lies in the common tropical differential solution set of all jet ideals
`J_k(F)`. -/
theorem complex_jetSpan_suppSet_subset (F : MvPolynomial ℕ ℂ) :
    PowerSeries.suppSet '' PowerSeries.diffSolSet F ⊆
      ⋂ (k : ℕ) (H ∈ (MvPolynomial.jetSpan ℂ k F : Set (MvPolynomial ℕ ℂ))),
        (MvPolynomial.tropPoly H).tropDiffSolSet := by
  rw [← PowerSeries.diffIdealSolSet_singleton, ← PowerSeries.diffIdealSolSet_differentialSpan]
  intro A hA
  have hsub := MvPolynomial.suppSet_image_diffIdealSolSet_subset
    (Ideal.differentialSpan (MvPolynomial.natShiftDerivation ℂ) {F} :
      Set (MvPolynomial ℕ ℂ)) hA
  rw [Set.mem_iInter] at hsub ⊢
  intro k
  rw [Set.mem_iInter₂]
  intro H hH
  exact Set.mem_iInter.mp (hsub H) (MvPolynomial.jetSpan_le_differentialSpan ℂ k F hH)

end ComplexTropicalization

section ValuationSupportEquivalence

/-- Classical lowest-degree exponent `e_k = ∑_{i=0}^r m_{i,k} (p - i)` obtained by substituting
the truncated power-series ansatz `Φ_0 = c_0 t^p` (`p ≥ r`) into the differential monomial
`E_k = ∏_{i=0}^r y_i^{m_{i,k}}`. -/
def classicalAnsatzExponent (d : ℕ →₀ ℕ) (r p : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (r + 1), d i * (p - i)

/-- Unfolding identity for `classicalAnsatzExponent`. -/
theorem classicalAnsatzExponent_def (d : ℕ →₀ ℕ) (r p : ℕ) :
    classicalAnsatzExponent d r p = ∑ i ∈ Finset.range (r + 1), d i * (p - i) := rfl

/-- Evaluating a differential monomial `a y^d` (`a ≠ 0`, derivative order `≤ r`) at the truncated
ansatz `Φ_0 = c_0 t^p` (`c_0 ≠ 0`, `r ≤ p`) produces `t`-adic order `classicalAnsatzExponent d r p`.
-/
theorem order_diffEval_monomial_ansatz {d : ℕ →₀ ℕ} {r p : ℕ}
    (hd : ∀ i ∈ d.support, i ≤ r) (hrp : r ≤ p) {c₀ a : ℂ} (hc₀ : c₀ ≠ 0) (ha : a ≠ 0) :
    (PowerSeries.diffEval (PowerSeries.monomial p c₀) (MvPolynomial.monomial d a)).order =
      ((classicalAnsatzExponent d r p : ℕ) : ℕ∞) := by
  rw [MvPolynomial.order_diffEval_monomial (PowerSeries.monomial p c₀) d ha,
    PowerSeries.suppSet_monomial_of_ne_zero p hc₀,
    MvPolynomial.tropDiffMonomialEval_singleton_of_le hd hrp]
  rfl

/-- **Valuation–Support Equivalence, Part (i) (monomial exponent identity)**: the classical
truncated-ansatz exponent `classicalAnsatzExponent d r p` equals the tropical monomial evaluation
`MvPolynomial.tropDiffMonomialEval d {p}` on `φ_0 = 1_𝔹 t^p`, as well as on any support set
`A : Set ℕ` with least element `p ≥ r`. -/
theorem classicalAnsatzExponent_eq_tropDiffMonomialEval {d : ℕ →₀ ℕ} {r p : ℕ}
    (hd : ∀ i ∈ d.support, i ≤ r) (hrp : r ≤ p) :
    ((classicalAnsatzExponent d r p : ℕ) : ℕ∞) = MvPolynomial.tropDiffMonomialEval d {p} :=
  (MvPolynomial.tropDiffMonomialEval_singleton_of_le hd hrp).symm

/-- Agreement of `classicalAnsatzExponent d r p` with `MvPolynomial.tropDiffMonomialEval d A` for
any support set `A : Set ℕ` having minimum element `p ≥ r`. -/
theorem classicalAnsatzExponent_eq_tropDiffMonomialEval_of_least {d : ℕ →₀ ℕ} {r p : ℕ}
    (hd : ∀ i ∈ d.support, i ≤ r) (hrp : r ≤ p) {A : Set ℕ} (hp : p ∈ A)
    (hmin : ∀ a ∈ A, p ≤ a) :
    ((classicalAnsatzExponent d r p : ℕ) : ℕ∞) = MvPolynomial.tropDiffMonomialEval d A := by
  rw [classicalAnsatzExponent_def, MvPolynomial.tropDiffMonomialEval_eq_sum_range hd, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hdi : d i = 0
  · simp [hdi]
  · have hip : i ≤ p := (hd i (Finsupp.mem_support_iff.mpr hdi)).trans hrp
    rw [PowerSeries.tropDerivVal_of_least hp hmin hip, nsmul_eq_mul, Nat.cast_mul]

/-- The `t`-adic order of the `d`-th term `a_d E_d` of `F` evaluated at the truncated ansatz
`Φ_0 = c_0 t^p`. -/
noncomputable def classicalAnsatzTermOrder (F : MvPolynomial ℕ ℂ) (p : ℕ) (c₀ : ℂ)
    (d : ℕ →₀ ℕ) : ℕ∞ :=
  (PowerSeries.diffEval (PowerSeries.monomial p c₀) (MvPolynomial.monomial d (F.coeff d))).order

/-- Classical dominant balance on `Φ_0 = c_0 t^p`: either `F = 0` (infimum `⊤`), or the minimal
`t`-adic order among active monomials `d ∈ F.support` is attained by at least two distinct
monomials `d_1 ≠ d_2`, allowing their lowest-order terms to cancel. -/
def IsClassicalDominantBalance (F : MvPolynomial ℕ ℂ) (p : ℕ) (c₀ : ℂ) : Prop :=
  let m := F.support.inf (classicalAnsatzTermOrder F p c₀)
  m = ⊤ ∨ ∃ d₁ ∈ F.support, ∃ d₂ ∈ F.support, d₁ ≠ d₂ ∧
    classicalAnsatzTermOrder F p c₀ d₁ = m ∧ classicalAnsatzTermOrder F p c₀ d₂ = m

/-- Unfolding identity for `IsClassicalDominantBalance`. -/
theorem isClassicalDominantBalance_def (F : MvPolynomial ℕ ℂ) (p : ℕ) (c₀ : ℂ) :
    IsClassicalDominantBalance F p c₀ =
      (F.support.inf (classicalAnsatzTermOrder F p c₀) = ⊤ ∨
        ∃ d₁ ∈ F.support, ∃ d₂ ∈ F.support, d₁ ≠ d₂ ∧
          classicalAnsatzTermOrder F p c₀ d₁ = F.support.inf (classicalAnsatzTermOrder F p c₀) ∧
          classicalAnsatzTermOrder F p c₀ d₂ = F.support.inf (classicalAnsatzTermOrder F p c₀)) :=
  rfl

private lemma classicalAnsatzTermOrder_eq_tropDiffMonomialEval (F : MvPolynomial ℕ ℂ) (p : ℕ)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) {d : ℕ →₀ ℕ} (hd : d ∈ F.support) :
    classicalAnsatzTermOrder F p c₀ d = MvPolynomial.tropDiffMonomialEval d {p} := by
  rw [classicalAnsatzTermOrder,
    MvPolynomial.order_diffEval_monomial (PowerSeries.monomial p c₀) d
      (MvPolynomial.mem_support_iff.mp hd),
    PowerSeries.suppSet_monomial_of_ne_zero p hc₀]

/-- **Valuation–Support Equivalence, Part (i) (dominant-balance equivalence)**: for any differential
polynomial `F ∈ ℂ{y}`, leading order `p : ℕ`, and nonzero leading coefficient `c₀ : ℂ`, classical
dominant balance on `Φ_0 = c_0 t^p` is strictly equivalent to `{p} ∈ (tropPoly F).tropDiffSolSet`.
-/
theorem isClassicalDominantBalance_iff_isTropDiffSol_singleton (F : MvPolynomial ℕ ℂ) (p : ℕ)
    {c₀ : ℂ} (hc₀ : c₀ ≠ 0) :
    IsClassicalDominantBalance F p c₀ ↔ (MvPolynomial.tropPoly F).IsTropDiffSol {p} := by
  have hterm : ∀ d ∈ F.support,
      classicalAnsatzTermOrder F p c₀ d = MvPolynomial.tropDiffMonomialEval d {p} :=
    fun d hd ↦ classicalAnsatzTermOrder_eq_tropDiffMonomialEval F p hc₀ hd
  have hinf : F.support.inf (classicalAnsatzTermOrder F p c₀) =
      (MvPolynomial.tropPoly F).tropDiffEval {p} := by
    rw [MvPolynomial.tropDiffEval_tropPoly]; exact Finset.inf_congr rfl hterm
  rw [isClassicalDominantBalance_def, MvPolynomial.isTropDiffSol_iff,
    MvPolynomial.support_tropPoly, hinf]
  refine or_congr Iff.rfl (exists_congr fun d₁ ↦ and_congr_right fun hd₁ ↦
    exists_congr fun d₂ ↦ and_congr_right fun hd₂ ↦ and_congr_right fun _ ↦ ?_)
  rw [hterm d₁ hd₁, hterm d₂ hd₂]

/-- Finite-exponent double-attainment characterization of dominant balance for a nonzero
differential polynomial `F ∈ ℂ{y}` of derivative order `≤ r ≤ p`. -/
theorem isClassicalDominantBalance_iff_exists_ne_classicalAnsatzExponent
    {F : MvPolynomial ℕ ℂ} (hF : F ≠ 0) {r p : ℕ}
    (hr : ∀ d ∈ F.support, ∀ i ∈ d.support, i ≤ r) (hrp : r ≤ p) {c₀ : ℂ} (hc₀ : c₀ ≠ 0) :
    IsClassicalDominantBalance F p c₀ ↔
      ∃ d₁ ∈ F.support, ∃ d₂ ∈ F.support, d₁ ≠ d₂ ∧
        classicalAnsatzExponent d₁ r p =
          (F.support.image fun d ↦ classicalAnsatzExponent d r p).min'
            ((MvPolynomial.support_nonempty.mpr hF).image _) ∧
        classicalAnsatzExponent d₂ r p =
          (F.support.image fun d ↦ classicalAnsatzExponent d r p).min'
            ((MvPolynomial.support_nonempty.mpr hF).image _) := by
  rw [isClassicalDominantBalance_iff_isTropDiffSol_singleton F p hc₀]
  have hne_top : (MvPolynomial.tropPoly F).tropDiffEval {p} ≠ ⊤ :=
    MvPolynomial.tropDiffEval_ne_top_of_ge_order (MvPolynomial.tropPoly_eq_zero_iff.not.mpr hF)
      (by simpa only [MvPolynomial.support_tropPoly] using hr) ⟨p, Set.mem_singleton p, hrp⟩
  rw [MvPolynomial.isTropDiffSol_iff_exists_ne_of_ne_top hne_top, MvPolynomial.support_tropPoly]
  have hexp : ∀ d ∈ F.support,
      MvPolynomial.tropDiffMonomialEval d {p} = ((classicalAnsatzExponent d r p : ℕ) : ℕ∞) :=
    fun d hd ↦ (classicalAnsatzExponent_eq_tropDiffMonomialEval (hr d hd) hrp).symm
  set m₀ : ℕ := (F.support.image fun d ↦ classicalAnsatzExponent d r p).min'
    ((MvPolynomial.support_nonempty.mpr hF).image _)
  have hinf : (MvPolynomial.tropPoly F).tropDiffEval {p} = (m₀ : ℕ∞) := by
    rw [MvPolynomial.tropDiffEval_tropPoly, Finset.inf_congr rfl hexp]
    refine le_antisymm ?_ (Finset.le_inf fun d hd ↦ Nat.cast_le.mpr
      (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hd)))
    have hmem : m₀ ∈ F.support.image (fun d ↦ classicalAnsatzExponent d r p) :=
      Finset.min'_mem _ ((MvPolynomial.support_nonempty.mpr hF).image _)
    obtain ⟨d, hd, hdm⟩ := Finset.mem_image.mp hmem
    exact (Finset.inf_le hd).trans_eq (congrArg Nat.cast hdm)
  refine exists_congr fun d₁ ↦ and_congr_right fun hd₁ ↦
    exists_congr fun d₂ ↦ and_congr_right fun hd₂ ↦ and_congr_right fun _ ↦ ?_
  rw [hexp d₁ hd₁, hexp d₂ hd₂, hinf, Nat.cast_inj, Nat.cast_inj]

/-- **Valuation–Support Equivalence, Part (ii) (unique dominant monomial obstruction)**: if a
monomial `d_dom ∈ F.support` has finite evaluation on `φ_0 = {p}` strictly smaller than every other
monomial `d ∈ F.support` (`d ≠ d_dom`), then `{p} ∉ (MvPolynomial.tropPoly F).tropDiffSolSet`. -/
theorem valuationSupport_unique_dominant_notMem_tropDiffSolSet (F : MvPolynomial ℕ ℂ) (p : ℕ)
    {d_dom : ℕ →₀ ℕ} (hdom : d_dom ∈ F.support)
    (hfinite : MvPolynomial.tropDiffMonomialEval d_dom {p} ≠ ⊤)
    (hstrict : ∀ d ∈ F.support, d ≠ d_dom →
      MvPolynomial.tropDiffMonomialEval d_dom {p} < MvPolynomial.tropDiffMonomialEval d {p}) :
    ({p} : Set ℕ) ∉ (MvPolynomial.tropPoly F).tropDiffSolSet := by
  rw [MvPolynomial.mem_tropDiffSolSet_iff, MvPolynomial.isTropDiffSol_iff,
    MvPolynomial.support_tropPoly]
  have heval_le : (MvPolynomial.tropPoly F).tropDiffEval {p} ≤
      MvPolynomial.tropDiffMonomialEval d_dom {p} :=
    MvPolynomial.tropDiffEval_le_of_mem_support
      (MvPolynomial.support_tropPoly F ▸ hdom) {p}
  rintro (htop | ⟨d₁, hd₁, d₂, hd₂, hne, hm₁, hm₂⟩)
  · exact hfinite (top_unique (htop ▸ heval_le))
  · by_cases h1 : d₁ = d_dom
    · subst h1
      exact (hstrict d₂ hd₂ hne.symm).not_ge (hm₂ ▸ heval_le)
    · exact (hstrict d₁ hd₁ h1).not_ge (hm₁ ▸ heval_le)

/-- **Valuation–Support Equivalence, Part (ii) (piecewise valuation shift on `φ_1 = {p, a_1}`)**:
for `p < a_1`, `PowerSeries.tropDerivVal i {p, a_1}` equals `p - i` when `i ≤ p`, shifts to
`a_1 - i` when `p < i ≤ a_1`, and equals `⊤` when `a_1 < i`. -/
theorem valuationSupport_piecewise_shift_pair {p a₁ : ℕ} (hpa₁ : p < a₁) (i : ℕ) :
    (i ≤ p → PowerSeries.tropDerivVal i {p, a₁} = ((p - i : ℕ) : ℕ∞)) ∧
      (p < i → i ≤ a₁ → PowerSeries.tropDerivVal i {p, a₁} = ((a₁ - i : ℕ) : ℕ∞)) ∧
      (a₁ < i → PowerSeries.tropDerivVal i {p, a₁} = ⊤) :=
  ⟨PowerSeries.tropDerivVal_pair_of_le hpa₁,
    PowerSeries.tropDerivVal_pair_of_gt_of_le,
    PowerSeries.tropDerivVal_pair_of_gt hpa₁⟩

/-- **Valuation–Support Equivalence, Part (ii) (resonance restoration on `φ_1 = {p, a_1}`)**: if
`p < a_1` is chosen so that a sub-dominant monomial `d_sub ∈ F.support` (`d_sub ≠ d_dom`) matches
the minimal evaluation of `d_dom ∈ F.support` on `{p, a_1}`, then `{p, a_1}` is a tropical
differential solution of `MvPolynomial.tropPoly F` with positive resonance gap `r_res = a_1 - p`.
-/
theorem valuationSupport_resonance_balance (F : MvPolynomial ℕ ℂ) {p a₁ : ℕ} (hpa₁ : p < a₁)
    {d_dom d_sub : ℕ →₀ ℕ} (hdom : d_dom ∈ F.support) (hsub : d_sub ∈ F.support)
    (hne : d_sub ≠ d_dom)
    (hmin : MvPolynomial.tropDiffMonomialEval d_dom {p, a₁} =
      (MvPolynomial.tropPoly F).tropDiffEval {p, a₁})
    (hbal : MvPolynomial.tropDiffMonomialEval d_sub {p, a₁} =
      MvPolynomial.tropDiffMonomialEval d_dom {p, a₁}) :
    ({p, a₁} : Set ℕ) ∈ (MvPolynomial.tropPoly F).tropDiffSolSet ∧ 0 < a₁ - p := by
  rw [MvPolynomial.mem_tropDiffSolSet_iff, MvPolynomial.isTropDiffSol_iff,
    MvPolynomial.support_tropPoly]
  exact ⟨Or.inr ⟨d_dom, hdom, d_sub, hsub, hne.symm, hmin, hbal.trans hmin⟩, Nat.sub_pos_of_lt hpa₁⟩

end ValuationSupportEquivalence

end Papers.arxiv_2607_00237

end
