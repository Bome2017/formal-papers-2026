module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shota Maehara, "On an exponent-preserving
   duality for Coxeter multiarrangements of type $B_2$", arXiv:2610.36547,
   https://arxiv.org/abs/2610.36547. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36547.GradedDerivations
public import PaperLib.Geometry.HyperplaneArrangement.DimensionTwo
public import PaperLib.Geometry.HyperplaneArrangement.DimensionTwoExponents
public import PaperLib.Geometry.HyperplaneArrangement.BalancedExponentBound

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Nilpotent

/-!
# Two-Dimensional Exponent Reductions and the Prime-Characteristic Border Case

Formalizes the Section 2 exponent preliminaries and the Section 3.1 positive-characteristic
border-case exponent formula (`arXiv:2610.36547v1`):
- 1-to-1 recalls of the Section 2 textbook prerequisites from `PaperLib`: Saito's criterion
  (`saitoCriterion`, `saitoCriterion_basis`, `saitoCriterion_sum_degrees`), balanced
  multiarrangements (`IsBalanced`, `isBalanced_iff`), the Wakefield–Yuzvinsky unbalanced exponent
  theorem (`unbalanced_multiExponents`), Abe's characteristic-zero balanced difference bound
  (`balanced_exponent_diff_le`), and Ziegler's two-dimensional freeness theorem (`isFree_dimTwo`);
- the minimal-exponent bound `ℓ * d₁ ≤ |m|` for free `ℓ`-multiarrangements;
- the half-minus-one formula `dim_K D(A, m)_{s - 1} = s - d₁` and resulting exponent
  characterization `exp(A, m) = {s - dim_K D(A, m)_{s - 1}, s + dim_K D(A, m)_{s - 1}}`
  for even-size `2`-multiarrangements;
- the border-case theorem `exp(A, m) = {p, |m| - p}` for `2`-multiarrangements defined over
  `𝔽_p` with `max_{H ∈ A} m(H) ≤ p ≤ |m| / 2`, proved via the Frobenius derivation `θ_F`.

## Main declarations

* `Papers.arxiv_2610_36547.saitoCriterion`,
  `Papers.arxiv_2610_36547.saitoCriterion_basis`,
  `Papers.arxiv_2610_36547.saitoCriterion_sum_degrees`,
  `Papers.arxiv_2610_36547.IsBalanced`,
  `Papers.arxiv_2610_36547.isBalanced_iff`,
  `Papers.arxiv_2610_36547.unbalanced_multiExponents`,
  `Papers.arxiv_2610_36547.balanced_exponent_diff_le`,
  `Papers.arxiv_2610_36547.isFree_dimTwo`:
  1-to-1 Section 2 recalls of Saito's criterion, balancedness, Wakefield–Yuzvinsky, Abe's bound,
  and Ziegler's `2`-dimensional freeness theorem.
* `Papers.arxiv_2610_36547.mul_minExponent_le_sum`,
  `Papers.arxiv_2610_36547.minExponent_le_sum_div`,
  `Papers.arxiv_2610_36547.two_mul_minExponent_le_sum_of_eq_pair`:
  minimal-exponent upper bounds.
* `Papers.arxiv_2610_36547.logDerZDim_half_sub_one_eq`,
  `Papers.arxiv_2610_36547.homogLogDerDim_half_sub_one_eq`,
  `Papers.arxiv_2610_36547.multiExponents_eq_pair_of_logDerZDim`,
  `Papers.arxiv_2610_36547.multiExponents_eq_pair_of_homogLogDerDim`,
  `Papers.arxiv_2610_36547.multiExponents_eq_of_logDerZDim_half_sub_one_eq`,
  `Papers.arxiv_2610_36547.multiExponents_eq_of_homogLogDerDim_half_sub_one_eq`:
  half-minus-one dimension and exponent reduction for even-size `2`-multiarrangements.
* `Papers.arxiv_2610_36547.IsDefinedOverPrimeField`,
  `Papers.arxiv_2610_36547.frobeniusDeriv`,
  `Papers.arxiv_2610_36547.multiExponents_border`,
  `Papers.arxiv_2610_36547.multiExponents_border_central`,
  `Papers.arxiv_2610_36547.exists_isDefinedOverPrimeField_border`:
  prime-subfield arrangements, the Frobenius derivation, the border-case theorem, and a
  characteristic-`3` balanced witness.

## Source correspondence

- `200_section2.tex`: `remark:exponents-leq-notation`,
  `theorem:Saito's criterion` (`saitoCriterion`, `saitoCriterion_basis`,
  `saitoCriterion_sum_degrees`),
  `definition:balanced` (`IsBalanced`, `isBalanced_iff`),
  `theorem:unbalanced` (`unbalanced_multiExponents`),
  `theorem:upper bound of delta` (`balanced_exponent_diff_le`),
  Ziegler's `2`-dimensional freeness theorem (`isFree_dimTwo`),
  `lemma: exponents is settled by half minus one`.
- `300_section3.tex`: `proposition:border`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36547

open scoped LinearAlgebra.Projectivization Finset
open HyperplaneArrangement
open Module (Dual finrank)
open MvPolynomial (C X pderiv homogeneousComponent homogeneousSubmodule)

/-! ### 1. Section 2 textbook recalls -/

section SectionTwoRecalls

/-- **Saito's criterion** for central multiarrangements (`arXiv:2610.36547`,
Theorem `theorem:Saito's criterion`). -/
theorem saitoCriterion {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} {m : ℙ K (Dual K (σ → K)) → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)} {d : σ → ℕ}
    (hθ : ∀ j, θ j ∈ logDerMultiSubmodule A m) (hhom : ∀ j, IsHomogeneousDeriv (θ j) (d j)) :
    Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerMultiSubmodule A m ↔
      (saitoMatrix θ).det ≠ 0 ∧ ∑ j : σ, d j = ∑ H ∈ A, m H :=
  multi_saito_criterion hθ hhom

/-- **Saito's criterion (basis-determinant form)**: for homogeneous derivations
`θ j ∈ D(A, m)`, `θ` forms an `S`-basis of `D(A, m)` if and only if
`det (saitoMatrix θ) = C c * multiDefiningPoly A m` for some nonzero `c : K`
(`arXiv:2610.36547v1`, Theorem `theorem:Saito's criterion`). -/
theorem saitoCriterion_basis {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} {m : ℙ K (Dual K (σ → K)) → ℕ}
    {θ : σ → Derivation K (MvPolynomial σ K) (MvPolynomial σ K)}
    (hθ : ∀ j, θ j ∈ logDerMultiSubmodule A m) :
    (LinearIndependent (MvPolynomial σ K) θ ∧
      Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerMultiSubmodule A m) ↔
      ∃ c : K, c ≠ 0 ∧ (saitoMatrix θ).det = C c * multiDefiningPoly A m := by
  have hdet_iff : Associated (saitoMatrix θ).det (multiDefiningPoly A m) ↔
      ∃ c : K, c ≠ 0 ∧ (saitoMatrix θ).det = C c * multiDefiningPoly A m := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨c, hc_unit, hc_eq⟩ :=
        MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp (u⁻¹).isUnit
      refine ⟨c, hc_unit.ne_zero, ?_⟩
      rw [← hc_eq, mul_comm, ← hu, mul_assoc, Units.mul_inv, mul_one]
    · rintro ⟨c, hc0, hdet⟩
      have hc_unit : IsUnit (C c⁻¹ : MvPolynomial σ K) :=
        (IsUnit.mk0 c⁻¹ (inv_ne_zero hc0)).map (C : K →+* MvPolynomial σ K)
      obtain ⟨u, hu⟩ := hc_unit
      refine ⟨u, ?_⟩
      rw [hdet, hu, mul_right_comm, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  constructor
  · rintro ⟨_, hspan⟩
    exact hdet_iff.mp ((multi_saito_criterion_span.mp hspan).2)
  · intro hdet
    have hassoc : Associated (saitoMatrix θ).det (multiDefiningPoly A m) := hdet_iff.mpr hdet
    have hspan : Submodule.span (MvPolynomial σ K) (Set.range θ) = logDerMultiSubmodule A m :=
      multi_saito_criterion_span.mpr ⟨hθ, hassoc⟩
    have heq : ⇑(logDerMultiSubmodule A m).subtype ∘ ⇑(multiSaitoBasis hθ hassoc) = θ :=
      funext (multiSaitoBasis_apply hθ hassoc)
    have hli : LinearIndependent (MvPolynomial σ K) θ :=
      heq ▸ ((multiSaitoBasis hθ hassoc).linearIndependent).map'
        (logDerMultiSubmodule A m).subtype (Submodule.ker_subtype _)
    exact ⟨hli, hspan⟩

/-- Sum of degrees of a homogeneous basis for a free central multiarrangement (`arXiv:2610.36547`,
second sentence of Theorem `theorem:Saito's criterion`). -/
theorem saitoCriterion_sum_degrees {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} {m : ℙ K (Dual K V) → ℕ}
    (hfree : IsFreeMultiCentral A m) :
    (multiExponents A m).sum = ∑ H ∈ A, m H :=
  hfree.sum_multiExponents

/-- A central `2`-multiarrangement `(A, m)` is balanced when `m H < |m| / 2` for every `H ∈ A`
(`arXiv:2610.36547`, Definition `definition:balanced`). -/
public abbrev IsBalanced := @HyperplaneArrangement.IsBalancedMulti

/-- Characterization of `IsBalanced A m` (`arXiv:2610.36547`, Definition `definition:balanced`). -/
theorem isBalanced_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {A : Finset (ℙ K (Dual K V))} {m : ℙ K (Dual K V) → ℕ} :
    IsBalanced A m ↔ ∀ H ∈ A, 2 * m H < ∑ J ∈ A, m J :=
  isBalancedMulti_iff

/-- **Wakefield–Yuzvinsky unbalanced `2`-multiarrangement theorem**: over an arbitrary field `K`,
if `(A, m)` is a central `2`-multiarrangement and `H₀ ∈ A` satisfies `|m| ≤ 2 * m H₀`, then
`exp(A, m) = {m H₀, |m| - m H₀}` (`arXiv:2610.36547`, Theorem `theorem:unbalanced`). -/
theorem unbalanced_multiExponents {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] (hdim : finrank K V = 2)
    {A : Finset (ℙ K (Dual K V))} (m : ℙ K (Dual K V) → ℕ) {H₀ : ℙ K (Dual K V)}
    (hH₀ : H₀ ∈ A) (hhalf : ∑ J ∈ A, m J ≤ 2 * m H₀) :
    multiExponents A m = {m H₀, (∑ J ∈ A, m J) - m H₀} :=
  multiExponents_of_half_le hdim m hH₀ hhalf

/-- **Abe's balanced `2`-multiarrangement theorem**: in characteristic zero, if `(A, m)` is a
nonempty balanced central `2`-multiarrangement with `exp(A, m) = {d₁, d₂}`, then
`|d₁ - d₂| ≤ |A| - 2` (`arXiv:2610.36547`, Theorem `theorem:upper bound of delta`). -/
theorem balanced_exponent_diff_le {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [CharZero K] [Module.Finite K V]
    (hdim : finrank K V = 2) {A : Finset (ℙ K (Dual K V))} (hne : A.Nonempty)
    {m : ℙ K (Dual K V) → ℕ} (hbal : IsBalanced A m) {d₁ d₂ : ℕ}
    (hmult : multiExponents A m = {d₁, d₂}) :
    |(d₁ : ℤ) - d₂| ≤ (A.card : ℤ) - 2 :=
  abs_sub_le_card_sub_two_of_isBalancedMulti hdim hne hbal hmult

/-- **Ziegler's `2`-dimensional freeness theorem**: over an arbitrary field `K`, every central
`2`-multiarrangement `(A, m)` is free (`arXiv:2610.36547`, Section 2). -/
theorem isFree_dimTwo {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (hdim : finrank K V = 2) (A : Finset (ℙ K (Dual K V))) (m : ℙ K (Dual K V) → ℕ) :
    IsFreeMultiCentral A m :=
  isFreeMultiCentral_of_finrank_eq_two hdim A m

end SectionTwoRecalls

/-! ### 2. Minimal-exponent upper bound -/

section MinimalExponent

private lemma multiset_card_mul_le_sum {M : Multiset ℕ} {d₁ : ℕ} (hmin : ∀ d ∈ M, d₁ ≤ d) :
    M.card * d₁ ≤ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons, Multiset.sum_cons, add_mul, one_mul]
    have ha : d₁ ≤ a := hmin a (Multiset.mem_cons_self a s)
    have hs : s.card * d₁ ≤ s.sum := ih fun d hd ↦ hmin d (Multiset.mem_cons_of_mem hd)
    omega

/-- For any free central multiarrangement `(A, m)` in a finite-dimensional space `V`, any lower
bound `d₁` on `multiExponents A m` satisfies `finrank K V * d₁ ≤ ∑ H ∈ A, m H`. -/
theorem mul_minExponent_le_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} {m : ℙ K (Dual K V) → ℕ}
    (hfree : IsFreeMultiCentral A m) {d₁ : ℕ}
    (hmin : ∀ d ∈ multiExponents A m, d₁ ≤ d) :
    finrank K V * d₁ ≤ ∑ H ∈ A, m H := by
  rw [← hfree.card_multiExponents, ← hfree.sum_multiExponents]
  exact multiset_card_mul_le_sum hmin

/-- Rational form of the minimal-exponent bound: if `d₁` is a minimal element of
`multiExponents A m` for a free central multiarrangement `(A, m)` in `V`, then
`(d₁ : ℚ) ≤ (∑ H ∈ A, m H : ℚ) / finrank K V`. -/
theorem minExponent_le_sum_div {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} {m : ℙ K (Dual K V) → ℕ}
    (hfree : IsFreeMultiCentral A m) {d₁ : ℕ} (hd₁ : d₁ ∈ multiExponents A m)
    (hmin : ∀ d ∈ multiExponents A m, d₁ ≤ d) :
    (d₁ : ℚ) ≤ (∑ H ∈ A, m H : ℚ) / finrank K V := by
  have hcard_pos : 0 < (multiExponents A m).card :=
    Multiset.card_pos.mpr fun h0 ↦ by simp [h0] at hd₁
  have hdim_pos : (0 : ℚ) < (finrank K V : ℚ) := by
    exact_mod_cast (hfree.card_multiExponents ▸ hcard_pos)
  rw [le_div_iff₀ hdim_pos, mul_comm]
  exact_mod_cast mul_minExponent_le_sum hfree hmin

/-- Two-dimensional specialization of the minimal-exponent bound: if `finrank K V = 2` and
`multiExponents A m = {d₁, d₂}` with `d₁ ≤ d₂`, then `2 * d₁ ≤ ∑ H ∈ A, m H`. -/
theorem two_mul_minExponent_le_sum_of_eq_pair {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [Module.Finite K V] (hdim : finrank K V = 2)
    {A : Finset (ℙ K (Dual K V))} {m : ℙ K (Dual K V) → ℕ}
    {d₁ d₂ : ℕ} (h12 : d₁ ≤ d₂) (hmult : multiExponents A m = {d₁, d₂}) :
    2 * d₁ ≤ ∑ H ∈ A, m H := by
  have hfree : IsFreeMultiCentral A m := isFreeMultiCentral_of_finrank_eq_two hdim A m
  have hsum := hfree.sum_multiExponents
  rw [hmult] at hsum
  simp only [Multiset.insert_eq_cons, Multiset.sum_cons, Multiset.sum_singleton] at hsum
  omega

end MinimalExponent

/-! ### 2. Half-minus-one reduction in dimension two -/

section HalfMinusOne

private lemma exists_ordered_saitoBasis {K : Type*} [Field K]
    {A : Finset (ℙ K (Dual K (Fin 2 → K)))} {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    {d₁ d₂ : ℕ} (hmult : multiExponents A m = {d₁, d₂}) :
    ∃ θ₀ θ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K),
      θ₀ ∈ logDerMultiSubmodule A m ∧ IsHomogeneousDeriv θ₀ d₁ ∧
      θ₁ ∈ logDerMultiSubmodule A m ∧ IsHomogeneousDeriv θ₁ d₂ ∧
      LinearIndependent (MvPolynomial (Fin 2) K) ![θ₀, θ₁] ∧
      ∀ η ∈ logDerMultiSubmodule A m,
        ∃ f₀ f₁ : MvPolynomial (Fin 2) K, f₀ • θ₀ + f₁ • θ₁ = η := by
  obtain ⟨θ, d, hθd, hdet⟩ := (isFreeMultiCoord_def A m).mp (isFreeMultiCoord_fin_two A m)
  have hmult_d : Finset.univ.val.map d = {d₁, d₂} := by
    rw [← coordMultiExponents_eq_of_saito hθd hdet,
      ← show multiExponents A m = coordMultiExponents A m by
        simpa using multiExponents_eq_coordMultiExponents
          (LinearEquiv.refl K (Fin 2 → K)) A m,
      hmult]
  have hpair_eq : ({d 0, d 1} : Multiset ℕ) = {d₁, d₂} := by
    rw [show (Finset.univ : Finset (Fin 2)).val = {(0 : Fin 2), 1} by decide] at hmult_d
    simpa [Multiset.insert_eq_cons] using hmult_d
  have h0_mem : d 0 ∈ ({d₁, d₂} : Multiset ℕ) := by
    rw [← hpair_eq]
    simp
  have hcases : (d 0 = d₁ ∧ d 1 = d₂) ∨ (d 0 = d₂ ∧ d 1 = d₁) := by
    rcases (by simpa using h0_mem : d 0 = d₁ ∨ d 0 = d₂) with hd0 | hd0
    · refine Or.inl ⟨hd0, ?_⟩
      rw [hd0, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.cons_inj_right] at hpair_eq
      simpa using hpair_eq
    · refine Or.inr ⟨hd0, ?_⟩
      rw [Multiset.pair_comm d₁ d₂, hd0, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
        Multiset.cons_inj_right] at hpair_eq
      simpa using hpair_eq
  have hbuild : ∀ (θ₀ θ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K))
      (e₀ e₁ : ℕ),
      θ₀ ∈ logDerMultiSubmodule A m → IsHomogeneousDeriv θ₀ e₀ →
      θ₁ ∈ logDerMultiSubmodule A m → IsHomogeneousDeriv θ₁ e₁ →
      Associated (saitoMatrix ![θ₀, θ₁]).det (multiDefiningPoly A m) →
      ∃ θ₀ θ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K),
        θ₀ ∈ logDerMultiSubmodule A m ∧ IsHomogeneousDeriv θ₀ e₀ ∧
        θ₁ ∈ logDerMultiSubmodule A m ∧ IsHomogeneousDeriv θ₁ e₁ ∧
        LinearIndependent (MvPolynomial (Fin 2) K) ![θ₀, θ₁] ∧
        ∀ η ∈ logDerMultiSubmodule A m,
          ∃ f₀ f₁ : MvPolynomial (Fin 2) K, f₀ • θ₀ + f₁ • θ₁ = η := by
    intro θ₀ θ₁ e₀ e₁ hθ₀ hm₀ hθ₁ hm₁ hdet'
    have hdet_ne : (saitoMatrix ![θ₀, θ₁]).det ≠ 0 := fun h0 ↦
      multiDefiningPoly_ne_zero A m
        (by obtain ⟨u, hu⟩ := hdet'; rw [h0, zero_mul] at hu; exact hu.symm)
    have hli : LinearIndependent (MvPolynomial (Fin 2) K) ![θ₀, θ₁] :=
      linearIndependent_of_det_saitoMatrix_ne_zero hdet_ne
    have hspan : Submodule.span (MvPolynomial (Fin 2) K) (Set.range ![θ₀, θ₁]) =
        logDerMultiSubmodule A m :=
      span_eq_logDerMultiSubmodule_of_associated_det
        (fun j ↦ by fin_cases j <;> assumption) hdet'
    refine ⟨θ₀, θ₁, hθ₀, hm₀, hθ₁, hm₁, hli, fun η hη ↦ ?_⟩
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun (MvPolynomial (Fin 2) K)).mp
      (hspan.symm ▸ hη)
    refine ⟨f 0, f 1, ?_⟩
    simpa [Fin.sum_univ_two] using hf
  rcases hcases with ⟨hd0, hd1⟩ | ⟨hd0, hd1⟩
  · have hvec : ![θ 0, θ 1] = θ := funext fun j ↦ by fin_cases j <;> rfl
    exact hbuild (θ 0) (θ 1) d₁ d₂ (hθd 0).1 (hd0 ▸ (hθd 0).2) (hθd 1).1 (hd1 ▸ (hθd 1).2)
      (hvec.symm ▸ hdet)
  · have hdet_swap : Associated (saitoMatrix ![θ 1, θ 0]).det (multiDefiningPoly A m) := by
      have heq : (saitoMatrix ![θ 1, θ 0]).det = -(saitoMatrix θ).det := by
        rw [det_saitoMatrix_fin_two, Matrix.det_fin_two]
        simp only [saitoMatrix_apply]
        ring
      rw [heq]
      exact Associated.trans ⟨-1, by simp⟩ hdet
    exact hbuild (θ 1) (θ 0) d₁ d₂ (hθd 1).1 (hd1 ▸ (hθd 1).2) (hθd 0).1 (hd0 ▸ (hθd 0).2)
      hdet_swap

private lemma homogComponentDeriv_add {K σ : Type*} [CommSemiring K] [Fintype σ]
    (d : ℕ) (θ₁ θ₂ : Derivation K (MvPolynomial σ K) (MvPolynomial σ K)) :
    homogComponentDeriv d (θ₁ + θ₂) = homogComponentDeriv d θ₁ + homogComponentDeriv d θ₂ :=
  deriv_ext_X fun i ↦ by simp [homogComponentDeriv_X]

private lemma homogComponentDeriv_two_smul {K : Type*} [Field K]
    (n : ℕ) (f₀ f₁ : MvPolynomial (Fin 2) K)
    {θ₀ θ₁ : Derivation K (MvPolynomial (Fin 2) K) (MvPolynomial (Fin 2) K)} {d₀ d₁ : ℕ}
    (h₀ : IsHomogeneousDeriv θ₀ d₀) (h₁ : IsHomogeneousDeriv θ₁ d₁) :
    homogComponentDeriv n (f₀ • θ₀ + f₁ • θ₁) =
      (if d₀ ≤ n then homogeneousComponent (n - d₀) f₀ • θ₀ else 0) +
      (if d₁ ≤ n then homogeneousComponent (n - d₁) f₁ • θ₁ else 0) := by
  rw [homogComponentDeriv_add,
    homogComponentDeriv_smul_of_isHomogeneousDeriv n f₀ h₀,
    homogComponentDeriv_smul_of_isHomogeneousDeriv n f₁ h₁]

/-- For an even-size `2`-multiarrangement `(A, m)` with `∑ H ∈ A, m H = 2 * s` and
exponents `{d₁, d₂}` (`d₁ ≤ d₂`), the `ℤ`-indexed dimension at degree `s - 1` equals `s - d₁`
for every `s : ℕ` (including `s = 0`, where `s - 1 = -1` and `logDerZDim ... (-1) = 0`). -/
theorem logDerZDim_half_sub_one_eq {K : Type*} [Field K]
    {A : Finset (ℙ K (Dual K (Fin 2 → K)))} {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    {s d₁ d₂ : ℕ} (hs : ∑ H ∈ A, m H = 2 * s) (h12 : d₁ ≤ d₂)
    (hmult : multiExponents A m = {d₁, d₂}) :
    logDerZDim K (Fin 2) A m ((s : ℤ) - 1) = s - d₁ := by
  have hfree := isFreeMultiCentral_of_finrank_eq_two (Module.finrank_fin_fun K) A m
  have hsum : d₁ + d₂ = 2 * s := by
    have h := hfree.sum_multiExponents
    rw [hmult, hs] at h
    simpa [Multiset.insert_eq_cons] using h
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hd₁0 : d₁ = 0 := by omega
    simp [hd₁0]
  · rw [show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) by omega, logDerZDim_natCast, homogLogDerDim_def]
    set n : ℕ := s - 1
    obtain ⟨θ₀, θ₁, hθ₀_mem, hθ₀_hom, _, hθ₁_hom, hli, hgen⟩ :=
      exists_ordered_saitoBasis hmult
    by_cases hds : d₁ = s
    · have hnd₀ : ¬ d₁ ≤ n := by omega
      have hnd₁ : ¬ d₂ ≤ n := by omega
      have hbot : logDerHomogSubmodule K (Fin 2) A m n = ⊥ := by
        rw [eq_bot_iff]
        rintro ⟨η, hη_hom⟩ hη_mem
        obtain ⟨f₀, f₁, hf⟩ := hgen η ((mem_logDerHomogSubmodule_iff).mp hη_mem)
        have hcomp := congrArg (homogComponentDeriv n) hf
        rw [homogComponentDeriv_two_smul n f₀ f₁ hθ₀_hom hθ₁_hom,
          homogComponentDeriv_of_isHomogeneousDeriv
            ((mem_homogDerivSubmodule_iff K (Fin 2)).mp hη_hom)] at hcomp
        simp only [hnd₀, ↓reduceIte, hnd₁, zero_add] at hcomp
        exact Subtype.ext hcomp.symm
      rw [hbot, finrank_bot]
      omega
    · have hd₁_lt : d₁ < s := by omega
      have hd₁_le_n : d₁ ≤ n := by omega
      have hnd₁ : ¬ d₂ ≤ n := by omega
      set k : ℕ := s - d₁
      have hk_pos : 1 ≤ k := by omega
      have hk_sub : k - 1 = n - d₁ := by omega
      let φ : homogeneousSubmodule (Fin 2) K (k - 1) →ₗ[K]
          logDerHomogSubmodule K (Fin 2) A m n :=
        { toFun := fun h ↦
            ⟨⟨(h : MvPolynomial (Fin 2) K) • θ₀,
              (mem_homogDerivSubmodule_iff K (Fin 2)).mpr (by
                have hdeg := isHomogeneousDeriv_smul
                  ((MvPolynomial.mem_homogeneousSubmodule (k - 1) _).mp h.2) hθ₀_hom
                rwa [show k - 1 + d₁ = n by omega] at hdeg)⟩,
              (mem_logDerHomogSubmodule_iff).mpr
                ((logDerMultiSubmodule A m).smul_mem (h : MvPolynomial (Fin 2) K) hθ₀_mem)⟩
          map_add' := fun h₁ h₂ ↦ Subtype.ext (Subtype.ext (by simp [add_smul]))
          map_smul' := fun c h ↦ Subtype.ext (Subtype.ext (deriv_ext_X fun i ↦ by
            simp [MvPolynomial.smul_eq_C_mul, mul_assoc])) }
      have hinj : Function.Injective φ := fun h₁ h₂ heq ↦ by
        have hcoe : (h₁ : MvPolynomial (Fin 2) K) • θ₀ =
            (h₂ : MvPolynomial (Fin 2) K) • θ₀ := by
          simpa [φ] using congrArg (fun x : logDerHomogSubmodule K (Fin 2) A m n ↦ x.1.1) heq
        have hsub : ((h₁ - h₂ : homogeneousSubmodule (Fin 2) K (k - 1)) :
            MvPolynomial (Fin 2) K) • θ₀ = 0 := by
          rw [Submodule.coe_sub, sub_eq_add_neg, add_smul, neg_smul, hcoe, add_neg_cancel]
        have hc := Fintype.linearIndependent_iff.mp hli
          ![((h₁ - h₂ : homogeneousSubmodule (Fin 2) K (k - 1)) : MvPolynomial (Fin 2) K), 0]
          (by simpa [Fin.sum_univ_two] using hsub) 0
        exact sub_eq_zero.mp (Subtype.ext (by simpa using hc))
      have hsurj : Function.Surjective φ := by
        rintro ⟨⟨η, hη_hom⟩, hη_mem⟩
        obtain ⟨f₀, f₁, hf⟩ := hgen η ((mem_logDerHomogSubmodule_iff).mp hη_mem)
        have hcomp := congrArg (homogComponentDeriv n) hf
        rw [homogComponentDeriv_two_smul n f₀ f₁ hθ₀_hom hθ₁_hom,
          homogComponentDeriv_of_isHomogeneousDeriv
            ((mem_homogDerivSubmodule_iff K (Fin 2)).mp hη_hom)] at hcomp
        simp only [hd₁_le_n, ↓reduceIte, hnd₁, add_zero, ← hk_sub] at hcomp
        refine ⟨⟨homogeneousComponent (k - 1) f₀,
          (MvPolynomial.mem_homogeneousSubmodule (k - 1) _).mpr
            (MvPolynomial.homogeneousComponent_isHomogeneous (k - 1) f₀)⟩,
          Subtype.ext (Subtype.ext hcomp)⟩
      rw [← (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq,
        finrank_homogeneousSubmodule K 2 (k - 1) (by omega)]
      rw [show k - 1 + 2 - 1 = k by omega, show 2 - 1 = 1 by rfl, Nat.choose_one_right]

/-- Positive-size version of the half-minus-one dimension formula: for `1 ≤ s` with
`∑ H ∈ A, m H = 2 * s` and `multiExponents A m = {d₁, d₂}` (`d₁ ≤ d₂`),
`homogLogDerDim K (Fin 2) A m (s - 1) = s - d₁`. -/
theorem homogLogDerDim_half_sub_one_eq {K : Type*} [Field K]
    {A : Finset (ℙ K (Dual K (Fin 2 → K)))} {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    {s d₁ d₂ : ℕ} (hs : ∑ H ∈ A, m H = 2 * s) (hs_pos : 1 ≤ s) (h12 : d₁ ≤ d₂)
    (hmult : multiExponents A m = {d₁, d₂}) :
    homogLogDerDim K (Fin 2) A m (s - 1) = s - d₁ := by
  have h := logDerZDim_half_sub_one_eq hs h12 hmult
  rw [show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) by omega, logDerZDim_natCast] at h
  exact h

/-- Exponent recovery from the half-minus-one `ℤ`-indexed dimension for any even-size
`2`-multiarrangement (`∑ H ∈ A, m H = 2 * s`). -/
theorem multiExponents_eq_pair_of_logDerZDim {K : Type*} [Field K]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (m : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {s : ℕ} (hs : ∑ H ∈ A, m H = 2 * s) :
    multiExponents A m =
      {s - logDerZDim K (Fin 2) A m ((s : ℤ) - 1),
       s + logDerZDim K (Fin 2) A m ((s : ℤ) - 1)} := by
  have hfree := isFreeMultiCentral_of_finrank_eq_two (Module.finrank_fin_fun K) A m
  obtain ⟨d₁, d₂, h12, hmult, hsum⟩ :=
    exists_pair_of_multiExponents_finrank_two (Module.finrank_fin_fun K) hfree
  have hdim := logDerZDim_half_sub_one_eq hs h12 hmult
  have hd₁_eq : s - logDerZDim K (Fin 2) A m ((s : ℤ) - 1) = d₁ := by omega
  have hd₂_eq : s + logDerZDim K (Fin 2) A m ((s : ℤ) - 1) = d₂ := by omega
  rw [hd₁_eq, hd₂_eq, hmult]

/-- Exponent recovery from `homogLogDerDim K (Fin 2) A m (s - 1)` when `1 ≤ s` and
`∑ H ∈ A, m H = 2 * s`. -/
theorem multiExponents_eq_pair_of_homogLogDerDim {K : Type*} [Field K]
    (A : Finset (ℙ K (Dual K (Fin 2 → K)))) (m : ℙ K (Dual K (Fin 2 → K)) → ℕ)
    {s : ℕ} (hs : ∑ H ∈ A, m H = 2 * s) (hs_pos : 1 ≤ s) :
    multiExponents A m =
      {s - homogLogDerDim K (Fin 2) A m (s - 1),
       s + homogLogDerDim K (Fin 2) A m (s - 1)} := by
  simpa [show (s : ℤ) - 1 = ((s - 1 : ℕ) : ℤ) by omega] using
    multiExponents_eq_pair_of_logDerZDim A m hs

/-- Equality of multi-exponents for two `2`-multiarrangements of equal even size `2 * s`
having equal `ℤ`-indexed dimension at degree `s - 1`. -/
theorem multiExponents_eq_of_logDerZDim_half_sub_one_eq {K : Type*} [Field K]
    {A₁ A₂ : Finset (ℙ K (Dual K (Fin 2 → K)))} {m₁ m₂ : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    {s : ℕ} (hs₁ : ∑ H ∈ A₁, m₁ H = 2 * s) (hs₂ : ∑ H ∈ A₂, m₂ H = 2 * s)
    (hdim : logDerZDim K (Fin 2) A₁ m₁ ((s : ℤ) - 1) =
      logDerZDim K (Fin 2) A₂ m₂ ((s : ℤ) - 1)) :
    multiExponents A₁ m₁ = multiExponents A₂ m₂ := by
  rw [multiExponents_eq_pair_of_logDerZDim A₁ m₁ hs₁,
    multiExponents_eq_pair_of_logDerZDim A₂ m₂ hs₂, hdim]

/-- Equality of multi-exponents for two `2`-multiarrangements of equal positive even size `2 * s`
(`1 ≤ s`) having equal degree-`(s - 1)` logarithmic derivation dimension. -/
theorem multiExponents_eq_of_homogLogDerDim_half_sub_one_eq {K : Type*} [Field K]
    {A₁ A₂ : Finset (ℙ K (Dual K (Fin 2 → K)))} {m₁ m₂ : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    {s : ℕ} (hs₁ : ∑ H ∈ A₁, m₁ H = 2 * s) (hs₂ : ∑ H ∈ A₂, m₂ H = 2 * s)
    (hs_pos : 1 ≤ s)
    (hdim : homogLogDerDim K (Fin 2) A₁ m₁ (s - 1) =
      homogLogDerDim K (Fin 2) A₂ m₂ (s - 1)) :
    multiExponents A₁ m₁ = multiExponents A₂ m₂ := by
  rw [multiExponents_eq_pair_of_homogLogDerDim A₁ m₁ hs₁ hs_pos,
    multiExponents_eq_pair_of_homogLogDerDim A₂ m₂ hs₂ hs_pos, hdim]

end HalfMinusOne

/-! ### 3. Prime-subfield arrangements, Frobenius derivation, and the border case -/

section BorderCase

/-- A central hyperplane arrangement `A` in `σ → K` is defined over the prime subfield `𝔽_p`
when `p = ringChar K > 0` and every `H ∈ A` admits a nonzero defining functional whose standard
coordinates lie in `Set.range (Int.cast : ℤ → K)`. -/
def IsDefinedOverPrimeField {K σ : Type*} [Field K] [DecidableEq σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) : Prop :=
  0 < ringChar K ∧
    ∀ H ∈ A, ∃ (α : Dual K (σ → K)) (hα : α ≠ 0),
      Projectivization.mk K α hα = H ∧
        ∀ i : σ, α (Pi.single i 1) ∈ Set.range (Int.cast : ℤ → K)

lemma isDefinedOverPrimeField_def {K σ : Type*} [Field K] [DecidableEq σ]
    (A : Finset (ℙ K (Dual K (σ → K)))) :
    IsDefinedOverPrimeField A ↔
      0 < ringChar K ∧
        ∀ H ∈ A, ∃ (α : Dual K (σ → K)) (hα : α ≠ 0),
          Projectivization.mk K α hα = H ∧
            ∀ i : σ, α (Pi.single i 1) ∈ Set.range (Int.cast : ℤ → K) :=
  Iff.rfl

/-- Any arrangement defined over a prime subfield `𝔽_p` forces `0 < ringChar K`. -/
theorem IsDefinedOverPrimeField.char_pos {K σ : Type*} [Field K] [DecidableEq σ]
    {A : Finset (ℙ K (Dual K (σ → K)))} (hdef : IsDefinedOverPrimeField A) :
    0 < ringChar K :=
  hdef.1

@[simp] theorem isDefinedOverPrimeField_empty {K σ : Type*} [Field K] [DecidableEq σ] :
    IsDefinedOverPrimeField (∅ : Finset (ℙ K (Dual K (σ → K)))) ↔ 0 < ringChar K := by
  simp [IsDefinedOverPrimeField]

/-- Passing to a sub-arrangement preserves `IsDefinedOverPrimeField`. -/
theorem isDefinedOverPrimeField_subset {K σ : Type*} [Field K] [DecidableEq σ]
    {A₁ A₂ : Finset (ℙ K (Dual K (σ → K)))} (hsub : A₁ ⊆ A₂)
    (hdef : IsDefinedOverPrimeField A₂) :
    IsDefinedOverPrimeField A₁ :=
  ⟨hdef.1, fun H hH ↦ hdef.2 H (hsub hH)⟩

/-- The Frobenius derivation `θ_F = ∑ i, X i ^ p • ∂/∂Xᵢ` in `Der (MvPolynomial σ K)`. -/
noncomputable def frobeniusDeriv (K σ : Type*) [CommSemiring K] [Fintype σ] (p : ℕ) :
    Derivation K (MvPolynomial σ K) (MvPolynomial σ K) :=
  coordDeriv fun i : σ ↦ (X i : MvPolynomial σ K) ^ p

lemma frobeniusDeriv_def (K σ : Type*) [CommSemiring K] [Fintype σ] (p : ℕ) :
    frobeniusDeriv K σ p = coordDeriv fun i : σ ↦ (X i : MvPolynomial σ K) ^ p := by
  rw [frobeniusDeriv]

@[simp, grind =] theorem frobeniusDeriv_X (K σ : Type*) [CommSemiring K] [Fintype σ]
    (p : ℕ) (i : σ) :
    frobeniusDeriv K σ p (X i) = (X i : MvPolynomial σ K) ^ p := by
  rw [frobeniusDeriv_def, coordDeriv_X]

/-- `frobeniusDeriv K σ p` is homogeneous of degree `p`. -/
theorem isHomogeneousDeriv_frobeniusDeriv (K σ : Type*) [CommSemiring K] [Fintype σ] (p : ℕ) :
    IsHomogeneousDeriv (frobeniusDeriv K σ p) p := by
  rw [isHomogeneousDeriv_iff]
  intro i
  rw [frobeniusDeriv_X]
  simpa using (MvPolynomial.isHomogeneous_X K i).pow p

/-- For `p = ringChar K > 0`, `frobeniusDeriv` maps any linear form with coordinates in the
prime subfield `𝔽_p` to its `p`-th power. -/
theorem frobeniusDeriv_linearPoly_eq_pow {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    (hp : 0 < ringChar K) {α : Dual K (σ → K)}
    (hα : ∀ i : σ, α (Pi.single i 1) ∈ Set.range (Int.cast : ℤ → K)) :
    frobeniusDeriv K σ (ringChar K) (linearPoly α) = linearPoly α ^ ringChar K := by
  set p := ringChar K
  have hchar : CharP K p := ringChar.charP K
  have hp_prime : Nat.Prime p := (CharP.char_is_prime_or_zero K p).resolve_right hp.ne'
  have hfact : Fact (Nat.Prime p) := ⟨hp_prime⟩
  rw [frobeniusDeriv_def, coordDeriv_linearPoly, linearPoly_def, sum_pow_char]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨z, hz⟩ := hα i
  have hfp : (α (Pi.single i 1)) ^ p = α (Pi.single i 1) := by
    rw [← hz]
    exact map_intCast (frobenius K p) z
  rw [mul_pow, ← map_pow, hfp]

/-- If `A` is defined over `𝔽_p` (`p = ringChar K > 0`) and `m H ≤ p` for every `H ∈ A`, then
`frobeniusDeriv K σ p ∈ logDerMultiSubmodule A m`. -/
theorem frobeniusDeriv_mem_logDerMultiSubmodule {K σ : Type*} [Field K] [Fintype σ]
    [DecidableEq σ] {A : Finset (ℙ K (Dual K (σ → K)))} {m : ℙ K (Dual K (σ → K)) → ℕ}
    (hdef : IsDefinedOverPrimeField A) (hmax : ∀ H ∈ A, m H ≤ ringChar K) :
    frobeniusDeriv K σ (ringChar K) ∈ logDerMultiSubmodule A m := by
  rw [mem_logDerMultiSubmodule_iff]
  intro H hH
  obtain ⟨α, hα, hmk, hcoord⟩ := hdef.2 H hH
  rw [← dvd_deriv_linearPoly_pow_iff_of_mk_eq hα hmk (m H),
    frobeniusDeriv_linearPoly_eq_pow hdef.1 hcoord]
  exact pow_dvd_pow (linearPoly α) (hmax H hH)

private lemma not_dvd_X_zero_and_X_one_of_isHomogeneous_pos {K : Type*} [Field K]
    {h : MvPolynomial (Fin 2) K} {d p : ℕ} (hd : 0 < d) (h_hom : h.IsHomogeneous d)
    (hdvd0 : h ∣ (X 0 : MvPolynomial (Fin 2) K) ^ p)
    (hdvd1 : h ∣ (X 1 : MvPolynomial (Fin 2) K) ^ p) : False := by
  have hdeh_dvd : dehomogY K h ∣ 1 := by
    have hmap := map_dvd (dehomogY K) hdvd0
    simpa using hmap
  have hdeg0 : (dehomogY K h).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hdeh_dvd)
  have hdeh_eq : dehomogY K h = Polynomial.C ((dehomogY K h).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hh_rhs_hom :
      (C ((dehomogY K h).coeff 0) * (X 0 : MvPolynomial (Fin 2) K) ^ d).IsHomogeneous d := by
    simpa only [one_mul] using
      ((MvPolynomial.isHomogeneous_X K 0).pow d).C_mul ((dehomogY K h).coeff 0)
  have hh_eq : h = C ((dehomogY K h).coeff 0) * (X 0 : MvPolynomial (Fin 2) K) ^ d := by
    conv_lhs => rw [← homogOfPoly_dehomogY h_hom, hdeh_eq]
    conv_rhs => rw [← homogOfPoly_dehomogY hh_rhs_hom]
    congr 1
    simp [map_mul, map_pow]
  have hX0_dvd : (X 0 : MvPolynomial (Fin 2) K) ∣ (X 1 : MvPolynomial (Fin 2) K) ^ p := by
    have hx : (X 0 : MvPolynomial (Fin 2) K) ∣ h := by
      rw [hh_eq]
      exact dvd_mul_of_dvd_right (dvd_pow_self _ hd.ne') _
    exact hx.trans hdvd1
  have hev := map_dvd (MvPolynomial.eval fun i : Fin 2 ↦ if i = 0 then (0 : K) else 1) hX0_dvd
  simp only [MvPolynomial.eval_X, ↓reduceIte, map_pow, Fin.isValue, one_ne_zero,
    one_pow] at hev
  exact one_ne_zero (zero_dvd_iff.mp hev)

/-- **Border-case exponent formula**: if `p = ringChar K > 0`, `(A, m)` is a `2`-multiarrangement
on `Fin 2 → K` defined over `𝔽_p`, and `m H ≤ p` for every `H ∈ A` with `2 * p ≤ ∑ H ∈ A, m H`,
then `multiExponents A m = {p, (∑ H ∈ A, m H) - p}`. -/
theorem multiExponents_border {K : Type*} [Field K]
    {A : Finset (ℙ K (Dual K (Fin 2 → K)))} {m : ℙ K (Dual K (Fin 2 → K)) → ℕ}
    (hdef : IsDefinedOverPrimeField A) (hmax : ∀ H ∈ A, m H ≤ ringChar K)
    (hhalf : 2 * ringChar K ≤ ∑ H ∈ A, m H) :
    multiExponents A m = {ringChar K, (∑ H ∈ A, m H) - ringChar K} := by
  set p : ℕ := ringChar K
  have hfree := isFreeMultiCentral_of_finrank_eq_two (Module.finrank_fin_fun K) A m
  obtain ⟨d₁, d₂, h12, hmult, hsum⟩ :=
    exists_pair_of_multiExponents_finrank_two (Module.finrank_fin_fun K) hfree
  obtain ⟨θ₀, θ₁, _, hθ₀_hom, _, hθ₁_hom, _, hgen⟩ := exists_ordered_saitoBasis hmult
  let θF := frobeniusDeriv K (Fin 2) p
  have hθF_mem : θF ∈ logDerMultiSubmodule A m :=
    frobeniusDeriv_mem_logDerMultiSubmodule hdef hmax
  have hθF_hom : IsHomogeneousDeriv θF p := isHomogeneousDeriv_frobeniusDeriv K (Fin 2) p
  obtain ⟨f₀, f₁, hf⟩ := hgen θF hθF_mem
  have hcomp := congrArg (homogComponentDeriv p) hf
  rw [homogComponentDeriv_two_smul p f₀ f₁ hθ₀_hom hθ₁_hom,
    homogComponentDeriv_of_isHomogeneousDeriv hθF_hom] at hcomp
  have hd₁_eq : d₁ = p := by
    rcases lt_trichotomy d₁ p with hlt | heq | hgt
    · have hnd₁ : ¬ d₂ ≤ p := by omega
      simp only [hlt.le, ↓reduceIte, hnd₁, add_zero] at hcomp
      set h : MvPolynomial (Fin 2) K := homogeneousComponent (p - d₁) f₀
      have h0 : (X 0 : MvPolynomial (Fin 2) K) ^ p = h * θ₀ (X 0) := by
        simpa [θF, h] using congrArg (fun D ↦ D (X 0)) hcomp.symm
      have h1 : (X 1 : MvPolynomial (Fin 2) K) ^ p = h * θ₀ (X 1) := by
        simpa [θF, h] using congrArg (fun D ↦ D (X 1)) hcomp.symm
      exfalso
      exact not_dvd_X_zero_and_X_one_of_isHomogeneous_pos (by omega)
        (MvPolynomial.homogeneousComponent_isHomogeneous (p - d₁) f₀)
        ⟨θ₀ (X 0), h0⟩ ⟨θ₀ (X 1), h1⟩
    · exact heq
    · have hnd₀ : ¬ d₁ ≤ p := by omega
      have hnd₁ : ¬ d₂ ≤ p := by omega
      simp only [hnd₀, ↓reduceIte, hnd₁, zero_add] at hcomp
      have h0 : (X 0 : MvPolynomial (Fin 2) K) ^ p = 0 := by
        simpa [θF] using congrArg (fun D ↦ D (X 0)) hcomp.symm
      exact absurd h0 (pow_ne_zero p (MvPolynomial.X_ne_zero 0))
  have hd₂_eq : d₂ = (∑ H ∈ A, m H) - p := by omega
  rw [hmult, hd₁_eq, hd₂_eq]

/-- Coordinate-free border-case exponent formula: if `(A, m)` is a central `2`-multiarrangement
in `V` admitting a coordinate equivalence `e : V ≃ₗ[K] (Fin 2 → K)` over which `mapCentral e A`
is defined over `𝔽_p` (`p = ringChar K > 0`), and `m H ≤ p` for every `H ∈ A` with
`2 * p ≤ ∑ H ∈ A, m H`, then `multiExponents A m = {p, (∑ H ∈ A, m H) - p}`. -/
theorem multiExponents_border_central {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] {A : Finset (ℙ K (Dual K V))} {m : ℙ K (Dual K V) → ℕ}
    (hprime : ∃ e : V ≃ₗ[K] (Fin 2 → K), IsDefinedOverPrimeField (mapCentral e A))
    (hmax : ∀ H ∈ A, m H ≤ ringChar K) (hhalf : 2 * ringChar K ≤ ∑ H ∈ A, m H) :
    multiExponents A m = {ringChar K, (∑ H ∈ A, m H) - ringChar K} := by
  obtain ⟨e, he⟩ := hprime
  have hsum : ∑ H' ∈ mapCentral e A, (m ∘ mapDual e.symm) H' = ∑ H ∈ A, m H := by
    rw [mapCentral_def, Finset.sum_map]
    refine Finset.sum_congr rfl fun H _ ↦ ?_
    change m (mapDual e.symm (mapDual e H)) = m H
    rw [← mapDual_symm, Equiv.symm_apply_apply]
  have hmax' : ∀ H' ∈ mapCentral e A, (m ∘ mapDual e.symm) H' ≤ ringChar K := by
    intro H' hH'
    obtain ⟨H, hH, rfl⟩ := (mem_mapCentral_iff_exists e).mp hH'
    simpa [← mapDual_symm] using hmax H hH
  rw [← multiExponents_mapCentral e A m,
    multiExponents_border he hmax' (hsum.symm ▸ hhalf), hsum]

/-- Non-vacuity witness for the border-case exponent theorem: over `𝔽_3`, three lines with
multiplicities `(2, 3, 3)` form a balanced `2`-multiarrangement defined over `𝔽_3` with
`max m = 3 ≤ 3 ≤ 8 / 2` and multi-exponents `{3, 5}`. -/
theorem exists_isDefinedOverPrimeField_border :
    ∃ (K : Type) (_ : Field K) (A : Finset (ℙ K (Dual K (Fin 2 → K))))
      (m : ℙ K (Dual K (Fin 2 → K)) → ℕ),
      ringChar K = 3 ∧ A.card = 3 ∧ IsBalancedMulti A m ∧ IsDefinedOverPrimeField A ∧
        (∀ H ∈ A, m H ≤ ringChar K) ∧ ∑ H ∈ A, m H = 8 ∧
        multiExponents A m = {3, 5} := by
  classical
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  let α₀ : Dual (ZMod 3) (Fin 2 → ZMod 3) := LinearMap.proj (R := ZMod 3) (0 : Fin 2)
  let α₁ : Dual (ZMod 3) (Fin 2 → ZMod 3) := LinearMap.proj (R := ZMod 3) (1 : Fin 2)
  let α₂ : Dual (ZMod 3) (Fin 2 → ZMod 3) :=
    (LinearMap.proj (R := ZMod 3) (0 : Fin 2) : Dual (ZMod 3) (Fin 2 → ZMod 3)) -
      LinearMap.proj (R := ZMod 3) (1 : Fin 2)
  have hα₀ : α₀ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : ZMod 3)); simp [α₀] at this
  have hα₁ : α₁ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 1 (1 : ZMod 3)); simp [α₁] at this
  have hα₂ : α₂ ≠ 0 := fun h ↦ by
    have := LinearMap.congr_fun h (Pi.single 0 (1 : ZMod 3)); simp [α₂] at this
  let H₀ := Projectivization.mk (ZMod 3) α₀ hα₀
  let H₁ := Projectivization.mk (ZMod 3) α₁ hα₁
  let H₂ := Projectivization.mk (ZMod 3) α₂ hα₂
  have h01 : H₀ ≠ H₁ := fun heq ↦ by
    have hmem : (Pi.single 1 (1 : ZMod 3) : Fin 2 → ZMod 3) ∈
        PaperLib.Projectivization.hyperplane H₀ := by
      rw [PaperLib.Projectivization.hyperplane_mk, LinearMap.mem_ker]
      simp [α₀]
    rw [heq, PaperLib.Projectivization.hyperplane_mk, LinearMap.mem_ker] at hmem
    simp [α₁] at hmem
  have h02 : H₀ ≠ H₂ := fun heq ↦ by
    have hmem : (Pi.single 1 (1 : ZMod 3) : Fin 2 → ZMod 3) ∈
        PaperLib.Projectivization.hyperplane H₀ := by
      rw [PaperLib.Projectivization.hyperplane_mk, LinearMap.mem_ker]
      simp [α₀]
    rw [heq, PaperLib.Projectivization.hyperplane_mk, LinearMap.mem_ker] at hmem
    simp [α₂] at hmem
  have h12 : H₁ ≠ H₂ := fun heq ↦ by
    have hmem : (Pi.single 0 (1 : ZMod 3) : Fin 2 → ZMod 3) ∈
        PaperLib.Projectivization.hyperplane H₁ := by
      rw [PaperLib.Projectivization.hyperplane_mk, LinearMap.mem_ker]
      simp [α₁]
    rw [heq, PaperLib.Projectivization.hyperplane_mk, LinearMap.mem_ker] at hmem
    simp [α₂] at hmem
  let A : Finset (ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3))) := {H₀, H₁, H₂}
  let m : ℙ (ZMod 3) (Dual (ZMod 3) (Fin 2 → ZMod 3)) → ℕ :=
    fun H ↦ if H = H₀ then 2 else 3
  have hcard : A.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
      Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]
  have hsum : ∑ H ∈ A, m H = 8 := by
    rw [Finset.sum_insert (by simp [h01, h02]),
      Finset.sum_insert (by simp [h12]), Finset.sum_singleton]
    simp [m, h01.symm, h02.symm]
  have hchar : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hbal : IsBalancedMulti A m := by
    rw [isBalancedMulti_iff, hsum]
    intro H _
    dsimp [m]
    split_ifs <;> omega
  have hdef : IsDefinedOverPrimeField A := by
    refine ⟨by rw [hchar]; omega, fun H hH ↦ ?_⟩
    rcases (by simpa [A] using hH : H = H₀ ∨ H = H₁ ∨ H = H₂) with rfl | rfl | rfl
    · refine ⟨α₀, hα₀, rfl, fun i ↦ ?_⟩
      fin_cases i
      · exact ⟨1, by simp [α₀]⟩
      · exact ⟨0, by simp [α₀]⟩
    · refine ⟨α₁, hα₁, rfl, fun i ↦ ?_⟩
      fin_cases i
      · exact ⟨0, by simp [α₁]⟩
      · exact ⟨1, by simp [α₁]⟩
    · refine ⟨α₂, hα₂, rfl, fun i ↦ ?_⟩
      fin_cases i
      · exact ⟨1, by simp [α₂]⟩
      · exact ⟨-1, by simp [α₂]⟩
  have hmax : ∀ H ∈ A, m H ≤ ringChar (ZMod 3) := by
    intro H _
    rw [hchar]
    dsimp [m]
    split_ifs <;> omega
  have hhalf : 2 * ringChar (ZMod 3) ≤ ∑ H ∈ A, m H := by
    rw [hchar, hsum]
    omega
  have hexp : multiExponents A m = {3, 5} := by
    simpa [hchar, hsum] using multiExponents_border hdef hmax hhalf
  exact ⟨ZMod 3, inferInstance, A, m, hchar, hcard, hbal, hdef, hmax, hsum, hexp⟩

end BorderCase

end Papers.arxiv_2610_36547
