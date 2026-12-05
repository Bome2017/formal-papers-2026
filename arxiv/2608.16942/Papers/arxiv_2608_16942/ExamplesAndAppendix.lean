module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Istrate, "On the Cauchy-Hamel
   Continuity of Real Functions", arXiv:2608.16942v2, https://arxiv.org/abs/2608.16942v2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2608_16942.BaireAndDarboux
public import Papers.arxiv_2608_16942.Defs

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.List.OfFn
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Algebra.Group.ForwardDiff

/-!
# Generalized Polynomial Examples and Appendix Decomposition Results

This module formalizes the polynomial examples and the appendix additive-Darboux decomposition
from Gabriel Istrate's paper *"On the Cauchy-Hamel Continuity of Real Functions"*
(`arXiv:2608.16942`), proved under standard Lean axioms:

1. **Monomials and generalized polynomials** (`s10_examples.tex`):
   $0$-monomials (constant functions), $n$-monomials satisfying Fréchet's equation
   `(n!)⁻¹ * Δ_[h]^[n] f x = f h` (`IsMonomialFun`), finite sums of monomials (`IsPolynomialFun`),
   the representation theorem via symmetric $k$-additive maps
   (`isMonomialFun_of_pos_iff_exists_isSymmetrickAdditive`), equivalence with bounded-degree
   generalized group polynomials (`isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe`), and the
   theorem that every generalized polynomial agrees with an ordinary real polynomial on every
   rational affine line `ratLine y z` (`IsPolynomialFun.forall_exists_polynomial_eqOn_ratLine`) and
   is therefore bilaterally $\mathbb{Q}$-continuous (`IsPolynomialFun.isBilaterallyQContinuous`),
   together with discontinuous non-ordinary polynomial witnesses such as `x ↦ (H x) ^ 2` for a
   discontinuous additive map `H`.
2. **Appendix: sums of additive and strongly Darboux functions** (`s08_failed_test.tex`):
   every real function `f : ℝ → ℝ` is the sum of an additive homomorphism `a : ℝ →+ ℝ` and a
   strongly Darboux function `d : ℝ → ℝ` (`exists_addMonoidHom_add_isStronglyDarboux`),
   contrasted with sums of additive and continuous functions, which lie inside
   $\mathbb{Q}$-continuity (`addMonoidHom_add_continuous_isQContinuous`,
   `addMonoidHom_add_continuous_isBilaterallyQContinuous`) and therefore miss discontinuous Baire
   class one functions such as `unitStep` (`exists_not_addMonoidHom_add_continuous`).

## Main declarations

* `IsMonomialFun`, `IsPolynomialFun`, `isMonomialFun_zero_iff`, `isMonomialFun_of_pos_iff`,
  `isMonomialFun_of_pos_iff_ne_zero`, `isMonomialFun_of_pos_iff_exists_isSymmetrickAdditive`,
  `isMonomialFun_of_pos_iff_isHomogeneousMonomial`,
  `isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe`, `polynomial_eval_isPolynomialFun`.
* `IsPolynomialFun.forall_exists_polynomial_eqOn_ratLine`,
  `IsPolynomialFun.isBilaterallyQContinuous`, `IsMonomialFun.isBilaterallyQContinuous`,
  `addMonoidHom_pow_isMonomialFun`,
  `exists_isMonomialFun_two_isBilaterallyQContinuous_not_continuous`.
* `exists_addMonoidHom_add_isStronglyDarboux`, `exists_addMonoidHom_add_isStronglyDarboux_eq`,
  `exists_addMonoidHom_add_isDarboux`, `exists_isBilaterallyQContinuous_add_isStronglyDarboux`.
* `addMonoidHom_add_continuous_isBilaterallyQContinuous`,
  `addMonoidHom_add_continuous_isQContinuous`,
  `not_addMonoidHom_add_continuous_of_not_isQContinuous`, `unitStep_not_isQContinuous`,
  `unitStep_not_addMonoidHom_add_continuous`, `exists_not_addMonoidHom_add_continuous`.

## Source correspondence

* `s10_examples.tex`:
  - `\label{def:poly}`: `IsMonomialFun`, `IsPolynomialFun`,
    `isMonomialFun_of_pos_iff_exists_isSymmetrickAdditive`,
    `isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe`.
  - `\label{thm:polynomials-bilateral-Q}`:
    `IsPolynomialFun.forall_exists_polynomial_eqOn_ratLine`,
    `IsPolynomialFun.isBilaterallyQContinuous`, `IsMonomialFun.isBilaterallyQContinuous`.
* `s08_failed_test.tex`:
  - `\label{thm:8.1}`: `exists_addMonoidHom_add_isStronglyDarboux`,
    `exists_addMonoidHom_add_isStronglyDarboux_eq`, `exists_addMonoidHom_add_isDarboux`,
    `exists_isBilaterallyQContinuous_add_isStronglyDarboux`.
  - `\label{rem:8.5}`: `addMonoidHom_add_continuous_isBilaterallyQContinuous`,
    `addMonoidHom_add_continuous_isQContinuous`,
    `not_addMonoidHom_add_continuous_of_not_isQContinuous`, `unitStep_not_isQContinuous`,
    `unitStep_not_addMonoidHom_add_continuous`, `exists_not_addMonoidHom_add_continuous`.

-/

@[expose] public section

namespace Papers.arxiv_2608_16942

open Filter Function Metric Set TopologicalSpace
open PaperLib
open scoped Cardinal Topology fwdDiff

/-! ### 1. Monomials and Generalized Polynomials (`s10_examples.tex`) -/

section MonomialsAndPolynomials

/-- A function `f : ℝ → ℝ` is an *`n`-monomial* if it is constant when `n = 0`, and satisfies
Fréchet's functional equation `(n!)⁻¹ * Δ_[h]^[n] f x = f h` for all `h, x : ℝ` when `n ≥ 1`. -/
def IsMonomialFun (n : ℕ) (f : ℝ → ℝ) : Prop :=
  if n = 0 then ∃ c : ℝ, ∀ x : ℝ, f x = c
  else ∀ h x : ℝ, (n.factorial : ℝ)⁻¹ * Δ_[h]^[n] f x = f h

theorem isMonomialFun_def (n : ℕ) (f : ℝ → ℝ) :
    IsMonomialFun n f =
      (if n = 0 then ∃ c : ℝ, ∀ x : ℝ, f x = c
      else ∀ h x : ℝ, (n.factorial : ℝ)⁻¹ * Δ_[h]^[n] f x = f h) := rfl

@[simp, grind =]
theorem isMonomialFun_iff {n : ℕ} {f : ℝ → ℝ} :
    IsMonomialFun n f ↔
      if n = 0 then ∃ c : ℝ, ∀ x : ℝ, f x = c
      else ∀ h x : ℝ, (n.factorial : ℝ)⁻¹ * Δ_[h]^[n] f x = f h := Iff.rfl

theorem isMonomialFun_zero_iff {f : ℝ → ℝ} :
    IsMonomialFun 0 f ↔ ∃ c : ℝ, ∀ x : ℝ, f x = c := by
  simp [IsMonomialFun]

theorem isMonomialFun_of_pos_iff {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} :
    IsMonomialFun n f ↔ ∀ h x : ℝ, (n.factorial : ℝ)⁻¹ * Δ_[h]^[n] f x = f h := by
  have hne : n ≠ 0 := by omega
  simp [IsMonomialFun, hne]

theorem isMonomialFun_zero_fun (n : ℕ) : IsMonomialFun n 0 := by
  by_cases hn : n = 0
  · subst hn; exact isMonomialFun_zero_iff.mpr ⟨0, fun _ ↦ rfl⟩
  · rw [isMonomialFun_of_pos_iff (Nat.one_le_iff_ne_zero.mpr hn)]
    intro h x; simp [fwdDiff_iter_zero_right]

theorem IsMonomialFun.add {n : ℕ} {f g : ℝ → ℝ}
    (hf : IsMonomialFun n f) (hg : IsMonomialFun n g) : IsMonomialFun n (f + g) := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨c₁, hc₁⟩ := isMonomialFun_zero_iff.mp hf
    obtain ⟨c₂, hc₂⟩ := isMonomialFun_zero_iff.mp hg
    exact isMonomialFun_zero_iff.mpr ⟨c₁ + c₂, fun x ↦ by simp [hc₁ x, hc₂ x]⟩
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [isMonomialFun_of_pos_iff hn1] at hf hg ⊢
    intro h x
    rw [fwdDiff_iter_add, Pi.add_apply, mul_add, hf h x, hg h x, Pi.add_apply]

theorem IsMonomialFun.smul {n : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : IsMonomialFun n f) :
    IsMonomialFun n (fun x ↦ c * f x) := by
  by_cases hn : n = 0
  · subst hn
    obtain ⟨a, ha⟩ := isMonomialFun_zero_iff.mp hf
    exact isMonomialFun_zero_iff.mpr ⟨c * a, fun x ↦ by simp [ha x]⟩
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [isMonomialFun_of_pos_iff hn1] at hf ⊢
    intro h x
    have hsmul : (fun y : ℝ ↦ c * f y) = c • f := rfl
    rw [hsmul, fwdDiff_iter_const_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm, hf h x]

theorem IsMonomialFun.neg {n : ℕ} {f : ℝ → ℝ} (hf : IsMonomialFun n f) :
    IsMonomialFun n (-f) := by
  have hneg : (-f : ℝ → ℝ) = fun x ↦ (-1 : ℝ) * f x := funext fun x ↦ by simp
  rw [hneg]
  exact hf.smul (-1)

private lemma fwdDiff_iter_of_evalDiag {n : ℕ}
    {a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin n ↦ ℝ) ℝ} (ha : a.IsSymmetric) (h x : ℝ) :
    Δ_[h]^[n] a.evalDiag x = (n.factorial : ℝ) * a.evalDiag h := by
  rw [← TauCeti.fwdDiffList_replicate, ← List.ofFn_const]
  rw [ha.fwdDiffList_ofFn_evalDiag (fun _ : Fin n ↦ h) x, nsmul_eq_mul]
  rfl

private lemma eq_evalDiag_of_frechet_ne_zero {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : ∀ h x : ℝ, h ≠ 0 → (n.factorial : ℝ)⁻¹ * Δ_[h]^[n] f x = f h) :
    ∃ a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin n ↦ ℝ) ℝ, a.IsSymmetric ∧ f = a.evalDiag := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hvan : ∀ x h : ℝ, Δ_[h]^[n + 1] f x = 0 := by
    intro x h
    by_cases hh : h = 0
    · subst hh
      rw [Function.iterate_succ_apply, fwdDiff_zero_left, fwdDiff_iter_zero_right, Pi.zero_apply]
    · have hconst : ∀ y : ℝ, Δ_[h]^[n] f y = (n.factorial : ℝ) * f h := fun y ↦ by
        have hy := hf h y hh
        calc
          Δ_[h]^[n] f y = (n.factorial : ℝ) * ((n.factorial : ℝ)⁻¹ * Δ_[h]^[n] f y) := by
            rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]
          _ = (n.factorial : ℝ) * f h := by rw [hy]
      rw [Function.iterate_succ_apply', fwdDiff_apply, hconst (x + h), hconst x, sub_self]
  have hgp : GroupPolynomial.IsGeneralizedPolynomialOfDegLe n f :=
    GroupPolynomial.isGeneralizedPolynomialOfDegLe_iff_forall_fwdDiff_iter_eq_zero.mpr hvan
  obtain ⟨a₀, a, ha, hfeq⟩ := hgp
  let j₀ : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  have hj₀ : j₀.1 + 1 = n := Nat.sub_add_cancel hn
  let A : MultilinearMap (RingHom.id ℤ) (fun _ : Fin n ↦ ℝ) ℝ :=
    (a j₀).domDomCongr (finCongr hj₀)
  have hA_symm : A.IsSymmetric := (ha j₀).domDomCongr _
  have hA_eval : A.evalDiag = (a j₀).evalDiag := MultilinearMap.evalDiag_domDomCongr _ _
  have hdiff_f : ∀ h : ℝ, Δ_[h]^[n] f 0 = (n.factorial : ℝ) * A.evalDiag h := by
    intro h
    have hf_fun : f = (fun _ ↦ a₀) + ∑ j : Fin n, (a j).evalDiag := by
      ext x; simp [hfeq x]
    rw [hf_fun, fwdDiff_iter_add, Pi.add_apply]
    have h0 : Δ_[h]^[n] (fun _ : ℝ ↦ a₀) 0 = 0 := by
      have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [hn_eq, fwdDiff_iter_const_succ, Pi.zero_apply]
    have hsum : Δ_[h]^[n] (∑ j : Fin n, (a j).evalDiag) 0 =
        ∑ j : Fin n, Δ_[h]^[n] (a j).evalDiag 0 := by
      rw [fwdDiff_iter_finsetSum, Finset.sum_apply]
    rw [h0, zero_add, hsum, Finset.sum_eq_single j₀]
    · rw [← hA_eval]
      exact fwdDiff_iter_of_evalDiag hA_symm h 0
    · intro j _ hne
      have hlt : j.1 + 1 < n := by
        have hjlt : j.1 < n := j.2
        have hjne : j.1 ≠ n - 1 := fun heq ↦ hne (Fin.ext heq)
        omega
      rw [← TauCeti.fwdDiffList_replicate, ← List.ofFn_const]
      exact (a j).fwdDiffList_ofFn_evalDiag_eq_zero_of_lt hlt (fun _ : Fin n ↦ h) 0
    · intro hj0; exact absurd (Finset.mem_univ j₀) hj0
  have hne_zero : ∀ h : ℝ, h ≠ 0 → f h = A.evalDiag h := by
    intro h hh
    have h1 := hf h 0 hh
    have h2 := hdiff_f h
    rw [h2, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul] at h1
    exact h1.symm
  have hzero : f 0 = A.evalDiag 0 := by
    have hdiff1 : Δ_[(1 : ℝ)]^[n] f 0 = Δ_[(1 : ℝ)]^[n] A.evalDiag 0 := by
      rw [hdiff_f 1, fwdDiff_iter_of_evalDiag hA_symm 1 0]
    rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift] at hdiff1
    have hsplit_f :
        (∑ k ∈ Finset.range (n + 1),
            ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • f (0 + k • (1 : ℝ))) =
          (-1 : ℤ) ^ n • f 0 +
            ∑ k ∈ Finset.range n,
              ((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ)) •
                f (0 + (k + 1) • (1 : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have hsplit_A :
        (∑ k ∈ Finset.range (n + 1),
            ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • A.evalDiag (0 + k • (1 : ℝ))) =
          (-1 : ℤ) ^ n • A.evalDiag 0 +
            ∑ k ∈ Finset.range n,
              ((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ)) •
                A.evalDiag (0 + (k + 1) • (1 : ℝ)) := by
      rw [Finset.sum_range_succ']
      simp [add_comm]
    have htail :
        (∑ k ∈ Finset.range n,
            ((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ)) •
              f (0 + (k + 1) • (1 : ℝ))) =
          ∑ k ∈ Finset.range n,
            ((-1 : ℤ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℤ)) •
              A.evalDiag (0 + (k + 1) • (1 : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk_ne : (0 : ℝ) + (k + 1) • (1 : ℝ) ≠ 0 := by positivity
      rw [hne_zero _ hk_ne]
    rw [hsplit_f, hsplit_A, htail] at hdiff1
    have hcancel := add_right_cancel hdiff1
    simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one] at hcancel
    have hsign_ne : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    exact mul_left_cancel₀ hsign_ne hcancel
  refine ⟨A, hA_symm, funext fun h ↦ ?_⟩
  by_cases hh : h = 0
  · subst hh; exact hzero
  · exact hne_zero h hh

/-- For `n ≥ 1`, Fréchet's equation for all `h : ℝ` is equivalent to Fréchet's equation for all
nonzero `h : ℝ`. -/
theorem isMonomialFun_of_pos_iff_ne_zero {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} :
    IsMonomialFun n f ↔ ∀ h x : ℝ, h ≠ 0 → (n.factorial : ℝ)⁻¹ * Δ_[h]^[n] f x = f h := by
  rw [isMonomialFun_of_pos_iff hn]
  refine ⟨fun hf h x _ ↦ hf h x, fun hf h x ↦ ?_⟩
  obtain ⟨A, hA_symm, rfl⟩ := eq_evalDiag_of_frechet_ne_zero hn hf
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [fwdDiff_iter_of_evalDiag hA_symm h x, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- For `n ≥ 1`, `IsMonomialFun n f` coincides with `GroupPolynomial.IsHomogeneousMonomial n f`. -/
theorem isMonomialFun_of_pos_iff_isHomogeneousMonomial {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} :
    IsMonomialFun n f ↔ GroupPolynomial.IsHomogeneousMonomial n f := by
  rw [isMonomialFun_of_pos_iff hn, GroupPolynomial.isHomogeneousMonomial_iff]
  constructor
  · intro hf
    exact eq_evalDiag_of_frechet_ne_zero hn fun h x _ ↦ hf h x
  · rintro ⟨a, ha, rfl⟩ h x
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [fwdDiff_iter_of_evalDiag ha h x, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Standard representation theorem for monomials: for `n ≥ 1`, `f` is an `n`-monomial if and
only if `f x = F (fun _ ↦ x)` for some symmetric `n`-additive function `F : (Fin n → ℝ) → ℝ`. -/
theorem isMonomialFun_of_pos_iff_exists_isSymmetrickAdditive {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} :
    IsMonomialFun n f ↔
      ∃ F : (Fin n → ℝ) → ℝ, IsSymmetrickAdditive F ∧ ∀ x : ℝ, f x = F (fun _ ↦ x) := by
  rw [isMonomialFun_of_pos_iff_isHomogeneousMonomial hn, GroupPolynomial.isHomogeneousMonomial_iff]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⇑a, isSymmetrickAdditive_iff_multilinearMap.mpr ⟨a, ha, rfl⟩, fun _ ↦ rfl⟩
  · rintro ⟨F, hF, hf⟩
    obtain ⟨a, ha, haF⟩ := isSymmetrickAdditive_iff_multilinearMap.mp hF
    refine ⟨a, ha, funext fun x ↦ ?_⟩
    simpa [haF] using hf x

theorem IsMonomialFun.exists_isSymmetrickAdditive {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ}
    (hf : IsMonomialFun n f) :
    ∃ F : (Fin n → ℝ) → ℝ, IsSymmetrickAdditive F ∧ ∀ x : ℝ, f x = F (fun _ ↦ x) :=
  (isMonomialFun_of_pos_iff_exists_isSymmetrickAdditive hn).mp hf

/-- A function `f : ℝ → ℝ` is a *polynomial* (generalized polynomial) if it is a finite sum of
monomials. -/
def IsPolynomialFun (f : ℝ → ℝ) : Prop :=
  ∃ (k : ℕ) (g : Fin k → ℝ → ℝ), (∀ i, ∃ n, IsMonomialFun n (g i)) ∧ ∀ x : ℝ, f x = ∑ i, g i x

theorem isPolynomialFun_def (f : ℝ → ℝ) :
    IsPolynomialFun f =
      (∃ (k : ℕ) (g : Fin k → ℝ → ℝ),
        (∀ i, ∃ n, IsMonomialFun n (g i)) ∧ ∀ x : ℝ, f x = ∑ i, g i x) := rfl

@[simp, grind =]
theorem isPolynomialFun_iff {f : ℝ → ℝ} :
    IsPolynomialFun f ↔
      ∃ (k : ℕ) (g : Fin k → ℝ → ℝ),
        (∀ i, ∃ n, IsMonomialFun n (g i)) ∧ ∀ x : ℝ, f x = ∑ i, g i x := Iff.rfl

theorem IsMonomialFun.isPolynomialFun {n : ℕ} {f : ℝ → ℝ} (hf : IsMonomialFun n f) :
    IsPolynomialFun f :=
  ⟨1, fun _ ↦ f, fun _ ↦ ⟨n, hf⟩, fun x ↦ by simp⟩

theorem isPolynomialFun_const (c : ℝ) : IsPolynomialFun (fun _ : ℝ ↦ c) :=
  (isMonomialFun_zero_iff.mpr ⟨c, fun _ ↦ rfl⟩).isPolynomialFun

theorem isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe {f : ℝ → ℝ} :
    IsPolynomialFun f ↔ ∃ d : ℕ, GroupPolynomial.IsGeneralizedPolynomialOfDegLe d f := by
  constructor
  · rintro ⟨k, g, hg, hfeq⟩
    choose deg hdeg using hg
    let d : ℕ := Finset.univ.sup deg
    have hgp_each : ∀ i : Fin k, GroupPolynomial.IsGeneralizedPolynomialOfDegLe d (g i) := by
      intro i
      have hle : deg i ≤ d := Finset.le_sup (Finset.mem_univ i)
      by_cases hi0 : deg i = 0
      · have hconst := isMonomialFun_zero_iff.mp (hi0 ▸ hdeg i)
        exact (GroupPolynomial.isGeneralizedPolynomialOfDegLe_zero_iff.mpr hconst).mono
          (Nat.zero_le d)
      · have hi1 : 1 ≤ deg i := Nat.one_le_iff_ne_zero.mpr hi0
        have hhom := (isMonomialFun_of_pos_iff_isHomogeneousMonomial hi1).mp (hdeg i)
        exact hhom.isGeneralizedPolynomialOfDegLe hi1 hle
    have hsum : GroupPolynomial.IsGeneralizedPolynomialOfDegLe d (∑ i : Fin k, g i) := by
      classical
      induction (Finset.univ : Finset (Fin k)) using Finset.induction with
      | empty =>
        rw [Finset.sum_empty]
        exact (GroupPolynomial.isGeneralizedPolynomialOfDegLe_zero_iff.mpr
          ⟨0, fun _ ↦ Pi.zero_apply _⟩).mono (Nat.zero_le d)
      | insert i s his ih =>
        rw [Finset.sum_insert his]
        exact (hgp_each i).add ih
    refine ⟨d, ?_⟩
    have hfun : f = ∑ i : Fin k, g i := funext fun x ↦ by simp [hfeq x]
    rwa [hfun]
  · rintro ⟨d, a₀, a, ha, hfeq⟩
    let g : Fin (d + 1) → ℝ → ℝ := Fin.cases (fun _ ↦ a₀) (fun j ↦ (a j).evalDiag)
    refine ⟨d + 1, g, fun i ↦ ?_, fun x ↦ ?_⟩
    · refine Fin.cases ?_ (fun j ↦ ?_) i
      · exact ⟨0, isMonomialFun_zero_iff.mpr ⟨a₀, fun _ ↦ rfl⟩⟩
      · refine ⟨j.1 + 1, (isMonomialFun_of_pos_iff_isHomogeneousMonomial (Nat.succ_pos j.1)).mpr ?_⟩
        exact ⟨a j, ha j, rfl⟩
    · rw [Fin.sum_univ_succ, hfeq x]
      rfl

theorem isPolynomialFun_iff_exists_graded_monomials {f : ℝ → ℝ} :
    IsPolynomialFun f ↔
      ∃ (n : ℕ) (f₀ : ℝ) (g : Fin n → ℝ → ℝ),
        (∀ k : Fin n, IsMonomialFun (k.1 + 1) (g k)) ∧
          ∀ x : ℝ, f x = f₀ + ∑ k : Fin n, g k x := by
  rw [isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe]
  constructor
  · rintro ⟨n, a₀, a, ha, hfeq⟩
    refine ⟨n, a₀, fun k ↦ (a k).evalDiag, fun k ↦ ?_, hfeq⟩
    exact (isMonomialFun_of_pos_iff_isHomogeneousMonomial (Nat.succ_pos k.1)).mpr ⟨a k, ha k, rfl⟩
  · rintro ⟨n, f₀, g, hg, hfeq⟩
    have hcomp : ∀ k : Fin n,
        ∃ a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (k.1 + 1) ↦ ℝ) ℝ,
          a.IsSymmetric ∧ g k = a.evalDiag := fun k ↦
      GroupPolynomial.isHomogeneousMonomial_iff.mp
        ((isMonomialFun_of_pos_iff_isHomogeneousMonomial (Nat.succ_pos k.1)).mp (hg k))
    choose a ha haeq using hcomp
    exact ⟨n, f₀, a, ha, fun x ↦ by simp only [hfeq x, haeq]⟩

theorem IsPolynomialFun.add {f g : ℝ → ℝ} (hf : IsPolynomialFun f) (hg : IsPolynomialFun g) :
    IsPolynomialFun (f + g) := by
  obtain ⟨d₁, hf₁⟩ := isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe.mp hf
  obtain ⟨d₂, hg₂⟩ := isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe.mp hg
  exact isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe.mpr
    ⟨max d₁ d₂, (hf₁.mono (le_max_left _ _)).add (hg₂.mono (le_max_right _ _))⟩

theorem IsPolynomialFun.smul (c : ℝ) {f : ℝ → ℝ} (hf : IsPolynomialFun f) :
    IsPolynomialFun (fun x ↦ c * f x) := by
  obtain ⟨d, hfd⟩ := isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe.mp hf
  exact isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe.mpr ⟨d, hfd.smul c⟩

theorem IsPolynomialFun.neg {f : ℝ → ℝ} (hf : IsPolynomialFun f) : IsPolynomialFun (-f) := by
  obtain ⟨d, hfd⟩ := isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe.mp hf
  exact isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe.mpr ⟨d, hfd.neg⟩

theorem IsPolynomialFun.sub {f g : ℝ → ℝ} (hf : IsPolynomialFun f) (hg : IsPolynomialFun g) :
    IsPolynomialFun (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Every ordinary real polynomial `P : Polynomial ℝ` defines a polynomial function in the sense of
`IsPolynomialFun`. -/
theorem polynomial_eval_isPolynomialFun (P : Polynomial ℝ) :
    IsPolynomialFun (fun x : ℝ ↦ P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial n c =>
    have hfun : (fun x : ℝ ↦ (Polynomial.monomial n c).eval x) = fun x ↦ c * x ^ n := by
      ext x; simp [Polynomial.eval_monomial]
    rw [hfun]
    cases n with
    | zero =>
      simpa using isPolynomialFun_const c
    | succ n =>
      let m : MultilinearMap (RingHom.id ℤ) (fun _ : Fin (n + 1) ↦ ℝ) ℝ :=
        (MultilinearMap.mkPiAlgebra ℝ (Fin (n + 1)) ℝ).restrictScalars ℤ
      have hm_symm : m.IsSymmetric :=
        MultilinearMap.isSymmetric_iff.mpr fun σ v ↦
          MultilinearMap.isSymmetric_mkPiAlgebra.apply_comp σ v
      have hm_diag : (fun x : ℝ ↦ x ^ (n + 1)) = m.evalDiag := by
        ext x; simp [m]
      have hmon : IsMonomialFun (n + 1) (fun x : ℝ ↦ x ^ (n + 1)) :=
        (isMonomialFun_of_pos_iff_isHomogeneousMonomial (Nat.succ_pos n)).mpr
          ⟨m, hm_symm, hm_diag⟩
      exact (hmon.smul c).isPolynomialFun

private noncomputable def blockTuple (y z : ℝ) (m j : ℕ) : Fin m → ℝ :=
  fun i ↦ if i.1 < j then y else z

private lemma evalDiag_rat_affine {m : ℕ}
    {a : MultilinearMap (RingHom.id ℤ) (fun _ : Fin m ↦ ℝ) ℝ} (ha : a.IsSymmetric)
    (y z : ℝ) (q : ℚ) :
    a.evalDiag ((q : ℝ) * y + (1 - (q : ℝ)) * z) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (m - j) *
          a (blockTuple y z m j) := by
  classical
  let ar : MultilinearMap (RingHom.id ℚ) (fun _ : Fin m ↦ ℝ) ℝ := a.toRatMultilinearMap
  let u : Fin m → ℝ := fun _ ↦ q • y
  let v : Fin m → ℝ := fun _ ↦ (1 - q) • z
  have huv : (fun _ : Fin m ↦ (q : ℝ) * y + (1 - (q : ℝ)) * z) = u + v := by
    ext i; simp [u, v, Rat.smul_def]
  rw [MultilinearMap.evalDiag_apply, huv, ← a.toRatMultilinearMap_apply, ar.map_add_univ u v]
  have hterm : ∀ s : Finset (Fin m),
      ar (s.piecewise u v) =
        (q : ℝ) ^ s.card * (1 - (q : ℝ)) ^ (m - s.card) * a (blockTuple y z m s.card) := by
    intro s
    have hpw : s.piecewise u v =
        fun i ↦ (if i ∈ s then q else 1 - q) • (if i ∈ s then y else z) := by
      ext i
      by_cases hi : i ∈ s <;> simp [u, v, hi]
    rw [hpw, ar.map_smul_univ]
    have hprod : (∏ i : Fin m, if i ∈ s then q else 1 - q) =
        q ^ s.card * (1 - q) ^ (m - s.card) := by
      rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
      have h1 : (Finset.univ.filter (· ∈ s)).card = s.card := by simp
      have h2 : (Finset.univ.filter (· ∉ s)).card = m - s.card := by
        rw [Finset.filter_notMem_eq_sdiff, Finset.card_sdiff]
        simp
      rw [h1, h2]
    simp only [RingHom.id_apply]
    rw [hprod, Rat.smul_def, a.toRatMultilinearMap_apply]
    push_cast
    congr 1
    let t : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.1 < s.card
    have ht_card : t.card = s.card := by
      have hsle : s.card ≤ m := by simpa using s.card_le_univ
      have hbij : t = Finset.univ.map (Fin.castLEEmb hsle) := by
        ext i
        simp only [t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Fin.coe_castLEEmb]
        constructor
        · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
        · rintro ⟨k, -, rfl⟩; exact k.2
      rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
    have hcard_eq1 :
        Fintype.card {i : Fin m // i.1 < s.card} = Fintype.card {i : Fin m // i ∈ s} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have hs_eq : (Finset.univ.filter (· ∈ s)).card = s.card := by simp
      rw [hs_eq]
      exact ht_card
    have hcard_eq2 : Fintype.card {i : Fin m // ¬ i.1 < s.card} =
        Fintype.card {i : Fin m // i ∉ s} := by
      rw [Fintype.card_subtype, Fintype.card_subtype]
      have h1 : (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < s.card).card = m - t.card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun i : Fin m ↦ i.1 < s.card)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        change t.card + (Finset.univ.filter fun i : Fin m ↦ ¬ i.1 < s.card).card = m at hsum
        omega
      have h2 : (Finset.univ.filter fun i : Fin m ↦ i ∉ s).card = m - s.card := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun i : Fin m ↦ i ∈ s)
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_univ,
          Fintype.card_fin] at hsum
        omega
      rw [h1, h2, ht_card]
    let e₁ : {i : Fin m // i.1 < s.card} ≃ {i : Fin m // i ∈ s} :=
      Fintype.equivOfCardEq hcard_eq1
    let e₂ : {i : Fin m // ¬ i.1 < s.card} ≃ {i : Fin m // i ∉ s} :=
      Fintype.equivOfCardEq hcard_eq2
    let σ : Equiv.Perm (Fin m) :=
      (Equiv.sumCompl (fun i : Fin m ↦ i.1 < s.card)).symm.trans
        ((Equiv.sumCongr e₁ e₂).trans (Equiv.sumCompl (· ∈ s)))
    have hσ_mem : ∀ i : Fin m, σ i ∈ s ↔ i.1 < s.card := by
      intro i
      dsimp [σ]
      by_cases hi : i.1 < s.card
      · have hsym : (Equiv.sumCompl (fun k : Fin m ↦ k.1 < s.card)).symm i =
            Sum.inl ⟨i, hi⟩ :=
          Equiv.sumCompl_symm_apply_of_pos (p := fun k : Fin m ↦ k.1 < s.card) hi
        simp [hsym, hi, (e₁ ⟨i, hi⟩).2]
      · have hsym : (Equiv.sumCompl (fun k : Fin m ↦ k.1 < s.card)).symm i =
            Sum.inr ⟨i, hi⟩ :=
          Equiv.sumCompl_symm_apply_of_neg (p := fun k : Fin m ↦ k.1 < s.card) hi
        simp [hsym, hi, (e₂ ⟨i, hi⟩).2]
    have hcomp : (fun i : Fin m ↦ if i ∈ s then y else z) ∘ σ = blockTuple y z m s.card := by
      ext i
      simp only [Function.comp_apply, blockTuple, hσ_mem i]
    rw [← ha.apply_comp σ (fun i : Fin m ↦ if i ∈ s then y else z), hcomp]
  simp_rw [hterm]
  have hsum_pow : (∑ s : Finset (Fin m),
      (q : ℝ) ^ s.card * (1 - (q : ℝ)) ^ (m - s.card) * a (blockTuple y z m s.card)) =
      ∑ s ∈ (Finset.univ : Finset (Fin m)).powerset,
        (q : ℝ) ^ s.card * (1 - (q : ℝ)) ^ (m - s.card) * a (blockTuple y z m s.card) := by
    rw [Finset.powerset_univ]
  rw [hsum_pow, Finset.powerset_card_biUnion,
    Finset.sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_powersetCard_of_ne hij _ _)]
  simp only [Finset.card_univ, Fintype.card_fin]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hconst : ∀ s ∈ (Finset.univ : Finset (Fin m)).powersetCard j,
      (q : ℝ) ^ s.card * (1 - (q : ℝ)) ^ (m - s.card) * a (blockTuple y z m s.card) =
        (q : ℝ) ^ j * (1 - (q : ℝ)) ^ (m - j) * a (blockTuple y z m j) := by
    intro s hs
    rw [(Finset.mem_powersetCard.mp hs).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Every generalized polynomial `f : ℝ → ℝ` agrees with an ordinary real polynomial `G : ℝ[X]`
on every rational affine line `ratLine y z` (`y < z`). -/
theorem IsPolynomialFun.forall_exists_polynomial_eqOn_ratLine {f : ℝ → ℝ} (hf : IsPolynomialFun f)
    {y z : ℝ} (hyz : y < z) :
    ∃ G : Polynomial ℝ, ∀ t ∈ ratLine y z, G.eval t = f t := by
  obtain ⟨d, a₀, a, ha, hfeq⟩ := isPolynomialFun_iff_isGeneralizedPolynomialOfDegLe.mp hf
  let P : Polynomial ℝ :=
    Polynomial.C a₀ + ∑ k : Fin d, ∑ j ∈ Finset.range (k.1 + 2),
      Polynomial.C ((k.1 + 1).choose j : ℝ) * Polynomial.X ^ j *
        (1 - Polynomial.X) ^ ((k.1 + 1) - j) *
        Polynomial.C (a k (blockTuple y z (k.1 + 1) j))
  let G : Polynomial ℝ := P.comp ((Polynomial.C z - Polynomial.X) * Polynomial.C (z - y)⁻¹)
  refine ⟨G, fun t ht ↦ ?_⟩
  obtain ⟨q, rfl⟩ := mem_ratLine.mp ht
  have hzy : z - y ≠ 0 := (sub_pos.mpr hyz).ne'
  have harg : ((Polynomial.C z - Polynomial.X) * Polynomial.C (z - y)⁻¹).eval
      ((q : ℝ) * y + (1 - (q : ℝ)) * z) = (q : ℝ) := by
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    have hnum : z - ((q : ℝ) * y + (1 - (q : ℝ)) * z) = (q : ℝ) * (z - y) := by ring
    rw [hnum, mul_assoc, mul_inv_cancel₀ hzy, mul_one]
  have hGeval : G.eval ((q : ℝ) * y + (1 - (q : ℝ)) * z) = P.eval (q : ℝ) := by
    dsimp [G]
    rw [Polynomial.eval_comp, harg]
  rw [hGeval, hfeq ((q : ℝ) * y + (1 - (q : ℝ)) * z)]
  dsimp [P]
  simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  exact (evalDiag_rat_affine (ha k) y z q).symm

/-- Every generalized polynomial `f : ℝ → ℝ` agrees with an ordinary real polynomial on
`ratLine y z` for any distinct `y ≠ z`. -/
theorem IsPolynomialFun.forall_exists_polynomial_eqOn_ratLine_of_ne {f : ℝ → ℝ}
    (hf : IsPolynomialFun f) {y z : ℝ} (hyz : y ≠ z) :
    ∃ G : Polynomial ℝ, ∀ t ∈ ratLine y z, G.eval t = f t := by
  rcases lt_or_gt_of_ne hyz with hlt | hgt
  · exact hf.forall_exists_polynomial_eqOn_ratLine hlt
  · rw [ratLine_comm]
    exact hf.forall_exists_polynomial_eqOn_ratLine hgt

/-- Every generalized polynomial `f : ℝ → ℝ` is bilaterally $\mathbb{Q}$-continuous. -/
theorem IsPolynomialFun.isBilaterallyQContinuous {f : ℝ → ℝ} (hf : IsPolynomialFun f) :
    IsBilaterallyQContinuous f := by
  intro x
  refine ⟨1, zero_lt_one, fun y z _ hyz _ ↦ ?_⟩
  obtain ⟨G, hG⟩ := hf.forall_exists_polynomial_eqOn_ratLine hyz
  exact ⟨fun t ↦ G.eval t, G.continuous.continuousOn,
    fun t ht ↦ hG t (ratSeg_subset_ratLine y z ht)⟩

/-- Every `n`-monomial `f : ℝ → ℝ` is bilaterally $\mathbb{Q}$-continuous. -/
theorem IsMonomialFun.isBilaterallyQContinuous {n : ℕ} {f : ℝ → ℝ} (hf : IsMonomialFun n f) :
    IsBilaterallyQContinuous f :=
  hf.isPolynomialFun.isBilaterallyQContinuous

/-- Every generalized polynomial `f : ℝ → ℝ` is $\mathbb{Q}$-continuous. -/
theorem IsPolynomialFun.isQContinuous {f : ℝ → ℝ} (hf : IsPolynomialFun f) : IsQContinuous f :=
  hf.isBilaterallyQContinuous.isQContinuous

/-- For every additive homomorphism `H : ℝ →+ ℝ` and `n ≥ 1`, `x ↦ (H x) ^ n` is an
`n`-monomial. -/
theorem addMonoidHom_pow_isMonomialFun (H : ℝ →+ ℝ) {n : ℕ} (hn : 1 ≤ n) :
    IsMonomialFun n (fun x : ℝ ↦ (H x) ^ n) := by
  let F : (Fin n → ℝ) → ℝ := fun v ↦ ∏ i : Fin n, H (v i)
  have hF_multi : _root_.GroupPolynomial.IsMultiadditive F := by
    intro v i x y
    have hupd : ∀ u : ℝ, F (Function.update v i u) =
        H u * ∏ j ∈ Finset.univ.erase i, H (v j) := by
      intro u
      dsimp [F]
      rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ H (Function.update v i u j))
        (Finset.mem_univ i), Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hupd (x + y), hupd x, hupd y, map_add, add_mul]
  have hF_symm : IsSymmetrickAdditive F := by
    refine ⟨hF_multi, fun σ v ↦ ?_⟩
    dsimp [F]
    exact Fintype.prod_equiv σ (fun i ↦ H (v (σ i))) (fun i ↦ H (v i)) fun _ ↦ rfl
  refine (isMonomialFun_of_pos_iff_exists_isSymmetrickAdditive hn).mpr ⟨F, hF_symm, fun x ↦ ?_⟩
  simp [F]

theorem addMonoidHom_isMonomialFun_one (H : ℝ →+ ℝ) : IsMonomialFun 1 H := by
  simp [map_add]

theorem addMonoidHom_sq_isMonomialFun_two (H : ℝ →+ ℝ) :
    IsMonomialFun 2 (fun x : ℝ ↦ (H x) ^ 2) :=
  addMonoidHom_pow_isMonomialFun H (by decide)

/-- There exists a discontinuous `2`-monomial (and hence discontinuous bilaterally
$\mathbb{Q}$-continuous generalized polynomial). -/
theorem exists_isMonomialFun_two_isBilaterallyQContinuous_not_continuous :
    ∃ f : ℝ → ℝ, IsMonomialFun 2 f ∧ IsPolynomialFun f ∧ IsBilaterallyQContinuous f ∧
      ¬ Continuous f := by
  obtain ⟨H, hH1, hHsqrt⟩ := Real.exists_addMonoidHom_one_eq_zero_sqrt_two_eq_one
  let f : ℝ → ℝ := fun x ↦ (H x) ^ 2
  have hf_mon : IsMonomialFun 2 f := addMonoidHom_sq_isMonomialFun_two H
  have hf_poly : IsPolynomialFun f := hf_mon.isPolynomialFun
  have hf_biQ : IsBilaterallyQContinuous f := hf_poly.isBilaterallyQContinuous
  have hf_not_cont : ¬ Continuous f := by
    intro hc
    let r : ℕ → ℚ := fun n ↦ Classical.choose
      (exists_rat_btwn (show -√2 - 1 / ((n : ℝ) + 1) < -√2 + 1 / ((n : ℝ) + 1) by
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
    have hr_spec : ∀ n : ℕ, -√2 - 1 / ((n : ℝ) + 1) < (r n : ℝ) ∧
        (r n : ℝ) < -√2 + 1 / ((n : ℝ) + 1) :=
      fun n ↦ Classical.choose_spec
        (exists_rat_btwn (show -√2 - 1 / ((n : ℝ) + 1) < -√2 + 1 / ((n : ℝ) + 1) by
          linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
    let x : ℕ → ℝ := fun n ↦ (r n : ℝ) + √2
    have hx_tend : Tendsto x Filter.atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have hdist : |x n - 0| < 1 / ((n : ℝ) + 1) := by
        rw [sub_zero, abs_lt]
        exact ⟨by dsimp [x]; linarith [(hr_spec n).1], by dsimp [x]; linarith [(hr_spec n).2]⟩
      rw [Real.dist_eq]
      exact hdist.trans (h1.trans_lt (by simpa [one_div] using hN))
    have hfx : ∀ n : ℕ, f (x n) = 1 := fun n ↦ by
      have hHq : H (r n : ℝ) = 0 := by
        simpa [hH1] using Real.addMonoidHom_ratCast_mul H (r n) 1
      have hHx : H (x n) = 1 := by
        dsimp [x]; rw [map_add, hHq, zero_add, hHsqrt]
      simp [f, hHx]
    have hlim : Tendsto (fun n ↦ f (x n)) Filter.atTop (𝓝 (f 0)) :=
      (hc.continuousAt (x := 0)).tendsto.comp hx_tend
    have hf0 : f 0 = 0 := by simp [f]
    have hconst : (fun n ↦ f (x n)) = fun _ ↦ (1 : ℝ) := funext hfx
    rw [hconst, hf0] at hlim
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim)
  exact ⟨f, hf_mon, hf_poly, hf_biQ, hf_not_cont⟩

end MonomialsAndPolynomials

/-! ### 2. Appendix: Sums of Additive and Strongly Darboux Functions (`s08_failed_test.tex`) -/

section AdditivePlusDarboux

/-- **Additive–strongly-Darboux decomposition**: assuming the Axiom of Choice (via a Hamel basis of
`ℝ` over `ℚ`), every function `f : ℝ → ℝ` can be written as `f x = a x + d x` for an additive
homomorphism `a : ℝ →+ ℝ` and a strongly Darboux function `d : ℝ → ℝ`. -/
theorem exists_addMonoidHom_add_isStronglyDarboux (f : ℝ → ℝ) :
    ∃ (a : ℝ →+ ℝ) (d : ℝ → ℝ), IsStronglyDarboux d ∧ ∀ x : ℝ, f x = a x + d x := by
  classical
  let IRat : Type := {p : ℚ × ℚ // p.1 < p.2}
  have hIRat_card : #IRat ≤ ℵ₀ := Cardinal.mk_le_aleph0
  have hprod_card : #(IRat × ℝ) ≤ 𝔠 := by
    rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_real]
    calc
      #IRat * 𝔠 ≤ ℵ₀ * 𝔠 := by gcongr
      _ = 𝔠 := Cardinal.aleph0_mul_continuum
  obtain ⟨H, h1H, b, hb_eq⟩ := Real.exists_hamelBasis_one_mem
  have hH_inf : H.Infinite := Cardinal.aleph0_le_mk_set.mp (by
    rw [Real.cardinalMk_basis_rat_eq_continuum b]
    exact Cardinal.aleph0_le_continuum)
  let H' : Set ℝ := H \ {(1 : ℝ)}
  have hH'_card : #↥H' = 𝔠 := by
    dsimp [H']
    rw [Cardinal.mk_sdiff_eq_left_of_finite hH_inf (Set.finite_singleton 1)]
    exact Real.cardinalMk_basis_rat_eq_continuum b
  have hle_emb : #(IRat × ℝ) ≤ #↥H' := hprod_card.trans_eq hH'_card.symm
  obtain ⟨e⟩ := (Cardinal.le_def (IRat × ℝ) ↥H').mp hle_emb
  let mid : IRat → ℚ := fun J ↦ (J.1.1 + J.1.2) / 2
  let basisElem : IRat × ℝ → H := fun p ↦ ⟨(e p).1, (e p).2.1⟩
  have hbasisElem_ne_one : ∀ p : IRat × ℝ, (basisElem p).1 ≠ 1 := fun p h ↦
    (e p).2.2 (Set.mem_singleton_iff.mpr h)
  have hv_ne : ∀ p : IRat × ℝ, (basisElem p).1 ≠ 0 := fun p h ↦ by
    have hbne : b (basisElem p) ≠ 0 := b.ne_zero (basisElem p)
    rw [hb_eq] at hbne
    exact hbne h
  have hq_exists : ∀ p : IRat × ℝ,
      ∃ q : ℚ, 0 < q ∧ (q : ℝ) < (((p.1.1.2 : ℝ) - (p.1.1.1 : ℝ)) / 2) / |(basisElem p).1| := by
    intro p
    have hlt : (0 : ℝ) < (((p.1.1.2 : ℝ) - (p.1.1.1 : ℝ)) / 2) / |(basisElem p).1| := by
      have hp : (p.1.1.1 : ℝ) < (p.1.1.2 : ℝ) := Rat.cast_lt.mpr p.1.2
      have hvpos : 0 < |(basisElem p).1| := abs_pos.mpr (hv_ne p)
      positivity
    obtain ⟨q, hq0, hqlt⟩ := exists_rat_btwn hlt
    exact ⟨q, Rat.cast_pos.mp hq0, hqlt⟩
  let q : IRat × ℝ → ℚ := fun p ↦ Classical.choose (hq_exists p)
  have hq_pos : ∀ p : IRat × ℝ, 0 < q p := fun p ↦ (Classical.choose_spec (hq_exists p)).1
  have hq_lt : ∀ p : IRat × ℝ,
      (q p : ℝ) < (((p.1.1.2 : ℝ) - (p.1.1.1 : ℝ)) / 2) / |(basisElem p).1| :=
    fun p ↦ (Classical.choose_spec (hq_exists p)).2
  let x : IRat × ℝ → ℝ := fun p ↦ (mid p.1 : ℝ) + (q p : ℝ) * (basisElem p).1
  have hx_mem : ∀ p : IRat × ℝ, x p ∈ Set.Ioo (p.1.1.1 : ℝ) (p.1.1.2 : ℝ) := by
    intro p
    have hvpos : 0 < |(basisElem p).1| := abs_pos.mpr (hv_ne p)
    have hqposR : (0 : ℝ) < (q p : ℝ) := Rat.cast_pos.mpr (hq_pos p)
    have hmul_lt : (q p : ℝ) * |(basisElem p).1| < ((p.1.1.2 : ℝ) - (p.1.1.1 : ℝ)) / 2 :=
      (lt_div_iff₀ hvpos).mp (hq_lt p)
    have habs : |(q p : ℝ) * (basisElem p).1| < ((p.1.1.2 : ℝ) - (p.1.1.1 : ℝ)) / 2 := by
      rw [abs_mul, abs_of_pos hqposR]
      exact hmul_lt
    have hmid : (mid p.1 : ℝ) = ((p.1.1.1 : ℝ) + (p.1.1.2 : ℝ)) / 2 := by
      dsimp [mid]; push_cast; ring
    rw [abs_lt] at habs
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  let φ : H → ℝ := fun w ↦
    if h : ∃ p : IRat × ℝ, basisElem p = w then
      let p := h.choose
      (f (x p) - p.2) / (q p : ℝ)
    else 0
  have hφ_one : φ ⟨1, h1H⟩ = 0 := by
    dsimp [φ]
    split_ifs with h
    · exact absurd (congrArg Subtype.val h.choose_spec) (hbasisElem_ne_one h.choose)
    · rfl
  have hφ_basisElem : ∀ p : IRat × ℝ, φ (basisElem p) = (f (x p) - p.2) / (q p : ℝ) := by
    intro p
    dsimp [φ]
    split_ifs with h
    · have hval : (e h.choose).1 = (e p).1 := congrArg (fun z : H ↦ (z : ℝ)) h.choose_spec
      have hp_eq : h.choose = p := e.injective (Subtype.ext hval)
      rw [hp_eq]
    · exact absurd ⟨p, rfl⟩ h
  let a : ℝ →+ ℝ := (b.constr ℚ φ).toAddMonoidHom
  have ha_one : a 1 = 0 := by
    have hcon : (b.constr ℚ φ) (b ⟨1, h1H⟩) = φ ⟨1, h1H⟩ := b.constr_basis ℚ φ ⟨1, h1H⟩
    rw [hb_eq ⟨1, h1H⟩, hφ_one] at hcon
    exact hcon
  have ha_rat : ∀ r : ℚ, a (r : ℝ) = 0 := fun r ↦ by
    simpa [ha_one] using Real.addMonoidHom_ratCast_mul a r 1
  have ha_x : ∀ p : IRat × ℝ, a (x p) = f (x p) - p.2 := by
    intro p
    have ha_basis : a (basisElem p).1 = φ (basisElem p) := by
      have hcon : (b.constr ℚ φ) (b (basisElem p)) = φ (basisElem p) :=
        b.constr_basis ℚ φ (basisElem p)
      rwa [hb_eq (basisElem p)] at hcon
    have hqne : (q p : ℝ) ≠ 0 := (Rat.cast_pos.mpr (hq_pos p)).ne'
    dsimp [x]
    rw [map_add, ha_rat (mid p.1), zero_add, Real.addMonoidHom_ratCast_mul, ha_basis,
      hφ_basisElem, mul_div_cancel₀ _ hqne]
  let d : ℝ → ℝ := fun t ↦ f t - a t
  have hd_val : ∀ p : IRat × ℝ, d (x p) = p.2 := fun p ↦ by
    dsimp [d]; rw [ha_x p]; ring
  have hd_darboux : IsStronglyDarboux d := by
    rw [isStronglyDarboux_iff_forall_Ioo]
    intro α β hαβ
    refine Subset.antisymm (Set.subset_univ _) fun y _ ↦ ?_
    obtain ⟨r₁, hr₁l, hr₁r⟩ := exists_rat_btwn hαβ
    obtain ⟨r₂, hr₂l, hr₂r⟩ := exists_rat_btwn hr₁r
    let J : IRat := ⟨(r₁, r₂), Rat.cast_lt.mp hr₂l⟩
    have hxIoo : x (J, y) ∈ Set.Ioo α β := by
      have hm := hx_mem (J, y)
      exact ⟨hr₁l.trans hm.1, hm.2.trans hr₂r⟩
    exact ⟨x (J, y), hxIoo, hd_val (J, y)⟩
  exact ⟨a, d, hd_darboux, fun t ↦ by dsimp [d]; ring⟩

theorem exists_addMonoidHom_add_isStronglyDarboux_eq (f : ℝ → ℝ) :
    ∃ (a : ℝ →+ ℝ) (d : ℝ → ℝ), IsStronglyDarboux d ∧ f = a + d :=
  let ⟨a, d, hd, h⟩ := exists_addMonoidHom_add_isStronglyDarboux f
  ⟨a, d, hd, funext h⟩

theorem exists_addMonoidHom_add_isDarboux (f : ℝ → ℝ) :
    ∃ (a : ℝ →+ ℝ) (d : ℝ → ℝ), IsDarboux d ∧ ∀ x : ℝ, f x = a x + d x :=
  let ⟨a, d, hd, h⟩ := exists_addMonoidHom_add_isStronglyDarboux f
  ⟨a, d, hd.isDarboux, h⟩

/-- Consequently, every function `f : ℝ → ℝ` is the sum of a bilaterally $\mathbb{Q}$-continuous
function and a strongly Darboux function. -/
theorem exists_isBilaterallyQContinuous_add_isStronglyDarboux (f : ℝ → ℝ) :
    ∃ (a d : ℝ → ℝ), IsBilaterallyQContinuous a ∧ IsStronglyDarboux d ∧
      ∀ x : ℝ, f x = a x + d x :=
  let ⟨a, d, hd, h⟩ := exists_addMonoidHom_add_isStronglyDarboux f
  ⟨a, d, addMonoidHom_isBilaterallyQContinuous a, hd, h⟩

/-- Every sum `a + c` of an additive homomorphism `a : ℝ →+ ℝ` and a continuous function
`c : ℝ → ℝ` is bilaterally $\mathbb{Q}$-continuous. -/
theorem addMonoidHom_add_continuous_isBilaterallyQContinuous (a : ℝ →+ ℝ) {c : ℝ → ℝ}
    (hc : Continuous c) : IsBilaterallyQContinuous (a + c) :=
  (addMonoidHom_isBilaterallyQContinuous a).add (continuous_isBilaterallyQContinuous hc)

/-- Every sum `a + c` of an additive homomorphism `a : ℝ →+ ℝ` and a continuous function
`c : ℝ → ℝ` is $\mathbb{Q}$-continuous. -/
theorem addMonoidHom_add_continuous_isQContinuous (a : ℝ →+ ℝ) {c : ℝ → ℝ} (hc : Continuous c) :
    IsQContinuous (a + c) :=
  (addMonoidHom_add_continuous_isBilaterallyQContinuous a hc).isQContinuous

/-- No function outside `IsQContinuous` can be written as the sum of an additive homomorphism and a
continuous function. -/
theorem not_addMonoidHom_add_continuous_of_not_isQContinuous {f : ℝ → ℝ} (hf : ¬ IsQContinuous f) :
    ¬ ∃ (a : ℝ →+ ℝ) (c : ℝ → ℝ), Continuous c ∧ ∀ x : ℝ, f x = a x + c x := by
  rintro ⟨a, c, hc, hfac⟩
  have hfeq : f = a + c := funext hfac
  exact hf (hfeq ▸ addMonoidHom_add_continuous_isQContinuous a hc)

/-- The unit step function `unitStep` is not $\mathbb{Q}$-continuous. -/
theorem unitStep_not_isQContinuous : ¬ IsQContinuous unitStep :=
  fun h ↦ unitStep_not_continuous (continuous_of_isBaireClassOne_of_isQContinuous
    unitStep_isBaireClassOne h)

/-- `unitStep` is not the sum of an additive homomorphism and a continuous function. -/
theorem unitStep_not_addMonoidHom_add_continuous :
    ¬ ∃ (a : ℝ →+ ℝ) (c : ℝ → ℝ), Continuous c ∧ unitStep = a + c := by
  rintro ⟨a, c, hc, hfac⟩
  exact unitStep_not_isQContinuous (hfac ▸ addMonoidHom_add_continuous_isQContinuous a hc)

/-- Not every function `ℝ → ℝ` is the sum of an additive homomorphism and a continuous function. -/
theorem exists_not_addMonoidHom_add_continuous :
    ∃ f : ℝ → ℝ, ¬ ∃ (a : ℝ →+ ℝ) (c : ℝ → ℝ), Continuous c ∧ ∀ x : ℝ, f x = a x + c x :=
  ⟨unitStep, not_addMonoidHom_add_continuous_of_not_isQContinuous unitStep_not_isQContinuous⟩

theorem exists_not_addMonoidHom_add_continuous_eq :
    ∃ f : ℝ → ℝ, ¬ ∃ (a : ℝ →+ ℝ) (c : ℝ → ℝ), Continuous c ∧ f = a + c :=
  ⟨unitStep, unitStep_not_addMonoidHom_add_continuous⟩

end AdditivePlusDarboux

end Papers.arxiv_2608_16942

end
