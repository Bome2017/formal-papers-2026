module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Klazar, "The transcendence of
   $\mathrm{e}$ via formal power series", arXiv:2601.01019, https://arxiv.org/abs/2601.01019.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_01019.Defs
public import Papers.arxiv_2601_01019.PartialFractions

/-!
# Pole-Order Amplification under Differential Operators

This module formalizes the pole-order amplification proposition for rational formal power series
under differential operators $A(X) \mapsto p(X) A(X) + c X^m A'(X)$ from Martin Klazar's
*"The transcendence of $\mathrm{e}$ via formal power series"* (`arXiv:2601.01019v8`,
`SFtwoP.tex`, Section 2, Proposition `\ref{prop_oPolech}`, lines 257–274) under standard Lean
axioms, together with concrete non-degenerate witness instantiations.

## Main declarations

* `Papers.arxiv_2601_01019.poly_mul_add_pow_mul_derivative_poles`: if $p \in \mathbb{C}[X]$,
  $m \in \mathbb{N}$, $c \ne 0$, and $A \in \mathbb{C}\llbracket X \rrbracket$ is rational, then
  $p(X) A(X) + c X^m A'(X)$ admits a canonical partial fraction representation with either no poles
  or all poles of order at least $2$.
* `Papers.arxiv_2601_01019.twoPoleOrder`, `Papers.arxiv_2601_01019.twoPolePropOrder`,
  `Papers.arxiv_2601_01019.onePoleCoeff`, `Papers.arxiv_2601_01019.twoPoleCoeff`,
  `Papers.arxiv_2601_01019.twoPolePropCoeff`: pole-order and coefficient tables for concrete
  witness representations.
* `Papers.arxiv_2601_01019.geomPartialFractionRep`,
  `Papers.arxiv_2601_01019.toPowerSeries_geomPartialFractionRep`: single-pole witness
  representation for $(1 - X)^{-1}$.
* `Papers.arxiv_2601_01019.twoPolePartialFractionRep`,
  `Papers.arxiv_2601_01019.toPowerSeries_twoPolePartialFractionRep`,
  `Papers.arxiv_2601_01019.twoPolePartialFractionRep_not_all_ge_two`: two-pole witness
  representation for $(1 - X)^{-1} + 2(1 - 3X)^{-2}$ and pole-order obstruction.
* `Papers.arxiv_2601_01019.twoPolePropWitnessRep`,
  `Papers.arxiv_2601_01019.toPowerSeries_twoPolePropWitnessRep`,
  `Papers.arxiv_2601_01019.twoPole_poly_mul_add_pow_mul_derivative_poles_unique`: explicit
  witness verification of pole-order amplification and uniqueness for
  $(1 - X) A(X) - A'(X)$.

## Source correspondence

* `SFtwoP.tex` (`arXiv:2601.01019v8`, Section 2,
  Proposition `\ref{prop_oPolech}`, lines 257–274):
  * `poly_mul_add_pow_mul_derivative_poles`.

## Formalization notes

None in this module's scope.
-/

public section

namespace Papers.arxiv_2601_01019

open PowerSeries
open scoped Polynomial

/-! ### Pole-order amplification under differential operators -/

/-- Expand `(P : ℂ⟦X⟧) * invOneSubPowSeries α k` into a polynomial part plus a linear combination
of `invOneSubPowSeries α (i + 1)` for `i < k`, with top coefficient `P.eval α⁻¹`. -/
private theorem poly_mul_invOneSubPowSeries (P : ℂ[X]) {α : ℂ} (hα : α ≠ 0) {k : ℕ}
    (hk : 0 < k) :
    ∃ (polyPart : ℂ[X]) (d : ℕ → ℂ),
      d (k - 1) = P.eval α⁻¹ ∧
      (P : ℂ⟦X⟧) * invOneSubPowSeries α k =
        (polyPart : ℂ⟦X⟧) + ∑ i ∈ Finset.range k, C (d i) * invOneSubPowSeries α (i + 1) := by
  classical
  let Q : ℂ[X] := P.comp (Polynomial.C α⁻¹ * (1 - Polynomial.X))
  have hcomp_id :
      (Polynomial.C α⁻¹ * (1 - Polynomial.X)).comp (1 - Polynomial.C α * Polynomial.X) =
        Polynomial.X := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.X_comp]
    have h1 : (1 : ℂ[X]) - (1 - Polynomial.C α * Polynomial.X) = Polynomial.C α * Polynomial.X :=
      by ring
    rw [h1, ← mul_assoc, ← Polynomial.C_mul, inv_mul_cancel₀ hα, Polynomial.C_1, one_mul]
  have hP_eq : P = Q.comp (1 - Polynomial.C α * Polynomial.X) := by
    rw [Polynomial.comp_assoc, hcomp_id, Polynomial.comp_X]
  have hQ_sum :
      Q.comp (1 - Polynomial.C α * Polynomial.X) =
        ∑ s ∈ Finset.range (Q.natDegree + 1),
          Polynomial.C (Q.coeff s) * (1 - Polynomial.C α * Polynomial.X) ^ s := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    refine Finset.sum_subset ?_ fun s _ hs => ?_
    · intro s hs
      exact Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hs)))
    · simp [Polynomial.notMem_support_iff.mp hs]
  let polyPart : ℂ[X] :=
    ∑ s ∈ (Finset.range (Q.natDegree + 1)).filter (fun s => k ≤ s),
      Polynomial.C (Q.coeff s) * (1 - Polynomial.C α * Polynomial.X) ^ (s - k)
  let d : ℕ → ℂ := fun i =>
    if k - 1 - i ≤ Q.natDegree ∧ i < k then Q.coeff (k - 1 - i) else 0
  refine ⟨polyPart, d, ?_, ?_⟩
  · have hcond : k - 1 - (k - 1) ≤ Q.natDegree ∧ k - 1 < k :=
      ⟨by omega, Nat.sub_lt hk Nat.one_pos⟩
    dsimp only [d]
    rw [ite_eq_left hcond, Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero]
    simp [Q]
  · have hP_ps : (P : ℂ⟦X⟧) =
        ∑ s ∈ Finset.range (Q.natDegree + 1), C (Q.coeff s) * (1 - C α * X) ^ s := by
      change Polynomial.coeToPowerSeries.ringHom P = _
      rw [hP_eq, hQ_sum]
      simp only [map_sum, map_mul, map_pow, map_sub, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    have hpoly_ps : (polyPart : ℂ⟦X⟧) =
        ∑ s ∈ (Finset.range (Q.natDegree + 1)).filter (fun s => k ≤ s),
          C (Q.coeff s) * (1 - C α * X) ^ (s - k) := by
      change Polynomial.coeToPowerSeries.ringHom polyPart = _
      simp only [polyPart, map_sum, map_mul, map_pow, map_sub, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [hP_ps, hpoly_ps, Finset.sum_mul, ← Finset.sum_filter_add_sum_filter_not
      (Finset.range (Q.natDegree + 1)) (fun s => k ≤ s)]
    congr 1
    · refine Finset.sum_congr rfl fun s hs => ?_
      have hks : k ≤ s := (Finset.mem_filter.mp hs).2
      have hpow : (1 - C α * X) ^ s = (1 - C α * X) ^ (s - k) * (1 - C α * X) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hks]
      rw [mul_assoc, hpow, mul_assoc, one_sub_C_mul_X_pow_mul_invOneSubPowSeries α k, mul_one]
    · have hlt_eq :
          (∑ s ∈ (Finset.range (Q.natDegree + 1)).filter (fun s => ¬ k ≤ s),
            C (Q.coeff s) * ((1 - C α * X) ^ s * invOneSubPowSeries α k)) =
          ∑ s ∈ (Finset.range k).filter (fun s => s ≤ Q.natDegree),
            C (Q.coeff s) * invOneSubPowSeries α (k - s) := by
        have hfilt : (Finset.range (Q.natDegree + 1)).filter (fun s => ¬ k ≤ s) =
            (Finset.range k).filter (fun s => s ≤ Q.natDegree) := by
          ext s
          simp only [Finset.mem_filter, Finset.mem_range, not_le]
          omega
        rw [hfilt]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsk : s ≤ k := le_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)
        rw [one_sub_C_mul_X_pow_mul_invOneSubPowSeries_of_le α hsk]
      simp_rw [mul_assoc]
      rw [hlt_eq]
      have hd_eq :
          (∑ i ∈ Finset.range k, C (d i) * invOneSubPowSeries α (i + 1)) =
            ∑ i ∈ (Finset.range k).filter (fun i => k - 1 - i ≤ Q.natDegree),
              C (Q.coeff (k - 1 - i)) * invOneSubPowSeries α (i + 1) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range k)
          (fun i => k - 1 - i ≤ Q.natDegree)]
        have hzero :
            (∑ i ∈ (Finset.range k).filter (fun i => ¬ k - 1 - i ≤ Q.natDegree),
              C (d i) * invOneSubPowSeries α (i + 1)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hnot : ¬ (k - 1 - i ≤ Q.natDegree ∧ i < k) :=
            fun h => (Finset.mem_filter.mp hi).2 h.1
          dsimp only [d]
          rw [ite_eq_right hnot, map_zero, zero_mul]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hdeg : k - 1 - i ≤ Q.natDegree := (Finset.mem_filter.mp hi).2
        dsimp only [d]
        rw [ite_eq_left ⟨hdeg, hik⟩]
      rw [hd_eq]
      refine (Finset.sum_nbij (fun i => k - 1 - i) ?_ ?_ ?_ ?_).symm
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
        exact ⟨by omega, hi.2⟩
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : i₁ < k := Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1
        have h2 : i₂ < k := Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1
        dsimp only at h
        omega
      · intro s hs
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hs
        refine ⟨k - 1 - s, ?_, by dsimp only; omega⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by rw [show k - 1 - (k - 1 - s) = s by omega]; exact hs.2⟩
      · intro i hi
        have hik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        rw [show k - (k - 1 - i) = i + 1 by omega]

/-- Single-pole contribution to `p(X) A(X) + c X^m A'(X)`, showing that the order increases by `1`
with nonzero top coefficient. -/
private theorem single_pole_amp (p : ℂ[X]) (m : ℕ) {c : ℂ} (hc : c ≠ 0)
    (pfA : PartialFractionRep) (j : Fin pfA.numPoles) :
    ∃ (polyPart : ℂ[X]) (d : ℕ → ℂ),
      d (pfA.poleOrder j) ≠ 0 ∧
      (p : ℂ⟦X⟧) * (∑ i : Fin (pfA.poleOrder j),
          C (pfA.coeff j i) * invOneSubPowSeries (pfA.poleInv j) (i.1 + 1)) +
        C c * X ^ m * d⁄dX (∑ i : Fin (pfA.poleOrder j),
          C (pfA.coeff j i) * invOneSubPowSeries (pfA.poleInv j) (i.1 + 1)) =
        (polyPart : ℂ⟦X⟧) +
          ∑ s ∈ Finset.range (pfA.poleOrder j + 1),
            C (d s) * invOneSubPowSeries (pfA.poleInv j) (s + 1) := by
  classical
  set α := pfA.poleInv j
  set mj := pfA.poleOrder j
  have hα : α ≠ 0 := pfA.poleInv_ne_zero j
  have hmj : 0 < mj := pfA.poleOrder_pos j
  have h1 : ∀ i : Fin mj, ∃ (P₁ : ℂ[X]) (d₁ : ℕ → ℂ),
      (p : ℂ⟦X⟧) * invOneSubPowSeries α (i.1 + 1) =
        (P₁ : ℂ⟦X⟧) + ∑ s ∈ Finset.range (i.1 + 1), C (d₁ s) * invOneSubPowSeries α (s + 1) := by
    intro i
    obtain ⟨P₁, d₁, _, h⟩ := poly_mul_invOneSubPowSeries p hα (Nat.succ_pos i.1)
    exact ⟨P₁, d₁, h⟩
  choose P₁ d₁ hP₁ using h1
  let Q₂ : ℂ[X] := Polynomial.C c * Polynomial.X ^ m
  have h2 : ∀ i : Fin mj, ∃ (P₂ : ℂ[X]) (d₂ : ℕ → ℂ),
      d₂ (i.1 + 1) = c * (α⁻¹) ^ m ∧
      (Q₂ : ℂ⟦X⟧) * invOneSubPowSeries α (i.1 + 2) =
        (P₂ : ℂ⟦X⟧) + ∑ s ∈ Finset.range (i.1 + 2), C (d₂ s) * invOneSubPowSeries α (s + 1) := by
    intro i
    obtain ⟨P₂, d₂, htop, h⟩ := poly_mul_invOneSubPowSeries Q₂ hα (Nat.succ_pos (i.1 + 1))
    refine ⟨P₂, d₂, ?_, h⟩
    simpa [Q₂] using htop
  choose P₂ d₂ htop₂ hP₂ using h2
  let d₁' : Fin mj → ℕ → ℂ := fun i s => if s < i.1 + 1 then d₁ i s else 0
  let d₂' : Fin mj → ℕ → ℂ := fun i s => if s < i.1 + 2 then d₂ i s else 0
  let polyPart : ℂ[X] :=
    ∑ i : Fin mj, (Polynomial.C (pfA.coeff j i) * P₁ i +
      Polynomial.C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) * P₂ i)
  let d : ℕ → ℂ := fun s =>
    ∑ i : Fin mj, (pfA.coeff j i * d₁' i s + pfA.coeff j i * (i.1 + 1 : ℕ) * α * d₂' i s)
  refine ⟨polyPart, d, ?_, ?_⟩
  · have hm_lt : mj - 1 < mj := Nat.sub_lt hmj Nat.one_pos
    let i_top : Fin mj := ⟨mj - 1, hm_lt⟩
    have hi_top_succ : i_top.1 + 1 = mj := Nat.sub_add_cancel hmj
    have hd_eval : d mj =
        pfA.coeff j i_top * (mj : ℂ) * α * (c * (α⁻¹) ^ m) := by
      dsimp only [d]
      rw [Finset.sum_eq_single i_top]
      · have hd1_zero : d₁' i_top mj = 0 := by
          dsimp only [d₁']
          rw [ite_eq_right (by omega)]
        have hd2_val : d₂' i_top mj = c * (α⁻¹) ^ m := by
          dsimp only [d₂']
          rw [ite_eq_left (by omega)]
          simpa [hi_top_succ] using htop₂ i_top
        have hi_topC : ((i_top.1 + 1 : ℕ) : ℂ) = (mj : ℂ) := by
          exact_mod_cast hi_top_succ
        rw [hd1_zero, hd2_val, mul_zero, zero_add, hi_topC]
      · intro i _ hne
        have hilt : i.1 + 1 < mj := by
          have : i.1 ≠ mj - 1 := fun h => hne (Fin.ext h)
          omega
        have hd1_zero : d₁' i mj = 0 := by
          dsimp only [d₁']
          rw [ite_eq_right (by omega)]
        have hd2_zero : d₂' i mj = 0 := by
          dsimp only [d₂']
          rw [ite_eq_right (by omega)]
        rw [hd1_zero, hd2_zero, mul_zero, mul_zero, add_zero]
      · intro hnot
        exact absurd (Finset.mem_univ i_top) hnot
    rw [hd_eval]
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) hα)
      (mul_ne_zero hc (pow_ne_zero m (inv_ne_zero hα)))
    · exact pfA.topCoeff_ne_zero j hmj
    · exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hmj)
  · have hderiv_sum :
        d⁄dX (∑ i : Fin mj, C (pfA.coeff j i) * invOneSubPowSeries α (i.1 + 1)) =
          ∑ i : Fin mj, C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) *
            invOneSubPowSeries α (i.1 + 2) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero, add_zero,
        derivative_invOneSubPowSeries, Algebra.smul_def, PowerSeries.algebraMap_apply]
      dsimp
      rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    have hQ₂_ps : C c * X ^ m = (Q₂ : ℂ⟦X⟧) := by
      simp only [Q₂]
      push_cast
      rfl
    rw [hderiv_sum, hQ₂_ps, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hterm_eq : ∀ i : Fin mj,
        (p : ℂ⟦X⟧) * (C (pfA.coeff j i) * invOneSubPowSeries α (i.1 + 1)) +
          (Q₂ : ℂ⟦X⟧) * (C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) *
            invOneSubPowSeries α (i.1 + 2)) =
          ((Polynomial.C (pfA.coeff j i) * P₁ i +
            Polynomial.C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) * P₂ i : ℂ[X]) : ℂ⟦X⟧) +
          ∑ s ∈ Finset.range (mj + 1),
            C (pfA.coeff j i * d₁' i s + pfA.coeff j i * (i.1 + 1 : ℕ) * α * d₂' i s) *
              invOneSubPowSeries α (s + 1) := by
      intro i
      have hs₁ :
          (∑ s ∈ Finset.range (i.1 + 1), C (d₁ i s) * invOneSubPowSeries α (s + 1)) =
            ∑ s ∈ Finset.range (mj + 1), C (d₁' i s) * invOneSubPowSeries α (s + 1) := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : i.1 + 1 ≤ mj + 1))]
        · refine Finset.sum_congr rfl fun s hs => ?_
          dsimp only [d₁']
          rw [ite_eq_left (Finset.mem_range.mp hs)]
        · intro s _ hns
          dsimp only [d₁']
          rw [ite_eq_right (fun hs => hns (Finset.mem_range.mpr hs)), map_zero, zero_mul]
      have hs₂ :
          (∑ s ∈ Finset.range (i.1 + 2), C (d₂ i s) * invOneSubPowSeries α (s + 1)) =
            ∑ s ∈ Finset.range (mj + 1), C (d₂' i s) * invOneSubPowSeries α (s + 1) := by
        rw [← Finset.sum_subset (Finset.range_mono (by omega : i.1 + 2 ≤ mj + 1))]
        · refine Finset.sum_congr rfl fun s hs => ?_
          dsimp only [d₂']
          rw [ite_eq_left (Finset.mem_range.mp hs)]
        · intro s _ hns
          dsimp only [d₂']
          rw [ite_eq_right (fun hs => hns (Finset.mem_range.mpr hs)), map_zero, zero_mul]
      have hpoly_i :
          C (pfA.coeff j i) * (P₁ i : ℂ⟦X⟧) +
              C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) * (P₂ i : ℂ⟦X⟧) =
            ((Polynomial.C (pfA.coeff j i) * P₁ i +
              Polynomial.C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) * P₂ i : ℂ[X]) : ℂ⟦X⟧) := by
        push_cast
        rfl
      calc
        (p : ℂ⟦X⟧) * (C (pfA.coeff j i) * invOneSubPowSeries α (i.1 + 1)) +
            (Q₂ : ℂ⟦X⟧) * (C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) *
              invOneSubPowSeries α (i.1 + 2))
          = C (pfA.coeff j i) * ((p : ℂ⟦X⟧) * invOneSubPowSeries α (i.1 + 1)) +
              C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) *
                ((Q₂ : ℂ⟦X⟧) * invOneSubPowSeries α (i.1 + 2)) := by ring
        _ = C (pfA.coeff j i) * ((P₁ i : ℂ⟦X⟧) +
                ∑ s ∈ Finset.range (mj + 1), C (d₁' i s) * invOneSubPowSeries α (s + 1)) +
              C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) * ((P₂ i : ℂ⟦X⟧) +
                ∑ s ∈ Finset.range (mj + 1), C (d₂' i s) * invOneSubPowSeries α (s + 1)) := by
            rw [hP₁ i, hP₂ i, hs₁, hs₂]
        _ = (C (pfA.coeff j i) * (P₁ i : ℂ⟦X⟧) +
              C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) * (P₂ i : ℂ⟦X⟧)) +
            ∑ s ∈ Finset.range (mj + 1),
              (C (pfA.coeff j i) * (C (d₁' i s) * invOneSubPowSeries α (s + 1)) +
                C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) *
                  (C (d₂' i s) * invOneSubPowSeries α (s + 1))) := by
            rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, add_add_add_comm,
              ← Finset.sum_add_distrib]
        _ = ((Polynomial.C (pfA.coeff j i) * P₁ i +
              Polynomial.C (pfA.coeff j i * (i.1 + 1 : ℕ) * α) * P₂ i : ℂ[X]) : ℂ⟦X⟧) +
            ∑ s ∈ Finset.range (mj + 1),
              C (pfA.coeff j i * d₁' i s + pfA.coeff j i * (i.1 + 1 : ℕ) * α * d₂' i s) *
                invOneSubPowSeries α (s + 1) := by
            rw [hpoly_i]
            congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, ← add_mul, ← map_add]
    rw [Finset.sum_congr rfl fun i _ => hterm_eq i, Finset.sum_add_distrib]
    congr 1
    · change _ = Polynomial.coeToPowerSeries.ringHom polyPart
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [d, map_sum, Finset.sum_mul]

/-- If `p ∈ ℂ[X]`, `m ∈ ℕ`, `c ∈ ℂˣ`, and `A ∈ ℂ⟦X⟧` is rational, then `p(X) A(X) + c X^m A'(X)`
either has no poles or has all poles of order at least `2`. -/
theorem poly_mul_add_pow_mul_derivative_poles (p : ℂ[X]) (m : ℕ) {c : ℂ} (hc : c ≠ 0)
    {A : ℂ⟦X⟧} (hA : A.IsRational) :
    ∃ pf : PartialFractionRep,
      pf.toPowerSeries = (p : ℂ⟦X⟧) * A + C c * X ^ m * d⁄dX A ∧
        (pf.numPoles = 0 ∨ ∀ j, 2 ≤ pf.poleOrder j) := by
  classical
  obtain ⟨pfA, rfl⟩ := exists_partialFraction_of_isRational hA
  have hamp : ∀ j : Fin pfA.numPoles, ∃ (polyJ : ℂ[X]) (dJ : ℕ → ℂ),
      dJ (pfA.poleOrder j) ≠ 0 ∧
      (p : ℂ⟦X⟧) * (∑ i : Fin (pfA.poleOrder j),
          C (pfA.coeff j i) * invOneSubPowSeries (pfA.poleInv j) (i.1 + 1)) +
        C c * X ^ m * d⁄dX (∑ i : Fin (pfA.poleOrder j),
          C (pfA.coeff j i) * invOneSubPowSeries (pfA.poleInv j) (i.1 + 1)) =
        (polyJ : ℂ⟦X⟧) +
          ∑ s ∈ Finset.range (pfA.poleOrder j + 1),
            C (dJ s) * invOneSubPowSeries (pfA.poleInv j) (s + 1) :=
    fun j => single_pole_amp p m hc pfA j
  choose polyJ dJ htopJ hsumJ using hamp
  let Rpoly : ℂ[X] :=
    p * pfA.polyPart + Polynomial.C c * Polynomial.X ^ m * Polynomial.derivative pfA.polyPart +
      ∑ j : Fin pfA.numPoles, polyJ j
  refine ⟨{
    polyPart := Rpoly
    numPoles := pfA.numPoles
    poleInv := pfA.poleInv
    poleOrder := fun j => pfA.poleOrder j + 1
    coeff := fun j s => dJ j s.1
    poleInv_ne_zero := pfA.poleInv_ne_zero
    poleInv_injective := pfA.poleInv_injective
    poleOrder_pos := fun j => Nat.succ_pos _
    topCoeff_ne_zero := fun j _ => by
      simpa using htopJ j
  }, ?_, Or.inr fun j => Nat.succ_le_succ (pfA.poleOrder_pos j)⟩
  rw [PartialFractionRep.toPowerSeries_def, PartialFractionRep.toPowerSeries_def]
  rw [mul_add, map_add, mul_add, PowerSeries.derivative_coe]
  have hpoly0 :
      (p : ℂ⟦X⟧) * (pfA.polyPart : ℂ⟦X⟧) +
          C c * X ^ m * (Polynomial.derivative pfA.polyPart : ℂ⟦X⟧) =
        ((p * pfA.polyPart + Polynomial.C c * Polynomial.X ^ m *
          Polynomial.derivative pfA.polyPart : ℂ[X]) : ℂ⟦X⟧) := by
    push_cast
    rfl
  calc
    ((Rpoly : ℂ⟦X⟧)) + ∑ j : Fin pfA.numPoles, ∑ s : Fin (pfA.poleOrder j + 1),
        C (dJ j s.1) * invOneSubPowSeries (pfA.poleInv j) (s.1 + 1)
      = ((p * pfA.polyPart +
          Polynomial.C c * Polynomial.X ^ m *
            Polynomial.derivative pfA.polyPart : ℂ[X]) : ℂ⟦X⟧) +
          ∑ j : Fin pfA.numPoles, ((polyJ j : ℂ⟦X⟧) +
            ∑ s ∈ Finset.range (pfA.poleOrder j + 1),
              C (dJ j s) * invOneSubPowSeries (pfA.poleInv j) (s + 1)) := by
        dsimp only [Rpoly]
        rw [Polynomial.coe_add, add_assoc]
        congr 1
        change Polynomial.coeToPowerSeries.ringHom (∑ j : Fin pfA.numPoles, polyJ j) + _ = _
        rw [map_sum, Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        exact Fin.sum_univ_eq_sum_range (fun s =>
          C (dJ j s) * invOneSubPowSeries (pfA.poleInv j) (s + 1)) (pfA.poleOrder j + 1)
    _ = ((p * pfA.polyPart +
          Polynomial.C c * Polynomial.X ^ m *
            Polynomial.derivative pfA.polyPart : ℂ[X]) : ℂ⟦X⟧) +
          ∑ j : Fin pfA.numPoles,
            ((p : ℂ⟦X⟧) * (∑ i : Fin (pfA.poleOrder j),
              C (pfA.coeff j i) * invOneSubPowSeries (pfA.poleInv j) (i.1 + 1)) +
            C c * X ^ m * d⁄dX (∑ i : Fin (pfA.poleOrder j),
              C (pfA.coeff j i) * invOneSubPowSeries (pfA.poleInv j) (i.1 + 1))) := by
        congr 1
        exact Finset.sum_congr rfl fun j _ => (hsumJ j).symm
    _ = (p : ℂ⟦X⟧) * (pfA.polyPart : ℂ⟦X⟧) +
          (p : ℂ⟦X⟧) * ∑ j : Fin pfA.numPoles, ∑ i : Fin (pfA.poleOrder j),
            C (pfA.coeff j i) * invOneSubPowSeries (pfA.poleInv j) (i.1 + 1) +
          (C c * X ^ m * (Polynomial.derivative pfA.polyPart : ℂ⟦X⟧) +
          C c * X ^ m * d⁄dX (∑ j : Fin pfA.numPoles, ∑ i : Fin (pfA.poleOrder j),
            C (pfA.coeff j i) * invOneSubPowSeries (pfA.poleInv j) (i.1 + 1))) := by
        rw [← hpoly0, Finset.sum_add_distrib, ← Finset.mul_sum, map_sum, ← Finset.mul_sum]
        ring

/-! ### Non-degenerate witness instantiations -/

/-- Pole orders for `twoPolePartialFractionRep`. -/
abbrev twoPoleOrder : Fin 2 → ℕ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 2

/-- Pole orders for `twoPolePropWitnessRep`. -/
abbrev twoPolePropOrder : Fin 2 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3

/-- Coefficient table for the single-pole witness `geomPartialFractionRep`. -/
noncomputable def onePoleCoeff : (j : Fin 1) → Fin 1 → ℂ
  | ⟨0, _⟩, _ => 1

/-- Coefficient table for the two-pole witness `twoPolePartialFractionRep`. -/
noncomputable def twoPoleCoeff : (j : Fin 2) → Fin (twoPoleOrder j) → ℂ
  | ⟨0, _⟩, _ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨1, _⟩, ⟨1, _⟩ => 2

/-- Coefficient table for the amplified two-pole witness `twoPolePropWitnessRep`. -/
noncomputable def twoPolePropCoeff : (j : Fin 2) → Fin (twoPolePropOrder j) → ℂ
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => 2 / 3
  | ⟨1, _⟩, ⟨1, _⟩ => 4 / 3
  | ⟨1, _⟩, ⟨2, _⟩ => -12

/-- Single-pole witness instantiation of `PartialFractionRep` for `(1 - X)⁻¹`. -/
@[reducible] noncomputable def geomPartialFractionRep : PartialFractionRep where
  polyPart := 0
  numPoles := 1
  poleInv := ![1]
  poleOrder := fun _ => 1
  coeff := onePoleCoeff
  poleInv_ne_zero := fun j => by fin_cases j; norm_num
  poleInv_injective := fun j₁ j₂ _ => by fin_cases j₁; fin_cases j₂; rfl
  poleOrder_pos := fun _ => Nat.one_pos
  topCoeff_ne_zero := fun j _ => by fin_cases j; exact one_ne_zero

/-- `geomPartialFractionRep` represents `(1 - X : ℂ⟦X⟧)⁻¹`. -/
theorem toPowerSeries_geomPartialFractionRep :
    geomPartialFractionRep.toPowerSeries = (1 - X : ℂ⟦X⟧)⁻¹ := by
  rw [PartialFractionRep.toPowerSeries_def, Fin.sum_univ_one, Fin.sum_univ_one]
  change ((0 : ℂ[X]) : ℂ⟦X⟧) + C (1 : ℂ) * invOneSubPowSeries 1 1 = (1 - X : ℂ⟦X⟧)⁻¹
  rw [Polynomial.coe_zero, zero_add, map_one, one_mul, invOneSubPowSeries_eq_inv_pow, pow_one,
    map_one, one_mul]

/-- Two-pole witness instantiation of `PartialFractionRep` for
`(1 - X)⁻¹ + C 2 * (1 - C 3 * X)⁻¹ ^ 2`, having poles at `1` (order `1`) and `1/3` (order `2`). -/
@[reducible] noncomputable def twoPolePartialFractionRep : PartialFractionRep where
  polyPart := 0
  numPoles := 2
  poleInv := ![1, 3]
  poleOrder := twoPoleOrder
  coeff := twoPoleCoeff
  poleInv_ne_zero := fun j => by fin_cases j <;> norm_num
  poleInv_injective := fun j₁ j₂ h => by fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  poleOrder_pos := fun j => by fin_cases j <;> decide
  topCoeff_ne_zero := fun j _ => by
    fin_cases j
    · exact one_ne_zero
    · exact two_ne_zero

private theorem twoPolePartialFractionRep_eq_atoms :
    twoPolePartialFractionRep.toPowerSeries =
      invOneSubPowSeries 1 1 + C 2 * invOneSubPowSeries 3 2 := by
  rw [PartialFractionRep.toPowerSeries_def, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_two]
  change ((0 : ℂ[X]) : ℂ⟦X⟧) +
    (C (1 : ℂ) * invOneSubPowSeries 1 1 +
      (C (0 : ℂ) * invOneSubPowSeries 3 1 + C (2 : ℂ) * invOneSubPowSeries 3 2)) =
    invOneSubPowSeries 1 1 + C 2 * invOneSubPowSeries 3 2
  rw [Polynomial.coe_zero, zero_add, map_one, one_mul, map_zero, zero_mul, zero_add]

/-- `twoPolePartialFractionRep` evaluates to
`(1 - X : ℂ⟦X⟧)⁻¹ + C 2 * ((1 - C 3 * X : ℂ⟦X⟧)⁻¹) ^ 2`. -/
theorem toPowerSeries_twoPolePartialFractionRep :
    twoPolePartialFractionRep.toPowerSeries =
      (1 - X : ℂ⟦X⟧)⁻¹ + C 2 * ((1 - C 3 * X : ℂ⟦X⟧)⁻¹) ^ 2 := by
  rw [twoPolePartialFractionRep_eq_atoms, invOneSubPowSeries_eq_inv_pow,
    invOneSubPowSeries_eq_inv_pow, pow_one, map_one, one_mul]

/-- Because `twoPolePartialFractionRep` has a pole of order `1` at `1`, no partial fraction
representation of `(1 - X)⁻¹ + C 2 * (1 - C 3 * X)⁻¹ ^ 2` can have zero poles or all poles of
order at least `2`. -/
theorem twoPolePartialFractionRep_not_all_ge_two {pf : PartialFractionRep}
    (h : twoPolePartialFractionRep.toPowerSeries = pf.toPowerSeries) :
    ¬ (pf.numPoles = 0 ∨ ∀ j, 2 ≤ pf.poleOrder j) :=
  not_all_poles_ge_two_of_pole_order_one h ⟨⟨0, by decide⟩, rfl⟩

/-- Explicit `PartialFractionRep` witness for
`(1 - X) * A - A' = 1 - (1 - X)⁻² + (2/3)(1 - 3X)⁻¹ + (4/3)(1 - 3X)⁻² - 12(1 - 3X)⁻³`
where `A = (1 - X)⁻¹ + 2(1 - 3X)⁻²`, illustrating pole orders `2` and `3` (both `≥ 2`). -/
@[reducible] noncomputable def twoPolePropWitnessRep : PartialFractionRep where
  polyPart := 1
  numPoles := 2
  poleInv := ![1, 3]
  poleOrder := twoPolePropOrder
  coeff := twoPolePropCoeff
  poleInv_ne_zero := fun j => by fin_cases j <;> norm_num
  poleInv_injective := fun j₁ j₂ h => by fin_cases j₁ <;> fin_cases j₂ <;> simp_all
  poleOrder_pos := fun j => by fin_cases j <;> decide
  topCoeff_ne_zero := fun j _ => by
    fin_cases j <;> exact neg_ne_zero.mpr (by norm_num)

/-- Verification that `twoPolePropWitnessRep` equals
`(1 - X) * A + (-1) * X^0 * A'` for `A = twoPolePartialFractionRep.toPowerSeries`. -/
theorem toPowerSeries_twoPolePropWitnessRep :
    twoPolePropWitnessRep.toPowerSeries =
      ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * twoPolePartialFractionRep.toPowerSeries +
        C (-1) * X ^ 0 * d⁄dX twoPolePartialFractionRep.toPowerSeries := by
  have hA := twoPolePartialFractionRep_eq_atoms
  have hdA : d⁄dX twoPolePartialFractionRep.toPowerSeries =
      invOneSubPowSeries 1 2 + C 12 * invOneSubPowSeries 3 3 := by
    rw [hA, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, derivative_C, mul_zero,
      add_zero, derivative_invOneSubPowSeries, derivative_invOneSubPowSeries,
      Algebra.smul_def, Algebra.smul_def, PowerSeries.algebraMap_apply,
      PowerSeries.algebraMap_apply]
    dsimp
    simp only [Nat.cast_one, map_one, one_mul]
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    norm_num
  have h1 : ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * invOneSubPowSeries 1 1 = 1 :=
    by simpa using one_sub_C_mul_X_pow_mul_invOneSubPowSeries 1 1
  have h2 : ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * invOneSubPowSeries 3 2 =
      C (2 / 3) * invOneSubPowSeries 3 2 + C (1 / 3) * invOneSubPowSeries 3 1 := by
    have hsplit : ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) =
        C (2 / 3) * 1 + C (1 / 3) * (1 - C 3 * X) := by
      push_cast
      rw [mul_sub, mul_one, ← mul_assoc, ← map_mul]
      norm_num
      rw [← add_sub_assoc, ← map_add]
      norm_num
    rw [hsplit, add_mul, mul_one, mul_assoc]
    have hstep := one_sub_C_mul_X_pow_mul_invOneSubPowSeries_of_le 3 (by decide : 1 ≤ 2)
    rw [pow_one, show 2 - 1 = 1 from rfl] at hstep
    rw [hstep]
  have hW : twoPolePropWitnessRep.toPowerSeries =
      1 - invOneSubPowSeries 1 2 + C (2 / 3) * invOneSubPowSeries 3 1 +
        C (4 / 3) * invOneSubPowSeries 3 2 - C 12 * invOneSubPowSeries 3 3 := by
    rw [PartialFractionRep.toPowerSeries_def, Fin.sum_univ_two, Fin.sum_univ_two,
      Fin.sum_univ_three]
    change ((1 : ℂ[X]) : ℂ⟦X⟧) +
      ((C (0 : ℂ) * invOneSubPowSeries 1 1 + C (-1 : ℂ) * invOneSubPowSeries 1 2) +
      ((C (2 / 3 : ℂ) * invOneSubPowSeries 3 1 + C (4 / 3 : ℂ) * invOneSubPowSeries 3 2) +
        C (-12 : ℂ) * invOneSubPowSeries 3 3)) = _
    rw [Polynomial.coe_one, map_zero, zero_mul, zero_add, map_neg, map_one, neg_mul, one_mul,
      map_neg, neg_mul]
    ring
  rw [hW, hdA, hA, mul_add, mul_left_comm ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) (C 2), h1, h2]
  simp only [pow_zero, mul_one, map_neg, map_one, neg_mul, one_mul]
  rw [mul_add, ← mul_assoc (C 2), ← mul_assoc (C 2), ← map_mul, ← map_mul]
  norm_num
  ring

/-- Concrete verification of `poly_mul_add_pow_mul_derivative_poles` on `twoPolePartialFractionRep`
with `p(X) = 1 - X`, `m = 0`, `c = -1`, confirming by uniqueness that any partial fraction
representation has pole set `{1, 3}` and pole orders `2` and `3`. -/
theorem twoPole_poly_mul_add_pow_mul_derivative_poles_unique :
    ∃ pf : PartialFractionRep,
      pf.toPowerSeries =
        ((1 - Polynomial.X : ℂ[X]) : ℂ⟦X⟧) * twoPolePartialFractionRep.toPowerSeries +
          C (-1) * X ^ 0 * d⁄dX twoPolePartialFractionRep.toPowerSeries ∧
        Set.range pf.poleInv = {1, 3} ∧
        (∀ j, 2 ≤ pf.poleOrder j) := by
  obtain ⟨pf, hpf, hord⟩ := poly_mul_add_pow_mul_derivative_poles
    (1 - Polynomial.X) 0 (c := -1) (by norm_num)
    twoPolePartialFractionRep.isRational_toPowerSeries
  obtain ⟨_, hrange, _, _⟩ :=
    partialFraction_unique (hpf.trans toPowerSeries_twoPolePropWitnessRep.symm)
  refine ⟨pf, hpf, ?_, ?_⟩
  · rw [hrange]
    ext z
    simp [twoPolePropWitnessRep]
    tauto
  · rcases hord with h0 | hge2
    · exfalso
      have hmem : (1 : ℂ) ∈ Set.range twoPolePropWitnessRep.poleInv :=
        ⟨⟨0, by decide⟩, rfl⟩
      rw [← hrange] at hmem
      obtain ⟨j, _⟩ := hmem
      exact Fin.elim0 (Fin.cast h0 j)
    · exact hge2

end Papers.arxiv_2601_01019
