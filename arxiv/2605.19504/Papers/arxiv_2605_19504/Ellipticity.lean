module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakob Deutsch, Samuele Riccò, "A regularity
   result for $BV^{\mathcal{A}}(Ω)$", arXiv:2605.19504, https://arxiv.org/abs/2605.19504.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_19504.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Order.Compact

/-!
# Ellipticity Equivalences and the Algebraic Mixing Implication

This module formalizes Section 2 results on $\mathbb{R}$- and $\mathbb{C}$-ellipticity from
Deutsch–Riccò (`arXiv:2605.19504`):

- Quantitative lower-bound characterization of $\mathbb{R}$- and $\mathbb{C}$-ellipticity
  (Definition 2.2) for both `HomogeneousPDO` and `FirstOrderPDO`.
- Lemma 2.4 (`lmm:ellipticities`): $\mathbb{C}$-ellipticity implies $\mathbb{R}$-ellipticity for
  arbitrary order, and for first-order operators $\mathbb{R}$-ellipticity together with the
  algebraic mixing condition implies $\mathbb{C}$-ellipticity.
- Remark 2.5 (both converses): the Cauchy–Riemann operator on $\mathbb{R}^2$ is
  $\mathbb{R}$-elliptic but not $\mathbb{C}$-elliptic, and the trace-free symmetric gradient
  $\mathcal{E}^D$ on $\mathbb{R}^3$ is $\mathbb{C}$-elliptic but fails the algebraic mixing
  condition.

All proofs rely solely on standard Lean axioms.
-/

public section

noncomputable section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2605_19504

/-! ### Continuity and Scaling Helpers -/

private lemma exists_positive_min_on_spheres {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [Nontrivial Y]
    [NormedAddCommGroup Z]
    {f : X × Y → Z} (hf : Continuous f)
    (hnonvan : ∀ ξ : X, ξ ≠ 0 → ∀ v : Y, f (ξ, v) = 0 → v = 0) :
    ∃ (ξ₀ : X) (v₀ : Y), ξ₀ ∈ sphere (0 : X) 1 ∧ v₀ ∈ sphere (0 : Y) 1 ∧
      0 < ‖f (ξ₀, v₀)‖ ∧ ∀ ξ ∈ sphere (0 : X) 1, ∀ v ∈ sphere (0 : Y) 1,
        ‖f (ξ₀, v₀)‖ ≤ ‖f (ξ, v)‖ := by
  let S : Set (X × Y) := sphere (0 : X) 1 ×ˢ sphere (0 : Y) 1
  have hScomp : IsCompact S := (isCompact_sphere 0 1).prod (isCompact_sphere 0 1)
  have hSne : S.Nonempty :=
    (NormedSpace.sphere_nonempty.mpr zero_le_one).prod
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
  obtain ⟨⟨ξ₀, v₀⟩, ⟨hξ₀, hv₀⟩, hmin⟩ := hScomp.exists_isMinOn hSne hf.norm.continuousOn
  have hξ₀_ne : ξ₀ ≠ 0 := by
    intro h; rw [mem_sphere_zero_iff_norm, h, norm_zero] at hξ₀; norm_num at hξ₀
  have hv₀_ne : v₀ ≠ 0 := by
    intro h; rw [mem_sphere_zero_iff_norm, h, norm_zero] at hv₀; norm_num at hv₀
  have hCpos : 0 < ‖f (ξ₀, v₀)‖ := norm_pos_iff.mpr fun h => hv₀_ne (hnonvan ξ₀ hξ₀_ne v₀ h)
  exact ⟨ξ₀, v₀, hξ₀, hv₀, hCpos, fun ξ hξ v hv => hmin ⟨hξ, hv⟩⟩

namespace HomogeneousPDO

variable {n k : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private lemma continuous_realSymbol_eval (A : HomogeneousPDO n k V W) :
    Continuous (fun p : EuclideanSpace ℝ (Fin n) × V => A.realSymbol p.1 p.2) := by
  have h : (fun p : EuclideanSpace ℝ (Fin n) × V => A.realSymbol p.1 p.2) =
      fun p => ∑ α : MultiIndex n k,
        (∏ i : Fin n, (p.1 i) ^ (α.1 i)) • A.coeff α p.2 := by
    funext p
    simp [HomogeneousPDO.realSymbol_apply, multiIndexPow_def]
  rw [h]
  have hcoord : ∀ i : Fin n, Continuous (fun p : EuclideanSpace ℝ (Fin n) × V => p.1 i) :=
    fun i => (EuclideanSpace.proj i).continuous.comp continuous_fst
  have hterm : ∀ α : MultiIndex n k,
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × V =>
        (∏ i : Fin n, (p.1 i) ^ (α.1 i)) • A.coeff α p.2) := by
    intro α
    refine Continuous.smul ?_ ((A.coeff α).continuous.comp continuous_snd)
    have hprod : ∀ s : Finset (Fin n),
        Continuous (fun p : EuclideanSpace ℝ (Fin n) × V => ∏ i ∈ s, (p.1 i) ^ (α.1 i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using continuous_const
      | @insert i s hi hs =>
        have h' : Continuous (fun p : EuclideanSpace ℝ (Fin n) × V =>
            (p.1 i) ^ (α.1 i) * ∏ j ∈ s, (p.1 j) ^ (α.1 j)) := ((hcoord i).pow (α.1 i)).mul hs
        simpa only [Finset.prod_insert hi] using h'
    exact hprod Finset.univ
  have hsum : ∀ s : Finset (MultiIndex n k),
      Continuous (fun p : EuclideanSpace ℝ (Fin n) × V =>
        ∑ α ∈ s, (∏ i : Fin n, (p.1 i) ^ (α.1 i)) • A.coeff α p.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert α s hα hs =>
      have h' : Continuous (fun p : EuclideanSpace ℝ (Fin n) × V =>
          (∏ i : Fin n, (p.1 i) ^ (α.1 i)) • A.coeff α p.2 +
            ∑ β ∈ s, (∏ i : Fin n, (p.1 i) ^ (β.1 i)) • A.coeff β p.2) :=
        (hterm α).add hs
      simpa only [Finset.sum_insert hα] using h'
  exact hsum Finset.univ

private lemma continuous_complexSymbol_eval (A : HomogeneousPDO n k V W) :
    Continuous (fun p : EuclideanSpace ℂ (Fin n) × TauCeti.Complexification V =>
      A.complexSymbol p.1 p.2) := by
  have h : (fun p : EuclideanSpace ℂ (Fin n) × TauCeti.Complexification V =>
      A.complexSymbol p.1 p.2) =
      fun p => ∑ α : MultiIndex n k,
        (∏ i : Fin n, (p.1 i) ^ (α.1 i)) • (A.coeff α).complexify p.2 := by
    funext p
    simp [HomogeneousPDO.complexSymbol_apply, multiIndexPow_def]
  rw [h]
  have hcoord : ∀ i : Fin n, Continuous (fun p : EuclideanSpace ℂ (Fin n) ×
      TauCeti.Complexification V => p.1 i) :=
    fun i => (EuclideanSpace.proj i).continuous.comp continuous_fst
  have hterm : ∀ α : MultiIndex n k,
      Continuous (fun p : EuclideanSpace ℂ (Fin n) × TauCeti.Complexification V =>
        (∏ i : Fin n, (p.1 i) ^ (α.1 i)) • (A.coeff α).complexify p.2) := by
    intro α
    have hprod : ∀ s : Finset (Fin n),
        Continuous (fun p : EuclideanSpace ℂ (Fin n) × TauCeti.Complexification V =>
          ∏ i ∈ s, (p.1 i) ^ (α.1 i)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.prod_empty] using continuous_const
      | @insert i s hi hs =>
        have h' : Continuous (fun p : EuclideanSpace ℂ (Fin n) × TauCeti.Complexification V =>
            (p.1 i) ^ (α.1 i) * ∏ j ∈ s, (p.1 j) ^ (α.1 j)) := ((hcoord i).pow (α.1 i)).mul hs
        simpa only [Finset.prod_insert hi] using h'
    exact (hprod Finset.univ).smul ((A.coeff α).complexify.continuous.comp continuous_snd)
  have hsum : ∀ s : Finset (MultiIndex n k),
      Continuous (fun p : EuclideanSpace ℂ (Fin n) × TauCeti.Complexification V =>
        ∑ α ∈ s, (∏ i : Fin n, (p.1 i) ^ (α.1 i)) • (A.coeff α).complexify p.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using continuous_const
    | @insert α s hα hs =>
      have h' : Continuous (fun p : EuclideanSpace ℂ (Fin n) × TauCeti.Complexification V =>
          (∏ i : Fin n, (p.1 i) ^ (α.1 i)) • (A.coeff α).complexify p.2 +
            ∑ β ∈ s, (∏ i : Fin n, (p.1 i) ^ (β.1 i)) • (A.coeff β).complexify p.2) :=
        (hterm α).add hs
      simpa only [Finset.sum_insert hα] using h'
  exact hsum Finset.univ

private lemma realSymbol_zero_eq_of_order_zero (A : HomogeneousPDO n 0 V W)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    A.realSymbol 0 = A.realSymbol ξ := by
  ext v
  simp only [realSymbol_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα : ∀ i : Fin n, α.1 i = 0 := by
    intro i
    have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (α.1 j)) (Finset.mem_univ i)
    have h0 : ∑ j : Fin n, α.1 j = 0 := α.2
    omega
  simp [multiIndexPow_def, hα]

private lemma complexSymbol_zero_eq_of_order_zero (A : HomogeneousPDO n 0 V W)
    (ξ : EuclideanSpace ℂ (Fin n)) :
    A.complexSymbol 0 = A.complexSymbol ξ := by
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [complexSymbol_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hα : ∀ i : Fin n, α.1 i = 0 := by
    intro i
    have hle := Finset.single_le_sum (fun j _ => Nat.zero_le (α.1 j)) (Finset.mem_univ i)
    have h0 : ∑ j : Fin n, α.1 j = 0 := α.2
    omega
  simp [multiIndexPow_def, hα]

/-! ### Quantitative Ellipticity Equivalences (Definition 2.2) -/

/-- Quantitative lower-bound characterization of `ℝ`-ellipticity for homogeneous order-`k`
operators on finite-dimensional `V` (Definition 2.2 for `𝕂 = ℝ`). -/
theorem isRealElliptic_iff_exists_lower_bound [FiniteDimensional ℝ V]
    (A : HomogeneousPDO n k V W) (hnk : 1 ≤ n ∨ 1 ≤ k) :
    A.IsRealElliptic ↔
      ∃ C > 0, ∀ (ξ : EuclideanSpace ℝ (Fin n)) (v : V),
        C * ‖ξ‖ ^ k * ‖v‖ ≤ ‖A.realSymbol ξ v‖ := by
  constructor
  · intro hEll
    rw [isRealElliptic_iff] at hEll
    by_cases hV : Subsingleton V
    · refine ⟨1, zero_lt_one, fun ξ v => ?_⟩
      have hv : v = 0 := Subsingleton.elim v 0
      simp [hv]
    · rw [not_subsingleton_iff_nontrivial] at hV
      by_cases hn : n = 0
      · subst hn
        have hk : 1 ≤ k := by omega
        refine ⟨1, zero_lt_one, fun ξ v => ?_⟩
        have hξ : ξ = 0 := Subsingleton.elim ξ 0
        have hk0 : k ≠ 0 := by omega
        simp [hξ, zero_pow hk0]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hNontrivE : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
          ⟨⟨EuclideanSpace.single ⟨0, hnpos⟩ 1, 0, fun h => by
            have := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ)) h)
              ⟨0, hnpos⟩
            simp at this⟩⟩
        obtain ⟨ξ₀, v₀, hξ₀_mem, _, hCpos, hmin⟩ :=
          exists_positive_min_on_spheres A.continuous_realSymbol_eval hEll
        refine ⟨‖A.realSymbol ξ₀ v₀‖, hCpos, fun ξ v => ?_⟩
        by_cases hv : v = 0
        · simp [hv]
        · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          have hv_unit : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hvpos, inv_mul_cancel₀ hvpos.ne']
          by_cases hξ : ξ = 0
          · subst hξ
            by_cases hk : k = 0
            · subst hk
              have heq : A.realSymbol 0 v = A.realSymbol ξ₀ v := by
                rw [A.realSymbol_zero_eq_of_order_zero ξ₀]
              rw [heq]
              have hle : ‖A.realSymbol ξ₀ v₀‖ ≤ ‖A.realSymbol ξ₀ (‖v‖⁻¹ • v)‖ :=
                hmin ξ₀ hξ₀_mem (‖v‖⁻¹ • v) hv_unit
              simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos] at hle
              have hmul := mul_le_mul_of_nonneg_right hle hvpos.le
              have hcancel : ‖v‖⁻¹ * ‖A.realSymbol ξ₀ v‖ * ‖v‖ = ‖A.realSymbol ξ₀ v‖ := by
                field_simp [hvpos.ne']
              rw [hcancel] at hmul
              simpa [pow_zero, mul_one] using hmul
            · simp [zero_pow hk]
          · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
            have hξ_unit : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hξpos, inv_mul_cancel₀ hξpos.ne']
            have hle : ‖A.realSymbol ξ₀ v₀‖ ≤ ‖A.realSymbol (‖ξ‖⁻¹ • ξ) (‖v‖⁻¹ • v)‖ :=
              hmin (‖ξ‖⁻¹ • ξ) hξ_unit (‖v‖⁻¹ • v) hv_unit
            simp only [realSymbol_smul, FunLike.coe_smul, Pi.smul_apply, map_smul,
              norm_smul, Real.norm_eq_abs, abs_pow, abs_inv, abs_of_pos hξpos,
              abs_of_pos hvpos] at hle
            have hfac_pos : 0 < ‖ξ‖ ^ k * ‖v‖ := mul_pos (pow_pos hξpos k) hvpos
            have hmul := mul_le_mul_of_nonneg_right hle hfac_pos.le
            have hcancel : ‖v‖⁻¹ * (‖ξ‖⁻¹ ^ k * ‖A.realSymbol ξ v‖) * (‖ξ‖ ^ k * ‖v‖) =
                ‖A.realSymbol ξ v‖ := by
              rw [inv_pow]
              field_simp [hξpos.ne', hvpos.ne']
            rw [hcancel] at hmul
            linarith
  · rintro ⟨C, hC, hbound⟩
    rw [isRealElliptic_iff]
    intro ξ hξ v hv
    have hle := hbound ξ v
    rw [hv, norm_zero] at hle
    have hξpos : 0 < ‖ξ‖ ^ k := pow_pos (norm_pos_iff.mpr hξ) k
    have hvn : ‖v‖ ≤ 0 := by
      nlinarith [mul_pos hC hξpos, norm_nonneg v]
    exact norm_le_zero_iff.mp hvn

/-- Quantitative lower-bound characterization of `ℂ`-ellipticity for homogeneous order-`k`
operators on finite-dimensional `V` (Definition 2.2 for `𝕂 = ℂ`). -/
theorem isComplexElliptic_iff_exists_lower_bound [FiniteDimensional ℝ V]
    (A : HomogeneousPDO n k V W) (hnk : 1 ≤ n ∨ 1 ≤ k) :
    A.IsComplexElliptic ↔
      ∃ C > 0, ∀ (ξ : EuclideanSpace ℂ (Fin n)) (v : TauCeti.Complexification V),
        C * ‖ξ‖ ^ k * ‖v‖ ≤ ‖A.complexSymbol ξ v‖ := by
  have : FiniteDimensional ℝ (TauCeti.Complexification V) :=
    (TauCeti.Complexification.equivProd V).symm.toLinearEquiv.finiteDimensional
  constructor
  · intro hEll
    rw [isComplexElliptic_iff] at hEll
    by_cases hV : Subsingleton (TauCeti.Complexification V)
    · refine ⟨1, zero_lt_one, fun ξ v => ?_⟩
      have hv : v = 0 := Subsingleton.elim v 0
      simp [hv]
    · rw [not_subsingleton_iff_nontrivial] at hV
      by_cases hn : n = 0
      · subst hn
        have hk : 1 ≤ k := by omega
        refine ⟨1, zero_lt_one, fun ξ v => ?_⟩
        have hξ : ξ = 0 := Subsingleton.elim ξ 0
        have hk0 : k ≠ 0 := by omega
        simp [hξ, zero_pow hk0]
      · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
        have hNontrivE : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
          ⟨⟨EuclideanSpace.single ⟨0, hnpos⟩ 1, 0, fun h => by
            have := congrFun (congrArg (fun x : EuclideanSpace ℂ (Fin n) => (x : Fin n → ℂ)) h)
              ⟨0, hnpos⟩
            simp at this⟩⟩
        obtain ⟨ξ₀, v₀, hξ₀_mem, _, hCpos, hmin⟩ :=
          exists_positive_min_on_spheres A.continuous_complexSymbol_eval hEll
        refine ⟨‖A.complexSymbol ξ₀ v₀‖, hCpos, fun ξ v => ?_⟩
        by_cases hv : v = 0
        · simp [hv]
        · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          have hv_unit : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈
              sphere (0 : TauCeti.Complexification V) 1 := by
            rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
              Real.norm_eq_abs, abs_inv, abs_of_pos hvpos, inv_mul_cancel₀ hvpos.ne']
          by_cases hξ : ξ = 0
          · subst hξ
            by_cases hk : k = 0
            · subst hk
              have heq : A.complexSymbol 0 v = A.complexSymbol ξ₀ v := by
                rw [A.complexSymbol_zero_eq_of_order_zero ξ₀]
              rw [heq]
              have hle : ‖A.complexSymbol ξ₀ v₀‖ ≤
                  ‖A.complexSymbol ξ₀ (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ :=
                hmin ξ₀ hξ₀_mem (((‖v‖⁻¹ : ℝ) : ℂ) • v) hv_unit
              simp only [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
                abs_inv, abs_of_pos hvpos] at hle
              have hmul := mul_le_mul_of_nonneg_right hle hvpos.le
              have hcancel : ‖v‖⁻¹ * ‖A.complexSymbol ξ₀ v‖ * ‖v‖ =
                  ‖A.complexSymbol ξ₀ v‖ := by
                field_simp [hvpos.ne']
              rw [hcancel] at hmul
              simpa [pow_zero, mul_one] using hmul
            · simp [zero_pow hk]
          · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
            have hξ_unit : ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ ∈
                sphere (0 : EuclideanSpace ℂ (Fin n)) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
                Real.norm_eq_abs, abs_inv, abs_of_pos hξpos, inv_mul_cancel₀ hξpos.ne']
            have hle : ‖A.complexSymbol ξ₀ v₀‖ ≤
                ‖A.complexSymbol (((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ) (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ :=
              hmin (((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ) hξ_unit (((‖v‖⁻¹ : ℝ) : ℂ) • v) hv_unit
            simp only [complexSymbol_smul, FunLike.coe_smul, Pi.smul_apply, map_smul,
              norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_inv,
              abs_of_pos hξpos, abs_of_pos hvpos] at hle
            have hfac_pos : 0 < ‖ξ‖ ^ k * ‖v‖ := mul_pos (pow_pos hξpos k) hvpos
            have hmul := mul_le_mul_of_nonneg_right hle hfac_pos.le
            have hcancel : ‖v‖⁻¹ * (‖ξ‖⁻¹ ^ k * ‖A.complexSymbol ξ v‖) * (‖ξ‖ ^ k * ‖v‖) =
                ‖A.complexSymbol ξ v‖ := by
              rw [inv_pow]
              field_simp [hξpos.ne', hvpos.ne']
            rw [hcancel] at hmul
            linarith
  · rintro ⟨C, hC, hbound⟩
    rw [isComplexElliptic_iff]
    intro ξ hξ v hv
    have hle := hbound ξ v
    rw [hv, norm_zero] at hle
    have hξpos : 0 < ‖ξ‖ ^ k := pow_pos (norm_pos_iff.mpr hξ) k
    have hvn : ‖v‖ ≤ 0 := by
      nlinarith [mul_pos hC hξpos, norm_nonneg v]
    exact norm_le_zero_iff.mp hvn

/-! ### Lemma 2.4 (`lmm:ellipticities`) — First Implication for Arbitrary Order -/

/-- `ℂ`-ellipticity implies `ℝ`-ellipticity for a homogeneous differential operator of any
order `k` (Lemma 2.4, first implication). -/
theorem isRealElliptic_of_isComplexElliptic (A : HomogeneousPDO n k V W)
    (hC : A.IsComplexElliptic) : A.IsRealElliptic := by
  rw [isComplexElliptic_iff] at hC
  rw [isRealElliptic_iff]
  intro ξ hξ v hv
  let ξℂ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i => (ξ i : ℂ))
  have hξℂ : ξℂ ≠ 0 := by
    intro h0
    apply hξ
    ext i
    have hi := congrFun (congrArg (fun x : EuclideanSpace ℂ (Fin n) => (x : Fin n → ℂ)) h0) i
    simpa [ξℂ] using hi
  let vℂ : TauCeti.Complexification V := TauCeti.Complexification.ofReal v
  have hval : A.complexSymbol ξℂ vℂ = TauCeti.Complexification.ofReal (A.realSymbol ξ v) := by
    rw [complexSymbol_apply, realSymbol_apply]
    have hsum : ∀ (α : MultiIndex n k),
        multiIndexPow (fun i => ξℂ i) α • (A.coeff α).complexify vℂ =
          TauCeti.Complexification.ofReal (multiIndexPow (fun i => ξ i) α • A.coeff α v) := by
      intro α
      have hpow : multiIndexPow (fun i => ξℂ i) α = ((multiIndexPow (fun i => ξ i) α : ℝ) : ℂ) := by
        simp [multiIndexPow_def, ξℂ]
      rw [hpow, ContinuousLinearMap.complexify_ofReal]
      ext
      · simp [TauCeti.Complexification.ofReal_re]
      · simp [TauCeti.Complexification.ofReal_im]
    simp_rw [hsum]
    have hofReal_sum : ∀ (s : Finset (MultiIndex n k)) (f : MultiIndex n k → W),
        ∑ α ∈ s, TauCeti.Complexification.ofReal (f α) =
          TauCeti.Complexification.ofReal (∑ α ∈ s, f α) := by
      intro s f
      have hm := (map_sum (TauCeti.Complexification.ofRealLI W) f s).symm
      simpa only [TauCeti.Complexification.ofRealLI_apply] using hm
    exact hofReal_sum Finset.univ _
  rw [hv, TauCeti.Complexification.ofReal_zero] at hval
  have hvℂ0 := hC ξℂ hξℂ vℂ hval
  have := congrArg TauCeti.Complexification.re hvℂ0
  simpa [vℂ] using this

end HomogeneousPDO

/-! ### First-Order Operators: Quantitative Ellipticity and Lemma 2.4 -/

namespace FirstOrderPDO

variable {E V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Complex linearity in the frequency variable for `FirstOrderPDO.complexSymbol`. -/
@[simp]
theorem complexSymbol_smul (A : FirstOrderPDO E V W) (c : ℂ) (ξ : TauCeti.Complexification E) :
    A.complexSymbol (c • ξ) = c • A.complexSymbol ξ := by
  refine ContinuousLinearMap.ext fun v => ?_
  ext
  · simp only [complexSymbol_apply_re, TauCeti.Complexification.smul_re,
      TauCeti.Complexification.smul_im, complexSymbol_apply_im, map_sub, map_add, map_smul,
      sub_apply, add_apply, smul_apply]
    module
  · simp only [complexSymbol_apply_im, TauCeti.Complexification.smul_re,
      TauCeti.Complexification.smul_im, complexSymbol_apply_re, map_sub, map_add, map_smul,
      sub_apply, add_apply, smul_apply]
    module

private lemma continuous_symbol_eval (A : FirstOrderPDO E V W) :
    Continuous (fun p : E × V => A.symbol p.1 p.2) :=
  A.symbol.isBoundedBilinearMap.continuous

private lemma continuous_complexSymbol_eval (A : FirstOrderPDO E V W) :
    Continuous (fun p : TauCeti.Complexification E × TauCeti.Complexification V =>
      A.complexSymbol p.1 p.2) := by
  have hreE : Continuous (fun z : TauCeti.Complexification E => z.re) := by
    have hfun : (fun z : TauCeti.Complexification E => z.re) =
        ⇑(TauCeti.Complexification.reCLM E) :=
      funext fun z => (TauCeti.Complexification.reCLM_apply z).symm
    rw [hfun]
    exact (TauCeti.Complexification.reCLM E).continuous
  have himE : Continuous (fun z : TauCeti.Complexification E => z.im) := by
    have hfun : (fun z : TauCeti.Complexification E => z.im) =
        ⇑(TauCeti.Complexification.imCLM E) :=
      funext fun z => (TauCeti.Complexification.imCLM_apply z).symm
    rw [hfun]
    exact (TauCeti.Complexification.imCLM E).continuous
  have hreV : Continuous (fun z : TauCeti.Complexification V => z.re) := by
    have hfun : (fun z : TauCeti.Complexification V => z.re) =
        ⇑(TauCeti.Complexification.reCLM V) :=
      funext fun z => (TauCeti.Complexification.reCLM_apply z).symm
    rw [hfun]
    exact (TauCeti.Complexification.reCLM V).continuous
  have himV : Continuous (fun z : TauCeti.Complexification V => z.im) := by
    have hfun : (fun z : TauCeti.Complexification V => z.im) =
        ⇑(TauCeti.Complexification.imCLM V) :=
      funext fun z => (TauCeti.Complexification.imCLM_apply z).symm
    rw [hfun]
    exact (TauCeti.Complexification.imCLM V).continuous
  have heq : (fun p : TauCeti.Complexification E × TauCeti.Complexification V =>
      A.complexSymbol p.1 p.2) =
      (TauCeti.Complexification.equivProd W).symm ∘
        fun p => (A.symbol p.1.re p.2.re - A.symbol p.1.im p.2.im,
          A.symbol p.1.re p.2.im + A.symbol p.1.im p.2.re) := by
    funext p
    ext
    · simp [TauCeti.Complexification.equivProd_symm_apply]
    · simp [TauCeti.Complexification.equivProd_symm_apply]
  rw [heq]
  refine (TauCeti.Complexification.equivProd W).symm.continuous.comp (Continuous.prodMk ?_ ?_)
  · refine Continuous.sub ?_ ?_
    · exact A.continuous_symbol_eval.comp
        ((hreE.comp continuous_fst).prodMk (hreV.comp continuous_snd))
    · exact A.continuous_symbol_eval.comp
        ((himE.comp continuous_fst).prodMk (himV.comp continuous_snd))
  · refine Continuous.add ?_ ?_
    · exact A.continuous_symbol_eval.comp
        ((hreE.comp continuous_fst).prodMk (himV.comp continuous_snd))
    · exact A.continuous_symbol_eval.comp
        ((himE.comp continuous_fst).prodMk (hreV.comp continuous_snd))

/-- Quantitative lower-bound characterization of `ℝ`-ellipticity for a `FirstOrderPDO` on
finite-dimensional `E` and `V` (Definition 2.2 for `k = 1`, `𝕂 = ℝ`). -/
theorem isRealElliptic_iff_exists_lower_bound [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (A : FirstOrderPDO E V W) :
    A.IsRealElliptic ↔
      ∃ C > 0, ∀ (ξ : E) (v : V), C * ‖ξ‖ * ‖v‖ ≤ ‖A.symbol ξ v‖ := by
  constructor
  · intro hEll
    rw [isRealElliptic_iff] at hEll
    by_cases hE : Subsingleton E
    · refine ⟨1, zero_lt_one, fun ξ v => ?_⟩
      have hξ : ξ = 0 := Subsingleton.elim ξ 0
      simp [hξ]
    · by_cases hV : Subsingleton V
      · refine ⟨1, zero_lt_one, fun ξ v => ?_⟩
        have hv : v = 0 := Subsingleton.elim v 0
        simp [hv]
      · rw [not_subsingleton_iff_nontrivial] at hE hV
        obtain ⟨ξ₀, v₀, _, _, hCpos, hmin⟩ :=
          exists_positive_min_on_spheres A.continuous_symbol_eval hEll
        refine ⟨‖A.symbol ξ₀ v₀‖, hCpos, fun ξ v => ?_⟩
        by_cases hξ : ξ = 0
        · simp [hξ]
        · by_cases hv : v = 0
          · simp [hv]
          · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
            have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
            have hξ_unit : ‖ξ‖⁻¹ • ξ ∈ sphere (0 : E) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hξpos, inv_mul_cancel₀ hξpos.ne']
            have hv_unit : ‖v‖⁻¹ • v ∈ sphere (0 : V) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                abs_of_pos hvpos, inv_mul_cancel₀ hvpos.ne']
            have hle : ‖A.symbol ξ₀ v₀‖ ≤ ‖A.symbol (‖ξ‖⁻¹ • ξ) (‖v‖⁻¹ • v)‖ :=
              hmin (‖ξ‖⁻¹ • ξ) hξ_unit (‖v‖⁻¹ • v) hv_unit
            simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, norm_smul,
              Real.norm_eq_abs, abs_inv, abs_of_pos hξpos, abs_of_pos hvpos] at hle
            have hmul := mul_le_mul_of_nonneg_right hle (mul_pos hξpos hvpos).le
            have hcancel : ‖v‖⁻¹ * (‖ξ‖⁻¹ * ‖A.symbol ξ v‖) * (‖ξ‖ * ‖v‖) =
                ‖A.symbol ξ v‖ := by
              field_simp [hξpos.ne', hvpos.ne']
            rw [hcancel] at hmul
            linarith
  · rintro ⟨C, hC, hbound⟩
    rw [isRealElliptic_iff]
    intro ξ hξ v hv
    have hle := hbound ξ v
    rw [hv, norm_zero] at hle
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hvn : ‖v‖ ≤ 0 := by nlinarith [mul_pos hC hξpos, norm_nonneg v]
    exact norm_le_zero_iff.mp hvn

/-- Quantitative lower-bound characterization of `ℂ`-ellipticity for a `FirstOrderPDO` on
finite-dimensional `E` and `V` (Definition 2.2 for `k = 1`, `𝕂 = ℂ`). -/
theorem isComplexElliptic_iff_exists_lower_bound [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    (A : FirstOrderPDO E V W) :
    A.IsComplexElliptic ↔
      ∃ C > 0, ∀ (ξ : TauCeti.Complexification E) (v : TauCeti.Complexification V),
        C * ‖ξ‖ * ‖v‖ ≤ ‖A.complexSymbol ξ v‖ := by
  have : FiniteDimensional ℝ (TauCeti.Complexification E) :=
    (TauCeti.Complexification.equivProd E).symm.toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℝ (TauCeti.Complexification V) :=
    (TauCeti.Complexification.equivProd V).symm.toLinearEquiv.finiteDimensional
  constructor
  · intro hEll
    rw [isComplexElliptic_iff] at hEll
    by_cases hE : Subsingleton (TauCeti.Complexification E)
    · refine ⟨1, zero_lt_one, fun ξ v => ?_⟩
      have hξ : ξ = 0 := Subsingleton.elim ξ 0
      simp [hξ]
    · by_cases hV : Subsingleton (TauCeti.Complexification V)
      · refine ⟨1, zero_lt_one, fun ξ v => ?_⟩
        have hv : v = 0 := Subsingleton.elim v 0
        simp [hv]
      · rw [not_subsingleton_iff_nontrivial] at hE hV
        obtain ⟨ξ₀, v₀, _, _, hCpos, hmin⟩ :=
          exists_positive_min_on_spheres A.continuous_complexSymbol_eval hEll
        refine ⟨‖A.complexSymbol ξ₀ v₀‖, hCpos, fun ξ v => ?_⟩
        by_cases hξ : ξ = 0
        · simp [hξ]
        · by_cases hv : v = 0
          · simp [hv]
          · have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
            have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
            have hξ_unit : ((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ ∈
                sphere (0 : TauCeti.Complexification E) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
                Real.norm_eq_abs, abs_inv, abs_of_pos hξpos, inv_mul_cancel₀ hξpos.ne']
            have hv_unit : ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈
                sphere (0 : TauCeti.Complexification V) 1 := by
              rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
                Real.norm_eq_abs, abs_inv, abs_of_pos hvpos, inv_mul_cancel₀ hvpos.ne']
            have hle : ‖A.complexSymbol ξ₀ v₀‖ ≤
                ‖A.complexSymbol (((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ) (((‖v‖⁻¹ : ℝ) : ℂ) • v)‖ :=
              hmin (((‖ξ‖⁻¹ : ℝ) : ℂ) • ξ) hξ_unit (((‖v‖⁻¹ : ℝ) : ℂ) • v) hv_unit
            simp only [complexSymbol_smul, FunLike.coe_smul, Pi.smul_apply, map_smul,
              norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
              abs_of_pos hξpos, abs_of_pos hvpos] at hle
            have hmul := mul_le_mul_of_nonneg_right hle (mul_pos hξpos hvpos).le
            have hcancel : ‖v‖⁻¹ * (‖ξ‖⁻¹ * ‖A.complexSymbol ξ v‖) * (‖ξ‖ * ‖v‖) =
                ‖A.complexSymbol ξ v‖ := by
              field_simp [hξpos.ne', hvpos.ne']
            rw [hcancel] at hmul
            linarith
  · rintro ⟨C, hC, hbound⟩
    rw [isComplexElliptic_iff]
    intro ξ hξ v hv
    have hle := hbound ξ v
    rw [hv, norm_zero] at hle
    have hξpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    have hvn : ‖v‖ ≤ 0 := by nlinarith [mul_pos hC hξpos, norm_nonneg v]
    exact norm_le_zero_iff.mp hvn

/-- `ℂ`-ellipticity implies `ℝ`-ellipticity for a `FirstOrderPDO` (Lemma 2.4, first
implication). -/
theorem isRealElliptic_of_isComplexElliptic (A : FirstOrderPDO E V W)
    (hC : A.IsComplexElliptic) : A.IsRealElliptic := by
  rw [isComplexElliptic_iff] at hC
  rw [isRealElliptic_iff]
  intro ξ hξ v hv
  let ξℂ : TauCeti.Complexification E := TauCeti.Complexification.ofReal ξ
  let vℂ : TauCeti.Complexification V := TauCeti.Complexification.ofReal v
  have hξℂ : ξℂ ≠ 0 := by
    intro h0
    apply hξ
    have := congrArg TauCeti.Complexification.re h0
    simpa [ξℂ] using this
  have hval : A.complexSymbol ξℂ vℂ = 0 := by
    ext
    · simp [ξℂ, vℂ, hv]
    · simp [ξℂ, vℂ]
  have hvℂ0 := hC ξℂ hξℂ vℂ hval
  have := congrArg TauCeti.Complexification.re hvℂ0
  simpa [vℂ] using this

/-- For a first-order operator on finite-dimensional `E`, `ℝ`-ellipticity together with the
algebraic mixing condition implies `ℂ`-ellipticity (Lemma 2.4, second implication). -/
theorem isComplexElliptic_of_isRealElliptic_of_mixing [FiniteDimensional ℝ E]
    (A : FirstOrderPDO E V W) (hEll : A.IsRealElliptic) (hMix : A.SatisfiesMixing) :
    A.IsComplexElliptic := by
  rw [isRealElliptic_iff] at hEll
  rw [isComplexElliptic_iff]
  intro ξ hξ v hv
  have hre : A.symbol ξ.re v.re = A.symbol ξ.im v.im := by
    have h := congrArg TauCeti.Complexification.re hv
    simp only [complexSymbol_apply_re, TauCeti.Complexification.zero_re] at h
    exact sub_eq_zero.mp h
  have him : A.symbol ξ.re v.im + A.symbol ξ.im v.re = 0 := by
    have h := congrArg TauCeti.Complexification.im hv
    simpa only [complexSymbol_apply_im, TauCeti.Complexification.zero_im] using h
  by_cases hli : LinearIndependent ℝ ![ξ.re, ξ.im]
  · -- Linearly independent case: `w = 𝔸(ξ.re) v.re = 𝔸(ξ.im) v.im` lies in every hyperplane image.
    set S : Submodule ℝ E := Submodule.span ℝ (Set.range ![ξ.re, ξ.im])
    have hSdim : Module.finrank ℝ S = 2 := by
      rw [finrank_span_eq_card hli, Fintype.card_fin]
    have hEdim : 2 ≤ Module.finrank ℝ E := by
      rw [← hSdim]
      exact Submodule.finrank_le S
    set w : W := A.symbol ξ.re v.re
    have hw_mem : w ∈ ⨅ (π : Submodule ℝ E)
        (_ : Module.finrank ℝ π = Module.finrank ℝ E - 1),
        Submodule.span ℝ {z : W | ∃ η ∈ π, ∃ u : V, A.symbol η u = z} := by
      rw [Submodule.mem_iInf]
      intro π
      rw [Submodule.mem_iInf]
      intro hπ
      have hdim := Submodule.finrank_sup_add_finrank_inf_eq π S
      have hsup : Module.finrank ℝ (π ⊔ S : Submodule ℝ E) ≤ Module.finrank ℝ E :=
        Submodule.finrank_le (π ⊔ S)
      have hinf_pos : 0 < Module.finrank ℝ (π ⊓ S : Submodule ℝ E) := by omega
      have hinf_ne : (π ⊓ S : Submodule ℝ E) ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hinf_pos
        omega
      obtain ⟨η, hη_mem, hη_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf_ne
      obtain ⟨hηπ, hηS⟩ := Submodule.mem_inf.mp hη_mem
      have hrange : Set.range ![ξ.re, ξ.im] = {ξ.re, ξ.im} := by
        ext x
        simp [or_comm]
      change η ∈ Submodule.span ℝ (Set.range ![ξ.re, ξ.im]) at hηS
      rw [hrange, Submodule.mem_span_pair] at hηS
      obtain ⟨a, b, hab⟩ := hηS
      have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := by
        intro h0
        have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
        apply hη_ne
        rw [← hab, ha, hb]
        simp
      have hcalc : A.symbol η (a • v.re + b • v.im) = (a ^ 2 + b ^ 2) • w := by
        rw [← hab]
        simp only [map_add, map_smul, add_apply, smul_apply, smul_add, smul_smul]
        have h1 : (a * a) • A.symbol ξ.re v.re + (a * b) • A.symbol ξ.im v.re +
            ((b * a) • A.symbol ξ.re v.im + (b * b) • A.symbol ξ.im v.im) =
            (a ^ 2 + b ^ 2) • w + (a * b) • (A.symbol ξ.re v.im + A.symbol ξ.im v.re) := by
          rw [← hre]
          simp only [w, sq, add_smul, smul_add]
          rw [mul_comm b a]
          abel
        rw [h1, him, smul_zero, add_zero]
      have hmem_span : A.symbol η (a • v.re + b • v.im) ∈
          Submodule.span ℝ {z : W | ∃ η' ∈ π, ∃ u : V, A.symbol η' u = z} :=
        Submodule.subset_span ⟨η, hηπ, a • v.re + b • v.im, rfl⟩
      rw [hcalc] at hmem_span
      have hinv := Submodule.smul_mem _ (a ^ 2 + b ^ 2)⁻¹ hmem_span
      rwa [inv_smul_smul₀ hab_ne] at hinv
    rw [satisfiesMixing_def] at hMix
    rw [hMix, Submodule.mem_bot] at hw_mem
    have hξre_ne : ξ.re ≠ 0 := hli.ne_zero 0
    have hξim_ne : ξ.im ≠ 0 := hli.ne_zero 1
    have hv_re : v.re = 0 := hEll ξ.re hξre_ne v.re hw_mem
    have hv_im : v.im = 0 := hEll ξ.im hξim_ne v.im (hre.symm.trans hw_mem)
    ext
    · simpa using hv_re
    · simpa using hv_im
  · -- Linearly dependent case: `ξ.re` and `ξ.im` are collinear.
    have hex : ∃ (η : E) (a b : ℝ), η ≠ 0 ∧ a ^ 2 + b ^ 2 ≠ 0 ∧
        ξ.re = a • η ∧ ξ.im = b • η := by
      by_cases hre0 : ξ.re = 0
      · have him0 : ξ.im ≠ 0 := by
          intro h0
          apply hξ
          ext
          · simpa using hre0
          · simpa using h0
        exact ⟨ξ.im, 0, 1, him0, by norm_num, by simp [hre0], by simp⟩
      · rw [Fintype.not_linearIndependent_iff] at hli
        obtain ⟨c, hsum, hc⟩ := hli
        rw [Fin.sum_univ_two] at hsum
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hsum
        have hc1 : c 1 ≠ 0 := by
          intro h1
          rw [h1, zero_smul, add_zero] at hsum
          rcases smul_eq_zero.mp hsum with hc0 | hre0'
          · obtain ⟨i, hi⟩ := hc
            fin_cases i
            · exact hi hc0
            · exact hi h1
          · exact hre0 hre0'
        have hξim : ξ.im = (-(c 0 / c 1)) • ξ.re := by
          have h1 : c 1 • ξ.im = -(c 0 • ξ.re) := eq_neg_of_add_eq_zero_right hsum
          calc ξ.im = (c 1)⁻¹ • (c 1 • ξ.im) := (inv_smul_smul₀ hc1 _).symm
            _ = (c 1)⁻¹ • (-(c 0 • ξ.re)) := by rw [h1]
            _ = (-(c 0 / c 1)) • ξ.re := by
              rw [smul_neg, smul_smul, neg_smul]
              ring_nf
        refine ⟨ξ.re, 1, -(c 0 / c 1), hre0, ?_, by simp, hξim⟩
        positivity
    obtain ⟨η, a, b, hη, hab, hξre, hξim⟩ := hex
    have h1 : A.symbol η (a • v.re - b • v.im) = 0 := by
      rw [map_sub, map_smul, map_smul]
      have hre' : a • A.symbol η v.re = b • A.symbol η v.im := by
        simpa only [hξre, hξim, map_smul, smul_apply] using hre
      exact sub_eq_zero.mpr hre'
    have h2 : A.symbol η (a • v.im + b • v.re) = 0 := by
      rw [map_add, map_smul, map_smul]
      simpa only [hξre, hξim, map_smul, smul_apply] using him
    have hv1 : a • v.re - b • v.im = 0 := hEll η hη _ h1
    have hv2 : a • v.im + b • v.re = 0 := hEll η hη _ h2
    have hvre0 : (a ^ 2 + b ^ 2) • v.re = 0 := by
      have hcomb : a • (a • v.re - b • v.im) + b • (a • v.im + b • v.re) = 0 := by
        rw [hv1, hv2, smul_zero, smul_zero, add_zero]
      have hlhs : a • (a • v.re - b • v.im) + b • (a • v.im + b • v.re) =
          (a ^ 2 + b ^ 2) • v.re := by module
      rwa [hlhs] at hcomb
    have hvim0 : (a ^ 2 + b ^ 2) • v.im = 0 := by
      have hcomb : a • (a • v.im + b • v.re) - b • (a • v.re - b • v.im) = 0 := by
        rw [hv1, hv2, smul_zero, smul_zero, sub_zero]
      have hlhs : a • (a • v.im + b • v.re) - b • (a • v.re - b • v.im) =
          (a ^ 2 + b ^ 2) • v.im := by module
      rwa [hlhs] at hcomb
    have hv_re : v.re = 0 := (smul_eq_zero.mp hvre0).resolve_left hab
    have hv_im : v.im = 0 := (smul_eq_zero.mp hvim0).resolve_left hab
    ext
    · simpa using hv_re
    · simpa using hv_im

end FirstOrderPDO

/-! ### Order-1 `HomogeneousPDO` Equivalence and Lemma 2.4 -/

namespace HomogeneousPDO

variable {n : ℕ} {V W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private def singleIdx (i : Fin n) : MultiIndex n 1 :=
  ⟨fun j => if j = i then 1 else 0, by simp⟩

/-- Convert a first-order `HomogeneousPDO n 1 V W` to a `FirstOrderPDO` on `ℝ^n`. -/
def toFirstOrderPDO (A : HomogeneousPDO n 1 V W) :
    FirstOrderPDO (EuclideanSpace ℝ (Fin n)) V W :=
  FirstOrderPDO.ofCoeffs fun i => A.coeff (singleIdx i)

private lemma exists_unique_one_of_sum_eq_one (α : MultiIndex n 1) :
    ∃! i : Fin n, α.1 i = 1 ∧ ∀ j : Fin n, j ≠ i → α.1 j = 0 := by
  have hsum : ∑ i : Fin n, α.1 i = 1 := α.2
  obtain ⟨i, _, hi⟩ : ∃ i ∈ Finset.univ, α.1 i ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑ i : Fin n, α.1 i = 0 := Finset.sum_eq_zero h
    omega
  have hi_le : α.1 i ≤ 1 := by
    have := Finset.single_le_sum (fun j _ => Nat.zero_le (α.1 j)) (Finset.mem_univ i)
    omega
  have hi1 : α.1 i = 1 := by omega
  have hzero : ∀ j : Fin n, j ≠ i → α.1 j = 0 := by
    intro j hj
    have hsplit : α.1 j + α.1 i ≤ ∑ k : Fin n, α.1 k := by
      rw [← Finset.sum_pair hj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Nat.zero_le _
    omega
  refine ⟨i, ⟨hi1, hzero⟩, fun j ⟨hj1, _⟩ => ?_⟩
  by_contra hji
  have := hzero j hji
  omega

private def finEquivMultiIndexOne : Fin n ≃ MultiIndex n 1 :=
  Equiv.ofBijective singleIdx <| by
    refine ⟨fun i j hij => ?_, fun α => ?_⟩
    · have := congrFun (congrArg Subtype.val hij) i
      by_contra hne
      simp [singleIdx, hne] at this
    · obtain ⟨i, ⟨hi1, hzero⟩, _⟩ := exists_unique_one_of_sum_eq_one α
      refine ⟨i, Subtype.ext <| funext fun j => ?_⟩
      by_cases hji : j = i
      · subst hji; simp [singleIdx, hi1]
      · simp [singleIdx, hji, hzero j hji]

private lemma multiIndexPow_singleIdx {𝕜 : Type*} [CommMonoid 𝕜]
    (ξ : Fin n → 𝕜) (i : Fin n) :
    multiIndexPow ξ (singleIdx i) = ξ i := by
  rw [multiIndexPow_def, Finset.prod_eq_single i]
  · simp [singleIdx]
  · intro j _ hji; simp [singleIdx, hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

@[simp]
theorem toFirstOrderPDO_symbol (A : HomogeneousPDO n 1 V W)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toFirstOrderPDO.symbol ξ = A.realSymbol ξ := by
  ext v
  simp only [toFirstOrderPDO, FirstOrderPDO.ofCoeffs_symbol_apply, realSymbol_apply]
  refine (Fintype.sum_equiv (finEquivMultiIndexOne (n := n)) _ _ fun i => ?_)
  change ξ i • A.coeff (singleIdx i) v =
    multiIndexPow (fun j => ξ j) (singleIdx i) • A.coeff (singleIdx i) v
  rw [multiIndexPow_singleIdx]

/-- Order-1 `HomogeneousPDO` version of Lemma 2.4 (`lmm:ellipticities`, second implication):
`ℝ`-ellipticity together with the algebraic mixing condition implies `ℂ`-ellipticity. -/
theorem isComplexElliptic_of_isRealElliptic_of_mixing (A : HomogeneousPDO n 1 V W)
    (hEll : A.IsRealElliptic) (hMix : A.SatisfiesMixing) :
    A.IsComplexElliptic := by
  have hEll' : A.toFirstOrderPDO.IsRealElliptic := by
    rw [FirstOrderPDO.isRealElliptic_iff]
    rw [isRealElliptic_iff] at hEll
    intro ξ hξ v hv
    rw [toFirstOrderPDO_symbol] at hv
    exact hEll ξ hξ v hv
  have hMix' : A.toFirstOrderPDO.SatisfiesMixing := by
    rw [FirstOrderPDO.satisfiesMixing_def]
    rw [satisfiesMixing_def] at hMix
    have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
    simpa only [hdim, toFirstOrderPDO_symbol] using hMix
  have hC' : A.toFirstOrderPDO.IsComplexElliptic :=
    A.toFirstOrderPDO.isComplexElliptic_of_isRealElliptic_of_mixing hEll' hMix'
  rw [FirstOrderPDO.isComplexElliptic_iff] at hC'
  rw [isComplexElliptic_iff]
  intro ξ hξ v hv
  let ξ' : TauCeti.Complexification (EuclideanSpace ℝ (Fin n)) :=
    ⟨WithLp.toLp 2 (fun i => (ξ i).re), WithLp.toLp 2 (fun i => (ξ i).im)⟩
  have hξ' : ξ' ≠ 0 := by
    intro h0
    apply hξ
    ext i
    have hre := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ))
      (congrArg TauCeti.Complexification.re h0)) i
    have him := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin n) => (x : Fin n → ℝ))
      (congrArg TauCeti.Complexification.im h0)) i
    apply Complex.ext
    · simpa [ξ'] using hre
    · simpa [ξ'] using him
  have hsym : A.toFirstOrderPDO.complexSymbol ξ' v = A.complexSymbol ξ v := by
    rw [complexSymbol_apply]
    have hsum : ∑ α : MultiIndex n 1,
        multiIndexPow (fun i => ξ i) α • (A.coeff α).complexify v =
        ∑ i : Fin n, ξ i • (A.coeff (singleIdx i)).complexify v := by
      refine (Fintype.sum_equiv (finEquivMultiIndexOne (n := n)) _ _ fun i => ?_).symm
      change ξ i • (A.coeff (singleIdx i)).complexify v =
        multiIndexPow (fun j => ξ j) (singleIdx i) • (A.coeff (singleIdx i)).complexify v
      rw [multiIndexPow_singleIdx]
    rw [hsum]
    ext
    · simp only [FirstOrderPDO.complexSymbol_apply_re, toFirstOrderPDO,
        FirstOrderPDO.ofCoeffs_symbol_apply, ξ']
      have hre_sum : (∑ i : Fin n, ξ i • (A.coeff (singleIdx i)).complexify v).re =
          ∑ i : Fin n, (ξ i • (A.coeff (singleIdx i)).complexify v).re := by
        have hm := map_sum (TauCeti.Complexification.reCLM W)
          (fun i => ξ i • (A.coeff (singleIdx i)).complexify v) Finset.univ
        simpa only [TauCeti.Complexification.reCLM_apply] using hm
      rw [hre_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [TauCeti.Complexification.smul_re, ContinuousLinearMap.complexify_apply_re,
        ContinuousLinearMap.complexify_apply_im]
    · simp only [FirstOrderPDO.complexSymbol_apply_im, toFirstOrderPDO,
        FirstOrderPDO.ofCoeffs_symbol_apply, ξ']
      have him_sum : (∑ i : Fin n, ξ i • (A.coeff (singleIdx i)).complexify v).im =
          ∑ i : Fin n, (ξ i • (A.coeff (singleIdx i)).complexify v).im := by
        have hm := map_sum (TauCeti.Complexification.imCLM W)
          (fun i => ξ i • (A.coeff (singleIdx i)).complexify v) Finset.univ
        simpa only [TauCeti.Complexification.imCLM_apply] using hm
      rw [him_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [TauCeti.Complexification.smul_im, ContinuousLinearMap.complexify_apply_re,
        ContinuousLinearMap.complexify_apply_im, add_comm]
  exact hC' ξ' hξ' v (hsym.trans hv)

end HomogeneousPDO

/-! ### Remark 2.5 (First Converse): The Cauchy–Riemann Operator -/

/-- The Cauchy–Riemann operator on `ℝ^2`, with principal symbol
`𝔸(ξ₀, ξ₁)(v₀, v₁) = (ξ₀ v₀ - ξ₁ v₁, ξ₁ v₀ + ξ₀ v₁)`. -/
def cauchyRiemannPDO :
    FirstOrderPDO (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
      (EuclideanSpace ℝ (Fin 2)) :=
  FirstOrderPDO.ofCoeffs ![ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)),
    LinearMap.toContinuousLinearMap
      { toFun := fun v => WithLp.toLp 2 ![-(v 1), v 0]
        map_add' := fun u v => by
          ext i; fin_cases i <;> simp [add_comm]
        map_smul' := fun c v => by
          ext i; fin_cases i <;> simp }]

@[simp]
theorem cauchyRiemannPDO_symbol_apply_zero (ξ v : EuclideanSpace ℝ (Fin 2)) :
    cauchyRiemannPDO.symbol ξ v 0 = ξ 0 * v 0 - ξ 1 * v 1 := by
  simp [cauchyRiemannPDO, Fin.sum_univ_two, sub_eq_add_neg]

@[simp]
theorem cauchyRiemannPDO_symbol_apply_one (ξ v : EuclideanSpace ℝ (Fin 2)) :
    cauchyRiemannPDO.symbol ξ v 1 = ξ 0 * v 1 + ξ 1 * v 0 := by
  simp [cauchyRiemannPDO, Fin.sum_univ_two]

/-- The Cauchy–Riemann operator is `ℝ`-elliptic but not `ℂ`-elliptic, witnessing the failure
of the first converse in Lemma 2.4 (Remark 2.5). -/
theorem cauchyRiemannPDO_isRealElliptic_and_not_isComplexElliptic :
    cauchyRiemannPDO.IsRealElliptic ∧ ¬ cauchyRiemannPDO.IsComplexElliptic := by
  constructor
  · rw [FirstOrderPDO.isRealElliptic_iff]
    intro ξ hξ v hv
    have h0 : ξ 0 * v 0 - ξ 1 * v 1 = 0 := by
      have := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (x : Fin 2 → ℝ)) hv) 0
      simpa using this
    have h1 : ξ 0 * v 1 + ξ 1 * v 0 = 0 := by
      have := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (x : Fin 2 → ℝ)) hv) 1
      simpa using this
    have hξpos : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := by
      by_contra hle
      push Not at hle
      have hξ0 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      have hξ1 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
      apply hξ
      ext i
      fin_cases i
      · simpa using hξ0
      · simpa using hξ1
    have hv0 : (ξ 0 ^ 2 + ξ 1 ^ 2) * v 0 = 0 := by
      calc (ξ 0 ^ 2 + ξ 1 ^ 2) * v 0
          = ξ 0 * (ξ 0 * v 0 - ξ 1 * v 1) + ξ 1 * (ξ 0 * v 1 + ξ 1 * v 0) := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hv1 : (ξ 0 ^ 2 + ξ 1 ^ 2) * v 1 = 0 := by
      calc (ξ 0 ^ 2 + ξ 1 ^ 2) * v 1
          = -ξ 1 * (ξ 0 * v 0 - ξ 1 * v 1) + ξ 0 * (ξ 0 * v 1 + ξ 1 * v 0) := by ring
        _ = 0 := by rw [h0, h1]; ring
    ext i
    fin_cases i
    · exact (mul_eq_zero.mp hv0).resolve_left hξpos.ne'
    · exact (mul_eq_zero.mp hv1).resolve_left hξpos.ne'
  · rw [FirstOrderPDO.isComplexElliptic_iff]
    push Not
    let ξ : TauCeti.Complexification (EuclideanSpace ℝ (Fin 2)) :=
      ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1]⟩
    let v : TauCeti.Complexification (EuclideanSpace ℝ (Fin 2)) :=
      ⟨WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, -1]⟩
    refine ⟨ξ, ?_, v, ?_, ?_⟩
    · intro h0
      have := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (x : Fin 2 → ℝ))
        (congrArg TauCeti.Complexification.re h0)) 0
      simp [ξ] at this
    · ext i
      · fin_cases i <;> simp [ξ, v]
      · fin_cases i <;> simp [ξ, v]
    · intro h0
      have := congrFun (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => (x : Fin 2 → ℝ))
        (congrArg TauCeti.Complexification.re h0)) 0
      simp [v] at this

/-! ### Remark 2.5 (Second Converse): The Trace-Free Symmetric Gradient in `ℝ^3` -/

private def traceFreeSymGradCoeffs :
    Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 5))
  | 0 =>
      (2 • EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
      (-EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 1 1) +
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 2 1) +
      (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 3 1)
  | 1 =>
      (-EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 0 1) +
      (2 • EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1) +
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 2 1) +
      (EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 4 1)
  | 2 =>
      (-EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 0 1) +
      (-EuclideanSpace.proj 2).smulRight (EuclideanSpace.single 1 1) +
      (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 3 1) +
      (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 4 1)

/-- The trace-free symmetric gradient operator `ℰ^D` on `ℝ^3` (scaled by `3` on diagonal entries),
with principal symbol
`𝔸(ξ)(v) = (2 ξ₀ v₀ - ξ₁ v₁ - ξ₂ v₂, 2 ξ₁ v₁ - ξ₀ v₀ - ξ₂ v₂,`
`ξ₀ v₁ + ξ₁ v₀, ξ₀ v₂ + ξ₂ v₀, ξ₁ v₂ + ξ₂ v₁)`. -/
def traceFreeSymGradPDO :
    FirstOrderPDO (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 5)) :=
  FirstOrderPDO.ofCoeffs traceFreeSymGradCoeffs

/-- Coordinatewise evaluation of `traceFreeSymGradPDO.symbol`. -/
theorem traceFreeSymGradPDO_symbol_apply (ξ v : EuclideanSpace ℝ (Fin 3)) :
    traceFreeSymGradPDO.symbol ξ v 0 = 2 * (ξ 0 * v 0) - ξ 1 * v 1 - ξ 2 * v 2 ∧
    traceFreeSymGradPDO.symbol ξ v 1 = 2 * (ξ 1 * v 1) - ξ 0 * v 0 - ξ 2 * v 2 ∧
    traceFreeSymGradPDO.symbol ξ v 2 = ξ 0 * v 1 + ξ 1 * v 0 ∧
    traceFreeSymGradPDO.symbol ξ v 3 = ξ 0 * v 2 + ξ 2 * v 0 ∧
    traceFreeSymGradPDO.symbol ξ v 4 = ξ 1 * v 2 + ξ 2 * v 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [traceFreeSymGradPDO, Fin.sum_univ_three, traceFreeSymGradCoeffs] <;> ring

private lemma traceFreeSymGradPDO_symbol_symm (ξ v : EuclideanSpace ℝ (Fin 3)) :
    traceFreeSymGradPDO.symbol ξ v = traceFreeSymGradPDO.symbol v ξ := by
  have h1 := traceFreeSymGradPDO_symbol_apply ξ v
  have h2 := traceFreeSymGradPDO_symbol_apply v ξ
  ext k
  fin_cases k
  · simp [h1.1, h2.1]; ring
  · simp [h1.2.1, h2.2.1]; ring
  · simp [h1.2.2.1, h2.2.2.1]; ring
  · simp [h1.2.2.2.1, h2.2.2.2.1]; ring
  · simp [h1.2.2.2.2, h2.2.2.2.2]; ring

private lemma traceFreeSymGradPDO_sum_diag :
    ∑ i : Fin 3, traceFreeSymGradPDO.symbol (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) = 0 := by
  have h0 := traceFreeSymGradPDO_symbol_apply (EuclideanSpace.single 0 1)
    (EuclideanSpace.single 0 1)
  have h1 := traceFreeSymGradPDO_symbol_apply (EuclideanSpace.single 1 1)
    (EuclideanSpace.single 1 1)
  have h2 := traceFreeSymGradPDO_symbol_apply (EuclideanSpace.single 2 1)
    (EuclideanSpace.single 2 1)
  ext k
  fin_cases k <;>
    simp [Fin.sum_univ_three, h0, h1, h2] <;> norm_num

/-- The trace-free symmetric gradient on `ℝ^3` is `ℂ`-elliptic but does not satisfy the
algebraic mixing condition `(m)`, witnessing the failure of the second converse in Lemma 2.4
(Remark 2.5). -/
theorem traceFreeSymGradPDO_isComplexElliptic_and_not_satisfiesMixing :
    traceFreeSymGradPDO.IsComplexElliptic ∧ ¬ traceFreeSymGradPDO.SatisfiesMixing := by
  constructor
  · rw [FirstOrderPDO.isComplexElliptic_iff]
    intro ξ hξ v hv
    let z : Fin 3 → ℂ := fun i => ⟨ξ.re i, ξ.im i⟩
    let u : Fin 3 → ℂ := fun i => ⟨v.re i, v.im i⟩
    have hre : ∀ k : Fin 5,
        traceFreeSymGradPDO.symbol ξ.re v.re k -
          traceFreeSymGradPDO.symbol ξ.im v.im k = 0 := fun k => by
      simpa [FirstOrderPDO.complexSymbol_apply_re] using
        congrArg (fun w : TauCeti.Complexification (EuclideanSpace ℝ (Fin 5)) => w.re k) hv
    have him : ∀ k : Fin 5,
        traceFreeSymGradPDO.symbol ξ.re v.im k +
          traceFreeSymGradPDO.symbol ξ.im v.re k = 0 := fun k => by
      simpa [FirstOrderPDO.complexSymbol_apply_im] using
        congrArg (fun w : TauCeti.Complexification (EuclideanSpace ℝ (Fin 5)) => w.im k) hv
    have hrr := traceFreeSymGradPDO_symbol_apply ξ.re v.re
    have hii := traceFreeSymGradPDO_symbol_apply ξ.im v.im
    have hri := traceFreeSymGradPDO_symbol_apply ξ.re v.im
    have hir := traceFreeSymGradPDO_symbol_apply ξ.im v.re
    have heq0 : 2 * (z 0 * u 0) - z 1 * u 1 - z 2 * u 2 = 0 := Complex.ext
      (by have h := hre 0; rw [hrr.1, hii.1] at h; simp [z, u]; linarith)
      (by have h := him 0; rw [hri.1, hir.1] at h; simp [z, u]; linarith)
    have heq1 : 2 * (z 1 * u 1) - z 0 * u 0 - z 2 * u 2 = 0 := Complex.ext
      (by have h := hre 1; rw [hrr.2.1, hii.2.1] at h; simp [z, u]; linarith)
      (by have h := him 1; rw [hri.2.1, hir.2.1] at h; simp [z, u]; linarith)
    have heq2 : z 0 * u 1 + z 1 * u 0 = 0 := Complex.ext
      (by have h := hre 2; rw [hrr.2.2.1, hii.2.2.1] at h; simp [z, u]; linarith)
      (by have h := him 2; rw [hri.2.2.1, hir.2.2.1] at h; simp [z, u]; linarith)
    have heq3 : z 0 * u 2 + z 2 * u 0 = 0 := Complex.ext
      (by have h := hre 3; rw [hrr.2.2.2.1, hii.2.2.2.1] at h; simp [z, u]; linarith)
      (by have h := him 3; rw [hri.2.2.2.1, hir.2.2.2.1] at h; simp [z, u]; linarith)
    have heq4 : z 1 * u 2 + z 2 * u 1 = 0 := Complex.ext
      (by have h := hre 4; rw [hrr.2.2.2.2, hii.2.2.2.2] at h; simp [z, u]; linarith)
      (by have h := him 4; rw [hri.2.2.2.2, hir.2.2.2.2] at h; simp [z, u]; linarith)
    have hdiag01 : z 0 * u 0 = z 1 * u 1 := by
      have h3 : (3 : ℂ) * (z 0 * u 0 - z 1 * u 1) = 0 := by
        calc (3 : ℂ) * (z 0 * u 0 - z 1 * u 1)
            = (2 * (z 0 * u 0) - z 1 * u 1 - z 2 * u 2) -
                (2 * (z 1 * u 1) - z 0 * u 0 - z 2 * u 2) := by ring
          _ = 0 := by rw [heq0, heq1, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (by norm_num))
    have hdiag02 : z 0 * u 0 = z 2 * u 2 := by
      have hsub : z 0 * u 0 - z 2 * u 2 = 0 := by
        calc z 0 * u 0 - z 2 * u 2
            = (2 * (z 0 * u 0) - z 1 * u 1 - z 2 * u 2) + (z 1 * u 1 - z 0 * u 0) := by ring
          _ = 0 := by rw [heq0, hdiag01]; ring
      exact sub_eq_zero.mp hsub
    set c : ℂ := z 0 * u 0
    have hz_ne : z 0 ≠ 0 ∨ z 1 ≠ 0 ∨ z 2 ≠ 0 := by
      by_contra h; push Not at h; apply hξ
      apply TauCeti.Complexification.ext
      · ext i; match i with
        | 0 => exact congrArg Complex.re h.1
        | 1 => exact congrArg Complex.re h.2.1
        | 2 => exact congrArg Complex.re h.2.2
      · ext i; match i with
        | 0 => exact congrArg Complex.im h.1
        | 1 => exact congrArg Complex.im h.2.1
        | 2 => exact congrArg Complex.im h.2.2
    have hc0 : c = 0 := by
      by_contra hc_ne
      have hsq01 : (z 0 ^ 2 + z 1 ^ 2) * c = 0 := by
        calc (z 0 ^ 2 + z 1 ^ 2) * c
            = z 0 ^ 2 * (z 1 * u 1) + z 1 ^ 2 * (z 0 * u 0) := by
              simp only [c, ← hdiag01]; ring
          _ = z 0 * z 1 * (z 0 * u 1 + z 1 * u 0) := by ring
          _ = 0 := by rw [heq2, mul_zero]
      have hsq02 : (z 0 ^ 2 + z 2 ^ 2) * c = 0 := by
        calc (z 0 ^ 2 + z 2 ^ 2) * c
            = z 0 ^ 2 * (z 2 * u 2) + z 2 ^ 2 * (z 0 * u 0) := by
              simp only [c, ← hdiag02]; ring
          _ = z 0 * z 2 * (z 0 * u 2 + z 2 * u 0) := by ring
          _ = 0 := by rw [heq3, mul_zero]
      have hsq12 : (z 1 ^ 2 + z 2 ^ 2) * c = 0 := by
        calc (z 1 ^ 2 + z 2 ^ 2) * c
            = z 1 ^ 2 * (z 2 * u 2) + z 2 ^ 2 * (z 1 * u 1) := by
              simp only [c, ← hdiag01, ← hdiag02]; ring
          _ = z 1 * z 2 * (z 1 * u 2 + z 2 * u 1) := by ring
          _ = 0 := by rw [heq4, mul_zero]
      have e01 : z 0 ^ 2 + z 1 ^ 2 = 0 := (mul_eq_zero.mp hsq01).resolve_right hc_ne
      have e02 : z 0 ^ 2 + z 2 ^ 2 = 0 := (mul_eq_zero.mp hsq02).resolve_right hc_ne
      have e12 : z 1 ^ 2 + z 2 ^ 2 = 0 := (mul_eq_zero.mp hsq12).resolve_right hc_ne
      have hz0 : z 0 = 0 := by
        have h2 : (2 : ℂ) * z 0 ^ 2 = 0 := by
          calc (2 : ℂ) * z 0 ^ 2
              = (z 0 ^ 2 + z 1 ^ 2) + (z 0 ^ 2 + z 2 ^ 2) - (z 1 ^ 2 + z 2 ^ 2) := by ring
            _ = 0 := by rw [e01, e02, e12]; ring
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_left (by norm_num))
      have hz1 : z 1 = 0 := by
        rw [hz0, zero_pow two_ne_zero, zero_add] at e01
        exact sq_eq_zero_iff.mp e01
      have hz2 : z 2 = 0 := by
        rw [hz0, zero_pow two_ne_zero, zero_add] at e02
        exact sq_eq_zero_iff.mp e02
      rcases hz_ne with h | h | h <;> exact h (by assumption)
    have h00 : z 0 * u 0 = 0 := hc0
    have h11 : z 1 * u 1 = 0 := hdiag01.symm.trans hc0
    have h22 : z 2 * u 2 = 0 := hdiag02.symm.trans hc0
    have hu : u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
      rcases hz_ne with hz0 | hz1 | hz2
      · have hu0 : u 0 = 0 := (mul_eq_zero.mp h00).resolve_left hz0
        rw [hu0, mul_zero, add_zero] at heq2 heq3
        exact ⟨hu0, (mul_eq_zero.mp heq2).resolve_left hz0, (mul_eq_zero.mp heq3).resolve_left hz0⟩
      · have hu1 : u 1 = 0 := (mul_eq_zero.mp h11).resolve_left hz1
        rw [hu1, mul_zero, zero_add] at heq2
        rw [hu1, mul_zero, add_zero] at heq4
        exact ⟨(mul_eq_zero.mp heq2).resolve_left hz1, hu1, (mul_eq_zero.mp heq4).resolve_left hz1⟩
      · have hu2 : u 2 = 0 := (mul_eq_zero.mp h22).resolve_left hz2
        rw [hu2, mul_zero, zero_add] at heq3 heq4
        exact ⟨(mul_eq_zero.mp heq3).resolve_left hz2, (mul_eq_zero.mp heq4).resolve_left hz2, hu2⟩
    apply TauCeti.Complexification.ext
    · ext j; match j with
      | 0 => exact congrArg Complex.re hu.1
      | 1 => exact congrArg Complex.re hu.2.1
      | 2 => exact congrArg Complex.re hu.2.2
    · ext j; match j with
      | 0 => exact congrArg Complex.im hu.1
      | 1 => exact congrArg Complex.im hu.2.1
      | 2 => exact congrArg Complex.im hu.2.2
  · rw [FirstOrderPDO.satisfiesMixing_def]
    intro hmix
    have hspan_top : ∀ π : Submodule ℝ (EuclideanSpace ℝ (Fin 3)),
        Module.finrank ℝ π = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 →
        Submodule.span ℝ {w : EuclideanSpace ℝ (Fin 5) |
          ∃ η ∈ π, ∃ v : EuclideanSpace ℝ (Fin 3), traceFreeSymGradPDO.symbol η v = w} = ⊤ := by
      intro π hπ
      set S := Submodule.span ℝ {w : EuclideanSpace ℝ (Fin 5) |
        ∃ η ∈ π, ∃ v : EuclideanSpace ℝ (Fin 3), traceFreeSymGradPDO.symbol η v = w}
      rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
      intro w hw
      have hπ_orth_dim : Module.finrank ℝ πᗮ = 1 := by
        have hadd := Submodule.finrank_add_finrank_orthogonal π
        have hdim3 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
        omega
      have hπ_orth_ne : πᗮ ≠ ⊥ := by
        intro hbot; rw [hbot, finrank_bot] at hπ_orth_dim; omega
      obtain ⟨n₀, hn₀_mem, hn₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hπ_orth_ne
      set n : EuclideanSpace ℝ (Fin 3) := ‖n₀‖⁻¹ • n₀
      have hn_mem : n ∈ πᗮ := πᗮ.smul_mem ‖n₀‖⁻¹ hn₀_mem
      have hn_norm : ‖n‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr hn₀_ne),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn₀_ne)]
      have hn_inner_self : ⟪n, n⟫ = 1 := by
        rw [real_inner_self_eq_norm_sq, hn_norm, one_pow]
      have hsub_mem_π : ∀ η : EuclideanSpace ℝ (Fin 3), η - ⟪n, η⟫ • n ∈ π := by
        intro η
        have hmem_orth : η - ⟪n, η⟫ • n ∈ πᗮᗮ := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          have hspan_eq : Submodule.span ℝ ({n} : Set (EuclideanSpace ℝ (Fin 3))) = πᗮ := by
            refine Submodule.eq_of_le_of_finrank_eq
              (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hn_mem)) ?_
            rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [hn_norm]; norm_num)),
              hπ_orth_dim]
          rw [← hspan_eq, Submodule.mem_span_singleton] at hu
          obtain ⟨c, rfl⟩ := hu
          rw [inner_smul_left, inner_sub_right, inner_smul_right, hn_inner_self]
          ring
        rwa [Submodule.orthogonal_orthogonal] at hmem_orth
      have hw_van_π : ∀ η ∈ π, ∀ v : EuclideanSpace ℝ (Fin 3),
          ⟪w, traceFreeSymGradPDO.symbol η v⟫ = 0 := by
        intro η hη v
        have hmem : traceFreeSymGradPDO.symbol η v ∈ S := Submodule.subset_span ⟨η, hη, v, rfl⟩
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal S w).mp hw _ hmem
      have hfactor : ∀ (η v : EuclideanSpace ℝ (Fin 3)),
          ⟪w, traceFreeSymGradPDO.symbol η v⟫ =
            ⟪n, η⟫ * ⟪w, traceFreeSymGradPDO.symbol n v⟫ := by
        intro η v
        have h0 := hw_van_π (η - ⟪n, η⟫ • n) (hsub_mem_π η) v
        simp only [map_sub, map_smul, FunLike.coe_sub, Pi.sub_apply,
          FunLike.coe_smul, Pi.smul_apply, inner_sub_right, inner_smul_right] at h0
        linarith
      set a : ℝ := ⟪w, traceFreeSymGradPDO.symbol n n⟫
      have hbilin : ∀ (η v : EuclideanSpace ℝ (Fin 3)),
          ⟪w, traceFreeSymGradPDO.symbol η v⟫ = a * ⟪n, η⟫ * ⟪n, v⟫ := by
        intro η v
        have hg : ⟪w, traceFreeSymGradPDO.symbol n v⟫ = a * ⟪n, v⟫ := by
          have h1 : ⟪n, n⟫ * ⟪w, traceFreeSymGradPDO.symbol n v⟫ =
              ⟪n, v⟫ * ⟪w, traceFreeSymGradPDO.symbol n n⟫ := by
            rw [← hfactor n v, ← hfactor v n, traceFreeSymGradPDO_symbol_symm]
          rw [hn_inner_self, one_mul] at h1
          linarith
        rw [hfactor η v, hg]
        ring
      have ha0 : a = 0 := by
        have hsum0 : ⟪w, ∑ i : Fin 3, traceFreeSymGradPDO.symbol (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1)⟫ = 0 := by
          rw [traceFreeSymGradPDO_sum_diag, inner_zero_right]
        rw [inner_sum] at hsum0
        have hsum1 : ∑ i : Fin 3, ⟪w, traceFreeSymGradPDO.symbol (EuclideanSpace.single i 1)
            (EuclideanSpace.single i 1)⟫ = a := by
          simp_rw [hbilin]
          have he : ∀ i : Fin 3, ⟪n, EuclideanSpace.single i (1 : ℝ)⟫ = n i := fun i => by
            rw [PiLp.inner_apply, Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [hji]
            · intro hi; exact absurd (Finset.mem_univ i) hi
          simp_rw [he]
          have hsq : ∑ i : Fin 3, n i * n i = 1 := by
            have := hn_inner_self
            rw [PiLp.inner_apply] at this
            simpa [RCLike.inner_apply, conj_trivial, sq] using this
          calc ∑ i : Fin 3, a * n i * n i
              = a * ∑ i : Fin 3, n i * n i := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
            _ = a := by rw [hsq, mul_one]
        linarith
      have hall0 : ∀ (η v : EuclideanSpace ℝ (Fin 3)),
          ⟪w, traceFreeSymGradPDO.symbol η v⟫ = 0 := fun η v => by
        rw [hbilin η v, ha0, zero_mul, zero_mul]
      have hinner_eval : ∀ (η v : EuclideanSpace ℝ (Fin 3)),
          ∑ k : Fin 5, traceFreeSymGradPDO.symbol η v k * w k = 0 := fun η v => by
        have := hall0 η v
        rw [PiLp.inner_apply] at this
        simpa [RCLike.inner_apply, conj_trivial] using this
      have h01 := hinner_eval (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)
      have h02 := hinner_eval (EuclideanSpace.single 0 1) (EuclideanSpace.single 2 1)
      have h12 := hinner_eval (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1)
      have h00 := hinner_eval (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
      have h11 := hinner_eval (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1)
      have s01 := traceFreeSymGradPDO_symbol_apply (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 1 1)
      have s02 := traceFreeSymGradPDO_symbol_apply (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 2 1)
      have s12 := traceFreeSymGradPDO_symbol_apply (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 2 1)
      have s00 := traceFreeSymGradPDO_symbol_apply (EuclideanSpace.single 0 1)
        (EuclideanSpace.single 0 1)
      have s11 := traceFreeSymGradPDO_symbol_apply (EuclideanSpace.single 1 1)
        (EuclideanSpace.single 1 1)
      simp [Fin.sum_univ_five, s01] at h01
      simp [Fin.sum_univ_five, s02] at h02
      simp [Fin.sum_univ_five, s12] at h12
      simp [Fin.sum_univ_five, s00] at h00
      simp [Fin.sum_univ_five, s11] at h11
      ext k
      fin_cases k <;> simp <;> linarith
    have htop : (⨅ (π : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
        (_ : Module.finrank ℝ π = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1),
        Submodule.span ℝ {w : EuclideanSpace ℝ (Fin 5) |
          ∃ η ∈ π, ∃ v : EuclideanSpace ℝ (Fin 3), traceFreeSymGradPDO.symbol η v = w}) = ⊤ := by
      rw [eq_top_iff, le_iInf_iff]
      intro π
      rw [le_iInf_iff]
      intro hπ
      rw [hspan_top π hπ]
    rw [htop] at hmix
    have hmem : EuclideanSpace.single (0 : Fin 5) (1 : ℝ) ∈ (⊥ : Submodule ℝ _) := by
      rw [← hmix]; trivial
    rw [Submodule.mem_bot] at hmem
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 5) => x 0) hmem
    simp at h0

end Papers.arxiv_2605_19504
